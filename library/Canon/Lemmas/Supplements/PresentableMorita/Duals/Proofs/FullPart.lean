import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.LeftAdjointChains

/-!
# Parts of a calculus of squares

A set of edges of a calculus of squares that contains with two edges their composites and their
tensor product and is closed under paths gives a calculus of squares, that of the chains all of
whose edges lie in the set.

## Main definitions

* `HigherCat.PointedMorita.PathClass.IsPart`: the closure conditions.
* `HigherCat.PointedMorita.PathClass.IsPart.part`: the calculus of the chains in the set.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

/-- Between two vertices of a simplex there is one that lies with each of them in a face of a given
cover. -/
theorem IsCover.exists_between {a b c n : ℕ} {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌}
    {δ : ⦋c⦌ ⟶ ⦋b⦌} (h : IsCover θ φ γ δ) {v w : Fin (n + 1)} (hvw : v ≤ w) :
    ∃ m, v ≤ m ∧ m ≤ w ∧
      (v ∈ Set.range θ.toOrderHom ∧ m ∈ Set.range θ.toOrderHom ∨
        v ∈ Set.range φ.toOrderHom ∧ m ∈ Set.range φ.toOrderHom) ∧
      (m ∈ Set.range θ.toOrderHom ∧ w ∈ Set.range θ.toOrderHom ∨
        m ∈ Set.range φ.toOrderHom ∧ w ∈ Set.range φ.toOrderHom) := by
  induction h with
  | interval p q r =>
    have hθ : ∀ v : Fin (p + q + r + 1), v.1 ≤ p + q → v ∈ Set.range
        (SimplexCategory.subinterval (n := p + q + r) 0 (p + q) (by omega)).toOrderHom :=
      fun v hv => ⟨(⟨v.1, Nat.lt_succ_of_le hv⟩ : Fin (p + q + 1)), rfl⟩
    have hφ : ∀ v : Fin (p + q + r + 1), p ≤ v.1 → v ∈ Set.range
        (SimplexCategory.subinterval (n := p + q + r) p (q + r) (by omega)).toOrderHom :=
      fun v hv => ⟨(⟨v.1 - p, by omega⟩ : Fin (q + r + 1)), Fin.ext (Nat.sub_add_cancel hv)⟩
    have hvw' : v.1 ≤ w.1 := hvw
    rcases le_total w.1 (p + q) with hw | hw
    · exact ⟨v, le_rfl, hvw, .inl ⟨hθ v (by omega), hθ v (by omega)⟩,
        .inl ⟨hθ v (by omega), hθ w hw⟩⟩
    rcases le_total p v.1 with hv | hv
    · exact ⟨v, le_rfl, hvw, .inr ⟨hφ v hv, hφ v hv⟩, .inr ⟨hφ v hv, hφ w (by omega)⟩⟩
    · exact ⟨⟨p, by omega⟩, hv, (by omega : p ≤ w.1),
        .inl ⟨hθ v (by omega), hθ _ (by simp)⟩, .inr ⟨hφ _ le_rfl, hφ w (by omega)⟩⟩
  | @insert n i =>
    have hθ : ∀ v : Fin (n + 2), v ≠ i.castSucc.succ →
        v ∈ Set.range (SimplexCategory.δ i.castSucc.succ).toOrderHom := fun v hv =>
      Fin.exists_succAbove_eq hv
    obtain ⟨φ, hφ⟩ : ∃ φ, φ = SimplexCategory.mkOfLeComp i.castSucc.castSucc i.castSucc.succ
      i.succ.succ i.castSucc.castSucc_le_succ (by simp [Fin.le_def]) := ⟨_, rfl⟩
    have h₀ : i.castSucc.castSucc ∈ Set.range φ.toOrderHom := ⟨(0 : Fin 3), by rw [hφ]; rfl⟩
    have h₁ : i.castSucc.succ ∈ Set.range φ.toOrderHom := ⟨(1 : Fin 3), by rw [hφ]; rfl⟩
    have h₂ : i.succ.succ ∈ Set.range φ.toOrderHom := ⟨(2 : Fin 3), by rw [hφ]; rfl⟩
    rw [← hφ]
    by_cases hv : v = i.castSucc.succ
    · subst hv
      by_cases hw : w = i.castSucc.succ
      · subst hw
        exact ⟨_, le_rfl, hvw, .inr ⟨h₁, h₁⟩, .inr ⟨h₁, h₁⟩⟩
      · exact ⟨i.succ.succ, by simp [Fin.le_def], Fin.lt_def.1 (lt_of_le_of_ne hvw (Ne.symm hw)),
          .inr ⟨h₁, h₂⟩, .inl ⟨hθ _ (by simp [Fin.ext_iff]), hθ w hw⟩⟩
    · by_cases hw : w = i.castSucc.succ
      · subst hw
        exact ⟨i.castSucc.castSucc, Nat.le_of_lt_succ (Fin.lt_def.1 (lt_of_le_of_ne hvw hv)),
          i.castSucc.castSucc_le_succ, .inl ⟨hθ v hv, hθ _ (by simp [Fin.ext_iff])⟩,
          .inr ⟨h₀, h₁⟩⟩
      · exact ⟨v, le_rfl, hvw, .inl ⟨hθ v hv, hθ v hv⟩, .inl ⟨hθ v hv, hθ w hw⟩⟩
  | symm _ ih =>
    obtain ⟨m, h₁, h₂, h₃, h₄⟩ := ih hvw
    exact ⟨m, h₁, h₂, h₃.symm, h₄.symm⟩
  | @cancel a b c e t n θ ψ γ' δ' α β ε φ γ _ _ hψ _ _ _ ih _ =>
    obtain ⟨m, h₁, h₂, h₃, h₄⟩ := ih hvw
    have hr : ∀ {v}, v ∈ Set.range ψ.toOrderHom → v ∈ Set.range φ.toOrderHom := by
      rintro _ ⟨x, rfl⟩
      exact ⟨β.toOrderHom x, by rw [← hψ]; rfl⟩
    exact ⟨m, h₁, h₂, h₃.imp id fun h => ⟨hr h.1, hr h.2⟩, h₄.imp id fun h => ⟨hr h.1, hr h.2⟩⟩

/-- The chains all of whose edges lie in a given set. -/
def SquareData.HasEdges (C : SquareData.{u}) (q : C.Ob 1 → Prop) {n : ℕ} (x : C.Ob n) : Prop :=
  ∀ θ : ⦋1⦌ ⟶ ⦋n⦌, q (C.res θ x)

namespace PathClass

variable {C : SquareCalculus.{u}}

/-- A set of edges that contains with two edges their composites and their tensor product, and is
closed under paths. -/
structure IsPart (P : PathClass C) (q : C.Ob 1 → Prop) : Prop where
  comp (t : C.Ob 2) : q (C.res (vtx ![0, 1]) t) → q (C.res (vtx ![1, 2]) t) →
    q (C.res (vtx ![0, 2]) t)
  unit : q (C.unit 1)
  ten {x y : C.Ob 1} : q x → q y → q (C.ten x y)
  path {f : C.Mor 1} : P.IsPath f → q (C.src f) → q (C.tgt f)

namespace IsPart

open SquareData

variable {P : PathClass C} {q : C.Ob 1 → Prop} (hq : P.IsPart q) {m n : ℕ}

/-- Restrictions of chains in the set are in the set. -/
theorem res (θ : ⦋m⦌ ⟶ ⦋n⦌) {x : C.Ob n} (h : C.HasEdges q x) : C.HasEdges q (C.res θ x) :=
  fun ψ => by rw [C.res_res]; exact h _

include hq in
/-- The unit chains are in the set. -/
theorem hasEdges_unit (n : ℕ) : C.HasEdges q (C.unit n) := fun θ => by
  rw [C.res_unit]
  exact hq.unit

include hq in
/-- Tensor products of chains in the set are in the set. -/
theorem hasEdges_ten {x y : C.Ob n} (hx : C.HasEdges q x) (hy : C.HasEdges q y) :
    C.HasEdges q (C.ten x y) := fun θ => by
  rw [C.res_ten]
  exact hq.ten (hx θ) (hy θ)

include hq in
/-- Chains joined by a path to a chain in the set are in the set. -/
theorem hasEdges_tgt {f : C.Mor n} (hf : P.IsPath f) (h : C.HasEdges q (C.src f)) :
    C.HasEdges q (C.tgt f) := fun θ => by
  rw [← C.tgt_resM]
  exact hq.path (P.isPath_resM θ hf) (by rw [C.src_resM]; exact h θ)

include hq in
/-- Chains with a path to a chain in the set are in the set. -/
theorem hasEdges_src {f : C.Mor n} (hf : P.IsPath f) (h : C.HasEdges q (C.tgt f)) :
    C.HasEdges q (C.src f) := by
  obtain ⟨g, e, e', hg, -, -⟩ := P.exists_symm hf
  exact e' ▸ hq.hasEdges_tgt hg (e ▸ h)

include hq in
/-- A chain is in the set when the two faces of a cover are. -/
theorem hasEdges_of_cover {a b c : ℕ} {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌}
    {δ : ⦋c⦌ ⟶ ⦋b⦌} (hC : IsCover θ φ γ δ) {z : C.Ob n} (h₁ : C.HasEdges q (C.res θ z))
    (h₂ : C.HasEdges q (C.res φ z)) : C.HasEdges q z := by
  have key : ∀ {k : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌), C.HasEdges q (C.res θ z) → ∀ {v w : Fin (n + 1)}
      (hvw : v ≤ w), v ∈ Set.range θ.toOrderHom → w ∈ Set.range θ.toOrderHom →
        q (C.res (SimplexCategory.mkOfLe v w hvw) z) := by
    rintro k θ h _ _ hvw ⟨i, rfl⟩ ⟨j, rfl⟩
    obtain ⟨i', j', hij, hi, hj⟩ : ∃ i' j', ∃ _ : i' ≤ j', θ.toOrderHom i' = θ.toOrderHom i ∧
        θ.toOrderHom j' = θ.toOrderHom j := by
      rcases le_total i j with hij | hij
      · exact ⟨i, j, hij, rfl, rfl⟩
      · exact ⟨i, i, le_rfl, rfl, le_antisymm hvw (θ.toOrderHom.monotone hij)⟩
    have e := h (SimplexCategory.mkOfLe i' j' hij)
    rw [C.res_res] at e
    refine (congrArg (fun t => q (C.res t z)) ?_).mp e
    ext x
    fin_cases x
    · exact congrArg Fin.val hi
    · exact congrArg Fin.val hj
  intro ψ
  obtain ⟨m, hm, hm', k₁, k₂⟩ := hC.exists_between (ψ.toOrderHom.monotone (Fin.zero_le 1))
  have e := hq.comp (C.res (SimplexCategory.mkOfLeComp _ m _ hm hm') z)
  simp only [C.res_res] at e
  refine (congrArg (fun t => q (C.res t z)) ?_).mp (e ?_ ?_)
  · ext x
    fin_cases x <;> rfl
  · refine (congrArg (fun t => q (C.res t z)) ?_).mp
      (k₁.elim (fun k => key θ h₁ hm k.1 k.2) fun k => key φ h₂ hm k.1 k.2)
    ext x
    fin_cases x <;> rfl
  · refine (congrArg (fun t => q (C.res t z)) ?_).mp
      (k₂.elim (fun k => key θ h₁ hm' k.1 k.2) fun k => key φ h₂ hm' k.1 k.2)
    ext x
    fin_cases x <;> rfl

/-- The calculus of the chains all of whose edges lie in the set. -/
def partData : SquareData.{u} where
  Ob n := {x : C.Ob n // C.HasEdges q x}
  Mor n := {f : C.Mor n // C.HasEdges q (C.src f) ∧ C.HasEdges q (C.tgt f)}
  src f := ⟨C.src f.1, f.2.1⟩
  tgt f := ⟨C.tgt f.1, f.2.2⟩
  one x := ⟨C.one x.1, by rw [C.src_one, C.tgt_one]; exact ⟨x.2, x.2⟩⟩
  comp f g h := ⟨C.comp f.1 g.1 (congrArg Subtype.val h), by
    rw [C.src_comp, C.tgt_comp]; exact ⟨f.2.1, g.2.2⟩⟩
  src_one x := Subtype.ext (C.src_one x.1)
  tgt_one x := Subtype.ext (C.tgt_one x.1)
  src_comp f g _ := Subtype.ext (C.src_comp f.1 g.1 _)
  tgt_comp f g _ := Subtype.ext (C.tgt_comp f.1 g.1 _)
  one_comp f := Subtype.ext (C.one_comp f.1)
  comp_one f := Subtype.ext (C.comp_one f.1)
  assoc f g k h h' := Subtype.ext (C.assoc f.1 g.1 k.1 _ (congrArg Subtype.val h'))
  res θ x := ⟨C.res θ x.1, res θ x.2⟩
  resM θ f := ⟨C.resM θ f.1, by rw [C.src_resM, C.tgt_resM]; exact ⟨res θ f.2.1, res θ f.2.2⟩⟩
  res_id x := Subtype.ext (C.res_id x.1)
  res_res ψ θ x := Subtype.ext (C.res_res ψ θ x.1)
  resM_id f := Subtype.ext (C.resM_id f.1)
  resM_resM ψ θ f := Subtype.ext (C.resM_resM ψ θ f.1)
  src_resM θ f := Subtype.ext (C.src_resM θ f.1)
  tgt_resM θ f := Subtype.ext (C.tgt_resM θ f.1)
  resM_one θ x := Subtype.ext (C.resM_one θ x.1)
  resM_comp θ f g _ := Subtype.ext (C.resM_comp θ f.1 g.1 _)
  unit n := ⟨C.unit n, hq.hasEdges_unit n⟩
  ten x y := ⟨C.ten x.1 y.1, hq.hasEdges_ten x.2 y.2⟩
  tenM f g := ⟨C.tenM f.1 g.1, by
    rw [C.src_tenM, C.tgt_tenM]
    exact ⟨hq.hasEdges_ten f.2.1 g.2.1, hq.hasEdges_ten f.2.2 g.2.2⟩⟩
  ten_assoc x y z := Subtype.ext (C.ten_assoc x.1 y.1 z.1)
  unit_ten x := Subtype.ext (C.unit_ten x.1)
  ten_unit x := Subtype.ext (C.ten_unit x.1)
  tenM_assoc f g k := Subtype.ext (C.tenM_assoc f.1 g.1 k.1)
  unit_tenM f := Subtype.ext (C.unit_tenM f.1)
  tenM_unit f := Subtype.ext (C.tenM_unit f.1)
  src_tenM f g := Subtype.ext (C.src_tenM f.1 g.1)
  tgt_tenM f g := Subtype.ext (C.tgt_tenM f.1 g.1)
  tenM_one x y := Subtype.ext (C.tenM_one x.1 y.1)
  tenM_comp f g f' g' _ h' :=
    Subtype.ext (C.tenM_comp f.1 g.1 f'.1 g'.1 _ (congrArg Subtype.val h'))
  res_ten θ x y := Subtype.ext (C.res_ten θ x.1 y.1)
  res_unit θ := Subtype.ext (C.res_unit θ)
  resM_tenM θ f g := Subtype.ext (C.resM_tenM θ f.1 g.1)

/-- An arrow between chains in the set is invertible there when it is invertible. -/
theorem isIso_partData_iff {f : hq.partData.Mor n} : hq.partData.IsIso f ↔ C.IsIso f.1 := by
  constructor
  · rintro ⟨g, h, h', e, e'⟩
    exact ⟨g.1, congrArg Subtype.val h, congrArg Subtype.val h', congrArg Subtype.val e,
      congrArg Subtype.val e'⟩
  · rintro ⟨g, h, h', e, e'⟩
    exact ⟨⟨g, h ▸ f.2.2, h' ▸ f.2.1⟩, Subtype.ext h, Subtype.ext h', Subtype.ext e,
      Subtype.ext e'⟩

/-- **The calculus of squares of the chains all of whose edges lie in the set.** -/
def part : SquareCalculus.{u} where
  toSquareData := hq.partData
  exists_glue hC x y e := by
    obtain ⟨z, h₁, h₂⟩ := C.exists_glue hC x.1 y.1 (congrArg Subtype.val e)
    exact ⟨⟨z, hq.hasEdges_of_cover hC (h₁ ▸ x.2) (h₂ ▸ y.2)⟩, Subtype.ext h₁, Subtype.ext h₂⟩
  exists_lift hC x y f g h₁ h₂ h₃ h₄ h₅ := by
    obtain ⟨w, k₁, k₂, k₃, k₄⟩ := C.exists_lift hC x.1 y.1 f.1 g.1 (congrArg Subtype.val h₁)
      (congrArg Subtype.val h₂) (congrArg Subtype.val h₃) (congrArg Subtype.val h₄)
      (congrArg Subtype.val h₅)
    exact ⟨⟨w, k₁ ▸ x.2, k₂ ▸ y.2⟩, Subtype.ext k₁, Subtype.ext k₂, Subtype.ext k₃,
      Subtype.ext k₄⟩
  isIso_of_cover hC w h₁ h₂ := hq.isIso_partData_iff.2
    (C.isIso_of_cover hC w.1 (hq.isIso_partData_iff.1 h₁) (hq.isIso_partData_iff.1 h₂))
  isIso_of_globular x f g h h₁ h₂ h₃ h₄ h₅ h₆ h₇ := hq.isIso_partData_iff.2
    (C.isIso_of_globular x.1 f.1 g.1 (congrArg Subtype.val h) (congrArg Subtype.val h₁)
      (congrArg Subtype.val h₂) (congrArg Subtype.val h₃) (congrArg Subtype.val h₄)
      (congrArg Subtype.val h₅) (hq.isIso_partData_iff.1 h₆) (hq.isIso_partData_iff.1 h₇))

/-- The inclusion of the chains in the set. -/
def incl : hq.part.toSquareData.Hom C.toSquareData where
  ob := Subtype.val
  mor := Subtype.val
  src_mor _ := rfl
  tgt_mor _ := rfl
  mor_one _ := rfl
  mor_comp _ _ _ := rfl
  ob_res _ _ := rfl
  mor_resM _ _ := rfl
  ob_unit _ := rfl
  ob_ten _ _ := rfl
  mor_tenM _ _ := rfl

/-- The paths between chains in the set. -/
def paths : PathClass hq.part where
  IsPath f := P.IsPath f.1
  isPath_one x := P.isPath_one x.1
  isPath_comp h hf hg := P.isPath_comp (congrArg Subtype.val h) hf hg
  exists_symm {n f} hf := by
    obtain ⟨g, h, h', hg, e, e'⟩ := P.exists_symm hf
    exact ⟨⟨g, h ▸ f.2.2, h' ▸ f.2.1⟩, Subtype.ext h, Subtype.ext h', hg, Subtype.ext e,
      Subtype.ext e'⟩
  isPath_resM θ _ hf := P.isPath_resM θ hf
  isPath_tenM hf hg := P.isPath_tenM hf hg
  exists_reframe x p₀ p₁ h₀ h₁ k₀ k₁ := by
    obtain ⟨k, hk, ks, e₀, e₁⟩ := P.exists_reframe x.1 p₀.1 p₁.1 h₀ h₁ (congrArg Subtype.val k₀)
      (congrArg Subtype.val k₁)
    exact ⟨⟨k, ks ▸ x.2, hq.hasEdges_tgt hk (ks ▸ x.2)⟩, hk, Subtype.ext ks, Subtype.ext e₀,
      Subtype.ext e₁⟩
  exists_move hC x f g hf hg h₁ h₂ e := by
    obtain ⟨w, hw, ws, e₁, e₂⟩ := P.exists_move hC x.1 f.1 g.1 hf hg (congrArg Subtype.val h₁)
      (congrArg Subtype.val h₂) (congrArg Subtype.val e)
    exact ⟨⟨w, ws ▸ x.2, hq.hasEdges_tgt hw (ws ▸ x.2)⟩, hw, Subtype.ext ws, Subtype.ext e₁,
      Subtype.ext e₂⟩

/-- Sources of the data of an object whose edges lie in the set, as such sources in the set. -/
def objectSources {D : SquareCalculus.{u}} {U : C.toSquareData.Hom D.toSquareData} {B : C.Ob 0}
    (L : ObjectSources U P B) (hB : C.HasEdges q B) (hσ : C.HasEdges q L.σB)
    (hE : C.HasEdges q L.Ef) (hE' : C.HasEdges q L.Eg) :
    ObjectSources (hq.incl.comp U) hq.paths ⟨B, hB⟩ := by
  have hs : C.HasEdges q (C.src L.eX) := hq.hasEdges_src L.isPath_eX (L.tgt_eX.symm ▸ hE)
  have hs' : C.HasEdges q (C.src L.cX) := hq.hasEdges_src L.isPath_cX (L.tgt_cX.symm ▸ hE')
  have hd : C.HasEdges q (C.deg 1 B) := res _ hB
  have h₁ : C.HasEdges q (C.tgt L.k₁) := L.tgt_k₁.symm ▸ hq.hasEdges_ten hd hs'
  have h₂ : C.HasEdges q (C.tgt L.k₂) := L.tgt_k₂.symm ▸ hq.hasEdges_ten hs hd
  have k₁ := hq.hasEdges_src L.isPath_k₁ h₁
  have k₂ := hq.hasEdges_src L.isPath_k₂ h₂
  have hK : C.HasEdges q L.K :=
    hq.hasEdges_of_cover isCover_two (L.src_k₁ ▸ k₁) (L.src_k₂ ▸ k₂)
  exact
  { σB := ⟨L.σB, hσ⟩
    e := L.e
    c := L.c
    src_e := L.src_e
    tgt_e := L.tgt_e
    src_c := L.src_c
    tgt_c := L.tgt_c
    snake := L.snake
    snake' := L.snake'
    Ef := ⟨L.Ef, hE⟩
    Eg := ⟨L.Eg, hE'⟩
    p := ⟨L.p, L.src_p ▸ res _ hE, L.tgt_p ▸ hq.hasEdges_ten hB hσ⟩
    o := ⟨L.o, L.src_o ▸ res _ hE, L.tgt_o ▸ hq.hasEdges_unit 0⟩
    o' := ⟨L.o', L.src_o' ▸ res _ hE', L.tgt_o' ▸ hq.hasEdges_unit 0⟩
    q := ⟨L.q, L.src_q ▸ res _ hE', L.tgt_q ▸ hq.hasEdges_ten hσ hB⟩
    isPath_p := L.isPath_p
    isPath_o := L.isPath_o
    isPath_o' := L.isPath_o'
    isPath_q := L.isPath_q
    src_p := Subtype.ext L.src_p
    src_o := Subtype.ext L.src_o
    src_o' := Subtype.ext L.src_o'
    src_q := Subtype.ext L.src_q
    tgt_p := Subtype.ext L.tgt_p
    tgt_o := Subtype.ext L.tgt_o
    tgt_o' := Subtype.ext L.tgt_o'
    tgt_q := Subtype.ext L.tgt_q
    f := L.f
    f' := L.f'
    g := L.g
    g' := L.g'
    src_f := L.src_f
    tgt_f := L.tgt_f
    f₁ := L.f₁
    src_f' := L.src_f'
    tgt_f' := L.tgt_f'
    f'₀ := L.f'₀
    f'₁ := L.f'₁
    paste_f := L.paste_f
    link_e := L.link_e
    src_g := L.src_g
    tgt_g := L.tgt_g
    g₁ := L.g₁
    src_g' := L.src_g'
    tgt_g' := L.tgt_g'
    g'₀ := L.g'₀
    g'₁ := L.g'₁
    paste_g := L.paste_g
    link_c := L.link_c
    K := ⟨L.K, hK⟩
    eX := ⟨L.eX, hs, L.tgt_eX.symm ▸ hE⟩
    cX := ⟨L.cX, hs', L.tgt_cX.symm ▸ hE'⟩
    k₁ := ⟨L.k₁, k₁, h₁⟩
    k₂ := ⟨L.k₂, k₂, h₂⟩
    k₃ := ⟨L.k₃, L.src_k₃ ▸ res _ hK, L.tgt_k₃ ▸ hd⟩
    isPath_eX := L.isPath_eX
    isPath_cX := L.isPath_cX
    isPath_k₁ := L.isPath_k₁
    isPath_k₂ := L.isPath_k₂
    isPath_k₃ := L.isPath_k₃
    tgt_eX := Subtype.ext L.tgt_eX
    tgt_cX := Subtype.ext L.tgt_cX
    src_eX₀ := Subtype.ext L.src_eX₀
    src_cX₁ := Subtype.ext L.src_cX₁
    eX₀ := by
      obtain ⟨a, b, ha, hb, as, at', bs, bt, h⟩ := L.eX₀
      exact ⟨⟨a, as ▸ hB, at' ▸ hB⟩, ⟨b, bs ▸ hσ, bt ▸ hσ⟩, ha, hb, Subtype.ext as,
        Subtype.ext at', Subtype.ext bs, Subtype.ext bt, fun e =>
          Subtype.ext (h (congrArg Subtype.val e))⟩
    cX₁ := by
      obtain ⟨a, b, ha, hb, as, at', bs, bt, h⟩ := L.cX₁
      exact ⟨⟨a, as ▸ hσ, at' ▸ hσ⟩, ⟨b, bs ▸ hB, bt ▸ hB⟩, ha, hb, Subtype.ext as,
        Subtype.ext at', Subtype.ext bs, Subtype.ext bt, fun e =>
          Subtype.ext (h (congrArg Subtype.val e))⟩
    src_k₁ := Subtype.ext L.src_k₁
    tgt_k₁ := Subtype.ext L.tgt_k₁
    src_k₂ := Subtype.ext L.src_k₂
    tgt_k₂ := Subtype.ext L.tgt_k₂
    middle := Subtype.ext L.middle
    src_k₃ := Subtype.ext L.src_k₃
    tgt_k₃ := Subtype.ext L.tgt_k₃ }

end IsPart

end PathClass

namespace Ground

variable {G : Ground.{u}} {q : G.base.Ob 1 → Prop} (hq : G.paths.IsPart q)

/-- The ground of the chains all of whose edges lie in a given set, with all cells. -/
def part : Ground.{u} where
  base := hq.part
  cells := G.cells
  U := hq.incl.comp G.U
  paths := hq.paths
  cellPaths := G.cellPaths
  isPath_U h := G.isPath_U h

variable {hq}

/-- Duals among the chains in the set are duals. -/
def Duals.incl {B : hq.part.Ob 0} (D : (part hq).Duals B) : G.Duals B.1 where
  duals := D.duals
  σB := D.σB.1
  e₁ := D.e₁.1
  c₁ := D.c₁.1
  ob_σB := D.ob_σB
  ob_e₁ := D.ob_e₁
  ob_c₁ := D.ob_c₁
  e₁₀ := congrArg Subtype.val D.e₁₀
  c₁₁ := congrArg Subtype.val D.c₁₁
  hasUnitPath := D.hasUnitPath.map hq.incl fun h => h

/-- Squares over the evaluations and coevaluations at the ends of an edge in the set. -/
theorem hasSquares_part {a b : hq.part.Ob 0} {DA : (part hq).Duals a} {DB : (part hq).Duals b}
    {M σM : hq.part.Ob 1} (h : HasSquares DA.incl DB.incl M.1 σM.1) : HasSquares DA DB M σM :=
  ⟨Subtype.ext h.1, Subtype.ext h.2.1, h.2.2⟩

/-- **Left adjoints in a set of edges.** For a reversal whose points in the set have duals there,
an edge in the set whose reversal lies in it is the third edge of a chain with a unit and a counit
whose second edge comes from the set. -/
theorem Reversal.exists_zigzagChain_part (R : G.Reversal) (hT : G.cells.toSquareData.HasTwists)
    (hdata : ∀ O : hq.part.Ob 0, R.IsPoint O.1 →
      ∃ D : (part hq).Duals O, D.σB.1 = R.σ.ob O.1 ∧ D.duals.e = R.cap O.1)
    {M : G.base.Ob 1} (hR : R.IsPoint M) (hM : G.base.HasEdges q M)
    (hσ : G.base.HasEdges q (R.σ.ob M)) :
    ∃ (Y : G.base.Ob 1) (ω : G.cells.Ob 4) (η ε : G.cells.Mor 1), G.base.HasEdges q Y ∧
      G.cells.res (vtx ![1, 2]) ω = G.U.ob Y ∧ G.cells.res (vtx ![2, 3]) ω = G.U.ob M ∧
      G.cells.res (vtx ![2, 3, 4]) ω = G.cells.res (vtx ![0, 1, 2]) ω ∧
      G.cells.IsZigzagChain ω η ε := by
  let M' : hq.part.Ob 1 := ⟨M, hM⟩
  have h₀ := R.isPoint_res (vtx ![0]) hR
  have h₁ := R.isPoint_res (vtx ![1]) hR
  obtain ⟨DA, Aσ, Ae⟩ := hdata (hq.part.res (vtx ![0]) M') h₀
  obtain ⟨DB, Bσ, Be⟩ := hdata (hq.part.res (vtx ![1]) M') h₁
  have hsq : HasSquares DA DB M' ⟨R.σ.ob M, hσ⟩ := hasSquares_part
    (R.exists_partner DA.incl DB.incl h₀ h₁ Aσ Ae Bσ Be hR (G.paths.isPath_one M)
      (G.base.src_one M) (G.base.tgt_one M) rfl rfl)
  obtain ⟨Z, z₁, z₂, z₃⟩ := hq.part.exists_adjointChain DA.c₁₁ DB.e₁₀ hsq.1 hsq.2.1
  obtain ⟨ω, η, ε, e₁₂, e₂₃, e, h⟩ :=
    Ground.hasLeftAdjointChains (G := part hq) hT _ _ DA DB _ _ rfl rfl hsq Z z₁ z₂ z₃
  exact ⟨_, ω, η, ε, (hq.part.res (vtx ![0, 3]) Z).2, e₁₂, e₂₃, e, h⟩

end Ground

end HigherCat.PointedMorita
