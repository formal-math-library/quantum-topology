import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Attach
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Extending sections cell by cell

A section of a relative nerve over `X × B` is built simplex by simplex of `X`: so a section on the
union of `X × K` and `A × B` extends as soon as, over each nondegenerate simplex of `X` outside `A`,
those on the union of `Δ[m] × K` and `∂Δ[m] × B` do. When the base only depends on `X`, this asks
for maps into the value at the last object of the simplex.

## Main results

* `Canon.NerveSection.exists_extension_cells`
* `Canon.NerveSection.exists_extension_cells_of_map`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd)

universe u

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {X B : SSet.{0}} {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}}

/-- Arrows to the last vertex compose. -/
theorem lastHom_comp (p : X ⟶ nerve I) {m m' m'' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (h : m' ⟶ m'')
    (x : X.obj m) :
    lastHom p h (X.map g x) ≫ lastHom p g x =
      eqToHom (congrArg (fun z ↦ (chain p z).right) (X.map_comp_apply g h x).symm) ≫
        lastHom p (g ≫ h) x := by
  have hn : chain p (X.map g x) = (chain p x).whiskerLeft g.unop.toOrderHom.monotone.functor :=
    NatTrans.naturality_apply p g x
  simp only [lastHom]
  rw [Functor.congr_hom hn]
  simp only [Category.assoc, eqToHom_trans_assoc]
  refine congrArg (eqToHom _ ≫ ·) ?_
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans ((chain p x).map_comp _ _).symm

variable (B) in
/-- A simplex of `X`, times `B`, over the nerve. -/
abbrev cellHom {m : ℕ} (x : X _⦋m⦌) : (Δ[m] : SSet.{0}) ⊗ B ⟶ X ⊗ B :=
  SSet.yonedaEquiv.symm x ▷ B

/-- The arrows from the last objects of the simplices of a cell to the last object of the cell. -/
def cellArrow (p : X ⟶ nerve I) {m : ℕ} (x : X _⦋m⦌) {k : SimplexCategoryᵒᵖ}
    (y : ((Δ[m] : SSet.{0}) ⊗ B).obj k) :
    (chain (cellHom B x ≫ fst X B ≫ p) y).right ⟶ (chain p x).right :=
  lastHom p (SSet.stdSimplex.objEquiv y.1).op x

theorem cellArrow_map {m : ℕ} (x : X _⦋m⦌) {k k' : SimplexCategoryᵒᵖ} (g : k ⟶ k')
    (y : ((Δ[m] : SSet.{0}) ⊗ B).obj k) :
    cellArrow p x (((Δ[m] : SSet.{0}) ⊗ B).map g y) =
      lastHom (cellHom B x ≫ fst X B ≫ p) g y ≫ cellArrow p x y := by
  have h := lastHom_comp p (SSet.stdSimplex.objEquiv y.1).op g x
  have e : lastHom (cellHom B x ≫ fst X B ≫ p) g y =
      eqToHom (congrArg (fun z ↦ (chain p z).right)
        (X.map_comp_apply (SSet.stdSimplex.objEquiv y.1).op g x)) ≫
        lastHom p g (X.map (SSet.stdSimplex.objEquiv y.1).op x) :=
    (eqToHom_trans_assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (· ≫ cellArrow p x y) e.symm)
  exact ((Category.assoc _ _ _).trans ((congrArg (eqToHom _ ≫ ·) h).trans
    ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)))).symm

/-- The map from a cell into the value at its last object given by a section. -/
def cellMap (t : NerveSection (fst X B ≫ p) F) {m : ℕ} (x : X _⦋m⦌) :
    SSet.uliftFunctor.{u, 0}.obj ((Δ[m] : SSet.{0}) ⊗ B) ⟶ F.obj (chain p x).right :=
  (t.pullback (cellHom B x)).pushforward (fun y ↦ cellArrow p x y) fun g y ↦ cellArrow_map x g y

theorem cellMap_app (t : NerveSection (fst X B ≫ p) F) {m : ℕ} (x : X _⦋m⦌)
    {k : SimplexCategoryᵒᵖ} (y : ((Δ[m] : SSet.{0}) ⊗ B).obj k) :
    (cellMap t x).app k ⟨y⟩ =
      (F.map (cellArrow p x y)).app k (t.app ((cellHom B x).app k y)) :=
  rfl

section

variable {A : X.Subcomplex} {K : B.Subcomplex} {r : X ⊗ B ⟶ nerve I}

theorem boundary_of_notMem {m : ℕ} {x : X _⦋m⦌} (hx : x ∉ A.obj _) {k : SimplexCategoryᵒᵖ}
    {y : (Δ[m] : SSet.{0}).obj k} (hy : (SSet.yonedaEquiv.symm x).app k y ∈ A.obj k) :
    y ∈ (∂Δ[m] : (Δ[m] : SSet.{0}).Subcomplex).obj k := by
  intro hs
  have : Epi (SSet.stdSimplex.objEquiv y) := SimplexCategory.epi_iff_surjective.2 hs
  have := isSplitEpi_of_epi (SSet.stdSimplex.objEquiv y)
  apply hx
  have key : X.map (section_ (SSet.stdSimplex.objEquiv y)).op
      (X.map (SSet.stdSimplex.objEquiv y).op x) ∈ A.obj (op ⦋m⦌) := A.map _ hy
  rw [← X.map_comp_apply, ← op_comp, IsSplitEpi.id, op_id, X.map_id_apply] at key
  exact key

/-- The simplices with degenerate first component below `m` are those over the boundary. -/
theorem mem_skeleton_of_boundary {m : ℕ} (x : X _⦋m⦌) {k : SimplexCategoryᵒᵖ}
    {y : (Δ[m] : SSet.{0}).obj k}
    (hy : y ∈ (∂Δ[m] : (Δ[m] : SSet.{0}).Subcomplex).obj k) :
    (SSet.yonedaEquiv.symm x).app k y ∈ (X.skeleton m).obj k := by
  obtain ⟨k⟩ := k
  induction k using SimplexCategory.rec with | _ k
  change X.map (SSet.stdSimplex.objEquiv y).op x ∈ _
  generalize hθ : SSet.stdSimplex.objEquiv y = θ
  have hθ' : ¬Function.Surjective θ.toOrderHom := hθ ▸ hy
  obtain ⟨l, hl, a, b, rfl⟩ :
      ∃ (l : ℕ) (hl : l < m), ∃ (a : ⦋k⦌ ⟶ ⦋l⦌) (b : ⦋l⦌ ⟶ ⦋m⦌), θ = a ≫ b := by
    refine ⟨(Limits.image θ).len, ?_, Limits.factorThruImage θ, Limits.image.ι θ,
      (Limits.image.fac θ).symm⟩
    refine lt_of_le_of_ne (SimplexCategory.len_le_of_mono (Limits.image.ι θ)) fun h ↦ hθ' ?_
    have : IsIso (Limits.image.ι θ) := (SimplexCategory.isIso_iff_of_mono _).2 h
    have : Epi θ := Limits.image.fac θ ▸ epi_comp _ _
    exact SimplexCategory.epi_iff_surjective.1 this
  rw [op_comp, X.map_comp_apply]
  exact (X.skeleton m).map a.op (SSet.mem_skeleton _ _ hl)

theorem epi_of_notMem {m : ℕ} {x : X _⦋m⦌} {k : SimplexCategoryᵒᵖ}
    {y : (Δ[m] : SSet.{0}).obj k}
    (hy : (SSet.yonedaEquiv.symm x).app k y ∉ (A ⊔ X.skeleton m).obj k) :
    Epi (SSet.stdSimplex.objEquiv y) :=
  SimplexCategory.epi_iff_surjective.2 <| by
    by_contra hs
    exact hy (Or.inr (mem_skeleton_of_boundary x hs))

variable (s : NerveSection ((A.unionProd K).ι ≫ r) F)
  (Q : ∀ {m : ℕ} (x : X _⦋m⦌), NerveSection (cellHom B x ≫ r) F → Prop)

/-- A section on the union of `X × K` and `A × B` extends to `X × B` when, over each nondegenerate
simplex of `X` outside `A`, the sections on the union of `Δ[m] × K` and `∂Δ[m] × B` agreeing with it
extend; the extension has over these simplices every property the extensions can be given. -/
theorem exists_extension_cells
    (hext : ∀ (m : ℕ) (x : X _⦋m⦌), x ∈ X.nonDegenerate m → x ∉ A.obj _ →
      ∀ b : NerveSection ((∂Δ[m].unionProd K : ((Δ[m] : SSet.{0}) ⊗ B).Subcomplex).ι ≫
          cellHom B x ≫ r) F,
        (∀ {k} (y : ((∂Δ[m].unionProd K : ((Δ[m] : SSet.{0}) ⊗ B).Subcomplex) : SSet).obj k)
          (h : (cellHom B x).app k y.1 ∈ (A.unionProd K).obj k), b.app y = s.app ⟨_, h⟩) →
        ∃ t : NerveSection (cellHom B x ≫ r) F, Q x t ∧
          ∀ {k} (y : ((∂Δ[m].unionProd K : ((Δ[m] : SSet.{0}) ⊗ B).Subcomplex) : SSet).obj k),
            t.app y.1 = b.app y) :
    ∃ t : NerveSection r F,
      (∀ {k} (z : (A.unionProd K : SSet).obj k), t.app z.1 = s.app z) ∧
      ∀ (m : ℕ) (x : X _⦋m⦌), x ∈ X.nonDegenerate m → x ∉ A.obj _ →
        Q x (t.pullback (cellHom B x)) := by
  classical
  let P : ℕ → (X ⊗ B).Subcomplex := fun m ↦ (A ⊔ X.skeleton m).unionProd K
  have hP : ∀ {a b}, a ≤ b → P a ≤ P b := fun h ↦ sup_le_sup le_rfl
    (SSet.Subcomplex.prod_monotone (sup_le_sup le_rfl (X.skeleton.monotone h)) le_rfl)
  have hle : ∀ m, A.unionProd K ≤ P m := fun m ↦ sup_le_sup le_rfl
    (SSet.Subcomplex.prod_monotone le_sup_left le_rfl)
  let Φ : ∀ m, NerveSection ((P m).ι ≫ r) F → Prop := fun m s' ↦
    (∀ {k} (z : (A.unionProd K : SSet).obj k), s'.app ⟨z.1, hle m k z.2⟩ = s.app z) ∧
    ∀ j < m, ∀ (x : X _⦋j⦌), x ∈ X.nonDegenerate j → x ∉ A.obj _ →
      ∃ t : NerveSection (cellHom B x ≫ r) F, Q x t ∧
        ∀ {k} (y : ((Δ[j] : SSet.{0}) ⊗ B).obj k) (h : (cellHom B x).app k y ∈ (P m).obj k),
          t.app y = s'.app ⟨_, h⟩
  have h₀ : P 0 = A.unionProd K := by simp [P]
  obtain ⟨s₀, hs₀⟩ := exists_of_cover (p := r) (F := F)
    (fun _ : Unit ↦ (A.unionProd K).ι) (Q := P 0) (fun _ {k} z ↦ hle 0 k z.2)
    (fun {k} z hz ↦ ⟨(), ⟨z, h₀ ▸ hz⟩, rfl⟩) (fun _ ↦ s)
    (fun _ _ {k} _ _ e ↦ app_congr_heq s (Subtype.ext e))
  obtain ⟨t₀, -, ht₀⟩ := exists_of_stages (p := r) (F := F) P (fun m ↦ hP m.le_succ) (Q := ⊤)
    (fun _ ↦ le_top)
    (fun {k} z _ ↦ ⟨k.unop.len + 1, Or.inr ⟨Or.inr (by
      obtain ⟨k⟩ := k
      induction k using SimplexCategory.rec with | _ k
      exact SSet.mem_skeleton _ _ k.lt_succ_self), trivial⟩⟩)
    Φ s₀ ⟨fun z ↦ hs₀ () z, fun j hj ↦ absurd hj j.not_lt_zero⟩ fun m s' hs' ↦ by
      let κ := {x : X _⦋m⦌ // x ∈ X.nonDegenerate m ∧ x ∉ A.obj _}
      let S : ((Δ[m] : SSet.{0}) ⊗ B).Subcomplex := ∂Δ[m].unionProd K
      have hS : ∀ (x : κ) {k} (y : ((Δ[m] : SSet.{0}) ⊗ B).obj k), y ∈ S.obj k →
          (cellHom B x.1).app k y ∈ (P m).obj k := fun x k y hy ↦
        hy.elim (fun h ↦ Or.inl ⟨trivial, h.2⟩)
          fun h ↦ Or.inr ⟨Or.inr (mem_skeleton_of_boundary x.1 h.1), trivial⟩
      have hS' : ∀ (x : κ) {k} (y : ((Δ[m] : SSet.{0}) ⊗ B).obj k),
          (cellHom B x.1).app k y ∈ (P m).obj k → y ∈ S.obj k := fun x k y hy ↦ by
        rcases hy with h | ⟨h, -⟩
        · exact Or.inl ⟨trivial, h.2⟩
        refine Or.inr ⟨?_, trivial⟩
        rcases h with h | h
        · exact boundary_of_notMem x.2.2 h
        · exact boundary_of_notMem (A := X.skeleton m) (fun h' ↦ lt_irrefl m
            ((SSet.mem_skeleton_obj_iff_of_nonDegenerate _ ⟨_, x.2.1⟩ m).1 h')) h
      let φ : ∀ x : κ, (S : SSet) ⟶ (P m : SSet) := fun x ↦
        SSet.Subcomplex.lift (S.ι ≫ cellHom B x.1) (by rintro k _ ⟨y, rfl⟩; exact hS x _ y.2)
      choose t hQ ht using fun x : κ ↦ hext m x.1 x.2.1 x.2.2 (s'.pullback (φ x))
        fun {k} y h ↦ hs'.1 ⟨_, h⟩
      obtain ⟨s'', h₁, h₂⟩ := exists_attach (p := r) (F := F)
        (fun x : κ ↦ cellHom B x.1) (P := P m) (Q := P (m + 1)) (hP m.le_succ)
        (fun x {k} y ↦ Or.inr ⟨Or.inr (by
          change X.map _ x.1 ∈ _
          exact (X.skeleton (m + 1)).map _ (SSet.mem_skeleton _ _ m.lt_succ_self)), trivial⟩)
        (fun {k} z hz ↦ by
          rcases hz with h | ⟨h, -⟩
          · exact Or.inl (Or.inl h)
          rcases h with h | h
          · exact Or.inl (Or.inr ⟨Or.inl h, trivial⟩)
          by_cases hz' : z.1 ∈ (A ⊔ X.skeleton m).obj k
          · exact Or.inl (Or.inr ⟨hz', trivial⟩)
          rw [SSet.skeleton_succ] at h
          rcases h with h | h
          · exact (hz' (Or.inr h)).elim
          simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at h
          obtain ⟨⟨x, hx⟩, θ, hθ⟩ := h
          refine Or.inr ⟨⟨x, hx, fun hA ↦ hz' (Or.inl ?_)⟩,
            (SSet.stdSimplex.objEquiv.symm θ.unop, z.2), ?_⟩
          · exact Set.mem_of_eq_of_mem hθ.symm (A.map _ hA)
          · exact Prod.ext hθ rfl)
        s' t (fun x {k} y h ↦ ht x ⟨y, hS' x y h⟩) fun x x' {k} y y' e hy ↦ by
          obtain ⟨k⟩ := k
          induction k using SimplexCategory.rec with | _ k
          have hy₁ : (SSet.yonedaEquiv.symm x.1).app (op ⦋k⦌) y.1 ∉
              (A ⊔ X.skeleton m).obj _ := fun h ↦ hy (Or.inr ⟨h, trivial⟩)
          have e₁ := congrArg Prod.fst e
          have := epi_of_notMem hy₁
          obtain rfl : x = x' := Subtype.ext (congrArg Subtype.val
            (SSet.unique_nonDegenerate_simplex X _ (SSet.stdSimplex.objEquiv y.1)
              ⟨x.1, x.2.1⟩ rfl (SSet.stdSimplex.objEquiv y'.1) ⟨x'.1, x'.2.1⟩ e₁) :)
          have h₂ := SSet.unique_nonDegenerate_map X _ (SSet.stdSimplex.objEquiv y.1)
            ⟨x.1, x.2.1⟩ rfl (SSet.stdSimplex.objEquiv y'.1) ⟨x.1, x.2.1⟩ e₁
          obtain ⟨y₁, y₂⟩ := y
          obtain ⟨y₁', y₂'⟩ := y'
          obtain rfl : y₁ = y₁' := SSet.stdSimplex.objEquiv.injective h₂
          obtain rfl : y₂ = y₂' := congrArg Prod.snd e
          rfl
      refine ⟨s'', ⟨fun z ↦ (h₁ ⟨z.1, hle m _ z.2⟩).trans (hs'.1 z), fun j hj x hx hA ↦ ?_⟩,
        fun z ↦ h₁ z⟩
      rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj | rfl
      · obtain ⟨t', hQ', ht'⟩ := hs'.2 j hj x hx hA
        refine ⟨t', hQ', fun {k} y h ↦ ?_⟩
        have h' : (cellHom B x).app k y ∈ (P m).obj k := Or.inr ⟨Or.inr
          ((X.skeleton m).map _ (SSet.mem_skeleton _ _ hj)), trivial⟩
        exact (ht' y h').trans (h₁ ⟨_, h'⟩).symm
      · exact ⟨t ⟨x, hx, hA⟩, hQ ⟨x, hx, hA⟩, fun y _ ↦ (h₂ ⟨x, hx, hA⟩ y).symm⟩
  let T := t₀.pullback (SSet.Subcomplex.topIso (X ⊗ B)).inv
  refine ⟨T, fun {k} z ↦ ?_, fun m x hx hA ↦ ?_⟩
  · obtain ⟨s', hs', e⟩ := ht₀ 0
    exact (e ⟨z.1, hle 0 k z.2⟩).trans (hs'.1 z)
  · obtain ⟨s', hs', e⟩ := ht₀ (m + 1)
    obtain ⟨t', hQ', ht'⟩ := hs'.2 m m.lt_succ_self x hx hA
    convert hQ' using 1
    refine NerveSection.ext (funext fun k ↦ funext fun y ↦ ?_)
    have hy : (cellHom B x).app k y ∈ (P (m + 1)).obj k :=
      Or.inr ⟨Or.inr ((X.skeleton (m + 1)).map _ (SSet.mem_skeleton _ _ m.lt_succ_self)), trivial⟩
    exact (e ⟨_, hy⟩).trans (ht' y hy).symm

end

variable {A : X.Subcomplex} {K : B.Subcomplex}

/-- The arrow from an object above the boundary of a cell to the last object is the identity. -/
theorem cellArrow_eq_eqToHom {m : ℕ} (x : X _⦋m⦌) {k : SimplexCategoryᵒᵖ}
    (y : ((Δ[m] : SSet.{0}) ⊗ B).obj k)
    (hs : Function.Surjective (SSet.stdSimplex.objEquiv y.1).toOrderHom) :
    ∃ e : (chain (cellHom B x ≫ fst X B ≫ p) y).right = (chain p x).right,
      cellArrow p x y = eqToHom e := by
  have hlast : (SSet.stdSimplex.objEquiv y.1).toOrderHom (Fin.last k.unop.len) = Fin.last m := by
    obtain ⟨i, hi⟩ := hs (Fin.last m)
    exact le_antisymm (Fin.le_last _)
      (hi ▸ (SSet.stdSimplex.objEquiv y.1).toOrderHom.monotone (Fin.le_last i))
  refine ⟨(right_chain_map p _ x).trans ((congrArg (chain p x).obj hlast).trans rfl), ?_⟩
  change lastHom p _ x = _
  have key : ∀ (i : Fin (m + 1)), i = Fin.last m →
      ∀ e : (chain p x).obj i = (chain p x).right,
        (chain p x).map (homOfLE (Fin.le_last i)) = eqToHom e := by
    rintro _ rfl e
    exact (chain p x).map_id _
  unfold lastHom
  rw [key _ hlast (congrArg (chain p x).obj hlast), eqToHom_trans]
  rfl

/-- A section over a base depending only on `X` extends from the union of `X × K` and `A × B` when,
for each nondegenerate simplex of `X` outside `A`, the maps into the value at its last object out
of the union of `Δ[m] × K` and `∂Δ[m] × B` agreeing with it extend; the extension gives over these
simplices maps with every property the extensions can be given. -/
theorem exists_extension_cells_of_map (s : NerveSection ((A.unionProd K).ι ≫ fst X B ≫ p) F)
    (Q : ∀ {m : ℕ} (x : X _⦋m⦌),
      (SSet.uliftFunctor.{u, 0}.obj ((Δ[m] : SSet.{0}) ⊗ B) ⟶ F.obj (chain p x).right) → Prop)
    (hext : ∀ (m : ℕ) (x : X _⦋m⦌), x ∈ X.nonDegenerate m → x ∉ A.obj _ →
      ∀ f : SSet.uliftFunctor.{u, 0}.obj ((∂Δ[m].unionProd K :
          ((Δ[m] : SSet.{0}) ⊗ B).Subcomplex) : SSet.{0}) ⟶ F.obj (chain p x).right,
        (∀ {k} (y : ((∂Δ[m].unionProd K : ((Δ[m] : SSet.{0}) ⊗ B).Subcomplex) : SSet).obj k)
          (h : (cellHom B x).app k y.1 ∈ (A.unionProd K).obj k),
          f.app k ⟨y⟩ = (F.map (cellArrow p x y.1)).app k (s.app ⟨_, h⟩)) →
        ∃ g, SSet.uliftFunctor.{u, 0}.map
          (∂Δ[m].unionProd K : ((Δ[m] : SSet.{0}) ⊗ B).Subcomplex).ι ≫ g = f ∧ Q x g) :
    ∃ t : NerveSection (fst X B ≫ p) F,
      (∀ {k} (z : (A.unionProd K : SSet).obj k), t.app z.1 = s.app z) ∧
      ∀ (m : ℕ) (x : X _⦋m⦌), x ∈ X.nonDegenerate m → x ∉ A.obj _ → Q x (cellMap t x) := by
  obtain ⟨t, ht, hQ⟩ := exists_extension_cells (r := fst X B ≫ p) s
    (fun x t ↦ Q x (t.pushforward (fun y ↦ cellArrow p x y) fun g y ↦ cellArrow_map x g y))
    fun m x hx hA b hb ↦ by
      obtain ⟨g, hg, hQ⟩ := hext m x hx hA
        (b.pushforward (fun y ↦ cellArrow p x y.1) fun g y ↦ cellArrow_map x g y.1)
        fun {k} y h ↦ congrArg (fun w ↦ (F.map (cellArrow p x y.1)).app k w) (hb y h)
      obtain ⟨t, ht, ht'⟩ := exists_of_map b (fun y ↦ cellArrow p x y)
        (fun g y ↦ cellArrow_map x g y)
        (fun {k} y hy ↦ cellArrow_eq_eqToHom x y (by
          by_contra hs
          exact hy (Or.inr ⟨hs, trivial⟩)))
        g fun y ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hg _) ⟨y⟩
      refine ⟨t, ?_, ht⟩
      convert hQ using 1
      exact SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ht' y.down
  exact ⟨t, ht, hQ⟩

end Canon.NerveSection
