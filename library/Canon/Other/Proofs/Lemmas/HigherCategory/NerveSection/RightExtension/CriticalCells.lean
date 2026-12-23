import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Attach
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RightExtension.Corner
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RightExtension.CriticalChains

/-!
# Attaching the critical chains of a cut nerve

When the values at an object outside both pieces, at its units and at their common part are up to
homotopy products over cells, a section on a stage with units going to equivalences extends over
the chains all whose later objects are reached by units, units still going to equivalences.

## Main definitions

* `Canon.IsReflectiveCut.HasSegalCorners`, `Canon.IsReflectiveCut.HasUnitEquivalences`

## Main results

* `Canon.IsReflectiveCut.exists_extension_critical`
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.IsReflectiveCut

open CornerVertex

variable {I E : Type} [SmallCategory I] [SmallCategory E] {PL PR : E → Prop}

/-- The values at an object outside both pieces, at its units and at their common part are up to
homotopy the products of quasicategories over the cells seen from them. -/
def HasSegalCorners (PL PR : E → Prop) (G : E ⥤ I) (F : I ⥤ SSet.{u}) : Prop :=
  ∀ ⦃y : E⦄ (U : Units PL PR (ComposableArrows.mk₀ y).right),
    ∃ (κ : Type) (A : κ → SSet.{u}) (Kl Kr : Set κ)
      (φ : U.functor ⋙ G ⋙ F ⟶ cellProduct Kl Kr A),
      (∀ c, SSet.Quasicategory (A c)) ∧ (∀ c, c ∈ Kl ∨ c ∈ Kr) ∧
        ∀ a, SSet.HasHomotopyLifts (φ.app a)

/-- Units go to equivalences. -/
def HasUnitEquivalences (PL PR : E → Prop) {G : E ⥤ I} {F : I ⥤ SSet.{u}}
    {S : (nerve E).Subcomplex} (s : NerveSection (S.ι ≫ nerveMap G) F) : Prop :=
  ∀ e : (S : SSet) _⦋1⦌, IsUnit PL PR (Arrow.mk (e.1 : ComposableArrows E 1).hom) →
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app e))

variable {G : E ⥤ I} {F : I ⥤ SSet.{u}} {S : (nerve E).Subcomplex} {p : ℕ}

/-- A simplex is recovered from a degeneracy of it by a section. -/
theorem map_section_map {X : SSet.{0}} {k l : ℕ} (f : ⦋k⦌ ⟶ ⦋l⦌) [IsSplitEpi f] (x : X _⦋l⦌) :
    X.map (section_ f).op (X.map f.op x) = x := by
  rw [← X.map_comp_apply, ← op_comp, IsSplitEpi.id, op_id, X.map_id_apply]

/-- A chain with a property passed on to faces lies in its stage. -/
theorem mem_stage_of {Φ : ∀ ⦃k : ℕ⦄, ComposableArrows E k → Prop} (hΦ : IsFaceClosed Φ) {k : ℕ}
    {x : (nerve E) _⦋k⦌} (hx : Φ (x : ComposableArrows E k)) : x ∈ (stage S Φ).obj _ := by
  obtain ⟨l, f, hf, y, rfl⟩ := (nerve E).exists_nonDegenerate x
  have := isSplitEpi_of_epi f
  refine (stage S Φ).map f.op (mem_stage_of_nonDegenerate S y.2 ?_)
  exact map_section_map f y.1 ▸ hΦ _ (section_ f) hx

/-- The units of the last object of a chain, as units of the chain of this object alone. -/
abbrev Units.point {σ : ComposableArrows E p} (U : Units PL PR σ.right) :
    Units PL PR (ComposableArrows.mk₀ σ.right).right :=
  U

/-- The comparison of a chain prolonged by units with its prolonged last object. -/
def Units.toPointHom {σ : ComposableArrows E p} (U : Units PL PR σ.right) :
    U.functor ⟶ CornerVertex.proj p ⋙ U.point.functor where
  app := fun
    | .pre i => σ.map (homOfLE (Fin.le_last i))
    | .left => 𝟙 U.L
    | .right => 𝟙 U.R
    | .mid => 𝟙 U.M
  naturality a b f := by
    have hf := leOfHom f
    cases a <;> cases b <;> first
      | exact absurd ⟨rfl, rfl⟩ hf.2
      | exact (Category.comp_id _).trans (Category.id_comp _).symm
      | exact (σ.map_comp _ _).symm.trans (Category.comp_id _).symm
      | exact (Category.comp_id _).trans (congrArg (_ ≫ ·) (Category.id_comp _)).symm
      | (have := Fin.le_def.1 hf.1; exfalso; simp [rank] at *; omega)

/-- A section on a stage extends over the chains whose later objects are reached by units. -/
theorem exists_extension_critical (h : IsReflectiveCut PL PR) (hS : IsDeletionInvariant PL PR S)
    (hG : HasSegalCorners PL PR G F)
    (s : NerveSection ((stage S fun _ x ↦ IsInsideFrom PL PR p x).ι ≫ nerveMap G) F)
    (hs : HasUnitEquivalences PL PR s) :
    ∃ t : NerveSection
        ((stage S fun _ x ↦ IsTailed PL PR (IsUnit PL PR) p x).ι ≫ nerveMap G) F,
      (∀ {m : SimplexCategoryᵒᵖ} (x : (stage S fun _ x ↦ IsInsideFrom PL PR p x : SSet).obj m),
        t.app ⟨x.1, stage_mono S (fun _ _ hx ↦ hx.isTailed) m x.2⟩ = s.app x) ∧
      HasUnitEquivalences PL PR t := by
  classical
  let P := stage S fun _ x ↦ IsInsideFrom PL PR p x
  let Q := stage S fun _ x ↦ IsTailed PL PR (IsUnit PL PR) p x
  let κ := {σ : (nerve E).nonDegenerate p //
    ¬PL (σ.1 : ComposableArrows E p).right ∧ ¬PR (σ.1 : ComposableArrows E p).right ∧
      σ.1 ∉ S.obj (op ⦋p⦌)}
  let ch : κ → ComposableArrows E p := fun σ ↦ σ.1.1
  have hU : ∀ σ : κ, Nonempty (Units PL PR (ch σ).right) := fun σ ↦ by
    obtain ⟨L, R, M, ηL, ηR, gL, gR, h₁, h₂, h₃, h₄⟩ := h.exists_units σ.2.1 σ.2.2.1
    exact ⟨⟨L, R, M, ηL, ηR, gL, gR, h₁, h₂, h₃, h₄, σ.2.1, σ.2.2.1⟩⟩
  let U : ∀ σ : κ, Units PL PR (ch σ).right := fun σ ↦ (hU σ).some
  let φ : ∀ σ : κ, nerve (CornerVertex p) ⟶ nerve E := fun σ ↦ nerveMap (U σ).functor
  have hmiss : ∀ (σ : κ) {m : SimplexCategoryᵒᵖ} (z : (nerve (CornerVertex p)).obj m),
      z ∈ (missingChains p).obj m → (φ σ).app m z ∈ P.obj m := fun σ {m} z hz ↦ by
    obtain ⟨l, f, hf, z₀, e⟩ :
        ∃ (l : ℕ) (f : ⦋m.unop.len⦌ ⟶ ⦋l⦌) (_ : Epi f)
          (z₀ : (nerve (CornerVertex p)).nonDegenerate l),
          z = (nerve (CornerVertex p)).map f.op z₀.1 :=
      (nerve (CornerVertex p)).exists_nonDegenerate z
    obtain ⟨i, hi⟩ := hz
    have hi₀ : ∀ a, (z₀.1 : ComposableArrows (CornerVertex p) l).obj a ≠ .pre i := fun a ha ↦ by
      obtain ⟨b, rfl⟩ := SimplexCategory.epi_iff_surjective.1 hf a
      exact hi b
        ((congrArg (fun w : ComposableArrows (CornerVertex p) m.unop.len ↦ w.obj b) e).trans ha)
    subst e
    refine (congrArg (· ∈ P.obj m) (NatTrans.naturality_apply (φ σ) f.op z₀.1)).mpr
      (P.map f.op (mem_stage_of (isFaceClosed_isInsideFrom p) fun a ha ↦ ?_))
    exact (U σ).functor_obj_mem _ (obj_ne_pre_of_missing z₀.2 hi₀ ha)
  have hmemQ : ∀ (σ : κ) {m : SimplexCategoryᵒᵖ} (z : (nerve (CornerVertex p)).obj m),
      (φ σ).app m z ∈ Q.obj m := fun σ {m} z ↦ by
    obtain ⟨l, f, -, z₀, e⟩ :
        ∃ (l : ℕ) (f : ⦋m.unop.len⦌ ⟶ ⦋l⦌) (_ : Epi f)
          (z₀ : (nerve (CornerVertex p)).nonDegenerate l),
          z = (nerve (CornerVertex p)).map f.op z₀.1 :=
      (nerve (CornerVertex p)).exists_nonDegenerate z
    subst e
    let w : ComposableArrows (CornerVertex p) l := z₀.1
    refine (congrArg (· ∈ Q.obj m) (NatTrans.naturality_apply (φ σ) f.op z₀.1)).mpr
      (Q.map f.op (mem_stage_of (isFaceClosed_isTailed _ p) ⟨fun a ha ↦ ?_,
        fun j a hja hj ha hl hr ↦ ?_⟩))
    · exact (U σ).functor_obj_mem _ (obj_ne_pre z₀.2 ha)
    · have hb : ∀ b, w.obj a ≠ .pre b := obj_ne_pre z₀.2 ha
      refine (U σ).isUnit_map h (leOfHom (w.map (homOfLE hja))) (fun e ↦ ?_) (fun b e ↦ ?_) hb
      · refine ((U σ).functor_obj_mem _ hb).elim (fun hm ↦ hl ?_) fun hm ↦ hr ?_ <;>
        · show _
          exact (congrArg (U σ).functor.obj e).symm ▸ hm
      · by_contra hne
        obtain ⟨i, hi⟩ : ∃ i, ∀ c, w.obj c ≠ .pre i := by
          by_contra hc
          push Not at hc
          obtain ⟨-, hpre⟩ := obj_eq_pre z₀.2 hc
          exact hne (CornerVertex.pre.inj (e.symm.trans (hpre j hj.le)) |>.trans
            (Fin.ext (by simpa using hj)))
        exact obj_ne_pre_of_missing z₀.2 hi hj.ge b e
  have cell : ∀ σ : κ, ∃ t : NerveSection (φ σ ≫ nerveMap G) F,
      (∀ {m : SimplexCategoryᵒᵖ} (z : (missingChains p : SSet).obj m),
        t.app z.1 = s.app ⟨_, hmiss σ z.1 z.2⟩) ∧
      ∀ z : (nerve (CornerVertex p)) _⦋1⦌, IsCornerChain z →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app z)) := fun σ ↦ by
    obtain ⟨κ', A, Kl, Kr, ψ', hA, hcover, hlift⟩ := hG (U σ).point
    let ψ : (U σ).functor ⋙ G ⋙ F ⟶ CornerVertex.proj p ⋙ (U σ).point.functor ⋙ G ⋙ F :=
      Functor.whiskerRight (U σ).toPointHom (G ⋙ F)
    have hψ : ∀ a : CornerVertex p, (∀ i, a = .pre i → i = Fin.last p) → IsIso (ψ.app a) := by
      intro a ha
      cases a with
      | pre i =>
        obtain rfl := ha i rfl
        show IsIso ((G ⋙ F).map ((ch σ).map (homOfLE (le_refl (Fin.last p)))))
        rw [show homOfLE (le_refl (Fin.last p)) = 𝟙 _ from rfl, (ch σ).map_id]
        infer_instance
      | left => exact inferInstanceAs (IsIso ((G ⋙ F).map (𝟙 _)))
      | right => exact inferInstanceAs (IsIso ((G ⋙ F).map (𝟙 _)))
      | mid => exact inferInstanceAs (IsIso ((G ⋙ F).map (𝟙 _)))
    let ι₀ : (missingChains p : SSet) ⟶ (P : SSet) :=
      Subfunctor.lift ((missingChains p).ι ≫ φ σ) (by
        rintro m - ⟨z, rfl⟩
        exact hmiss σ z.1 z.2)
    let s₀ : NerveSection ((missingChains p).ι ≫ 𝟙 _) ((U σ).functor ⋙ G ⋙ F) :=
      NerveSection.toComp (G₀ := (U σ).functor ⋙ G) (s.pullback ι₀)
    obtain ⟨t, ht, hte⟩ := exists_extension_corner ψ hψ hA hcover ψ' hlift s₀ fun z hz ↦ by
      let w : ComposableArrows (CornerVertex p) 1 := z.1
      replace hz : IsCornerEdge (rank (w.obj 0)) (rank (w.obj 1)) := hz
      have hlt : rank (w.obj 0) < rank (w.obj 1) := by
        rw [Fin.lt_def]
        rcases hz with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega
      have hb : ∀ b, w.obj 1 ≠ .pre b := fun b e ↦ by
        rcases hz with ⟨_, h₂⟩ | ⟨_, h₂⟩ <;>
        · rw [e] at h₂
          simp [rank] at h₂
          omega
      have ha : ∀ b, w.obj 0 = .pre b → b = Fin.last p := fun b e ↦ by
        rcases hz with ⟨h₁, _⟩ | ⟨h₁, _⟩ <;>
        · rw [e] at h₁
          simp [rank, Fin.ext_iff] at h₁ ⊢
          omega
      exact hs (ι₀.app _ z) ((U σ).isUnit_map h (leOfHom w.hom)
        (fun e ↦ hlt.ne (congrArg rank e)) ha hb)
    exact ⟨NerveSection.ofComp (G₀ := (U σ).functor ⋙ G) t, ht, hte⟩
  choose t ht hte using cell
  have hsplit : ∀ {m : SimplexCategoryᵒᵖ} (σ : κ) (z : (nerve (CornerVertex p)).obj m),
      (φ σ).app m z ∉ P.obj m →
        ∀ i, ∃ a, (z : ComposableArrows (CornerVertex p) m.unop.len).obj a = .pre i :=
    fun σ z hz i ↦ by
    by_contra hc
    push Not at hc
    exact hz (hmiss σ z ⟨i, hc⟩)
  have hcover : ∀ {m : SimplexCategoryᵒᵖ}, ∀ x ∈ Q.obj m,
      x ∈ P.obj m ∨ ∃ (σ : κ) (z : (nerve (CornerVertex p)).obj m), (φ σ).app m z = x :=
    fun {m} x hx ↦ by
    rcases hx with hx | ⟨l, y, g, hy, rfl⟩
    · exact Or.inl (Or.inl hx)
    let w : ComposableArrows E l := y.1
    by_cases hin : IsInsideFrom PL PR p w
    · exact Or.inl (Or.inr ⟨l, y, g, hin, rfl⟩)
    obtain ⟨j, hj, hl, hr⟩ : ∃ j : Fin (l + 1), (j : ℕ) = p ∧ ¬PL (w.obj j) ∧ ¬PR (w.obj j) := by
      by_contra hc
      push Not at hc
      exact hin (hy.isInsideFrom fun j hj ↦ or_iff_not_imp_left.2 (hc j hj))
    have hk : p ≤ l := hj ▸ Nat.le_of_lt_succ j.2
    let σ₀ : (nerve E) _⦋p⦌ := (nerve E).map (frontHom hk).op y.1
    have hlast : (σ₀ : ComposableArrows E p).right = w.obj j := congrArg w.obj (Fin.ext hj.symm)
    have hl' : ¬PL (σ₀ : ComposableArrows E p).right := hlast ▸ hl
    have hr' : ¬PR (σ₀ : ComposableArrows E p).right := hlast ▸ hr
    have hnd : σ₀ ∈ (nerve E).nonDegenerate p := NerveChain.mem_nonDegenerate_iff.2 fun i e ↦ by
      refine NerveChain.mem_nonDegenerate_iff.1 y.2 ⟨i, lt_of_lt_of_le i.2 hk⟩ ?_
      refine Eq.trans (NerveChain.map_arrow w (a' := (frontHom hk).toOrderHom i.castSucc)
        (b' := (frontHom hk).toOrderHom i.succ) (Fin.ext rfl) (Fin.ext rfl) _
        (homOfLE ((frontHom hk).toOrderHom.monotone (Fin.castSucc_le_succ i)))) (e.trans ?_)
      exact congrArg (fun a ↦ Arrow.mk (𝟙 (w.obj a))) (Fin.ext rfl)
    obtain ⟨L, R, M, ηL, ηR, gL, gR, h₁, h₂, h₃, h₄⟩ := h.exists_units hl' hr'
    let V : Units PL PR (σ₀ : ComposableArrows E p).right :=
      ⟨L, R, M, ηL, ηR, gL, gR, h₁, h₂, h₃, h₄, hl', hr'⟩
    by_cases hσS : σ₀ ∈ S.obj (op ⦋p⦌)
    · refine Or.inl (Or.inl (S.map g.op ?_))
      obtain ⟨z, hz, hpre⟩ := V.exists_map_eq h hk rfl hy
      have hznd : (z : (nerve (CornerVertex p)) _⦋l⦌) ∈ (nerve _).nonDegenerate l :=
        NerveChain.mem_nonDegenerate_iff.2 fun i e ↦ NerveChain.mem_nonDegenerate_iff.1 y.2 i (by
          have e' := congrArg V.functor.mapArrow.obj e
          have hstep : NerveChain.step w i =
              Arrow.mk (V.functor.map (z.map (homOfLE (Fin.castSucc_le_succ i)))) :=
            congrArg (fun c : ComposableArrows E l ↦ NerveChain.step c i) hz.symm
          exact hstep.trans (e'.trans ((congrArg Arrow.mk (V.functor.map_id _)).trans
            (congrArg (fun c : ComposableArrows E l ↦ Arrow.mk (𝟙 (c.obj i.castSucc))) hz))))
      have := V.map_mem_of_front h hS hnd hσS hznd fun i ↦
        ⟨⟨i, by have : (i : ℕ) < p + 1 := i.isLt; omega⟩,
          (hpre _ (Nat.le_of_lt_succ i.2)).trans rfl⟩
      exact (congrArg (fun c : ComposableArrows E l ↦
        (c : (nerve E) _⦋l⦌) ∈ S.obj (op ⦋l⦌)) hz).mp this
    · let σ : κ := ⟨⟨σ₀, hnd⟩, hl', hr', hσS⟩
      obtain ⟨z, hz, -⟩ := (U σ).exists_map_eq h hk rfl hy
      exact Or.inr ⟨σ, (nerve (CornerVertex p)).map g.op z,
        congrArg ((nerve E).map g.op) hz⟩
  obtain ⟨t', ht', ht'σ⟩ := NerveSection.exists_attach (p := nerveMap G) (F := F) φ
    (P := P) (Q := Q)
    (stage_mono S fun _ _ hx ↦ hx.isTailed) hmemQ
    hcover
    s t
    (fun σ {m} z hz ↦ by
      by_cases hzm : z ∈ (missingChains p).obj m
      · exact ht σ ⟨z, hzm⟩
      exfalso
      obtain ⟨l, f, hf, z₀, rfl⟩ :
          ∃ (l : ℕ) (f : ⦋m.unop.len⦌ ⟶ ⦋l⦌) (_ : Epi f)
            (z₀ : (nerve (CornerVertex p)).nonDegenerate l),
            z = (nerve (CornerVertex p)).map f.op z₀.1 :=
        (nerve (CornerVertex p)).exists_nonDegenerate z
      have hcov : ∀ i, ∃ a, (z₀.1 : ComposableArrows (CornerVertex p) l).obj a = .pre i :=
          fun i ↦ by
        by_contra hc
        push Not at hc
        exact hzm ((missingChains p).map f.op ⟨i, hc⟩)
      have := isSplitEpi_of_epi f
      have himg : ((φ σ).app _ z₀.1 : (nerve E) _⦋l⦌) ∈ P.obj _ :=
        (congrArg (· ∈ P.obj (op ⦋l⦌))
          ((NatTrans.naturality_apply (φ σ) (section_ f).op _).symm.trans
          (congrArg ((φ σ).app _) (map_section_map f z₀.1)))).mp (P.map (section_ f).op hz)
      obtain ⟨hk, hpre⟩ := obj_eq_pre z₀.2 hcov
      rcases (mem_stage_iff S (isFaceClosed_isInsideFrom p)
        ((U σ).map_mem_nonDegenerate h σ.1.2 z₀.2 hcov)).1 himg with hin | hin
      · exact σ.2.2.2 ((congrArg (· ∈ S.obj (op ⦋p⦌)) ((U σ).front_map hk hpre)).mp
          (S.map (frontHom hk).op hin))
      · have := hin ⟨p, Nat.lt_succ_of_le hk⟩ le_rfl
        rw [show ((z₀.1 : ComposableArrows (CornerVertex p) l) ⋙ (U σ).functor).obj
          ⟨p, Nat.lt_succ_of_le hk⟩ = (ch σ).right from
          congrArg (U σ).obj (hpre _ le_rfl)] at this
        exact this.elim σ.2.1 σ.2.2.1)
    (fun σ σ' {m} z z' e hz ↦ by
      obtain ⟨l, f, hf, z₀, rfl⟩ :
          ∃ (l : ℕ) (f : ⦋m.unop.len⦌ ⟶ ⦋l⦌) (_ : Epi f)
            (z₀ : (nerve (CornerVertex p)).nonDegenerate l),
            z = (nerve (CornerVertex p)).map f.op z₀.1 :=
        (nerve (CornerVertex p)).exists_nonDegenerate z
      obtain ⟨l', f', hf', z₀', rfl⟩ :
          ∃ (l' : ℕ) (f' : ⦋m.unop.len⦌ ⟶ ⦋l'⦌) (_ : Epi f')
            (z₀' : (nerve (CornerVertex p)).nonDegenerate l'),
            z' = (nerve (CornerVertex p)).map f'.op z₀'.1 :=
        (nerve (CornerVertex p)).exists_nonDegenerate z'
      have hcov : ∀ i, ∃ a, (z₀.1 : ComposableArrows (CornerVertex p) l).obj a = .pre i := fun i ↦
        (hsplit σ _ hz i).elim fun a ha ↦ ⟨_, ha⟩
      have hcov' : ∀ i, ∃ a, (z₀'.1 : ComposableArrows (CornerVertex p) l').obj a = .pre i :=
          fun i ↦
        (hsplit σ' _ ((congrArg (· ∉ P.obj m) e).mp hz) i).elim fun a ha ↦ ⟨_, ha⟩
      let x : (nerve E).obj (op m.unop) := (φ σ).app m ((nerve (CornerVertex p)).map f.op z₀.1)
      have hy : x = (nerve E).map f.op ((φ σ).app _ z₀.1) :=
        NatTrans.naturality_apply (φ σ) f.op z₀.1
      have hy' : x = (nerve E).map f'.op ((φ σ').app _ z₀'.1) :=
        e.trans (NatTrans.naturality_apply (φ σ') f'.op z₀'.1)
      let y : (nerve E).nonDegenerate l := ⟨_, (U σ).map_mem_nonDegenerate h σ.1.2 z₀.2 hcov⟩
      let y' : (nerve E).nonDegenerate l' := ⟨_, (U σ').map_mem_nonDegenerate h σ'.1.2 z₀'.2 hcov'⟩
      obtain rfl := (nerve E).unique_nonDegenerate_dim (n := m.unop.len) x f y hy f' y' hy'
      obtain rfl := (nerve E).unique_nonDegenerate_map (n := m.unop.len) x f y hy f' y' hy'
      obtain ⟨hσ, hzz⟩ := Units.map_injective h (U σ) (U σ') z₀.2 z₀'.2 hcov hcov'
        (congrArg Subtype.val
          ((nerve E).unique_nonDegenerate_simplex (n := m.unop.len) x f y hy f y' hy'))
      obtain rfl : σ = σ' := Subtype.ext (Subtype.ext hσ)
      obtain rfl : z₀ = z₀' := Subtype.ext hzz
      rfl)
  refine ⟨t', ht', fun ⟨e, he⟩ hu ↦ ?_⟩
  by_cases heP : e ∈ P.obj _
  · exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' (s.app ⟨e, heP⟩))
      (ht' ⟨e, heP⟩).symm (hs ⟨e, heP⟩ hu)
  obtain ⟨σ, z, rfl⟩ := (hcover e he).resolve_left heP
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' ((t σ).app z)) (ht'σ σ z).symm
    (hte σ z ?_)
  let w : ComposableArrows (CornerVertex p) 1 := z
  obtain ⟨a, ha⟩ := hsplit σ z heP (Fin.last p)
  -- the target of a unit lies in one of the pieces
  have htgt : PL ((U σ).obj (w.obj 1)) ∨ PR ((U σ).obj (w.obj 1)) := by
    rcases hu with ⟨-, hu⟩ | ⟨-, hu⟩ | ⟨-, hu⟩
    exacts [Or.inl hu.1, Or.inr hu.1, Or.inl hu.1.1]
  have h₁ : ∀ b, w.obj 1 = .pre b → b ≠ Fin.last p := fun b e hb ↦ by
    rw [e, hb] at htgt
    exact htgt.elim σ.2.1 σ.2.2.1
  obtain rfl : a = 0 := by
    fin_cases a
    · rfl
    · exact absurd rfl (h₁ _ ha)
  refine Or.inl ⟨?_, ?_⟩
  · show (rank (w.obj 0) : ℕ) = p
    rw [show w.obj 0 = .pre (Fin.last p) from ha]
    rfl
  · show p < (rank (w.obj 1) : ℕ)
    have hle := Fin.le_def.1 (leOfHom w.hom).1
    rw [show w.left = .pre (Fin.last p) from ha] at hle
    cases hb : w.obj 1 with
    | pre b =>
      rw [show w.right = .pre b from hb] at hle
      exact absurd (le_antisymm (Fin.le_last b) (Fin.le_def.2 hle)) (h₁ b hb)
    | left => simp [rank]
    | right => simp [rank]
    | mid => simp [rank]

end Canon.IsReflectiveCut
