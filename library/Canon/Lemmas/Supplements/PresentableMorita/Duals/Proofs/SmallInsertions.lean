import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.FinalOverZero
import Canon.Lemmas.InfinityCat.UnitalLifts.UnitSlice
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SmallAdjoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.TensorCubes

/-!
# Insertions of small objects

Let a family of presentable infinity-categories consist of presheaves on small ones and of one more
member `L`.  Small objects of the former give a functor from `L` to the tensor product of the
family.  It has a right adjoint that is natural in `L`.

## Main results

* `Supplements.PrLModel.hasAdjointAt_of_small`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

/-- A triangle of pointed finite sets is given by two sides. -/
theorem NFin.ext_two {σ τ : NFin.{u} _⦋2⦌} (h₂ : NFin.{u}.δ 2 σ = NFin.{u}.δ 2 τ)
    (h₀ : NFin.{u}.δ 0 σ = NFin.{u}.δ 0 τ) : σ = τ :=
  nerve_ext_two h₂ h₀

/-- The long edge of a triangle with a degenerate last edge. -/
theorem NFin.δ_one_of_last (τ : NFin.{u} _⦋2⦌) {s : NFin.{u} _⦋0⦌}
    (h : NFin.{u}.δ 0 τ = NFin.{u}.σ 0 s) : NFin.{u}.δ 1 τ = NFin.{u}.δ 2 τ := by
  have h₀ : NFin.{u}.δ 0 (NFin.{u}.δ 2 τ) = s :=
    (NFin.{u}.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) τ).trans
      ((congrArg _ h).trans (NFin.{u}.δ_comp_σ_succ_apply (0 : Fin 1) s))
  have e : τ = NFin.{u}.σ 1 (NFin.{u}.δ 2 τ) := NFin.ext_two
    (NFin.{u}.δ_comp_σ_succ_apply (1 : Fin 2) _).symm (h.trans ((congrArg _ h₀.symm).trans
      (NFin.{u}.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) (Fin.zero_le _) _).symm))
  exact (congrArg (NFin.{u}.δ 1) e).trans (NFin.{u}.δ_comp_σ_self_apply (1 : Fin 2) _)

/-- The long edge of a triangle with a degenerate first edge. -/
theorem NFin.δ_one_of_first (τ : NFin.{u} _⦋2⦌) {s : NFin.{u} _⦋0⦌}
    (h : NFin.{u}.δ 2 τ = NFin.{u}.σ 0 s) : NFin.{u}.δ 1 τ = NFin.{u}.δ 0 τ := by
  have h₀ : NFin.{u}.δ 1 (NFin.{u}.δ 0 τ) = s :=
    (NFin.{u}.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) τ).symm.trans
      ((congrArg _ h).trans (NFin.{u}.δ_comp_σ_self_apply (0 : Fin 1) s))
  have e : τ = NFin.{u}.σ 0 (NFin.{u}.δ 0 τ) := NFin.ext_two
    (h.trans ((congrArg _ h₀.symm).trans
      (NFin.{u}.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) _).symm))
    (NFin.{u}.δ_comp_σ_self_apply (0 : Fin 2) _).symm
  exact (congrArg (NFin.{u}.δ 1) e).trans (NFin.{u}.δ_comp_σ_succ_apply (0 : Fin 2) _)

/-- Edges over the same arrow. -/
theorem arrowBelow_congr {X : SSet.{u}} {p : X ⟶ NFin.{u}} {a b : X _⦋0⦌} {e e' : Edge a b}
    (h : p.app _ e.edge = p.app _ e'.edge) :
    arrowBelow (D := FinPtd.{u}) p e = arrowBelow (D := FinPtd.{u}) p e' :=
  congrArg nerve.homEquiv (Edge.ext h)

end InfinityCat

namespace Supplements.PrLModel

open InfinityCat

attribute [local instance] TwoCells.homCategoryQCat InfinityCat.Adjunction.quasicategory_obj

variable {S : PrLModel} {n : ℕ}

/-- **Small objects have good right adjoints.**  Let the arrow `e = χ ≫ ε` from `L` to a family have
at the entry `k` a small object `w`.  Then the entry `k` of `ε` has a right adjoint that keeps small
colimits. -/
theorem hasAdjointAt_of_small (F : PresheafFunctor S.proj S.toPrL) {k : Fin n}
    {L R B : S.V _⦋0⦌} {χ : Edge L R} {ε : Edge R B} {e : Edge L B} (t : Edge.CompStruct χ ε e)
    (hχ : IsCoCartesianEdge S.proj χ.edge) (hε : S.proj.app _ ε.edge = NFin.{1}.σ 0 (NFin.pt n))
    {o y : CatInftyTimes.{0} _⦋0⦌} (ho : CatInftyTimes.proj.app _ o = NFin.pt 0)
    (hy : CatInftyTimes.proj.app _ y = NFin.pt 1) (w : Edge o y)
    {r' : Edge B (F.functor.app _ y)} (hr' : S.proj.app _ r'.edge = (NFin.rho n k).edge)
    (hrc' : IsCoCartesianEdge S.proj r'.edge) {u₁ : Edge L (F.functor.app _ o)}
    {g : Edge L (F.functor.app _ y)} (a : Edge.CompStruct e r' g)
    (b : Edge.CompStruct u₁ (w.map F.functor) g) :
    S.HasAdjointAt k ε.edge ∧ ∃ (v : S.V _⦋0⦌) (r : Edge R v) (o' : S.V _⦋0⦌) (u : Edge o' v)
      (u₁ : Edge L o'), S.proj.app _ r.edge = (NFin.rho n k).edge ∧ IsCoCartesianEdge S.proj r.edge
        ∧
        S.proj.app _ o' = NFin.pt 0 ∧ IsCoCartesianEdge S.proj u.edge ∧
          HomotopyCategory.homMk χ.toTruncated ≫ HomotopyCategory.homMk r.toTruncated =
            HomotopyCategory.homMk u₁.toTruncated ≫ HomotopyCategory.homMk u.toTruncated := by
  have hS := S.isSymmetricMonoidal.isCoCartesianFibration
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory S.V :=
    have := hS.1
    quasicategory_of_innerFibration S.proj
  have hF {m : SimplexCategoryᵒᵖ} (z : CatInftyTimes.{0}.obj m) :
      S.proj.app m (F.functor.app m z) = CatInftyTimes.proj.app m z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app F.functor_proj m) z
  have qo : S.proj.app _ (F.functor.app _ o) = NFin.pt 0 := (hF o).trans ho
  -- the unit
  obtain ⟨u, hu, hup, huc⟩ := hS.2 (F.functor.app _ o) (NFin.fold 0).edge
    ((NFin.fold 0).src_eq.trans qo.symm)
  let u' : Edge (F.functor.app _ o) (S.V.δ 0 u) := Edge.mk u hu rfl
  have hw : S.proj.app _ (w.map F.functor).edge = (NFin.fold 0).edge := by
    refine NFin.edge_ext_of_src_zero ?_ ?_ (NFin.fold 0).src_eq
    · rw [← δ_naturality_apply, (w.map F.functor).tgt_eq, hF, hy]
      exact (NFin.fold 0).tgt_eq.symm
    · rw [← δ_naturality_apply, (w.map F.functor).src_eq, qo]
  obtain ⟨T, T₂, T₁, hT⟩ := huc.exists_two_simplex (w.map F.functor).edge
    ((w.map F.functor).src_eq.trans hu.symm) (NFin.{1}.σ 1 (NFin.fold 0).edge)
    ((NFin.{1}.δ_comp_σ_succ_apply (1 : Fin 2) _).trans hup.symm)
    ((NFin.{1}.δ_comp_σ_self_apply (1 : Fin 2) _).trans hw.symm)
  let c : Edge (S.V.δ 0 u) (F.functor.app _ y) := Edge.mk (S.V.δ 0 T)
    ((S.V.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) T).symm.trans
      (congrArg _ T₂)) ((S.V.δ_comp_δ_self_apply (i := (0 : Fin 2)) T).trans
        ((congrArg _ T₁).trans (w.map F.functor).tgt_eq))
  have hc : S.proj.app _ c.edge = NFin.{1}.σ 0 (NFin.pt 1) := by
    refine (δ_naturality_apply S.proj 0 T).trans ((congrArg _ hT).trans ?_)
    exact (NFin.{1}.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) (Fin.zero_le _) _).trans
      (congrArg (NFin.{1}.σ 0) (NFin.fold 0).tgt_eq)
  have s₁ : Edge.CompStruct u' c (w.map F.functor) := Edge.CompStruct.mk T T₂ rfl T₁
  obtain ⟨G, hG, hG'⟩ := PrLModel.exists_adjunction_of_small F w ho hy u' huc hup c hc s₁
  -- the entry of the source
  obtain ⟨m, hm⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk u₁.toTruncated ≫
    HomotopyCategory.homMk u'.toTruncated)
  obtain ⟨tm⟩ := (TwoCells.nonempty_compStruct_iff u₁ u' m).2 hm.symm
  have hmc : IsCoCartesianEdge S.proj m.edge := by
    rw [← tm.d₁]
    exact IsCoCartesianEdge.long_of_triangle hS.1 tm.simplex
      (tm.d₂.symm ▸ S.isSymmetricMonoidal.isCoCartesianEdge_of_target_zero (by rw [u₁.tgt_eq, qo]))
      (tm.d₀.symm ▸ huc)
  have e₁ : S.proj.app _ e.edge = S.proj.app _ χ.edge := by
    rw [← t.d₁, ← t.d₂, δ_naturality_apply, δ_naturality_apply]
    exact NFin.δ_one_of_last _ ((δ_naturality_apply S.proj 0 _).symm.trans
      ((congrArg _ t.d₀).trans hε))
  have e₂ : S.proj.app _ g.edge = S.proj.app _ m.edge := by
    rw [← b.d₁, ← tm.d₁, δ_naturality_apply, δ_naturality_apply]
    refine congrArg (NFin.{1}.δ 1) (NFin.ext_two ?_ ?_)
    · rw [← δ_naturality_apply, ← δ_naturality_apply, b.d₂, tm.d₂]
    · rw [← δ_naturality_apply, ← δ_naturality_apply, b.d₀, tm.d₀, hw]
      exact hup.symm
  obtain ⟨Q, Q₂, Q₁, hQ⟩ := hχ.exists_two_simplex m.edge (m.src_eq.trans χ.src_eq.symm)
    (S.proj.app _ a.simplex) (by rw [← δ_naturality_apply, a.d₂, e₁])
    (by rw [← δ_naturality_apply, a.d₁, e₂])
  let r : Edge R (S.V.δ 0 u) := Edge.mk (S.V.δ 0 Q)
    ((S.V.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) Q).symm.trans
      ((congrArg _ Q₂).trans χ.tgt_eq)) ((S.V.δ_comp_δ_self_apply (i := (0 : Fin 2)) Q).trans
        ((congrArg _ Q₁).trans m.tgt_eq))
  have sr : Edge.CompStruct χ r m := Edge.CompStruct.mk Q Q₂ rfl Q₁
  have hr : S.proj.app _ r.edge = (NFin.rho n k).edge := by
    refine (δ_naturality_apply S.proj 0 Q).trans ((congrArg _ hQ).trans ?_)
    rw [← δ_naturality_apply, a.d₀, hr']
  have hrc : IsCoCartesianEdge S.proj r.edge :=
    IsCoCartesianEdge.second_of_triangle hS.1 Q (Q₂.symm ▸ hχ) (Q₁.symm ▸ hmc)
  -- the two composites agree
  obtain ⟨s, hs⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk r.toTruncated ≫
    HomotopyCategory.homMk c.toTruncated)
  obtain ⟨s', hs'⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk ε.toTruncated ≫
    HomotopyCategory.homMk r'.toTruncated)
  obtain ⟨ts⟩ := (TwoCells.nonempty_compStruct_iff r c s).2 hs.symm
  obtain ⟨ts'⟩ := (TwoCells.nonempty_compStruct_iff ε r' s').2 hs'.symm
  have hss : S.proj.app _ s.edge = S.proj.app _ s'.edge := by
    rw [← ts.d₁, ← ts'.d₁, δ_naturality_apply, δ_naturality_apply]
    refine (NFin.δ_one_of_last _ ((δ_naturality_apply S.proj 0 _).symm.trans
      ((congrArg _ ts.d₀).trans hc))).trans (Eq.trans ?_ (NFin.δ_one_of_first _
        ((δ_naturality_apply S.proj 2 _).symm.trans ((congrArg _ ts'.d₂).trans hε))).symm)
    rw [← δ_naturality_apply, ← δ_naturality_apply, ts.d₂, ts'.d₀, hr, hr']
  have key := hχ.eq_of_comp_eq (r := s) (r' := s') (arrowBelow_congr hss) (by
    rw [hs, hs', ← Category.assoc, ← Category.assoc, (TwoCells.nonempty_compStruct_iff _ _ _).1
      ⟨sr⟩,
      (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩, (TwoCells.nonempty_compStruct_iff _ _ _).1
        ⟨a⟩,
      hm, Category.assoc, (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s₁⟩]
    exact (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨b⟩)
  refine ⟨⟨R, B, _, _, ε, r, r', c, s, rfl, ⟨ts⟩,
    (TwoCells.nonempty_compStruct_iff ε r' s).2 (hs'.symm.trans key.symm), ⟨hr, hrc⟩, ⟨hr', hrc'⟩,
    G, hG, hG'⟩, _, r, _, u', u₁, hr, hrc, qo, huc, ?_⟩
  exact ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨sr⟩).trans hm

end Supplements.PrLModel

end
