import Canon.DerivedGeometry.AmpleSheaf
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.PointwiseTensor.Existence
import Canon.Lemmas.SatakeTheory.Existence.OperationSquares
import Canon.Lemmas.SatakeTheory.Existence.PairedUniversal

/-!
# The pointwise tensor product is the tensor product of sheaves

Let the modules of two quasi-coherent sheaves be given as a family of pairs over the dg points of a
prestack.  Their pointwise tensor product consists of the modules of the tensor product of the two
sheaves.

## Main results

* `SatakeTheory.exists_operationEdge`: an operation on values is one on sections.
* `SatakeTheory.isTensorOf_of_pointwise`
-/

universe u w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral InfinityCat.PointwiseTensor

noncomputable section

namespace SatakeTheory

section Operation

variable {B E K Y : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {b : Y ⟶ B ⊗ NFin.{w}}
  {α : double.{w} ⟶ 𝟭 FinPtd.{w}} {d₀ d₁ : Y ⟶ E} {d : Y ⊗ Δ[1] ⟶ E} {z : K ⟶ Y}
  {m : NFin.{w} _⦋0⦌} (hz : z ≫ b = lift a (SSet.const m))

include hz in
/-- The base of points along a space. -/
theorem fst_comp_base (L : SSet.{w}) :
    (fst K L ≫ z) ≫ b = K ◁ (SSet.const m : L ⟶ NFin.{w}) ≫ a ▷ NFin.{w} := by
  rw [Category.assoc, hz]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp
  · simp only [Category.assoc, lift_snd, whiskerRight_snd, whiskerLeft_snd, SSet.comp_const]

variable (hd : IsOperation p b α d₀ d₁ d)
  (h₀ : ∀ e : K _⦋1⦌, IsCoCartesianEdge p (d₀.app _ (z.app _ e)))
  (h₁ : ∀ e : K _⦋1⦌, IsCoCartesianEdge p (d₁.app _ (z.app _ e)))

include hz h₀ in
/-- The values before the operation, at one point of the base. -/
theorem isSectionFamily_pointStart (hd₀ : d₀ ≫ p = b ≫ doubleMap B) :
    IsSectionFamily p a ((SSet.const m : (Δ[0] : SSet.{w}) ⟶ NFin.{w}) ≫
      (nerveMap double.{w} : NFin.{w} ⟶ NFin.{w})) ((fst K Δ[0] ≫ z) ≫ d₀) :=
  isSectionFamily_start hd₀ (fst_comp_base hz _) fun e _ => h₀ e

include hz h₁ in
/-- The values after the operation, at one point of the base. -/
theorem isSectionFamily_point (hd₁ : d₁ ≫ p = b) :
    IsSectionFamily p a (SSet.const m : (Δ[0] : SSet.{w}) ⟶ NFin.{w}) ((fst K Δ[0] ≫ z) ≫ d₁) where
  comp := by rw [Category.assoc, hd₁, fst_comp_base hz]
  isCoCartesianEdge e _ := h₁ e

include h₀ h₁ in
/-- **An operation on the values is an operation on sections.** -/
theorem exists_operationEdge [Quasicategory B] (hp : IsCoCartesianFibration p) :
    ∃ e : Edge (SSet.yonedaEquiv (isSectionFamily_pointStart hz h₀ hd.start_comp).value)
        (SSet.yonedaEquiv (isSectionFamily_point hz h₁ hd.finish_comp).value),
      IsCoCartesianEdge (coCartesianSectionsProj p (a ▷ NFin.{w})) e.edge ∧
        (coCartesianSectionsProj p (a ▷ NFin.{w})).app _ e.edge =
          SSet.yonedaEquiv (lift (SSet.const m) (𝟙 Δ[1]) ≫ nerveHomotopy α) := by
  have F := isSectionFamily_operation hd (fst_comp_base hz Δ[1]) (𝟙 _) (fun e _ => h₀ e)
    fun e _ => h₁ e
  refine ⟨Edge.mk (SSet.yonedaEquiv F.value) ?_ ?_, ?_, ?_⟩
  · refine (LanglandsSpectral.δ_one_yonedaEquiv _).trans (congrArg SSet.yonedaEquiv ?_)
    rw [← IsSectionFamily.value_whiskerLeft]
    have h := whiskerLeft_operation_zero (K := K) (ν := SSet.const m) hd (Θ := fst K Δ[1] ≫ z) (𝟙 _)
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{w}) ⟶ _)
      (Category.comp_id _)
    exact IsSectionFamily.value_congr _ _ h.1 h.2
  · refine (LanglandsSpectral.δ_zero_yonedaEquiv _).trans (congrArg SSet.yonedaEquiv ?_)
    rw [← IsSectionFamily.value_whiskerLeft]
    have h := whiskerLeft_operation_one (K := K) (ν := SSet.const m) hd (Θ := fst K Δ[1] ≫ z) (𝟙 _)
      (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{w}) ⟶ _)
      (Category.comp_id _)
    exact IsSectionFamily.value_congr _ _ h.1 h.2
  · have := quasicategory_tensor_NFin B
    refine (hp.isCoCartesianEdge_familiesProj_iff _).2 fun v => ?_
    have hu := congrArg (fun r => r.app (op ⦋1⦌) (K.σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1])))
      F.uncurry_value
    rw [uncurry_eq_familiesMap] at hu
    refine Eq.mpr (congrArg (IsCoCartesianEdge p) hu) ?_
    refine (congrArg (IsCoCartesianEdge p) ?_).mp (hd.component (z.app _ v))
    exact congrArg (fun z => d.app (op ⦋1⦌) (z, SSet.yonedaEquiv (𝟙 Δ[1])))
      ((InfinityCat.const_app_one (A := (Δ[1] : SSet.{w})) (z.app _ v)
        (SSet.yonedaEquiv (𝟙 Δ[1]))).trans (σ_naturality_apply z 0 v).symm)
  · exact (SSet.yonedaEquiv_comp F.value _).symm.trans (congrArg SSet.yonedaEquiv F.value_proj)

end Operation

section Sheaves

open DerivedGeometry Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {P : Prestack k}

/-- A section with the modules of a sheaf is the sheaf. -/
theorem yonedaEquiv_value_eq
    {T : (dgPoints P : SSet.{u + 1}) ⊗ (Δ[0] : SSet.{u + 1}) ⟶ moduleFamily k}
    (h : IsSectionFamily (moduleFamilyProj k) (dgPoints.algebra P)
      (SSet.const (NFin.pt.{u + 1} 1) : (Δ[0] : SSet.{u + 1}) ⟶ _) T)
    {x : (QCoh P : SSet.{u + 1}) _⦋0⦌} (hx : T = fst _ _ ≫ sectionMap P x) :
    SSet.yonedaEquiv h.value = x.1 := by
  have hs : sectionMap P x = lift (𝟙 _) (SSet.const x.1) ≫ familiesMap (moduleFamilyProj k)
      (dgPoints.algebra P ▷ NFin.{u + 1}) := sectionMap_eq x
  have e : h.value = SSet.const x.1 := by
    refine coCartesianSections_hom_ext ?_ ?_
    · refine h.uncurry_value.trans (Eq.trans ?_ (uncurry_eq_familiesMap _).symm)
      rw [hx, hs]
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, Category.comp_id]
        exact (whiskerLeft_fst _ _).symm
      · rw [Category.assoc, lift_snd, SSet.comp_const]
        exact ((whiskerLeft_snd _ _).trans (SSet.comp_const _ _)).symm
    · refine h.value_proj.trans ((congrArg SSet.const ?_).trans (SSet.const_comp _ _).symm)
      exact ((vertex_mem_fibre_iff (qcohProj P) _ x.1).1 x.2).symm
  exact (congrArg SSet.yonedaEquiv (e.trans (SSet.yonedaEquiv_symm_zero x.1).symm)).trans
    (Equiv.apply_symm_apply _ _)

/-- **The pointwise tensor product of the modules of two sheaves** is that of their product. -/
theorem isTensorOf_of_pointwise (τ : PointwiseTensor (moduleFamilyProj k))
    {x y t : (QCoh P : SSet.{u + 1}) _⦋0⦌}
    {z : (dgPoints P : SSet.{u + 1}) ⟶ Limits.pullback (moduleFamilyProj k) (moduleFamilyProj k)}
    (hx : z ≫ pullback.fst _ _ = sectionMap P x) (hy : z ≫ pullback.snd _ _ = sectionMap P y)
    (ht : z ≫ τ.map = sectionMap P t) (hp : IsCoCartesianFibration (moduleFamilyProj k))
    [Quasicategory (DGAlgebra k)] : IsTensorOf (qcohProj P) ![x.1, y.1] t.1 := by
  have hz : z ≫ pairsProj (moduleFamilyProj k) =
      lift (dgPoints.algebra P) (SSet.const (NFin.pt.{u + 1} 1)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ moduleFamilyProj k) hx).trans
      (sectionMap_proj x))
  have h₀ : ∀ e : (dgPoints P : SSet.{u + 1}) _⦋1⦌,
      IsCoCartesianEdge (moduleFamilyProj k) (τ.pair.app _ (z.app _ e)) := fun e =>
    τ.isCoCartesianEdge_pair _
      ((congrArg (fun s => IsCoCartesianEdge (moduleFamilyProj k) (s.app _ e)) hx).mpr
        (isCoCartesianEdge_sectionMap x e))
      ((congrArg (fun s => IsCoCartesianEdge (moduleFamilyProj k) (s.app _ e)) hy).mpr
        (isCoCartesianEdge_sectionMap y e))
  have key : ∀ {α d₁ d} {v : (QCoh P : SSet.{u + 1}) _⦋0⦌}
      (hd : IsOperation (moduleFamilyProj k) (pairsProj _) α τ.pair d₁ d)
      (hv : z ≫ d₁ = sectionMap P v), ∃ e : Edge (SSet.yonedaEquiv
        (isSectionFamily_pointStart hz h₀ τ.isOperation_first.start_comp).value) v.1,
      IsCoCartesianEdge (qcohProj P) e.edge ∧ (qcohProj P).app _ e.edge =
        SSet.yonedaEquiv (lift (SSet.const (NFin.pt.{u + 1} 1)) (𝟙 Δ[1]) ≫ nerveHomotopy α) := by
    intro α d₁ d v hd hv
    have h₁ : ∀ e : (dgPoints P : SSet.{u + 1}) _⦋1⦌,
        IsCoCartesianEdge (moduleFamilyProj k) (d₁.app _ (z.app _ e)) := fun e =>
      (congrArg (fun s => IsCoCartesianEdge (moduleFamilyProj k) (s.app _ e)) hv).mpr
        (isCoCartesianEdge_sectionMap v e)
    obtain ⟨e, he⟩ := exists_operationEdge hz hd h₀ h₁ hp
    have hw : SSet.yonedaEquiv (isSectionFamily_point hz h₁ hd.finish_comp).value = v.1 :=
      yonedaEquiv_value_eq _ ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) hv))
    exact ⟨e.ofEq rfl hw, he⟩
  have hc : ∀ j : Fin 2, SSet.yonedaEquiv (lift (SSet.const (NFin.pt.{u + 1} 1)) (𝟙 Δ[1]) ≫
      nerveHomotopy (copy.{u + 1} j)) = (NFin.rho.{u + 1} 2 j).edge := fun j =>
    (component_nerveHomotopy (copy j) (FinPtd.of 1)).trans
      (congrArg ComposableArrows.mk₁ (copy_app_one j))
  obtain ⟨e₀, h, h'⟩ := key τ.isOperation_first hx
  obtain ⟨e₁, h₁, h₁'⟩ := key τ.isOperation_second hy
  obtain ⟨e, he, he'⟩ := key τ.isOperation_product ht
  refine ⟨_, Fin.forall_fin_two.2 ⟨⟨e₀, h, h'.trans (hc 0)⟩, ⟨e₁, h₁, h₁'.trans (hc 1)⟩⟩, e, he,
    he'.trans ((component_nerveHomotopy fold (FinPtd.of 1)).trans
      (congrArg ComposableArrows.mk₁ (funext fun _ => congrArg some
        (Subsingleton.elim (α := Fin 1) _ _))))⟩

end Sheaves

end SatakeTheory

end
