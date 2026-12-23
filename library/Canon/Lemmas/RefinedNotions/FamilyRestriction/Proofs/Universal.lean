import Canon.InfinityCat.PresentableTensor.Proofs.UniversalArrow
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.LanglandsSpectral.SL.CoreflectionMaps

/-!
# CoCartesian edges out of the fibre over an initial object are universal arrows

Let `q : X ⟶ S` be an inner fibration and `c` an object over an initial object of `S`.  A
coCartesian edge from `c` to an object of the fibre over `A` is a universal arrow to this fibre.
If restriction `U` to the fibre over the initial object is given by Cartesian edges, then the
restricted edge is a universal arrow for `U` on the fibre over `A`.

## Main results

* `RefinedNotions.isUniversalArrow_fibre_ι`
* `RefinedNotions.isUniversalArrow_map_coreflection`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace RefinedNotions

variable {X S : SSet.{u}} [Quasicategory X] {q : X ⟶ S} [InnerFibration q]

/-- **A coCartesian edge out of an object over an initial one is universal** for the inclusion of
the fibre of its target. -/
theorem isUniversalArrow_fibre_ι {c : X _⦋0⦌} (hc : IsStronglyInitial (q.app _ c)) {A : S _⦋0⦌}
    {d : (fibre q A : SSet.{u}) _⦋0⦌} {η : Edge c ((fibre q A).ι.app _ d)}
    (hη : IsCoCartesianEdge q η.edge) : IsUniversalArrow (fibre q A).ι η := by
  have := quasicategory_fibre q A
  refine underObjects.isUniversalArrow_of_isStronglyInitial fun n σ hσ => ?_
  let H := underObjects.homotopy σ
  have h₀ : ι₀ ≫ H = SSet.const c := (underObjects.homotopy_ends σ).1
  have h₁ : ι₁ ≫ H = (σ ≫ underObjects.base _ c) ≫ (fibre q A).ι := (underObjects.homotopy_ends σ).2
  let σ' : (∂Δ[n + 1] : SSet.{u}) ⟶ underObjects (𝟙 S) (q.app _ c) :=
    underObjects.mk (SSet.const A) (H ≫ q) (by rw [← Category.assoc, h₀, const_comp])
      (by rw [← Category.assoc, h₁, Category.assoc, fibre_ι_comp, comp_const, Category.comp_id])
  have := underObjects.trivialFibrations_base_of_isStronglyInitial hc ∂Δ[n + 1].ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq σ' ∂Δ[n + 1].ι (underObjects.base (𝟙 S) (q.app _ c)) (SSet.const A) :=
    ⟨by rw [underObjects.mk_base, comp_const]⟩
  let v := underObjects.homotopy sq.lift
  have hv₀ : ι₀ ≫ v = SSet.const (q.app _ c) := (underObjects.homotopy_ends _).1
  have hv₁ : ι₁ ≫ v = SSet.const A := by
    rw [(underObjects.homotopy_ends _).2, sq.fac_right, Category.comp_id]
  have hv : ∂Δ[n + 1].ι ▷ Δ[1] ≫ v = H ≫ q := by
    rw [← underObjects.homotopy_comp, sq.fac_left, underObjects.homotopy_mk]
  have hA : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ (∂Δ[n + 1] : Subcomplex _).obj (op ⦋0⦌) :=
    fun b => by simp [boundary_obj_eq_univ]
  obtain ⟨l, hlA, hl₀, hlq⟩ := exists_lift_homotopy_zero (p := q) ∂Δ[n + 1] hA
    ((β_ _ _).hom ≫ H) (SSet.const c) ((β_ _ _).hom ≫ v)
    ((show _ = SSet.const c from h₀).trans (comp_const _ _).symm)
    (by rw [Category.assoc, ← hv, BraidedCategory.braiding_naturality_right_assoc])
    ((const_comp _ _).trans (show SSet.const (q.app _ c) = _ from hv₀.symm))
    (fun m b _ hb => by
      have hb₀ : (⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b, hA _⟩ :
          (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) = boundaryVertex n 0 := by
        obtain ⟨i, hi⟩ := not_not.1 hb 0
        refine Subtype.ext (SSet.stdSimplex.ext _ _ fun j => ?_)
        exact le_antisymm (hi ▸ (stdSimplex.asOrderHom b).monotone (Fin.zero_le i)) (Fin.zero_le _)
      have hz : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (boundaryVertex n 0)) ≫ (β_ _ _).hom ≫ H =
          SSet.yonedaEquiv.symm η.edge := by
        have h : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (boundaryVertex n 0)) ≫ (β_ _ _).hom =
            lift (𝟙 _) (𝟙 _) ≫ SSet.const (boundaryVertex n 0) ▷ Δ[1] := by
          refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
        rw [reassoc_of% h, ← underObjects.homotopy_comp, const_comp, hσ,
          underObjects.homotopy_const_ofEdge, lift_snd_assoc, Category.id_comp]
      rw [hb₀, hz, Equiv.apply_symm_apply]
      exact hη)
  obtain ⟨L, hL⟩ : ∃ L, L = (β_ (Δ[n + 1] : SSet.{u}) Δ[1]).hom ≫ l := ⟨_, rfl⟩
  have hL₀ : ι₀ ≫ L = SSet.const c := (congrArg (ι₀ ≫ ·) hL).trans hl₀
  have hLH : ∂Δ[n + 1].ι ▷ Δ[1] ≫ L = H := by
    rw [hL, BraidedCategory.braiding_naturality_left_assoc, hlA, SymmetricCategory.symmetry_assoc]
  have hL₁ : (ι₁ ≫ L) ≫ q = SSet.const A := by
    simp only [hL, Category.assoc, hlq, SymmetricCategory.symmetry_assoc, hv₁]
  refine ⟨underObjects.mk (Subcomplex.lift _ (range_le_fibre _ _ _ hL₁)) L hL₀
    (Subcomplex.lift_ι _ _).symm, underObjects.hom_ext ((cancel_mono (fibre q A).ι).1 ?_) ?_⟩
  · rw [Category.assoc ∂Δ[n + 1].ι, underObjects.mk_base, Category.assoc, Subcomplex.lift_ι, ← h₁,
      ← hLH, ι₁_comp_assoc]
  · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, hLH]

/-- **The restricted coCartesian edge is a universal arrow** for restriction to the fibre over an
initial object. -/
theorem isUniversalArrow_map_coreflection [Quasicategory S] {s₀ : S _⦋0⦌}
    (hs₀ : IsStronglyInitial s₀) {U : X ⟶ (fibre q s₀ : SSet.{u})} {H : X ⊗ Δ[1] ⟶ X}
    (h₀ : ι₀ ≫ H = U ≫ (fibre q s₀).ι) (h₁ : ι₁ ≫ H = 𝟙 _)
    (hH : ∀ x, SSet.IsCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
    {A : S _⦋0⦌} {c : (fibre q s₀ : SSet.{u}) _⦋0⦌} {d : (fibre q A : SSet.{u}) _⦋0⦌}
    {η : Edge ((fibre q s₀).ι.app _ c) ((fibre q A).ι.app _ d)}
    (hη : IsCoCartesianEdge q η.edge) :
    IsUniversalArrow ((fibre q A).ι ≫ U) (d := d) (η.map U) := by
  have := quasicategory_fibre q A
  have := quasicategory_fibre q s₀
  exact IsUniversalArrow.comp_of_compStruct
    (isUniversalArrow_id_of_isHomotopyEquivalence U
      (LanglandsSpectral.isHomotopyEquivalence_mapSpaceMap_coreflection hs₀ h₀ h₁ hH c))
    (isUniversalArrow_fibre_ι (((vertex_mem_fibre_iff _ _ _).1 c.2).symm ▸ hs₀) hη)
    (Edge.CompStruct.idComp _)

end RefinedNotions
