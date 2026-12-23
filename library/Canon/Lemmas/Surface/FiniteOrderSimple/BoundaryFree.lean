/-
The group of a surface with one boundary circle is free, the boundary being the surface relator.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Surface.StandardGroup
import Canon.Lemmas.Surface.TypeNormalForm

/-!
# The boundary circle in a free basis

For a space `A` of type `(g, 1, 0)`, `g ≥ 1`, with an embedded circle `γ` of non-planar points,
the fundamental group is free on `2 g` generators in which some loop around `γ` is the product
of commutators: `A` is carried to the disc with bands by the normal form, the circle going to the
boundary circle of the model, possibly backwards, and exchanging the two generators of every
handle in the reversed order turns the product of commutators into its inverse.

## Main result

* `Surface.FiniteOrderSimple.exists_mulEquiv_boundary`
-/

open Set Topology Metric

namespace Surface

namespace FiniteOrderSimple

/-- The exchange of the two generators of every handle, the handles in reversed order, inverts
the surface relator. -/
theorem exists_mulEquiv_map_surfaceRelator_inv (g : ℕ) :
    ∃ e : FreeGroup (Fin g ⊕ Fin g) ≃* FreeGroup (Fin g ⊕ Fin g),
      e (surfaceRelator g) = (surfaceRelator g)⁻¹ := by
  refine ⟨FreeGroup.freeGroupCongr ((Equiv.sumComm _ _).trans
    (Equiv.sumCongr Fin.revPerm Fin.revPerm)), ?_⟩
  rw [surfaceRelator, map_list_prod, List.prod_inv_reverse, List.map_ofFn, List.map_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hrev : ∀ h h', (⟨i, h⟩ : Fin g).rev = ⟨g - 1 - i, h'⟩ := fun h h' => by
    refine Fin.ext ?_
    simp only [Fin.val_rev]
    omega
  simp [List.getElem_reverse, List.getElem_ofFn, FreeGroup.freeGroupCongr_apply, mul_assoc]
  have hi : i < g := by simpa using h1
  rw [hrev _ (by omega)]

/-- **The boundary in a free basis.**  The group of a surface of type `(g, 1, 0)`, `g ≥ 1`, is
free on `2 g` generators in which a loop around the boundary circle is the surface relator; the
loop may be taken around either sense. -/
theorem exists_mulEquiv_boundary {A : Type*} [TopologicalSpace A] {g : ℕ} (hg : 0 < g)
    (hA : IsOfType A g 1 0) (γ : C(Circle, A)) (hγi : Function.Injective γ)
    (hγb : ∀ z, ¬ IsPlanarAt (γ z)) (a₀ : A) :
    ∃ (e : FundamentalGroup A a₀ ≃* FreeGroup (Fin g ⊕ Fin g)) (y : FundamentalGroup A a₀),
      FundamentalGroup.RepresentsLoop y γ ∧ e y = surfaceRelator g := by
  classical
  -- the model in the standard surface
  have hM := BandModel.isMarked_carrier hg
  obtain ⟨D, Hh, hD, hDd, hH⟩ := hM.exists_homeomorph_compl_discs
  have hset : (⋃ j, D j '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      ⋃ _j : Fin (1 + 0), D 0 '' ball 0 1 := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨0, by rwa [show j = 0 from Fin.ext (by omega)] at hj⟩
    · exact fun ⟨_, h⟩ => ⟨0, h⟩
  obtain ⟨H, ε, hHγ⟩ := IsOfType.exists_homeomorph_compl_discs_of_circles (k := 1) (m := 0) hA
    (γ := fun _ => γ) (fun _ => γ.continuous) (fun _ => hγi) (fun _ => hγb)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (M := standard g)
    ⟨Homeomorph.refl _⟩ (E := fun _ => D 0) (fun _ => hD 0)
    fun i j hij => absurd (Subsingleton.elim (α := Fin 1) i j) hij
  let Θ : A ≃ₜ ↥(BandModel.carrier g) :=
    H.trans ((Homeomorph.setCongr (by rw [hset])).trans Hh.symm)
  have hmem : ∀ z : Circle, (D 0 (circlePlane z)) ∈
      (⋃ j, D j '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
    intro z hz
    rw [hset] at hz
    obtain ⟨-, v, hv, hvz⟩ := mem_iUnion.1 hz
    rw [(hD 0).injective hvz, mem_ball_zero_iff, norm_circlePlane] at hv
    exact lt_irrefl _ hv
  let c : C(Circle, ↥(BandModel.carrier g)) :=
    ⟨fun z => Hh.symm ⟨D 0 (circlePlane z), hmem z⟩,
      Hh.symm.continuous.comp (Continuous.subtype_mk
        ((hD 0).continuous.comp continuous_circlePlane) _)⟩
  have hΘγ : ∀ z, Θ (γ z) = c (z ^ ((ε 0 : ℤˣ) : ℤ)) := fun z => by
    show Hh.symm _ = Hh.symm _
    exact congrArg Hh.symm (Subtype.ext (hHγ 0 z))
  obtain ⟨ψ, hψ⟩ := BandModel.exists_mulEquiv_circleLoop hg c fun i hi s => by
    have hs : (BandModel.chain g)[i] s ∈ BandModel.carrier g :=
      hM.subset _ (List.getElem_mem hi) ⟨s, rfl⟩
    have h2 : c (Circle.exp (2 * Real.pi * ((i + s) / (BandModel.chain g).length))) =
        ⟨(BandModel.chain g)[i] s, hs⟩ := by
      show Hh.symm ⟨D 0 (circlePlane _), hmem _⟩ = _
      rw [Homeomorph.symm_apply_eq]
      refine Subtype.ext ?_
      rw [hH i hi s hs, mul_div_assoc]
    rw [h2]
  have : PathConnectedSpace ↥(BandModel.carrier g) :=
    isPathConnected_iff_pathConnectedSpace.1 (BandModel.isPathConnected_carrier g)
  obtain ⟨q⟩ : Joined (Θ a₀) (c 1) := PathConnectedSpace.joined _ _
  let m : FundamentalGroup A a₀ ≃* FundamentalGroup ↥(BandModel.carrier g) (Θ a₀) :=
    MulEquiv.ofBijective (FundamentalGroup.map (Θ : C(A, ↥(BandModel.carrier g))) a₀)
      (FundamentalGroup.map_homeomorph_bijective Θ a₀)
  let e₀ := (m.trans (FundamentalGroup.fundamentalGroupMulEquivOfPath q)).trans ψ
  let z₀ := m.symm ((FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm
    (FundamentalGroup.circleClass c))
  have hz₀ : e₀ z₀ = surfaceRelator g := by
    simp only [e₀, z₀, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    exact hψ
  have hm : FundamentalGroup.RepresentsLoop (m z₀) c := by
    simp only [z₀, MulEquiv.apply_symm_apply]
    exact FundamentalGroup.representsLoop_symm_circleClass q
  rcases Int.units_eq_one_or (ε 0) with h | h
  · refine ⟨e₀, z₀, (FundamentalGroup.representsLoop_map_homeomorph_iff Θ).1 ?_, hz₀⟩
    have hc : (Θ : C(A, ↥(BandModel.carrier g))).comp γ = c := by
      ext1 z
      simpa [h] using hΘγ z
    rw [hc]
    exact hm
  · obtain ⟨r, hr⟩ := exists_mulEquiv_map_surfaceRelator_inv g
    refine ⟨e₀.trans r, z₀⁻¹, (FundamentalGroup.representsLoop_map_homeomorph_iff Θ).1 ?_, ?_⟩
    · rw [map_inv]
      refine FundamentalGroup.RepresentsLoop.inv hm fun z => ?_
      simpa [h] using hΘγ z
    · rw [map_inv, MulEquiv.trans_apply, hz₀, hr, inv_inv]

end FiniteOrderSimple

end Surface
