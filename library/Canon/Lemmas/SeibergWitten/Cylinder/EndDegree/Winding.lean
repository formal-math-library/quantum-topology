/-
The degree depends on the map to the circle through its winding homomorphism, linearly.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Parity
import Canon.Lemmas.Manifold.PeriodExact
import Canon.Lemmas.Manifold.FrameHodge.Betti

/-!
# The degree as a function of the winding homomorphism

The pairing of a map horizontal outside a compact set with the form of a map to the circle is
additive in that map, and vanishes for an exponential of a real function: the pulled back area
form is closed of compact support.  On a connected manifold the degree of a field horizontal on
the ends is therefore a linear function of the winding homomorphism.

## Main results

* `SeibergWitten.Cylinder.degree_mul`: additivity.
* `SeibergWitten.Cylinder.degree_eq_of_isWindingHom`: dependence on the class only.
* `SeibergWitten.Cylinder.degree_eq_sum`: linearity.
-/

universe u

open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff Topology Matrix Real
open Set Filter Manifold Matrix MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [LocallyCompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {e e' : Fin 3 → (x : M) → TangentSpace I x}
  (o : Manifold.Orientation I M) (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
  (he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
  {u : (x : M) → TangentSpace I x}
  (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
  {K : Set M} (hK : IsCompact K) (hu2 : ∀ x ∉ K, direction he' u x 2 = 0)

include ho hu hu0 hK hu2

omit [LocallyCompactSpace M] in
/-- The degree of a product is the sum of the degrees. -/
theorem degree_mul {θ θ' : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    (hθ' : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ') (hθ'1 : ∀ x, ‖θ' x‖ = 1) :
    IsTuraevClass.degree o he' (fun x => θ x * θ' x) u =
      IsTuraevClass.degree o he' θ u + IsTuraevClass.degree o he' θ' u := by
  have hmul : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => θ x * θ' x :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) hθ hθ'
  have hn := contMDiff_direction he' u hu hu0
  rw [degree_eq_integral_of_horizontal o he ho he' hmul hu hu0 hK hu2,
    degree_eq_integral_of_horizontal o he ho he' hθ hu hu0 hK hu2,
    degree_eq_integral_of_horizontal o he ho he' hθ' hu hu0 hK hu2, ← mul_add,
    ← integral_add (integrable_sum_mul_areaComponent he
        (fun l => contMDiff_angularForm_frame he hθ l) hn hK hu2)
      (integrable_sum_mul_areaComponent he
        (fun l => contMDiff_angularForm_frame he hθ' l) hn hK hu2)]
  congr 2
  funext x
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [angularForm_mul I ((hθ x).mdifferentiableAt (by simp))
    ((hθ' x).mdifferentiableAt (by simp)) (hθ1 x) (hθ'1 x), ← add_mul]
  rfl

/-- The degree against an exponential of a real function vanishes. -/
theorem degree_exp_eq_zero {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    IsTuraevClass.degree o he' (fun x => Complex.exp (2 * π * g x * Complex.I)) u = 0 := by
  have hexp : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => Complex.exp (2 * π * g x * Complex.I) :=
    (Complex.contDiff_exp.comp ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul
      contDiff_const)).comp_contMDiff hg
  have hn := contMDiff_direction he' u hu hu0
  rw [degree_eq_integral_of_horizontal o he ho he' hexp hu hu0 hK hu2]
  refine mul_eq_zero_of_right _ ?_
  have hval : ∀ k x, angularForm I (fun x => Complex.exp (2 * π * g x * Complex.I)) x
      (fun _ => e k x) = frameDeriv e k g x := fun k x =>
    angularForm_exp_apply I ((hg x).mdifferentiableAt (by simp)) _
  simp only [hval]
  refine integral_sum_frameDeriv_mul_eq_zero_of_eq_zero_outside he hg
    (fun i => contMDiff_areaComponent he hn (i + 1) (i + 2))
    (fun x => sum_frameDeriv_areaComponent he hn
      (Eventually.of_forall fun y => dotProduct_direction_self he' u (hu0 y)))
    hK fun x hx i => areaComponent_eq_zero_of_horizontal ((hn x).mdifferentiableAt (by simp))
      (eventually_of_notMem_isCompact hK hu2 hx) _ _

variable [PathConnectedSpace M] [LocallyPathConnectedSpace M]

/-- **The degree depends on the class only.** -/
theorem degree_eq_of_isWindingHom {θ θ' : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ)
    (hθ' : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ')
    {α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ}
    (hα : IsWindingHom θ α) (hα' : IsWindingHom θ' α) :
    IsTuraevClass.degree o he' θ u = IsTuraevClass.degree o he' θ' u := by
  obtain ⟨g, hg⟩ := exists_real_lift_of_isWindingHom_eq hα hα'
  have hgs : ContMDiff I 𝓘(ℝ) ∞ g := contMDiff_of_contMDiff_exp I g.continuous (by
    have h : (fun x => Complex.exp (2 * π * g x * Complex.I)) =
        fun x => starRingEnd ℂ (θ' x) * θ x := funext fun x => by
      rw [hg x, ← mul_assoc, mul_comm (starRingEnd ℂ (θ' x)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hα'.2.1]
      simp
    rw [h]
    exact contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ)
      (Complex.conjCLE.contDiff.comp_contMDiff hθ') hθ)
  have heq : θ = fun x => θ' x * Complex.exp (2 * π * g x * Complex.I) := funext hg
  have hexp : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => Complex.exp (2 * π * g x * Complex.I) :=
    (Complex.contDiff_exp.comp ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul
      contDiff_const)).comp_contMDiff hgs
  rw [heq, degree_mul o he ho he' hu hu0 hK hu2 hθ' hα'.2.1 hexp fun x => by
      rw [Complex.norm_exp]
      simp,
    degree_exp_eq_zero o he ho he' hu hu0 hK hu2 hgs, add_zero]

/-- **Linearity.**  Against a map whose class is an integral combination of given classes the
degree is that combination of the degrees. -/
theorem degree_eq_sum {ι : Type*} [Fintype ι] {Θ : ι → M → ℂ}
    (hΘ : ∀ l, ContMDiff I 𝓘(ℝ, ℂ) ∞ (Θ l))
    {α : ι → (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ}
    (hα : ∀ l, IsWindingHom (Θ l) (α l)) {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ)
    (c : ι → ℤ) (hc : IsWindingHom θ (∑ l, c l • α l)) :
    IsTuraevClass.degree o he' θ u = ∑ l, (c l : ℝ) * IsTuraevClass.degree o he' (Θ l) u := by
  classical
  suffices h : ∀ c : ι → ℤ, ∀ θ : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ θ →
      IsWindingHom θ (∑ l, c l • α l) →
      IsTuraevClass.degree o he' θ u = ∑ l, (c l : ℝ) * IsTuraevClass.degree o he' (Θ l) u from
    h c θ hθ hc
  -- the combinations for which this holds form a group which holds the given classes
  let S : Set (ι → ℤ) := {c | ∃ F : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ F ∧
    IsWindingHom F (∑ l, c l • α l) ∧
      IsTuraevClass.degree o he' F u = ∑ l, (c l : ℝ) * IsTuraevClass.degree o he' (Θ l) u}
  have h0 : (0 : ι → ℤ) ∈ S := by
    refine ⟨fun _ => 1, contMDiff_const, ?_, ?_⟩
    · simpa [CircleLattice.turn] using Manifold.FrameHodge.isWindingHom_turn (X := M) (continuous_const (y := (0 : ℝ)))
    · have h := degree_exp_eq_zero o he ho he' hu hu0 hK hu2 (g := fun _ => 0) contMDiff_const
      simpa using h
  have hsingle : ∀ l, Pi.single l 1 ∈ S := fun l => ⟨Θ l, hΘ l, by
    rw [Finset.sum_eq_single l (fun k _ hk => by simp [hk]) (by simp)]
    simpa using hα l, by
    rw [Finset.sum_eq_single l (fun k _ hk => by simp [hk]) (by simp)]
    simp⟩
  have hsub : ∀ a b, a ∈ S → b ∈ S → a - b ∈ S := by
    rintro a b ⟨F, hF, hFa, hFd⟩ ⟨G, hG, hGb, hGd⟩
    have hdiv : (fun x => F x / G x) = fun x => F x * starRingEnd ℂ (G x) := funext fun x => by
      rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, hGb.2.1]
      simp
    have hq : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => F x / G x := by
      rw [hdiv]
      exact contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) hF
        (Complex.conjCLE.contDiff.comp_contMDiff hG)
    have hwin := isWindingHom_div hFa hGb
    refine ⟨_, hq, by simpa [sub_smul] using hwin, ?_⟩
    have hm := degree_mul o he ho he' hu hu0 hK hu2 hq hwin.2.1 hG hGb.2.1
    rw [show (fun x => F x / G x * G x) = F from funext fun x =>
      div_mul_cancel₀ _ (norm_ne_zero_iff.1 (by rw [hGb.2.1]; exact one_ne_zero)), hFd, hGd] at hm
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    linarith
  have hS : ∀ c : ι → ℤ, c ∈ S := by
    let G : AddSubgroup (ι → ℤ) := AddSubgroup.ofSub S ⟨0, h0⟩ fun a ha b hb => by
      simpa [sub_eq_add_neg] using hsub a b ha hb
    intro c
    show c ∈ G
    rw [← Finset.univ_sum_single c]
    refine sum_mem fun l _ => ?_
    have h := G.zsmul_mem (show Pi.single l 1 ∈ G from hsingle l) (c l)
    simpa [← Pi.single_smul] using h
  intro c θ hθ hc
  obtain ⟨F, hF, hFc, hFd⟩ := hS c
  rw [degree_eq_of_isWindingHom o he ho he' hu hu0 hK hu2 hθ hF hc hFc, hFd]

end SeibergWitten.Cylinder

end
