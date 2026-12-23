/-
The signs of meetings are stable.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.TopologicalFour.Immersion.Signs
import Canon.Lemmas.TopologicalFour.Immersion.DoublePoints

/-!
# Stability of signs

The sign of a meeting is decided by the orientation to which the sum of the differentials carries
the product orientation, an open condition on a linear map.  Read in charts onto vector spaces
with constant orientations, it is stable under small changes of the differentials.

## Main results

* `TopologicalFour.intersectionSign_eq_ite`: the sign through `Manifold.CarriesOrientation`.
* `TopologicalFour.eventually_intersectionSign_model_eq`: stability in vector spaces.
* `TopologicalFour.exists_orientation_chart`: a chart onto a vector space preserves orientation
  for one of its orientations.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace TopologicalFour

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]

omit [FiniteDimensional ℝ EN] in
open scoped Classical in
/-- At a meeting where the sum of the differentials is bijective the sign is `1` exactly when it
carries the product orientation to the orientation of the target. -/
theorem intersectionSign_eq_ite (o₁ : _root_.Orientation ℝ EA (Fin (finrank ℝ EA)))
    (o₂ : _root_.Orientation ℝ EB (Fin (finrank ℝ EB)))
    (o₃ : _root_.Orientation ℝ EN (Fin (finrank ℝ EN))) {φ : EA → EN} {ψ : EB → EN} {v : EA}
    {w : EB} (h : φ v = ψ w) (hφ : DifferentiableAt ℝ φ v) (hψ : DifferentiableAt ℝ ψ w)
    (hbij : Bijective ((fderiv ℝ φ v).coprod (fderiv ℝ ψ w))) :
    Manifold.intersectionSign (Manifold.Orientation.ofModel 𝓘(ℝ, EA) o₁)
        (Manifold.Orientation.ofModel 𝓘(ℝ, EB) o₂)
        (Manifold.Orientation.ofModel 𝓘(ℝ, EN) o₃) φ ψ v w =
      if Manifold.CarriesOrientation (_root_.Orientation.prod o₁ o₂) o₃
          ((fderiv ℝ φ v).coprod (fderiv ℝ ψ w)) then 1 else -1 := by
  have hS : Manifold.sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EN) φ ψ v w =
      ((fderiv ℝ φ v).coprod (fderiv ℝ ψ w)).toLinearMap :=
    (Manifold.sumDeriv_model hφ.hasFDerivAt hψ.hasFDerivAt).trans (by ext <;> simp)
  have hb : Bijective (Manifold.sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EN) φ ψ v w) := by
    rw [hS]
    exact hbij
  unfold Manifold.intersectionSign
  rw [dif_pos ⟨h, hb⟩]
  refine if_congr ⟨fun hh => ?_, ?_⟩ rfl rfl
  · exact ⟨LinearEquiv.ofBijective _ hb, fun u => LinearMap.congr_fun hS u, hh⟩
  · rintro ⟨T, hT, hTo⟩
    have hTe : T = LinearEquiv.ofBijective _ hb :=
      LinearEquiv.ext fun u => (hT u).trans (LinearMap.congr_fun hS u).symm
    subst hTe
    exact hTo

omit [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EN] in
/-- A map which carries orientations is bijective. -/
theorem bijective_of_carriesOrientation {D W : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {o : _root_.Orientation ℝ D (Fin (finrank ℝ D))}
    {o' : _root_.Orientation ℝ W (Fin (finrank ℝ W))} {L : D →L[ℝ] W}
    (h : Manifold.CarriesOrientation o o' L) : Bijective L := by
  obtain ⟨T, hT, -⟩ := h
  exact funext hT ▸ T.bijective

omit [FiniteDimensional ℝ EN] in
/-- **Signs are stable in vector spaces.**  Along a family in which the sum of the differentials
tends to a bijective map, the meetings have, eventually, the sign of the limit. -/
theorem eventually_intersectionSign_model_eq
    (o₁ : _root_.Orientation ℝ EA (Fin (finrank ℝ EA)))
    (o₂ : _root_.Orientation ℝ EB (Fin (finrank ℝ EB)))
    (o₃ : _root_.Orientation ℝ EN (Fin (finrank ℝ EN))) {X : Type*} {u : Filter X}
    {φ : X → EA → EN} {ψ : X → EB → EN} {v : X → EA} {w : X → EB} {φ₀ : EA → EN}
    {ψ₀ : EB → EN} {v₀ : EA} {w₀ : EB}
    (h : ∀ᶠ x in u, φ x (v x) = ψ x (w x)) (h₀ : φ₀ v₀ = ψ₀ w₀)
    (hφ : ∀ᶠ x in u, DifferentiableAt ℝ (φ x) (v x))
    (hψ : ∀ᶠ x in u, DifferentiableAt ℝ (ψ x) (w x))
    (hφ₀ : DifferentiableAt ℝ φ₀ v₀) (hψ₀ : DifferentiableAt ℝ ψ₀ w₀)
    (hbij : Bijective ((fderiv ℝ φ₀ v₀).coprod (fderiv ℝ ψ₀ w₀)))
    (hlim : Tendsto (fun x => (fderiv ℝ (φ x) (v x)).coprod (fderiv ℝ (ψ x) (w x))) u
      (𝓝 ((fderiv ℝ φ₀ v₀).coprod (fderiv ℝ ψ₀ w₀)))) :
    ∀ᶠ x in u, Manifold.intersectionSign (Manifold.Orientation.ofModel 𝓘(ℝ, EA) o₁)
        (Manifold.Orientation.ofModel 𝓘(ℝ, EB) o₂)
        (Manifold.Orientation.ofModel 𝓘(ℝ, EN) o₃) (φ x) (ψ x) (v x) (w x) =
      Manifold.intersectionSign (Manifold.Orientation.ofModel 𝓘(ℝ, EA) o₁)
        (Manifold.Orientation.ofModel 𝓘(ℝ, EB) o₂)
        (Manifold.Orientation.ofModel 𝓘(ℝ, EN) o₃) φ₀ ψ₀ v₀ w₀ := by
  classical
  rw [intersectionSign_eq_ite o₁ o₂ o₃ h₀ hφ₀ hψ₀ hbij]
  rcases Manifold.carriesOrientation_or_neg (_root_.Orientation.prod o₁ o₂) o₃ hbij with hc | hc
  · filter_upwards [h, hφ, hψ, hlim.eventually hc.eventually] with x hx hφx hψx hcx
    rw [intersectionSign_eq_ite o₁ o₂ o₃ hx hφx hψx (bijective_of_carriesOrientation hcx),
      if_pos hc, if_pos hcx]
  · have hnot : ¬ Manifold.CarriesOrientation (_root_.Orientation.prod o₁ o₂) o₃
        ((fderiv ℝ φ₀ v₀).coprod (fderiv ℝ ψ₀ w₀)) := fun h => h.not_neg hc
    filter_upwards [h, hφ, hψ, hlim.eventually hc.eventually] with x hx hφx hψx hcx
    rw [intersectionSign_eq_ite o₁ o₂ o₃ hx hφx hψx (bijective_of_carriesOrientation hcx),
      if_neg hnot, if_neg fun h => Manifold.CarriesOrientation.not_neg h hcx]

variable {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A chart onto a whole vector space of the same dimension preserves orientation for one of the
two constant orientations. -/
theorem exists_orientation_chart (o : Manifold.Orientation IA A)
    (hdim : finrank ℝ V = finrank ℝ EA) {c : OpenPartialHomeomorph A V} (hc : c.target = univ)
    (hco : ContMDiffOn IA 𝓘(ℝ, V) ∞ c c.source) (hci : ContMDiff 𝓘(ℝ, V) IA ∞ c.symm) :
    ∃ oV : _root_.Orientation ℝ V (Fin (finrank ℝ V)),
      ∀ v, (Manifold.Orientation.ofModel 𝓘(ℝ, V) oV).PreservesAt o c.symm v := by
  have hbij : ∀ v, Bijective (mfderiv 𝓘(ℝ, V) IA c.symm v) := fun v => by
    have hi : Injective (mfderiv 𝓘(ℝ, V) IA c.symm v) :=
      injective_mfderiv_of_leftInverse (g := c)
        ((hco.contMDiffAt (c.open_source.mem_nhds
          (c.map_target (hc ▸ mem_univ v)))).mdifferentiableAt (by simp))
        (hci.mdifferentiable (by simp) v)
        (Eventually.of_forall fun w => c.right_inv (hc ▸ mem_univ w))
    exact ⟨hi, surjective_of_injective_clm (E := V) (F := EA) hdim hi⟩
  let oV₀ : _root_.Orientation ℝ V (Fin (finrank ℝ V)) := (finBasis ℝ V).orientation
  have key : ∀ oV, (Manifold.Orientation.ofModel 𝓘(ℝ, V) oV).PreservesAt o c.symm 0 →
      ∀ v, (Manifold.Orientation.ofModel 𝓘(ℝ, V) oV).PreservesAt o c.symm v := fun oV h v =>
    h.of_isPreconnected isPreconnected_univ
      (fun x _ => (hci x).of_le (by simp)) (fun x _ => hbij x) (mem_univ 0) (mem_univ v)
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.ofModel 𝓘(ℝ, V) oV₀) o
    (hbij 0) with h | h
  · exact ⟨oV₀, key _ h⟩
  · refine ⟨-oV₀, key _ ?_⟩
    obtain ⟨T, hT, hTo⟩ := h
    refine ⟨T, hT, ?_⟩
    let T' : V ≃ₗ[ℝ] EA := T
    let o' : _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) := o.toFun (c.symm 0)
    have hTo' : _root_.Orientation.reindex ℝ EA (finCongr T'.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ V)) T' oV₀) = -o' := hTo
    show _root_.Orientation.reindex ℝ EA (finCongr T'.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ V)) T' (-oV₀)) = o'
    rw [_root_.Orientation.map_neg, _root_.Orientation.reindex_neg, hTo']
    induction o' using Module.Ray.ind with
    | h u hu => simp

end TopologicalFour
