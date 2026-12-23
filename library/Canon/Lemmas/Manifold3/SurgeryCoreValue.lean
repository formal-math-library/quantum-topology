/-
The values of a homomorphism on the meridians of a surgered link and on the cores of the new
solid tori.
-/
import Canon.Manifold3.SurgeryMap
import Canon.Lemmas.FundamentalGroup.SegValue
import Canon.Lemmas.Knot.CoreCrossing
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Meridians and new cores of an integral surgery

Let `g` be a surgery map along a tube `T` with all coefficients `0 / 1` and let `C` be the link
of the cores of the new solid tori.  The gluing carries the meridian `α ↦ T i (0, ρ e^{iα})` to
a curve that runs once backwards along the `i`-th core at distance `ρ` from it.  So, after a map
of the new manifold into a set in which the punctured tube and the core stay, a homomorphism to
a commutative group takes inverse values on the meridian and on the core.  With fingers of the
cores through a knot this gives a surgery map with no value one at the meridians of the group of
the knot.

These are auxiliary facts for the proofs about surgery presentations; none of them is a notion
of a source.

## Main results

* `Manifold3.IsSurgeryMap.exists_coreLink_segValue`: the link of the new cores, with inverse
  values.
* `Manifold3.IsSurgeryMap.exists_diffeomorph_segValue_ne_one`: the cores moved so that the
  meridians have values different from one.
-/

noncomputable section

open Set FundamentalGroup
open scoped Manifold ContDiff

namespace Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {oM : Manifold.Orientation (𝓡 3) M}
  {M' : Type*} [TopologicalSpace M']

/-- **Meridians and new cores have inverse values.**  The cores of the new solid tori of a
surgery with coefficients `0 / 1` form a link `C`; if a map `Ψ` of the new manifold sends the
punctured tube of radius `R` about the `i`-th component and the `i`-th core into a set `U`, then
a homomorphism of the group of `U` to a commutative group takes on the image of the core the
inverse of its value on the image of the meridian of radius `ρ < R`. -/
theorem IsSurgeryMap.exists_coreLink_segValue {g : Y → M}
    (hg : IsSurgeryMap oY T 0 1 oM g) :
    ∃ (C : Knot.Link (𝓡 3) M n) (_TC : Knot.Tube C),
      (∀ m, m ∈ C.complement → ∃ y ∈ L.complement, g y = m) ∧
      ∀ (i : Fin n) (Ψ : C(M, M')) {U : Set M'} {x₀ : U}
      {A : Type*} [CommGroup A] (φ : FundamentalGroup U x₀ →* A) (η : ∀ y : U, Path x₀ y)
      {ρ R : ℝ}, 0 < ρ → ρ < R → ∀ (hC : ∀ t, Ψ (C i t) ∈ U)
      (_hR : ∀ t w, w ≠ 0 → ‖w‖ < R → Ψ (g (T i (t, w))) ∈ U)
      (hm : ∀ α : ℝ, Ψ (g (T i (0, (ρ : ℂ) * Complex.exp (α * Complex.I)))) ∈ U),
      segValue φ η (fun α => ⟨Ψ (g (T i (0, (ρ : ℂ) * Complex.exp (α * Complex.I)))), hm α⟩)
          0 (2 * Real.pi) =
        (segValue φ η (fun t => ⟨Ψ (C i t), hC t⟩) 0 (2 * Real.pi))⁻¹ := by
  obtain ⟨-, -, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue, -, -⟩ := hg
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  obtain ⟨C, T', hT'⟩ := SurgeryData.exists_tube he.isEmbedding hhs hbh hdet hglue
  have hcores : ∀ i t, C i t = h i (t, 0) := fun i t => by rw [← T'.core, hT']
  refine ⟨C, T', fun m hm => ?_, fun i Ψ U x₀ A _ φ η ρ R hρ hρR hC hR hm => ?_⟩
  · have hm' := (SurgeryData.range_eq_complement he.isInducing (fun i => (hhs i).continuous) hcov
      hglue hcores).ge hm
    obtain ⟨y, hy⟩ := hm'
    exact ⟨y, y.2, hy⟩
  have hcore := hcores i
  have hr : r i = -1 := by
    have := hdet i
    simp only [Pi.zero_apply, Pi.one_apply, mul_zero, one_mul, zero_sub] at this
    omega
  have hper : ∀ (k : ℤ) w, h i ((k : ℝ) * (2 * Real.pi), w) = h i (0, w) := fun k w => by
    rw [← hT', ← hT']
    simpa using (show Function.Periodic (fun t => T' i (t, w)) (2 * Real.pi) from
      fun t => T'.periodic i t w).int_mul k 0
  -- the meridian is carried to a curve near the reversed core
  have hmer : ∀ α : ℝ, g (T i (0, (ρ : ℂ) * Complex.exp (α * Complex.I))) =
      h i (-α, (ρ : ℂ) * Complex.exp (((s i * α : ℝ) : ℂ) * Complex.I)) := by
    intro α
    have hw : (ρ : ℂ) * Complex.exp (α * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Complex.exp_ne_zero _)
    have := hglue i ⟨_, T.mem_complement i 0 hw⟩ (-α) (Real.log ρ) (s i * α) (by
      simp [hr, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ])
    simpa [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ] using this
  -- the disc of radius less than `R` stays in the set
  have hdisc : ∀ t w, ‖w‖ < R → Ψ (h i (t, w)) ∈ U := by
    intro t w hw
    by_cases hw0 : w = 0
    · rw [hw0, ← hcore]
      exact hC t
    · obtain ⟨y, t₁, w₁, e, hy, hn⟩ := SurgeryData.exists_tube_eq hglue i (x := (t, w)) hw0
      rw [e, show g (y : Y) = g (T i (t₁, w₁)) by rw [hy]]
      refine hR _ _ (fun h0 => hw0 ?_) (hn ▸ hw)
      simpa [h0] using hn.symm
  have hlt : ∀ q : ℝ × ℝ, q.2 ∈ uIcc (1 : ℝ) 0 →
      ‖((q.2 * ρ : ℝ) : ℂ) * Complex.exp (((s i * q.1 : ℝ) : ℂ) * Complex.I)‖ < R := by
    intro q hq
    rw [uIcc_of_ge zero_le_one] at hq
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hq.1 hρ.le)]
    nlinarith [hq.2]
  classical
  let G : ℝ × ℝ → U := fun q =>
    if hq : Ψ (h i (-q.1, ((q.2 * ρ : ℝ) : ℂ) *
        Complex.exp (((s i * q.1 : ℝ) : ℂ) * Complex.I))) ∈ U then ⟨_, hq⟩ else x₀
  have hG : ∀ q : ℝ × ℝ, q.2 ∈ uIcc (1 : ℝ) 0 → (G q : M') = Ψ (h i (-q.1,
      ((q.2 * ρ : ℝ) : ℂ) * Complex.exp (((s i * q.1 : ℝ) : ℂ) * Complex.I))) := fun q hq => by
    simp only [G]
    rw [dif_pos (hdisc _ _ (hlt q hq))]
  have hGc : ContinuousOn G (uIcc 0 (2 * Real.pi) ×ˢ uIcc (1 : ℝ) 0) := by
    rw [Topology.IsEmbedding.subtypeVal.continuousOn_iff]
    exact ((Ψ.continuous.comp ((hhs i).continuous.comp (by fun_prop))).continuousOn).congr
      fun q hq => hG q hq.2
  have hloop : ∀ u ∈ uIcc (1 : ℝ) 0, G (0, u) = G (2 * Real.pi, u) := by
    intro u hu
    refine Subtype.ext ?_
    rw [hG (0, u) hu, hG (2 * Real.pi, u) hu]
    have he1 : Complex.exp (((s i * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I (s i)]
      push_cast
      ring_nf
    have h' := hper (-1) ((u * ρ : ℝ) : ℂ)
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h'
    simp only [he1, mul_one, mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      h']
  have hhom := segValue_eq_of_homotopy_loop (φ := φ) (η := η) hGc hloop
  set F : ℝ → U := fun t => ⟨Ψ (C i t), hC t⟩
  have hF : Continuous F := (Ψ.continuous.comp (C.contMDiff i).continuous).subtype_mk _
  have h1 : segValue φ η (fun α => ⟨Ψ (g (T i (0, (ρ : ℂ) * Complex.exp (α * Complex.I)))), hm α⟩)
      0 (2 * Real.pi) = segValue φ η (fun α => G (α, 1)) 0 (2 * Real.pi) :=
    segValue_congr fun α _ => Subtype.ext (by simp [hG (α, 1) left_mem_uIcc, hmer])
  have h2 : segValue φ η (fun α => G (α, 0)) 0 (2 * Real.pi) =
      segValue φ η (F ∘ fun α => -α) 0 (2 * Real.pi) :=
    segValue_congr fun α _ => Subtype.ext (by simp [hG (α, 0) right_mem_uIcc, F, hcore])
  rw [h1, hhom, h2, segValue_comp ordConnected_univ hF.continuousOn (by fun_prop)
    (mapsTo_univ _ _), neg_zero, segValue_symm F (-(2 * Real.pi)) 0]
  have h3 := segValue_add_period_eq (φ := φ) (η := η) hF
    (fun t => Subtype.ext (congrArg Ψ (C.periodic i t))) (-(2 * Real.pi))
  rw [neg_add_cancel] at h3
  rw [h3]

/-- **The cores moved through a knot.**  If a homomorphism of the group of a knot `K` in the new
manifold to a commutative group is not trivial on the meridian of `K`, then the surgery map
followed by some orientation-preserving diffeomorphism covers `K` away from the cores, and takes
each small meridian of the surgered link to a curve with value different from one. -/
theorem IsSurgeryMap.exists_diffeomorph_segValue_ne_one [PathConnectedSpace M] {g : Y → M}
    (hg : IsSurgeryMap oY T 0 1 oM g) {K : Knot.Link (𝓡 3) M 1} (U : Knot.Tube K)
    {A : Type*} [CommGroup A] (φ : FundamentalGroup K.complement (U.basePoint 0) →* A)
    (η : ∀ y : K.complement, Path (U.basePoint 0) y) (hμ : φ (U.meridianClass 0) ≠ 1) :
    ∃ Ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, oM.Preserves oM Ψ ∧
      (∀ t, ∃ y ∈ L.complement, Ψ (g y) = K 0 t) ∧
      ∀ (i : Fin n) {ρ R : ℝ}, 0 < ρ → ρ < R →
        (∀ t w, w ≠ 0 → ‖w‖ < R → Ψ (g (T i (t, w))) ∈ K.complement) →
        ∀ hm : ∀ α : ℝ, Ψ (g (T i (0, (ρ : ℂ) * Complex.exp (α * Complex.I)))) ∈ K.complement,
          segValue φ η
              (fun α => (⟨Ψ (g (T i (0, (ρ : ℂ) * Complex.exp (α * Complex.I)))), hm α⟩ :
                K.complement)) 0 (2 * Real.pi) ≠ 1 := by
  obtain ⟨C, TC, hcov, hval⟩ := hg.exists_coreLink_segValue (M' := M)
  obtain ⟨Ψ, hΨ, hmem, hne⟩ := U.exists_diffeomorph_segValue_ne_one TC oM φ η hμ
  refine ⟨Ψ, hΨ, fun t => ?_, fun i ρ R hρ hρR hR hm => ?_⟩
  · obtain ⟨y, hy, e⟩ := hcov (Ψ.symm (K 0 t)) ((C.mem_complement _).2 fun j u e =>
      (K.mem_complement _).1 (hmem j u) 0 t (by rw [e, Ψ.apply_symm_apply]))
    exact ⟨y, hy, by rw [e, Ψ.apply_symm_apply]⟩
  · exact (hval i ⟨Ψ, Ψ.continuous⟩ (U := (K.complement : Set M)) φ η hρ hρR (hmem i) hR
      hm).trans_ne (inv_ne_one.2 (hne i))

end Manifold3
