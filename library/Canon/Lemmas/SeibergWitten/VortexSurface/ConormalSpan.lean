/-
Conormal spinors at several points of a holomorphic curve in terms of a basis.
-/
import Canon.Lemmas.Manifold.AngularForm.Algebra
import Canon.Lemmas.SeibergWitten.VortexSurface.ConormalFunction
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting

/-!
# Bases of conormal spinors

At each point of a holomorphic curve the values of conormal spinors are a plane. So if the points of
several sheets of the curve depend smoothly on a place of the plane, and there are sufficiently many
conormal spinors with independent values at these points, all conormal spinors are combinations of
them, with smooth coefficients.

## Main result

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_function_near`
-/

open AngularForm Filter Module SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The section has a tangent vector at each of its zeros. -/
private theorem IsCurveSetting.exists_tangent (hS : IsCurveSetting he u v Ω σ P B d foot R)
    {p : ℝ × Y} (h0 : σ p.1 p.2 = 0) : ∃ h, h ≠ 0 ∧ derivMap e σ p h = 0 := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have h1 := LinearMap.ker_ne_bot_of_finrank_lt (f := LinearMap.codRestrict
    (lineSpace (v p.1 p.2) (direction he u p.2)) (derivMap e σ p : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])
      fun h => hS.isNormalSection.imQ_mul_derivMap hn hS.contMDiff h0 h) (by
    rw [finrank_lineSpace (hS.dotProduct_self _ _)
      (dotProduct_direction_self he u (hS.field_ne_zero _)), Quaternion.finrank_eq_four]
    norm_num)
  obtain ⟨h, h2, h3⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  exact ⟨h, h3, congrArg Subtype.val (LinearMap.mem_ker.1 h2)⟩

/-- **Conormal spinors are functions of a place of the plane** if sufficiently many of them have
independent values at the points `q j z` of the curve over the place `z`. -/
theorem IsCurveSetting.exists_function_near (hS : IsCurveSetting he u v Ω σ P B d foot R)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {J : Type*}
    [Fintype J] (hE : finrank ℝ E = Fintype.card J * 2) {z₀ : ℂ} {q : J → ℂ → ℝ × Y}
    (hq : ∀ j, ∀ᶠ z in 𝓝 z₀, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (q j) z ∧
      q j z ∈ Ω ∧ σ (q j z).1 (q j z).2 = 0) {Λ : J → ℂ → E →L[ℝ] ℍ[ℝ]}
    (hΛ : ∀ b, ∃ s : ℝ → Y → ℍ[ℝ], IsTestField univ s ∧ IsConormal he u v σ s ∧
      ∀ j, ∀ᶠ z in 𝓝 z₀, s (q j z).1 (q j z).2 = Λ j z b)
    (hΛ0 : ∀ b, (∀ j, Λ j z₀ b = 0) → b = 0) {w : ℝ → Y → ℍ[ℝ]} (hw : IsTestField univ w)
    (hwc : IsConormal he u v σ w) : ∃ f : ℂ → E, ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ f z ∧
      (∀ j, w (q j z).1 (q j z).2 = Λ j z (f z)) ∧
        ((∀ j, w (q j z).1 (q j z).2 = 0) → f z = 0) := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  let b := finBasis ℝ E
  choose s h1 h2 h3 using fun k => hΛ (b k)
  -- values at the points as one vector
  let V (s : ℝ → Y → ℍ[ℝ]) (z : ℂ) : PiLp 2 fun _ : J => ℍ[ℝ] :=
    .toLp 2 fun j => s (q j z).1 (q j z).2
  have hV {s : ℝ → Y → ℍ[ℝ]} (hs : IsTestField univ s) {z : ℂ}
      (hz : ∀ j, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (q j) z) : ContDiffAt ℝ ∞ (V s) z :=
    (contDiffAt_piLp 2).2 fun j => contMDiffAt_iff_contDiffAt.1
      (ContMDiffAt.comp z (hs.1.contMDiffAt (x := q j z)) (hz j))
  let T (z : ℂ) : E →L[ℝ] PiLp 2 fun _ : J => ℍ[ℝ] :=
    ∑ k, ContinuousLinearMap.smulRightL ℝ _ _ (b.coord k).toContinuousLinearMap (V (s k) z)
  have hT {z : ℂ} (hz : ∀ j, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (q j) z) :
      ContDiffAt ℝ ∞ T z := ContDiffAt.sum fun k _ =>
    (ContinuousLinearMap.contDiff _).contDiffAt.comp z (hV (h1 k) hz)
  have h4 : ∀ᶠ z in 𝓝 z₀, ∀ k j, s k (q j z).1 (q j z).2 = Λ j z (b k) :=
    eventually_all.2 fun k => eventually_all.2 fun j => h3 k j
  have hTΛ {z : ℂ} (hz : ∀ k j, s k (q j z).1 (q j z).2 = Λ j z (b k)) (x : E) (j : J) :
      T z x j = Λ j z x := by
    conv_rhs => rw [← b.sum_repr x, map_sum]
    simp [T, V, hz]
  have h5 : T z₀ ∈ immersive := mem_immersive_of_injective
    ((injective_iff_map_eq_zero _).2 fun x hx => hΛ0 x fun j => by
      rw [← hTΛ h4.self_of_nhds, hx, PiLp.zero_apply])
  have hq' := eventually_all.2 hq
  refine ⟨fun z => leftInv (T z) (V w z), ?_⟩
  filter_upwards [h4, hq', (hT fun j => (hq'.self_of_nhds j).1).continuousAt.eventually
    (isOpen_immersive.mem_nhds h5)] with z hz hzq hzT
  have hzσ (j : J) := (hzq j).2
  refine ⟨((contDiffOn_leftInv.contDiffAt (isOpen_immersive.mem_nhds hzT)).comp z
    (hT fun j => (hzq j).1)).clm_apply (hV hw fun j => (hzq j).1), fun j => ?_, fun h6 => ?_⟩
  · -- all values are combinations
    choose h hh hh' using fun j => hS.exists_tangent (hzσ j).2
    have hL {s : ℝ → Y → ℍ[ℝ]} (hs : IsConormal he u v σ s) (j : J) :=
      hs.mul_mem_lineSpace hn hn1 hS.contMDiff hS.dotProduct_self hS.isNormalSection (hzσ j).2
        (hzσ j).1 (hh' j)
    let G : E →ₗ[ℝ] (j : J) → lineSpace (v (q j z).1 (q j z).2) (direction he u (q j z).2) :=
      LinearMap.pi fun j => LinearMap.codRestrict _
        ((LinearMap.mulLeft ℝ (h j)).comp (Λ j z : E →ₗ[ℝ] ℍ[ℝ])) fun x => by
          have h6 : ⊤ ≤ (lineSpace (v (q j z).1 (q j z).2) (direction he u (q j z).2)).comap
              ((LinearMap.mulLeft ℝ (h j)).comp (Λ j z : E →ₗ[ℝ] ℍ[ℝ])) := by
            rw [← b.span_eq, Submodule.span_le]
            rintro _ ⟨k, rfl⟩
            have h7 := hL (h2 k) j
            rw [hz] at h7
            exact h7
          exact h6 (Submodule.mem_top (x := x))
    have hG : Function.Surjective G := by
      refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1
        ((injective_iff_map_eq_zero _).2 fun x hx => injective_of_mem_immersive hzT ?_)
      · rw [hE, finrank_pi_fintype]
        simp only [finrank_lineSpace (hS.dotProduct_self _ _) (hn1 _), Finset.sum_const,
          Finset.card_univ, smul_eq_mul]
      · ext1 j
        rw [hTΛ hz, map_zero, PiLp.zero_apply]
        have h6 : h j * Λ j z x = 0 := congrArg Subtype.val (congrFun hx j)
        exact (mul_eq_zero.1 h6).resolve_left (hh j)
    obtain ⟨x, hx⟩ := hG fun j => ⟨_, hL hwc j⟩
    have h6 (j : J) : Λ j z x = w (q j z).1 (q j z).2 :=
      mul_left_cancel₀ (hh j) (congrArg Subtype.val (congrFun hx j))
    have h7 : V w z = T z x := by
      ext1 j
      rw [hTΛ hz, h6]
    rw [h7, leftInv_apply_self hzT, h6]
  · have h7 : V w z = 0 := by
      ext1 j
      exact h6 j
    rw [h7, map_zero]

end SeibergWitten.VortexSurface
