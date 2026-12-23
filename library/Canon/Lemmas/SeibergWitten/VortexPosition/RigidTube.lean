/-
Rigid currents have stable sheets.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphCurveImage
import Canon.Lemmas.SeibergWitten.VortexEnd.CurrentEnds
import Canon.Lemmas.SeibergWitten.VortexEnd.FlatValues
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetTurns
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetsExist
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowChange
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatTube
import Canon.Lemmas.SeibergWitten.VortexPosition.StableTube
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatChart
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatRotation
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitAction
import Canon.Lemmas.SeibergWitten.VortexSurface.ShortOrbits
import Mathlib.NumberTheory.Real.Irrational

/-!
# The sheets of rigid currents

The ends of a rigid current at an elliptic orbit have sheets that wind as often as possible, since
the index of the current is one. So they are stable.

## Main results

* `SeibergWitten.VortexPosition.exists_isStableTube_of_hasWinding`: sheets that wind as often as
  possible are stable.
* `SeibergWitten.VortexPosition.exists_isStableTube`: the sheets of rigid currents.
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Function Manifold Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexEnd SeibergWitten.VortexSurface
open SeibergWitten.VortexLine hiding HasWinding
open scoped ContDiff Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.VortexPosition

/-- The windings of the sheets at the two ends of a cylinder with multiplicity `k`. -/
private theorem floor_eq_of_add_eq {θ : ℝ} (hθ : Irrational θ) {q q' j : ℕ} (hj : 0 < j)
    {W W' : ℤ} (hW : W ≤ ⌊q * θ⌋) (hW' : W' ≤ ⌊q' * -θ⌋)
    (h : ⌊(q + j : ℕ) * θ⌋ + ⌈(q + j : ℕ) * θ⌉ - 2 * W =
      ⌊(q' + j : ℕ) * θ⌋ + ⌈(q' + j : ℕ) * θ⌉ + 2 * W') :
    ⌊(q + j : ℕ) * θ⌋ = W + ⌊j * θ⌋ ∧ ⌈(q' + j : ℕ) * θ⌉ + W' = ⌈j * θ⌉ := by
  have h1 (m : ℕ) (hm : 0 < m) : ⌈m * θ⌉ = ⌊m * θ⌋ + 1 :=
    (Int.ceil_eq_floor_add_one_iff_notMem _).2 fun ⟨n, hn⟩ =>
      (hθ.natCast_mul hm.ne').ne_int n hn.symm
  have h2 : ⌊q * θ⌋ + ⌊j * θ⌋ ≤ ⌊(q + j : ℕ) * θ⌋ := by
    rw [Nat.cast_add, add_mul]
    exact Int.le_floor_add _ _
  have h3 : ⌈(q' + j : ℕ) * θ⌉ ≤ ⌈q' * θ⌉ + ⌈j * θ⌉ := by
    rw [Nat.cast_add, add_mul]
    exact Int.ceil_add_le _ _
  rw [mul_neg, Int.floor_neg] at hW'
  have h4 := h1 (q + j) (by lia)
  have h5 := h1 (q' + j) (by lia)
  have h6 := h1 j hj
  lia

/-- **Sheets that wind as often as possible** at both ends of a cylinder are stable. -/
theorem exists_isStableTube_of_hasWinding {τ φ S : ℝ} (hτ : 0 < τ) (hφ : Irrational (φ / (2 * π)))
    {q : ℤˣ → ℕ} {a : (ς : ℤˣ) → Fin (q ς) → ℂ → ℂ}
    (ha : ∀ ς : ℤˣ, IsSheets τ ((ς : ℤ) * φ) S (a ς))
    (hi : ∀ (ς : ℤˣ) (b : ℂ), S < b.re → Injective (a ς · b))
    (hne : ∀ ς j, ∃ b : ℂ, S < b.re ∧ a ς j b ≠ 0) {W : ℤˣ → ℤ}
    (hW : ∀ ς : ℤˣ, ∀ᶠ s : ℝ in atTop, HasWinding (fun t => pairProduct fun l =>
      exp (((ς : ℤ) * φ : ℝ) * t * I) * a ς l (s + τ * t * I)) 1 (W ς))
    (hb : ∀ (ς : ℤˣ) (l : ℕ) (b : Fin l → ℕ), (∀ i, 0 < b i) → ∑ i, b i = q ς →
      writheBound ((ς : ℤ) * φ / (2 * π)) b ≤ W ς) {k : ℕ}
    (hk : k ≠ 0 → ∃ V : ℤˣ → ℤ,
      (∀ ς : ℤˣ, ∀ᶠ s : ℝ in atTop, HasWinding (fun t => ∏ l,
        exp (((ς : ℤ) * φ : ℝ) * t * I) * a ς l (s + τ * t * I)) 1 (V ς)) ∧
      ∀ j : ℕ, 0 < j → j ≤ k →
        ⌊(q 1 + j : ℕ) * (φ / (2 * π))⌋ + ⌈(q 1 + j : ℕ) * (φ / (2 * π))⌉ - 2 * V 1 =
          ⌊(q (-1) + j : ℕ) * (φ / (2 * π))⌋ + ⌈(q (-1) + j : ℕ) * (φ / (2 * π))⌉ + 2 * V (-1)) :
    ∃ S' ≥ S, IsStableTube τ φ S' k (a 1) (a (-1)) := by
  have h0 (j : ℕ) (hj : 0 < j) : exp (j * φ * I) ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
    refine (hφ.natCast_mul hj.ne').ne_int n ?_
    rw [← mul_div_assoc, div_eq_iff Real.two_pi_pos.ne']
    exact ofReal_injective (mul_right_cancel₀ I_ne_zero (by push_cast; rw [hn]; ring))
  choose S₁ h1 using fun ς => exists_le_prod hτ (ha ς).differentiableOn (ha ς).exists_apply_add
    (ha ς).tendsto (hi ς) (hne ς) (hW ς) (hb ς)
  have h2 (ς : ℤˣ) : ∃ S₂, ∀ b : ℂ, S₂ < b.re → ∀ j, a ς j b ≠ 0 := by
    obtain ⟨σ, hσ⟩ := (ha ς).exists_apply_add
    obtain ⟨μ, c, hμ, h⟩ :=
      VortexEnd.exists_rates hτ (ha ς).differentiableOn hσ (ha ς).tendsto (hne ς)
    obtain ⟨S₂, h3⟩ := eventually_atTop.1 (eventually_comap.1
      (eventually_all.2 fun j => (h j).eventually_ne (hμ j).2.2))
    exact ⟨S₂, fun b hb j => right_ne_zero_of_mul (h3 _ hb.le b rfl j)⟩
  choose S₂ h2 using h2
  have h3 : ∃ S₃, k ≠ 0 → ∃ Λ Λ' : ℝ, (∃ c > 0, ∀ b : ℂ, S₃ < b.re →
      c * Real.exp (-(Λ * b.re)) ≤ ∏ i, ‖a 1 i b‖ ∧
        c * Real.exp (-(Λ' * b.re)) ≤ ∏ i, ‖a (-1) i b‖) ∧
    ∀ (j : ℕ) (μ : ℝ), 0 < j → j ≤ k → exp (μ * τ * I) = exp (j * φ * I) → μ ≤ -Λ ∨ Λ' ≤ μ := by
    by_cases hk0 : k = 0
    · exact ⟨0, fun h => absurd hk0 h⟩
    obtain ⟨V, hV, h⟩ := hk hk0
    choose h4 c hc S₃ h5 using fun ς => exists_le_prod_univ hτ (ha ς).differentiableOn
      (ha ς).exists_apply_add (ha ς).tendsto (hne ς) (hV ς).frequently
    have h6 := h5 1
    have h7 := h5 (-1)
    have h8 := h4 1
    have h9 := h4 (-1)
    simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul, mul_neg,
      neg_div] at h6 h7 h8 h9
    refine ⟨max (S₃ 1) (S₃ (-1)), fun _ => ⟨(q 1 * φ - 2 * π * V 1) / τ,
      (-(q (-1) * φ) - 2 * π * V (-1)) / τ, ⟨min (c 1) (c (-1)), lt_min (hc 1) (hc (-1)),
        fun b hb => ⟨?_, ?_⟩⟩, le_or_le_of_floor_eq hτ h0 fun j hj hjk =>
          floor_eq_of_add_eq hφ hj h8 (by rwa [mul_neg]) (h j hj hjk)⟩⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans
        (h6 b (max_lt_iff.1 hb).1)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans
        (h7 b (max_lt_iff.1 hb).2)
  obtain ⟨S₃, h3⟩ := h3
  obtain ⟨S', hS⟩ := (((eventually_all.2 fun ς => eventually_ge_atTop (S₁ ς)).and
    (eventually_all.2 fun ς => eventually_ge_atTop (S₂ ς))).and
      ((eventually_ge_atTop S₃).and (eventually_ge_atTop S))).exists
  obtain ⟨⟨hS₁, hS₂⟩, hS₃, hS⟩ := hS
  have h4 (ς : ℤˣ) (j : ℕ) (μ : ℝ) (hj : j < q ς) (hμ : 0 < μ)
      (h : exp (μ * τ * I) = exp ((j + 1) * ((ς : ℤ) * φ : ℝ) * I)) :
      ∃ J : Finset (Fin (q ς)), J.card = j ∧ ∃ c > 0, ∀ b : ℂ, S' < b.re →
        c * Real.exp (-(μ * b.re)) ≤ ∏ i ∈ J, ‖a ς i b‖ := by
    obtain ⟨J, hJ, c, hc, h'⟩ := h1 ς j hj μ hμ h
    exact ⟨J, hJ, c, hc, fun b hb => h' b ((hS₁ ς).trans_lt hb)⟩
  exact ⟨S', hS,
    { pos := hτ
      exp_ne_one := h0
      isSheets := by simpa using (ha 1).mono hS
      isSheets_neg := by simpa using (ha (-1)).mono hS
      ne_zero := fun b hb => ⟨h2 1 b ((hS₂ 1).trans_lt hb), h2 (-1) b ((hS₂ (-1)).trans_lt hb)⟩
      exists_le_prod := fun j μ hj hμ h => h4 1 j μ hj hμ (by simpa using h)
      exists_le_prod_neg := fun j μ hj hμ h => h4 (-1) j μ hj hμ (by simpa using h)
      exists_rates := fun hk => by
        obtain ⟨Λ, Λ', ⟨c, hc, h5⟩, h6⟩ := h3 hk
        exact ⟨Λ, Λ', ⟨c, hc, fun b hb => h5 b (hS₃.trans_lt hb)⟩, h6⟩ }⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ : ℝ} {ι : Type} [Fintype ι]
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}
  (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α)
  (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁) (hJ : IsRegularStructure α J)
  (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T) (k : Fin R.card)

include hα hn hP hL hJ

/-- **Rigid currents have stable sheets** at orbits with multiplicities. -/
theorem exists_isStableTube {i : ι}
    (hi : 1 < (R.upper k).1.1 (T i).orbit ∨ 1 < (R.lower k).1.1 (T i).orbit) :
    ∃ (ν S : ℝ) (q q' : ℕ) (a : Fin q → ℂ → ℂ) (a' : Fin q' → ℂ → ℂ),
      (∀ t, (T i).rotation t = ν ∧ (T i).shear t = 0) ∧
      IsStableTube (T i).period (ν * (T i).period) S ((R.current k).rest (T i).orbit) a a' ∧
      (R.upper k).1.1 (T i).orbit = (R.current k).rest (T i).orbit + q ∧
      (R.lower k).1.1 (T i).orbit = (R.current k).rest (T i).orbit + q' ∧
      ∀ b x : ℂ, S < b.re → ‖x‖ < (T i).radius / 2 →
        ((T i).flatBox ν (b, x) ∈ (R.current k).graphCurve.image ↔ ∃ j, x = a j b) ∧
        ((T i).flatBox ν (-b, x) ∈ (R.current k).graphCurve.image ↔ ∃ j, x = a' j b) := by
  have hsh : (T i).shear = 0 := by
    by_contra h
    have h1 := (hP.isHyperbolicOrbit_iff i).2 h
    have h2 := (R.upper k).1.2.1.2 _ h1
    have h3 := (R.lower k).1.2.1.2 _ h1
    omega
  obtain ⟨ν, hνi, hν⟩ := hP.isFlatBelow.exists_rotation_eq hsh
  have hn' := contMDiff_direction (P.isLocalFrameOn 0) (P.datum 0).field
    (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero
  have hr := (T i).radius_pos
  set C := R.current k
  choose K Φ hΦ hK hθ hΦT using fun ς : ℤˣ =>
    exists_isFibredChart_tube hP.isReebFrame hP.isFlatBelow i ς (half_pos hr) (half_lt_self hr)
  let M (ς : ℤˣ) (i : ι) : ℕ := (if ς = 1 then (R.upper k).1.1 else (R.lower k).1.1) (T i).orbit
  have h1 (ς : ℤˣ) := exists_isPolynomialEnd_graphCurve hP.isReebFrame hP.isFlatBelow hP.isAdapted
    hn' (fun y => dotProduct_direction_self _ _ ((P.datum 0).field_ne_zero y)) C (fun O hO => by
      rcases Finset.mem_union.1 hO with hO | hO
      · exact hP.exists_orbit_eq_of_mem hα (R.upper k).1.2.1.1 ((R.upper k).2.trans hL) hO
      · exact hP.exists_orbit_eq_of_mem hα (R.lower k).1.2.1.1 ((R.lower k).2.trans hL) hO)
    (ς := ς) (M := M ς) fun i => rfl
  choose c hc hcm using h1
  have h2 (ς : ℤˣ) := (hc ς).exists_isSheets (hP.isAdapted i) hν
    (fun x hx i t => ne_of_mem_graphCurve C hx i t) (hcm ς i) (C.hasTurningSheets i ς) (half_pos hr)
    (half_lt_self hr) (hΦ ς) (hΦT ς) (hθ ς ν hν)
  choose hkM S a W ha hi' hZ hW hb using h2
  -- the sheets at both ends
  have hS₀ (ς : ℤˣ) : S ς ≤ max (S 1) (S (-1)) := by
    obtain rfl | rfl := Int.units_eq_one_or ς
    exacts [le_max_left _ _, le_max_right _ _]
  have hS (ς : ℤˣ) {s : ℝ} (hs : max (S 1) (S (-1)) < s) : S ς < s := (hS₀ ς).trans_lt hs
  have hne (ς : ℤˣ) (j : Fin (M ς i - C.rest (T i).orbit)) :
      ∃ b : ℂ, max (S 1) (S (-1)) < b.re ∧ a ς j b ≠ 0 := by
    have hO : (T i).orbit ∈ Manifold3.reebOrbits α' :=
      ⟨_, _, LinearTube.isReebOrbit hP.isReebFrame (hP.isFlatBelow.field_eq i),
        (T i).range_core⟩
    obtain ⟨s, hs, _, ⟨⟨t, z⟩, hz, rfl⟩, h⟩ := C.exists_notMem_image_graphCurve hα hn
      (P.isLocalFrameOn 0) hJ hP.isReebFrame.isContactForm
      (isTamedStructure_leftMul hP.isReebFrame) hO ς (max (S 1) (S (-1)))
    obtain rfl : z = 0 := hz
    refine ⟨⟨s, (ς : ℤ) * t⟩, hs, fun h0 => h ((hZ ς s t 0 (hS ς hs) ?_).2 ⟨j, ?_⟩)⟩
    · rw [norm_zero]
      exact half_pos hr
    · rw [mul_zero, h0]
  have hς (ς : ℤˣ) : ((ς : ℤ) : ℝ) * ((ς : ℤ) : ℝ) = 1 := by
    exact_mod_cast Int.units_coe_mul_self ς
  have hνφ (ς : ℤˣ) : (ς : ℤ) * ν * (T i).period = (ς : ℤ) * (ν * (T i).period) := mul_assoc _ _ _
  have hk (h : C.rest (T i).orbit ≠ 0) := exists_hasWinding_of_hasTurningEnds (half_pos hr)
    (half_lt_self hr) hΦ hΦT (fun ς => hθ ς ν hν) (fun ς => (ha ς).tendsto)
    (fun ς b hb => (hi' ς b (hS ς hb)).1) (fun ς s t z hs => hZ ς s t z (hS ς hs))
    (C.hasTurningEnds i h)
  simp only [hνφ] at ha hW hb hk
  obtain ⟨S', hS', h⟩ := exists_isStableTube_of_hasWinding (T i).period_pos hνi
    (fun ς => (ha ς).mono (hS₀ ς)) (fun ς b hb => (hi' ς b (hS ς hb)).1) hne hW hb hk
  have hX (ς : ℤˣ) (b x : ℂ) (hb : S' < b.re) (hx : ‖x‖ < (T i).radius / 2) :
      (((ς : ℤ) * b.re, T i ((ς : ℤ) * b.im, exp (ν * ((ς : ℤ) * b.im : ℝ) * I) * x)) ∈
        C.graphCurve.image ↔ ∃ j, x = a ς j b) := by
    rw [hZ ς _ _ _ (hS ς (hS'.trans_lt hb))]
    · rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul, ← mul_assoc, hς, one_mul]
    · rwa [norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul]
  have hM : M (-1) i = (R.lower k).1.1 (T i).orbit := by
    simp only [M, if_neg (by decide : (-1 : ℤˣ) ≠ 1)]
  refine ⟨ν, S', _, _, a 1, a (-1), hν, h, (Nat.add_sub_cancel' (hkM 1)).symm,
    hM ▸ (Nat.add_sub_cancel' (hkM (-1))).symm, fun b x hb hx => ⟨?_, ?_⟩⟩
  · simpa [LinearTube.flatBox] using hX 1 b x hb hx
  · simpa [LinearTube.flatBox] using hX (-1) b x hb hx

end SeibergWitten.VortexPosition
