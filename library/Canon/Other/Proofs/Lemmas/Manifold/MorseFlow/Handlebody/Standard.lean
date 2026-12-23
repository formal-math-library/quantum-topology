import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyModel.Bands
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.FaceDiscs
import Canon.Other.Proofs.Lemmas.Topology.DirectionDiscs
import Mathlib.Topology.LocallyFinite

/-!
# A side of a Heegaard flow is a standard handlebody

The side below a time above all tubes is a ball with slabs attached along their faces, and so is
the standard handlebody cut above its holes. Seen from the centres the faces are discs of
directions; a diffeomorphism of punctured space commuting with dilations matches their germs and
two squeezes match the discs. So the two balls with slabs are homeomorphic.

## Main results

* `HeegaardFlow.MiddleSurface.SaddleBands.exists_homeomorph_directions`: the matching of the discs;
* `HeegaardFlow.MiddleSurface.SaddleBands.nonempty_homeomorph_standardHandlebody`.
-/

noncomputable section

open Set Filter Function Real Metric
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow.MiddleSurface.SaddleBands

open HandlebodyModel

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} {m : H.MiddleSurface}
  (B : m.SaddleBands) {g : ℕ} (e : Fin g ≃ H.zeros 1)

/-- The point of a flat disc facing a point of the disc of a face. -/
def faceDiscPoint (q : H.zeros 1) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (B.radius q * (faceProfile ‖z‖ / ‖z‖)) • z

/-- A homeomorphism of space keeping lengths which carries the bands of the model, run by square
coordinates, to the flat discs beside the saddles, as the slabs run them. -/
theorem exists_homeomorph_directions
    (hpos : ∀ q, PreservesOrientationAt (standardOrientation 3) M.orientation (B.chart q).symm 0)
    {E : EuclideanSpace ℝ (Fin 3) → M.carrier} (hE : H.IsBasinChart E)
    (hray : ∀ j b, B.faceVector E (e j) b 0 ∈ Cone.offRay)
    {k₁ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}
    (hk₁ : ∀ a, squareGauge a ≤ 1 → k₁ a = (squareGauge a / ‖a‖) • a) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), (∀ x, ‖Ψ x‖ = ‖x‖) ∧
      ∀ j b a, squareGauge a ≤ 1 →
        Ψ (‖sidePoint j (bandSign b) a‖⁻¹ • sidePoint j (bandSign b) a) =
          ‖B.faceVector E (e j) b (B.faceDiscPoint (e j) (k₁ a))‖⁻¹ •
            B.faceVector E (e j) b (B.faceDiscPoint (e j) (k₁ a)) := by
  let S : Fin g × Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun i => sidePoint i.1 (bandSign i.2)
  let T : Fin g × Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun i u => B.faceVector E (e i.1) i.2 (B.radius (e i.1) • u)
  have hrad : ∀ q, |B.radius q| = B.radius q := fun q => abs_of_pos (B.radius_pos q)
  have hhalf : ∀ (q : H.zeros 1) (u : EuclideanSpace ℝ (Fin 2)), ‖u‖ ≤ 1 / 2 →
      ‖B.radius q • u‖ ≤ B.radius q / 2 := fun q u hu => by
    rw [norm_smul, Real.norm_eq_abs, hrad]
    nlinarith [B.radius_pos q]
  -- the germs
  have hQ : ∀ i : Fin g × Bool,
      Cone.IsConeGerm (footGerm E (B.chart (e i.1)) (B.faceLevel i.2)) ∧
      ∀ o, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace o) (standardOrientation 3)
          (footSlab (B.faceLevel i.2)) 0 →
        PreservesOrientationAt (ManifoldOrientation.ofVectorSpace o) (standardOrientation 3)
          (footGerm E (B.chart (e i.1)) (B.faceLevel i.2)) 0 := fun i =>
    hE.isConeGerm_footGerm (B.isLinearChart _) (B.radius_pos _) (B.box_subset _) (hpos _) (e i.1).2
      (by rw [B.abs_faceLevel]; linarith [B.two_mul_thickness_le (e i.1), B.thickness_pos])
      (B.faceLevel_ne_zero _) (by
        have h := hray i.1 i.2
        rwa [← B.footGerm_join (e i.1) i.2 0, Prod.mk_zero_zero, map_zero] at h)
  have hinj : ∀ {V : Fin g × Bool → EuclideanSpace ℝ (Fin 3)},
      (∀ i, V i ∈ Cone.offRay) → (∀ i i' (a : ℝ), 0 < a → V i = a • V i' → i = i') →
      Injective fun i => Cone.planeProj (Cone.coneCoord (V i)) := fun {V} hoff hV i i' h => by
    refine hV i i' (exp (Cone.coneCoord (V i) 0 - Cone.coneCoord (V i') 0)) (exp_pos _) ?_
    simp only at h
    calc V i = Cone.coneMap (Cone.join (Cone.coneCoord (V i') 0 +
          (Cone.coneCoord (V i) 0 - Cone.coneCoord (V i') 0),
          Cone.planeProj (Cone.coneCoord (V i')))) := by
          rw [add_sub_cancel, ← h, Cone.join_planeProj, Cone.coneMap_coneCoord (hoff i)]
      _ = _ := by rw [Cone.coneMap_add_height, Cone.coneMap_coneCoord (hoff i')]
  have hPd : Injective fun i : Fin g × Bool =>
      Cone.planeProj (Cone.coneCoord (bandGerm i.1 i.2 0)) :=
    hinj (fun i => (isConeGerm_bandGerm i.1 i.2).mem_offRay) fun i i' a ha h => by
      simp only [bandGerm, map_zero, PiLp.zero_apply, exp_zero, one_smul] at h
      obtain ⟨h1, h2, -⟩ := sidePoint_ray ha (by simp) (by simp) h
      exact Prod.ext h1 h2
  have hQd : Injective fun i : Fin g × Bool =>
      Cone.planeProj (Cone.coneCoord (footGerm E (B.chart (e i.1)) (B.faceLevel i.2) 0)) :=
    hinj (fun i => (hQ i).1.mem_offRay) fun i i' a ha h => by
      rw [← map_zero Cone.join, ← Prod.mk_zero_zero, B.footGerm_join, B.footGerm_join] at h
      obtain ⟨h1, h2, -⟩ := B.faceVector_ray hE ha
        (by rw [norm_zero]; exact (half_pos (B.radius_pos _)).le)
        (by rw [norm_zero]; exact (half_pos (B.radius_pos _)).le) h
      exact Prod.ext (e.injective h1) h2
  obtain ⟨G, G', hl, hr, hG0, hGs, hGd, hgerm⟩ := Cone.exists_scalingDiffeo_germs
    (fun i : Fin g × Bool => isConeGerm_bandGerm i.1 i.2) (fun i => (hQ i).1) hPd hQd
    fun i => by
      refine ⟨_, preservesOrientationAt_bandGerm i.1 i.2, (hQ i).2 _ ?_⟩
      have hd := det_fderiv_footSlab (B.faceLevel i.2)
      cases h : i.2 <;> simp only [h, faceLevel] at hd ⊢
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_neg] at hd ⊢
        exact GraphSplitting.preservesOrientationAt_iff_det_pos.2 (by rw [hd]; exact
            B.thickness_pos)
      · simp only [↓reduceIte] at hd ⊢
        exact preservesOrientationAt_neg_standard_of_det_neg
          (by rw [hd]; exact neg_lt_zero.2 B.thickness_pos)
  -- how far the germs agree
  have hev : ∀ i : Fin g × Bool, ∀ᶠ u : EuclideanSpace ℝ (Fin 2) in 𝓝 0,
      G (S i u) = B.faceVector E (e i.1) i.2 u := fun i => by
    have ht : Tendsto (fun u : EuclideanSpace ℝ (Fin 2) => Cone.join ((0 : ℝ), u)) (𝓝 0) (𝓝 0) :=
      (Cone.join.continuous.comp (continuous_const.prodMk continuous_id)).tendsto' 0 0
        (by simp only [comp_apply, id, Prod.mk_zero_zero, map_zero])
    filter_upwards [ht.eventually (hgerm i)] with u hu
    rw [B.footGerm_join, bandGerm, Cone.planeProj_join] at hu
    simpa [S] using hu
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hev)
  obtain ⟨ε, hε, hεδ, hε1, hεr⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε < 1 ∧
      ∀ i : Fin g × Bool, ε < 2 / 5 * B.radius (e i.1) := by
    have hev' : ∀ᶠ x : ℝ in 𝓝[>] 0, x < δ ∧ x < 1 ∧ ∀ i : Fin g × Bool,
        x < 2 / 5 * B.radius (e i.1) :=
      nhdsWithin_le_nhds ((eventually_lt_nhds hδ).and ((eventually_lt_nhds one_pos).and
        (eventually_all.2 fun i =>
          eventually_lt_nhds (mul_pos (by norm_num) (B.radius_pos (e i.1))))))
    obtain ⟨x, ⟨h1, h2, h3⟩, h0⟩ := (hev'.and self_mem_nhdsWithin).exists
    exact ⟨x, h0, h1, h2, h3⟩
  -- the squeezes
  obtain ⟨k, hk, hkout⟩ := exists_square_squeeze hε (by linarith)
  obtain ⟨K, K', hKl, hKr, hK0, hKc, hKc', hKs, hKF⟩ := exists_equivariant_squeeze (F := S)
    (k := fun _ => k) (show (3 : ℝ) / 2 < 7 / 4 by norm_num)
    (fun i => (continuous_sidePoint _ _).continuousOn) (fun i u hu => sidePoint_ne_zero _ _ hu)
    (fun i i' u u' a ha hu hu' h => by
      obtain ⟨h1, h2, h3⟩ := sidePoint_ray ha hu hu' h
      exact ⟨Prod.ext h1 h2, h3⟩) (fun _ => hkout)
  have hkA : ∀ i : Fin g × Bool, ∃ kA : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      (∀ z, ‖z‖ ≤ 1 → kA ((ε / B.radius (e i.1)) • z) = (faceProfile ‖z‖ / ‖z‖) • z) ∧
      ∀ u, 9 / 20 ≤ ‖u‖ → kA u = u := fun i => by
    set r := B.radius (e i.1)
    have hr : 0 < r := B.radius_pos _
    have hle : ∀ u : EuclideanSpace ℝ (Fin 2), r / ε * ‖u‖ ≤ 1 → ‖u‖ ≤ ε / r := fun u hu => by
      rw [div_mul_eq_mul_div, div_le_one hε] at hu
      rw [le_div_iff₀ hr]; linarith
    obtain ⟨kA, h1, h2⟩ := exists_homeomorph_rays (p := fun u => r / ε * ‖u‖)
      (τ := fun u : EuclideanSpace ℝ (Fin 2) => faceProfile (r / ε * ‖u‖)) (L := 9 / 20)
      (by fun_prop)
      (fun a u ha => by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]; ring)
      (fun u hu => mul_pos (div_pos hr hε) (norm_pos_iff.2 hu))
      (fun u hu => (hle u hu).trans_lt (by rw [div_lt_iff₀ hr]; linarith [hεr i]))
      ((continuous_faceProfile.comp (by fun_prop)).continuousOn)
      (by norm_num [faceProfile])
      (fun u hu => (faceProfile_bounds (by positivity) hu).2.trans_lt (by norm_num))
      fun u a ha ha1 _ hu0 => faceProfile_strictMono <| by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
        have := norm_pos_iff.2 hu0
        have := div_pos hr hε
        nlinarith [mul_pos this (norm_pos_iff.2 hu0)]
    refine ⟨kA, fun z hz => ?_, h2⟩
    have hn : r / ε * ‖(ε / r) • z‖ = ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε hr)]; field_simp
    rw [h1 _ (hn ▸ hz), hn, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε hr), smul_smul]
    congr 1
    field_simp
  choose kA hkA hkAout using hkA
  obtain ⟨L, L', hLl, hLr, hL0, hLc, hLc', hLs, hLF⟩ := exists_equivariant_squeeze (F := T)
    (k := kA) (show (9 : ℝ) / 20 < 1 / 2 by norm_num)
    (fun i => (B.continuousOn_faceVector hE _ _).comp (continuous_const_smul _).continuousOn
      fun u hu => mem_ball_zero_iff.2 (by
        rw [norm_smul, Real.norm_eq_abs, hrad]
        nlinarith [mem_ball_zero_iff.1 hu, B.radius_pos (e i.1)]))
    (fun i u hu => B.faceVector_ne_zero hE _ _ (hhalf _ u hu.le))
    (fun i i' u u' a ha hu hu' h => by
      obtain ⟨h1, h2, h3⟩ := B.faceVector_ray hE ha (hhalf _ u hu.le) (hhalf _ u' hu'.le) h
      obtain rfl : i = i' := Prod.ext (e.injective h1) h2
      exact ⟨rfl, smul_right_injective _ (B.radius_pos _).ne' h3⟩) hkAout
  -- the combination
  have hne : ∀ {f f' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}, LeftInverse f' f →
      f 0 = 0 → MapsTo f {0}ᶜ {0}ᶜ := fun {f f'} hf h0 x hx h =>
    hx (hf.injective ((show f x = 0 from h).trans h0.symm))
  have hinv0 : ∀ {f f' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}, LeftInverse f' f →
      f 0 = 0 → f' 0 = 0 := fun {f f'} hf h0 => by
    conv_lhs => rw [← h0]
    exact hf 0
  have hGc : ContinuousOn G {0}ᶜ := fun x hx =>
    (hGd x hx).1.contMDiffAt.continuousAt.continuousWithinAt
  have hGc' : ContinuousOn G' {0}ᶜ := fun x hx =>
    (hGd x hx).2.1.contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_norm_eq (G := L ∘ G ∘ K) (G' := K' ∘ G' ∘ L')
    (fun x => by simp only [comp_apply]; rw [hLl, hl, hKl])
    (fun x => by simp only [comp_apply]; rw [hKr, hr, hLr])
    (by simp only [comp_apply, hK0, hG0, hL0])
    (hLc.comp (hGc.comp hKc (hne hKl hK0)) ((hne hl hG0).comp (hne hKl hK0)))
    (hKc'.comp (hGc'.comp hLc' (hne hLr (hinv0 hLl hL0)))
      ((hne hr (hinv0 hl hG0)).comp (hne hLr (hinv0 hLl hL0))))
    fun a ha x => by
      simp only [comp_apply]
      rw [hKs a ha, ← exp_log ha, hGs, exp_log ha, hLs a ha]
  refine ⟨Ψ, fun x => (hΨ x).2, fun j b a ha => ?_⟩
  set z := k₁ a
  have hga : 0 ≤ squareGauge a := (abs_nonneg _).trans (le_max_left _ _)
  have hz : ‖z‖ ≤ 1 := by
    rw [show z = _ from hk₁ a ha]
    by_cases h0 : a = 0
    · simp [h0]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hga (norm_nonneg a)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)]
      exact ha
  have hn : ‖a‖ < 7 / 4 := (norm_lt_of_squareGauge_le ha).trans (by norm_num)
  have hrj := B.radius_pos (e j)
  have hKa : K (S (j, b) a) = S (j, b) (ε • z) := by
    rw [hKF (j, b) a hn, hk a ha, show z = _ from hk₁ a ha, smul_smul]
  have hεz : ‖ε • z‖ ≤ ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le hz
  have hGa : G (S (j, b) (ε • z)) = T (j, b) ((ε / B.radius (e j)) • z) := by
    rw [hball (y := ε • z) (by rw [dist_zero_right]; linarith) (j, b)]
    simp only [T, smul_smul, mul_div_cancel₀ _ hrj.ne']
  have hu : ‖(ε / B.radius (e j)) • z‖ < 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε hrj)]
    have h1 : ε / B.radius (e j) < 2 / 5 := by rw [div_lt_iff₀ hrj]; exact hεr (j, b)
    nlinarith [norm_nonneg z, div_pos hε hrj]
  have hLa : L (T (j, b) ((ε / B.radius (e j)) • z)) =
      B.faceVector E (e j) b (B.faceDiscPoint (e j) z) := by
    rw [hLF (j, b) _ hu, hkA (j, b) z hz]
    simp only [T, faceDiscPoint, smul_smul]
  set w := sidePoint j (bandSign b) a
  have hw : w ≠ 0 := sidePoint_ne_zero j b hn
  have hw' : 0 < ‖w‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hw)
  rw [(hΨ _).1]
  simp only [comp_apply]
  rw [hKs _ hw', show K w = _ from hKa, ← exp_log hw', hGs, exp_log hw', hLs _ hw', hGa, hLa,
    norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hw',
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hw), smul_smul]
  congr 1
  field_simp [norm_ne_zero_iff.2 hw]

/-- The point of the standard handlebody in the slot of the hole `j` at the place `a` of the
cross-section given by the parameter `s`. -/
def slotPoint (j : Fin g) (q : EuclideanSpace ℝ (Fin 2) × ℝ) : ℂ × ℝ :=
  (slot j q.2 (q.1 0), (q.1 1 + 1) / 2)

omit B e in
theorem slotPoint_mem (j : Fin g) {q : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hq : q ∈ {a | squareGauge a ≤ 1} ×ˢ Icc (-1 : ℝ) 1) :
    slotPoint j q ∈ standardHandlebody g := by
  obtain ⟨ha, hs⟩ := hq
  obtain ⟨h0, h1⟩ := max_le_iff.1 (show max |q.1 0| |q.1 1| ≤ 1 from ha)
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  exact ⟨slot_mem j (abs_le.2 hs) h0, by dsimp [slotPoint]; linarith,
    by dsimp [slotPoint]; linarith⟩

omit B e in
theorem isCompact_squareSlot :
    IsCompact ({a : EuclideanSpace ℝ (Fin 2) | squareGauge a ≤ 1} ×ˢ Icc (-1 : ℝ) 1) :=
  ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2)).of_isClosed_subset
    (isClosed_le continuous_squareGauge continuous_const) fun _ ha =>
      mem_closedBall_zero_iff.2 (norm_lt_of_squareGauge_le ha).le).prod isCompact_Icc

/-- Below a time above all tubes a flow with as many saddles as holes is the standard
handlebody. -/
theorem nonempty_homeomorph_standardHandlebody
    (hpos : ∀ q, PreservesOrientationAt (standardOrientation 3) M.orientation (B.chart q).symm 0)
    {c : ℝ} (hc : B.IsAboveTubes c) (e : Fin g ≃ H.zeros 1) :
    Nonempty (standardHandlebody g ≃ₜ m.sideBelow c) := by
  classical
  -- the chart of the basin with the centres of the faces off the ray
  obtain ⟨E, hE, hE'⟩ := H.exists_isBasinChart_offRay
    (range fun i : Fin g × Bool => B.facePoint (e i.1) i.2 0) (finite_range _) (by
      rintro ⟨i, h⟩
      obtain ⟨E₀, hE₀⟩ := H.exists_isBasinChart
      exact (B.facePoint_mem_basin hE₀ (e i.1) i.2
        (by rw [norm_zero]; exact (half_pos (B.radius_pos _)).le)).2 h)
  have hray : ∀ j b, B.faceVector E (e j) b 0 ∈ Cone.offRay := fun j b => by
    obtain ⟨y, hy⟩ := (B.facePoint_mem_basin hE (e j) b
      (by rw [norm_zero]; exact (half_pos (B.radius_pos _)).le)).1
    rw [faceVector, ← hy, leftInverse_invFun hE.injective]
    exact hE' y (hy ▸ ⟨(j, b), rfl⟩)
  obtain ⟨k₁, hk₁, -⟩ := exists_square_squeeze zero_lt_one (by norm_num : (1 : ℝ) < 3 / 2)
  simp only [one_mul] at hk₁
  have hknorm : ∀ a, squareGauge a ≤ 1 → ‖k₁ a‖ ≤ 1 := fun a ha => by
    have hga : 0 ≤ squareGauge a := (abs_nonneg _).trans (le_max_left _ _)
    rw [hk₁ a ha, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hga (norm_nonneg a))]
    by_cases h0 : ‖a‖ = 0
    · rw [h0, mul_zero]; exact zero_le_one
    · rwa [div_mul_cancel₀ _ h0]
  have hksurj : ∀ z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ a, squareGauge a ≤ 1 ∧ k₁ a = z := fun z => by
    by_cases h0 : (z : EuclideanSpace ℝ (Fin 2)) = 0
    · exact ⟨0, by simp [squareGauge], by rw [hk₁ 0 (by simp [squareGauge]), h0, smul_zero]⟩
    · have hg := squareGauge_pos h0
      have hn := norm_pos_iff.2 h0
      have e1 : squareGauge ((‖(z : EuclideanSpace ℝ (Fin 2))‖ / squareGauge z) •
          (z : EuclideanSpace ℝ (Fin 2))) = ‖(z : EuclideanSpace ℝ (Fin 2))‖ := by
        rw [squareGauge_smul (by positivity), div_mul_cancel₀ _ hg.ne']
      refine ⟨_, e1.le.trans (mem_closedBall_zero_iff.1 z.2), ?_⟩
      rw [hk₁ _ (e1.le.trans (mem_closedBall_zero_iff.1 z.2)), e1, smul_smul, norm_smul,
        Real.norm_eq_abs, abs_of_pos (div_pos hn hg)]
      rw [show ‖(z : EuclideanSpace ℝ (Fin 2))‖ / (‖(z : EuclideanSpace ℝ (Fin 2))‖ /
          squareGauge z * ‖(z : EuclideanSpace ℝ (Fin 2))‖) *
          (‖(z : EuclideanSpace ℝ (Fin 2))‖ / squareGauge z) = 1 by field_simp, one_smul]
  obtain ⟨Ψ, hΨn, hΨ⟩ := B.exists_homeomorph_directions e hpos hE hray hk₁
  obtain ⟨ρ, hρ⟩ := exists_homeomorph_body (g := g)
  obtain ⟨φ, hφint, hφray⟩ := B.exists_homeomorph_slabFreePart hc hE
  -- the slabs of the model
  set D : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {a | squareGauge a ≤ 1} ×ˢ Icc (-1 : ℝ) 1
  have : CompactSpace D := isCompact_iff_compactSpace.1 isCompact_squareSlot
  let U : Fin g → D → standardHandlebody g := fun j q => ⟨slotPoint j q, slotPoint_mem j q.2⟩
  let W : D → SlabDomain := fun q =>
    (⟨k₁ q.1.1, mem_closedBall_zero_iff.2 (hknorm _ q.2.1)⟩, ⟨q.1.2, q.2.2⟩)
  have hUc : ∀ j, Continuous (U j) := fun j => Continuous.subtype_mk
    ((((continuous_slot j).comp (f := fun q : D => (q.1.2, q.1.1 0))
      (by fun_prop))).prodMk (by fun_prop)) _
  have hWc : Continuous W := by fun_prop
  have hUW : ∀ {i j : Fin g} {q q' : D}, U i q = U j q' → i = j ∧ q = q' := fun {i j q q'} h => by
    have h' := congrArg Subtype.val h
    obtain ⟨h0, h1⟩ := max_le_iff.1 (show max |q.1.1 0| |q.1.1 1| ≤ 1 from q.2.1)
    obtain ⟨h0', h1'⟩ := max_le_iff.1 (show max |q'.1.1 0| |q'.1.1 1| ≤ 1 from q'.2.1)
    obtain ⟨rfl, hs, hτ⟩ := slot_injective (abs_le.2 q.2.2) h0 (abs_le.2 q'.2.2) h0'
      (congrArg Prod.fst h')
    have ht := congrArg Prod.snd h'
    simp only [U, slotPoint] at ht
    refine ⟨rfl, Subtype.ext (Prod.ext (PiLp.ext fun l => ?_) hs)⟩
    fin_cases l
    exacts [hτ, show q.1.1 1 = q'.1.1 1 by linarith]
  have hbody : ∀ (j : Fin g) (q : D),
      (U j q : ℂ × ℝ) ∈ body g ×ˢ Icc (0 : ℝ) 1 ↔ |q.1.2| = 1 := fun j q => by
    obtain ⟨h0, -⟩ := max_le_iff.1 (show max |q.1.1 0| |q.1.1 1| ≤ 1 from q.2.1)
    exact ⟨fun h => (slot_mem_body_iff j (abs_le.2 q.2.2) h0).1 h.1,
      fun h => ⟨(slot_mem_body_iff j (abs_le.2 q.2.2) h0).2 h, (slotPoint_mem j q.2).2⟩⟩
  have hcover : ∀ x : standardHandlebody g, (x : ℂ × ℝ) ∉ body g ×ˢ Icc (0 : ℝ) 1 →
      ∃ j q, U j q = x := fun x hx => by
    rcases discWithHoles_eq.le x.2.1 with h | h
    · exact absurd ⟨h, x.2.2⟩ hx
    · obtain ⟨j, ⟨s, τ⟩, ⟨hs, hτ⟩, e⟩ := mem_iUnion.1 h
      obtain ⟨t0, t1⟩ := x.2.2
      refine ⟨j, ⟨(!₂[τ, 2 * (x : ℂ × ℝ).2 - 1], s), ?_, hs⟩, Subtype.ext ?_⟩
      · simp only [squareGauge, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact max_le (abs_le.2 hτ) (abs_le.2 ⟨by linarith, by linarith⟩)
      · refine Prod.ext ?_ ?_
        · simpa [U, slotPoint] using e
        · simp [U, slotPoint]
  -- the two ways agree on the walls
  let onBody : ↥(body g ×ˢ Icc (0 : ℝ) 1) → M.carrier := fun p =>
    φ ⟨Ψ (ρ p), mem_closedBall_zero_iff.2 ((hΨn _).le.trans (mem_closedBall_zero_iff.1 (ρ p).2))⟩
  have hagree : ∀ (j : Fin g) (q : D) (h : |q.1.2| = 1),
      onBody ⟨U j q, (hbody j q).2 h⟩ = B.slab (e j) c (W q) := fun j q h => by
    obtain ⟨h0, -⟩ := max_le_iff.1 (show max |q.1.1 0| |q.1.1 1| ≤ 1 from q.2.1)
    obtain ⟨b, hb⟩ : ∃ b : Bool, q.1.2 = bandSign b := by
      rcases (abs_eq zero_le_one).1 h with h | h
      exacts [⟨true, by simp [h, bandSign]⟩, ⟨false, by simp [h, bandSign]⟩]
    have hfree : B.slab (e j) c (W q) ∈ B.slabFreePart c := by
      refine ⟨B.slab_mem_sideBelow hc _ _, fun hm => ?_⟩
      obtain ⟨q', hw⟩ := mem_iUnion.1 hm
      obtain ⟨w, hw1, hw2⟩ := hw
      obtain ⟨-, rfl⟩ := B.slab_injective q' hc hw2
      exact hw1.ne h
    set x := φ.symm ⟨_, hfree⟩
    have hφx : (φ x : M.carrier) = B.slab (e j) c (W q) := by simp [x]
    have hx1 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      refine (mem_closedBall_zero_iff.1 x.2).eq_or_lt.resolve_right fun hlt => ?_
      have hi := hφint x hlt
      rw [hφx] at hi
      let γ : ℝ → SlabDomain := fun t => ((W q).1, projIcc (-1) 1 (by norm_num) (t * q.1.2))
      have hγ1 : γ 1 = W q := Prod.ext rfl (by simp [γ, W, projIcc_of_mem _ q.2.2])
      have hev : ∀ᶠ t in 𝓝 (1 : ℝ), B.slab (e j) c (γ t) ∈ interior (B.slabFreePart c) :=
        ((B.continuous_slab (e j)).comp (f := γ) (by fun_prop)).tendsto' 1 _ (by rw [comp_apply,
            hγ1])
          |>.eventually (isOpen_interior.mem_nhds hi)
      obtain ⟨t, ht, ⟨ht0, ht1⟩⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one))).exists
      refine (interior_subset ht).2 (mem_iUnion.2 ⟨e j, γ t, ?_, rfl⟩)
      have hm : |t * q.1.2| < 1 := by rw [abs_mul, h, mul_one, abs_of_pos ht0]; exact ht1
      simpa [γ, projIcc_of_mem _ (abs_le.1 hm.le)] using hm
    obtain ⟨a, ha, hax⟩ := hφray x
    obtain ⟨a', ha', hax'⟩ := B.exists_invFun_slab_eq hE (c := c) (e j) b (w := W q)
      (by simpa [W, bandSign] using hb)
    rw [← hφx, hax, leftInverse_invFun hE.injective] at hax'
    set v := B.faceVector E (e j) b (B.faceDiscPoint (e j) (k₁ q.1.1))
    have hxv : (x : EuclideanSpace ℝ (Fin 3)) = ‖v‖⁻¹ • v := by
      have e1 : (x : EuclideanSpace ℝ (Fin 3)) = (a' / a) • v := by
        rw [div_eq_inv_mul, mul_smul, show a' • v = a • (x :
            EuclideanSpace ℝ (Fin 3)) from hax'.symm,
          inv_smul_smul₀ ha.ne']
      have e2 := hx1
      rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ha' ha)] at e2
      rw [e1, eq_inv_of_mul_eq_one_left e2]
    set p : ↥(body g ×ˢ Icc (0 : ℝ) 1) := ⟨U j q, (hbody j q).2 h⟩
    have hp := hρ j (bandSign b) (q.1.1 0) p (abs_bandSign b) h0 (by rw [← hb]; rfl)
    have hpa : !₂[q.1.1 0, 2 * (p : ℂ × ℝ).2 - 1] = q.1.1 := by
      ext l
      fin_cases l <;> simp [p, U, slotPoint]; ring
    rw [hpa] at hp
    rw [← hφx]
    refine congrArg (fun y => (φ y : M.carrier)) (Subtype.ext ?_)
    rw [hxv]
    show Ψ (ρ p) = _
    rw [hp]
    exact hΨ j b _ q.2.1
  -- the homeomorphism
  let f : standardHandlebody g → M.carrier := fun x =>
    if h : (x : ℂ × ℝ) ∈ body g ×ˢ Icc (0 : ℝ) 1 then onBody ⟨x, h⟩
    else B.slab (e (hcover x h).choose) c (W (hcover x h).choose_spec.choose)
  have hfU : ∀ j q, f (U j q) = B.slab (e j) c (W q) := fun j q => by
    by_cases h : (U j q : ℂ × ℝ) ∈ body g ×ˢ Icc (0 : ℝ) 1
    · simp only [f, dif_pos h]
      exact hagree j q ((hbody j q).1 h)
    · simp only [f, dif_neg h]
      obtain ⟨h1, h2⟩ := hUW (hcover _ h).choose_spec.choose_spec
      rw [h2, h1]
  have hcont : Continuous f := by
    let S : Option (Fin g) → Set (standardHandlebody g) := fun o =>
      o.elim (Subtype.val ⁻¹' (body g ×ˢ Icc (0 : ℝ) 1)) fun j => range (U j)
    refine (locallyFinite_of_finite S).continuous (eq_univ_of_forall fun x => ?_) (fun o => ?_)
      fun o => ?_
    · by_cases h : (x : ℂ × ℝ) ∈ body g ×ˢ Icc (0 : ℝ) 1
      · exact mem_iUnion.2 ⟨none, h⟩
      · obtain ⟨j, q, e⟩ := hcover x h
        exact mem_iUnion.2 ⟨some j, q, e⟩
    · cases o with
      | none => exact ((isClosed_body).prod isClosed_Icc).preimage continuous_subtype_val
      | some j => exact (isCompact_range (hUc j)).isClosed
    · rw [continuousOn_iff_continuous_domRestrict]
      cases o with
      | none =>
        have he : (S none).domRestrict f = fun x => onBody ⟨x.1, x.2⟩ :=
          funext fun x => dif_pos x.2
        rw [he]
        simp only [onBody]
        fun_prop
      | some j =>
        let h : D ≃ₜ range (U j) := Continuous.homeoOfEquivCompactToT2
          (f := Equiv.ofInjective (U j) fun q q' h => (hUW h).2) ((hUc j).subtype_mk _)
        have he : (S (some j)).domRestrict f = fun x => B.slab (e j) c (W (h.symm x)) :=
          funext fun x => by
            change f x.1 = _
            rw [← hfU j (h.symm x)]
            exact congrArg f (congrArg Subtype.val (h.apply_symm_apply x)).symm
        rw [he]
        exact (B.continuous_slab (e j)).comp (hWc.comp h.symm.continuous)
  have hmem : ∀ x, f x ∈ m.sideBelow c := fun x => by
    by_cases h : (x : ℂ × ℝ) ∈ body g ×ˢ Icc (0 : ℝ) 1
    · simp only [f, dif_pos h]
      exact (φ _).2.1
    · obtain ⟨j, q, rfl⟩ := hcover x h
      rw [hfU]
      exact B.slab_mem_sideBelow hc _ _
  have hopen : ∀ (j : Fin g) (q : D), |q.1.2| ≠ 1 → f (U j q) ∉ B.slabFreePart c := fun j q h hm =>
    hm.2 (mem_iUnion.2 ⟨e j, W q, lt_of_le_of_ne (abs_le.2 q.2.2) h, (hfU j q).symm⟩)
  have hinj : Injective f := fun x y hxy => by
    by_cases hx : (x : ℂ × ℝ) ∈ body g ×ˢ Icc (0 : ℝ) 1 <;>
      by_cases hy : (y : ℂ × ℝ) ∈ body g ×ˢ Icc (0 : ℝ) 1
    · simp only [f, dif_pos hx, dif_pos hy] at hxy
      have := Ψ.injective (congrArg Subtype.val (φ.injective (Subtype.ext hxy)))
      exact Subtype.ext (congrArg Subtype.val (ρ.injective (Subtype.ext this)) :)
    · obtain ⟨j, q, rfl⟩ := hcover y hy
      refine absurd ?_ (hopen j q (mt (hbody j q).2 hy))
      rw [← hxy]
      simp only [f, dif_pos hx]
      exact (φ _).2
    · obtain ⟨j, q, rfl⟩ := hcover x hx
      refine absurd ?_ (hopen j q (mt (hbody j q).2 hx))
      rw [hxy]
      simp only [f, dif_pos hy]
      exact (φ _).2
    · obtain ⟨i, q, rfl⟩ := hcover x hx
      obtain ⟨j, q', rfl⟩ := hcover y hy
      rw [hfU, hfU] at hxy
      obtain ⟨he, hw⟩ := B.slab_injective (e i) hc hxy
      obtain rfl := e.injective he
      have h1 := congrArg (fun w : SlabDomain => (w.1 : EuclideanSpace ℝ (Fin 2))) hw
      have h2 := congrArg (fun w : SlabDomain => (w.2 : ℝ)) hw
      rw [show q = q' from Subtype.ext (Prod.ext (k₁.injective h1) h2)]
  have hsurj : ∀ y ∈ m.sideBelow c, ∃ x, f x = y := fun y hy => by
    by_cases h : y ∈ B.slabFreePart c
    · set z := φ.symm ⟨y, h⟩
      set z' : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨Ψ.symm z,
          mem_closedBall_zero_iff.2 (by
        rw [← hΨn, Ψ.apply_symm_apply]; exact mem_closedBall_zero_iff.1 z.2)⟩
      refine ⟨⟨ρ.symm z', prod_mono_left body_subset (ρ.symm z').2⟩, ?_⟩
      simp only [f, dif_pos (ρ.symm z').2, onBody, Subtype.coe_eta, ρ.apply_symm_apply]
      simp [z', z]
    · obtain ⟨q, w, -, hw⟩ := mem_iUnion.1 (not_not.1 fun h' => h ⟨hy, h'⟩)
      obtain ⟨a, ha, hka⟩ := hksurj w.1
      refine ⟨U (e.symm q) ⟨(a, (w.2 : ℝ)), ha, w.2.2⟩, ?_⟩
      rw [hfU, e.apply_symm_apply, ← hw]
      congr 1
      exact Prod.ext (Subtype.ext hka) rfl
  let F : standardHandlebody g → m.sideBelow c := fun x => ⟨f x, hmem x⟩
  have : CompactSpace (standardHandlebody g) :=
    isCompact_iff_compactSpace.1 (((isCompact_closedBall _ _).diff
      (isOpen_iUnion fun _ => isOpen_ball)).prod isCompact_Icc)
  exact ⟨(hcont.subtype_mk hmem).homeoOfEquivCompactToT2 (f := Equiv.ofBijective F
    ⟨fun x y h => hinj (congrArg Subtype.val h),
      fun y => (hsurj y y.2).imp fun x hx => Subtype.ext hx⟩)⟩

end Canon.HeegaardFlow.MiddleSurface.SaddleBands
