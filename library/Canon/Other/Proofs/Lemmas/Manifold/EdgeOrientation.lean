import Canon.Other.Proofs.Lemmas.Analysis.HalfBoxDirection
import Canon.Other.Proofs.Lemmas.Manifold.DiscTriangulation.Face
import Canon.Other.Proofs.Lemmas.Manifold.EdgeChart
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Count
import Canon.Other.Proofs.Lemmas.Manifold.StdTriangle
import Canon.Other.Proofs.Skein.ChekhovFock.Seed

/-!
# The two sides of an interior edge of a triangulation

Beside an interior edge a face covers one of the two sides of the edge, and runs along it with
that side on its left. So the two sides of faces glued along an edge lie on opposite sides of it
and run in opposite directions, whence consecutive corners have one vertex.
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

/-- The direction of the `k`-th side of the standard triangle. -/
def sideDirection (k : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  stdTriangleVertex (k + 1) - stdTriangleVertex k

/-- The plane with the `k`-th side of the standard triangle, shifted by `s₀`, as first axis, and
second axis pointing into the triangle. -/
def sideBox (k : Fin 3) (s₀ : ℝ) (v : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  sidePath k (s₀ + v.1) +
    v.2 • (-sideDirection k 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      sideDirection k 0 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- The linear part of `sideBox`. -/
def sideBoxDeriv (k : Fin 3) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (sideDirection k) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (-sideDirection k 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        sideDirection k 0 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

lemma sideBox_eq_add (k : Fin 3) (s₀ : ℝ) (v : ℝ × ℝ) :
    sideBox k s₀ v = sidePath k s₀ + sideBoxDeriv k v := by
  simp only [sideBox, sidePath, sideBoxDeriv, sideDirection, add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  module

lemma hasFDerivAt_sideBox (k : Fin 3) (s₀ : ℝ) (v : ℝ × ℝ) :
    HasFDerivAt (sideBox k s₀) (sideBoxDeriv k) v := by
  rw [show sideBox k s₀ = fun v => sidePath k s₀ + sideBoxDeriv k v from
    funext (sideBox_eq_add k s₀)]
  exact (sideBoxDeriv k).hasFDerivAt.const_add _

lemma sideBox_bottom (k : Fin 3) (s₀ x : ℝ) : sideBox k s₀ (x, 0) = sidePath k (s₀ + x) := by
  simp [sideBox]

lemma sideDirection_normSq_pos (k : Fin 3) :
    0 < sideDirection k 0 * sideDirection k 0 + sideDirection k 1 * sideDirection k 1 := by
  fin_cases k <;> simp [sideDirection, stdTriangleVertex, Fin.add_def]

lemma injective_sideBox (k : Fin 3) (s₀ : ℝ) : Function.Injective (sideBox k s₀) := by
  intro v w h
  rw [sideBox_eq_add, sideBox_eq_add, add_right_inj, ← sub_eq_zero, ← map_sub] at h
  have h₀ := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h
  have h₁ := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h
  simp [sideBoxDeriv] at h₀ h₁
  have hp := sideDirection_normSq_pos k
  have e₁ : (v.1 - w.1) * (sideDirection k 0 * sideDirection k 0 +
      sideDirection k 1 * sideDirection k 1) = 0 := by
    linear_combination sideDirection k 0 * h₀ + sideDirection k 1 * h₁
  have e₂ : (v.2 - w.2) * (sideDirection k 0 * sideDirection k 0 +
      sideDirection k 1 * sideDirection k 1) = 0 := by
    linear_combination sideDirection k 0 * h₁ - sideDirection k 1 * h₀
  exact Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 e₁).resolve_right hp.ne'))
    (sub_eq_zero.1 ((mul_eq_zero.1 e₂).resolve_right hp.ne'))

/-- Small half boxes at a point of a side lie in the triangle. -/
lemma eventually_mapsTo_sideBox (k : Fin 3) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), MapsTo (sideBox k s₀) (halfSquare a) stdTriangle ∧
      (∀ v ∈ halfSquare a, 0 < v.2 → sideBox k s₀ v ∈ stdTriangleInterior) ∧
      ∀ x ∈ Icc (-a) a, s₀ + x ∈ Ioo (0 : ℝ) 1 := by
  have hm : 0 < min s₀ (1 - s₀) := lt_min hs₀.1 (by linarith [hs₀.2])
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min s₀ (1 - s₀) / 4 by positivity)] with a ha
  have h₁ := min_le_left s₀ (1 - s₀)
  have h₂ := min_le_right s₀ (1 - s₀)
  obtain ⟨ha0, ha1⟩ := ha
  refine ⟨?_, ?_, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  · rintro ⟨x, y⟩ ⟨⟨hx₁, hx₂⟩, hy₁, hy₂⟩
    fin_cases k <;>
      simp [sideBox, sidePath, sideDirection, stdTriangleVertex, Fin.add_def, stdTriangle] <;>
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨x, y⟩ ⟨⟨hx₁, hx₂⟩, hy₁, hy₂⟩ hy
    have hy' : 0 < y := hy
    fin_cases k <;>
      simp [sideBox, sidePath, sideDirection, stdTriangleVertex, Fin.add_def,
        stdTriangleInterior] <;>
      refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma contDiff_sideBox (k : Fin 3) (s₀ : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (sideBox k s₀) := by
  rw [show sideBox k s₀ = fun v => sidePath k s₀ + sideBoxDeriv k v from
    funext (sideBox_eq_add k s₀)]
  exact contDiff_const.add (sideBoxDeriv k).contDiff

/-- The box keeps frames positive: its linear part is a turn with a dilation. -/
lemma isPositiveFrame_comp_sideBoxDeriv {S : MarkedSurface} {x : S.carrier} (k : Fin 3)
    {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h : MarkedSurface.IsPositiveFrame x (D (EuclideanSpace.single 0 1))
      (D (EuclideanSpace.single 1 1))) :
    MarkedSurface.IsPositiveFrame x (D.comp (sideBoxDeriv k) (1, 0))
      (D.comp (sideBoxDeriv k) (0, 1)) := by
  obtain ⟨g, hg, hgo, hpos⟩ := h
  refine ⟨g, hg, hgo, ?_⟩
  rw [apply_planeFrame] at hpos ⊢
  have hp := sideDirection_normSq_pos k
  set X := D (EuclideanSpace.single 0 1)
  set Y := D (EuclideanSpace.single 1 1)
  have hd : sideDirection k = sideDirection k 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      sideDirection k 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  have e₁ : D.comp (sideBoxDeriv k) (1, 0) = sideDirection k 0 • X + sideDirection k 1 • Y := by
    rw [ContinuousLinearMap.comp_apply, show sideBoxDeriv k (1, 0) = sideDirection k by
      simp [sideBoxDeriv]]
    conv_lhs => rw [hd]
    simp [X, Y]
  have e₂ : D.comp (sideBoxDeriv k) (0, 1) = -sideDirection k 1 • X + sideDirection k 0 • Y := by
    rw [ContinuousLinearMap.comp_apply]
    simp [sideBoxDeriv, X, Y]
  rw [e₁, e₂]
  simp
  nlinarith [mul_pos hpos hp]

lemma planeDet_conj (L : ℝ × ℝ →L[ℝ] ℂ) :
    planeDet ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp L) = -planeDet L := by
  simp [planeDet]
  ring

/-- A real map that is continuous and injective on an open interval is strictly monotone there, as
two of its values tell. -/
lemma strictMonoOn_of_lt {g : ℝ → ℝ} (hc : ContinuousOn g (Ioo 0 1)) (hi : InjOn g (Ioo 0 1))
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (huv : u < v) :
    (g u < g v → StrictMonoOn g (Ioo 0 1)) ∧ (g v < g u → StrictAntiOn g (Ioo 0 1)) := by
  rcases hc.strictMonoOn_of_injOn_Ioo zero_lt_one hi with h | h
  · exact ⟨fun _ => h, fun h' => absurd h' (h hu hv huv).not_gt⟩
  · exact ⟨fun h' => absurd h' (h hu hv huv).not_gt, fun _ => h⟩

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- On a side the parameter of the edge is continuous, strictly monotone and surjective, and its
ends are those of the interval in the order of its direction. -/
theorem exists_side_parameter_monotone (f : Fin T.numFaces) (k : Fin 3) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ MapsTo φ (Ioo 0 1) (Ioo 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, T.edge (T.side f k) (φ s) = T.face f (sidePath k s)) ∧
      SurjOn φ (Ioo 0 1) (Ioo 0 1) ∧
      (StrictMonoOn φ (Ioo 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∨
        StrictAntiOn φ (Ioo 0 1) ∧ φ 0 = 1 ∧ φ 1 = 0) := by
  obtain ⟨φ, hc, hm, h₀, h₁, he⟩ := T.exists_side_parameter f k
  have hside : ∀ s ∈ Ioo (0 : ℝ) 1, sidePath k s ∈ stdTriangleSide k := fun s hs =>
    sidePath_image k ▸ mem_image_of_mem _ hs
  have hmem : MapsTo φ (Ioo 0 1) (Ioo 0 1) := fun s hs => by
    have hin := (T.face_side f k).mapsTo (hside s hs)
    rw [← he s (Ioo_subset_Icc_self hs)] at hin
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (hm (Ioo_subset_Icc_self hs)) with e | e | e
    · obtain ⟨t, ht, hte⟩ := hin
      exact absurd (hte.symm ▸ e ▸ (T.edge (T.side f k)).zero_mem :
        (T.edge (T.side f k)).toFun t ∈ S.marked) ((T.edge _).notMem_marked t ht)
    · obtain ⟨t, ht, hte⟩ := hin
      exact absurd (hte.symm ▸ e ▸ (T.edge (T.side f k)).one_mem :
        (T.edge (T.side f k)).toFun t ∈ S.marked) ((T.edge _).notMem_marked t ht)
    · exact e
  have hinj : InjOn φ (Ioo 0 1) := fun s hs u hu e => by
    apply sidePath_injective k
    apply (T.face_side f k).injOn (hside s hs) (hside u hu)
    rw [← he s (Ioo_subset_Icc_self hs), ← he u (Ioo_subset_Icc_self hu), e]
  have hsurj : SurjOn φ (Ioo 0 1) (Ioo 0 1) := fun t ht => by
    obtain ⟨v, hv, hve⟩ := (T.face_side f k).surjOn ⟨t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := (sidePath_image k).symm.subset hv
    refine ⟨s, hs, (T.edge (T.side f k)).injOn (hmem hs) ht ?_⟩
    rw [← hve, ← he s (Ioo_subset_Icc_self hs)]
  refine ⟨φ, hc, hmem, he, hsurj, ?_⟩
  have hne : φ 0 ≠ φ 1 := by
    intro e
    obtain ⟨s, hs, hsφ⟩ := hsurj (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
    have hlt₀ := hc.mono (Icc_subset_Icc le_rfl hs.2.le)
    have hlt₁ := hc.mono (Icc_subset_Icc hs.1.le le_rfl)
    -- an intermediate value is taken on both sides
    set w := (φ 0 + φ s) / 2
    have hw : φ 0 = 0 ∧ w ∈ Icc (φ 0) (φ s) ∨ φ 0 = 1 ∧ w ∈ Icc (φ s) (φ 0) := by
      rcases h₀ with h | h
      · exact .inl ⟨h, by simp only [w, h, hsφ]; norm_num⟩
      · exact .inr ⟨h, by simp only [w, h, hsφ]; norm_num⟩
    obtain ⟨⟨u, hu, huw⟩, v, hv, hvw⟩ :
        (∃ u ∈ Icc 0 s, φ u = w) ∧ ∃ v ∈ Icc s 1, φ v = w := by
      rcases hw with ⟨-, hw⟩ | ⟨-, hw⟩
      · exact ⟨intermediate_value_Icc hs.1.le hlt₀ hw,
          intermediate_value_Icc' hs.2.le hlt₁ (by rwa [← e])⟩
      · exact ⟨intermediate_value_Icc' hs.1.le hlt₀ hw,
          intermediate_value_Icc hs.2.le hlt₁ (by rwa [← e])⟩
    have hws : w ≠ φ s ∧ w ≠ φ 0 := by
      rcases h₀ with h | h <;> simp [w, h, hsφ] <;> norm_num
    have hu' : u < s := lt_of_le_of_ne hu.2 fun h => hws.1 (by rw [← huw, h])
    have hv' : s < v := lt_of_le_of_ne hv.1 fun h => hws.1 (by rw [← hvw, h])
    have hu₀ : 0 < u := lt_of_le_of_ne hu.1 fun h => hws.2 (by rw [← huw, h])
    have hv₁ : v < 1 := lt_of_le_of_ne hv.2 fun h => hws.2 (by rw [← hvw, h, e])
    exact (hu'.trans hv').ne (hinj ⟨hu₀, hu'.trans hs.2⟩ ⟨hs.1.trans hv', hv₁⟩
      (huw.trans hvw.symm))
  rcases (hc.mono Ioo_subset_Icc_self).strictMonoOn_of_injOn_Ioo zero_lt_one hinj with hmon | hant
  · refine .inl ⟨hmon, ?_⟩
    rcases h₀ with h | h
    · exact ⟨h, h₁.resolve_left fun h' => hne (h.trans h'.symm)⟩
    · exfalso
      have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
      have : φ 0 ≤ φ (1 / 2) := le_of_tendsto
        ((hc 0 (left_mem_Icc.2 zero_le_one)).tendsto.mono_left
          (nhdsWithin_mono _ Ioo_subset_Icc_self) |>.mono_left
            (nhdsWithin_Ioo_eq_nhdsGT zero_lt_one).ge)
        (eventually_of_mem (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))
          fun u hu => (hmon ⟨hu.1, hu.2.trans hhalf.2⟩ hhalf hu.2).le)
      linarith [(hmem hhalf).2]
  · refine .inr ⟨hant, ?_⟩
    rcases h₀ with h | h
    · exfalso
      have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
      have : φ (1 / 2) ≤ φ 0 := ge_of_tendsto
        ((hc 0 (left_mem_Icc.2 zero_le_one)).tendsto.mono_left
          (nhdsWithin_mono _ Ioo_subset_Icc_self) |>.mono_left
            (nhdsWithin_Ioo_eq_nhdsGT zero_lt_one).ge)
        (eventually_of_mem (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))
          fun u hu => (hant ⟨hu.1, hu.2.trans hhalf.2⟩ hhalf hu.2).le)
      linarith [(hmem hhalf).1]
    · exact ⟨h, h₁.resolve_right fun h' => hne (h.trans h'.symm)⟩

/-- A face beside an interior edge: in straightened coordinates about a point of the edge, small
half boxes at that point of the side cover a half disc on one side of the axis, and the side runs
with that half disc on its left in the orientation that `σ` gives. -/
theorem exists_halfDisc_beside (f : Fin T.numFaces) (k : Fin 3) {t₀ s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {φ : ℝ → ℝ} (hφc : ContinuousOn φ (Icc 0 1))
    (hφm : MapsTo φ (Ioo 0 1) (Ioo 0 1)) (hφi : InjOn φ (Ioo 0 1))
    (hφe : ∀ s ∈ Icc (0 : ℝ) 1, T.edge (T.side f k) (φ s) = T.face f (sidePath k s))
    (hφs : φ s₀ = t₀) {U : Set S.carrier} {ψ : S.carrier → ℂ} {σ : ℝ} (hU : IsOpen U)
    (hyU : T.edge (T.side f k) t₀ ∈ U) (hψc : ContinuousOn ψ U) (hψi : InjOn ψ U)
    (hψ0 : ψ (T.edge (T.side f k) t₀) = 0)
    (hψax : ∀ x ∈ U, (ψ x).im = 0 ↔ x ∈ (T.edge (T.side f k)).inner)
    (hψre : ∀ t ∈ Ioo (0 : ℝ) 1, T.edge (T.side f k) t ∈ U →
      (ψ (T.edge (T.side f k) t)).re = t - t₀)
    (hψd : ∀ (G : ℝ × ℝ → S.carrier) (z : ℝ × ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) 1 G z → G z ∈ U →
      MarkedSurface.IsPositiveFrame (G z) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G z (1, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G z (0, 1)) →
      ∃ L : ℝ × ℝ →L[ℝ] ℂ, HasStrictFDerivAt (ψ ∘ G) L z ∧ 0 < σ * planeDet L) :
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
      (0 < τ * σ → StrictMonoOn φ (Ioo 0 1)) ∧ (τ * σ < 0 → StrictAntiOn φ (Ioo 0 1)) ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ), MapsTo (sideBox k s₀) (openHalfSquare a) stdTriangleInterior ∧
        MapsTo (fun v => T.face f (sideBox k s₀ v)) (openHalfSquare a) U ∧
        ∃ ε > 0, Metric.ball (0 : ℂ) ε ∩ {w | 0 < τ * w.im} ⊆
          (fun v => ψ (T.face f (sideBox k s₀ v))) '' openHalfSquare a := by
  classical
  set e := T.edge (T.side f k) with he
  let A := sideBox k s₀
  let F : ℝ × ℝ → S.carrier := fun v => T.face f (A v)
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun v =>
    (hasFDerivAt_sideBox k s₀ v).continuousAt
  have hF0 : F (0, 0) = e t₀ := by
    show T.face f (sideBox k s₀ (0, 0)) = e t₀
    rw [sideBox_bottom, add_zero, ← hφe s₀ (Ioo_subset_Icc_self hs₀), hφs]
  obtain ⟨a₀, ha₀, hA₀⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioi (0 : ℝ)).and
    (eventually_mapsTo_sideBox k hs₀)).exists
  -- all small boxes go into `U`
  obtain ⟨η, hη, hηU⟩ : ∃ η > 0, ∀ v ∈ halfSquare a₀, dist v (0, 0) < η → F v ∈ U := by
    have hFc : ContinuousOn F (halfSquare a₀) :=
      (T.face_continuousOn f).comp hAc.continuousOn hA₀.1
    have h₀ : ((0, 0) : ℝ × ℝ) ∈ halfSquare a₀ := by
      constructor <;> constructor <;> linarith [show 0 < a₀ from ha₀]
    have hev : ∀ᶠ v in 𝓝[halfSquare a₀] (0, 0), F v ∈ U :=
      (hFc (0, 0) h₀).eventually (hU.mem_nhds (hF0 ▸ hyU))
    obtain ⟨η, hη, h⟩ := Metric.mem_nhdsWithin_iff.1 hev
    exact ⟨η, hη, fun v hv hd => h ⟨hd, hv⟩⟩
  have hsmall : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ MapsTo A (halfSquare a) stdTriangle ∧
      (∀ v ∈ halfSquare a, 0 < v.2 → A v ∈ stdTriangleInterior) ∧
      (∀ x ∈ Icc (-a) a, s₀ + x ∈ Ioo (0 : ℝ) 1) ∧ MapsTo F (halfSquare a) U := by
    filter_upwards [eventually_mem_nhdsWithin, eventually_mapsTo_sideBox k hs₀,
      Ioo_mem_nhdsGT (lt_min (show 0 < a₀ from ha₀) (half_pos hη))] with a ha hA hlt
    refine ⟨ha, hA.1, hA.2.1, hA.2.2, fun v hv => ?_⟩
    obtain ⟨⟨hv₁, hv₂⟩, hv₃, hv₄⟩ := hv
    have h₁ := min_le_left a₀ (η / 2)
    have h₂ := min_le_right a₀ (η / 2)
    refine hηU v ⟨⟨?_, ?_⟩, hv₃, ?_⟩ ?_ <;>
      try (first | linarith [hlt.2])
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_lt_iff, abs_lt, abs_lt]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hlt.2, show (0 : ℝ) < a from ha]
  obtain ⟨a₁, ha₁, hA₁, hA₁', hs₁, hU₁⟩ := hsmall.exists
  -- the values on the bottom and off it
  have hbot : ∀ x ∈ Icc (-a₁) a₁, F (x, 0) = e (φ (s₀ + x)) := fun x hx => by
    show T.face f (sideBox k s₀ (x, 0)) = _
    rw [sideBox_bottom, hφe _ (Ioo_subset_Icc_self (hs₁ x hx))]
  have hbotre : ∀ x ∈ Icc (-a₁) a₁, (ψ (F (x, 0))).re = φ (s₀ + x) - t₀ ∧
      (ψ (F (x, 0))).im = 0 := fun x hx => by
    have hin : ((x, 0) : ℝ × ℝ) ∈ halfSquare a₁ := ⟨hx, left_mem_Icc.2 ha₁.le⟩
    have hu := hU₁ hin
    rw [hbot x hx] at hu ⊢
    exact ⟨hψre _ (hφm (hs₁ x hx)) hu, (hψax _ hu).2 (mem_image_of_mem _ (hφm (hs₁ x hx)))⟩
  have hoff : ∀ v ∈ openHalfSquare a₁, (ψ (F v)).im ≠ 0 := fun v hv h =>
    Set.disjoint_left.1 (T.edge_face_disjoint _ f)
      ((hψax _ (hU₁ (openHalfSquare_subset _ hv))).1 h)
        (mem_image_of_mem _ ((hA₁' v (openHalfSquare_subset _ hv) hv.2.1)))
  have hinjF : InjOn F (halfSquare a₁) := by
    intro v hv w hw h
    have hcase : ∀ u ∈ halfSquare a₁, A u ∈ stdTriangleInterior ∨ A u ∈ stdTriangleSide k := by
      intro u hu
      rcases hu.2.1.eq_or_lt with h0 | h0
      · refine .inr ?_
        rw [← sidePath_image, show u = (u.1, 0) from Prod.ext rfl h0.symm]
        exact ⟨_, hs₁ _ hu.1, (sideBox_bottom k s₀ u.1).symm⟩
      · exact .inl (hA₁' u hu h0)
    apply injective_sideBox k s₀
    rcases hcase v hv with h₁ | h₁ <;> rcases hcase w hw with h₂ | h₂
    · exact T.face_injOn f h₁ h₂ h
    · exact absurd ⟨_, h₁, h⟩ (Set.disjoint_left.1 (T.edge_face_disjoint _ f)
        ((T.face_side f k).mapsTo h₂))
    · exact absurd ⟨_, h₂, h.symm⟩ (Set.disjoint_left.1 (T.edge_face_disjoint _ f)
        ((T.face_side f k).mapsTo h₁))
    · exact (T.face_side f k).injOn h₁ h₂ h
  -- the side of the axis
  obtain ⟨τ, hτ, hup⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
      ∀ v ∈ openHalfSquare a₁, 0 < τ * (ψ (F v)).im := by
    have hc : ContinuousOn (fun v => (ψ (F v)).im) (openHalfSquare a₁) :=
      Complex.continuous_im.comp_continuousOn ((hψc.comp ((T.face_continuousOn f).comp
        hAc.continuousOn hA₁) hU₁).mono (openHalfSquare_subset _))
    by_cases hp : ∀ v ∈ openHalfSquare a₁, 0 < (ψ (F v)).im
    · exact ⟨1, .inl rfl, fun v hv => by rw [one_mul]; exact hp v hv⟩
    · refine ⟨-1, .inr rfl, fun v hv => ?_⟩
      push Not at hp
      obtain ⟨w, hw, hle⟩ := hp
      have hneg : (ψ (F w)).im < 0 := lt_of_le_of_ne hle (hoff w hw)
      by_contra hnv
      have hpos : 0 < (ψ (F v)).im := lt_of_le_of_ne (by linarith) (hoff v hv).symm
      obtain ⟨u, hu, hu0⟩ := ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
        |>.intermediate_value hw hv hc ⟨hneg.le, hpos.le⟩
      exact hoff u hu hu0
  -- reflect, so that the boxes go above the axis
  let ρ : ℂ →L[ℝ] ℂ := if τ = 1 then ContinuousLinearMap.id ℝ ℂ else Complex.conjCLE
  have hρ : ∀ w : ℂ, (ρ w).re = w.re ∧ (ρ w).im = τ * w.im := fun w => by
    rcases hτ with rfl | rfl
    · simp [ρ]
    · norm_num [ρ]
  have hρdet : ∀ L : ℝ × ℝ →L[ℝ] ℂ, planeDet (ρ.comp L) = τ * planeDet L := fun L => by
    rcases hτ with rfl | rfl
    · simp [ρ]
    · norm_num [ρ, planeDet_conj]
  have hρi : Function.Injective ρ := fun v w h => by
    have h₁ := congrArg Complex.re h
    have h₂ := congrArg Complex.im h
    rw [(hρ v).1, (hρ w).1] at h₁
    rw [(hρ v).2, (hρ w).2] at h₂
    exact Complex.ext h₁ (mul_left_cancel₀ (by rcases hτ with rfl | rfl <;> norm_num) h₂)
  let H : ℝ × ℝ → ℂ := fun v => ρ (ψ (F v))
  have hderiv : ∀ v ∈ openHalfSquare a₁, ∃ L : ℝ × ℝ →L[ℝ] ℂ, HasStrictFDerivAt H L v ∧
      0 < (τ * σ) * planeDet L := by
    intro v hv
    have hz := (hA₁' v (openHalfSquare_subset _ hv) hv.2.1)
    have hcm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ (T.face f) (A v) :=
      (T.face_contMDiffOn f).contMDiffAt (SmoothDisc.isOpen_stdTriangleInterior.mem_nhds hz)
    have hfm := hcm.mdifferentiableAt (by simp)
    have hAm : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) A v (sideBoxDeriv k) :=
      (hasFDerivAt_sideBox k s₀ v).hasMFDerivAt
    have hGm : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F v _ := hfm.hasMFDerivAt.comp v hAm
    have hpos : MarkedSurface.IsPositiveFrame (F v) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F v (1, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F v (0, 1)) := by
      rw [hGm.mfderiv]
      exact isPositiveFrame_comp_sideBoxDeriv k (T.face_positive f (A v) hz)
    have hFc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) 1 F v := (hcm.of_le (by simp)).comp v
      (ContDiff.contMDiff (contDiff_sideBox k s₀) v)
    obtain ⟨L, hL, hσ⟩ :=
      hψd F v hFc (hU₁ (openHalfSquare_subset _ hv)) hpos
    refine ⟨ρ.comp L, ρ.hasStrictFDerivAt.comp v hL, ?_⟩
    rw [hρdet, show τ * σ * (τ * planeDet L) = τ * τ * (σ * planeDet L) by ring]
    rcases hτ with rfl | rfl <;> linarith
  -- the hypotheses on half boxes
  have hboxes : ∀ a, 0 < a → a ≤ a₁ → ContinuousOn H (halfSquare a) ∧ InjOn H (halfSquare a) ∧
      (∀ x ∈ Icc (-a) a, (H (x, 0)).im = 0) ∧ (∀ z ∈ openHalfSquare a, 0 < (H z).im) ∧
      IsOpen (H '' openHalfSquare a) := by
    intro a ha hle
    have hsub : halfSquare a ⊆ halfSquare a₁ :=
      prod_mono (Icc_subset_Icc (by linarith) hle) (Icc_subset_Icc le_rfl hle)
    have hosub : openHalfSquare a ⊆ openHalfSquare a₁ :=
      prod_mono (Ioo_subset_Ioo (by linarith) hle) (Ioo_subset_Ioo le_rfl hle)
    refine ⟨ρ.continuous.comp_continuousOn ((hψc.comp ((T.face_continuousOn f).comp
        hAc.continuousOn hA₁) hU₁).mono hsub), ?_, fun x hx => ?_, fun z hz => ?_, ?_⟩
    · intro v hv w hw h
      exact hinjF (hsub hv) (hsub hw) (hψi (hU₁ (hsub hv)) (hU₁ (hsub hw)) (hρi h))
    · rw [(hρ _).2, (hbotre x ⟨by linarith [hx.1], by linarith [hx.2]⟩).2, mul_zero]
    · rw [(hρ _).2]
      exact hup z (hosub hz)
    · refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨L, hL, hσ⟩ := hderiv z (hosub hz)
      have hdet : planeDet L ≠ 0 := fun h => by simp [h] at hσ
      have hinj : Function.Injective L.toLinearMap := fun v w h => by
        by_contra hne
        exact map_ne_zero_of_planeDet hdet (sub_ne_zero.2 hne) (by
          rw [map_sub]; exact sub_eq_zero.2 h)
      have hsurj : (L : ℝ × ℝ →ₗ[ℝ] ℂ).range = ⊤ := LinearMap.range_eq_top.2
        ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by simp [Complex.finrank_real_complex])).1 hinj)
      rw [← hL.map_nhds_eq_of_surj hsurj]
      exact image_mem_map ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz)
  obtain ⟨hc₁, hi₁, hb₁, ht₁, -⟩ := hboxes a₁ ha₁ le_rfl
  obtain ⟨L, hL, hσ⟩ := hderiv (0, a₁ / 4) ⟨⟨by linarith, ha₁⟩, by linarith, by linarith⟩
  have hdir := re_lt_iff_planeDet_pos ha₁ hc₁ hi₁ hb₁ ht₁ hL.hasFDerivAt fun h => by simp [h] at hσ
  have hl : -a₁ / 4 ∈ Icc (-a₁) a₁ := by constructor <;> linarith
  have hr : a₁ / 4 ∈ Icc (-a₁) a₁ := by constructor <;> linarith
  simp only [H, (hρ _).1, (hbotre _ hl).1, (hbotre _ hr).1, sub_lt_sub_iff_right] at hdir
  obtain ⟨hmono, hanti⟩ := strictMonoOn_of_lt (hφc.mono Ioo_subset_Icc_self) hφi (hs₁ _ hl)
    (hs₁ _ hr) (by linarith)
  refine ⟨τ, hτ, fun h => hmono (hdir.2 ((pos_iff_pos_of_mul_pos hσ).1 h)), fun h => hanti ?_, ?_⟩
  · refine lt_of_le_of_ne (le_of_not_gt fun h' => ?_) fun e' => ?_
    · linarith [mul_neg_of_neg_of_pos h (hdir.1 h')]
    · have := hφi (hs₁ _ hr) (hs₁ _ hl) e'
      linarith
  · filter_upwards [hsmall, Ioc_mem_nhdsGT ha₁] with a ⟨ha, _, hA', _, hUa⟩ hle
    refine ⟨fun v hv => hA' v (openHalfSquare_subset _ hv) hv.2.1,
      hUa.mono_left (openHalfSquare_subset a), ?_⟩
    obtain ⟨hc, hi, hb, ht, ho⟩ := hboxes a ha hle.2
    obtain ⟨ε, hε, hsub⟩ := exists_halfDisc_subset_image ha hc hi hb ht ho
    refine ⟨ε, hε, fun w hw => ?_⟩
    have h00 : H (0, 0) = 0 := by simp [H, hF0, hψ0]
    obtain ⟨v, hv, hve⟩ := hsub (show ρ w ∈ Metric.ball (H (0, 0)) ε ∩ {w | 0 < w.im} from
      ⟨by
        have hnorm : ‖ρ w‖ = ‖w‖ := by
          rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply,
            (hρ w).1, (hρ w).2]
          rcases hτ with rfl | rfl <;> simp
        rw [h00, mem_ball_zero_iff, hnorm, ← mem_ball_zero_iff]
        exact hw.1,
      by show 0 < (ρ w).im; rw [(hρ w).2]; exact hw.2⟩)
    exact ⟨v, hv, hρi hve⟩

/-- An edge that two sides of faces lie on is interior. -/
lemma edge_isInterior_of_side_eq {p q : Fin T.numFaces × Fin 3} (hne : p ≠ q)
    (h : T.side p.1 p.2 = T.side q.1 q.2) : (T.edge (T.side p.1 p.2)).IsInterior := by
  refine (T.edge _).isInterior_or_isBoundary.resolve_right fun hb => ?_
  have h₁ := T.ncard_boundary _ hb
  have h₂ : 2 ≤ ({r : Fin T.numFaces × Fin 3 | T.side r.1 r.2 = T.side p.1 p.2}).ncard := by
    rw [← Set.ncard_pair hne]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro r (rfl | rfl)
    exacts [rfl, h.symm]
  omega

/-- Two sides that lie on one edge run along it in opposite directions: in monotone parameters of
the edge along them, the first starts at the end of the edge at which the second stops. -/
theorem parameter_eq_of_side_eq {p q : Fin T.numFaces × Fin 3} (hne : p ≠ q)
    (h : T.side p.1 p.2 = T.side q.1 q.2) {φ χ : ℝ → ℝ}
    (hφc : ContinuousOn φ (Icc 0 1)) (hφm : MapsTo φ (Ioo 0 1) (Ioo 0 1))
    (hφe : ∀ s ∈ Icc (0 : ℝ) 1, T.edge (T.side p.1 p.2) (φ s) = T.face p.1 (sidePath p.2 s))
    (hφs : SurjOn φ (Ioo 0 1) (Ioo 0 1))
    (hφd : StrictMonoOn φ (Ioo 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∨
      StrictAntiOn φ (Ioo 0 1) ∧ φ 0 = 1 ∧ φ 1 = 0)
    (hχc : ContinuousOn χ (Icc 0 1)) (hχm : MapsTo χ (Ioo 0 1) (Ioo 0 1))
    (hχe : ∀ s ∈ Icc (0 : ℝ) 1, T.edge (T.side q.1 q.2) (χ s) = T.face q.1 (sidePath q.2 s))
    (hχs : SurjOn χ (Ioo 0 1) (Ioo 0 1))
    (hχd : StrictMonoOn χ (Ioo 0 1) ∧ χ 0 = 0 ∧ χ 1 = 1 ∨
      StrictAntiOn χ (Ioo 0 1) ∧ χ 0 = 1 ∧ χ 1 = 0) : φ 0 = χ 1 := by
  rw [← h] at hχe
  have hint := T.edge_isInterior_of_side_eq hne h
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨s₀, hs₀, hs₀e⟩ := hφs hhalf
  obtain ⟨u₀, hu₀, hu₀e⟩ := hχs hhalf
  obtain ⟨U, ψ, σ, hU, hyU, hψc, hψi, hψ0, hψax, hψre, hψd⟩ :=
    (T.edge (T.side p.1 p.2)).exists_straightening hint hhalf
  have hφi : InjOn φ (Ioo 0 1) := hφd.elim (fun d => d.1.injOn) fun d => d.1.injOn
  have hχi : InjOn χ (Ioo 0 1) := hχd.elim (fun d => d.1.injOn) fun d => d.1.injOn
  obtain ⟨τ, hτ, hτm, hτa, hτev⟩ := T.exists_halfDisc_beside p.1 p.2 hs₀ hφc hφm hφi hφe hs₀e hU
    hyU hψc hψi hψ0 hψax hψre hψd
  obtain ⟨τ', hτ', hτm', hτa', hτev'⟩ := T.exists_halfDisc_beside q.1 q.2 (t₀ := 1 / 2) hu₀ hχc
    hχm hχi (by rwa [← h]) hu₀e hU (by rwa [← h]) hψc hψi (by rwa [← h])
    (by rwa [← h]) (by rwa [← h]) hψd
  -- the points of the two sides are different points of the triangle when the faces agree
  have hsep : p.1 = q.1 → sidePath p.2 s₀ ≠ sidePath q.2 u₀ := fun hf he => by
    have hk : p.2 = q.2 := by
      by_contra hk
      have hcoord : ∀ j, stdTriangleCoord j (sidePath p.2 s₀) =
          stdTriangleCoord j (sidePath q.2 u₀) := fun j => by rw [he]
      have h₁ := hcoord p.2
      have h₂ := hcoord (p.2 + 1)
      have h₃ := hcoord q.2
      have h₄ := hcoord (q.2 + 1)
      obtain ⟨hs1, hs2⟩ := hs₀
      obtain ⟨hu1, hu2⟩ := hu₀
      simp only [stdTriangleCoord_sidePath] at h₁ h₂ h₃ h₄
      generalize p.2 = k at *
      generalize q.2 = l at *
      fin_cases k <;> fin_cases l <;> simp [Fin.add_def, Fin.ext_iff] at hk h₁ h₂ h₃ h₄ <;>
        linarith
    exact hne (Prod.ext hf hk)
  have hopp : τ' = -τ := by
    by_contra hsame
    have hττ : τ' = τ := by rcases hτ with rfl | rfl <;> rcases hτ' with rfl | rfl <;> simp at hsame ⊢
    -- small boxes about different points are apart
    have hclose : ∀ (k : Fin 3) (s : ℝ) (δ : ℝ), 0 < δ → ∀ᶠ a in 𝓝[>] (0 : ℝ),
        ∀ v ∈ openHalfSquare a, dist (sideBox k s v) (sidePath k s) < δ := by
      intro k s δ hδ
      obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1
        (hasFDerivAt_sideBox k s (0, 0)).continuousAt δ hδ
      filter_upwards [Ioo_mem_nhdsGT hη] with a ha v hv
      have h00 : sideBox k s (0, 0) = sidePath k s := by rw [sideBox_bottom, add_zero]
      rw [← h00]
      refine hη' ?_
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_lt_iff, abs_lt, abs_lt]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
        linarith [hv.1.1, hv.1.2, hv.2.1, hv.2.2, ha.1, ha.2]
    obtain ⟨δ, hδ, hδsep⟩ : ∃ δ > 0, p.1 = q.1 →
        2 * δ ≤ dist (sidePath p.2 s₀) (sidePath q.2 u₀) := by
      by_cases hf : p.1 = q.1
      · exact ⟨dist (sidePath p.2 s₀) (sidePath q.2 u₀) / 2,
          half_pos (dist_pos.2 (hsep hf)), fun _ => by linarith⟩
      · exact ⟨1, one_pos, fun hf' => absurd hf' hf⟩
    obtain ⟨a, ⟨hin, hUp, ε, hε, hd⟩, hnear⟩ := (hτev.and (hclose p.2 s₀ δ hδ)).exists
    obtain ⟨a', ⟨hin', hUq, ε', hε', hd'⟩, hnear'⟩ := (hτev'.and (hclose q.2 u₀ δ hδ)).exists
    let w : ℂ := ⟨0, τ * (min ε ε' / 2)⟩
    have hwn : ‖w‖ = min ε ε' / 2 := by
      have hm : 0 < min ε ε' / 2 := half_pos (lt_min hε hε')
      rw [Complex.norm_def, Complex.normSq_mk]
      rcases hτ with rfl | rfl <;> simp [Real.sqrt_mul_self hm.le]
    have hw : 0 < τ * w.im := by
      have hm : 0 < min ε ε' / 2 := half_pos (lt_min hε hε')
      show 0 < τ * (τ * (min ε ε' / 2))
      rcases hτ with rfl | rfl <;> linarith
    obtain ⟨v, hv, hve⟩ := hd ⟨mem_ball_zero_iff.2 (by
      rw [hwn]; linarith [min_le_left ε ε', lt_min hε hε']), hw⟩
    obtain ⟨v', hv', hve'⟩ := hd' ⟨mem_ball_zero_iff.2 (by
      rw [hwn]; linarith [min_le_right ε ε', lt_min hε hε']), by rw [hττ]; exact hw⟩
    have hpt := hψi (hUp hv) (hUq hv') (hve.trans hve'.symm)
    rcases eq_or_ne p.1 q.1 with hf | hf
    · rw [← hf] at hpt
      have he := T.face_injOn p.1 (hin hv) (hin' hv') hpt
      have := dist_triangle_right (sidePath p.2 s₀) (sidePath q.2 u₀) (sideBox p.2 s₀ v)
      have hq := hnear' v' hv'
      rw [← he, dist_comm] at hq
      rw [dist_comm (sidePath q.2 u₀)] at this
      linarith [hδsep hf, hnear v hv, dist_comm (sidePath p.2 s₀) (sideBox p.2 s₀ v),
        dist_comm (sidePath q.2 u₀) (sideBox p.2 s₀ v)]
    · exact Set.disjoint_left.1 (T.face_disjoint hf) (mem_image_of_mem _ (hin hv))
        ⟨_, hin' hv', hpt.symm⟩
  have hσ : σ ≠ 0 := by
    rintro rfl
    obtain ⟨a, hin, hUp, ε, hε, hd⟩ := hτev.exists
    have hm : (0 : ℝ) < ε / 2 := half_pos hε
    let w : ℂ := ⟨0, τ * (ε / 2)⟩
    obtain ⟨v, hv, -⟩ := hd (show w ∈ Metric.ball 0 ε ∩ {w | 0 < τ * w.im} from
      ⟨mem_ball_zero_iff.2 (by
        rw [Complex.norm_def, Complex.normSq_mk]
        rcases hτ with rfl | rfl <;> simp [Real.sqrt_mul_self hm.le] <;> linarith),
      show 0 < τ * (τ * (ε / 2)) by rcases hτ with rfl | rfl <;> linarith⟩)
    have hcm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) 1 (T.face p.1)
        (sideBox p.2 s₀ v) :=
      ((T.face_contMDiffOn p.1).contMDiffAt
        (SmoothDisc.isOpen_stdTriangleInterior.mem_nhds (hin hv))).of_le (by simp)
    have hG := (hcm.mdifferentiableAt (by simp)).hasMFDerivAt.comp v
      (hasFDerivAt_sideBox p.2 s₀ v).hasMFDerivAt
    have hpos := isPositiveFrame_comp_sideBoxDeriv p.2
      (T.face_positive p.1 (sideBox p.2 s₀ v) (hin hv))
    obtain ⟨L, -, hL⟩ := hψd (fun v => T.face p.1 (sideBox p.2 s₀ v)) v
      (hcm.comp v (ContDiff.contMDiff (contDiff_sideBox _ _) v)) (hUp hv) (by
        erw [hG.mfderiv]; exact hpos)
    simp at hL
  have hnmono : ∀ g : ℝ → ℝ, StrictMonoOn g (Ioo 0 1) → ¬StrictAntiOn g (Ioo 0 1) := fun g hm ha =>
    lt_irrefl _ ((hm (show (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) hhalf (by norm_num)).trans
      (ha (show (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) hhalf (by norm_num)))
  rw [hopp] at hτm' hτa'
  rcases (mul_ne_zero (by rcases hτ with rfl | rfl <;> norm_num) hσ : τ * σ ≠ 0).lt_or_gt with
    hlt | hgt
  · obtain ⟨-, e₀, -⟩ := hφd.resolve_left fun d => hnmono _ d.1 (hτa hlt)
    obtain ⟨-, -, e₁⟩ := hχd.resolve_right fun d => hnmono _ (hτm' (by linarith)) d.1
    rw [e₀, e₁]
  · obtain ⟨-, e₀, -⟩ := hφd.resolve_right fun d => hnmono _ (hτm hgt) d.1
    obtain ⟨-, -, e₁⟩ := hχd.resolve_left fun d => hnmono _ d.1 (hτa' (by linarith))
    rw [e₀, e₁]

/-- Two sides that lie on one edge run along it in opposite directions, so their ends go crosswise
to the same marked points. -/
theorem face_vertex_eq_of_side_eq {p q : Fin T.numFaces × Fin 3} (hne : p ≠ q)
    (h : T.side p.1 p.2 = T.side q.1 q.2) :
    T.face p.1 (stdTriangleVertex p.2) = T.face q.1 (stdTriangleVertex (q.2 + 1)) := by
  obtain ⟨φ, hφc, hφm, hφe, hφs, hφd⟩ := T.exists_side_parameter_monotone p.1 p.2
  obtain ⟨χ, hχc, hχm, hχe, hχs, hχd⟩ := T.exists_side_parameter_monotone q.1 q.2
  have key := T.parameter_eq_of_side_eq hne h hφc hφm hφe hφs hφd hχc hχm hχe hχs hχd
  have hp0 : T.edge (T.side p.1 p.2) (φ 0) = T.face p.1 (stdTriangleVertex p.2) := by
    rw [hφe 0 (left_mem_Icc.2 zero_le_one), sidePath]
    simp
  have hq1 : T.edge (T.side p.1 p.2) (χ 1) = T.face q.1 (stdTriangleVertex (q.2 + 1)) := by
    rw [h, hχe 1 (right_mem_Icc.2 zero_le_one), sidePath]
    simp
  rw [← hp0, key, hq1]

/-- Consecutive corners about a vertex have the same marked point. -/
theorem face_vertex_eq_of_nextCorner {c d : Fin T.numFaces × Fin 3}
    (h : T.gluing.NextCorner c d) :
    T.face c.1 (stdTriangleVertex (c.2 + 1)) = T.face d.1 (stdTriangleVertex (d.2 + 1)) :=
  (T.face_vertex_eq_of_side_eq (p := (d.1, d.2 + 1)) (q := c) h.2 h.1).symm

end IdealTriangulation

end Canon

end
