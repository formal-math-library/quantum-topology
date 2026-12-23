/-
Degrees at the two ends of a sequence of sections whose zeros have a broken limit.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Joints
import Canon.Lemmas.SeibergWitten.SpinorFlow.BrokenFollows
import Canon.Lemmas.SeibergWitten.SpinorFlow.LevelDegree
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Degrees at the ends of a broken limit

The zeros of sections of the first line of spinors over the product of a line and a three-manifold
have a broken limit. Then the sections have degrees near both ends of the line. These differ by the
relative Chern numbers and the intersections of the surfaces of all levels, and by the turns of the
sections along the orbits at the ends.

## Main result

* `SeibergWitten.SpinorFlow.exists_forall_sub_eq_sum`: the difference of these degrees.
-/

open EmbeddedContact Filter Manifold Manifold3 Set Topology
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten.VortexLine
open SeibergWitten.VortexSurface (IsReebFrame)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {ι : Type*} [Fintype ι]
  {T : ι → LinearTube e.toFun} {v n : Y → Fin 3 → ℝ} {β : Y → ℍ[ℝ]}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {ψ : (y : Y) → TangentSpace (𝓡 3) y}
  {X : Y → ℝ × FarFloer.Taubes.Space →L[ℝ] ℝ × FarFloer.Taubes.Space}
  {Z : ℕ → Set (ℝ × Y)} {c : ℕ → (ℂ → ℝ × Y) → ℤ} {L : ℕ} {a : ℕ → Fin L → ℝ}
  {𝒞 : Fin L → Set (ℝ × Y) →₀ ℕ} {r : Fin (L + 1) → Set Y →₀ ℕ}

/-- **The degrees at the ends** of sections whose zeros have a broken limit. -/
theorem exists_forall_sub_eq_sum (hα : IsReebFrame o e.isFrame α v)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    (hT : ∀ i, ∀ y ∈ (T i).image (T i).radius, v y = ![1, 0, 0])
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, ψ y⟩ : TangentBundle (𝓡 3) Y))
    (hψα : ∀ y, α y (fun _ => ψ y) = 0) (hψT : ∀ i, ∀ y ∈ (T i).orbit, ψ y = e.toFun 1 y)
    -- the levels
    (h : IsBrokenLimit α X Z c a 𝒞 r) (hr : ∀ j, ∀ C ∈ (r j).support, ∃ i, C = (T i).orbit)
    {w : ∀ i, ↥(𝒞 i).support → Parametrisation Y}
    (hw : ∀ i, IsResolution α X (r i.succ) (r i.castSucc) (𝒞 i) (w i))
    {N : Fin L → ℤ} (hN : ∀ i, ∃ (c : ↥(𝒞 i).support → ℤ)
      (q : ↥(𝒞 i).support → ↥(𝒞 i).support → ℤ),
      (∀ k, HasRelativeChernNumber α ψ (w i k) (c k)) ∧
      (∀ k l, HasRelativeIntersection α ψ (w i k) (w i l) (q k l)) ∧
        N i = ∑ k : ↥(𝒞 i).support, (𝒞 i k : ℤ) * c k +
          ∑ k : ↥(𝒞 i).support, ∑ l : ↥(𝒞 i).support, (𝒞 i k : ℤ) * 𝒞 i l * q k l)
    -- the sections
    {s : ℕ → ℝ × Y → ℍ[ℝ]} (hs : ∀ j, CountsZeros v n (s j) (Z j) (c j))
    (hβ : IsTubeSection e T v n β) :
    ∃ b b' : ℕ → ℝ, ∀ᶠ j in atTop, ∀ t ≤ b j, ∀ t' ≥ b' j, ∀ χ χ' k k',
      HasTubeDegree e T v n β (fun y => s j (t, y)) χ k →
      HasTubeDegree e T v n β (fun y => s j (t', y)) χ' k' →
        k' - k = (∑ i, ((r (Fin.last L) (T i).orbit : ℤ) * χ' i - r 0 (T i).orbit * χ i) -
          ∑ i, N i : ℤ) := by
  obtain ⟨J, hJ⟩ := GaugeAnalysis.exists_isCompatibleStructure hα.isContactForm
  obtain ⟨t, ht⟩ := h.exists_joints
  have hrt (k : ι) := (T k).radius_pos
  have hlt (i : Fin L) : ∀ᶠ j in atTop, t j i.castSucc ≤ t j i.succ := by
    filter_upwards [((ht i i.castSucc).2 le_rfl).eventually_ge_atTop 0,
      ((ht i i.succ).1 i.castSucc_lt_succ).eventually_ge_atTop 0] with j h1 h2
    exact sub_nonneg.1 (h1.trans (sub_le_sub (sub_nonneg.1 h2) le_rfl))
  -- off the tubes there are no zeros between the levels
  let K : Set Y := {y | ∀ i, y ∉ (T i).image ((T i).radius / 4)}
  have hK : IsCompact K := by
    have h1 : IsOpen (⋃ i, (T i).image ((T i).radius / 4)) :=
      isOpen_iUnion fun i => (T i).isOpen_image e.isFrame (div_le_self (hrt i).le (by norm_num))
    convert h1.isClosed_compl.isCompact using 1
    ext y
    simp [K]
  have hrK (j) (C) (hC : C ∈ (r j).support) : Disjoint K C := by
    obtain ⟨i, rfl⟩ := hr j C hC
    refine disjoint_left.2 fun y hy hyC => hy i ?_
    obtain ⟨p, hp, rfl⟩ := hyC
    refine ⟨p, ?_, rfl⟩
    show ‖p.2‖ < _
    rw [show p.2 = 0 from hp, norm_zero]
    exact div_pos (hrt i) zero_lt_four
  have h1 (j : Fin (L + 1)) := h.eventually_forall_notMem hK (hrK j) (P := fun n s => s = t n j)
    fun i R => by
      by_cases hi : i.castSucc < j
      · filter_upwards [((ht i j).1 hi).eventually_ge_atTop R] with n hn s hs
        exact ⟨fun _ => hs ▸ hn, fun hi' => absurd hi hi'.not_gt⟩
      · filter_upwards [((ht i j).2 (not_lt.1 hi)).eventually_ge_atTop R] with n hn s hs
        exact ⟨fun hi' => absurd hi' hi, fun _ => hs ▸ hn⟩
  have h2 := h.eventually_forall_notMem hK (hrK 0) (P := fun n s => s ≤ t n 0) fun i R => by
    filter_upwards [((ht i 0).2 (Fin.zero_le _)).eventually_ge_atTop R] with n hn s hs
    exact ⟨fun hi => absurd hi (Fin.not_lt_zero _), fun _ => hn.trans (sub_le_sub le_rfl hs)⟩
  have h3 := h.eventually_forall_notMem hK (hrK (Fin.last L)) (P := fun n s => t n (Fin.last L) ≤ s)
    fun i R => by
      filter_upwards [((ht i (Fin.last L)).1 (Fin.castSucc_lt_last i)).eventually_ge_atTop R]
        with n hn s hs
      exact ⟨fun _ => hn.trans (sub_le_sub hs le_rfl), fun hi => absurd hi
          (Fin.castSucc_lt_last i).not_ge⟩
  have hu (i k) : IsFramedSurface α ψ (w i k) := by
    obtain ⟨c, q, h4, -⟩ := hN i
    exact (h4 k).1
  have h4 (i : Fin L) : ∀ᶠ j in atTop, ∀ χ χ' k k',
      HasTubeDegree e T v n β (fun y => s j (t j i.castSucc, y)) χ k →
      HasTubeDegree e T v n β (fun y => s j (t j i.succ, y)) χ' k' →
        k' - k = (∑ l, ((r i.succ (T l).orbit : ℤ) * χ' l - r i.castSucc (T l).orbit * χ l) -
          N i : ℤ) := by
    obtain ⟨c', q, hc', hq, hNi⟩ := hN i
    have h4 := (follows_of_isBrokenLimit hα.isContactForm h hw hu hs ht i).eventually_sub_eq_sum
      hα hn hn1 hT hd hψ hψα hψT (hu i) (hw i).finite_multiple (fun k z hz => ?_) hJ
      (hw i).hasFamilyEnds hc' hq hβ hβ
    · filter_upwards [h4, hlt i] with j h4 hj χ χ' k k' hk hk'
      rw [h4 _ _ χ χ' k k' ?_ ?_ hk hk', hNi]
      · push_cast
        exact neg_add_eq_sub _ _
      · filter_upwards [eventually_le_atBot (t j i.castSucc - a j i)] with σ hσ y
        rw [window, max_eq_left ((min_le_left _ _).trans (le_sub_iff_add_le'.1 hσ))]
      · filter_upwards [eventually_ge_atTop (t j i.succ - a j i)] with σ hσ y
        rw [window, min_eq_right (sub_le_iff_le_add'.1 hσ), max_eq_right hj]
    · obtain ⟨σ, C, hC, l, h5⟩ := (hw i).hasFamilyEnds.exists_isEnd_mem
        (Finsupp.mem_support_iff.1 k.2) hz
      obtain ⟨i', rfl⟩ := (Finset.mem_union.1 hC).elim (hr _ C) (hr _ C)
      exact ⟨σ, i', l, h5⟩
  refine ⟨fun j => t j 0, fun j => t j (Fin.last L), ?_⟩
  filter_upwards [eventually_all.2 h1, h2, h3, eventually_all.2 h4] with
    j h1 h2 h3 h4 τ hτ τ' hτ' χ χ' k k' hk hk'
  have hsc (τ : ℝ) : Continuous fun y => s j (τ, y) := (hs j).continuous.comp (by fun_prop)
  choose X₀ K₀ hK₀ using fun i => hβ.exists_hasTubeDegree hT hd hα.contMDiff hn
    hα.dotProduct_self hn1 (hsc (t j i)) (fun y => (hs j).imQ_mul (t j i, y)) fun y hy h0 =>
      h1 i _ rfl y hy ((hs j).mem_of_eq_zero _ h0)
  have h5 (τ σ : ℝ) (χ : ι → ℤ) (k : ℝ) (hk : HasTubeDegree e T v n β (fun y => s j (τ, y)) χ k)
      (h0 : ∀ x ∈ uIcc τ σ, ∀ y ∈ K, s j (x, y) ≠ 0) :
      HasTubeDegree e T v n β (fun y => s j (σ, y)) χ k := by
    simpa using HasTubeDegree.of_homotopy hT hd (A := fun x y => s j (AffineMap.lineMap τ σ x, y))
      (by simpa using hk) hβ hn.continuous hn1 ((hs j).continuous.comp
        ((AffineMap.lineMap_continuous.comp continuous_fst).prodMk continuous_snd))
      (fun x _ y => (hs j).imQ_mul _) fun x hx y hy => h0 _
        ((convex_uIcc τ σ).lineMap_mem left_mem_uIcc right_mem_uIcc hx) y hy
  obtain ⟨rfl, rfl⟩ := (h5 _ _ _ _ hk fun x hx y hy h0 =>
    h2 x (uIcc_of_le hτ ▸ hx).2 y hy ((hs j).mem_of_eq_zero _ h0)).unique (hK₀ 0) hβ hn1
  obtain ⟨rfl, rfl⟩ := (h5 _ _ _ _ hk' fun x hx y hy h0 =>
    h3 x (uIcc_of_ge hτ' ▸ hx).1 y hy ((hs j).mem_of_eq_zero _ h0)).unique (hK₀ (Fin.last L)) hβ hn1
  have h6 := fun i => h4 i _ _ _ _ (hK₀ i.castSucc) (hK₀ i.succ)
  have key {A : Type} [AddCommGroup A] (f : Fin (L + 1) → A) :
      ∑ i : Fin L, (f i.succ - f i.castSucc) = f (Fin.last L) - f 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, add_comm, ← Fin.sum_univ_succ,
      Fin.sum_univ_castSucc, add_comm]
  have h7 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => h6 i
  rw [key] at h7
  have h8 := key fun i => ∑ l, (r i (T l).orbit : ℤ) * X₀ i l
  rw [h7, ← Int.cast_sum]
  simp only [Finset.sum_sub_distrib] at h8 ⊢
  rw [h8]

end SeibergWitten.SpinorFlow
