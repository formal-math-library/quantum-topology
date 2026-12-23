/-
The sets in which the fields of a shrinking sequence change lie in small balls about the zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Shrinking

/-!
# Small balls about the zeros of a plug

If the time of a plug grows along the field in the handles, too, each point that is not a zero lies
on a line through the surface, on a line outside of the plug, or near the short orbit. So sets that
shrink with the handles lie in small balls about the zeros.

## Main results

* `SeibergWitten.HeegaardPlug.IsShrinking.eventually_subset`: neighbourhoods of the zeros.
* `SeibergWitten.HeegaardPlug.IsShrinking.eventually_exists_eq`: the small balls.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} (hA : IsShrinking F A)
  (hD : IsPlugDiagram a b c T) (hF : (F 0).HasTime)
include hA hD hF

/-- The sets in which the fields change leave all points but the zeros. -/
private theorem IsShrinking.eventually_notMem_of_ne {x : M} (hx : (F 0).field x ≠ 0) :
    ∀ᶠ p in atTop ×ˢ 𝓝 x, p.2 ∉ A p.1 := by
  by_cases h : x ∈ (F 0).visible
  · exact hA.eventually_notMem x h
  have h1 (t : ℝ) (ht : t ∈ Icc 1 2) : ∃ ε > 0, ∀ᶠ y in 𝓝 x, ∀ s : ℝ, |s - t| < ε →
      (F 0).winding y ≠ exp (2 * π / T * (s * I)) := by
    have h2 : (F 0).winding x ≠ exp (2 * π / T * (t * I)) := fun h2 =>
      h (.inl (.inl (hF.mem_page_target hD.lt hx ht (h := 0) (by rw [h2, ofReal_zero, zero_add]))))
    have h3 := (((F 0).contMDiff_winding.continuous.comp continuous_snd).continuousAt
      (x := (t, x))).ne_iff_eventually_ne (g := fun p : ℝ × M => exp (2 * π / T * (p.1 * I)))
        (by fun_prop) |>.1 h2
    rw [nhds_prod_eq] at h3
    obtain ⟨P, hP, Q, hQ, h4⟩ := eventually_prod_iff.1 h3
    obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff.1 hP
    exact ⟨ε, hε, hQ.mono fun y hy s hs => h4 (h5 hs) hy⟩
  obtain ⟨ε, hε, h2⟩ := h1 1 (by norm_num)
  obtain ⟨δ, hδ, h3⟩ := h1 2 (by norm_num)
  filter_upwards [(hA.eventually_time _ (lt_min hε hδ)).prod_mk (h2.and h3)] with p hp hpA
  obtain ⟨t, ht | ht, h4⟩ := hp.1 _ hpA
  exacts [hp.2.1 t (ht.trans_le (min_le_left _ _)) h4,
    hp.2.2 t (ht.trans_le (min_le_right _ _)) h4]

/-- **The sets in which the fields change** lie in each neighbourhood of the zeros. -/
theorem IsShrinking.eventually_subset {V : Set M} (hV : IsOpen V)
    (h0 : ∀ x, (F 0).field x = 0 → x ∈ V) : ∀ᶠ n in atTop, A n ⊆ V := by
  have h1 := hV.isClosed_compl.isCompact.mem_prod_nhdsSet_of_forall (l := atTop)
    (s := {p | p.2 ∉ A p.1}) fun x hx => hA.eventually_notMem_of_ne hD hF fun h => hx (h0 x h)
  exact (Filter.Eventually.curry h1).mono fun n hn x hx =>
    not_not.1 fun hxV => hn.self_of_nhdsSet x hxV hx

/-- **The sets in which the fields change** lie in flat balls about the zeros, and these may be as
small as we like. -/
theorem IsShrinking.eventually_exists_eq {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ x ∈ A n, ∃ j, ∃ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 < r ^ 2 ∧
      Sum.elim (F 0).lower (F 0).upper j p = x := by
  set f := Sum.elim (F 0).lower (F 0).upper
  set U : Set (ℂ × ℝ) := {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < (min r 1) ^ 2}
  have h0 : 0 < min r 1 := lt_min hr one_pos
  have hU : 0 ∈ U := by
    rw [mem_ofPred, Prod.fst_zero, Prod.snd_zero, norm_zero, zero_pow two_ne_zero, add_zero]
    exact pow_pos h0 2
  have h1 : IsOpen (⋃ j, f j '' U) := isOpen_iUnion fun j =>
    (f j).isOpen_image_of_subset_source (isOpen_lt (by fun_prop) continuous_const) fun p hp => by
      have h1 : (f j).source = {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1} := by
        obtain i | i := j
        exacts [((F 0).isFlatZero_lower i).source_eq, ((F 0).isFlatZero_upper i).source_eq]
      rw [h1]
      exact (show _ < _ from hp).trans_le (pow_le_one₀ h0.le (min_le_right r 1))
  filter_upwards [hA.eventually_subset hD hF h1 fun x hx => by
    obtain ⟨i, h2 | h2⟩ := (F 0).eq_of_field_eq_zero x hx
    exacts [mem_iUnion.2 ⟨.inl i, 0, hU, h2.symm⟩, mem_iUnion.2 ⟨.inr i, 0, hU, h2.symm⟩]]
    with n hn x hx
  obtain ⟨j, p, hp, h2⟩ := mem_iUnion.1 (hn hx)
  exact ⟨j, p, (show _ < _ from hp).trans_le (by gcongr; exact min_le_left _ _), h2⟩

end SeibergWitten.HeegaardPlug
