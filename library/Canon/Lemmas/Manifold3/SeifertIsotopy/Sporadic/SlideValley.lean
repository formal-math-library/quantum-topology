/-
Segments of a periodic function below a level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BridgePair
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Instances.ZMultiples

/-!
# Valleys of a periodic height

The segments on which a periodic height is below a level it crosses are, with their ends, disjoint
modulo one, so also when widened a little. A point of such a segment which is inside a slab without
critical height round the level is joined to an end inside the slab. The slab may be widened.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_margin_apart`
* `Manifold3.SeifertIsotopy.Thin.valleys_apart`
* `Manifold3.SeifertIsotopy.Thin.valley_in_slab`
* `Manifold3.SeifertIsotopy.Thin.exists_larger_slab`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Pointwise

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- Intervals which are disjoint modulo one are so with a margin. -/
theorem exists_margin_apart {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : ∀ v ∈ Icc a b, ∀ u ∈ Icc c d, ∀ k : ℤ, v ≠ u + k) :
    ∃ η, 0 < η ∧ ∀ v ∈ Icc (a - η) (b + η), ∀ u ∈ Icc (c - η) (d + η), ∀ k : ℤ, v ≠ u + k := by
  set F : Set ℝ := Icc c d + range ((↑) : ℤ → ℝ)
  have hF : IsClosed F :=
    Int.isClosedEmbedding_coe_real.isClosed_range.add_left_of_isCompact isCompact_Icc
  have hdisj : Disjoint (Icc a b) F := disjoint_left.2 fun v hv hvF => by
    obtain ⟨u, hu, _, ⟨k, rfl⟩, hk⟩ := Set.mem_add.1 hvF
    exact h v hv u hu k hk.symm
  obtain ⟨η, hη, hd⟩ := hdisj.exists_cthickenings isCompact_Icc hF
  have hclamp : ∀ {x p q : ℝ}, p ≤ q → x ∈ Icc (p - η) (q + η) →
      max p (min x q) ∈ Icc p q ∧ dist x (max p (min x q)) ≤ η := fun {x p q} hpq hx => by
    refine ⟨⟨le_max_left _ _, max_le hpq (min_le_right _ _)⟩, abs_sub_le_iff.2 ⟨?_, ?_⟩⟩
    · rcases min_cases x q with ⟨e, -⟩ | ⟨e, -⟩ <;>
        linarith [le_max_right p (min x q), hx.2]
    · rcases max_cases p (min x q) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
        linarith [hx.1, min_le_left x q]
  refine ⟨η, hη, fun v hv u hu k hk => ?_⟩
  refine Set.disjoint_left.1 hd (?_ : v ∈ Metric.cthickening η (Icc a b)) ?_
  · exact Metric.mem_cthickening_of_dist_le v _ η _ (hclamp hab hv).1 (hclamp hab hv).2
  · refine Metric.mem_cthickening_of_dist_le v (max c (min u d) + k) η _ ?_ ?_
    · exact Set.add_mem_add (hclamp hcd hu).1 (mem_range_self k)
    · rw [hk, dist_add_right]
      exact (hclamp hcd hu).2

/-- **Valleys with different starts are disjoint modulo one**, their ends included. -/
theorem valleys_apart {f : ℝ → ℝ} (hper : Periodic f 1) {t a b c d : ℝ}
    (ha : f a = t) (hc : f c = t)
    (hab : ∀ r ∈ Ioo a b, f r < t) (hcd : ∀ r ∈ Ioo c d, f r < t)
    (ha' : deriv f a < 0) (hb' : 0 < deriv f b) (hc' : deriv f c < 0) (hd' : 0 < deriv f d)
    (hne : ∀ k : ℤ, c + k ≠ a) :
    ∀ v ∈ Icc a b, ∀ u ∈ Icc c d, ∀ k : ℤ, v ≠ u + k := by
  intro v hv u hu k hk
  have hshift : ∀ x, f (x + k) = f x := fun x => by simpa using hper.int_mul k x
  have hderiv : ∀ x, deriv f (x + k) = deriv f x := fun x => by
    rw [← deriv_comp_add_const, funext hshift]
  rcases lt_trichotomy a (c + k) with h1 | h1 | h1
  · rcases (show c + k ≤ b by linarith [hv.2, hu.1]).eq_or_lt with h2 | h2
    · linarith [h2 ▸ hderiv c]
    · linarith [hab _ ⟨h1, h2⟩, hshift c]
  · exact hne k h1.symm
  · rcases (show a ≤ d + k by linarith [hv.1, hu.2]).eq_or_lt with h2 | h2
    · linarith [h2 ▸ hderiv d]
    · have := hcd (a - k) ⟨by linarith, by linarith⟩
      rw [← hshift, sub_add_cancel] at this
      linarith

/-- **A point of a valley in the slab reaches an end in the slab.** -/
theorem valley_in_slab {f : ℝ → ℝ} (hf : Continuous f) {p q c d t w : ℝ} (hp : f p = t)
    (hq : f q = t) (hin : ∀ r ∈ Ioo p q, f r < t) (ht : t ≤ d)
    (hcrit : ∀ r, f r ∈ Icc c d → deriv f r ≠ 0) (hw : w ∈ Icc p q) (hwc : c ≤ f w) :
    (∀ r ∈ Icc p w, f r ∈ Icc c d) ∨ ∀ r ∈ Icc w q, f r ∈ Icc c d := by
  have hle : ∀ r ∈ Icc p q, f r ≤ d := fun r hr => by
    rcases hr.1.eq_or_lt with rfl | h1
    · rwa [hp]
    rcases hr.2.eq_or_lt with rfl | h2
    · rwa [hq]
    · exact ((hin r ⟨h1, h2⟩).le).trans ht
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨r₁, hr₁, h₁⟩, r₂, hr₂, h₂⟩ := hcon
  have hr₁' : f r₁ < c := not_le.1 fun h' => h₁ ⟨h', hle r₁ ⟨hr₁.1, hr₁.2.trans hw.2⟩⟩
  have hr₂' : f r₂ < c := not_le.1 fun h' => h₂ ⟨h', hle r₂ ⟨hw.1.trans hr₂.1, hr₂.2⟩⟩
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (hr₁.2.trans hr₂.1)) hf.continuousOn
  have hwm : f w ≤ f m := hmax ⟨hr₁.2, hr₂.1⟩
  have hm' : m ∈ Ioo r₁ r₂ := by
    refine ⟨hm.1.lt_of_ne fun e => ?_, hm.2.lt_of_ne fun e => ?_⟩
    · rw [← e] at hwm
      linarith
    · rw [e] at hwm
      linarith
  exact hcrit m ⟨hwc.trans hwm, hle m ⟨hr₁.1.trans hm.1, hm.2.trans hr₂.2⟩⟩
    ((hmax.isLocalMax (Icc_mem_nhds hm'.1 hm'.2)).deriv_eq_zero)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {γ : ℝ → M} {h : M → ℝ}

/-- **A regular slab may be widened.** -/
theorem exists_larger_slab (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hper : Periodic γ 1) {c d : ℝ} (hcd : c ≤ d)
    (hreg : ∀ x, h x ∈ Icc c d → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hknot : ∀ s, h (γ s) ∈ Icc c d → deriv (h ∘ γ) s ≠ 0) :
    ∃ c₁ d₁, c₁ < c ∧ d < d₁ ∧ (∀ x, h x ∈ Icc c₁ d₁ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) ∧
      ∀ s, h (γ s) ∈ Icc c₁ d₁ → deriv (h ∘ γ) s ≠ 0 := by
  have hf : ContDiff ℝ ∞ (h ∘ γ) := (hh.comp hγ).contDiff
  set K := h '' {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0}ᶜ ∪
    (h ∘ γ) '' (Icc (0 : ℝ) 1 ∩ deriv (h ∘ γ) ⁻¹' {0})
  have hK : IsClosed K := by
    refine IsClosed.union ?_ ?_
    · exact ((Manifold.isOpen_setOf_mfderiv_ne_zero hh).isClosed_compl.isCompact.image
        hh.continuous).isClosed
    · exact ((isCompact_Icc.inter_right
        (isClosed_singleton.preimage (hf.continuous_deriv (by simp)))).image hf.continuous).isClosed
  have hsub : Icc c d ⊆ Kᶜ := fun v hv hvK => by
    rcases hvK with ⟨x, hx, rfl⟩ | ⟨s, ⟨-, hs⟩, rfl⟩
    · exact hx (hreg x hv)
    · exact hknot s hv hs
  obtain ⟨η, hη, -, hηs⟩ := exists_Ioo_subset_of_isOpen hcd one_pos hK.isOpen_compl hsub
  have hin : Icc (c - η / 2) (d + η / 2) ⊆ Kᶜ :=
    (Icc_subset_Ioo (by linarith) (by linarith)).trans hηs
  refine ⟨c - η / 2, d + η / 2, by linarith, by linarith,
    fun x hx => not_not.1 fun hx' => hin hx (Or.inl ⟨x, hx', rfl⟩), fun s hs hs' => hin hs
      (Or.inr ⟨Int.fract s, ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩, ?_⟩)⟩
  · have hp : ∀ x, (h ∘ γ) (x + (⌊s⌋ : ℝ)) = (h ∘ γ) x := fun x => by
      simpa using congrArg h (hper.int_mul ⌊s⌋ x)
    have h1 : deriv (h ∘ γ) (Int.fract s + ⌊s⌋) = deriv (h ∘ γ) (Int.fract s) := by
      rw [← deriv_comp_add_const, funext hp]
    rw [Int.fract_add_floor] at h1
    exact h1.symm.trans hs'
  · exact congrArg h (by rw [← Int.self_sub_floor]; simpa using hper.sub_int_mul_eq ⌊s⌋ (x := s))

end Manifold3.SeifertIsotopy.Thin

end
