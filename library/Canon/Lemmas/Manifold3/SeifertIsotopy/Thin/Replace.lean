/-
Stretches of a knot replaced by curves of the band which they bound.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Move
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Width
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Instances.ZMultiples

/-!
# Stretches of a knot replaced in its band

Stretches of a knot are edges of its band, so they can be replaced, by a diffeomorphism isotopic
to the identity, by curves of the band with the same germs at the ends whose interiors are
embedded. If the height along the new knot has no new extrema but one higher minimum and one
lower maximum, and the new maximum is below the new minimum, its width is smaller.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsBandMap.exists_edgeLine`
* `Manifold3.SeifertIsotopy.Thin.IsBandMap.exists_isotopic_replace`
* `Manifold3.SeifertIsotopy.Thin.pairWidth_lt_of_eq_off`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Pointwise

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- The values with representative in a closed bounded part of the window form a closed set. -/
theorem isClosed_setOf_inWindow_mem {u₀ : ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hKw : K ⊆ Ico u₀ (u₀ + 1)) : IsClosed {v | inWindow u₀ v ∈ K} := by
  have h : {v | inWindow u₀ v ∈ K} = K + range ((↑) : ℤ → ℝ) := by
    ext v
    rw [Set.mem_add]
    constructor
    · intro hv
      exact ⟨_, hv, _, ⟨⌊v - u₀⌋, rfl⟩, by simp [inWindow]⟩
    · rintro ⟨x, hx, _, ⟨k, rfl⟩, rfl⟩
      show inWindow u₀ (x + k) ∈ K
      rwa [inWindow_add_int, inWindow_of_mem (hKw hx)]
  rw [h]
  exact Int.isClosedEmbedding_coe_real.isClosed_range.add_left_of_isCompact hK

/-- A periodic function has a local minimum at a point with one at a translate. -/
theorem isLocalMin_add_int {g : ℝ → ℝ} (hg : Periodic g 1) {v : ℝ} (k : ℤ) (h : IsLocalMin g v) :
    IsLocalMin g (v + k) := by
  have hp : ∀ x, g (x - k) = g x := fun x => by simpa using hg.sub_int_mul_eq k (x := x)
  have hev := (show Continuous fun x : ℝ => x - k from continuous_id.sub continuous_const
    ).continuousAt (x := v + k) |>.tendsto.eventually (by rw [add_sub_cancel_right]; exact h)
  refine hev.mono fun x hx => ?_
  rw [← hp (v + k), add_sub_cancel_right, ← hp x]
  exact hx

/-- A periodic function has a local maximum at a point with one at a translate. -/
theorem isLocalMax_add_int {g : ℝ → ℝ} (hg : Periodic g 1) {v : ℝ} (k : ℤ) (h : IsLocalMax g v) :
    IsLocalMax g (v + k) := by
  have := (isLocalMin_add_int (g := fun x => -g x) (fun x => by simp [hg x]) k h.neg).neg
  simpa using this

/-- Finiteness and the count for one kind of extremum after a change inside `K`. -/
theorem extremum_map_of_eq_off {g g' : ℝ → ℝ} {R : ℝ → ℝ → Prop}
    (Extr : (ℝ → ℝ) → ℝ → Prop) (hshift : ∀ f, Periodic f 1 → ∀ v (k : ℤ), Extr f v → Extr f (v + k))
    (hcongr : ∀ {f f' : ℝ → ℝ} {v}, Extr f' v → f' =ᶠ[𝓝 v] f → Extr f v)
    (hgp : Periodic g 1) (hg'p : Periodic g' 1) (hR : ∀ x, R x x)
    {u₀ : ℝ} {K : Set ℝ} (hKc : IsCompact K) (hK : K ⊆ Ico u₀ (u₀ + 1))
    (heq : ∀ u ∈ Ico u₀ (u₀ + 1), u ∉ K → g' u = g u)
    {a m : ℝ} (ha : a ∈ K) (hae : Extr g a) (hm : ∀ u ∈ K, Extr g' u → u = m ∧ R (g a) (g' u)) :
    ∃ ι : ℝ → ℝ, MapsTo ι {θ ∈ Ico 0 1 | Extr g' θ} {θ ∈ Ico 0 1 | Extr g θ} ∧
      InjOn ι {θ ∈ Ico 0 1 | Extr g' θ} ∧ (∀ θ ∈ {θ ∈ Ico 0 1 | Extr g' θ}, R (g (ι θ)) (g' θ)) ∧
      ∀ θ ∈ {θ ∈ Ico 0 1 | Extr g' θ}, ι θ = inWindow 0 a → g' θ = g' m ∧ Extr g' m := by
  classical
  set ι : ℝ → ℝ := fun θ => if inWindow u₀ θ ∈ K then inWindow 0 a else θ
  have hrep : ∀ θ, Extr g' θ → Extr g' (inWindow u₀ θ) := fun θ h => by
    simpa [inWindow, sub_eq_add_neg] using hshift g' hg'p θ (-⌊θ - u₀⌋) h
  have hsame : ∀ θ, inWindow u₀ θ ∉ K → g' =ᶠ[𝓝 θ] g := fun θ hθ => by
    filter_upwards [(isClosed_setOf_inWindow_mem hKc hK).isOpen_compl.mem_nhds hθ] with v hv
    rw [← apply_inWindow hg'p u₀, ← apply_inWindow hgp u₀]
    exact heq _ (inWindow_mem u₀ v) hv
  have hka : ∀ θ : ℝ, inWindow u₀ θ ∉ K → θ ≠ inWindow 0 a := fun θ hθ he => hθ <| by
    rw [he, show inWindow 0 a = a + ((-⌊a - 0⌋ : ℤ) : ℝ) by simp [inWindow, sub_eq_add_neg],
      inWindow_add_int, inWindow_of_mem (hK ha)]
    exact ha
  refine ⟨ι, fun θ hθ => ?_, fun θ hθ θ' hθ' he => ?_, fun θ hθ => ?_, fun θ hθ he => ?_⟩
  · simp only [ι]
    split_ifs with h
    · have := inWindow_mem 0 a
      rw [zero_add] at this
      exact ⟨this, by simpa [inWindow, sub_eq_add_neg] using hshift g hgp a (-⌊a - 0⌋) hae⟩
    · exact ⟨hθ.1, hcongr hθ.2 (hsame θ h)⟩
  · simp only [ι] at he
    split_ifs at he with h h' h'
    · have h1 := (hm _ h (hrep θ hθ.2)).1.trans (hm _ h' (hrep θ' hθ'.2)).1.symm
      simp only [inWindow] at h1
      refine eq_of_eq_add_int (k := ⌊θ' - u₀⌋ - ⌊θ - u₀⌋) (by push_cast; linarith) ?_ ?_
      · linarith [hθ.1.1, hθ'.1.2]
      · linarith [hθ.1.2, hθ'.1.1]
    · exact absurd he.symm (hka θ' h')
    · exact absurd he (hka θ h)
    · exact he
  · simp only [ι]
    split_ifs with h
    · rw [apply_inWindow hgp, ← apply_inWindow hg'p u₀]
      exact (hm _ h (hrep θ hθ.2)).2
    · rw [(hsame θ h).self_of_nhds]
      exact hR _
  · simp only [ι] at he
    split_ifs at he with h
    · have := (hm _ h (hrep θ hθ.2)).1
      exact ⟨by rw [← apply_inWindow hg'p u₀, this], this ▸ hrep θ hθ.2⟩
    · exact absurd he (hka θ h)

/-- **The width drops when a rising pair is exchanged.** -/
theorem pairWidth_lt_of_eq_off {g g' : ℝ → ℝ} (hfin : HasFiniteExtrema g) (hgp : Periodic g 1)
    (hg'p : Periodic g' 1) {u₀ : ℝ} {K : Set ℝ} (hKc : IsCompact K) (hK : K ⊆ Ico u₀ (u₀ + 1))
    (heq : ∀ u ∈ Ico u₀ (u₀ + 1), u ∉ K → g' u = g u)
    {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K) (hae : IsLocalMin g a) (hbe : IsLocalMax g b)
    (hab : g a ≤ g b) {m n : ℝ} (hm : ∀ u ∈ K, IsLocalMin g' u → u = m ∧ g a ≤ g' u)
    (hn : ∀ u ∈ K, IsLocalMax g' u → u = n ∧ g' u ≤ g b)
    (hlost : IsLocalMin g' m → IsLocalMax g' n → g' n < g' m) :
    HasFiniteExtrema g' ∧ pairWidth g' < pairWidth g := by
  obtain ⟨ι, hι, hιi, hιle, hιa⟩ := extremum_map_of_eq_off (R := fun x y => x ≤ y) IsLocalMin
    (fun f hf v k h => isLocalMin_add_int hf k h) (fun h e => h.congr e) hgp hg'p (fun _ => le_rfl)
    hKc hK heq ha hae hm
  obtain ⟨κ, hκ, hκi, hκle, hκb⟩ := extremum_map_of_eq_off (R := fun x y => y ≤ x) IsLocalMax
    (fun f hf v k h => isLocalMax_add_int hf k h) (fun h e => h.congr e) hgp hg'p (fun _ => le_rfl)
    hKc hK heq hb hbe hn
  refine ⟨⟨Set.Finite.of_injOn hι hιi hfin.1, Set.Finite.of_injOn hκ hκi hfin.2⟩,
    pairWidth_lt_of_injOn hfin hι hιi hκ hκi hιle hκle
      (a := inWindow 0 a) (b := inWindow 0 b) ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ fun x hx y hy hxa hyb => ?_⟩
  · simpa using inWindow_mem 0 a
  · simpa [inWindow, sub_eq_add_neg] using isLocalMin_add_int hgp (-⌊a - 0⌋) hae
  · simpa using inWindow_mem 0 b
  · simpa [inWindow, sub_eq_add_neg] using isLocalMax_add_int hgp (-⌊b - 0⌋) hbe
  · simpa [apply_inWindow hgp] using hab
  · obtain ⟨h1, h2⟩ := hιa x hx hxa
    obtain ⟨h3, h4⟩ := hκb y hy hyb
    rw [h1, h3]
    exact hlost h2 h4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M}

/-- Each edge of the band runs along the knot at the speed `α`. -/
theorem IsBandMap.exists_edgeLine (B : IsBandMap γ α a) {e : ℝ} (he : e = 1 ∨ e = -1) :
    ∃ μ : ℝ, ∀ u : ℝ, a (e, (α : ℝ)⁻¹ * u + μ) = γ u := by
  have hα : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := B.two_le; omega)
  rcases he with rfl | rfl
  · obtain ⟨c, hc⟩ := B.right_edge
    refine ⟨-(c / α), fun u => (hc _).trans (congrArg γ ?_)⟩
    field_simp
    ring
  · exact ⟨0, fun u => (B.left_edge _).trans (congrArg γ (by field_simp; ring))⟩

variable [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M]

/-- **Stretches of the knot are replaced by curves of the band.** -/
theorem IsBandMap.exists_isotopic_replace (o : Manifold.Orientation (𝓡 3) M)
    (B : IsBandMap γ α a) {u₀ : ℝ} {O N : Set ℝ} (hO : IsOpen O) (hNc : IsCompact (closure N))
    (hNO : closure N ⊆ O) (hOw : O ⊆ Ioo u₀ (u₀ + 1)) {L c : ℝ → ℝ × ℝ} (hL : ContDiffOn ℝ ∞ L O)
    (hc : ContDiffOn ℝ ∞ c O) (hedge : ∀ u ∈ O, (L u).1 = 1 ∨ (L u).1 = -1)
    (hbase : ∀ u ∈ O, a (L u) = γ u) (hfix : ∀ u ∈ O, u ∉ N → c u = L u)
    (hin : ∀ u ∈ N, |(c u).1| < 1)
    (hinj : ∀ u ∈ N, ∀ r ∈ N, ∀ k : ℤ, c u = c r + (0, (k : ℝ)) → u = r)
    (hc' : ∀ u ∈ O, deriv c u ≠ 0) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      (∀ u ∈ O, f (γ u) = a (c u)) ∧ ∀ u ∈ Ico u₀ (u₀ + 1), u ∉ O → f (γ u) = γ u := by
  have hle : ∀ u ∈ O, |(c u).1| ≤ 1 := fun u hu => by
    by_cases hN : u ∈ N
    · exact (hin u hN).le
    · rw [hfix u hu hN]
      rcases hedge u hu with h | h <;> simp [h]
  have hfst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ O, |(movePoint L c s u).1| ≤ 1 := fun s hs u hu => by
    have h1 := abs_le.1 (hle u hu)
    have h2 : |(L u).1| = 1 := by rcases hedge u hu with h | h <;> simp [h]
    have h3 := abs_le.1 h2.le
    simp only [movePoint, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, abs_le]
    constructor <;> nlinarith [hs.1, hs.2]
  have hint : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ u ∈ N, u ∈ O → |(movePoint L c s u).1| < 1 :=
    fun s hs u huN hu => by
      have h1 := abs_lt.1 (hin u huN)
      simp only [movePoint, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, abs_lt]
      rcases hedge u hu with h | h <;> rw [h] <;> constructor <;> nlinarith [hs.1, hs.2]
  have hdich : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ O,
      |(movePoint L c s u).1| < 1 ∨ movePoint L c s u = L u := fun s hs u hu => by
    by_cases hN : u ∈ N
    · rcases hs.1.eq_or_lt with h | h
      · exact Or.inr (by simp [movePoint, ← h])
      · exact Or.inl (hint s ⟨h, hs.2⟩ u hN hu)
    · exact Or.inr (by simp [movePoint, hfix u hu hN])
  have hNO' : N ⊆ O := subset_closure.trans hNO
  refine exists_isotopic_move o B.knot_smooth B.knot_period B.knot_injective B.knot_immersed
    isOpen_univ B.smooth.contMDiffOn hO hNc hNO hOw hL hc hbase hfix
    (fun _ _ _ _ => mem_univ _) ?_ ?_ ?_ ?_ hc'
  · rintro _ ⟨s, hs, u, hu, rfl⟩ _ ⟨r, hr, v, hv, rfl⟩ he
    suffices h : ∃ k : ℤ, movePoint L c r v = movePoint L c s u + (0, (k : ℝ)) by
      obtain ⟨k, hk⟩ := h
      refine Eventually.of_forall fun y => ?_
      show a (y + (movePoint L c r v - movePoint L c s u)) = a y
      rw [hk, add_sub_cancel_left]
      simpa using B.period.zsmul k y
    rcases hdich s hs u hu with h1 | h1 <;> rcases hdich r hr v hv with h2 | h2
    · exact B.interior_injective _ _ h1 h2 he
    · rw [h2, hbase v hv] at he
      exact absurd ⟨v, he.symm⟩ (B.interior_off _ h1)
    · rw [h1, hbase u hu] at he
      exact absurd ⟨u, he⟩ (B.interior_off _ h2)
    · refine ⟨0, ?_⟩
      rw [h1, h2, hbase u hu, hbase v hv] at he
      obtain ⟨k, hk⟩ := B.knot_injective _ _ he
      rw [h1, h2, eq_of_eq_add_int hk (by linarith [(hOw hu).1, (hOw hv).2])
        (by linarith [(hOw hu).2, (hOw hv).1])]
      simp
  · rintro _ ⟨s, hs, u, hu, rfl⟩
    exact B.immersed _ (hfst s hs u hu)
  · exact fun s hs u hu r _ _ he => B.interior_off _ (hint s hs u hu (hNO' hu)) ⟨r, he.symm⟩
  · intro u hu v hv he
    obtain ⟨k, hk⟩ := B.interior_injective _ _ (hin u hu) (hin v hv) he
    exact (hinj v hv u hu k hk).symm

end Manifold3.SeifertIsotopy.Thin
