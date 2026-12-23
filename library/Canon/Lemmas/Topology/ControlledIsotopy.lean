/-
A local property of homeomorphisms is reached by isotopies that rest on a closed set.
-/
import Canon.Lemmas.Topology.SupportedIsotopy
import Mathlib.Data.Pi.Interval

/-!
# Controlled isotopies to homeomorphisms with a local property

Let a property of maps at the points of a closed part of a Euclidean space be local, as smoothness
along a stratum is, and let every homeomorphism with the property on a set get it on a compact set
as well, by an isotopy with small support.  Then a homeomorphism gets the property at all points off
a closed set `F`, by an isotopy of the whole space that rests on `F`: the supports shrink towards
`F`.  The isotopy keeps given subsets, the strata, if the steps do.

Route: a space in a Euclidean space has cells off `F` that shrink towards `F`, the preimages of the
unit cubes under a proper map to a Euclidean space of one dimension more; the cubes have finitely
many colours such that those of one colour are apart, and each colour takes one step.

## Main definitions

* `DecompositionSpace.SupportedIsotopy.Keeps`: the isotopy keeps the members of a family of sets.
* `DecompositionSpace.HasStepsOff`: the property can be reached on compact sets off `F`.

## Main results

* `DecompositionSpace.exists_supportedIsotopy_shrinking`: isotopies with shrinking supports.
* `DecompositionSpace.exists_shrinking_cells`: the cells.
* `DecompositionSpace.HasStepsOff.exists_isotopy`: the isotopy.
-/

open Set Function Filter Topology
open scoped unitInterval

namespace DecompositionSpace

open Manifold3.SmoothUniqueness

variable {X Y ι κ : Type*} [TopologicalSpace X]

/-- An isotopy supported in `C` keeps every set that contains `C`. -/
theorem SupportedIsotopy.slice_mem {C U : Set X} (Φ : SupportedIsotopy X C) (h : C ⊆ U) (t : I)
    {x : X} (hx : x ∈ U) : Φ.slice t x ∈ U := by
  by_contra hn
  have := (Φ.slice t).injective (Φ.slice_of_notMem t fun hC => hn (h hC))
  exact hn (this.symm ▸ hx)

/-- **Isotopies with shrinking supports make one isotopy**: let isotopies be supported in closed
parts of disjoint open sets, of which only finitely many that meet a neighbourhood of a given point
are larger than a given size. -/
theorem exists_supportedIsotopy_shrinking {E : Type*} [PseudoMetricSpace E] {e : X → E}
    (he : IsInducing e) {C U : κ → Set X} (hC : ∀ i, IsClosed (C i)) (hCU : ∀ i, C i ⊆ U i)
    (hU : ∀ i, IsOpen (U i)) (hd : Pairwise (Disjoint on U))
    (hs : ∀ x, ∀ ε > 0, ∃ N ∈ 𝓝 x,
      {i | (U i ∩ N).Nonempty ∧ ∃ y ∈ U i, ∃ z ∈ U i, ε < dist (e y) (e z)}.Finite)
    (Φ : ∀ i, SupportedIsotopy X (C i)) :
    ∃ Ψ : SupportedIsotopy X (⋃ i, U i), ∀ t i, EqOn (Ψ.slice t) ((Φ i).slice t) (U i) := by
  classical
  let G (T : κ → I × X → X) (q : I × X) : X := if h : ∃ i, q.2 ∈ U i then T h.choose q else q.2
  have hG : ∀ T i (q : I × X), q.2 ∈ U i → G T q = T i q := fun T i q hq => by
    have h : ∃ i, q.2 ∈ U i := ⟨i, hq⟩
    have hi : h.choose = i := by_contra fun hn => disjoint_left.1 (hd hn) h.choose_spec hq
    simp only [G, dif_pos h, hi]
  have hG' : ∀ T (q : I × X), (∀ i, q.2 ∉ U i) → G T q = q.2 := fun T q hq =>
    dif_neg fun ⟨i, hi⟩ => hq i hi
  have hc : ∀ T : κ → I × X → X, (∀ i, Continuous (T i)) → (∀ i q, q.2 ∈ U i → T i q ∈ U i) →
      (∀ i q, q.2 ∉ C i → T i q = q.2) → Continuous (G T) := fun T hT hTU hTC =>
    continuous_iff_continuousAt.2 fun q => by
    by_cases hq : ∃ i, q.2 ∈ U i
    · obtain ⟨i, hi⟩ := hq
      refine (hT i).continuousAt.congr ?_
      filter_upwards [((hU i).preimage continuous_snd).mem_nhds hi] with p hp
      exact (hG T i p hp).symm
    · have hq' : ∀ i, q.2 ∉ U i := fun i hi => hq ⟨i, hi⟩
      rw [ContinuousAt, hG' T q hq', he.tendsto_nhds_iff, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN, hfin⟩ := hs q.2 (ε / 2) (half_pos hε)
      filter_upwards [continuous_snd.continuousAt.eventually hN, hfin.eventually_all.2 fun i _ =>
        continuous_snd.continuousAt.eventually ((hC i).isOpen_compl.mem_nhds fun h =>
          hq' i (hCU i h)), (he.continuous.comp continuous_snd).continuousAt.eventually
            (Metric.ball_mem_nhds _ (half_pos hε))] with p hpN hp hp'
      have hp'' : dist (e p.2) (e q.2) < ε / 2 := hp'
      by_cases h : ∃ i, p.2 ∈ C i
      · obtain ⟨i, hi⟩ := h
        have h₁ : dist (e (T i p)) (e p.2) ≤ ε / 2 := by
          by_contra hlt
          exact hp i ⟨⟨_, hCU i hi, hpN⟩, _, hTU i p (hCU i hi), _, hCU i hi, not_le.1 hlt⟩ hi
        rw [comp_apply, hG T i p (hCU i hi)]
        linarith [dist_triangle (e (T i p)) (e p.2) (e q.2)]
      · have hpT : G T p = p.2 := by
          by_cases h' : ∃ i, p.2 ∈ U i
          · obtain ⟨i, hi⟩ := h'
            exact (hG T i p hi).trans (hTC i p fun hC => h ⟨i, hC⟩)
          · exact hG' T p fun i hi => h' ⟨i, hi⟩
        rw [comp_apply, hpT]
        exact hp''.trans (half_lt_self hε)
  let S i (q : I × X) : X := (Φ i).slice q.1 q.2
  let S' i (q : I × X) : X := ((Φ i).slice q.1).symm q.2
  have hSU : ∀ i (q : I × X), q.2 ∈ U i → S i q ∈ U i := fun i q => (Φ i).slice_mem (hCU i) q.1
  have hSC : ∀ i (q : I × X), q.2 ∉ C i → S i q = q.2 := fun i q => (Φ i).slice_of_notMem q.1
  have hSC' : ∀ i (q : I × X), q.2 ∉ C i → S' i q = q.2 := fun i q hq =>
    (Homeomorph.symm_apply_eq _).2 (hSC i q hq).symm
  have hSU' : ∀ i (q : I × X), q.2 ∈ U i → S' i q ∈ U i := fun i q hq => by
    by_contra hn
    have h : q.2 = S' i q := (((Φ i).slice q.1).apply_symm_apply q.2).symm.trans
      (hSC i (q.1, S' i q) fun h => hn (hCU i h))
    exact hn (h ▸ hq)
  have hinv : ∀ T T' : κ → I × X → X, (∀ i q, q.2 ∈ U i → T i q ∈ U i) →
      (∀ i (q : I × X), T' i (q.1, T i q) = q.2) → ∀ q : I × X, G T' (q.1, G T q) = q.2 :=
    fun T T' hT h q => by
      by_cases hq : ∃ i, q.2 ∈ U i
      · obtain ⟨i, hi⟩ := hq
        rw [hG T i q hi, hG T' i (q.1, T i q) (hT i q hi), h]
      · rw [hG' T q fun i hi => hq ⟨i, hi⟩]
        exact hG' T' q fun i hi => hq ⟨i, hi⟩
  refine ⟨⟨⟨⟨fun q => (q.1, G S q), fun q => (q.1, G S' q),
    fun q => Prod.ext rfl (hinv S S' hSU (fun i q => ((Φ i).slice q.1).symm_apply_apply q.2) q),
    fun q => Prod.ext rfl (hinv S' S hSU' (fun i q => ((Φ i).slice q.1).apply_symm_apply q.2) q)⟩,
    continuous_fst.prodMk (hc S (fun i => (Φ i).track.continuous.snd) hSU hSC),
    continuous_fst.prodMk (hc S' (fun i => (Φ i).track.symm.continuous.snd) hSU' hSC')⟩,
    fun q => rfl, fun x => Prod.ext rfl ?_, fun t x hx => Prod.ext rfl
      (hG' S (t, x) fun i hi => hx (mem_iUnion.2 ⟨i, hi⟩))⟩, fun t i x hx => hG S i (t, x) hx⟩
  by_cases h : ∃ i, x ∈ U i
  · obtain ⟨i, hi⟩ := h
    exact (hG S i (0, x) hi).trans ((Φ i).slice_zero x)
  · exact hG' S (0, x) fun i hi => h ⟨i, hi⟩

/-- The isotopy keeps each of the sets `D i`. -/
def SupportedIsotopy.Keeps {O : Set X} (Φ : SupportedIsotopy X O) (D : ι → Set X) : Prop :=
  ∀ t i x, Φ.slice t x ∈ D i ↔ x ∈ D i

/-- Let `Θ` be an isotopy that rests on `F` and keeps the sets `D i`.  If the end of `Θ` followed by
`h` has the property at the points of a set `P`, it gets it at the points of a compact set as well,
after an isotopy that keeps the sets `D i` and has compact support near the compact set. -/
def HasStepsOff (reg : (X → Y) → X → Prop) (F : Set X) (D : ι → Set X) (h : X → Y) : Prop :=
  ∀ (Θ : SupportedIsotopy X Fᶜ) (P R U : Set X), Θ.Keeps D → IsClosed (P ∪ F) → Disjoint P F →
    (∀ x ∈ P, reg (h ∘ Θ.slice 1) x) → IsCompact R → IsOpen U → R ⊆ U → Disjoint U F →
      ∃ (C : Set X) (Φ : SupportedIsotopy X C), IsCompact C ∧ C ⊆ U ∧ Φ.Keeps D ∧
        ∀ x ∈ P ∪ R, reg (h ∘ Θ.slice 1 ∘ Φ.slice 1) x

/-- **Small cells off a closed set**: a closed part of a Euclidean space has, off a closed set `F`,
finitely many families of compact cells with disjoint open neighbourhoods that shrink towards `F`,
and the cells cover what is not in `F`. -/
theorem exists_shrinking_cells {k : ℕ} {e : X → Fin k → ℝ} (he : IsClosedEmbedding e) {F : Set X}
    (hF : IsClosed F) :
    ∃ R V : (Fin (k + 1) → Fin 2) → (Fin (k + 1) → ℤ) → Set X, (∀ c n, IsCompact (R c n)) ∧
      (∀ c n, IsOpen (V c n)) ∧ (∀ c n, R c n ⊆ V c n) ∧ (∀ c n, Disjoint (V c n) F) ∧
      (∀ x ∉ F, ∃ c n, x ∈ R c n) ∧ (∀ c, Pairwise (Disjoint on V c)) ∧
      (∀ c, ∀ x ∉ F, ∃ N ∈ 𝓝 x, {n | (V c n ∩ N).Nonempty}.Finite) ∧
      ∀ c x, ∀ ε > 0, ∃ N ∈ 𝓝 x,
        {n | (V c n ∩ N).Nonempty ∧ ∃ y ∈ V c n, ∃ z ∈ V c n, ε < dist (e y) (e z)}.Finite := by
  classical
  obtain ⟨ρ, hρ, hρ₀, hρ₁, hρF⟩ : ∃ ρ : X → ℝ, Continuous ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∀ x, ρ x ≤ 1) ∧
      ∀ x, ρ x = 0 ↔ x ∈ F := by
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, fun _ => le_rfl, fun x => by simp⟩
    · refine ⟨fun x => min 1 (Metric.infDist (e x) (e '' F)), continuous_const.min
        ((Metric.continuous_infDist_pt _).comp he.continuous), fun x => le_min zero_le_one
          Metric.infDist_nonneg, fun x => min_le_left _ _, fun x => ?_⟩
      rw [← he.injective.mem_set_image, (he.isClosedMap F hF).mem_iff_infDist_zero (hne.image e)]
      refine ⟨fun h => ?_, fun h => (congrArg (min 1) h).trans (min_eq_right zero_le_one)⟩
      rcases min_choice 1 (Metric.infDist (e x) (e '' F)) with h' | h'
      · exact absurd (h'.symm.trans h) one_ne_zero
      · exact h'.symm.trans h
  let g (x : X) : Fin (k + 1) → ℝ := Fin.cons 1 (e x)
  have hg : Continuous g := continuous_const.finCons he.continuous
  have hgi : ∀ i, Continuous fun x => g x i := fun i => (continuous_apply i).comp hg
  let a (c : Fin (k + 1) → Fin 2) (n : Fin (k + 1) → ℤ) (i : Fin (k + 1)) : ℝ := 2 * n i + (c i : ℕ)
  let R c n : Set X := {x | ∀ i, a c n i * ρ x ≤ g x i ∧ g x i ≤ (a c n i + 1) * ρ x}
  let V c n : Set X :=
    {x | 0 < ρ x ∧ ∀ i, (a c n i - 1 / 2) * ρ x < g x i ∧ g x i < (a c n i + 3 / 2) * ρ x}
  have hpos : ∀ x ∉ F, 0 < ρ x := fun x hx => (hρ₀ x).lt_of_ne fun h => hx ((hρF x).1 h.symm)
  -- only finitely many cells reach far away from `F` in a bounded part
  have hfin : ∀ c B, ∀ r > 0, {n | ∃ x ∈ V c n, r < ρ x ∧ ‖g x‖ ≤ B}.Finite := fun c B r hr => by
    refine (finite_Icc (fun _ : Fin (k + 1) => -(⌈B / r⌉ + 2)) fun _ => ⌈B / r⌉ + 2).subset ?_
    rintro n ⟨x, ⟨hx, hxi⟩, hrx, hB⟩
    have hBr := Int.le_ceil (B / r)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
    have key : ∀ i, |g x i / ρ x| ≤ ⌈B / r⌉ := fun i => by
      rw [abs_div, abs_of_pos hx]
      exact (div_le_div₀ hB0 ((norm_le_pi_norm (g x) i).trans hB) hr hrx.le).trans hBr
    have hc : ∀ i, (0 : ℝ) ≤ (c i : ℕ) ∧ ((c i : ℕ) : ℝ) ≤ 1 := fun i =>
      ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.1 (c i).2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h₁ := (div_lt_iff₀ hx).2 (hxi i).2
      have h₂ := (abs_le.1 (key i)).1
      have h₃ : (-(⌈B / r⌉ + 2) : ℝ) ≤ n i := by
        have := hc i
        simp only [a] at h₁
        by_contra h
        have h₄ : (n i : ℝ) ≤ -(⌈B / r⌉ + 2) - 1 := by
          have : n i < -(⌈B / r⌉ + 2) := by exact_mod_cast not_le.1 h
          exact_mod_cast Int.le_sub_one_of_lt this
        have h₅ : (0 : ℝ) ≤ ⌈B / r⌉ := (div_nonneg hB0 hr.le).trans hBr
        linarith
      exact_mod_cast h₃
    · have h₁ := (lt_div_iff₀ hx).2 (hxi i).1
      have h₂ := (abs_le.1 (key i)).2
      have h₃ : (n i : ℝ) ≤ ⌈B / r⌉ + 2 := by
        have := hc i
        simp only [a] at h₁
        have h₅ : (0 : ℝ) ≤ ⌈B / r⌉ := (div_nonneg hB0 hr.le).trans hBr
        linarith
      exact_mod_cast h₃
  have hnear : ∀ x, {y | ‖g y‖ < ‖g x‖ + 1} ∈ 𝓝 x := fun x =>
    (isOpen_lt hg.norm continuous_const).mem_nhds (lt_add_one ‖g x‖)
  refine ⟨R, V, fun c n => ?_, fun c n => ?_, fun c n x hx => ?_, fun c n => ?_, fun x hx => ?_,
    fun c n n' hn => ?_, fun c x hx => ?_, fun c x ε hε => ?_⟩
  · have h : R c n = ⋂ i, {x | a c n i * ρ x ≤ g x i} ∩ {x | g x i ≤ (a c n i + 1) * ρ x} :=
      Set.ext fun x => by simp [R]
    refine (he.isCompact_preimage (isCompact_closedBall 0 (‖a c n‖ + 1))).of_isClosed_subset ?_
      fun x hx => mem_closedBall_zero_iff.2 <|
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    · rw [h]
      exact isClosed_iInter fun i => (isClosed_le (by fun_prop) (hgi i)).inter
        (isClosed_le (hgi i) (by fun_prop))
    · have h₁ := hx j.succ
      have h₂ := abs_le.1 (norm_le_pi_norm (a c n) j.succ)
      have h₃ : g x j.succ = e x j := rfl
      rw [h₃] at h₁
      exact abs_le.2 ⟨by nlinarith [hρ₀ x, hρ₁ x], by nlinarith [hρ₀ x, hρ₁ x]⟩
  · have h : V c n = {x | 0 < ρ x} ∩ ⋂ i, {x | (a c n i - 1 / 2) * ρ x < g x i} ∩
        {x | g x i < (a c n i + 3 / 2) * ρ x} := Set.ext fun x => by simp [V]
    rw [h]
    exact (isOpen_lt continuous_const hρ).inter (isOpen_iInter_of_finite fun i =>
      (isOpen_lt (by fun_prop) (hgi i)).inter (isOpen_lt (hgi i) (by fun_prop)))
  · have hx₀ : 0 < ρ x := (hρ₀ x).lt_of_ne fun h => by
      have := (hx 0).2
      rw [← h, mul_zero] at this
      exact absurd this (not_le.2 zero_lt_one)
    exact ⟨hx₀, fun i => ⟨lt_of_lt_of_le (by nlinarith) (hx i).1,
      lt_of_le_of_lt (hx i).2 (by nlinarith)⟩⟩
  · exact disjoint_left.2 fun x hx hxF => hx.1.ne' ((hρF x).2 hxF)
  · have hx₀ := hpos x hx
    let m (i : Fin (k + 1)) : ℤ := ⌊g x i / ρ x⌋
    refine ⟨fun i => ⟨(m i % 2).toNat, by omega⟩, fun i => m i / 2, fun i => ?_⟩
    have ha : a (fun i => ⟨(m i % 2).toNat, by omega⟩) (fun i => m i / 2) i = m i := by
      have h : ((m i % 2).toNat : ℤ) = m i % 2 := Int.toNat_of_nonneg (by omega)
      have h' : (2 * (m i / 2) + (m i % 2).toNat : ℤ) = m i := by omega
      simp only [a]
      exact_mod_cast h'
    rw [ha]
    exact ⟨(le_div_iff₀ hx₀).1 (Int.floor_le _), ((div_lt_iff₀ hx₀).1 (Int.lt_floor_add_one _)).le⟩
  · refine disjoint_left.2 fun x hx hx' => hn (funext fun i => ?_)
    have h : ∀ n n' : Fin (k + 1) → ℤ, x ∈ V c n → x ∈ V c n' → n i ≤ n' i := fun n n' h h' => by
      have h₁ := lt_of_mul_lt_mul_right ((h.2 i).1.trans (h'.2 i).2) h.1.le
      simp only [a] at h₁
      have h₂ : (n i : ℝ) < n' i + 1 := by linarith
      exact Int.lt_add_one_iff.1 (by exact_mod_cast h₂)
    exact (h n n' hx hx').antisymm (h n' n hx' hx)
  · have hx₀ := hpos x hx
    refine ⟨{y | ρ x / 2 < ρ y} ∩ {y | ‖g y‖ < ‖g x‖ + 1}, inter_mem ((isOpen_lt continuous_const
      hρ).mem_nhds (half_lt_self hx₀)) (hnear x), (hfin c _ _ (half_pos hx₀)).subset
        fun n ⟨y, hy, hyN, hyB⟩ => ⟨y, hy, hyN, le_of_lt hyB⟩⟩
  · refine ⟨_, hnear x, ?_⟩
    set B := ‖g x‖ + 1
    have hB0 : 0 ≤ B := by positivity
    refine (hfin c (3 * B + 2) (ε / (4 * (1 + B))) (by positivity)).subset ?_
    rintro n ⟨⟨w, hw, hwB⟩, y, hy, z, hz, hyz⟩
    -- the distance from `w` in the cell
    have hdist : ∀ y ∈ V c n, ‖g y - g w‖ ≤ ρ y * (2 * (1 + B)) := fun y hy => by
      have h : ∀ i, |g y i / ρ y - g w i / ρ w| ≤ 2 := fun i => by
        have h₁ := (lt_div_iff₀ hy.1).2 (hy.2 i).1
        have h₂ := (div_lt_iff₀ hy.1).2 (hy.2 i).2
        have h₃ := (lt_div_iff₀ hw.1).2 (hw.2 i).1
        have h₄ := (div_lt_iff₀ hw.1).2 (hw.2 i).2
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have hy₀ := hy.1
      have hw₀ := hw.1
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      have h₀ : |1 / ρ y - 1 / ρ w| ≤ 2 := h 0
      have h₂ : |g w i| ≤ B := (norm_le_pi_norm (g w) i).trans (le_of_lt hwB)
      have h₃ : g y i - g w i = ρ y * ((g y i / ρ y - g w i / ρ w) -
          g w i * (1 / ρ y - 1 / ρ w)) := by
        field_simp
        ring
      rw [Pi.sub_apply, h₃, Real.norm_eq_abs, abs_mul, abs_of_pos hy₀]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hy₀.le
      rw [abs_mul]
      nlinarith [h i, mul_le_mul h₂ h₀ (abs_nonneg _) hB0]
    have hmem : ∀ y ∈ V c n, ε / 2 < dist (e y) (e w) →
        ∃ x ∈ V c n, ε / (4 * (1 + B)) < ρ x ∧ ‖g x‖ ≤ 3 * B + 2 := fun y hy h => by
      refine ⟨y, hy, (div_lt_iff₀ (by positivity)).2 ?_, ?_⟩
      · have h₁ : dist (e y) (e w) ≤ ‖g y - g w‖ := (dist_pi_le_iff (norm_nonneg _)).2 fun j =>
          norm_le_pi_norm (g y - g w) j.succ
        linarith [hdist y hy]
      · have h₁ : ‖g y‖ ≤ ‖g w‖ + ‖g y - g w‖ := by
          simpa using norm_add_le (g w) (g y - g w)
        have h₂ : ‖g w‖ < B := hwB
        nlinarith [hdist y hy, hρ₁ y, hρ₀ y]
    by_cases h : ε / 2 < dist (e y) (e w)
    · exact hmem y hy h
    · refine hmem z hz ?_
      linarith [dist_triangle_right (e y) (e z) (e w)]

/-- **A local property is reached by a controlled isotopy.**  Let the space `X` be a closed part of
a Euclidean space.  If the steps exist off the closed set `F`, a homeomorphism `h` that has the
property near the closed set `A` gets it at all points off `F`, by an isotopy of `X` that rests on
`F` and on `A` and keeps the sets `D i`. -/
theorem HasStepsOff.exists_isotopy {k : ℕ} {e : X → Fin k → ℝ} (he : IsClosedEmbedding e)
    {reg : (X → Y) → X → Prop}
    (hreg : ∀ ⦃f g x⦄, f =ᶠ[𝓝 x] g → reg g x → reg f x) {F A P : Set X} {D : ι → Set X}
    {h : X → Y} (hs : HasStepsOff reg F D h) (hF : IsClosed F) (hA : IsClosed A)
    (hP : IsClosed P) (hAP : A ⊆ interior P) (hPr : ∀ x ∈ P \ F, reg h x) :
    ∃ Φ : SupportedIsotopy X (F ∪ A)ᶜ, Φ.Keeps D ∧ ∀ x ∉ F, reg (h ∘ Φ.slice 1) x := by
  classical
  have := he.isEmbedding.t2Space
  obtain ⟨R, V, hR, hV, hRV, hVF, hcov, hVd, hVf, hVs⟩ := exists_shrinking_cells he hF
  let R' c : Set X := ⋃ n, R c n \ interior P
  let U c n : Set X := V c n \ A
  have hR' : ∀ c n, IsCompact (R c n \ interior P) := fun c n => (hR c n).diff isOpen_interior
  have hRU : ∀ c n, R c n \ interior P ⊆ U c n := fun c n x hx =>
    ⟨hRV c n hx.1, fun h => hx.2 (hAP h)⟩
  have hUd : ∀ c, Pairwise (Disjoint on U c) := fun c n n' hn =>
    (hVd c hn).mono sdiff_subset sdiff_subset
  have hR'F : ∀ c, IsClosed (R' c ∪ F) := fun c => isOpen_compl_iff.1 <|
    isOpen_iff_mem_nhds.2 fun x hx => by
      obtain ⟨hx₁, hx₂⟩ := not_or.1 hx
      obtain ⟨N, hN, hfin⟩ := hVf c x hx₂
      filter_upwards [hN, hF.isOpen_compl.mem_nhds hx₂, hfin.eventually_all.2 fun n _ =>
        (hR' c n).isClosed.isOpen_compl.mem_nhds fun h => hx₁ (mem_iUnion.2 ⟨n, h⟩)]
        with y hyN hyF hy
      rintro (h | h)
      · obtain ⟨n, hn⟩ := mem_iUnion.1 h
        exact hy n ⟨y, hRV c n hn.1, hyN⟩ hn
      · exact hyF h
  -- one colour at a time
  have key : ∀ s : Finset (Fin (k + 1) → Fin 2), ∃ Φ : SupportedIsotopy X (F ∪ A)ᶜ, Φ.Keeps D ∧
      ∀ x ∈ P \ F ∪ ⋃ c ∈ s, R' c, reg (h ∘ Φ.slice 1) x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨.refl, fun _ _ _ => Iff.rfl, fun x hx => hPr x ?_⟩
      simpa using hx
    | insert c s _ ih =>
      obtain ⟨Φ, hΦD, hΦ⟩ := ih
      have hcl : IsClosed (P \ F ∪ (⋃ c ∈ s, R' c) ∪ F) := by
        have : P \ F ∪ (⋃ c ∈ s, R' c) ∪ F = P ∪ F ∪ ⋃ c ∈ s, (R' c ∪ F) := by
          ext x
          simp only [mem_union, Set.mem_sdiff, mem_iUnion, exists_prop]
          by_cases hx : x ∈ F <;> simp [hx]
        rw [this]
        exact (hP.union hF).union (s.finite_toSet.isClosed_biUnion fun c _ => hR'F c)
      have hdis : Disjoint (P \ F ∪ ⋃ c ∈ s, R' c) F := disjoint_left.2 fun x hx hxF => by
        rcases hx with hx | hx
        · exact hx.2 hxF
        · simp only [mem_iUnion, R'] at hx
          obtain ⟨c', _, n, hn⟩ := hx
          exact disjoint_left.1 (hVF c' n) (hRV c' n hn.1) hxF
      choose C Θ hC hCU hΘD hΘ using fun n => hs
        (supportedIsotopyMono Φ (compl_subset_compl.2 subset_union_left))
        _ (R c n \ interior P) (U c n) hΦD hcl hdis hΦ (hR' c n) ((hV c n).sdiff hA)
        (hRU c n) ((hVF c n).mono_left sdiff_subset)
      obtain ⟨Ψ, hΨ⟩ := exists_supportedIsotopy_shrinking he.isInducing
        (fun n => (hC n).isClosed) hCU (fun n => (hV c n).sdiff hA) (hUd c) (fun x ε hε =>
          (hVs c x ε hε).imp fun N hN => ⟨hN.1, hN.2.subset fun n ⟨⟨w, hw, hwN⟩, y, hy, z, hz, h⟩ =>
            ⟨⟨w, hw.1, hwN⟩, y, hy.1, z, hz.1, h⟩⟩) Θ
      have hΨ' : ∀ t x, (∀ n, x ∉ C n) → Ψ.slice t x = x := fun t x hx => by
        by_cases h : ∃ n, x ∈ U c n
        · obtain ⟨n, hn⟩ := h
          exact (hΨ t n hn).trans ((Θ n).slice_of_notMem t (hx n))
        · exact Ψ.slice_of_notMem t fun h' => h (mem_iUnion.1 h')
      let Ψ' := supportedIsotopyMono Ψ (P := (F ∪ A)ᶜ) <|
        iUnion_subset fun n x hx h => h.elim (disjoint_left.1 (hVF c n) hx.1) hx.2
      have hs' : ∀ t x, (Ψ'.trans Φ).slice t x = Φ.slice t (Ψ.slice t x) := fun t x =>
        Ψ'.trans_slice Φ t x
      refine ⟨Ψ'.trans Φ, fun t i x => ?_, fun x hx => ?_⟩
      · rw [hs', hΦD]
        by_cases h : ∃ n, x ∈ U c n
        · obtain ⟨n, hn⟩ := h
          rw [hΨ t n hn]
          exact hΘD n t i x
        · rw [Ψ.slice_of_notMem t fun h' => h (mem_iUnion.1 h')]
      · by_cases h : ∃ n, x ∈ U c n
        · obtain ⟨n, hn⟩ := h
          refine hreg ?_ (hΘ n x ?_)
          · filter_upwards [((hV c n).sdiff hA).mem_nhds hn] with y hy
            exact congrArg _ ((hs' 1 y).trans (congrArg _ (hΨ 1 n hy)))
          · rw [Finset.set_biUnion_insert, union_comm (R' c), ← union_assoc] at hx
            refine hx.imp id fun hx => ?_
            obtain ⟨n', hn'⟩ := mem_iUnion.1 hx
            by_contra hne
            exact disjoint_left.1 (hUd c fun h : n' = n => hne (h ▸ hn')) (hRU c n' hn') hn
        · have hxP : x ∈ P \ F ∪ ⋃ c ∈ s, R' c := by
            rw [Finset.set_biUnion_insert, union_comm (R' c), ← union_assoc] at hx
            exact hx.resolve_right fun hx => h ((mem_iUnion.1 hx).imp fun n hn => hRU c n hn)
          obtain ⟨N, hN, hfin⟩ := hVf c x (disjoint_left.1 hdis hxP)
          refine hreg ?_ (hΦ x hxP)
          filter_upwards [hN, hfin.eventually_all.2 fun n _ =>
            (hC n).isClosed.isOpen_compl.mem_nhds fun hx => h ⟨n, hCU n hx⟩] with y hyN hy
          refine congrArg _ ((hs' 1 y).trans (congrArg _ (hΨ' 1 y fun n hn => ?_)))
          exact hy n ⟨y, (hCU n hn).1, hyN⟩ hn
  obtain ⟨Φ, hΦD, hΦ⟩ := key Finset.univ
  refine ⟨Φ, hΦD, fun x hx => hΦ x ?_⟩
  by_cases hxP : x ∈ P
  · exact .inl ⟨hxP, hx⟩
  · obtain ⟨c, n, hn⟩ := hcov x hx
    exact .inr (mem_iUnion₂.2 ⟨c, Finset.mem_univ c, mem_iUnion.2
      ⟨n, hn, fun h => hxP (interior_subset h)⟩⟩)

end DecompositionSpace
