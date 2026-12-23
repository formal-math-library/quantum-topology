/-
Part of a subset in normal position: the rest is in normal position, and the corner numbers of
the part are at most those of the whole.
-/
import Canon.Lemmas.Surface.NormalCurve.CurveSystem
import Canon.Lemmas.Surface.NormalCurve.SubSystem
import Canon.Lemmas.Surface.NormalRealisation.CornerNumbers

/-!
# A normal curve inside a normal curve

Let `C₀ ⊆ C` be two subsets of a triangulated surface in normal position
(`Surface.IdealTriangulation.IsNormalCurve`).  Each of the closed curves which sweep out `C₀` is
one of the closed curves which sweep out `C`: it lies in one of them since it is connected, and a
simple closed curve inside a simple closed curve is the whole curve.  So the rest `C \ C₀` is in
normal position too, the edge numbers of `C` are the sums of those of `C₀` and of the rest, and
the corner numbers of `C₀` are at most those of `C`.

## Main results

* `Surface.range_subset_of_range_subset_of_periodic`: a closed curve without double points inside
  another one sweeps out the same subset.
* `Surface.IsCurveSystem.exists_range_eq_of_subset`: every curve of a curve system which lies in
  the subset swept out by another curve system sweeps out the same subset as one of its curves.
* `Surface.IdealTriangulation.IsNormalCurve.diff`: the rest of a subset in normal position,
  after a part in normal position is taken away, is in normal position, with the differences of
  the edge numbers.
* `Surface.IdealTriangulation.IsNormalCurve.cornerNumbers_le_of_subset`: the corner numbers of
  the part are at most those of the whole.
-/

open scoped Manifold ContDiff
open Set Topology

namespace Surface

/-- **A simple closed curve inside a simple closed curve is the whole curve.**  Let `γ` and `γ'`
be continuous closed curves of period `1` in a Hausdorff space, each of which takes the same
value only at parameters that differ by an integer.  If `γ'` runs inside the subset swept out by
`γ`, then it sweeps out all of it. -/
theorem range_subset_of_range_subset_of_periodic {X : Type*} [TopologicalSpace X] [T2Space X]
    {γ γ' : ℝ → X} (hγ : Continuous γ) (hγ' : Continuous γ') (hper : Function.Periodic γ 1)
    (hper' : Function.Periodic γ' 1) (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k)
    (hinj' : ∀ s s', γ' s = γ' s' → ∃ k : ℤ, s' = s + k) (hsub : range γ' ⊆ range γ) :
    range γ ⊆ range γ' := by
  have hclosed' : IsClosed (range γ') := by
    rw [← hper'.image_Icc one_pos 0]
    exact (isCompact_Icc.image hγ').isClosed
  -- the set of the parameters of `γ` at which it lies on `γ'` is closed, open and not empty
  set W : Set ℝ := γ ⁻¹' range γ' with hW
  have hWclosed : IsClosed W := hclosed'.preimage hγ
  have hWne : W.Nonempty := by
    obtain ⟨t, ht⟩ := hsub (mem_range_self (0 : ℝ))
    exact ⟨t, 0, ht.symm⟩
  have hWopen : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro t₀ ⟨s₀, hs₀⟩
    -- near `s₀` the curve `γ'` stays away from the part of `γ` far from `t₀`
    set K : Set X := γ '' Icc (t₀ + 1 / 4) (t₀ + 3 / 4) with hK
    have hKclosed : IsClosed K := (isCompact_Icc.image hγ).isClosed
    have hKt₀ : γ t₀ ∉ K := by
      rintro ⟨t, ht, hte⟩
      obtain ⟨k, hk⟩ := hinj t t₀ hte
      have h1 : (k : ℝ) < 0 := by linarith [ht.1]
      have h2 : (-1 : ℝ) < k := by linarith [ht.2]
      have h3 : k < 0 := by exact_mod_cast h1
      have h4 : -1 < k := by exact_mod_cast h2
      omega
    have hnhds : γ' ⁻¹' Kᶜ ∈ 𝓝 s₀ :=
      hγ'.continuousAt.preimage_mem_nhds
        (hKclosed.isOpen_compl.mem_nhds (by rw [hs₀]; exact hKt₀))
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hnhds
    set ρ : ℝ := min η (1 / 4) / 2 with hρ
    have hρpos : 0 < ρ := by positivity
    have hρη : ρ < η := by
      have := min_le_left η (1 / 4 : ℝ)
      rw [hρ]
      linarith [lt_min hη (by norm_num : (0 : ℝ) < 1 / 4)]
    have hρ4 : ρ ≤ 1 / 8 := by
      have := min_le_right η (1 / 4 : ℝ)
      rw [hρ]
      linarith
    -- so it is `γ ∘ u` there, for a function `u` with values near `t₀`
    have hex : ∀ s ∈ Icc (s₀ - ρ) (s₀ + ρ),
        ∃ t ∈ Icc (t₀ - 1 / 4) (t₀ + 1 / 4), γ t = γ' s := by
      intro s hs
      have hsK : γ' s ∉ K := by
        have : s ∈ Metric.ball s₀ η := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hs.1, hs.2]
        exact hball this
      obtain ⟨t', ht'⟩ := hsub (mem_range_self s)
      obtain ⟨t, ht, hts⟩ := hper.exists_mem_Ico one_pos t' (t₀ - 1 / 4)
      rw [ht'] at hts
      refine ⟨t, ⟨ht.1, ?_⟩, hts.symm⟩
      by_contra hcon
      rw [not_le] at hcon
      exact hsK ⟨t, ⟨hcon.le, by linarith [ht.2]⟩, hts.symm⟩
    choose! u hu using hex
    have hinjI : ∀ t ∈ Icc (t₀ - 1 / 4) (t₀ + 1 / 4), ∀ t' ∈ Icc (t₀ - 1 / 4) (t₀ + 1 / 4),
        γ t = γ t' → t = t' := by
      intro t ht t' ht' h
      obtain ⟨k, hk⟩ := hinj t t' h
      have h1 : (k : ℝ) < 1 := by linarith [ht.1, ht'.2]
      have h2 : (-1 : ℝ) < k := by linarith [ht.2, ht'.1]
      have h3 : k < 1 := by exact_mod_cast h1
      have h4 : -1 < k := by exact_mod_cast h2
      have h5 : k = 0 := by omega
      rw [hk, h5]
      simp
    have hs₀mem : s₀ ∈ Icc (s₀ - ρ) (s₀ + ρ) := ⟨by linarith, by linarith⟩
    have hus₀ : u s₀ = t₀ :=
      hinjI _ (hu s₀ hs₀mem).1 _ ⟨by linarith, by linarith⟩ ((hu s₀ hs₀mem).2.trans hs₀)
    -- the function `u` is injective and continuous
    have huinj : InjOn u (Icc (s₀ - ρ) (s₀ + ρ)) := by
      intro s hs s' hs' h
      have h1 : γ' s = γ' s' := by rw [← (hu s hs).2, ← (hu s' hs').2, h]
      obtain ⟨k, hk⟩ := hinj' s s' h1
      have h1 : (k : ℝ) < 1 := by linarith [hs.1, hs'.2]
      have h2 : (-1 : ℝ) < k := by linarith [hs.2, hs'.1]
      have h3 : k < 1 := by exact_mod_cast h1
      have h4 : -1 < k := by exact_mod_cast h2
      have h5 : k = 0 := by omega
      rw [hk, h5]
      simp
    have hucont : ContinuousOn u (Icc (s₀ - ρ) (s₀ + ρ)) := by
      have hemb : IsEmbedding fun t : Icc (t₀ - 1 / 4) (t₀ + 1 / 4) => γ t :=
        (Continuous.isClosedEmbedding (hγ.comp continuous_subtype_val)
          (fun a b h => Subtype.ext (hinjI _ a.2 _ b.2 h))).isEmbedding
      rw [continuousOn_iff_continuous_domRestrict]
      have h2 : Continuous fun s : Icc (s₀ - ρ) (s₀ + ρ) =>
          (⟨u s, (hu s s.2).1⟩ : Icc (t₀ - 1 / 4) (t₀ + 1 / 4)) := by
        rw [hemb.continuous_iff]
        have : ((fun t : Icc (t₀ - 1 / 4) (t₀ + 1 / 4) => γ t) ∘
            fun s : Icc (s₀ - ρ) (s₀ + ρ) =>
              (⟨u s, (hu s s.2).1⟩ : Icc (t₀ - 1 / 4) (t₀ + 1 / 4))) =
            fun s : Icc (s₀ - ρ) (s₀ + ρ) => γ' s := by
          funext s
          exact (hu s s.2).2
        rw [this]
        exact hγ'.comp continuous_subtype_val
      exact continuous_subtype_val.comp h2
    -- hence strictly monotone, and its values fill a neighbourhood of `t₀`
    have hle : s₀ - ρ ≤ s₀ + ρ := by linarith
    have ha : s₀ - ρ ∈ Icc (s₀ - ρ) (s₀ + ρ) := ⟨le_rfl, hle⟩
    have hb : s₀ + ρ ∈ Icc (s₀ - ρ) (s₀ + ρ) := ⟨hle, le_rfl⟩
    have himage : ∀ t ∈ uIcc (u (s₀ - ρ)) (u (s₀ + ρ)), t ∈ W := by
      intro t ht
      have h1 := intermediate_value_uIcc (a := s₀ - ρ) (b := s₀ + ρ) (f := u)
        (by rw [uIcc_of_le hle]; exact hucont) ht
      rw [uIcc_of_le hle] at h1
      obtain ⟨s, hs, rfl⟩ := h1
      exact ⟨s, ((hu s hs).2).symm⟩
    have hmem : t₀ ∈ Ioo (min (u (s₀ - ρ)) (u (s₀ + ρ))) (max (u (s₀ - ρ)) (u (s₀ + ρ))) := by
      rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hle hucont huinj with hmono | hanti
      · have h1 := hmono ha hs₀mem (by linarith)
        have h2 := hmono hs₀mem hb (by linarith)
        rw [hus₀] at h1 h2
        exact ⟨(min_le_left _ _).trans_lt h1, h2.trans_le (le_max_right _ _)⟩
      · have h1 := hanti ha hs₀mem (by linarith)
        have h2 := hanti hs₀mem hb (by linarith)
        rw [hus₀] at h1 h2
        exact ⟨(min_le_right _ _).trans_lt h2, h1.trans_le (le_max_left _ _)⟩
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hmem) fun t ht =>
      himage t (Ioo_subset_Icc_self ht)
  have huniv : W = univ := IsClopen.eq_univ ⟨hWclosed, hWopen⟩ hWne
  rintro _ ⟨t, rfl⟩
  have : t ∈ W := by
    rw [huniv]
    exact mem_univ t
  exact this

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {F E : Type*}

/-- The subset swept out by a curve of a curve system is closed. -/
theorem IsCurveSystem.isClosed_range {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ)
    (j : Fin n) : IsClosed (range (γ j)) := by
  rw [← (hγ.periodic j).image_Icc one_pos 0]
  exact (isCompact_Icc.image (hγ.contMDiff j).continuous).isClosed

/-- **The curves of a part are curves of the whole.**  If the subset swept out by a curve
system `γ₀` lies in the subset swept out by a curve system `γ`, then every curve of `γ₀` sweeps
out the same subset as one of the curves of `γ`. -/
theorem IsCurveSystem.exists_range_eq_of_subset {n n₀ : ℕ} {γ : Fin n → ℝ → S}
    {γ₀ : Fin n₀ → ℝ → S} (hγ : IsCurveSystem γ) (hγ₀ : IsCurveSystem γ₀)
    (hsub : (⋃ i, range (γ₀ i)) ⊆ ⋃ j, range (γ j)) (i : Fin n₀) :
    ∃ j, range (γ₀ i) = range (γ j) := by
  have hcont₀ : Continuous (γ₀ i) := (hγ₀.contMDiff i).continuous
  obtain ⟨j, t₁, ht₁⟩ := mem_iUnion.1 (hsub (mem_iUnion.2 ⟨i, mem_range_self (0 : ℝ)⟩))
  -- the curve `γ₀ i` is connected, so it stays in the curve `γ j` which it meets
  have hin : range (γ₀ i) ⊆ range (γ j) := by
    set B : Set ℝ := γ₀ i ⁻¹' range (γ j) with hB
    have hBclosed : IsClosed B := (hγ.isClosed_range j).preimage hcont₀
    have hBopen : IsOpen B := by
      have hcompl : Bᶜ = γ₀ i ⁻¹' ⋃ j' ∈ ({j}ᶜ : Set (Fin n)), range (γ j') := by
        ext s
        simp only [hB, mem_compl_iff, mem_preimage, mem_iUnion, mem_singleton_iff, exists_prop]
        constructor
        · intro hs
          obtain ⟨j', hj'⟩ := mem_iUnion.1 (hsub (mem_iUnion.2 ⟨i, mem_range_self s⟩))
          exact ⟨j', fun h => hs (h ▸ hj'), hj'⟩
        · rintro ⟨j', hne, t, ht⟩ ⟨t', ht'⟩
          exact hne (hγ.eq_imp j' j t t' (ht.trans ht'.symm)).1
      rw [← isClosed_compl_iff, hcompl]
      exact ((toFinite _).isClosed_biUnion fun j' _ => hγ.isClosed_range j').preimage hcont₀
    have huniv : B = univ := IsClopen.eq_univ ⟨hBclosed, hBopen⟩ ⟨0, t₁, ht₁⟩
    rintro _ ⟨s, rfl⟩
    have : s ∈ B := by
      rw [huniv]
      exact mem_univ s
    exact this
  exact ⟨j, Subset.antisymm hin (range_subset_of_range_subset_of_periodic
    (hγ.contMDiff j).continuous hcont₀ (hγ.periodic j) (hγ₀.periodic i)
    (fun t t' h => (hγ.eq_imp j j t t' h).2) (fun s s' h => (hγ₀.eq_imp i i s s' h).2) hin)⟩

/-- If the subset swept out by a curve system `γ₀` lies in the subset swept out by a curve
system `γ`, then every curve of `γ` which meets the first subset lies in it. -/
theorem IsCurveSystem.range_subset_of_mem {n n₀ : ℕ} {γ : Fin n → ℝ → S}
    {γ₀ : Fin n₀ → ℝ → S} (hγ : IsCurveSystem γ) (hγ₀ : IsCurveSystem γ₀)
    (hsub : (⋃ i, range (γ₀ i)) ⊆ ⋃ j, range (γ j)) {j : Fin n} {t : ℝ}
    (ht : γ j t ∈ ⋃ i, range (γ₀ i)) : range (γ j) ⊆ ⋃ i, range (γ₀ i) := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 ht
  obtain ⟨j', hj'⟩ := hγ.exists_range_eq_of_subset hγ₀ hsub i
  rw [hj'] at hi
  obtain ⟨t', ht'⟩ := hi
  obtain rfl : j' = j := (hγ.eq_imp j' j t' t ht').1
  rw [← hj']
  exact subset_iUnion (fun i => range (γ₀ i)) i

namespace IdealTriangulation

variable {lam : IdealTriangulation S F E}

/-- **The rest of a normal curve.**  Let `C₀ ⊆ C` be subsets in normal position for the ideal
triangulation `lam`, with the edge numbers `k₀` and `k`.  Then the rest `C \ C₀` is in normal
position, with the edge numbers `k - k₀`. -/
theorem IsNormalCurve.diff {C C₀ : Set S} {k k₀ : E → ℤ} (hC : lam.IsNormalCurve C k)
    (hC₀ : lam.IsNormalCurve C₀ k₀) (hsub : C₀ ⊆ C) : lam.IsNormalCurve (C \ C₀) (k - k₀) := by
  obtain ⟨n, γ, hγ, rfl, hk⟩ := hC
  obtain ⟨n₀, γ₀, hγ₀, rfl, hk₀⟩ := hC₀
  obtain ⟨m, ι, hι, hrange⟩ :=
    exists_injective_range_eq fun j : Fin n => ¬ range (γ j) ⊆ ⋃ i, range (γ₀ i)
  have hD : ((⋃ j, range (γ j)) \ ⋃ i, range (γ₀ i)) = ⋃ a, range (γ (ι a)) := by
    ext p
    simp only [mem_sdiff, mem_iUnion]
    constructor
    · rintro ⟨⟨j, hj⟩, hp⟩
      have hj' : j ∈ range ι := by
        rw [hrange]
        exact fun hcon => hp (mem_iUnion.1 (hcon hj))
      obtain ⟨a, rfl⟩ := hj'
      exact ⟨a, hj⟩
    · rintro ⟨a, t, rfl⟩
      refine ⟨⟨ι a, mem_range_self t⟩, fun hcon => ?_⟩
      have ha : ι a ∈ {j | ¬ range (γ j) ⊆ ⋃ i, range (γ₀ i)} := hrange ▸ mem_range_self a
      exact ha (hγ.toIsCurveSystem.range_subset_of_mem hγ₀.toIsCurveSystem hsub
        (mem_iUnion.2 hcon))
  refine ⟨m, fun a => γ (ι a), hγ.comp_injective hι, hD, fun e => ?_⟩
  have hfin : ((⋃ j, range (γ j)) ∩ lam.edgeSet e).Finite :=
    (finite_iUnion_range_inter_iUnion_edgeSet hγ.toIsCurveSystem hγ.isEdgeTransverse).subset
      (inter_subset_inter_right _ (subset_iUnion _ e))
  have h1 : ((⋃ j, range (γ j)) \ ⋃ i, range (γ₀ i)) ∩ lam.edgeSet e =
      ((⋃ j, range (γ j)) ∩ lam.edgeSet e) \ ((⋃ i, range (γ₀ i)) ∩ lam.edgeSet e) := by
    ext p
    simp only [mem_inter_iff, mem_sdiff]
    tauto
  have h2 := ncard_sdiff_add_ncard_of_subset (inter_subset_inter_left (lam.edgeSet e) hsub) hfin
  rw [Pi.sub_apply, hk, hk₀, h1, ← h2]
  push_cast
  ring

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- **The corner numbers of a part are at most those of the whole.**  Let `C₀ ⊆ C` be subsets
in normal position for a smooth ideal triangulation, with edge numbers `k₀` and `k` that come
from the corner numbers `x₀` and `x`: the edge carrying the side `j` of the face `f` has the
number `x f j + x f (j + 1)`.  Then `x₀ f j ≤ x f j` for every corner. -/
theorem IsNormalCurve.cornerNumbers_le_of_subset {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {C C₀ : Set S} {k k₀ : E → ℤ} {x x₀ : F → Fin 3 → ℕ}
    (hC : lam.IsNormalCurve C k) (hx : ∀ f j, k (lam.side f j) = x f j + x f (j + 1))
    (hC₀ : lam.IsNormalCurve C₀ k₀) (hx₀ : ∀ f j, k₀ (lam.side f j) = x₀ f j + x₀ f (j + 1))
    (hsub : C₀ ⊆ C) (f : F) (j : Fin 3) : x₀ f j ≤ x f j := by
  obtain ⟨x₁, hx₁⟩ := (hC.diff hC₀ hsub).exists_cornerNumbers h
  have e1 : j + 1 + 1 = j + 2 := by fin_cases j <;> rfl
  have e2 : j + 2 + 1 = j := by fin_cases j <;> rfl
  have a0 := hx f j
  have a1 := hx f (j + 1)
  have a2 := hx f (j + 2)
  have b0 := hx₀ f j
  have b1 := hx₀ f (j + 1)
  have b2 := hx₀ f (j + 2)
  have c0 := hx₁ f j
  have c1 := hx₁ f (j + 1)
  have c2 := hx₁ f (j + 2)
  rw [e1] at a1 b1 c1
  rw [e2] at a2 b2 c2
  simp only [Pi.sub_apply] at c0 c1 c2
  omega

end IdealTriangulation

end Surface
