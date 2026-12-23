/-
Motions of a space that fix the complement of a compact set.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homotopy.Basic

/-!
# Motions inside a compact set

A map of a space to itself is a move in a subset `K` when it is the end of a motion through
bijective maps, starting at the identity, that fixes all points outside the interior of `K`.  In a
normed space the points can be pushed along a line by an amount that does not decrease too fast;
and a move in a compact set is carried along an embedding of this set in another space.

## Main definitions and results

* `SharedLemmasB.SkeinPictures.IsMoveIn`: moves in a subset.
* `SharedLemmasB.SkeinPictures.IsMoveIn.comp`, `SharedLemmasB.SkeinPictures.IsMoveIn.conj`
* `SharedLemmasB.SkeinPictures.IsMoveIn.exists_double`: a move completed by its mirror image.
* `SharedLemmasB.SkeinPictures.isMoveIn_push`: pushing points along a line.
* `SharedLemmasB.SkeinPictures.IsMoveIn.exists_extend`: the move carried to another space.
-/

open Set Topology unitInterval

namespace SharedLemmasB.SkeinPictures

variable {X : Type*} [TopologicalSpace X] {K : Set X} {f g : X → X}

/-- The map `f` is the end of a motion through bijective maps that starts at the identity and fixes
the points outside the interior of `K`. -/
def IsMoveIn (K : Set X) (f : X → X) : Prop :=
  ∃ F : I × X → X, Continuous F ∧ (∀ t, Function.Bijective fun p => F (t, p)) ∧
    (∀ t, ∀ p ∉ interior K, F (t, p) = p) ∧ (∀ p, F (0, p) = p) ∧ ∀ p, F (1, p) = f p

/-- A move is bijective. -/
theorem IsMoveIn.bijective (h : IsMoveIn K f) : Function.Bijective f := by
  obtain ⟨F, -, hb, -, -, h1⟩ := h
  rw [← funext h1]
  exact hb 1

/-- A move fixes the points outside the interior. -/
theorem IsMoveIn.apply_of_notMem (h : IsMoveIn K f) {p : X} (hp : p ∉ interior K) : f p = p := by
  obtain ⟨F, -, -, hF, -, h1⟩ := h
  rw [← h1, hF _ _ hp]

/-- A move preserves the subset. -/
theorem IsMoveIn.mem_iff (h : IsMoveIn K f) {p : X} : f p ∈ K ↔ p ∈ K := by
  by_cases hp : p ∈ interior K
  · refine iff_of_true ?_ (interior_subset hp)
    by_contra hn
    rw [h.bijective.1 (h.apply_of_notMem fun h => hn (interior_subset h))] at hn
    exact hn (interior_subset hp)
  · rw [h.apply_of_notMem hp]

/-- Moves can be composed. -/
theorem IsMoveIn.comp (hf : IsMoveIn K f) (hg : IsMoveIn K g) : IsMoveIn K (f ∘ g) := by
  obtain ⟨F, hFc, hFb, hFK, hF0, hF1⟩ := hf
  obtain ⟨G, hGc, hGb, hGK, hG0, hG1⟩ := hg
  refine ⟨fun q => F (q.1, G q), by fun_prop, fun t => (hFb t).comp (hGb t), fun t p hp => ?_,
    fun p => ?_, fun p => ?_⟩
  · simp only [hGK t p hp, hFK t p hp]
  · simp only [hG0, hF0]
  · simp only [hG1, hF1, Function.comp_apply]

/-- A homeomorphism that preserves the subset carries moves to moves. -/
theorem IsMoveIn.conj (hf : IsMoveIn K f) (e : X ≃ₜ X) (he : e ⁻¹' K = K) :
    IsMoveIn K fun p => e.symm (f (e p)) := by
  obtain ⟨F, hFc, hFb, hFK, hF0, hF1⟩ := hf
  have hi : ∀ p, e p ∈ interior K ↔ p ∈ interior K := fun p => by
    rw [← mem_preimage, e.preimage_interior, he]
  refine ⟨fun q => e.symm (F (q.1, e q.2)), by fun_prop, fun t =>
    e.symm.bijective.comp ((hFb t).comp e.bijective), fun t p hp => ?_, fun p => ?_, fun p => ?_⟩
  · simp only [hFK t (e p) fun h => hp ((hi p).1 h), e.symm_apply_apply]
  · simp only [hF0, e.symm_apply_apply]
  · simp only [hF1]

/-- **Doubling a move**: a move that fixes the points on one side of an involution `e` is completed
by its mirror image to a move that commutes with `e`. -/
theorem IsMoveIn.exists_double (hf : IsMoveIn K f) {e : X ≃ₜ X} (he : ∀ p, e (e p) = p)
    (heK : e ⁻¹' K = K) {c : X → ℝ} (hc : ∀ p, c (e p) = -c p) (h0 : ∀ p, c p ≤ 0 → f p = p) :
    ∃ g, IsMoveIn K g ∧ (∀ p, 0 ≤ c p → g p = f p) ∧ ∀ p, g (e p) = e (g p) := by
  have hs : ∀ p, e.symm p = e p := fun p => e.symm_apply_eq.2 (he p).symm
  have hpos : ∀ p, 0 ≤ c p → e.symm (f (e (f p))) = f p := fun p hp => by
    have h : 0 ≤ c (f p) := by
      by_contra! h
      rw [hf.bijective.1 (h0 _ h.le)] at h
      exact h.not_ge hp
    rw [h0 _ (by rw [hc]; linarith), e.symm_apply_apply]
  have hneg : ∀ p, c p ≤ 0 → e.symm (f (e (f p))) = e (f (e p)) := fun p hp => by
    rw [h0 p hp, hs]
  refine ⟨_, (hf.conj e heK).comp hf, hpos, fun p => ?_⟩
  simp only [Function.comp_apply]
  rcases le_total 0 (c p) with h | h
  · rw [hpos p h, hneg _ (by rw [hc]; linarith), he]
  · rw [hneg p h, hpos _ (by rw [hc]; linarith), he]

omit [TopologicalSpace X] in
/-- A map that commutes with an involution takes one invariant set to another one when it does so
on one side of the involution. -/
theorem image_eq_of_comm {e : X → X} (he : ∀ p, e (e p) = p) (hg : ∀ p, g (e p) = e (g p))
    {S T C : Set X} (hS : ∀ p ∈ S, e p ∈ S) (hT : ∀ p ∈ T, e p ∈ T) (hC : ∀ p, p ∈ C ∨ e p ∈ C)
    (h : g '' (S ∩ C) = T ∩ C) : g '' S = T := by
  refine Subset.antisymm (image_subset_iff.2 fun p hp => ?_) fun y hy => ?_
  · rcases hC p with h1 | h1
    · exact (h.le (mem_image_of_mem g ⟨hp, h1⟩)).1
    · have h2 := hT _ (h.le (mem_image_of_mem g ⟨hS p hp, h1⟩)).1
      rwa [hg, he] at h2
  · rcases hC y with h1 | h1
    · obtain ⟨p, hp, rfl⟩ := h.ge ⟨hy, h1⟩
      exact ⟨p, hp.1, rfl⟩
    · obtain ⟨p, hp, h2⟩ := h.ge ⟨hT y hy, h1⟩
      exact ⟨e p, hS p hp.1, by rw [hg, h2, he]⟩

omit [TopologicalSpace X] in
/-- What a map does to a subset, when the map commutes with an involution and is known on one side
of it. -/
theorem mem_iff_of_comm {e : X → X} (he : ∀ p, e (e p) = p) {c : X → ℝ} (hc : ∀ p, c (e p) = -c p)
    (h0 : ∀ p, 0 ≤ c p → g p = f p) (hg : ∀ p, g (e p) = e (g p)) {S T U : Set X}
    (h1 : ∀ p ∈ S, 0 ≤ c p → (f p ∈ T ↔ p ∈ U))
    (h2 : ∀ p, e p ∈ S → 0 ≤ c p → (e (f p) ∈ T ↔ e p ∈ U)) {p : X} (hp : p ∈ S) :
    g p ∈ T ↔ p ∈ U := by
  rcases le_total 0 (c p) with h | h
  · rw [h0 p h, h1 p hp h]
  · have h' : 0 ≤ c (e p) := by rwa [hc, neg_nonneg]
    have h3 := h2 (e p) (by rwa [he]) h'
    rwa [← h0 _ h', ← hg, he] at h3

/-- **Pushing points along a line**: if the amount `a` is continuous, vanishes outside the interior
of a compact set and decreases along the direction `d` with speed less than `1`, then adding
`a p • d` to every point `p` is a move. -/
theorem isMoveIn_push {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V}
    (hK : IsCompact K) {a : V → ℝ} (ha : Continuous a) {d : V} (h0 : ∀ p ∉ interior K, a p = 0)
    (hd : ∀ p t, 0 < t → a p - t < a (p + t • d)) : IsMoveIn K fun p => p + a p • d := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ p, |a p| ≤ C := by
    obtain ⟨C, hC⟩ := (hK.image ha.abs).bddAbove
    refine ⟨max C 0, fun p => ?_⟩
    by_cases hp : p ∈ K
    · exact (hC (mem_image_of_mem _ hp)).trans (le_max_left _ _)
    · rw [h0 p fun h => hp (interior_subset h), abs_zero]
      exact le_max_right _ _
  have hlt : ∀ (t : I) (p : V) (r : ℝ), 0 < r → (t : ℝ) * a p - r < t * a (p + r • d) ∨
      (t : ℝ) = 0 := fun t p r hr => by
    rcases t.2.1.eq_or_lt with h | h
    · exact .inr h.symm
    · have := mul_lt_mul_of_pos_left (hd p r hr) h
      have := mul_le_mul_of_nonneg_right t.2.2 hr.le
      exact .inl (by linarith)
  have key : ∀ (t : I) (p q : V), p + ((t : ℝ) * a p) • d = q + ((t : ℝ) * a q) • d →
      (t : ℝ) * a q ≤ t * a p := fun t p q h => by
    by_contra hlt'
    push Not at hlt'
    have hq : p = q + ((t : ℝ) * a q - t * a p) • d := by
      rw [sub_smul, ← add_sub_assoc, ← h, add_sub_cancel_right]
    rcases hlt t q _ (sub_pos.2 hlt') with h' | h'
    · rw [← hq] at h'
      linarith
    · rw [h', zero_mul, zero_mul] at hlt'
      exact hlt'.false
  refine ⟨fun q => q.2 + ((q.1 : ℝ) * a q.2) • d, by fun_prop, fun t => ⟨fun p q h => ?_,
    fun y => ?_⟩, fun t p hp => ?_, fun p => ?_, fun p => ?_⟩
  · have e := le_antisymm (key t q p h.symm) (key t p q h)
    simp only [e] at h
    exact add_right_cancel h
  · have hc : Continuous fun r : ℝ => r - t * a (y - r • d) := by fun_prop
    have hb : ∀ p, |(t : ℝ) * a p| ≤ C := fun p => by
      rw [abs_mul, abs_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans (hC p)
    have h1 := hb (y - (-C) • d)
    have h2 := hb (y - C • d)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans h1
    obtain ⟨r, -, hr⟩ := intermediate_value_Icc (neg_le_self hC0) hc.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h2).2]⟩)
    refine ⟨y - r • d, ?_⟩
    simp only at hr ⊢
    rw [← sub_eq_zero.1 hr, sub_add_cancel]
  · simp only [h0 p hp, mul_zero, zero_smul, add_zero]
  · simp
  · simp

/-- **A move is carried along an embedding**: let a map to a Hausdorff space be continuous, and
injective on the compact set `K`, with an open image of the interior of `K`.  Then a move in `K`
is carried to a homeomorphism that is isotopic to the identity and fixes the points outside the
image of `K`. -/
theorem IsMoveIn.exists_extend {M : Type*} [TopologicalSpace M] [T2Space M] (hf : IsMoveIn K f)
    (hK : IsCompact K) {φ : X → M} (hφ : ContinuousOn φ K) (hinj : InjOn φ K)
    (hopen : IsOpen (φ '' interior K)) :
    ∃ h : C(M, M), (ContinuousMap.id M).HomotopicWith h (fun k => ∃ e : M ≃ₜ M, ⇑e = ⇑k) ∧
      (∀ x ∉ φ '' K, h x = x) ∧ ∀ p ∈ K, h (φ p) = φ (f p) := by
  classical
  obtain ⟨F, hFc, hFb, hFK, hF0, hF1⟩ := hf
  have hKK : ∀ t, ∀ p ∈ K, F (t, p) ∈ K := fun t p hp => by
    by_cases hi : p ∈ interior K
    · by_contra hn
      have h1 := hFK t (F (t, p)) fun h => hn (interior_subset h)
      exact hn (((hFb t).1 h1).symm ▸ hp)
    · exact (hFK t p hi).symm ▸ hp
  obtain ⟨G, hG⟩ : ∃ G : I × M → M, ∀ t x, (∀ p ∈ K, φ p = x → G (t, x) = φ (F (t, p))) ∧
      (x ∉ φ '' K → G (t, x) = x) := by
    refine ⟨fun q => if h : ∃ p ∈ K, φ p = q.2 then φ (F (q.1, h.choose)) else q.2, fun t x =>
      ⟨fun p hp hx => ?_, fun hx => dif_neg hx⟩⟩
    have h : ∃ p ∈ K, φ p = x := ⟨p, hp, hx⟩
    refine (dif_pos h).trans ?_
    rw [hinj h.choose_spec.1 hp (h.choose_spec.2.trans hx.symm)]
  have hGi : ∀ t, ∀ x ∉ φ '' interior K, G (t, x) = x := fun t x hx => by
    by_cases h : x ∈ φ '' K
    · obtain ⟨p, hp, rfl⟩ := h
      rw [(hG t _).1 p hp rfl, hFK t p fun h => hx (mem_image_of_mem _ h)]
    · exact (hG t x).2 h
  have hcK : IsClosed (φ '' K) := (hK.image_of_continuousOn hφ).isClosed
  have hcomp : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hGc : Continuous G := by
    refine continuous_iff_isClosed.2 fun Z hZ => ?_
    have hψ : Continuous fun p : I × K => (p.1, φ p.2) :=
      continuous_fst.prodMk ((continuousOn_iff_continuous_domRestrict.1 hφ).comp continuous_snd)
    have hφF : Continuous fun p : I × K => φ (F (p.1, p.2)) :=
      (continuousOn_iff_continuous_domRestrict.1 hφ).comp
        (Continuous.subtype_mk (by fun_prop) fun p : I × K => hKK p.1 p.2 p.2.2)
    have e : G ⁻¹' Z = (fun p : I × K => (p.1, φ p.2)) '' ((fun p => φ (F (p.1, p.2))) ⁻¹' Z) ∪
        (Prod.snd ⁻¹' ((φ '' interior K)ᶜ ∩ Z)) := by
      ext ⟨t, x⟩
      simp only [mem_preimage, mem_union, mem_image, mem_inter_iff, mem_compl_iff]
      constructor
      · intro h
        by_cases hx : x ∈ φ '' interior K
        · obtain ⟨p, hp, rfl⟩ := hx
          exact .inl ⟨(t, ⟨p, interior_subset hp⟩),
            (hG t _).1 p (interior_subset hp) rfl ▸ h, rfl⟩
        · exact .inr ⟨hx, hGi t x hx ▸ h⟩
      · rintro (⟨⟨s, p⟩, hp, h⟩ | ⟨hx, h⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          rw [(hG s _).1 p p.2 rfl]
          exact hp
        · rw [hGi t x hx]
          exact h
    rw [e]
    exact ((hZ.preimage hφF).isCompact.image hψ).isClosed.union
      ((hopen.isClosed_compl.inter hZ).preimage continuous_snd)
  have hGb : ∀ t, Function.Bijective fun x => G (t, x) := fun t => by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · simp only at h
      by_cases hx : x ∈ φ '' K <;> by_cases hy : y ∈ φ '' K
      · obtain ⟨p, hp, rfl⟩ := hx
        obtain ⟨q, hq, rfl⟩ := hy
        rw [(hG t _).1 p hp rfl, (hG t _).1 q hq rfl] at h
        rw [(hFb t).1 (hinj (hKK t p hp) (hKK t q hq) h)]
      · obtain ⟨p, hp, rfl⟩ := hx
        rw [(hG t _).1 p hp rfl, (hG t _).2 hy] at h
        exact absurd ⟨_, hKK t p hp, h⟩ hy
      · obtain ⟨q, hq, rfl⟩ := hy
        rw [(hG t _).1 q hq rfl, (hG t _).2 hx] at h
        exact absurd ⟨_, hKK t q hq, h.symm⟩ hx
      · rwa [(hG t _).2 hx, (hG t _).2 hy] at h
    · by_cases hy : y ∈ φ '' K
      · obtain ⟨q, hq, rfl⟩ := hy
        obtain ⟨p, hp⟩ := (hFb t).2 q
        have hpK : p ∈ K := by
          by_contra hn
          have h1 := hFK t p fun h => hn (interior_subset h)
          exact hn ((h1.symm.trans hp).symm ▸ hq)
        exact ⟨φ p, by simp only; rw [(hG t _).1 p hpK rfl]; exact congrArg φ hp⟩
      · exact ⟨y, (hG t y).2 hy⟩
  have hGe : ∀ t, ∃ e : M ≃ₜ M, ∀ x, e x = G (t, x) := fun t => by
    refine ⟨(Equiv.ofBijective _ (hGb t)).toHomeomorphOfContinuousClosed (by
      exact hGc.comp (by fun_prop)) fun Z hZ => ?_, fun x => rfl⟩
    have e : (fun x => G (t, x)) '' Z =
        (fun x => G (t, x)) '' (φ '' K ∩ Z) ∪ ((φ '' interior K)ᶜ ∩ Z) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases h : x ∈ φ '' interior K
        · exact .inl ⟨x, ⟨image_mono interior_subset h, hx⟩, rfl⟩
        · refine .inr ?_
          simp only [hGi t x h]
          exact ⟨h, hx⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨h, hy⟩)
        · exact ⟨x, hx.2, rfl⟩
        · exact ⟨y, hy, hGi t y h⟩
    change IsClosed ((fun x => G (t, x)) '' Z)
    rw [e]
    exact (((hK.image_of_continuousOn hφ).inter_right hZ).image
      (hGc.comp (by fun_prop))).isClosed.union (hopen.isClosed_compl.inter hZ)
  refine ⟨⟨fun x => G (1, x), hGc.comp (by fun_prop)⟩, ⟨{
    toFun := G
    continuous_toFun := hGc
    map_zero_left := fun x => ?_
    map_one_left := fun x => rfl
    prop' := fun t => (hGe t).imp fun e he => funext he }⟩, fun x hx => (hG 1 x).2 hx,
    fun p hp => ?_⟩
  · by_cases hx : x ∈ φ '' K
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [(hG 0 _).1 p hp rfl, hF0]
      rfl
    · exact (hG 0 x).2 hx
  · exact ((hG 1 _).1 p hp rfl).trans (congrArg φ (hF1 p))

end SharedLemmasB.SkeinPictures
