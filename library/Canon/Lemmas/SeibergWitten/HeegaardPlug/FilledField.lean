/-
Unit fields along aligned fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedDirection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OutsideSetExists

/-!
# The unit field of an aligned field

The zeros of an aligned field lie in a connected open set in which the fields that follow a disc do
not move. Off a closed subset of it the field is a positive multiple of a global unit field, and on
the axes of the handles the unit field is the direction of the axis.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_isFilled_of_isCompact`,
  `SeibergWitten.HeegaardPlug.AlignedField.exists_isFilled`: the unit field.
-/

open Complex HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A unit field can be made constant near compact parts of star-shaped sets in disjoint charts. It
changes in these sets only. -/
private theorem exists_unit_field_const {M J : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] [Finite J] {v : M → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ x, v x ⬝ᵥ v x = 1)
    {f : J → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M}
    (hf : ∀ j, IsSmoothChart (𝓡 3) (𝓡 3) (f j))
    (hd : Pairwise fun i j => Disjoint (f i).target (f j).target)
    {U K : Set (EuclideanSpace ℝ (Fin 3))} {c : EuclideanSpace ℝ (Fin 3)} (hU : IsOpen U)
    (hUf : ∀ j, U ⊆ (f j).source) (hs : StarConvex ℝ c U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (n : M → Fin 3 → ℝ) (L : Set (EuclideanSpace ℝ (Fin 3))), IsCompact L ∧ L ⊆ U ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n ∧ (∀ x, n x ⬝ᵥ n x = 1) ∧
      (∀ x, (∀ j, x ∉ f j '' L) → n =ᶠ[𝓝 x] v) ∧ (∀ j, ∀ p ∈ K, n (f j p) = v (f j c)) ∧
      ∀ j, ∀ p ∈ (f j).source, ∃ t ∈ Icc (0 : ℝ) 1, n (f j p) = v (f j (c + t • (p - c))) := by
  classical
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨l, hl1, hl0, hl⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡 3) (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hl' : ContDiff ℝ ∞ l := l.contMDiff.contDiff
  let m (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := c + (1 - l p) • (p - c)
  have hm' : ContDiff ℝ ∞ m :=
    contDiff_const.add ((contDiff_const.sub hl').smul (contDiff_id.sub contDiff_const))
  have hmL (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∉ L) : m p = p := by simp [m, hl0 p hp]
  have hm (j : J) (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ (f j).source) : m p ∈ (f j).source := by
    by_cases hpL : p ∈ L
    · refine hUf j ?_
      have h1 := hs (hLU hpL) (hl p).1 (sub_nonneg.2 (hl p).2) (add_sub_cancel (l p) 1)
      have h2 : m p = l p • c + (1 - l p) • p := by simp only [m]; module
      exact h2 ▸ h1
    · exact (hmL p hpL).symm ▸ hp
  let n (x : M) : Fin 3 → ℝ :=
    if h : ∃ j, x ∈ (f j).target then v (f h.choose (m ((f h.choose).symm x))) else v x
  have hn (j : J) (x : M) (hx : x ∈ (f j).target) : n x = v (f j (m ((f j).symm x))) := by
    have h : ∃ j, x ∈ (f j).target := ⟨j, hx⟩
    have h1 : h.choose = j := by
      by_contra h2
      exact disjoint_left.1 (hd h2) h.choose_spec hx
    simp only [n, dif_pos h, h1]
  have hnv (x : M) (hx : ∀ j, x ∉ f j '' L) : n =ᶠ[𝓝 x] v := by
    have h1 : IsClosed (⋃ j, f j '' L) := isClosed_iUnion_of_finite fun j =>
      (hL.image_of_continuousOn ((f j).continuousOn.mono (hLU.trans (hUf j)))).isClosed
    filter_upwards [h1.isOpen_compl.mem_nhds (by simpa using hx)] with y hy
    by_cases h : ∃ j, y ∈ (f j).target
    · obtain ⟨j, hj⟩ := h
      rw [hn j y hj, hmL, (f j).right_inv hj]
      exact fun h => hy (mem_iUnion.2 ⟨j, _, h, (f j).right_inv hj⟩)
    · exact dif_neg h
  refine ⟨n, L, hL, hLU, fun x => ?_, fun x => ?_, hnv, fun j p hp => ?_, fun j p hp => ?_⟩
  · by_cases h : ∃ j, x ∈ (f j).target
    · obtain ⟨j, hj⟩ := h
      have h2 := (hf j).contMDiffOn_symm.contMDiffAt ((f j).open_target.mem_nhds hj)
      exact (hv.contMDiffAt.comp x (((hf j).contMDiffOn.contMDiffAt
        ((f j).open_source.mem_nhds (hm j _ ((f j).map_target hj)))).comp x
          (hm'.contMDiff.contMDiffAt.comp x h2))).congr_of_eventuallyEq
            (Filter.eventually_of_mem ((f j).open_target.mem_nhds hj) (hn j))
    · refine (hv x).congr_of_eventuallyEq (hnv x fun j hj => h ⟨j, ?_⟩)
      obtain ⟨p, hp, rfl⟩ := hj
      exact (f j).map_source (hUf j (hLU hp))
  · by_cases h : ∃ j, x ∈ (f j).target
    · obtain ⟨j, hj⟩ := h
      rw [hn j x hj, hv1]
    · simp only [n, dif_neg h, hv1]
  · have h1 : l p = 1 := (eventually_nhdsSet_iff_forall.1 hl1 p hp).self_of_nhds
    rw [hn j _ ((f j).map_source (hUf j (hKU hp))), (f j).left_inv (hUf j (hKU hp))]
    simp [m, h1]
  · rw [hn j _ ((f j).map_source hp), (f j).left_inv hp]
    exact ⟨1 - l p, ⟨sub_nonneg.2 (hl p).2, sub_le_self _ (hl p).1⟩, rfl⟩

namespace AlignedField

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  (N : AlignedField F A H P ν ε δ μ B)

/-- On the axis of a handle the direction of the field is that of the axis. -/
private theorem eq_of_field_eq (j : Fin g ⊕ Fin g) {s : ℝ} (hs : s ∈ Ioo 0 H.tubeLength)
    (hsB : s < B) {n : Fin 3 → ℝ}
    (hn : N.field (N.handle j (spacePoint (s, 0))) =
      √(N.field (N.handle j (spacePoint (s, 0))) ⬝ᵥ N.field (N.handle j (spacePoint (s, 0)))) • n) :
    n = zeroSign j • ![1, 0, 0] := by
  have h1 : N.field (N.handle j (spacePoint (s, 0))) = H.speed s • zeroSign j • ![1, 0, 0] := by
    have h2 := N.axis_mem_source j (r := s) (by rwa [abs_of_pos hs.1])
    rw [(N.isScaled j).field_apply _ ((N.isScaled j).source_eq ▸ h2), H.isFlatRay.field_apply (s, 0)
      (.inr ⟨by simpa using hs, by simpa using H.tubeWidth_pos, by simpa using H.tubeWidth_pos⟩)]
    simp [mul_comm]
  have h3 : 0 < H.speed s := H.isRayProfile.pos s hs.1
  have h4 : (H.speed s • zeroSign j • ![(1 : ℝ), 0, 0]) ⬝ᵥ (H.speed s • zeroSign j • ![1, 0, 0]) =
      H.speed s ^ 2 := by
    obtain i | i := j <;> simp [zeroSign, sq]
  rw [h1, h4, Real.sqrt_sq h3.le] at hn
  exact (smul_right_injective _ h3.ne' hn).symm

variable {N}

/-- Two sets in which nothing moves make up one. -/
theorem IsOutside.union {κ₁ κ₂ η r₁ r₁' r r' : ℝ} {V₁ V₂ : Set M} {U : Set S}
    (h₁ : N.IsOutside κ₁ η r₁ r₁' V₁ U) (h₂ : N.IsOutside κ₂ η r r' V₂ U) (hr : r₁' ≤ r') :
    N.IsOutside (min κ₁ κ₂) η r r' (V₁ ∪ V₂) U where
  isOpen := h₁.isOpen.union h₂.isOpen
  box_mem j p hp := .inr (h₂.box_mem j p hp)
  axis_notMem j s hs := by
    rw [closure_union]
    exact fun h => h.elim (h₁.axis_notMem j s ⟨hr.trans hs.1, hs.2⟩) (h₂.axis_notMem j s hs)
  line_notMem j p ht hp := by
    rw [closure_union]
    exact fun h => h.elim (h₁.line_notMem j p ht hp) (h₂.line_notMem j p ht hp)
  lt_norm_winding x hx := by
    rw [closure_union] at hx
    exact hx.elim (fun h => (min_le_left _ _).trans_lt (h₁.lt_norm_winding x h))
      fun h => (min_le_right _ _).trans_lt (h₂.lt_norm_winding x h)
  exists_page_eq x hx := by
    rw [closure_union] at hx
    exact hx.elim (h₁.exists_page_eq x) (h₂.exists_page_eq x)

variable (N) [T2Space M] [CompactSpace M]

/-- A unit field that is the direction of the field off an open set `O`, which contains the zeros,
has this property off a closed subset. -/
private theorem exists_isFilled_of_eventually (hHB : H.core < B) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {O K : Set M}
    (hO : IsOpen O) (hK : IsClosed K) (hKO : K ⊆ O) (h0 : ∀ j, N.handle j 0 ∈ K)
    (h : ∀ x ∉ O, ∀ᶠ y in 𝓝 x, N.field y = √(N.field y ⬝ᵥ N.field y) • n y) :
    ∃ (V₀ : Set M) (m : M → ℝ), N.IsFilled V₀ n m ∧ V₀ ⊆ O ∧ K ⊆ interior V₀ := by
  let U : Set M := {x | ∀ᶠ y in 𝓝 x, N.field y = √(N.field y ⬝ᵥ N.field y) • n y}
  have hU : IsOpen U := isOpen_setOfPred_eventually_nhds
  obtain ⟨W, hW, hKW, hWO⟩ := normal_exists_closure_subset (hK.union hU.isClosed_compl) hO
    (union_subset hKO fun x hx => by_contra fun hx' => hx (h x hx'))
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (𝓡 3)
    hW.isClosed_compl hK (disjoint_left.2 fun x hx hx' => hx (hKW (.inl hx')))
  have hpos (x : M) : 0 < N.field x ⬝ᵥ N.field x + χ x := by
    have h2 : 0 ≤ N.field x ⬝ᵥ N.field x := Finset.sum_nonneg fun k _ => mul_self_nonneg _
    by_cases hx : N.field x = 0
    · obtain ⟨j, p, hp, rfl⟩ : ∃ j, x ∈ N.handle j '' closedBall 0 H.core := by
        by_contra! h
        simpa [hx] using N.dotProduct_self x h
      have h3 : p = 0 := by
        rw [(N.isScaled j).field_apply p (closedBall_subset_ball hHB hp)] at hx
        refine H.eq_zero ((smul_eq_zero.1 hx).resolve_left ?_)
        obtain i | i := j <;> simp [zeroSign]
      rw [hχ1 (h3 ▸ h0 j)]
      exact add_pos_of_nonneg_of_pos h2 one_pos
    · exact add_pos_of_pos_of_nonneg (h2.lt_of_ne' fun h => hx (dotProduct_self_eq_zero.1 h))
        (hχ x).1
  refine ⟨closure W, fun x => √(N.field x ⬝ᵥ N.field x + χ x), ⟨isClosed_closure, hn,
    fun x => ?_, hn1, fun x => Real.sqrt_pos.2 (hpos x), fun x hx => ?_⟩, hWO,
      (subset_union_left.trans hKW).trans (interior_maximal subset_closure hW)⟩
  · have h2 := contMDiff_pi_space.1 N.contMDiff
    have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => N.field x ⬝ᵥ N.field x + χ x :=
      (contMDiff_finsetSum fun k _ => (h2 k).mul (h2 k)).add χ.contMDiff
    exact (Real.contDiffAt_sqrt (hpos x).ne').contMDiffAt.comp x (h3 x)
  · have h2 : χ x = 0 := hχ0 fun h => hx (subset_closure h)
    have h3 : x ∈ U := by_contra fun h => hx (subset_closure (hKW (.inr h)))
    simpa [h2] using h3.self_of_nhds

variable {N}

/-- The unit field, from two sets in which nothing moves. -/
theorem IsOutside.exists_isFilled (hμ : 0 < μ) (hB : H.radius 1 < B)
    {κ₁ κ₂ η r₀ r₁ r r' : ℝ} {V₁ V₂ : Set M} {W : Set S} (hr₀ : 0 < r₀) (hr₁ : r₀ < r₁)
    (hr : r₁ < r) (hrr' : r < r') (hr' : r' + 1 ≤ H.tubeLength)
    (h₁ : N.IsOutside κ₁ η (r₀ / 4) (r₀ / 2) V₁ W) (hc : IsPreconnected V₁)
    (h₂ : N.IsOutside κ₂ η r r' V₂ W) :
    ∃ (V₀ : Set M) (n : M → Fin 3 → ℝ) (m : M → ℝ), V₀ ⊆ V₁ ∪ V₂ ∧ N.IsFilled V₀ n m ∧
      (∀ j, ∀ x ∈ Icc 0 r₀, N.handle j (spacePoint (x, 0)) ∈ interior V₀) ∧
      (∀ j, ∀ x ∈ Icc r₁ (H.radius 1), N.handle j (spacePoint (x, 0)) ∉ V₀) ∧
      ∀ j, ∀ x : ℝ, x ∈ Icc (-1 / 4) r' →
        n (N.handle j (spacePoint (x, 0))) = zeroSign j • ![1, 0, 0] := by
  have hl := H.tubeLength_le_core
  have hl' := H.le_radius 1 zero_le_one
  have hB1 : 1 < B := by linarith [H.one_lt_tubeLength]
  have h0 : spacePoint (((0 : ℝ) : ℂ), 0) = 0 := by
    ext k
    fin_cases k <;> simp [spacePoint]
  have hsp (s : ℝ) : spacePoint ((s : ℂ), 0) 0 = s ∧ spacePoint ((s : ℂ), 0) 1 = 0 ∧
      spacePoint ((s : ℂ), 0) 2 = 0 := by simp [spacePoint]
  have hsp' : Continuous fun s : ℝ => spacePoint ((s : ℂ), 0) :=
    isBoundedLinearMap_spacePoint.continuous.comp (by fun_prop)
  obtain ⟨n₁, hn, hn1, hV₁⟩ := N.exists_unit_field hμ hB1.le (by linarith) h₁.isOpen hc fun j =>
    h0 ▸ h₁.box_mem j (((0 : ℝ) : ℂ), 0) ⟨⟨by norm_num, by simpa using hr₀⟩, by simp, by simp⟩
  -- the direction on the axes
  have hax (j : Fin g ⊕ Fin g) (s : ℝ) (hs : s ∈ Icc (r₀ / 2) r') :
      n₁ (N.handle j (spacePoint (s, 0))) = zeroSign j • ![1, 0, 0] :=
    N.eq_of_field_eq j ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by linarith [hs.2])
      (hV₁ _ fun h => h₁.axis_notMem j s ⟨hs.1, by linarith [hs.2]⟩
        (subset_closure h)).self_of_nhds
  -- boxes about the axes
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | p 0 ∈ Ioo (-1 / 2) r₁ ∧ |p 1| < 1 / 3 ∧ |p 2| < 1 / 3} ∩ ball 0 B
  have hpr (k : Fin 3) : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p k := by fun_prop
  have hU : IsOpen U := ((isOpen_Ioo.preimage (hpr 0)).inter ((isOpen_lt (hpr 1).abs
    continuous_const).inter (isOpen_lt (hpr 2).abs continuous_const))).inter isOpen_ball
  have hUc : Convex ℝ U := by
    refine Convex.inter ?_ (convex_ball 0 B)
    simp only [abs_lt]
    have h2 (k : Fin 3) (a b : ℝ) :
        Convex ℝ {p : EuclideanSpace ℝ (Fin 3) | p k ∈ Ioo a b} :=
      (convex_Ioo a b).linear_preimage (EuclideanSpace.proj k).toLinearMap
    exact (h2 0 _ _).inter ((h2 1 _ _).inter (h2 2 _ _))
  have hUf (j : Fin g ⊕ Fin g) : U ⊆ (N.handle j).source :=
    (N.isScaled j).source_eq ▸ inter_subset_right
  have hsU (s : ℝ) (hs : s ∈ Ioo (-1 / 2) r₁) : spacePoint ((s : ℂ), 0) ∈ U := by
    obtain ⟨h2, h3, h4⟩ := hsp s
    refine ⟨⟨h2.symm ▸ hs, by simp [h3], by simp [h4]⟩, mem_ball_zero_iff.2
      (lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_)⟩
    rw [norm_spacePoint_sq]
    simpa using sq_lt_sq' (by linarith [hs.1]) (by linarith [hs.2] : s < B)
  let x₀ : ℝ := (r₀ + r₁) / 2
  have hd : Pairwise fun i j => Disjoint (N.handle i).target (N.handle j).target := fun i j hij =>
    (N.disjoint hij).mono subset_union_left subset_union_left
  obtain ⟨n, L, hL, hLU, hn', hn1', hnn, hnK, hnt⟩ := exists_unit_field_const hn hn1
    (fun j => (N.isScaled j).isSmoothChart) hd hU hUf
    (hUc.starConvex (hsU x₀ ⟨by simp only [x₀]; linarith, by simp only [x₀]; linarith⟩))
    ((isCompact_Icc (a := -1 / 4) (b := x₀)).image hsp')
    (image_subset_iff.2 fun s hs => hsU s ⟨by linarith [hs.1], hs.2.trans_lt
      (by simp only [x₀]; linarith)⟩)
  -- the boxes do not meet the rest of the axes
  let X : Set M := ⋃ j, (fun s : ℝ => N.handle j (spacePoint (s, 0))) ''
    Icc r₁ (H.radius 1)
  have hcl (a b : ℝ) (ha : -B < a) (hb : b < B) : IsClosed (⋃ j, (fun s : ℝ =>
      N.handle j (spacePoint (s, 0))) '' Icc a b) :=
    isClosed_iUnion_of_finite fun j => (isCompact_Icc.image_of_continuousOn fun s hs =>
      (N.continuousAt_axis j (abs_lt.2 ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩)).continuousWithinAt)
        |>.isClosed
  have hUX (i : Fin g ⊕ Fin g) (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ U) :
      N.handle i p ∈ (V₁ ∪ V₂) \ X := by
    refine ⟨.inr ?_, fun h => ?_⟩
    · obtain ⟨q, rfl⟩ := exists_spacePoint p
      exact h₂.box_mem i q ⟨⟨lt_trans (by norm_num) hp.1.1.1, hp.1.1.2.trans (by linarith)⟩, hp.1.2⟩
    · obtain ⟨j, s, hs, h2⟩ := mem_iUnion.1 h
      replace h2 : N.handle j (spacePoint (s, 0)) = N.handle i p := h2
      have h3 := N.axis_mem_source j (r := s) (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      obtain rfl : j = i := by
        by_contra h4
        exact disjoint_left.1 (hd h4) ((N.handle j).map_source h3)
          (h2 ▸ (N.handle i).map_source (hUf i hp))
      have h4 := (N.handle j).injOn h3 (hUf j hp) h2
      have h5 := hp.1.1.2
      rw [← h4, (hsp s).1] at h5
      linarith [hs.1]
  obtain ⟨V₀, m, h3, h4, h5⟩ := N.exists_isFilled_of_eventually (by linarith) hn' hn1'
    ((h₁.isOpen.union h₂.isOpen).sdiff (hcl _ _ (by linarith) hB))
    (hcl 0 r₀ (by linarith) (by linarith)) (iUnion_subset fun j => image_subset_iff.2 fun s hs =>
      hUX j _ (hsU s ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    (fun j => mem_iUnion.2 ⟨j, 0, ⟨le_rfl, hr₀.le⟩, by simp only [h0]⟩) fun x hx => by
      have h3 : x ∉ V₁ := fun h => hx ⟨.inl h, fun h' => by
        obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 h'
        exact h₁.axis_notMem j s ⟨by linarith [hs.1], hs.2⟩ (subset_closure h)⟩
      filter_upwards [hV₁ x h3, hnn x fun j ⟨p, hp, h⟩ => hx (h ▸ hUX j p (hLU hp))] with y hy hy'
      rw [hy', ← hy]
  refine ⟨V₀, n, m, h4.trans sdiff_subset, h3, fun j x hx => h5 (mem_iUnion.2 ⟨j, x, hx, rfl⟩),
    fun j x hx h => (h4 h).2 (mem_iUnion.2 ⟨j, x, hx, rfl⟩), fun j x hx => ?_⟩
  obtain h6 | h6 := le_total x x₀
  · rw [hnK j _ ⟨x, ⟨hx.1, h6⟩, rfl⟩]
    exact hax j x₀ ⟨by simp only [x₀]; linarith, by simp only [x₀]; linarith⟩
  · obtain ⟨t, ht, h7⟩ := hnt j _ (N.axis_mem_source j (r := x)
      (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    have h8 : spacePoint ((x₀ : ℂ), 0) + t • (spacePoint ((x : ℂ), 0) - spacePoint ((x₀ : ℂ), 0)) =
        spacePoint (((x₀ + t * (x - x₀) : ℝ) : ℂ), 0) := by
      ext k
      fin_cases k <;> simp [spacePoint]
    rw [h7, h8]
    have h9 := mul_nonneg ht.1 (sub_nonneg.2 h6)
    have h10 := mul_le_of_le_one_left (sub_nonneg.2 h6) ht.2
    exact hax j _ ⟨by simp only [x₀] at h9 ⊢; linarith, by linarith [hx.2]⟩

variable (N) [RiemannSurface S] [CompactSpace S] [Nonempty S] (hD : IsPlugDiagram a b c T)
  (hw : 0 < w) (hd : 0 ≤ d) (hδ : 0 < δ) (hμ : 0 < μ) (hB : H.radius (d + 1) + 1 ≤ B)
  (hε : ε ∈ Ioo 0 (1 / 2)) (hμε : μ ≤ ε)
  (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖ ∧
    ∀ z : ℂ, F.winding x = exp (2 * π / T * z) → z.im ∉ Icc (1 + ε / 2) (2 - ε / 2)) {η : ℝ}
  (hη : ∀ j, ∀ p : ℂ × ℝ, p.2 ∈ Ioo 0 (N.delay j) → |p.1.im| ≤ η * N.height j p.2 →
    p ∈ lineDomain δ μ (-δ) (N.delay j))

include hD hw hd hδ hμ hB hε hμε hH hη

/-- **The unit field of an aligned field**: off a set in which nothing moves it is the direction of
the field, and on the axes of the handles it is the direction of the axis. This set can avoid any
compact set `X` of points of the pages that are not in the boxes about the axes. -/
theorem exists_isFilled_of_isCompact {r₀ r₁ r r' : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ < r₁) (hr : r₁ < r)
    (hrr' : r < r') (hr' : r' + 1 ≤ H.tubeLength) {X : Set M} (hX : IsCompact X)
    (hXF : X ⊆ F.page.target)
    (hXN : ∀ j, ∀ p : ℂ × ℝ, p.1.re ∈ Icc (-3 / 4) r → |p.1.im| ≤ 1 / 3 → |p.2| ≤ 1 / 3 →
      N.handle j (spacePoint p) ∉ X) :
    ∃ κ > 0, ∃ (V V₀ : Set M) (n : M → Fin 3 → ℝ) (m : M → ℝ), N.IsOutside κ η r r' V ∧
      Disjoint V X ∧ V₀ ⊆ V ∧ N.IsFilled V₀ n m ∧
      (∀ j, ∀ x ∈ Icc 0 r₀, N.handle j (spacePoint (x, 0)) ∈ interior V₀) ∧
      (∀ j, ∀ x ∈ Icc r₁ (H.radius 1), N.handle j (spacePoint (x, 0)) ∉ V₀) ∧
      ∀ j, ∀ x : ℝ, x ∈ Icc (-1 / 4) r' →
        n (N.handle j (spacePoint (x, 0))) = zeroSign j • ![1, 0, 0] := by
  obtain ⟨κ₁, hκ₁, V₁, hc, h₁, hV₁⟩ := N.exists_isOutside hD hw hd hδ hμ hB hε hμε hH hη
    (r := r₀ / 4) (r' := r₀ / 2) (by linarith) (by linarith) (by linarith) hX hXF
    fun j p hp => hXN j p ⟨hp.1, by linarith [hp.2]⟩
  obtain ⟨κ₂, hκ₂, V₂, -, h₂, hV₂⟩ := N.exists_isOutside hD hw hd hδ hμ hB hε hμε hH hη
    (hr₀.trans (hr₁.trans hr)) hrr' hr' hX hXF hXN
  have h1 := (strictMono_of_deriv_pos H.deriv_radius_pos).monotone (show 1 ≤ d + 1 by linarith)
  obtain ⟨V₀, n, m, h2, h3⟩ := h₁.exists_isFilled hμ (by linarith) hr₀ hr₁ hr hrr' hr' hc h₂
  exact ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, V₁ ∪ V₂, V₀, n, m, h₁.union h₂ (by linarith),
    disjoint_union_left.2 ⟨hV₁, hV₂⟩, h2, h3⟩

/-- **The unit field of an aligned field**: off a set in which nothing moves it is the direction of
the field, and on the axes of the handles it is the direction of the axis. -/
theorem exists_isFilled {r₀ r₁ r r' : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ < r₁) (hr : r₁ < r)
    (hrr' : r < r') (hr' : r' + 1 ≤ H.tubeLength) :
    ∃ κ > 0, ∃ (V V₀ : Set M) (n : M → Fin 3 → ℝ) (m : M → ℝ), N.IsOutside κ η r r' V ∧ V₀ ⊆ V ∧
      N.IsFilled V₀ n m ∧ (∀ j, ∀ x ∈ Icc 0 r₀, N.handle j (spacePoint (x, 0)) ∈ interior V₀) ∧
      (∀ j, ∀ x ∈ Icc r₁ (H.radius 1), N.handle j (spacePoint (x, 0)) ∉ V₀) ∧
      ∀ j, ∀ x : ℝ, x ∈ Icc (-1 / 4) r' →
        n (N.handle j (spacePoint (x, 0))) = zeroSign j • ![1, 0, 0] := by
  simpa using N.exists_isFilled_of_isCompact hD hw hd hδ hμ hB hε hμε hH hη hr₀ hr₁ hr hrr' hr'
    isCompact_empty (empty_subset _) fun _ _ _ _ _ => notMem_empty _

end AlignedField

end SeibergWitten.HeegaardPlug
