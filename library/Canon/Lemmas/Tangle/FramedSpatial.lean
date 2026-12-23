/-
Deformations of the framing of a fixed tangle by vector fields on space: a deformation of the
framing along the components is the restriction of a smooth family of fields on space, supported
away from the faces of the box.
-/
import Canon.Tangle.Category
import Canon.Lemmas.Tangle.FramingClass
import Canon.Lemmas.Tangle.FramingPairs
import Canon.Lemmas.Tangle.PertCollar
import Canon.Lemmas.Tangle.Product
import Canon.Lemmas.Tangle.RigidCollar

/-!
# Deforming the framing of a tangle by fields on space

The product of two framed tangles is a relation between parametrised framed tangles: the arcs of
the product are glued from arcs of the factors, in new parametrisations.  A deformation of the
framing of a factor is therefore transported to the product not along the parametrisations but
through space: it is first extended to a smooth family of vector fields on space, and the fields
are then added to the framing of the product.

* `FramedTangleB.exists_fixedEndIsotopic_add_field`: adding to the framing of a framed tangle a
  smooth family of fields on space, under which the framing stays nowhere tangent, is a fixed-end
  isotopy.
* `TangleB.exists_field_of_displacement`: a smooth family of fields along the components of a
  tangle, vanishing near the end points of the arcs, is the restriction of a smooth family of
  fields on space that vanishes outside a smaller box.
* `TangleB.Curve.exists_collar_homotopy`: a deformation of a field along an arc that is vertical
  near its end points can be made constant near the end points.
* `FramedTangleB.exists_arcFrame_homotopy`: two framings of an arc with the same framing number are
  joined by a deformation through framings.
* `FramedTangleB.exists_field_of_homotopy`: for two framings of one tangle with the same framing
  numbers of the arcs, both `(0, -1, 0)` near the end points, and given deformations of the
  framings of the closed components, there is a smooth family of fields on space, supported in a
  smaller box, that deforms the first framing into the second.
-/

open Set
open scoped ContDiff Topology

namespace TangleB

variable {a c : ℕ}

/-- A compact subset of the open box keeps a positive distance from all the faces of the box. -/
theorem exists_pos_forall_mem_Icc_of_isCompact {w h : ℝ} {K : Set (ℝ × ℝ × ℝ)}
    (hK : IsCompact K) (hsub : K ⊆ openBox w h) :
    ∃ m > 0, ∀ p ∈ K, p ∈ Icc m (w - m) ×ˢ (Icc (-1 + m) (1 - m) ×ˢ Icc m (h - m)) := by
  rcases K.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun p hp => absurd hp (by rw [he]; exact notMem_empty p)⟩
  · let d : ℝ × ℝ × ℝ → ℝ := fun p =>
      min (min (min p.1 (w - p.1)) (min (1 + p.2.1) (1 - p.2.1))) (min p.2.2 (h - p.2.2))
    have hd : Continuous d := by fun_prop
    obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hd.continuousOn
    obtain ⟨m, hm⟩ : ∃ m, m = d p₀ := ⟨_, rfl⟩
    have hpos : 0 < m := by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsub hp₀
      rw [hm]
      simp only [d, lt_min_iff]
      exact ⟨⟨⟨h1, by linarith⟩, by linarith, by linarith⟩, h5, by linarith⟩
    refine ⟨m, hpos, fun p hp => ?_⟩
    have hle : m ≤ d p := by
      rw [hm]
      exact isMinOn_iff.1 hmin p hp
    simp only [d, le_min_iff] at hle
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hle
    exact ⟨⟨h1, by linarith⟩, ⟨by linarith, by linarith⟩, h5, by linarith⟩

/-- A smooth function on space that is `1` on the box at distance `m` from the faces of the box
of width `w` and height `h`, and vanishes outside the box at distance `m / 2` from them. -/
theorem exists_contDiff_box_cutoff (w h : ℝ) {m : ℝ} (hm : 0 < m) :
    ∃ L : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ L ∧
      (∀ x, x ∈ Icc m (w - m) ×ˢ (Icc (-1 + m) (1 - m) ×ˢ Icc m (h - m)) → L x = 1) ∧
      ∀ x, x ∉ Ioo (m / 2) (w - m / 2) ×ˢ
        (Ioo (-1 + m / 2) (1 - m / 2) ×ˢ Ioo (m / 2) (h - m / 2)) → L x = 0 := by
  obtain ⟨P₁, hP₁, h11, h10⟩ := exists_contDiff_plateau m (w - m) (half_pos hm)
  obtain ⟨P₂, hP₂, h21, h20⟩ := exists_contDiff_plateau (-1 + m) (1 - m) (half_pos hm)
  obtain ⟨P₃, hP₃, h31, h30⟩ := exists_contDiff_plateau m (h - m) (half_pos hm)
  have e1 : m - m / 2 = m / 2 := by ring
  have e2 : ∀ b : ℝ, b - m + m / 2 = b - m / 2 := fun b => by ring
  have e3 : -1 + m - m / 2 = -1 + m / 2 := by ring
  rw [e1, e2] at h10 h30
  rw [e3, e2] at h20
  refine ⟨fun x => P₁ x.1 * (P₂ x.2.1 * P₃ x.2.2), ?_, ?_, ?_⟩
  · exact (hP₁.comp contDiff_fst).mul ((hP₂.comp (contDiff_fst.comp contDiff_snd)).mul
      (hP₃.comp (contDiff_snd.comp contDiff_snd)))
  · rintro x ⟨hx1, hx2, hx3⟩
    simp only
    rw [h11 _ hx1, h21 _ hx2, h31 _ hx3]
    norm_num
  · intro x hx
    simp only [mem_prod, not_and_or] at hx
    simp only
    rcases hx with hx | hx | hx
    · rw [h10 _ hx, zero_mul]
    · rw [h20 _ hx, zero_mul, mul_zero]
    · rw [h30 _ hx, mul_zero, mul_zero]

/-- **Extension of fields along a tangle to space.** Let a smooth family `A i s`, `C j s` of
fields along the components of a tangle be given, periodic along the closed components, that
vanishes at the time `0` and, along the arcs, near their end points.  Then there is a smooth
family `V (s, ·)` of vector fields on space that restricts to the given fields on the tangle and
vanishes outside a smaller box, at a positive distance from all faces of the box of the tangle. -/
theorem exists_field_of_displacement (T : TangleB a c) {δ : ℝ} (hδ : 0 < δ)
    (A : Fin a → ℝ → ℝ → ℝ × ℝ × ℝ) (C : Fin c → ℝ → ℝ → ℝ × ℝ × ℝ)
    (hA : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => A i p.1 p.2)
    (hC : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => C j p.1 p.2)
    (hCper : ∀ j s, Function.Periodic (C j s) 1)
    (hA0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, A i 0 t = 0) (hC0 : ∀ j t, C j 0 t = 0)
    (hAend : ∀ i s, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ δ ∨ 1 - δ ≤ t → A i s t = 0) :
    ∃ (ρ : ℝ) (V : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ), 0 < ρ ∧ ContDiff ℝ ∞ V ∧
      (∀ s x, x ∉ Ioo ρ (T.width - ρ) ×ˢ (Ioo (-1 + ρ) (1 - ρ) ×ˢ Ioo ρ (T.height - ρ)) →
        V (s, x) = 0) ∧
      (∀ s i, ∀ t ∈ Icc (0 : ℝ) 1, V (s, T.arc i t) = A i s t) ∧
      ∀ s j t, V (s, T.circle j t) = C j s t := by
  -- the curves displaced by the fields
  let cc : Fin a ⊕ Fin c → ℝ → ℝ → ℝ × ℝ × ℝ := fun k =>
    match k with
    | Sum.inl i => fun s t => T.arc i t + (A i s t - A i 0 t)
    | Sum.inr j => fun s t => T.circle j t + (C j s t - C j 0 t)
  have hcca : ∀ i, cc (Sum.inl i) 0 = T.arc i := fun i => funext fun t => by simp [cc]
  have hccc : ∀ j, cc (Sum.inr j) 0 = T.circle j := fun j => funext fun t => by simp [cc]
  have hper : ∀ f : ℝ → ℝ × ℝ × ℝ, Function.Periodic f 1 → ∀ (x : ℝ) (n : ℤ), f (x - n) = f x :=
    fun f hf x n => by simpa using hf.sub_int_mul_eq n (x := x)
  obtain ⟨g, hg, -, -, hgc, -⟩ := IsotopyExtension.exists_displacement_field
    (∅ : Set (ℝ × ℝ × ℝ)) (familyDomain (a := a) (c := c)) cc 0
    (by
      rintro (i | j)
      · exact ((T.arc_contDiff i).comp contDiff_snd).add
          ((hA i).sub ((hA i).comp (contDiff_const.prodMk contDiff_snd)))
      · exact ((T.circle_contDiff j).comp contDiff_snd).add
          ((hC j).sub ((hC j).comp (contDiff_const.prodMk contDiff_snd))))
    (by
      have e : (⋃ k, cc k 0 '' familyDomain (a := a) (c := c) k) = T.carrier := by
        rw [iUnion_sum]
        simp only [hcca, hccc, familyDomain, image_univ]
        rfl
      rw [e]
      exact IsCompact.union
        (isCompact_iUnion fun i => isCompact_Icc.image (T.arc_contDiff i).continuous)
        (isCompact_iUnion fun j => (T.circle_periodic j).compact_of_continuous one_ne_zero
          (T.circle_contDiff j).continuous))
    (by
      rintro (i | j) t₁ ht₁ ε hε
      · obtain ⟨U, hU, hUarc, hUcirc⟩ := T.arc_separated i ht₁ hε
        refine ⟨U, by rw [hcca]; exact hU, ?_⟩
        rintro (i' | j') t' ht' hmem
        · rw [hcca] at hmem
          obtain ⟨rfl, hlt⟩ := hUarc i' t' ht' hmem
          exact ⟨t', hlt, fun s => rfl⟩
        · rw [hccc] at hmem
          exact absurd hmem (hUcirc j' t')
      · obtain ⟨U, hU, hUarc, hUcirc⟩ := T.circle_separated j t₁ hε
        refine ⟨U, by rw [hccc]; exact hU, ?_⟩
        rintro (i' | j') t' ht' hmem
        · rw [hcca] at hmem
          exact absurd hmem (hUarc i' t' ht')
        · rw [hccc] at hmem
          obtain ⟨rfl, n, hlt⟩ := hUcirc j' t' hmem
          refine ⟨t' - n, hlt, fun s => ?_⟩
          show T.circle j' t' + (C j' s t' - C j' 0 t') =
            T.circle j' (t' - n) + (C j' s (t' - n) - C j' 0 (t' - n))
          rw [hper _ (T.circle_periodic j'), hper _ (hCper j' s), hper _ (hCper j' 0)])
    (by
      rintro (i | j) t₁ ht₁
      · exact Or.inl ⟨by rw [hcca]; exact T.arc_deriv_ne_zero i t₁ ht₁, by simp⟩
      · exact Or.inl ⟨by rw [hccc]; exact T.circle_deriv_ne_zero j t₁, by simp⟩)
  have hga : ∀ s i, ∀ t ∈ Icc (0 : ℝ) 1, g (s, T.arc i t) = A i s t := by
    intro s i t ht
    have := hgc s (Sum.inl i) t ht
    rw [hcca] at this
    rw [this]
    show T.arc i t + (A i s t - A i 0 t) - T.arc i t = _
    rw [hA0 i t ht]
    abel
  have hgcirc : ∀ s j t, g (s, T.circle j t) = C j s t := by
    intro s j t
    have := hgc s (Sum.inr j) t (mem_univ t)
    rw [hccc] at this
    rw [this]
    show T.circle j t + (C j s t - C j 0 t) - T.circle j t = _
    rw [hC0 j t]
    abel
  -- the part of the tangle on which the fields do not vanish
  have hK : IsCompact ((⋃ i, T.arc i '' Icc δ (1 - δ)) ∪ ⋃ j, range (T.circle j)) :=
    (isCompact_iUnion fun i => isCompact_Icc.image (T.arc_contDiff i).continuous).union
      (isCompact_iUnion fun j =>
        (T.circle_periodic j).compact_of_continuous one_ne_zero (T.circle_contDiff j).continuous)
  obtain ⟨m, hm, hmK⟩ := exists_pos_forall_mem_Icc_of_isCompact hK (w := T.width) (h := T.height)
    (by
      rintro p (hp | hp)
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
        exact T.arc_mem_openBox i t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
        exact T.circle_mem_openBox j t)
  obtain ⟨L, hL, hL1, hL0⟩ := exists_contDiff_box_cutoff T.width T.height hm
  refine ⟨m / 2, fun p => L p.2 • g p, half_pos hm, (hL.comp contDiff_snd).smul hg,
    fun s x hx => ?_, fun s i t ht => ?_, fun s j t => ?_⟩
  · simp only
    rw [hL0 x hx, zero_smul]
  · simp only
    rw [hga s i t ht]
    by_cases hmid : t ∈ Icc δ (1 - δ)
    · rw [hL1 _ (hmK _ (Or.inl (mem_iUnion.2 ⟨i, t, hmid, rfl⟩))), one_smul]
    · have ht' : t ≤ δ ∨ 1 - δ ≤ t := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hmid
        exact hmid.imp le_of_lt le_of_lt
      rw [hAend i s t ht ht', smul_zero]
  · simp only
    rw [hgcirc s j t, hL1 _ (hmK _ (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩))), one_smul]

end TangleB

namespace TangleB.Curve

/-- **A deformation of a field along an arc that is vertical near its end points can be made
constant near the end points.** Let `G s` be a smooth family of fields along a curve `γ`, nowhere
tangent to it on `[0, 1]`, with the value `(0, -1, 0)` at the parameters `0` and `1`.  If `γ` is
vertical near its end points and the fields `G 0` and `G 1` are `(0, -1, 0)` there, then there is
a smooth family `G' s` of fields, nowhere tangent to `γ` on `[0, 1]`, that starts as `G 0`, ends
as `G 1`, and has the value `(0, -1, 0)` near the end points at all times. -/
theorem exists_collar_homotopy {γ : ℝ → ℝ × ℝ × ℝ} {G : ℝ → ℝ → ℝ × ℝ × ℝ}
    (hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 p.2) {ε : ℝ} (hε : 0 < ε)
    (hvert : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ ε ∨ 1 - ε ≤ t → (deriv γ t).1 = 0 ∧ (deriv γ t).2.1 = 0)
    (hG0 : ∀ s, G s 0 = (0, -1, 0)) (hG1 : ∀ s, G s 1 = (0, -1, 0))
    (hstart : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ ε ∨ 1 - ε ≤ t → G 0 t = (0, -1, 0))
    (hfinish : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ ε ∨ 1 - ε ≤ t → G 1 t = (0, -1, 0))
    (hnt : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, G s t ≠ r • deriv γ t) :
    ∃ (δ : ℝ) (G' : ℝ → ℝ → ℝ × ℝ × ℝ), 0 < δ ∧ ContDiff ℝ ∞ (fun p : ℝ × ℝ => G' p.1 p.2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G' 0 t = G 0 t) ∧ (∀ t ∈ Icc (0 : ℝ) 1, G' 1 t = G 1 t) ∧
      (∀ s, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ δ ∨ 1 - δ ≤ t → G' s t = (0, -1, 0)) ∧
      ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, G' s t ≠ r • deriv γ t := by
  -- the second coordinate of the fields stays near `-1` near the end points, uniformly in time
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hf : Continuous fun p : ℝ × ℝ => (G p.1 p.2).2.1 := hG.continuous.snd.fst
  obtain ⟨η, hη, hηf⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hf.continuousOn) (1 / 2) (by norm_num)
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hσm : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  obtain ⟨δ, hδ, hδε, hδη, hδ4⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * δ ≤ ε ∧ 2 * δ ≤ η ∧ δ ≤ 1 / 4 := by
    refine ⟨min (min (ε / 2) (η / 2)) (1 / 4), by positivity, ?_, ?_, min_le_right _ _⟩
    · linarith [(min_le_left (min (ε / 2) (η / 2)) (1 / 4)).trans (min_le_left _ _)]
    · linarith [(min_le_left (min (ε / 2) (η / 2)) (1 / 4)).trans (min_le_right _ _)]
  have hnear : ∀ s t : ℝ, t ∈ Icc (0 : ℝ) 1 → t < 2 * δ ∨ 1 - 2 * δ < t →
      |(G (Real.smoothTransition s) t).2.1 + 1| < 1 / 2 := by
    intro s t ht hzone
    rcases hzone with hz | hz
    · have h := hηf (Real.smoothTransition s, t) ⟨hσm s, ht⟩ (Real.smoothTransition s, 0)
        ⟨hσm s, by simp⟩ (by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
          exact max_lt hη (by linarith))
      rw [Real.dist_eq] at h
      simpa [hG0] using h
    · have h := hηf (Real.smoothTransition s, t) ⟨hσm s, ht⟩ (Real.smoothTransition s, 1)
        ⟨hσm s, by simp⟩ (by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (by linarith [ht.2])]
          exact max_lt hη (by linarith))
      rw [Real.dist_eq] at h
      simpa [hG1] using h
  -- the cut-off along the arc
  let μ : ℝ → ℝ := fun t =>
    Real.smoothTransition ((t - δ) / δ) * Real.smoothTransition ((1 - δ - t) / δ)
  have hμs : ContDiff ℝ ∞ μ :=
    (hσ.comp ((contDiff_id.sub contDiff_const).div_const δ)).mul
      (hσ.comp ((contDiff_const.sub contDiff_id).div_const δ))
  have hμ0 : ∀ t, 0 ≤ μ t := fun t =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hμ1 : ∀ t, μ t ≤ 1 := fun t =>
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  have hμmid : ∀ t, 2 * δ ≤ t → t ≤ 1 - 2 * δ → μ t = 1 := by
    intro t h1 h2
    have e1 : 1 ≤ (t - δ) / δ := by rw [le_div_iff₀ hδ]; linarith
    have e2 : 1 ≤ (1 - δ - t) / δ := by rw [le_div_iff₀ hδ]; linarith
    show Real.smoothTransition _ * Real.smoothTransition _ = 1
    rw [Real.smoothTransition.one_of_one_le e1, Real.smoothTransition.one_of_one_le e2, mul_one]
  have hμend : ∀ t, t ≤ δ ∨ 1 - δ ≤ t → μ t = 0 := by
    rintro t (h | h)
    · have e1 : (t - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      show Real.smoothTransition _ * Real.smoothTransition _ = 0
      rw [Real.smoothTransition.zero_of_nonpos e1, zero_mul]
    · have e2 : (1 - δ - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      show Real.smoothTransition _ * Real.smoothTransition _ = 0
      rw [Real.smoothTransition.zero_of_nonpos e2, mul_zero]
  have hzone : ∀ t : ℝ, ¬ (2 * δ ≤ t ∧ t ≤ 1 - 2 * δ) → (t < 2 * δ ∨ 1 - 2 * δ < t) := by
    intro t h
    rw [not_and_or, not_le, not_le] at h
    exact h
  refine ⟨δ, fun s t => ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
    μ t • (G (Real.smoothTransition s) t - ((0 : ℝ), (-1 : ℝ), (0 : ℝ))), hδ, ?_, fun t ht => ?_,
    fun t ht => ?_, fun s t ht hend => ?_, fun s t ht r => ?_⟩
  · exact contDiff_const.add ((hμs.comp contDiff_snd).smul
      ((hG.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)).sub contDiff_const))
  · simp only
    rw [Real.smoothTransition.zero]
    by_cases hmid : 2 * δ ≤ t ∧ t ≤ 1 - 2 * δ
    · rw [hμmid t hmid.1 hmid.2, one_smul, add_sub_cancel]
    · have hz : t ≤ ε ∨ 1 - ε ≤ t := (hzone t hmid).imp (fun h => by linarith) fun h => by linarith
      rw [hstart t ht hz, sub_self, smul_zero, add_zero]
  · simp only
    rw [Real.smoothTransition.one]
    by_cases hmid : 2 * δ ≤ t ∧ t ≤ 1 - 2 * δ
    · rw [hμmid t hmid.1 hmid.2, one_smul, add_sub_cancel]
    · have hz : t ≤ ε ∨ 1 - ε ≤ t := (hzone t hmid).imp (fun h => by linarith) fun h => by linarith
      rw [hfinish t ht hz, sub_self, smul_zero, add_zero]
  · simp only
    rw [hμend t hend, zero_smul, add_zero]
  · simp only
    by_cases hmid : 2 * δ ≤ t ∧ t ≤ 1 - 2 * δ
    · rw [hμmid t hmid.1 hmid.2, one_smul, add_sub_cancel]
      exact hnt _ t ht r
    · have hz : t ≤ ε ∨ 1 - ε ≤ t := (hzone t hmid).imp (fun h => by linarith) fun h => by linarith
      obtain ⟨hx, hy⟩ := hvert t ht hz
      have hd : deriv γ t = (0, 0, (deriv γ t).2.2) := Prod.ext hx (Prod.ext hy rfl)
      rw [hd]
      refine TangleB.ne_smul_vertical (Or.inr ?_) r _
      have habs := hnear s t ht (hzone t hmid)
      have h1 : μ t * ((G (Real.smoothTransition s) t).2.1 + 1) < 1 / 2 := by
        calc μ t * ((G (Real.smoothTransition s) t).2.1 + 1)
            ≤ μ t * |(G (Real.smoothTransition s) t).2.1 + 1| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (hμ0 t)
          _ ≤ 1 * |(G (Real.smoothTransition s) t).2.1 + 1| :=
              mul_le_mul_of_nonneg_right (hμ1 t) (abs_nonneg _)
          _ < 1 / 2 := by rw [one_mul]; exact habs
      show ((0 : ℝ), (-1 : ℝ), (0 : ℝ)).2.1 +
        (μ t • (G (Real.smoothTransition s) t - ((0 : ℝ), (-1 : ℝ), (0 : ℝ)))).2.1 ≠ 0
      simp only [Prod.smul_snd, Prod.smul_fst, Prod.snd_sub, Prod.fst_sub, smul_eq_mul]
      have e : (-1 : ℝ) + μ t * ((G (Real.smoothTransition s) t).2.1 - -1) =
          -1 + μ t * ((G (Real.smoothTransition s) t).2.1 + 1) := by ring
      rw [e]
      linarith

end TangleB.Curve

namespace FramedTangleB

open GaussLinking

variable {a c : ℕ}

/-- The pairs of a point of a framed tangle and the framing vector there, for the arcs. -/
theorem mem_framing_arc (T : FramedTangleB a c) (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (T.arc i t, T.arcFrame i t) ∈ T.framing :=
  Or.inl ⟨i, t, ht, rfl⟩

/-- The pairs of a point of a framed tangle and the framing vector there, for the closed
components. -/
theorem mem_framing_circle (T : FramedTangleB a c) (j : Fin c) (t : ℝ) :
    (T.circle j t, T.circleFrame j t) ∈ T.framing :=
  Or.inr ⟨j, t, rfl⟩

/-- **Deforming the framing by a field on space.** Let `V (s, x)` be a smooth family of vector
fields on space.  Suppose that, for every time `s`, adding `V (s, ·)` to the framing of the framed
tangle `T` gives vectors that are nowhere tangent to `T`, that `V` vanishes on the planes of the
bottom and of the top face of the box, and that `V (0, ·)` vanishes on `T`.  Then `T` is fixed-end
isotopic to a framed tangle with the same underlying tangle whose framing is the framing of `T`
plus `V (1, ·)`. -/
theorem exists_fixedEndIsotopic_add_field (T : FramedTangleB a c)
    {V : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ} (hV : ContDiff ℝ ∞ V)
    (hnt : ∀ s, ∀ q ∈ T.orientedCarrier, ∀ q' ∈ T.framing, q.1 = q'.1 →
      ∀ r : ℝ, q'.2 + V (s, q.1) ≠ r • q.2)
    (hface : ∀ s x, x.2.2 = 0 ∨ x.2.2 = T.height → V (s, x) = 0)
    (h0 : ∀ q' ∈ T.framing, V (0, q'.1) = 0) :
    ∃ T' : FramedTangleB a c, T'.toTangleB = T.toTangleB ∧ T.FixedEndIsotopic T' ∧
      T'.framing = (fun q' => (q'.1, q'.2 + V (1, q'.1))) '' T.framing := by
  have hz0 : ∀ s i, V (s, T.arc i 0) = 0 := fun s i =>
    hface s _ (by
      rcases (T.arc_zero_mem i).2.2.2 with h | h
      · exact Or.inl h
      · exact Or.inr h)
  have hz1 : ∀ s i, V (s, T.arc i 1) = 0 := fun s i =>
    hface s _ (by
      rcases (T.arc_one_mem i).2.2.2 with h | h
      · exact Or.inl h
      · exact Or.inr h)
  let F : ℝ → FramedTangleB a c := fun s =>
    { T.toTangleB with
      arcFrame := fun i t => T.arcFrame i t + V (s, T.arc i t)
      circleFrame := fun j t => T.circleFrame j t + V (s, T.circle j t)
      arcFrame_not_tangent := fun i t ht r => by
        have := hnt s _ (T.toTangleB.mem_orientedCarrier_arc i ht one_pos) _
          (T.mem_framing_arc i ht) rfl r
        simpa only [one_smul] using this
      arcFrame_zero := fun i => by
        show T.arcFrame i 0 + V (s, T.arc i 0) = _
        rw [hz0, add_zero, T.arcFrame_zero]
      arcFrame_one := fun i => by
        show T.arcFrame i 1 + V (s, T.arc i 1) = _
        rw [hz1, add_zero, T.arcFrame_one]
      arcFrame_contDiff := fun i => (T.arcFrame_contDiff i).add
        (hV.comp (contDiff_const.prodMk (T.arc_contDiff i)))
      circleFrame_not_tangent := fun j t r => by
        have := hnt s _ (T.toTangleB.mem_orientedCarrier_circle j t one_pos) _
          (T.mem_framing_circle j t) rfl r
        simpa only [one_smul] using this
      circleFrame_periodic := fun j t => by
        show T.circleFrame j (t + 1) + V (s, T.circle j (t + 1)) = _
        rw [T.circleFrame_periodic j t, T.circle_periodic j t]
      circleFrame_contDiff := fun j => (T.circleFrame_contDiff j).add
        (hV.comp (contDiff_const.prodMk (T.circle_contDiff j))) }
  have hFA : ∀ s i t, (F s).arcFrame i t = T.arcFrame i t + V (s, T.arc i t) := fun _ _ _ => rfl
  have hFC : ∀ s j t, (F s).circleFrame j t = T.circleFrame j t + V (s, T.circle j t) :=
    fun _ _ _ => rfl
  refine ⟨F 1, rfl, ⟨F, ⟨TangleB.isSmoothFamily_const T.toTangleB, fun i => ?_, fun j => ?_⟩,
    TangleB.hasFixedEnds_const T.toTangleB, ?_, IsReparam.refl _⟩, ?_⟩
  · exact ((T.arcFrame_contDiff i).comp contDiff_snd).add
      (hV.comp (contDiff_fst.prodMk ((T.arc_contDiff i).comp contDiff_snd)))
  · exact ((T.circleFrame_contDiff j).comp contDiff_snd).add
      (hV.comp (contDiff_fst.prodMk ((T.circle_contDiff j).comp contDiff_snd)))
  · refine isReparam_of_eqOn rfl rfl (fun _ _ _ => rfl) (fun _ _ => rfl) (fun i t ht => ?_)
      (fun j t => ?_)
    · rw [hFA, h0 _ (T.mem_framing_arc i ht), add_zero]
    · rw [hFC, h0 _ (T.mem_framing_circle j t), add_zero]
  · ext q
    constructor
    · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
      · exact ⟨_, T.mem_framing_arc i ht, rfl⟩
      · exact ⟨_, T.mem_framing_circle j t, rfl⟩
    · rintro ⟨q', ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩, rfl⟩
      · exact Or.inl ⟨i, t, ht, rfl⟩
      · exact Or.inr ⟨j, t, rfl⟩

/-- **Framings of an arc with the same framing number are joined by a deformation.** Let `T` and
`T'` be two framed tangles with the same underlying tangle whose `i`-th arcs have the same framing
number.  Then there is a smooth family `G s` of fields along the `i`-th arc, nowhere tangent to
it and equal to `(0, -1, 0)` at its two end points, that starts as the framing of `T'` and ends as
the framing of `T`. -/
theorem exists_arcFrame_homotopy {T T' : FramedTangleB a c} (h : T.toTangleB = T'.toTangleB)
    (i : Fin a) (hfn : T.framingNumber i = T'.framingNumber i) :
    ∃ G : ℝ → ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℝ => G p.1 p.2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G 0 t = T'.arcFrame i t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G 1 t = T.arcFrame i t) ∧
      (∀ s, G s 0 = (0, -1, 0)) ∧ (∀ s, G s 1 = (0, -1, 0)) ∧
      ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, G s t ≠ r • deriv (T.arc i) t := by
  have harc : T'.arc i = T.arc i := congrArg (fun S : TangleB a c => S.arc i) h.symm
  have hτ : ContDiff ℝ ∞ (deriv (T.arc i)) := (contDiff_infty_iff_deriv.1 (T.arc_contDiff i)).2
  obtain ⟨k, G, hGs, hG0, hG1, hGz, hGo, hGnt⟩ :=
    TangleB.Curve.exists_frame_homotopy (τ := deriv (T.arc i)) (v := T.arcFrame i)
      (M := fun t => TangleB.cross (deriv (T.arc i) t) (T.arcFrame i t)) (w := T'.arcFrame i)
      hτ (T.arcFrame_contDiff i) (TangleB.Curve.contDiff_cross_comp hτ (T.arcFrame_contDiff i))
      (T'.arcFrame_contDiff i)
      (fun t ht => (TangleB.Curve.det3_cross_pos ((T.isFramedArc i).indep t ht)).ne')
      (fun t ht r => by
        have := T'.arcFrame_not_tangent i t ht r
        rwa [harc] at this)
      (by rw [T'.arcFrame_zero, T.arcFrame_zero]) (by rw [T'.arcFrame_one, T.arcFrame_one])
  -- the number of turns is zero
  have hle : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hGrev : ContDiff ℝ ∞ fun p : ℝ × ℝ => G (1 - p.1) p.2 :=
    hGs.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  have key : T'.framingNumber i = (T.twistArcs fun _ => k).framingNumber i := by
    refine framingNumber_eq_of_arc_family (T := T.twistArcs fun _ => k) (T' := T') (i := i)
      (i' := i) (γ := fun _ => T.arc i) (ν := fun u => G (1 - u))
      (((T.arc_contDiff i).of_le hle).comp contDiff_snd)
      (hGrev.of_le hle)
      (fun u _ => ?_) (fun t _ => rfl) (fun t _ => ?_) (fun t _ => (congrFun harc t).symm)
      (fun t ht => ?_)
    · have hT := T.isFramedArc i
      exact ⟨hT.injOn, fun t ht => (LinearIndependent.pair_iff' (T.arc_deriv_ne_zero i t ht)).2
          fun r hr => hGnt (1 - u) t ht r hr.symm,
        (hGz _).trans (T.arcFrame_zero i), (hGo _).trans (T.arcFrame_one i), hT.snd_zero,
        hT.snd_one, hT.abs_snd_lt, hT.eq_of_line⟩
    · show G (1 - 0) t = _
      rw [sub_zero, hG1 t]
      rfl
    · show G (1 - 1) t = _
      rw [sub_self, hG0 t ht]
  have hk : k = 0 := by
    rw [framingNumber_twistArcs, ← hfn] at key
    have e' : (k : ℝ) = 0 := by linarith
    exact_mod_cast e'
  refine ⟨G, hGs, hG0, fun t _ => ?_, fun s => (hGz s).trans (T.arcFrame_zero i),
    fun s => (hGo s).trans (T.arcFrame_one i), hGnt⟩
  rw [hG1 t, hk]
  simp

/-- **From deformations of the framing along the components to a field on space.** Let `T` and
`T'` be two framed tangles with the same underlying tangle, vertical near the end points of its
arcs, whose framings are `(0, -1, 0)` near these end points and whose corresponding arcs have the
same framing numbers; let the framings of the closed components be joined by smooth families
`Gc j s` of periodic fields that are nowhere tangent.  Then there is a smooth family `V (s, ·)` of
vector fields on space, vanishing outside a smaller box, such that the framing of `T` plus
`V (s, ·)` is nowhere tangent to the tangle at all times, is the framing of `T` at the time `0`
and the framing of `T'` at the time `1`. -/
theorem exists_field_of_homotopy {T T' : FramedTangleB a c} (h : T.toTangleB = T'.toTangleB)
    (hfn : ∀ i, T.framingNumber i = T'.framingNumber i) (hv : T'.toTangleB.HasVerticalEnds)
    {ε : ℝ} (hε : 0 < ε)
    (hcol : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ ε ∨ 1 - ε ≤ t →
      T.arcFrame i t = (0, -1, 0) ∧ T'.arcFrame i t = (0, -1, 0))
    (Gc : Fin c → ℝ → ℝ → ℝ × ℝ × ℝ) (hGc : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => Gc j p.1 p.2)
    (hGcper : ∀ j s, Function.Periodic (Gc j s) 1)
    (hGc0 : ∀ j t, Gc j 0 t = T.circleFrame j t) (hGc1 : ∀ j t, Gc j 1 t = T'.circleFrame j t)
    (hGcnt : ∀ j s t, ∀ r : ℝ, Gc j s t ≠ r • deriv (T'.circle j) t) :
    ∃ (ρ : ℝ) (V : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ), 0 < ρ ∧ ContDiff ℝ ∞ V ∧
      (∀ s x, x ∉ Ioo ρ (T'.width - ρ) ×ˢ (Ioo (-1 + ρ) (1 - ρ) ×ˢ Ioo ρ (T'.height - ρ)) →
        V (s, x) = 0) ∧
      (∀ s, ∀ q ∈ T'.orientedCarrier, ∀ q' ∈ T.framing, q.1 = q'.1 →
        ∀ r : ℝ, q'.2 + V (s, q.1) ≠ r • q.2) ∧
      (∀ q' ∈ T.framing, V (0, q'.1) = 0) ∧
      (fun q' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q'.1, q'.2 + V (1, q'.1))) '' T.framing =
        T'.framing := by
  have harc : ∀ i, T.arc i = T'.arc i := fun i => congrArg (fun S : TangleB a c => S.arc i) h
  have hcirc : ∀ j, T.circle j = T'.circle j := fun j =>
    congrArg (fun S : TangleB a c => S.circle j) h
  -- a uniform collar in which the arcs are vertical
  choose εv hεv hvert using hv
  obtain ⟨ε₀, hε₀, hε₀le⟩ := TangleB.exists_pos_forall_le_of_finite εv hεv
  have hε₁ : 0 < min ε ε₀ := lt_min hε hε₀
  -- the deformations of the framings of the arcs, constant near the end points
  have key : ∀ i, ∃ (δ : ℝ) (G' : ℝ → ℝ → ℝ × ℝ × ℝ), 0 < δ ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => G' p.1 p.2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G' 0 t = T.arcFrame i t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G' 1 t = T'.arcFrame i t) ∧
      (∀ s, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ δ ∨ 1 - δ ≤ t → G' s t = (0, -1, 0)) ∧
      ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, G' s t ≠ r • deriv (T'.arc i) t := by
    intro i
    obtain ⟨G, hGs, hG0, hG1, hGz, hGo, hGnt⟩ := exists_arcFrame_homotopy h.symm i (hfn i).symm
    have hzone : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ min ε ε₀ ∨ 1 - min ε ε₀ ≤ t →
        (t ≤ ε ∨ 1 - ε ≤ t) ∧ t ∈ Icc 0 (εv i) ∪ Icc (1 - εv i) 1 := by
      intro t ht hz
      have h1 := min_le_left ε ε₀
      have h2 := (min_le_right ε ε₀).trans (hε₀le i)
      rcases hz with hz | hz
      · exact ⟨Or.inl (by linarith), Or.inl ⟨ht.1, by linarith⟩⟩
      · exact ⟨Or.inr (by linarith), Or.inr ⟨by linarith, ht.2⟩⟩
    obtain ⟨δ, G', hδ, hG's, hG'0, hG'1, hG'e, hG'nt⟩ :=
      TangleB.Curve.exists_collar_homotopy (γ := T'.arc i) hGs hε₁
        (fun t ht hz => hvert i t (hzone t ht hz).2) hGz hGo
        (fun t ht hz => (hG0 t ht).trans (hcol i t ht (hzone t ht hz).1).1)
        (fun t ht hz => (hG1 t ht).trans (hcol i t ht (hzone t ht hz).1).2) hGnt
    exact ⟨δ, G', hδ, hG's, fun t ht => (hG'0 t ht).trans (hG0 t ht),
      fun t ht => (hG'1 t ht).trans (hG1 t ht), hG'e, hG'nt⟩
  choose δ G hδ hGs hG0 hG1 hGe hGnt using key
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ := TangleB.exists_pos_forall_le_of_finite δ hδ
  -- the field on space
  obtain ⟨ρ, V, hρ, hV, hVoff, hVa, hVc⟩ := T'.toTangleB.exists_field_of_displacement hδ₀
    (fun i s t => G i s t - G i 0 t) (fun j s t => Gc j s t - Gc j 0 t)
    (fun i => (hGs i).sub ((hGs i).comp (contDiff_const.prodMk contDiff_snd)))
    (fun j => (hGc j).sub ((hGc j).comp (contDiff_const.prodMk contDiff_snd)))
    (fun j s t => by
      show Gc j s (t + 1) - Gc j 0 (t + 1) = Gc j s t - Gc j 0 t
      rw [hGcper j s t, hGcper j 0 t])
    (fun i t _ => sub_self _) (fun j t => sub_self _)
    (fun i s t ht hz => by
      have hz' : t ≤ δ i ∨ 1 - δ i ≤ t :=
        hz.imp (fun h => h.trans (hδ₀le i)) fun h => by linarith [hδ₀le i]
      show G i s t - G i 0 t = 0
      rw [hGe i s t ht hz', hGe i 0 t ht hz', sub_self])
  have hVa' : ∀ s i, ∀ t ∈ Icc (0 : ℝ) 1, T.arcFrame i t + V (s, T'.arc i t) = G i s t := by
    intro s i t ht
    rw [hVa s i t ht, ← hG0 i t ht]
    abel
  have hVc' : ∀ s j t, T.circleFrame j t + V (s, T'.circle j t) = Gc j s t := by
    intro s j t
    rw [hVc s j t, ← hGc0 j t]
    abel
  refine ⟨ρ, V, hρ, hV, hVoff, ?_, ?_, ?_⟩
  · rintro s q (⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩) q'
      (⟨i', t', ht', rfl⟩ | ⟨j', t', rfl⟩) hqq r
    · simp only at hqq
      rw [harc] at hqq
      obtain ⟨rfl, rfl⟩ := T'.arc_injective _ _ _ ht _ ht' hqq
      simp only
      rw [hVa' s i t ht, smul_smul]
      exact hGnt i s t ht _
    · simp only at hqq
      rw [hcirc] at hqq
      exact absurd hqq (T'.arc_ne_circle i j' t ht t')
    · simp only at hqq
      rw [harc] at hqq
      exact absurd hqq.symm (T'.arc_ne_circle i' j t' ht' t)
    · simp only at hqq
      have e : T.circleFrame j' t' = T.circleFrame j t :=
        T.circleFrame_eq_of_circle_eq (hqq.symm.trans (congrFun (hcirc j) t).symm)
      simp only
      rw [e, hVc' s j t, smul_smul]
      exact hGcnt j s t _
  · rintro q' (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · simp only
      rw [harc, hVa 0 i t ht, sub_self]
    · simp only
      rw [hcirc, hVc 0 j t, sub_self]
  · ext q
    constructor
    · rintro ⟨q', ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩, rfl⟩
      · simp only
        rw [harc, hVa' 1 i t ht, hG1 i t ht]
        exact T'.mem_framing_arc i ht
      · simp only
        rw [hcirc, hVc' 1 j t, hGc1 j t]
        exact T'.mem_framing_circle j t
    · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
      · refine ⟨_, T.mem_framing_arc i ht, ?_⟩
        simp only
        rw [harc, hVa' 1 i t ht, hG1 i t ht]
      · refine ⟨_, T.mem_framing_circle j t, ?_⟩
        simp only
        rw [hcirc, hVc' 1 j t, hGc1 j t]

end FramedTangleB
