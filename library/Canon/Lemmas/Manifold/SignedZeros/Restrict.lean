/-
The signed number of zeros on smaller sets and after a change of the time.
-/
import Canon.Lemmas.Manifold.SignedZeros.Homotopy

/-!
# Zeros on smaller sets and in another time

## Main results

* `SignedZeros.HasZeroNumber.congr`: the number depends only on the values of the map.
* `SignedZeros.HasZeroNumber.isCompact`: the zeros form a compact set.
* `SignedZeros.IsOrientedAtlas.hasZeroNumber_of_subset`: the number depends only on the map near its
  zeros.
* `SignedZeros.IsOrientedAtlas.hasZeroNumber_comp_affine`: on the product with a line it does not
  change under affine maps of the line.
-/

open Set

noncomputable section

namespace SignedZeros

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : X → OpenPartialHomeomorph X E} {V W : Set X} {f g : X → E} {n : ℤ}

/-- The number of zeros depends only on the values of the map. -/
theorem HasZeroNumber.congr (h : HasZeroNumber κ V f n) (hfg : EqOn f g V) :
    HasZeroNumber κ V g n := by
  obtain ⟨K, ε, hK, hKV, hz, hε, hn⟩ := h
  exact ⟨K, ε, hK, hKV, fun x hx h0 => hz x hx ((hfg hx).trans h0), hε, fun G hG hGr hGg =>
    hn G hG hGr fun x hx => by rw [hfg (hKV hx)]; exact hGg x hx⟩

/-- The zeros form a compact set. -/
theorem HasZeroNumber.isCompact [T2Space X] (h : HasZeroNumber κ V f n) (hf : ContinuousOn f V) :
    IsCompact (V ∩ f ⁻¹' {0}) := by
  obtain ⟨K, -, hK, hKV, hKz, -⟩ := h
  have h1 : V ∩ f ⁻¹' {0} = K ∩ f ⁻¹' {0} :=
    Subset.antisymm (fun x hx => ⟨interior_subset (hKz x hx.1 hx.2), hx.2⟩)
      (inter_subset_inter_left _ hKV)
  rw [h1]
  exact hK.of_isClosed_subset ((hf.mono hKV).preimage_isClosed_of_isClosed hK.isClosed
    isClosed_singleton) inter_subset_left

variable [FiniteDimensional ℝ E] [T2Space X] (hκ : IsOrientedAtlas κ)
include hκ

/-- The number of zeros depends only on the map near the zeros. -/
theorem IsOrientedAtlas.hasZeroNumber_of_subset (hV : IsOpen V) (hW : IsOpen W)
    (hf : ContinuousOn f V) (hg : ContinuousOn g W) (h : HasZeroNumber κ V f n)
    (hfW : ∀ x ∈ V, f x = 0 → x ∈ W) (hgV : ∀ x ∈ W, g x = 0 → x ∈ V) (hfg : EqOn f g (V ∩ W)) :
    HasZeroNumber κ W g n := by
  -- a constant homotopy on smaller sets
  have key : ∀ {U U' : Set X} {f : X → E}, IsOpen U → IsOpen U' → ContinuousOn f (U ∪ U') →
      IsCompact ((U ∪ U') ∩ f ⁻¹' {0}) → (∀ x ∈ U ∪ U', f x = 0 → x ∈ U ∩ U') →
      HasZeroNumber κ U f n → HasZeroNumber κ U' f n := fun {U U' f} hU hU' hf hc hz h => by
    let Ω : Set (ℝ × X) := {q | q.1 < 1 ∧ q.2 ∈ U} ∪ {q | 0 < q.1 ∧ q.2 ∈ U'}
    have hΩ : IsOpen Ω := ((isOpen_Iio.preimage continuous_fst).inter
      (hU.preimage continuous_snd)).union ((isOpen_Ioi.preimage continuous_fst).inter
        (hU'.preimage continuous_snd))
    have hΩU : ∀ q ∈ Ω, q.2 ∈ U ∪ U' := fun q hq => hq.imp And.right And.right
    have h1 := hκ.hasZeroNumber_of_homotopy (F := fun _ => f) (n := n) hΩ
      (hf.comp continuousOn_snd hΩU) ?_ (by simpa [Ω] using h)
    · simpa [Ω] using h1
    · convert (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hc using 1
      ext q
      refine ⟨fun hq => ⟨hq.2.1, hΩU q hq.1, hq.2.2⟩, fun hq => ⟨?_, hq.1, hq.2.2⟩⟩
      have h2 := hz q.2 hq.2.1 hq.2.2
      rcases lt_or_ge q.1 1 with h3 | h3
      · exact .inl ⟨h3, h2.1⟩
      · exact .inr ⟨one_pos.trans_le h3, h2.2⟩
  have hc := h.isCompact hf
  have h1 : HasZeroNumber κ (V ∩ W) f n := by
    refine key hV (hV.inter hW) (by rwa [union_eq_left.2 inter_subset_left])
      (by rwa [union_eq_left.2 inter_subset_left]) (fun x hx h0 => ?_) h
    rw [union_eq_left.2 inter_subset_left] at hx
    exact ⟨hx, hx, hfW x hx h0⟩
  have h2 : HasZeroNumber κ (V ∩ W) g n := h1.congr hfg
  have h3 : W ∩ g ⁻¹' {0} = V ∩ W ∩ g ⁻¹' {0} :=
    Subset.antisymm (fun x hx => ⟨⟨hgV x hx.1 hx.2, hx.1⟩, hx.2⟩)
      (inter_subset_inter_left _ inter_subset_right)
  refine key (hV.inter hW) hW (by rwa [union_eq_right.2 inter_subset_right]) ?_
    (fun x hx h0 => ?_) h2
  · rw [union_eq_right.2 inter_subset_right, h3]
    exact h2.isCompact (hg.mono inter_subset_right)
  · rw [union_eq_right.2 inter_subset_right] at hx
    exact ⟨⟨hgV x hx h0, hx⟩, hx⟩

omit hκ [T2Space X] in
/-- On the product with a line the number of zeros does not change under affine maps of the line. -/
theorem IsOrientedAtlas.hasZeroNumber_comp_affine [T2Space X]
    {κ : ℝ × X → OpenPartialHomeomorph (ℝ × X) E} (hκ : IsOrientedAtlas κ) {V : Set (ℝ × X)}
    {f : ℝ × X → E} (hV : IsOpen V) (hf : ContinuousOn f V) (h : HasZeroNumber κ V f n) {a b : ℝ}
    (ha : 0 < a) : HasZeroNumber κ ((fun q : ℝ × X => (a * q.1 + b, q.2)) ⁻¹' V)
      (fun q => f (a * q.1 + b, q.2)) n := by
  let A (t : ℝ) : ℝ := 1 + t * (a - 1)
  have hA : ∀ t ∈ Icc (0 : ℝ) 1, 0 < A t := fun t ht => by
    have h1 : A t = (1 - t) + t * a := by simp only [A]; ring
    rw [h1]
    rcases ht.1.eq_or_lt with h2 | h2
    · rw [← h2]; simp
    · nlinarith [ht.2, mul_pos h2 ha]
  let G : ℝ × ℝ × X → ℝ × X := fun r => (A r.1 * r.2.1 + r.1 * b, r.2.2)
  have hG : Continuous G := by fun_prop
  have h1 := hκ.hasZeroNumber_of_homotopy (F := fun t q => f (A t * q.1 + t * b, q.2)) (n := n)
    (hV.preimage hG) (hf.comp hG.continuousOn fun q hq => hq) ?_ (by simpa [A, G] using h)
  · show HasZeroNumber κ {q | (a * q.1 + b, q.2) ∈ V} _ n
    simpa [A, G] using h1
  · have h2 : ContinuousOn (fun r : ℝ × ℝ × X => (r.1, (r.2.1 - r.1 * b) / A r.1, r.2.2))
        (Icc 0 1 ×ˢ (V ∩ f ⁻¹' {0})) := by
      refine continuousOn_fst.prodMk (ContinuousOn.prodMk (ContinuousOn.div (by fun_prop)
        (by fun_prop) fun r hr => (hA r.1 hr.1).ne') (by fun_prop))
    convert ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (h.isCompact hf)).image_of_continuousOn
      h2 using 1
    ext ⟨t, s, x⟩
    constructor
    · rintro ⟨hq, ht, h0⟩
      refine ⟨(t, G (t, s, x)), ⟨ht, hq, h0⟩, ?_⟩
      have := (hA t ht).ne'
      simp only [G, Prod.mk.injEq, true_and, and_true]
      field_simp
      ring
    · rintro ⟨⟨t', s', x'⟩, ⟨ht, hq, h0⟩, he⟩
      obtain ⟨rfl, rfl, rfl⟩ : t' = t ∧ (s' - t' * b) / A t' = s ∧ x' = x := by simpa using he
      have h3 : G (t', (s' - t' * b) / A t', x') = (s', x') := by
        have := (hA t' ht).ne'
        simp only [G, Prod.mk.injEq, and_true]
        field_simp
        ring
      exact ⟨by rw [mem_preimage, h3]; exact hq, ht, by
        show f (G (t', (s' - t' * b) / A t', x')) = 0
        rw [h3]; exact h0⟩

end SignedZeros
