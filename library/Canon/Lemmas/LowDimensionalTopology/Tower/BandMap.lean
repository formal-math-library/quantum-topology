/-
Maps of the part without cusps that follow homotopies on the levels of the cusps.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.BoundaryPush
import Canon.Lemmas.LowDimensionalTopology.Tower.Frustum
import Canon.Lemmas.LowDimensionalTopology.Tower.Glue
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# Maps with bands at the levels

A map of a truncation and homotopies on its top levels make one map of a higher truncation: the
clamp below, the homotopies on the bands with the height as time.  After a push of the part without
cusps into the higher truncation this is a map of that part with boundedly many pieces, homotopic
to the map of the truncation through segments inside faces.

## Main results

* `LowDimensionalTopology.Tower.exists_levelBands`.
* `LowDimensionalTopology.Tower.exists_bandMap_of_push`, `LowDimensionalTopology.Tower.exists_bandMap`.
-/

open Set Diagram AbstractSimplicialComplex

noncomputable section

namespace LowDimensionalTopology.Tower

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {K : AbstractSimplicialComplex (Fin n)} {A : Finset (Fin n)} {Y : Set W} {N : ℕ}
  {Φ : (Fin n → ℝ) → W} {G : Fin n → (Fin n → ℝ) × ℝ → W} {c c' : ℝ}

/-- The truncations are closed. -/
theorem isClosed_truncation (K : AbstractSimplicialComplex (Fin n)) (A : Finset (Fin n)) (c : ℝ) :
    IsClosed (truncation K A c) := by
  refine (Set.Finite.isClosed_biUnion (toFinite K.faces) fun s _ => ?_).inter ?_
  · refine (isClosed_stdSimplex ℝ (Fin n)).inter ?_
    show IsClosed {x : Fin n → ℝ | ∀ i, i ∉ s → x i = 0}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply a) continuous_const

/-- **Homotopies on the levels extend a map of a truncation to a higher one**, starting from the
map after the clamp. -/
theorem exists_levelBands (hA : ∀ s ∈ K.faces, (s ∩ A).card ≤ 1) (hc0 : 0 < c) (hcc : c < c')
    (hc1 : c' < 1) (hΦc : ContinuousOn Φ (truncation K A c))
    (hΦm : MapsTo Φ (truncation K A c) Y) (hΦN : HasPiecesOn N Φ (truncation K A c))
    (hGc : ∀ a ∈ A, ContinuousOn (G a) ((truncation K A c ∩ {x | x a = c}) ×ˢ Icc 0 1))
    (hGm : ∀ a ∈ A, MapsTo (G a) ((truncation K A c ∩ {x | x a = c}) ×ˢ Icc 0 1) Y)
    (hGN : ∀ a ∈ A, HasPiecesOn N (G a) ((truncation K A c ∩ {x | x a = c}) ×ˢ Icc 0 1))
    (hG0 : ∀ a ∈ A, ∀ x ∈ truncation K A c ∩ {x | x a = c}, G a (x, 0) = Φ x) :
    ∃ (R : (Fin n → ℝ) → Fin n → ℝ) (band : ℝ × (Fin n → ℝ) → W),
      ContinuousOn R (truncation K A c') ∧ MapsTo R (truncation K A c') (truncation K A c) ∧
      (∀ x ∈ truncation K A c', ∀ i, x i = 0 → R x i = 0) ∧
      ContinuousOn band (Icc 0 1 ×ˢ truncation K A c') ∧
      MapsTo band (Icc 0 1 ×ˢ truncation K A c') Y ∧
      (∀ x ∈ truncation K A c', band (0, x) = Φ (R x)) ∧
      HasPiecesOn ((n + 1) * (N * (100 * (n + 1) ^ 4))) (fun x => band (1, x))
        (truncation K A c') ∧
      ∀ a ∈ A, ∀ x ∈ truncation K A c', x a = c' →
        band (1, x) =
          G a (c • Pi.single a (1 : ℝ) + ((1 - c) / (1 - c')) • (x - c' • Pi.single a 1), 1) := by
  classical
  obtain ⟨R, hRc, hRm, -, hRa, hR0, hRl, L, hL⟩ := exists_clamp K A hA hc0 hcc.le hc1
  let lvl : Fin n → (Fin n → ℝ) → ℝ := fun a x => (x a - c) / (c' - c)
  let band : ℝ × (Fin n → ℝ) → W := fun z =>
    if h : ∃ a ∈ A, c ≤ z.2 a then G h.choose (R z.2, z.1 * lvl h.choose z.2) else Φ (R z.2)
  let Z : Fin n → Set (Fin n → ℝ) := fun a => truncation K A c' ∩ {x | a ∈ A ∧ c ≤ x a}
  let Z₀ : Set (Fin n → ℝ) := truncation K A c' ∩ {x | ∀ a ∈ A, x a ≤ c}
  have hcov : truncation K A c' = Z₀ ∪ ⋃ a, Z a := by
    refine Subset.antisymm (fun x hx => ?_)
      (union_subset inter_subset_left (iUnion_subset fun a => inter_subset_left))
    by_cases h : ∀ a ∈ A, x a ≤ c
    · exact .inl ⟨hx, h⟩
    · push Not at h
      obtain ⟨a, ha, hax⟩ := h
      exact .inr (mem_iUnion.2 ⟨a, hx, ha, hax.le⟩)
  have hlevel : ∀ {a x}, x ∈ Z a → R x ∈ truncation K A c ∩ {y | y a = c} := fun {a x} hx =>
    ⟨hRm hx.1, hRa x hx.1 a hx.2.1 hx.2.2⟩
  have hspec : ∀ (t : ℝ) {a x}, x ∈ Z a → band (t, x) = G a (R x, t * lvl a x) := by
    intro t a x hx
    have h : ∃ a ∈ A, c ≤ x a := ⟨a, hx.2⟩
    have heq : h.choose = a := eq_of_weight_ne_zero hA hx.1.1 h.choose_spec.1 hx.2.1
      (hc0.trans_le h.choose_spec.2).ne' (hc0.trans_le hx.2.2).ne'
    simp only [band, dif_pos h, heq]
  have hspec0 : ∀ (t : ℝ) {x}, x ∈ Z₀ → band (t, x) = Φ (R x) := by
    intro t x hx
    by_cases h : ∃ a ∈ A, c ≤ x a
    · obtain ⟨a, ha, hax⟩ := h
      have hmem : x ∈ Z a := ⟨hx.1, ha, hax⟩
      rw [hspec t hmem, show lvl a x = 0 by simp [lvl, le_antisymm (hx.2 a ha) hax], mul_zero,
        hG0 a ha _ (hlevel hmem)]
    · simp only [band, dif_neg h]
  have hlvl : ∀ {a x}, x ∈ Z a → lvl a x ∈ Icc (0 : ℝ) 1 := fun {a x} hx =>
    ⟨div_nonneg (by linarith [hx.2.2]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hx.1.2 a hx.2.1])⟩
  have hmaps : ∀ a, MapsTo (fun z : ℝ × (Fin n → ℝ) => (R z.2, z.1 * lvl a z.2))
      (Icc 0 1 ×ˢ Z a) ((truncation K A c ∩ {y | y a = c}) ×ˢ Icc 0 1) := fun a z hz =>
    ⟨hlevel hz.2, mul_nonneg hz.1.1 (hlvl hz.2).1,
      mul_le_one₀ hz.1.2 (hlvl hz.2).1 (hlvl hz.2).2⟩
  have hclosed₀ : IsClosed Z₀ := by
    refine (isClosed_truncation K A c').inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply a) continuous_const
  have hclosed : ∀ a, IsClosed (Z a) := fun a => by
    by_cases ha : a ∈ A
    · simpa [Z, ha] using (isClosed_truncation K A c').inter
        (isClosed_le continuous_const (continuous_apply a))
    · simp [Z, ha]
  have hprod : Icc (0 : ℝ) 1 ×ˢ truncation K A c' = (Icc 0 1 ×ˢ Z₀) ∪ ⋃ a, Icc 0 1 ×ˢ Z a := by
    rw [hcov, prod_union, prod_iUnion]
  refine ⟨R, band, hRc, hRm, hR0, ?_, ?_, fun x hx => ?_, ?_, fun a ha x hx hxa => ?_⟩
  · rw [hprod]
    refine ContinuousOn.union_of_isClosed ?_ ((locallyFinite_of_finite _).continuousOn_iUnion
      (fun a => isClosed_Icc.prod (hclosed a)) fun a => ?_) (isClosed_Icc.prod hclosed₀)
      (isClosed_iUnion_of_finite fun a => isClosed_Icc.prod (hclosed a))
    · refine ContinuousOn.congr ?_ fun z hz => hspec0 z.1 hz.2
      exact (hΦc.comp hRc hRm).comp continuous_snd.continuousOn fun z hz => hz.2.1
    · rcases (Z a).eq_empty_or_nonempty with h | ⟨x, hx⟩
      · simp [h]
      refine ContinuousOn.congr ?_ fun z hz => hspec z.1 hz.2
      refine (hGc a hx.2.1).comp ((hRc.comp continuous_snd.continuousOn fun z hz => hz.2.1).prodMk
        ?_) (hmaps a)
      fun_prop
  · rw [hprod]
    rintro z (hz | hz)
    · rw [show z = (z.1, z.2) from rfl, hspec0 z.1 hz.2]
      exact hΦm (hRm hz.2.1)
    · obtain ⟨a, hz⟩ := mem_iUnion.1 hz
      rw [show z = (z.1, z.2) from rfl, hspec z.1 hz.2]
      exact hGm a hz.2.2.1 (hmaps a hz)
  · rw [hcov] at hx
    rcases hx with hx | hx
    · exact hspec0 0 hx
    · obtain ⟨a, hx⟩ := mem_iUnion.1 hx
      rw [hspec 0 hx, zero_mul]
      exact hG0 a hx.2.1 _ (hlevel hx)
  · have hRp : HasPiecesOn (100 * (n + 1) ^ 4) R (truncation K A c') := ⟨L, hL⟩
    rw [hcov]
    refine ((((hΦN.comp (hRp.mono_set inter_subset_left) fun x hx => hRm hx.1).congr
      fun x hx => (hspec0 1 hx).symm)).union (HasPiecesOn.iUnion (K := N * (100 * (n + 1) ^ 4))
        fun a => ?_)).mono (le_of_eq (by ring))
    by_cases ha : a ∈ A
    · let lin : (Fin n → ℝ) →ᵃ[ℝ] ℝ := (c' - c)⁻¹ •
        ((LinearMap.proj a).toAffineMap - AffineMap.const ℝ (Fin n → ℝ) c)
      have hlin : ∀ x, lin x = lvl a x := fun x => by
        simp [lin, lvl, div_eq_inv_mul]
      have hpair : HasPiecesOn (100 * (n + 1) ^ 4) (fun x => (R x, lvl a x)) (Z a) := by
        refine ⟨fun i => (L i).prod lin, fun x hx => ?_⟩
        obtain ⟨i, hi⟩ := hL x hx.1
        exact ⟨i, by simp [hi, hlin]⟩
      exact ((hGN a ha).comp hpair fun x hx => ⟨hlevel hx, hlvl hx⟩).congr
        fun x hx => by simp [hspec 1 hx]
    · refine ⟨fun _ => AffineMap.const ℝ (Fin n → ℝ) 0, fun x hx => absurd hx.2.1 ha⟩
  · have hxZ : x ∈ Z a := ⟨hx, ha, hxa ▸ hcc.le⟩
    rw [hspec 1 hxZ, hRl x hx a ha hxa, show lvl a x = 1 by simp [lvl, hxa, sub_ne_zero.2 hcc.ne'],
      one_mul]

/-- The bound on the pieces of a band map after a push. -/
theorem bandMap_bound (n N : ℕ) :
    (n + 1) * (N * (100 * (n + 1) ^ 4)) * iteratedExp 4 (n + 4) ≤ iteratedExp 6 (n + N + 4) := by
  set x := n + N + 4
  have hx : 0 < x := by omega
  have h1 : 100 * (n + 1) ^ 5 ≤ iteratedExp 2 x := by
    rw [iteratedExp_succ, iteratedExp_succ, iteratedExp_zero]
    have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    calc 100 * (n + 1) ^ 5 ≤ 2 ^ 7 * (2 ^ n) ^ 5 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hn 5)
      _ = 2 ^ (7 + n * 5) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ 2 ^ x := by
        refine Nat.pow_le_pow_right two_pos ?_
        have h : n + 1 ≤ 2 ^ n := hn
        calc 7 + n * 5 ≤ (n + 1) * 2 ^ 4 := by omega
          _ ≤ 2 ^ n * 2 ^ 4 := Nat.mul_le_mul_right _ h
          _ = 2 ^ (n + 4) := (pow_add 2 n 4).symm
          _ ≤ 2 ^ x := Nat.pow_le_pow_right two_pos (by omega)
  have h2 := iteratedExp_mul_le hx h1 ((by omega : N ≤ x).trans (self_le_iteratedExp 2 x))
  calc (n + 1) * (N * (100 * (n + 1) ^ 4)) * iteratedExp 4 (n + 4)
      = 100 * (n + 1) ^ 5 * N * iteratedExp 4 (n + 4) := by ring
    _ ≤ iteratedExp 6 x := iteratedExp_mul_le hx h2 (iteratedExp_mono_right 4 (by omega))

/-- **The map of the part without cusps** that follows a map of the truncation and homotopies on
the levels through a push, homotopic to the map of the truncation. -/
theorem exists_bandMap_of_push (hA : ∀ s ∈ K.faces, (s ∩ A).card ≤ 1) (hc0 : 0 < c) (hcc : c < c')
    (hc1 : c' < 1) (hΦc : ContinuousOn Φ (truncation K A c))
    (hΦm : MapsTo Φ (truncation K A c) Y) (hΦN : HasPiecesOn N Φ (truncation K A c))
    (hGc : ∀ a ∈ A, ContinuousOn (G a) ((truncation K A c ∩ {x | x a = c}) ×ˢ Icc 0 1))
    (hGm : ∀ a ∈ A, MapsTo (G a) ((truncation K A c ∩ {x | x a = c}) ×ˢ Icc 0 1) Y)
    (hGN : ∀ a ∈ A, HasPiecesOn N (G a) ((truncation K A c ∩ {x | x a = c}) ×ˢ Icc 0 1))
    (hG0 : ∀ a ∈ A, ∀ x ∈ truncation K A c ∩ {x | x a = c}, G a (x, 0) = Φ x)
    {π : (Fin n → ℝ) → Fin n → ℝ}
    (hπc : ContinuousOn π (K.stdRealization ∩ {x | ∀ a ∈ A, x a = 0}))
    (hπm : MapsTo π (K.stdRealization ∩ {x | ∀ a ∈ A, x a = 0}) (truncation K A c'))
    (hπN : HasPiecesOn (iteratedExp 4 (n + 4)) π (K.stdRealization ∩ {x | ∀ a ∈ A, x a = 0}))
    (hπ0 : ∀ x ∈ K.stdRealization ∩ {x | ∀ a ∈ A, x a = 0}, ∀ i ∉ A, x i = 0 → π x i = 0)
    (hπl : ∀ s ∈ K.faces, Disjoint s A → ∀ a ∈ A, insert a s ∈ K.faces → ∀ x ∈ closedFace s,
      π x = c' • Pi.single a (1 : ℝ) + (1 - c') • x) :
    ∃ F : (Fin n → ℝ) → W,
      ContinuousOn F (K.stdRealization ∩ {x | ∀ a ∈ A, x a = 0}) ∧
      MapsTo F (K.stdRealization ∩ {x | ∀ a ∈ A, x a = 0}) Y ∧
      HasPiecesOn (iteratedExp 6 (n + N + 4)) F (K.stdRealization ∩ {x | ∀ a ∈ A, x a = 0}) ∧
      (∀ s ∈ K.faces, Disjoint s A → ∀ a ∈ A, insert a s ∈ K.faces → ∀ x ∈ closedFace s,
        F x = G a (c • Pi.single a (1 : ℝ) + (1 - c) • x, 1)) ∧
      ∃ H : ℝ × (Fin n → ℝ) → W,
        ContinuousOn H (Icc 0 1 ×ˢ (K.stdRealization ∩ {x | ∀ a ∈ A, x a = 0})) ∧
        MapsTo H (Icc 0 1 ×ˢ (K.stdRealization ∩ {x | ∀ a ∈ A, x a = 0})) Y ∧
        ∀ x ∈ K.stdRealization ∩ {x | ∀ a ∈ A, x a = 0}, H (0, x) = Φ x ∧ H (1, x) = F x := by
  classical
  obtain ⟨R, band, hRc, hRm, hR0, hbc, hbm, hb0, hbN, hbl⟩ :=
    exists_levelBands hA hc0 hcc hc1 hΦc hΦm hΦN hGc hGm hGN hG0
  set P := K.stdRealization ∩ {x : Fin n → ℝ | ∀ a ∈ A, x a = 0}
  -- the point at the end of the segments, and its normalised part off `A`
  let y : (Fin n → ℝ) → Fin n → ℝ := fun x => R (π x)
  let p : (Fin n → ℝ) → Fin n → ℝ := fun x =>
    (1 - ∑ a ∈ A, y x a)⁻¹ • fun i => if i ∈ A then 0 else y x i
  have hyc : ContinuousOn y P := hRc.comp hπc hπm
  have hym : MapsTo y P (truncation K A c) := hRm.comp hπm
  have hy0 : ∀ x ∈ P, ∀ i ∉ A, x i = 0 → y x i = 0 := fun x hx i hi h =>
    hR0 _ (hπm hx) i (hπ0 x hx i hi h)
  have hsum : ∀ x ∈ P, 0 < 1 - ∑ a ∈ A, y x a := fun x hx => by
    have hy := hym hx
    suffices ∑ a ∈ A, y x a ≤ c by linarith
    by_cases h : ∃ a ∈ A, y x a ≠ 0
    · obtain ⟨a, ha, h⟩ := h
      rw [Finset.sum_eq_single_of_mem a ha fun a' ha' hne => by
        by_contra h'
        exact hne (eq_of_weight_ne_zero hA hy.1 ha' ha h' h)]
      exact hy.2 a ha
    · push Not at h
      rw [Finset.sum_eq_zero h]
      exact hc0.le
  have hpc : ContinuousOn p P := by
    have hi : ∀ i, ContinuousOn (fun x => y x i) P := fun i => continuousOn_pi.1 hyc i
    refine ((continuousOn_const.sub (continuousOn_finsetSum _ fun a _ => hi a)).inv₀
      fun x hx => (hsum x hx).ne').smul (continuousOn_pi.2 fun i => ?_)
    by_cases h : i ∈ A <;> simp [h, hi i, continuousOn_const]
  have hseg : ∀ x ∈ P, ∀ u ∈ Icc (0 : ℝ) 1,
      (1 - u) • x + u • p x ∈ truncation K A c ∧ (1 - u) • p x + u • y x ∈ truncation K A c := by
    intro x hx u hu
    obtain ⟨F, hF, hnn, hs1, hz⟩ := mem_stdRealization_iff.1 hx.1
    obtain ⟨F', hF', hnn', hs1', hz'⟩ := mem_stdRealization_iff.1 (hym hx).1
    have hσ := hsum x hx
    have hpA : ∀ a ∈ A, p x a = 0 := fun a ha => by simp [p, ha]
    have hpnn : ∀ i, 0 ≤ p x i := fun i => by
      by_cases h : i ∈ A <;> simp [p, h, hσ.le, hnn' i, mul_nonneg]
    have hpsum : ∑ i, p x i = 1 := by
      have h := Finset.sum_add_sum_compl A (y x)
      rw [hs1'] at h
      simp only [p, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_ite,
        Finset.sum_const_zero,
        zero_add]
      rw [show (Finset.univ.filter fun i => i ∉ A) = Aᶜ by ext; simp,
        show ∑ i ∈ Aᶜ, y x i = 1 - ∑ a ∈ A, y x a by linarith, inv_mul_cancel₀ hσ.ne']
    refine ⟨⟨mem_stdRealization_iff.2 ⟨F, hF, fun i => ?_, ?_, fun i hi => ?_⟩, fun a ha => ?_⟩,
      ⟨mem_stdRealization_iff.2 ⟨F', hF', fun i => ?_, ?_, fun i hi => ?_⟩, fun a ha => ?_⟩⟩
    · simpa using add_nonneg (mul_nonneg (sub_nonneg.2 hu.2) (hnn i)) (mul_nonneg hu.1 (hpnn i))
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hs1, hpsum]
    · by_cases h : i ∈ A
      · simp [hz i hi, hpA i h]
      · simp [hz i hi, p, h, hy0 x hx i h (hz i hi)]
    · simp [hx.2 a ha, hpA a ha, hc0.le]
    · simpa using add_nonneg (mul_nonneg (sub_nonneg.2 hu.2) (hpnn i)) (mul_nonneg hu.1 (hnn' i))
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hs1', hpsum]
    · by_cases h : i ∈ A <;> simp [p, h, hz' i hi]
    · simpa [hpA a ha] using (mul_le_of_le_one_left (hnn' a) hu.2).trans ((hym hx).2 a ha)
  -- the homotopy
  let clip : ℝ → ℝ := fun u => max 0 (min 1 u)
  have hclip : ∀ u, clip u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let z : ℝ × (Fin n → ℝ) → Fin n → ℝ := fun q =>
    if 3 * q.1 ≤ 1 then (1 - clip (3 * q.1)) • q.2 + clip (3 * q.1) • p q.2
    else (1 - clip (3 * q.1 - 1)) • p q.2 + clip (3 * q.1 - 1) • y q.2
  have hzm : MapsTo z (univ ×ˢ P) (truncation K A c) := fun q hq => by
    simp only [z]
    split_ifs
    · exact (hseg q.2 hq.2 _ (hclip _)).1
    · exact (hseg q.2 hq.2 _ (hclip _)).2
  have hsndc : ∀ {f : (Fin n → ℝ) → Fin n → ℝ} {S : Set (ℝ × (Fin n → ℝ))}, ContinuousOn f P →
      S ⊆ univ ×ˢ P → ContinuousOn (fun q : ℝ × (Fin n → ℝ) => f q.2) S := fun hf hS =>
    hf.comp continuous_snd.continuousOn fun q hq => (hS hq).2
  have hzc : ContinuousOn z (univ ×ˢ P) := by
    refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
    · have h3 : 3 * q.1 = 1 :=
        frontier_le_subset_eq (continuous_const.mul continuous_fst) continuous_const hq.2
      simp [clip, h3]
    · exact ((by fun_prop : Continuous fun q : ℝ × (Fin n → ℝ) => (1 - clip (3 * q.1))).continuousOn
        |>.smul continuous_snd.continuousOn).add
        ((by fun_prop : Continuous fun q : ℝ × (Fin n → ℝ) => clip (3 * q.1)).continuousOn
          |>.smul (hsndc hpc inter_subset_left))
    · exact ((by fun_prop : Continuous fun q : ℝ × (Fin n → ℝ) =>
          (1 - clip (3 * q.1 - 1))).continuousOn |>.smul (hsndc hpc inter_subset_left)).add
        ((by fun_prop : Continuous fun q : ℝ × (Fin n → ℝ) => clip (3 * q.1 - 1)).continuousOn
          |>.smul (hsndc hyc inter_subset_left))
  let H : ℝ × (Fin n → ℝ) → W := fun q =>
    if 3 * q.1 ≤ 2 then Φ (z q) else band (clip (3 * q.1 - 2), π q.2)
  refine ⟨fun x => band (1, π x), ?_, fun x hx => hbm ⟨⟨zero_le_one, le_rfl⟩, hπm hx⟩,
    ((hbN.comp hπN hπm).mono (bandMap_bound n N)), ?_, H, ?_, ?_, fun x hx => ⟨?_, ?_⟩⟩
  · exact hbc.comp (continuousOn_const.prodMk hπc) fun x hx => ⟨⟨zero_le_one, le_rfl⟩, hπm hx⟩
  · intro s hs hd a ha has x hx
    have hxa : x a = 0 := hx.2 a fun h => (Finset.disjoint_left.1 hd h) ha
    have hxP : x ∈ P := ⟨mem_iUnion₂.2 ⟨s, hs, hx⟩,
      fun b hb => hx.2 b fun h => (Finset.disjoint_left.1 hd h) hb⟩
    have hπx := hπl s hs hd a ha has x hx
    simp only [hbl a ha _ (hπm hxP) (by simp [hπx, hxa])]
    rw [hπx, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ (by linarith)]
  · refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
    · have h3 : 3 * q.1 = 2 :=
        frontier_le_subset_eq (continuous_const.mul continuous_fst) continuous_const hq.2
      have hx := hq.1.2
      simp [z, clip, h3, hb0 _ (hπm hx), y, show ¬ (2 : ℝ) ≤ 1 by norm_num,
        show (2 : ℝ) - 1 = 1 by norm_num]
    · exact (hΦc.comp hzc hzm).mono fun q hq => ⟨mem_univ _, hq.1.2⟩
    · refine hbc.comp (((by fun_prop : Continuous fun q : ℝ × (Fin n → ℝ) =>
        clip (3 * q.1 - 2)).continuousOn).prodMk
        (hπc.comp continuous_snd.continuousOn fun q hq => hq.1.2)) fun q hq => ⟨hclip _, hπm hq.1.2⟩
  · intro q hq
    simp only [H]
    split_ifs
    · exact hΦm (hzm ⟨mem_univ _, hq.2⟩)
    · exact hbm ⟨hclip _, hπm hq.2⟩
  · simp [H, z, clip]
  · norm_num [H, clip]

/-- **The band map.**  A map of a truncation and homotopies on its top levels give a map of the
part without cusps that follows the homotopies' ends on the faces under cusps and is homotopic to
the map of the truncation. -/
theorem exists_bandMap (K : AbstractSimplicialComplex (Fin n)) (A : Finset (Fin n))
    (hA : ∀ s ∈ K.faces, (s ∩ A).card ≤ 1)
    (huniq : ∀ s ∈ K.faces, Disjoint s A → ∀ a ∈ A, ∀ b ∈ A,
      insert a s ∈ K.faces → insert b s ∈ K.faces → a = b) (hc : c ∈ Ioo (0 : ℝ) 1)
    (hΦc : ContinuousOn Φ (truncation K A c)) (hΦm : MapsTo Φ (truncation K A c) Y)
    (hΦN : HasPiecesOn N Φ (truncation K A c))
    (hGc : ∀ a ∈ A, ContinuousOn (G a) ((truncation K A c ∩ {x | x a = c}) ×ˢ Icc 0 1))
    (hGm : ∀ a ∈ A, MapsTo (G a) ((truncation K A c ∩ {x | x a = c}) ×ˢ Icc 0 1) Y)
    (hGN : ∀ a ∈ A, HasPiecesOn N (G a) ((truncation K A c ∩ {x | x a = c}) ×ˢ Icc 0 1))
    (hG0 : ∀ a ∈ A, ∀ x ∈ truncation K A c ∩ {x | x a = c}, G a (x, 0) = Φ x) :
    let P₀ := K.stdRealization ∩ {x | ∀ a ∈ A, x a = 0}
    ∃ F : (Fin n → ℝ) → W, ContinuousOn F P₀ ∧ MapsTo F P₀ Y ∧
      HasPiecesOn (iteratedExp 6 (n + N + 4)) F P₀ ∧
      (∀ s ∈ K.faces, Disjoint s A → ∀ a ∈ A, insert a s ∈ K.faces → ∀ x ∈ closedFace s,
        F x = G a (c • Pi.single a (1 : ℝ) + (1 - c) • x, 1)) ∧
      ∃ H : ℝ × (Fin n → ℝ) → W, ContinuousOn H (Icc 0 1 ×ˢ P₀) ∧
        MapsTo H (Icc 0 1 ×ˢ P₀) Y ∧ ∀ x ∈ P₀, H (0, x) = Φ x ∧ H (1, x) = F x := by
  obtain ⟨hc0, hc1⟩ := hc
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · refine exists_bandMap_of_push hA hc0 (show c < (1 + c) / 2 by linarith) (by linarith) hΦc hΦm
      hΦN hGc hGm hGN hG0 (π := id) continuousOn_id (fun x hx => ⟨hx.1, by simp⟩) ?_ ?_ ?_
    · exact (hasPiecesOn_affine (AffineMap.id ℝ (Fin n → ℝ)) _).mono
        ((show 1 ≤ n + 4 by omega).trans (self_le_iteratedExp 4 _))
    · exact fun _ _ _ _ h => h
    · simp
  obtain ⟨π, hπc, hπm, hπN, hπ⟩ := exists_boundaryPush K A huniq (c := (1 + c) / 2)
    ⟨by linarith, by linarith⟩
  refine exists_bandMap_of_push hA hc0 (show c < (1 + c) / 2 by linarith) (by linarith) hΦc hΦm
    hΦN hGc hGm hGN hG0 hπc hπm hπN (fun x hx => (hπ x hx a₀ ha₀).2.2) ?_
  intro s hs hd a ha has x hx
  exact (hπ x ⟨mem_iUnion₂.2 ⟨s, hs, hx⟩, fun b hb => hx.2 b fun h =>
    (Finset.disjoint_left.1 hd h) hb⟩ a ha).1 ⟨s, hs, hd, has, hx⟩

end LowDimensionalTopology.Tower
