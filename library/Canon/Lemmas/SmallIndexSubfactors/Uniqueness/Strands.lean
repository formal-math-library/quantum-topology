import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.RowFrame

/-!
# Pairs of strands of two frames along one graph

Two λ-lattices with frames of one row along the same graph pair their products of partial
isometries along the paths from the base. The spans of these pairs are closed under products and
adjoints, project onto the two rows, have equal traces and contain the pairs of the Jones
projections.

## Main definitions

* `SmallIndexSubfactors.IsStrand F F' a j z`: the pair of products along a path.
* `SmallIndexSubfactors.pairSpan F F' j`: the span of the products `s * star t` of two strands.

## Main results

* `SmallIndexSubfactors.mul_mem_pairSpan`, `SmallIndexSubfactors.pairSpan_mono`,
  `SmallIndexSubfactors.tr_eq_of_mem_pairSpan`, `SmallIndexSubfactors.exists_fst_pairSpan`,
  `SmallIndexSubfactors.e_mem_pairSpan`.
-/

noncomputable section

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅} {i : ℕ} {G : GradedShape}

namespace RowFrame

variable (F : RowFrame L i G)

/-- A corner of the next level between two vertices is a multiple of the edge between them, and
vanishes if there is none. -/
theorem corner_eq {a b : G.V} {j : ℕ} (ha : G.At a j) (hb : G.At b (j + 1)) {z : 𝔄}
    (hz : z ∈ L.alg i (i + (j + 1))) (hl : F.proj a j * z = z)
    (hr : z * F.proj b (j + 1) = z) :
    z = if G.adj a b then
        (L.tr (star (F.hop a b j) * z) / L.tr (F.proj b (j + 1))) • F.hop a b j
      else 0 := by
  have key : z = ∑ c, (if G.adj a c then F.hop a c j * star (F.hop a c j) * z else 0) := by
    conv_lhs => rw [← hl, ← F.sum_hop a j ha, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  conv_lhs => rw [key]
  rw [Finset.sum_eq_single b]
  · split_ifs with hab
    · have hs := F.eq_smul_proj hb (mul_mem (star_mem (F.hop_mem a b j hab ha)) hz)
        (by rw [← mul_assoc, F.proj_mul_star_hop hab ha]) (by rw [mul_assoc, hr])
      rw [mul_assoc]
      conv_lhs => rw [hs, mul_smul_comm, F.hop_mul_proj hab ha]
    · rfl
  · intro c _ hc
    split_ifs with hac
    · rw [mul_assoc, F.eq_zero_of_ne hc (ha.succ hac) hb
        (mul_mem (star_mem (F.hop_mem a c j hac ha)) hz)
        (by rw [← mul_assoc, F.proj_mul_star_hop hac ha]) (by rw [mul_assoc, hr]), mul_zero]
    · rfl
  · exact fun h => absurd (Finset.mem_univ b) h

/-- The reflection of a vertex is the sum of the reflected edges. -/
theorem proj_succ_succ_eq_sum {a : G.V} {j : ℕ} (ha : G.At a j) :
    F.proj a (j + 2) = ∑ b, (if G.adj a b then
      (G.foldRatio L.modulus a b)⁻¹ • (F.hop a b j * F.hop b a (j + 1)) else 0) := by
  rw [F.proj_succ_succ a j ha, ← F.sum_hop a j ha, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · rw [F.hop_down a b j hab ha, mul_smul_comm, smul_smul,
      inv_mul_cancel₀ (GradedShape.foldRatio_ne_zero L.modulus_pos a b), one_smul, mul_assoc]
  · rw [zero_mul]

end RowFrame

omit [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] in
/-- A pair of sums is the sum of the pairs. -/
theorem prod_mk_sum {ι : Type*} [Fintype ι] (f : ι → 𝔄) (g : ι → 𝔅) :
    ((∑ b, f b), ∑ b, g b) = ∑ b, (f b, g b) :=
  Prod.ext (by rw [Prod.fst_sum]) (by rw [Prod.snd_sum])

/-- The pair of the products of the partial isometries along a path from the base to `a`. -/
inductive IsStrand (F : RowFrame L i G) (F' : RowFrame L' i G) : G.V → ℕ → 𝔄 × 𝔅 → Prop
  | base : IsStrand F F' G.base 0 1
  | step {a b : G.V} {j : ℕ} {z : 𝔄 × 𝔅} : IsStrand F F' a j z → G.adj a b →
      IsStrand F F' b (j + 1) (z * (F.hop a b j, F'.hop a b j))

/-- The span of the strands to a vertex at a level. -/
def strandSpan (F : RowFrame L i G) (F' : RowFrame L' i G) (a : G.V) (j : ℕ) :
    Submodule ℂ (𝔄 × 𝔅) :=
  Submodule.span ℂ {z | IsStrand F F' a j z}

/-- The span of the products `s * star t` of two strands to one vertex at a level. -/
def pairSpan (F : RowFrame L i G) (F' : RowFrame L' i G) (j : ℕ) : Submodule ℂ (𝔄 × 𝔅) :=
  Submodule.span ℂ {z | ∃ a s t, IsStrand F F' a j s ∧ IsStrand F F' a j t ∧ z = s * star t}

variable {F : RowFrame L i G} {F' : RowFrame L' i G}

/-- A strand ends at a vertex that occurs at its level. -/
theorem IsStrand.at_level {a : G.V} {j : ℕ} {s : 𝔄 × 𝔅} (h : IsStrand F F' a j s) :
    G.At a j := by
  induction h with
  | base => exact GradedShape.at_base
  | step _ hab ih => exact ih.succ hab

/-- A strand is fixed by the pair of projections at its end. -/
theorem IsStrand.mul_proj {a : G.V} {j : ℕ} {s : 𝔄 × 𝔅} (h : IsStrand F F' a j s) :
    s * (F.proj a j, F'.proj a j) = s := by
  cases h with
  | base => rw [F.proj_base, F'.proj_base]; exact mul_one _
  | step h' hab =>
    ext <;> simp [mul_assoc, F.hop_mul_proj hab h'.at_level, F'.hop_mul_proj hab h'.at_level]

/-- The components of a strand lie in the levels. -/
theorem IsStrand.mem {a : G.V} {j : ℕ} {s : 𝔄 × 𝔅} (h : IsStrand F F' a j s) :
    s.1 ∈ L.alg i (i + j) ∧ s.2 ∈ L'.alg i (i + j) := by
  induction h with
  | base => exact ⟨one_mem _, one_mem _⟩
  | step h' hab ih =>
    exact ⟨mul_mem (mem_row_of_le (Nat.le_succ _) ih.1) (F.hop_mem _ _ _ hab h'.at_level),
      mul_mem (mem_row_of_le (Nat.le_succ _) ih.2) (F'.hop_mem _ _ _ hab h'.at_level)⟩

/-- The strands to one vertex compose with its outgoing edges. -/
theorem mul_hop_mem_strandSpan {a b : G.V} {j : ℕ} (hab : G.adj a b) {z : 𝔄 × 𝔅}
    (hz : z ∈ strandSpan F F' a j) :
    z * (F.hop a b j, F'.hop a b j) ∈ strandSpan F F' b (j + 1) := by
  induction hz using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span (IsStrand.step hz hab)
  | zero => rw [zero_mul]; exact zero_mem _
  | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
  | smul c u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu

/-- Two members of the span of the strands to one vertex give a member of the pairs. -/
theorem mul_star_mem_pairSpan {a : G.V} {j : ℕ} {x y : 𝔄 × 𝔅} (hx : x ∈ strandSpan F F' a j)
    (hy : y ∈ strandSpan F F' a j) : x * star y ∈ pairSpan F F' j := by
  induction hx using Submodule.span_induction with
  | mem s hs =>
    induction hy using Submodule.span_induction with
    | mem t ht => exact Submodule.subset_span ⟨a, s, t, hs, ht, rfl⟩
    | zero => rw [star_zero, mul_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [star_add, mul_add]; exact add_mem hu hv
    | smul c u _ hu => rw [star_smul, mul_smul_comm]; exact Submodule.smul_mem _ _ hu
  | zero => rw [zero_mul]; exact zero_mem _
  | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
  | smul c u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu

/-- The adjoint of a member of the pairs is one. -/
theorem star_mem_pairSpan {j : ℕ} {z : 𝔄 × 𝔅} (hz : z ∈ pairSpan F F' j) :
    star z ∈ pairSpan F F' j := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, s, t, hs, ht, rfl⟩ := hz
    rw [star_mul, star_star]
    exact Submodule.subset_span ⟨a, t, s, ht, hs, rfl⟩
  | zero => rw [star_zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [star_add]; exact add_mem hu hv
  | smul c u _ hu => rw [star_smul]; exact Submodule.smul_mem _ _ hu

/-- The components of the pairs lie in the levels. -/
theorem mem_of_mem_pairSpan {j : ℕ} {z : 𝔄 × 𝔅} (hz : z ∈ pairSpan F F' j) :
    z.1 ∈ L.alg i (i + j) ∧ z.2 ∈ L'.alg i (i + j) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, s, t, hs, ht, rfl⟩ := hz
    exact ⟨mul_mem hs.mem.1 (star_mem ht.mem.1), mul_mem hs.mem.2 (star_mem ht.mem.2)⟩
  | zero => exact ⟨zero_mem _, zero_mem _⟩
  | add u v _ _ hu hv => exact ⟨add_mem hu.1 hv.1, add_mem hu.2 hv.2⟩
  | smul c u _ hu =>
    exact ⟨StarSubalgebra.smul_mem _ hu.1 c, StarSubalgebra.smul_mem _ hu.2 c⟩

/-- The unit is the pair of the empty path at the level zero. -/
theorem one_mem_pairSpan_zero : (1 : 𝔄 × 𝔅) ∈ pairSpan F F' 0 :=
  Submodule.subset_span ⟨G.base, 1, 1, .base, .base, by rw [star_one, mul_one]⟩

/-- The pairs grow with the level. -/
theorem pairSpan_le_succ (j : ℕ) : pairSpan F F' j ≤ pairSpan F F' (j + 1) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, s, t, hs, ht, rfl⟩
  have ha := hs.at_level
  have hp : s * star t = ∑ b, (if G.adj a b then
      s * (F.hop a b j, F'.hop a b j) * star (t * (F.hop a b j, F'.hop a b j)) else 0) := by
    conv_lhs => rw [← hs.mul_proj]
    rw [← F.sum_hop a j ha, ← F'.sum_hop a j ha, prod_mk_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hab
    · ext <;> simp [mul_assoc]
    · ext <;> simp
  rw [SetLike.mem_coe, hp]
  refine sum_mem fun b _ => ?_
  split_ifs with hab
  · exact Submodule.subset_span ⟨b, _, _, hs.step hab, ht.step hab, rfl⟩
  · exact zero_mem _

/-- The pairs grow with the level. -/
theorem pairSpan_mono {j k : ℕ} (h : j ≤ k) : pairSpan F F' j ≤ pairSpan F F' k :=
  monotone_nat_of_le_succ pairSpan_le_succ h

/-- The unit is a pair at every level. -/
theorem one_mem_pairSpan (j : ℕ) : (1 : 𝔄 × 𝔅) ∈ pairSpan F F' j :=
  pairSpan_mono (Nat.zero_le j) one_mem_pairSpan_zero

/-- Two strands of one level compose to a multiple of the pair of projections at their common
end, with one factor for both components, and to zero if their ends differ. -/
theorem star_mul_strand {j : ℕ} :
    ∀ {a b : G.V} {s t : 𝔄 × 𝔅}, IsStrand F F' a j s → IsStrand F F' b j t →
      ∃ c : ℂ, star s * t = c • (F.proj a j, F'.proj a j) ∧ (a ≠ b → c = 0) := by
  induction j with
  | zero =>
    intro a b s t hs ht
    cases hs
    cases ht
    exact ⟨1, by rw [star_one, one_mul, one_smul, F.proj_base, F'.proj_base]; rfl,
      fun h => absurd rfl h⟩
  | succ j ih =>
    intro a b s t hs ht
    cases hs with
    | @step a₀ _ _ u hu hab =>
      cases ht with
      | @step b₀ _ _ v hv hbb =>
        obtain ⟨c, hc, hne⟩ := ih hu hv
        have key : star (u * (F.hop a₀ a j, F'.hop a₀ a j)) * (v * (F.hop b₀ b j, F'.hop b₀ b j)) =
            c • (star (F.hop a₀ a j) * (F.proj a₀ j * F.hop b₀ b j),
              star (F'.hop a₀ a j) * (F'.proj a₀ j * F'.hop b₀ b j)) := by
          rw [star_mul, mul_assoc, ← mul_assoc (star u), hc, smul_mul_assoc, mul_smul_comm]
          ext <;> simp
        rcases eq_or_ne a₀ b₀ with rfl | hab₀
        · rw [F.proj_mul_hop a₀ b j hbb hu.at_level, F'.proj_mul_hop a₀ b j hbb hu.at_level] at key
          rcases eq_or_ne a b with rfl | hne'
          · refine ⟨c, ?_, fun h => absurd rfl h⟩
            rw [key, F.star_hop_mul_hop a₀ a j hab hu.at_level,
              F'.star_hop_mul_hop a₀ a j hab hu.at_level]
          · refine ⟨0, ?_, fun _ => rfl⟩
            rw [key, F.star_hop_mul_hop_ne hab hbb hne' hu.at_level,
              F'.star_hop_mul_hop_ne hab hbb hne' hu.at_level, zero_smul]
            ext <;> simp
        · refine ⟨0, ?_, fun _ => rfl⟩
          rw [key, hne hab₀, zero_smul, zero_smul]

/-- The pairs are closed under products. -/
theorem mul_mem_pairSpan {j : ℕ} {x y : 𝔄 × 𝔅} (hx : x ∈ pairSpan F F' j)
    (hy : y ∈ pairSpan F F' j) : x * y ∈ pairSpan F F' j := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, s, t, hs, ht, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, s', t', hs', ht', rfl⟩ := hy
      obtain ⟨c, hc, hne⟩ := star_mul_strand ht hs'
      rw [show s * star t * (s' * star t') = c • (s * star t') by
        rw [mul_assoc s, ← mul_assoc (star t), hc, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
          hs.mul_proj]]
      rcases eq_or_ne a b with rfl | hab
      · exact Submodule.smul_mem _ c (Submodule.subset_span ⟨a, s, t', hs, ht', rfl⟩)
      · rw [hne hab, zero_smul]; exact zero_mem _
    | zero => rw [mul_zero]; exact zero_mem _
    | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
    | smul c u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
  | zero => rw [zero_mul]; exact zero_mem _
  | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
  | smul c u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu

/-- The traces agree on the pairs when the moduli agree. -/
theorem tr_eq_of_mem_pairSpan (hd : L.modulus = L'.modulus) {j : ℕ} {z : 𝔄 × 𝔅}
    (hz : z ∈ pairSpan F F' j) : L.tr z.1 = L'.tr z.2 := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, s, t, hs, ht, rfl⟩ := hz
    obtain ⟨c, hc, -⟩ := star_mul_strand ht hs
    rw [Prod.fst_mul, Prod.snd_mul, L.tr_mul_comm, L'.tr_mul_comm, ← Prod.fst_mul,
      ← Prod.snd_mul, hc, Prod.smul_fst, Prod.smul_snd, map_smul, map_smul,
      F.tr_proj a j ht.at_level, F'.tr_proj a j ht.at_level, hd]
  | zero => simp
  | add u v _ _ hu hv => simp [hu, hv]
  | smul c u _ hu => simp [hu]

/-- Every element of a level is the first component of a pair. -/
theorem exists_fst_pairSpan {j : ℕ} {x : 𝔄} (hx : x ∈ L.alg i (i + j)) :
    ∃ z ∈ pairSpan F F' j, z.1 = x := by
  suffices h : ∀ u ∈ pairSpan F F' j, ∀ w ∈ pairSpan F F' j,
      u.1 * x * w.1 ∈ (pairSpan F F' j).map (LinearMap.fst ℂ 𝔄 𝔅) by
    obtain ⟨z, hz, hzx⟩ := h 1 (one_mem_pairSpan j) 1 (one_mem_pairSpan j)
    exact ⟨z, hz, hzx.trans (by simp)⟩
  intro u hu w hw
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, s, t, hs, ht, rfl⟩ := hu
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b, s', t', hs', ht', rfl⟩ := hw
      have hm : star t.1 * x * s'.1 ∈ L.alg i (i + j) :=
        mul_mem (mul_mem (star_mem ht.mem.1) hx) hs'.mem.1
      have hl : F.proj a j * (star t.1 * x * s'.1) = star t.1 * x * s'.1 := by
        have h1 := congrArg star (show t.1 * F.proj a j = t.1 from congrArg Prod.fst ht.mul_proj)
        rw [star_mul, F.star_proj ht.at_level] at h1
        rw [← mul_assoc, ← mul_assoc, h1]
      have hr : star t.1 * x * s'.1 * F.proj b j = star t.1 * x * s'.1 := by
        rw [mul_assoc, show s'.1 * F.proj b j = s'.1 from congrArg Prod.fst hs'.mul_proj]
      rw [show (s * star t).1 * x * (s' * star t').1 =
          s.1 * (star t.1 * x * s'.1) * star t'.1 by simp [mul_assoc]]
      rcases eq_or_ne a b with rfl | hab
      · rw [F.eq_smul_proj ht.at_level hm hl hr, mul_smul_comm, smul_mul_assoc,
          show s.1 * F.proj a j = s.1 from congrArg Prod.fst hs.mul_proj]
        exact Submodule.smul_mem _ _ ⟨s * star t', Submodule.subset_span
          ⟨a, s, t', hs, ht', rfl⟩, rfl⟩
      · rw [F.eq_zero_of_ne hab ht.at_level hs'.at_level hm hl hr, mul_zero, zero_mul]
        exact zero_mem _
    | zero => simp
    | add u v _ _ hu hv => rw [Prod.fst_add, mul_add]; exact add_mem hu hv
    | smul c u _ hu => rw [Prod.smul_fst, mul_smul_comm]; exact Submodule.smul_mem _ c hu
  | zero => simp
  | add u v _ _ hu hv => rw [Prod.fst_add, add_mul, add_mul]; exact add_mem hu hv
  | smul c u _ hu =>
    rw [Prod.smul_fst, smul_mul_assoc, smul_mul_assoc]; exact Submodule.smul_mem _ c hu

/-- Exchanging the two lattices exchanges the components of a strand. -/
theorem IsStrand.swap {a : G.V} {j : ℕ} {s : 𝔄 × 𝔅} (h : IsStrand F F' a j s) :
    IsStrand F' F a j s.swap := by
  induction h with
  | base => exact .base
  | step _ hab ih => exact ih.step hab

/-- Exchanging the two lattices exchanges the components of the pairs. -/
theorem swap_mem_pairSpan {j : ℕ} {z : 𝔄 × 𝔅} (hz : z ∈ pairSpan F F' j) :
    z.swap ∈ pairSpan F' F j := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, s, t, hs, ht, rfl⟩ := hz
    exact Submodule.subset_span ⟨a, s.swap, t.swap, hs.swap, ht.swap, rfl⟩
  | zero => exact zero_mem _
  | add u v _ _ hu hv => exact add_mem hu hv
  | smul c u _ hu => exact Submodule.smul_mem _ c hu

/-- Every element of a level of the second lattice is the second component of a pair. -/
theorem exists_snd_pairSpan {j : ℕ} {x : 𝔅} (hx : x ∈ L'.alg i (i + j)) :
    ∃ z ∈ pairSpan F F' j, z.2 = x := by
  obtain ⟨z, hz, rfl⟩ := exists_fst_pairSpan (F := F') (F' := F) hx
  exact ⟨z.swap, swap_mem_pairSpan hz, rfl⟩

/-- A pair of strands reflected at its end is a combination of strands two levels up. -/
theorem mul_proj_succ_succ_mem_strandSpan (hd : L.modulus = L'.modulus) {a : G.V} {j : ℕ}
    {s : 𝔄 × 𝔅} (hs : IsStrand F F' a j s) :
    s * (F.proj a (j + 2), F'.proj a (j + 2)) ∈ strandSpan F F' a (j + 2) := by
  rw [F.proj_succ_succ_eq_sum hs.at_level, F'.proj_succ_succ_eq_sum hs.at_level, prod_mk_sum,
    Finset.mul_sum]
  refine sum_mem fun b _ => ?_
  split_ifs with hab
  · rw [show s * ((G.foldRatio L.modulus a b)⁻¹ • (F.hop a b j * F.hop b a (j + 1)),
        (G.foldRatio L'.modulus a b)⁻¹ • (F'.hop a b j * F'.hop b a (j + 1))) =
      (G.foldRatio L.modulus a b)⁻¹ • (s * (F.hop a b j, F'.hop a b j) *
        (F.hop b a (j + 1), F'.hop b a (j + 1))) by rw [hd]; ext <;> simp [mul_assoc]]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ((hs.step hab).step (G.adj_symm hab)))
  · rw [show s * ((0 : 𝔄), (0 : 𝔅)) = 0 from mul_zero s]; exact zero_mem _

/-- The pair of the Jones projections that reflect a level is a pair two levels up. -/
theorem e_mem_pairSpan (hd : L.modulus = L'.modulus) (j : ℕ) :
    (L.e (i + j + 1), L'.e (i + j + 1)) ∈ pairSpan F F' (j + 2) := by
  suffices h : ∀ u ∈ pairSpan F F' j,
      u * (L.e (i + j + 1), L'.e (i + j + 1)) ∈ pairSpan F F' (j + 2) by
    simpa using h 1 (one_mem_pairSpan j)
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, s, t, hs, ht, rfl⟩ := hu
    have ha := hs.at_level
    have hc : (L.e (i + j + 1), L'.e (i + j + 1)) * star t =
        star t * (L.e (i + j + 1), L'.e (i + j + 1)) :=
      Prod.ext (e_mul_comm_row j (star_mem ht.mem.1)) (e_mul_comm_row j (star_mem ht.mem.2))
    have hee : (L.e (i + j + 1), L'.e (i + j + 1)) * (L.e (i + j + 1), L'.e (i + j + 1)) =
        (L.e (i + j + 1), L'.e (i + j + 1)) :=
      Prod.ext (L.e_isStarProjection _ (by omega)).isIdempotentElem.eq
        (L'.e_isStarProjection _ (by omega)).isIdempotentElem.eq
    have hpe : ∀ {r : 𝔄 × 𝔅}, IsStrand F F' a j r →
        r * (F.proj a (j + 2), F'.proj a (j + 2)) = r * (L.e (i + j + 1), L'.e (i + j + 1)) := by
      intro r hr
      rw [F.proj_succ_succ a j ha, F'.proj_succ_succ a j ha, ← Prod.mk_mul_mk, ← mul_assoc,
        hr.mul_proj]
    have hse : star (L.e (i + j + 1), L'.e (i + j + 1)) = (L.e (i + j + 1), L'.e (i + j + 1)) :=
      Prod.ext (L.e_isStarProjection _ (by omega)).isSelfAdjoint.star_eq
        (L'.e_isStarProjection _ (by omega)).isSelfAdjoint.star_eq
    have hkey : s * star t * (L.e (i + j + 1), L'.e (i + j + 1)) =
        s * (F.proj a (j + 2), F'.proj a (j + 2)) *
          star (t * (F.proj a (j + 2), F'.proj a (j + 2))) := by
      rw [hpe hs, hpe ht, star_mul, hse]
      simp only [mul_assoc]
      rw [← mul_assoc (L.e (i + j + 1), L'.e (i + j + 1)), hee, hc]
    rw [hkey]
    exact mul_star_mem_pairSpan (mul_proj_succ_succ_mem_strandSpan hd hs)
      (mul_proj_succ_succ_mem_strandSpan hd ht)
  | zero => rw [zero_mul]; exact zero_mem _
  | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
  | smul c u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu

end SmallIndexSubfactors

end
