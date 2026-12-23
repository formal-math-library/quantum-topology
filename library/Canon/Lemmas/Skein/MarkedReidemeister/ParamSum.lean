/-
The signed count of the common vertices of two curves as a sum over pairs of parameters.
-/
import Canon.Lemmas.Diagram.SurfaceDoublePoints
import Canon.Lemmas.Skein.MarkedReidemeister.TaitChain

/-!
# Mixed Tait numbers as sums over pairs of parameters

The signed count of the common vertices of two curves of a marked diagram is a sum over points
of the surface.  Here it is rewritten as a sum over the pairs of parameters at which the two
curves meet, taken in a square of side `2π`, in which every pair of points of the circles has
exactly one pair of parameters.

* `Diagram.MarkedDiagram.vertexPairs`, `Diagram.MarkedDiagram.vertexSign`: the pairs of
  parameters at which two curves pass through a common vertex, and the sign read at such a pair.
* `Diagram.MarkedDiagram.finite_vertexPairs_inter`: a bounded rectangle contains finitely many
  such pairs.
* `Diagram.MarkedDiagram.mixedTait_eq_finsum`: for two different curves the signed count of
  their common vertices is the sum of the signs over the pairs in a square of side `2π`.
* `Diagram.MarkedDiagram.two_mul_tait_eq_finsum`: for one curve the sum is twice the Tait
  number, every vertex being met at two pairs.
* `Diagram.MarkedDiagram.finsum_vertexSign_translate_fst`,
  `Diagram.MarkedDiagram.finsum_vertexSign_translate_snd`: the sum over a square does not depend
  on the position of the square.
* `Diagram.MarkedDiagram.finsum_vertexSign_tiling`: the sum over a square of side `m` times `2π`
  is `m ^ 2` times the sum over a square of side `2π`.
-/

open scoped Manifold ContDiff Topology

open Set

namespace Diagram

namespace MarkedDiagram

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}

/-- The pairs of parameters `(s, t)` at which the `i`-th curve, at `s`, and the `j`-th curve, at
`t`, pass through a common vertex as different points of the circles. -/
def vertexPairs (D : MarkedDiagram J F n) (i j : Fin n) : Set (ℝ × ℝ) :=
  {q | D i q.1 = D j q.2 ∧ ¬ SameParam i j q.1 q.2}

/-- The sign read at a pair of parameters: `1` if the marks at the parameter `q.1` of the `i`-th
curve and at the parameter `q.2` of the `j`-th curve are equal, and `-1` otherwise.  At a pair
of parameters of a vertex this is the sign of the vertex. -/
noncomputable def vertexSign (D : MarkedDiagram J F n) (i j : Fin n) (q : ℝ × ℝ) : ℤ :=
  open Classical in if (D.IsAhead i q.1 ↔ D.IsAhead j q.2) then 1 else -1

/-! ### Parameters modulo `2π` -/

/-- The representative of a parameter in an interval of length `2π` is a parameter of the same
point of the circle. -/
theorem sameParam_toIcoMod (i : Fin n) (a s : ℝ) :
    SameParam i i (toIcoMod Real.two_pi_pos a s) s := by
  refine ⟨rfl, -toIcoDiv Real.two_pi_pos a s, ?_⟩
  rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos a s, zsmul_eq_mul]
  push_cast
  ring

/-- A curve of a diagram takes the same value at a parameter and at its representative in an
interval of length `2π`. -/
theorem apply_toIcoMod (D : MarkedDiagram J F n) (i : Fin n) (a s : ℝ) :
    D i (toIcoMod Real.two_pi_pos a s) = D i s := by
  rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos a s, (D.periodic i).sub_zsmul_eq]

/-- Two parameters of the same point of a circle in one interval of length `2π` are equal. -/
theorem eq_of_sameParam_of_mem_Ico {i j : Fin n} {a s t : ℝ} (h : SameParam i j s t)
    (hs : s ∈ Ico a (a + 2 * Real.pi)) (ht : t ∈ Ico a (a + 2 * Real.pi)) : s = t := by
  obtain ⟨-, k, hk⟩ := h
  have h1 := (toIcoMod_eq_toIcoMod Real.two_pi_pos (a := a) (b := t) (c := s)).2
    ⟨k, by rw [zsmul_eq_mul]; exact hk⟩
  rw [(toIcoMod_eq_self Real.two_pi_pos).2 hs, (toIcoMod_eq_self Real.two_pi_pos).2 ht] at h1
  exact h1.symm

/-- Replacing the first parameter of a pair by its representative in an interval of length `2π`
gives a pair of parameters of the same vertex. -/
theorem mem_vertexPairs_toIcoMod_fst (D : MarkedDiagram J F n) {i j : Fin n} {q : ℝ × ℝ}
    (hq : q ∈ D.vertexPairs i j) (a : ℝ) :
    (toIcoMod Real.two_pi_pos a q.1, q.2) ∈ D.vertexPairs i j := by
  refine ⟨?_, fun hs => hq.2 ((sameParam_toIcoMod i a q.1).symm.trans hs)⟩
  show D i (toIcoMod Real.two_pi_pos a q.1) = D j q.2
  rw [D.apply_toIcoMod]
  exact hq.1

/-- The pair of parameters of a vertex, read in the other order. -/
theorem swap_mem_vertexPairs (D : MarkedDiagram J F n) {i j : Fin n} {q : ℝ × ℝ}
    (hq : q ∈ D.vertexPairs i j) : q.swap ∈ D.vertexPairs j i :=
  ⟨hq.1.symm, fun hs => hq.2 hs.symm⟩

/-- Replacing the parameters of a pair by their representatives in intervals of length `2π`
gives a pair of parameters of the same vertex. -/
theorem mem_vertexPairs_toIcoMod (D : MarkedDiagram J F n) {i j : Fin n} {q : ℝ × ℝ}
    (hq : q ∈ D.vertexPairs i j) (a a' : ℝ) :
    (toIcoMod Real.two_pi_pos a q.1, toIcoMod Real.two_pi_pos a' q.2) ∈ D.vertexPairs i j :=
  D.swap_mem_vertexPairs (D.mem_vertexPairs_toIcoMod_fst
    (D.swap_mem_vertexPairs (D.mem_vertexPairs_toIcoMod_fst hq a)) a')

/-- The sign read at a pair of parameters does not change when the first parameter is replaced
by its representative in an interval of length `2π`. -/
theorem vertexSign_toIcoMod_fst (D : MarkedDiagram J F n) (i j : Fin n) (q : ℝ × ℝ) (a : ℝ) :
    D.vertexSign i j (toIcoMod Real.two_pi_pos a q.1, q.2) = D.vertexSign i j q := by
  classical
  unfold vertexSign
  exact if_congr (iff_congr (D.isAhead_iff_of_sameParam (sameParam_toIcoMod i a q.1)) Iff.rfl)
    rfl rfl

/-- The sign read at a pair of parameters is the sign read at the pair in the other order. -/
theorem vertexSign_swap (D : MarkedDiagram J F n) (i j : Fin n) (q : ℝ × ℝ) :
    D.vertexSign j i q.swap = D.vertexSign i j q := by
  classical
  unfold vertexSign
  exact if_congr Iff.comm rfl rfl

/-! ### Sums over pairs of parameters -/

/-- The sum of the signs over the pairs of parameters of two curves in a product set is the sum
for the two curves in the other order over the pairs in the other order. -/
theorem finsum_vertexSign_swap (D : MarkedDiagram J F n) (i j : Fin n) (A B : Set ℝ) :
    ∑ᶠ q ∈ D.vertexPairs i j ∩ A ×ˢ B, D.vertexSign i j q =
      ∑ᶠ q ∈ D.vertexPairs j i ∩ B ×ˢ A, D.vertexSign j i q := by
  refine finsum_mem_eq_of_bijOn Prod.swap (Set.InvOn.bijOn (f' := Prod.swap)
    ⟨fun q _ => Prod.swap_swap q, fun q _ => Prod.swap_swap q⟩ ?_ ?_)
    fun q _ => (D.vertexSign_swap i j q).symm
  · exact fun q hq => ⟨D.swap_mem_vertexPairs hq.1, hq.2.2, hq.2.1⟩
  · exact fun q hq => ⟨D.swap_mem_vertexPairs hq.1, hq.2.2, hq.2.1⟩

/-- **Moving the square, first side.**  The sum of the signs over the pairs of parameters with
first parameter in an interval of length `2π` does not depend on the interval. -/
theorem finsum_vertexSign_translate_fst (D : MarkedDiagram J F n) (i j : Fin n) (a b : ℝ)
    (B : Set ℝ) :
    ∑ᶠ q ∈ D.vertexPairs i j ∩ Ico a (a + 2 * Real.pi) ×ˢ B, D.vertexSign i j q =
      ∑ᶠ q ∈ D.vertexPairs i j ∩ Ico b (b + 2 * Real.pi) ×ˢ B, D.vertexSign i j q := by
  have hmaps : ∀ c d : ℝ, MapsTo (fun q : ℝ × ℝ => (toIcoMod Real.two_pi_pos d q.1, q.2))
      (D.vertexPairs i j ∩ Ico c (c + 2 * Real.pi) ×ˢ B)
      (D.vertexPairs i j ∩ Ico d (d + 2 * Real.pi) ×ˢ B) := fun c d q hq =>
    ⟨D.mem_vertexPairs_toIcoMod_fst hq.1 d, toIcoMod_mem_Ico _ d q.1, hq.2.2⟩
  have hinv : ∀ c d : ℝ, LeftInvOn (fun q : ℝ × ℝ => (toIcoMod Real.two_pi_pos c q.1, q.2))
      (fun q : ℝ × ℝ => (toIcoMod Real.two_pi_pos d q.1, q.2))
      (D.vertexPairs i j ∩ Ico c (c + 2 * Real.pi) ×ˢ B) := fun c d q hq => by
    show (toIcoMod Real.two_pi_pos c (toIcoMod Real.two_pi_pos d q.1), q.2) = q
    rw [toIcoMod_toIcoMod, (toIcoMod_eq_self Real.two_pi_pos).2 hq.2.1]
  exact finsum_mem_eq_of_bijOn _ (Set.InvOn.bijOn ⟨hinv a b, hinv b a⟩ (hmaps a b) (hmaps b a))
    fun q _ => (D.vertexSign_toIcoMod_fst i j q b).symm

/-- **Moving the square, second side.**  The sum of the signs over the pairs of parameters with
second parameter in an interval of length `2π` does not depend on the interval. -/
theorem finsum_vertexSign_translate_snd (D : MarkedDiagram J F n) (i j : Fin n) (a' b' : ℝ)
    (A : Set ℝ) :
    ∑ᶠ q ∈ D.vertexPairs i j ∩ A ×ˢ Ico a' (a' + 2 * Real.pi), D.vertexSign i j q =
      ∑ᶠ q ∈ D.vertexPairs i j ∩ A ×ˢ Ico b' (b' + 2 * Real.pi), D.vertexSign i j q := by
  rw [D.finsum_vertexSign_swap i j, D.finsum_vertexSign_translate_fst j i a' b',
    D.finsum_vertexSign_swap j i]

/-- The signed count of the common vertices of two curves is the sum of the signs over any set
of pairs of parameters of their common vertices which contains exactly one pair for every common
vertex. -/
theorem mixedTait_eq_finsum_of_injOn (D : MarkedDiagram J F n) (i j : Fin n) {V : Set (ℝ × ℝ)}
    (hV : V ⊆ D.vertexPairs i j) (hinj : InjOn (fun q : ℝ × ℝ => D i q.1) V)
    (hsurj : ∀ s t, D i s = D j t → ¬ SameParam i j s t → ∃ q ∈ V, D i q.1 = D i s) :
    D.mixedTait i j = ∑ᶠ q ∈ V, D.vertexSign i j q := by
  have hsupp : Function.support (D.mixedSign i j) ⊆ (fun q : ℝ × ℝ => D i q.1) '' V := by
    intro P hP
    by_contra hPV
    refine hP (D.mixedSign_eq_zero fun s t hs ht => ?_)
    by_contra hne
    obtain ⟨q, hq, hqs⟩ := hsurj s t (hs.trans ht.symm) hne
    exact hPV ⟨q, hq, hqs.trans hs⟩
  unfold mixedTait
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq (D.mixedSign i j) univ
    ((fun q : ℝ × ℝ => D i q.1) '' V) (by rw [univ_inter, inter_eq_right.2 hsupp]),
    finsum_mem_image hinj]
  exact finsum_mem_congr rfl fun q hq => D.mixedSign_of_vertex (hV hq).1 (hV hq).2

/-- **Two different curves.**  The signed count of the common vertices of two different curves
is the sum of the signs over the pairs of parameters of their common vertices in a square of
side `2π`. -/
theorem mixedTait_eq_finsum (D : MarkedDiagram J F n) {i j : Fin n} (hij : i ≠ j) (a a' : ℝ) :
    D.mixedTait i j = ∑ᶠ q ∈ D.vertexPairs i j ∩
      Ico a (a + 2 * Real.pi) ×ˢ Ico a' (a' + 2 * Real.pi), D.vertexSign i j q := by
  refine D.mixedTait_eq_finsum_of_injOn i j inter_subset_left ?_ ?_
  · rintro ⟨s, t⟩ ⟨⟨h1, -⟩, hs, ht⟩ ⟨s', t'⟩ ⟨⟨h1', -⟩, hs', ht'⟩ h
    dsimp only at h1 hs ht h1' hs' ht' h
    have e1 : s' = s := by
      rcases D.no_triple h.symm h1 with h3 | h3 | h3
      · exact eq_of_sameParam_of_mem_Ico h3 hs' hs
      · exact absurd h3.1 hij
      · exact absurd h3.1 hij
    have e2 : t' = t := by
      rcases D.no_triple (h1'.symm.trans (h.symm.trans h1)) h1.symm with h3 | h3 | h3
      · exact eq_of_sameParam_of_mem_Ico h3 ht' ht
      · exact absurd h3.1.symm hij
      · exact absurd h3.1.symm hij
    rw [e1, e2]
  · intro s t h hne
    exact ⟨(toIcoMod Real.two_pi_pos a s, toIcoMod Real.two_pi_pos a' t),
      ⟨D.mem_vertexPairs_toIcoMod (q := (s, t)) ⟨h, hne⟩ a a', toIcoMod_mem_Ico _ a s,
        toIcoMod_mem_Ico _ a' t⟩, D.apply_toIcoMod i a s⟩

variable [T2Space F]

/-- **Finiteness.**  A bounded rectangle contains only finitely many pairs of parameters at
which two curves of a marked diagram pass through a common vertex. -/
theorem finite_vertexPairs_inter (D : MarkedDiagram J F n) (i j : Fin n) (a c a' c' : ℝ) :
    (D.vertexPairs i j ∩ Icc a c ×ˢ Icc a' c').Finite := by
  have hK : IsCompact (Icc a c ×ˢ Icc a' c') := isCompact_Icc.prod isCompact_Icc
  choose U hU hUs using exists_nhds_subsingleton_doubleParams_of_contMDiff (J := J)
    (f := D.toFun) (T := 2 * Real.pi) (fun k => (D.contMDiff k).of_le (by simp)) D.periodic
    D.mfderiv_ne_zero' (fun k l s t h hne => D.transversal h hne) i j
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover U (fun z _ => hU z)
  refine ((t.finite_toSet).biUnion fun z _ => (hUs z).finite).subset ?_
  rintro z ⟨hzA, hzK⟩
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (ht hzK)
  exact mem_iUnion₂.2 ⟨w, hw, hzw, hzA⟩

/-- A bounded half-open rectangle contains only finitely many pairs of parameters of common
vertices. -/
theorem finite_vertexPairs_inter_Ico (D : MarkedDiagram J F n) (i j : Fin n) (a c a' c' : ℝ) :
    (D.vertexPairs i j ∩ Ico a c ×ˢ Ico a' c').Finite :=
  (D.finite_vertexPairs_inter i j a c a' c').subset
    (inter_subset_inter_right _ (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self))

/-- **One curve.**  Twice the Tait number of a curve is the sum of the signs over the pairs of
parameters of its vertices in a square of side `2π`: every vertex is met at two pairs. -/
theorem two_mul_tait_eq_finsum (D : MarkedDiagram J F n) (i : Fin n) (a a' : ℝ) :
    2 * D.tait i = ∑ᶠ q ∈ D.vertexPairs i i ∩
      Ico a (a + 2 * Real.pi) ×ˢ Ico a' (a' + 2 * Real.pi), D.vertexSign i i q := by
  rw [D.finsum_vertexSign_translate_snd i i a' a]
  have hfin := D.finite_vertexPairs_inter_Ico i i a (a + 2 * Real.pi) a (a + 2 * Real.pi)
  obtain ⟨V, hV⟩ : ∃ V : Set (ℝ × ℝ), V = D.vertexPairs i i ∩
      Ico a (a + 2 * Real.pi) ×ˢ Ico a (a + 2 * Real.pi) := ⟨_, rfl⟩
  rw [← hV] at hfin ⊢
  have hmem : ∀ q ∈ V, q ∈ D.vertexPairs i i ∧ q.1 ∈ Ico a (a + 2 * Real.pi) ∧
      q.2 ∈ Ico a (a + 2 * Real.pi) := fun q hq => by
    rw [hV] at hq
    exact ⟨hq.1, hq.2.1, hq.2.2⟩
  have hmk : ∀ q, q ∈ D.vertexPairs i i → q.1 ∈ Ico a (a + 2 * Real.pi) →
      q.2 ∈ Ico a (a + 2 * Real.pi) → q ∈ V := fun q h1 h2 h3 => by
    rw [hV]
    exact ⟨h1, h2, h3⟩
  have hne : ∀ q ∈ V, q.1 ≠ q.2 := fun q hq h =>
    (hmem q hq).1.2 (h ▸ SameParam.refl i q.1)
  have hsplit : V = {q ∈ V | q.1 < q.2} ∪ {q ∈ V | q.2 < q.1} := by
    ext q
    constructor
    · intro hq
      rcases lt_or_gt_of_ne (hne q hq) with h | h
      · exact Or.inl ⟨hq, h⟩
      · exact Or.inr ⟨hq, h⟩
    · rintro (h | h) <;> exact h.1
  have hdisj : Disjoint {q ∈ V | q.1 < q.2} {q ∈ V | q.2 < q.1} :=
    Set.disjoint_left.2 fun q h1 h2 => lt_asymm h1.2 h2.2
  have hswapmem : ∀ q ∈ V, q.swap ∈ V := fun q hq =>
    hmk q.swap (D.swap_mem_vertexPairs (hmem q hq).1) (hmem q hq).2.2 (hmem q hq).2.1
  have hswap : ∑ᶠ q ∈ {q ∈ V | q.2 < q.1}, D.vertexSign i i q =
      ∑ᶠ q ∈ {q ∈ V | q.1 < q.2}, D.vertexSign i i q := by
    refine finsum_mem_eq_of_bijOn Prod.swap (Set.InvOn.bijOn (f' := Prod.swap)
      ⟨fun q _ => Prod.swap_swap q, fun q _ => Prod.swap_swap q⟩ ?_ ?_)
      fun q _ => (D.vertexSign_swap i i q).symm
    · exact fun q hq => ⟨hswapmem q hq.1, hq.2⟩
    · exact fun q hq => ⟨hswapmem q hq.1, hq.2⟩
  have hhalf : D.tait i = ∑ᶠ q ∈ {q ∈ V | q.1 < q.2}, D.vertexSign i i q := by
    rw [← mixedTait_self]
    refine D.mixedTait_eq_finsum_of_injOn i i (fun q hq => (hmem q hq.1).1) ?_ ?_
    · rintro ⟨s, t⟩ ⟨hq, hlt⟩ ⟨s', t'⟩ ⟨hq', hlt'⟩ h
      obtain ⟨⟨h1, h2⟩, hs, ht⟩ := hmem _ hq
      obtain ⟨⟨h1', h2'⟩, hs', ht'⟩ := hmem _ hq'
      dsimp only at h1 h2 hs ht hlt h1' h2' hs' ht' hlt' h
      rcases D.no_triple h.symm h1 with h3 | h3 | h3
      · have e1 : s' = s := eq_of_sameParam_of_mem_Ico h3 hs' hs
        subst e1
        rcases D.no_triple (h1'.symm.trans h1) h1.symm with h4 | h4 | h4
        · rw [eq_of_sameParam_of_mem_Ico h4 ht' ht]
        · exact (h2 h4.symm).elim
        · exact (h2' h4.symm).elim
      · exact (h2 h3).elim
      · have e1 : s' = t := eq_of_sameParam_of_mem_Ico h3 hs' ht
        subst e1
        rcases D.no_triple h1'.symm h.symm with h4 | h4 | h4
        · exact (h2' h4.symm).elim
        · exact (h2 h4.symm).elim
        · have e2 : t' = s := eq_of_sameParam_of_mem_Ico h4 ht' hs
          subst e2
          exact (lt_asymm hlt hlt').elim
    · intro s t h hne'
      have hq := D.mem_vertexPairs_toIcoMod (q := (s, t)) ⟨h, hne'⟩ a a
      have hs₀ := toIcoMod_mem_Ico Real.two_pi_pos a s
      have ht₀ := toIcoMod_mem_Ico Real.two_pi_pos a t
      rcases lt_or_gt_of_ne (fun h0 : toIcoMod Real.two_pi_pos a s = toIcoMod Real.two_pi_pos a t =>
        hq.2 (h0 ▸ SameParam.refl i _)) with hlt | hlt
      · exact ⟨_, ⟨hmk _ hq hs₀ ht₀, hlt⟩, D.apply_toIcoMod i a s⟩
      · exact ⟨_, ⟨hmk _ (D.swap_mem_vertexPairs hq) ht₀ hs₀, hlt⟩,
          (D.apply_toIcoMod i a t).trans h.symm⟩
  have hsum : ∑ᶠ q ∈ V, D.vertexSign i i q = ∑ᶠ q ∈ {q ∈ V | q.1 < q.2}, D.vertexSign i i q +
      ∑ᶠ q ∈ {q ∈ V | q.2 < q.1}, D.vertexSign i i q := by
    conv_lhs => rw [hsplit]
    exact finsum_mem_union hdisj (hfin.subset (sep_subset _ _)) (hfin.subset (sep_subset _ _))
  rw [hsum, hswap, ← hhalf]
  ring

/-- The sum of the signs over the pairs of parameters with first parameter in an interval of
length `m` times `2π` is `m` times the sum for an interval of length `2π`. -/
theorem finsum_vertexSign_mul_fst (D : MarkedDiagram J F n) (i j : Fin n) (a b b' : ℝ) (m : ℕ) :
    ∑ᶠ q ∈ D.vertexPairs i j ∩ Ico a (a + m * (2 * Real.pi)) ×ˢ Ico b b', D.vertexSign i j q =
      m * ∑ᶠ q ∈ D.vertexPairs i j ∩ Ico a (a + 2 * Real.pi) ×ˢ Ico b b', D.vertexSign i j q := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpi := Real.two_pi_pos
    have hm : (0 : ℝ) ≤ m * (2 * Real.pi) := by positivity
    have e1 : a + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) = a + m * (2 * Real.pi) + 2 * Real.pi := by
      push_cast
      ring
    have hU : Ico a (a + m * (2 * Real.pi) + 2 * Real.pi) = Ico a (a + m * (2 * Real.pi)) ∪
        Ico (a + m * (2 * Real.pi)) (a + m * (2 * Real.pi) + 2 * Real.pi) :=
      (Ico_union_Ico_eq_Ico (by linarith) (by linarith)).symm
    have hdisj : Disjoint (D.vertexPairs i j ∩ Ico a (a + m * (2 * Real.pi)) ×ˢ Ico b b')
        (D.vertexPairs i j ∩
          Ico (a + m * (2 * Real.pi)) (a + m * (2 * Real.pi) + 2 * Real.pi) ×ˢ Ico b b') :=
      Set.disjoint_left.2 fun q h1 h2 => absurd h1.2.1.2 (not_lt.2 h2.2.1.1)
    rw [e1, hU, union_prod, inter_union_distrib_left,
      finsum_mem_union hdisj (D.finite_vertexPairs_inter_Ico i j _ _ _ _)
        (D.finite_vertexPairs_inter_Ico i j _ _ _ _), ih,
      D.finsum_vertexSign_translate_fst i j (a + m * (2 * Real.pi)) a]
    push_cast
    ring

/-- The sum of the signs over the pairs of parameters with second parameter in an interval of
length `m` times `2π` is `m` times the sum for an interval of length `2π`. -/
theorem finsum_vertexSign_mul_snd (D : MarkedDiagram J F n) (i j : Fin n) (b b' a' : ℝ) (m : ℕ) :
    ∑ᶠ q ∈ D.vertexPairs i j ∩ Ico b b' ×ˢ Ico a' (a' + m * (2 * Real.pi)), D.vertexSign i j q =
      m * ∑ᶠ q ∈ D.vertexPairs i j ∩ Ico b b' ×ˢ Ico a' (a' + 2 * Real.pi), D.vertexSign i j q := by
  rw [D.finsum_vertexSign_swap i j, D.finsum_vertexSign_mul_fst j i a' b b' m,
    D.finsum_vertexSign_swap j i]

/-- **Tiling.**  The sum of the signs over the pairs of parameters in a square of side `m` times
`2π` is `m ^ 2` times the sum over a square of side `2π`. -/
theorem finsum_vertexSign_tiling (D : MarkedDiagram J F n) (i j : Fin n) (a a' : ℝ) (m : ℕ) :
    ∑ᶠ q ∈ D.vertexPairs i j ∩
        Ico a (a + m * (2 * Real.pi)) ×ˢ Ico a' (a' + m * (2 * Real.pi)), D.vertexSign i j q =
      (m : ℤ) ^ 2 * ∑ᶠ q ∈ D.vertexPairs i j ∩
        Ico a (a + 2 * Real.pi) ×ˢ Ico a' (a' + 2 * Real.pi), D.vertexSign i j q := by
  rw [D.finsum_vertexSign_mul_fst i j a a' (a' + m * (2 * Real.pi)) m,
    D.finsum_vertexSign_mul_snd i j a (a + 2 * Real.pi) a' m]
  ring

end MarkedDiagram

end Diagram
