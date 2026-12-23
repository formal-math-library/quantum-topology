/-
A long deck transformation crosses one with a vertical anchor.
-/
import Canon.Lemmas.Surface.FlatCover.Crossing.Bounded
import Canon.Lemmas.Surface.FlatCover.Crossing.Linking
import Canon.Lemmas.Surface.FlatCover.Crossing.Paths
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Crossing of periodic lines

If `α` is long and `β` has a vertical anchor, minimality moves the anchor on a horizontal leaf
`l` between the two vertical leaves separated by `α`.  Two vertical leaves `m₀`, `m₁` near it
then have the ends of `α` beyond them and those of `β` between them, on the two sides of `l`.
If a periodic line of `α` missed all translates of one of `β`, a periodic chain of pieces for `β`
would miss it too, against the linking.

* `Surface.FlatCover.exists_inter_nonempty_of_long`: the crossing.
-/

open Filter Topology Set

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {γ : G}

/-- The facts on complete horizontal leaves, pieces and paths which the crossing uses. -/
structure CrossFacts (D : FlatCover G X) : Prop where
  sidePair : ∀ l, D.IsHSeg l univ → ∃ U V, IsSidePair (range l) U V
  isClosed_range : ∀ m, D.IsVSeg m univ → IsClosed (range m)
  proper : ∀ l, D.IsHSeg l univ → ∀ C : Set X, IsCompact C → IsCompact (l ⁻¹' C)
  finite_meet : ∀ (γ : G) l C, ¬ IsOfFinOrder γ → D.IsHSeg l univ → IsCompact C →
    {k : ℤ | ((γ ^ k • ·) '' C ∩ range l).Nonempty}.Finite
  hPiece : ∀ l g (a t : ℝ), D.IsHSeg l univ → D.IsHSeg g (Icc 0 a) → t ∈ Icc 0 a →
    g t ∈ range l → g 0 ∈ range l
  vPiece : ∀ l g (a t : ℝ) (U V : Set X), D.IsHSeg l univ → IsSidePair (range l) U V →
    D.IsVSeg g (Icc 0 a) → t ∈ Icc 0 a → g t ∈ range l → g 0 ∉ range l → g a ∉ range l →
    (g 0 ∈ U ↔ g a ∈ V) ∧ ∀ t' ∈ Icc 0 a, g t' ∈ range l → t' = t
  exists_point : ∀ (W : Set X) (l : ℤ → ℝ → X), IsOpen W → W.Nonempty →
    (∀ k, D.IsHSeg (l k) univ) → LocallyFinite (fun k => range (l k)) →
    ∃ y ∈ W, (∃ e ∈ D.charts, y ∈ e.source) ∧ ∀ k, y ∉ range (l k)
  exists_path : ∀ (W : Set X) (l : ℤ → ℝ → X), IsOpen W → IsPreconnected W →
    (∀ k, D.IsHSeg (l k) univ) → LocallyFinite (fun k => range (l k)) →
    ∀ y ∈ W, ∀ z ∈ W, (∃ e ∈ D.charts, y ∈ e.source) → (∃ e ∈ D.charts, z ∈ e.source) →
    (∀ k, y ∉ range (l k)) → (∀ k, z ∉ range (l k)) →
    ∃ (m : ℕ) (g : Fin (m + 1) → ℝ → X) (a : Fin (m + 1) → ℝ), D.IsPieces g a ∧
      g 0 0 = y ∧ g (Fin.last m) (a (Fin.last m)) = z ∧
      (∀ i : Fin m, g i.castSucc (a i.castSucc) = g i.succ 0) ∧ pieceSet g a ⊆ W ∧
      ∀ i k, g i 0 ∉ range (l k)

variable {D : FlatCover G X}

/-- Compact sets meet few translates of one under the powers of an element of infinite order. -/
theorem finite_zpow_inter [T2Space X] (hγ : ¬ IsOfFinOrder γ) {C C' : Set X} (hC : IsCompact C)
    (hC' : IsCompact C') (D : FlatCover G X) :
    {k : ℤ | ((γ ^ k • ·) '' C ∩ C').Nonempty}.Finite := by
  refine ((D.finite_smul_inter _ (hC.union hC')).preimage
    (injective_zpow_iff_not_isOfFinOrder.2 hγ).injOn).subset fun k hk => ?_
  exact hk.mono (inter_subset_inter (image_mono subset_union_left) subset_union_right)

omit [TopologicalSpace X] in
/-- A periodic line is covered by the translates of one period. -/
theorem exists_eq_zpow_smul {L : ℝ → X} (hL : ∀ t, L (t + 1) = γ • L t) (t : ℝ) :
    ∃ k : ℤ, ∃ u ∈ Icc (0 : ℝ) 1, L t = γ ^ k • L u := by
  have key : ∀ (k : ℤ) (u : ℝ), L (u + k) = γ ^ k • L u := fun k u => by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [Int.cast_add, Int.cast_one, ← add_assoc, hL, ih, add_comm (k : ℤ), zpow_one_add,
        mul_smul]
    | pred k ih =>
      have := hL (u + ((-(k : ℤ) - 1 : ℤ) : ℝ))
      rw [show u + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = u + ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring,
        ih] at this
      rw [sub_eq_add_neg (-(k : ℤ)) 1, add_comm (-(k : ℤ)), zpow_add, zpow_neg_one, mul_smul, this,
        inv_smul_smul]
      congr 1
      ring_nf
  exact ⟨⌊t⌋, Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, by
    rw [← key, Int.fract_add_floor]⟩

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  [LocallyCompactSpace X] [ContinuousConstSMul G X]

omit [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [LocallyCompactSpace X]
  [ContinuousConstSMul G X] in
/-- On one side of the crossing a horizontal leaf stays in one side of the vertical leaf. -/
theorem LeafFacts.comp_eq (F : LeafFacts D) {l m : ℝ → X} (hl : D.IsHSeg l univ)
    (hm : D.IsVSeg m univ) {s t t' : ℝ} (e : m 0 = l s) (h : t < s ∧ t' < s ∨ s < t ∧ s < t') :
    connectedComponentIn (range m)ᶜ (l t) = connectedComponentIn (range m)ᶜ (l t') := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · obtain ⟨-, -, -, hu⟩ := F.sides l m hl hm s 0 t (s + 1) e.symm h (lt_add_one s)
    obtain ⟨hd, ⟨ht', -⟩, -, -⟩ := F.sides l m hl hm s 0 t' (s + 1) e.symm h' (lt_add_one s)
    rcases hu ht' with g | g
    · exact connectedComponentIn_eq g
    · exact absurd g (disjoint_left.1 hd (mem_connectedComponentIn ht'))
  · obtain ⟨-, -, -, hu⟩ := F.sides l m hl hm s 0 (s - 1) t e.symm (sub_one_lt s) h
    obtain ⟨hd, ⟨-, ht'⟩, -, -⟩ := F.sides l m hl hm s 0 (s - 1) t' e.symm (sub_one_lt s) h'
    rcases hu ht' with g | g
    · exact absurd g (disjoint_right.1 hd (mem_connectedComponentIn ht'))
    · exact connectedComponentIn_eq g

omit [T2Space X] [SimplyConnectedSpace X] [LocallyCompactSpace X] [ContinuousConstSMul G X] in
/-- The two sides of a vertical leaf crossed by a horizontal one. -/
theorem LeafFacts.isSidePair (F : LeafFacts D) (H : CrossFacts D) {l m : ℝ → X}
    (hl : D.IsHSeg l univ) (hm : D.IsVSeg m univ) {s t₁ t₂ : ℝ} (e : m 0 = l s) (h₁ : t₁ < s)
    (h₂ : s < t₂) :
    IsSidePair (range m) (connectedComponentIn (range m)ᶜ (l t₁))
      (connectedComponentIn (range m)ᶜ (l t₂)) := by
  obtain ⟨hd, -, ⟨hc₁, hc₂⟩, hu⟩ := F.sides l m hl hm s 0 t₁ t₂ e.symm h₁ h₂
  have ho := (H.isClosed_range m hm).isOpen_compl
  exact ⟨range_nonempty _, isPreconnected_range (continuousOn_univ.1 hm.continuousOn),
    ho.connectedComponentIn, ho.connectedComponentIn, isPreconnected_connectedComponentIn,
    isPreconnected_connectedComponentIn, hd,
    Subset.antisymm (union_subset (connectedComponentIn_subset _ _)
      (connectedComponentIn_subset _ _)) hu, hc₁, hc₂⟩

/-- **The crossing in a configuration.** -/
theorem not_disjoint_of_configuration (F : LeafFacts D) (H : CrossFacts D) (Q : ParityFacts D)
    {α β : G} {l m₀ m₁ n₀ n₁ : ℝ → X} {a s₀ σ s₁ : ℝ} (hl : D.IsHSeg l univ)
    (hm₀ : D.IsVSeg m₀ univ) (hm₁ : D.IsVSeg m₁ univ) (hn₀ : D.IsVSeg n₀ univ)
    (hn₁ : D.IsVSeg n₁ univ) (e₀ : m₀ 0 = l 0) (e₁ : m₁ 0 = l a) (f₀ : n₀ 0 = l s₀)
    (f₁ : n₁ 0 = l s₁) (h0 : 0 < s₀) (hσ₀ : s₀ < σ) (hσ₁ : σ < s₁) (ha : s₁ < a)
    (t₀ : Separates α (range m₀)) (t₁ : Separates α (range m₁)) (hβl : Separates β (range l))
    (hb₀ : EndsBeside β (range n₀) (l σ)) (hb₁ : EndsBeside β (range n₁) (l σ))
    {L L' : ℝ → X} (hL : Continuous L) (hL' : Continuous L') (hLp : ∀ t, L (t + 1) = α • L t)
    (hLp' : ∀ t, L' (t + 1) = β • L' t) :
    ∃ δ : G, (range L ∩ (δ • ·) '' range L').Nonempty := by
  by_contra hno
  push Not at hno
  have hα := t₀.not_isOfFinOrder
  have hβ := hβl.not_isOfFinOrder
  set C := L '' Icc 0 1
  have hC : IsCompact C := isCompact_Icc.image hL
  have hCp : IsPreconnected C := isPreconnected_Icc.image _ hL.continuousOn
  have hy : L 0 ∈ C := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hy' : α • L 0 ∈ C := ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using hLp 0⟩
  -- the translates of the line of `α` form a closed invariant set
  have hlf : LocallyFinite fun δ : G => (δ • ·) '' C := fun x => by
    obtain ⟨N, hN, hxN⟩ := exists_compact_mem_nhds x
    exact ⟨N, hxN, (D.finite_smul_inter _ (hC.union hN)).subset fun δ hδ =>
      hδ.mono (inter_subset_inter (image_mono subset_union_left) subset_union_right)⟩
  set Z := ⋃ δ : G, (δ • ·) '' C
  have hZ : IsClosed Z :=
    hlf.isClosed_iUnion fun δ => (hC.image (continuous_const_smul δ)).isClosed
  have hLZ : range L ⊆ Z := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨k, u, hu, e⟩ := exists_eq_zpow_smul hLp t
    exact mem_iUnion.2 ⟨α ^ k, L u, mem_image_of_mem _ hu, e.symm⟩
  have hZsmul : ∀ (δ : G) (x : X), δ • x ∈ Z → x ∈ Z := by
    intro δ x hx
    obtain ⟨ε, c, hc, e⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨δ⁻¹ * ε, c, hc, by simp only at e ⊢; rw [mul_smul, e, inv_smul_smul]⟩
  have hL'Z : range L' ⊆ Zᶜ := fun x hx hxZ => by
    obtain ⟨δ, _, ⟨u, -, rfl⟩, e⟩ := mem_iUnion.1 hxZ
    exact (eq_empty_iff_forall_notMem.1 (hno δ⁻¹)) (L u)
      ⟨⟨u, rfl⟩, x, hx, by simp only at e ⊢; rw [← e, inv_smul_smul]⟩
  set W := connectedComponentIn Zᶜ (L' 0)
  have hWo : IsOpen W := hZ.isOpen_compl.connectedComponentIn
  have hL'0 : L' 0 ∈ W := mem_connectedComponentIn (hL'Z ⟨0, rfl⟩)
  have hW1 : β • L' 0 ∈ W := (isPreconnected_range hL').subset_connectedComponentIn (⟨0, rfl⟩)
    hL'Z ⟨1, by simpa using hLp' 0⟩
  have hWβ : ∀ x ∈ W, β • x ∈ W := by
    intro x hx
    show β • x ∈ connectedComponentIn Zᶜ (L' 0)
    rw [connectedComponentIn_eq hW1]
    exact ((isPreconnected_connectedComponentIn.image _
      (continuous_const_smul β).continuousOn).subset_connectedComponentIn
      ⟨L' 0, hL'0, rfl⟩ (by
        rintro _ ⟨z, hz, rfl⟩ hzZ
        exact connectedComponentIn_subset _ _ hz (hZsmul β z hzZ))) ⟨x, hx, rfl⟩
  -- the translates of the leaf
  let lk : ℤ → ℝ → X := fun k t => β ^ k • l t
  have hlk : ∀ k, D.IsHSeg (lk k) univ := fun k => hl.smul _
  have hlkf : LocallyFinite fun k => range (lk k) := fun x => by
    obtain ⟨N, hN, hxN⟩ := exists_compact_mem_nhds x
    refine ⟨N, hxN, (finite_inv (H.finite_meet β l N hβ hl hN)).subset fun k hk => ?_⟩
    obtain ⟨_, ⟨t, rfl⟩, htN⟩ := hk
    exact ⟨l t, ⟨_, htN, by simp [lk]⟩, t, rfl⟩
  obtain ⟨y, hyW, hyr, hyl⟩ := H.exists_point W lk hWo ⟨_, hL'0⟩ hlk hlkf
  have hyr' := exists_chart_smul β hyr
  have hyl' : ∀ k, β • y ∉ range (lk k) := by
    rintro k ⟨t, ht⟩
    refine hyl (-1 + k) ⟨t, ?_⟩
    simp only [lk] at ht ⊢
    rw [zpow_add, zpow_neg_one, mul_smul, ht, inv_smul_smul]
  obtain ⟨m, P, b, hP, hP0, hPm, hPch, hPW, hPcorner⟩ := H.exists_path W lk hWo
    isPreconnected_connectedComponentIn hlk hlkf y hyW _ (hWβ y hyW) hyr hyr' hyl hyl'
  -- the periodic chain
  set M : ℤ := (m : ℤ) + 1
  have hM : 0 < M := by omega
  have hmod : ∀ n : ℤ, (n % M).toNat < m + 1 := fun n => by
    have := Int.emod_lt_of_pos n hM
    omega
  let g : ℤ → ℝ → X := fun n t => β ^ (n / M) • P ⟨(n % M).toNat, hmod n⟩ t
  let len : ℤ → ℝ := fun n => b ⟨(n % M).toNat, hmod n⟩
  set K := pieceSet P b
  have hK : IsCompact K := isCompact_iUnion fun i =>
    isCompact_Icc.image_of_continuousOn (hP.continuousOn i)
  have hgK : ∀ n, g n '' Icc 0 (len n) ⊆ (β ^ (n / M) • ·) '' K := by
    rintro n _ ⟨t, ht, rfl⟩
    exact ⟨_, mem_iUnion.2 ⟨_, t, ht, rfl⟩, rfl⟩
  have hgp : D.IsPieces g len := by
    refine ⟨fun n => hP.length_pos _, fun n => (hP.isSeg _).imp (fun h => h.smul _) fun h => h.smul _,
      fun x => ?_⟩
    obtain ⟨N, hN, hxN⟩ := exists_compact_mem_nhds x
    refine ⟨N, hxN, (((finite_zpow_inter hβ hK hN D).prod
      (finite_Ico (0 : ℤ) M)).image fun p => p.1 * M + p.2).subset fun n hn => ?_⟩
    refine ⟨(n / M, n % M), ⟨hn.mono (inter_subset_inter (hgK n) Subset.rfl),
      Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩, Int.ediv_mul_add_emod n M⟩
  have hchain : ∀ n, g n (len n) = g (n + 1) 0 := by
    intro n
    have h1 := Int.emod_nonneg n hM.ne'
    have h2 := Int.emod_lt_of_pos n hM
    have h3 := Int.ediv_mul_add_emod n M
    by_cases hlast : n % M = m
    · have hd : (n + 1) / M = n / M + 1 ∧ (n + 1) % M = 0 := by
        rw [Int.ediv_emod_unique hM]
        exact ⟨by linarith, le_rfl, hM⟩
      have e1 : (⟨(n % M).toNat, hmod n⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp; omega)
      have e2 : (⟨((n + 1) % M).toNat, hmod _⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp [hd.2])
      simp only [g, len, e1, e2, hPm, hP0, hd.1, zpow_add_one, mul_smul]
    · have hd : (n + 1) / M = n / M ∧ (n + 1) % M = n % M + 1 := by
        rw [Int.ediv_emod_unique hM]
        exact ⟨by linarith, by omega, by omega⟩
      obtain ⟨i, hi⟩ : ∃ i : Fin m, (i : ℕ) = (n % M).toNat := ⟨⟨(n % M).toNat, by omega⟩, rfl⟩
      have e1 : (⟨(n % M).toNat, hmod n⟩ : Fin (m + 1)) = i.castSucc := Fin.ext (by simp [hi])
      have e2 : (⟨((n + 1) % M).toNat, hmod _⟩ : Fin (m + 1)) = i.succ :=
        Fin.ext (by simp [hd.2]; omega)
      simp only [g, len, e1, e2, hPch, hd.1]
  have hcorner : ∀ n, g n 0 ∉ range l := by
    rintro n ⟨t, ht⟩
    refine hPcorner ⟨(n % M).toNat, hmod n⟩ (-(n / M)) ⟨t, ?_⟩
    show β ^ (-(n / M)) • l t = _
    rw [ht]
    simp [g]
  -- the tails of the chain
  have hKy : y ∈ K := mem_iUnion.2 ⟨0, 0, ⟨le_rfl, (hP.length_pos 0).le⟩, hP0⟩
  have hKy' : β • y ∈ K :=
    mem_iUnion.2 ⟨Fin.last m, _, ⟨(hP.length_pos _).le, le_rfl⟩, hPm⟩
  have hKc : IsPreconnected K := hP.isPreconnected_chain hPch
  have hinner : ∀ {n : ℝ → X}, D.IsVSeg n univ → EndsBeside β (range n) (l σ) →
      ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs →
        (β ^ k • ·) '' K ⊆ connectedComponentIn (range n)ᶜ (l σ) := by
    intro n hn hb
    obtain ⟨z, hz⟩ := hb
    obtain ⟨N₁, hN₁⟩ := exists_tail_subset (γ := β)
      (fun C hC => F.finite_meet β n C hβ hn hC) hK hKc hKy hKy' (hz.mono fun k hk => hk.1)
    obtain ⟨N₂, hN₂⟩ := exists_tail_subset (γ := β⁻¹) (y := β • y)
      (fun C hC => finite_inv (F.finite_meet β n C hβ hn hC)) hK hKc hKy' (by simpa using hKy)
      (hz.mono fun k hk => hk.2)
    refine ⟨N₁ + N₂, fun k hk => ?_⟩
    rcases le_or_gt 0 k with hk' | hk'
    · exact hN₁ k (by omega)
    · simpa using hN₂ (-k) (by omega)
  obtain ⟨N₀, hN₀⟩ := hinner hn₀ hb₀
  obtain ⟨N₁, hN₁⟩ := hinner hn₁ hb₁
  obtain ⟨N₂, p, q, hpq, hp, hq⟩ := hβl.exists_tails
    (fun C hC => H.finite_meet β l C hβ hl hC) hK hKc hKy hKy'
  obtain ⟨U, V, hUV⟩ := H.sidePair l hl
  wlog hpU : connectedComponentIn (range l)ᶜ p = U generalizing U V
  · refine this V U hUV.symm ?_
    have hmem := hp N₂ le_rfl ⟨y, hKy, rfl⟩
    rcases (hUV.union_eq.symm ▸ connectedComponentIn_subset _ _ hmem :
        β ^ (N₂ : ℤ) • y ∈ U ∪ V) with h | h
    · exact absurd ((connectedComponentIn_eq hmem).trans (hUV.connectedComponentIn_eq h)) hpU
    · exact (connectedComponentIn_eq hmem).trans (hUV.symm.connectedComponentIn_eq h)
  have hqV : connectedComponentIn (range l)ᶜ q = V := by
    have hmem := hq (-N₂ : ℤ) le_rfl ⟨y, hKy, rfl⟩
    rcases (hUV.union_eq.symm ▸ connectedComponentIn_subset _ _ hmem :
        β ^ (-N₂ : ℤ) • y ∈ U ∪ V) with h | h
    · exact absurd ⟨hpU.symm ▸ h, hmem⟩ ((eq_empty_iff_forall_notMem.1 hpq) _)
    · exact (connectedComponentIn_eq hmem).trans (hUV.symm.connectedComponentIn_eq h)
  -- the sides of the two vertical leaves
  set I₀ := connectedComponentIn (range n₀)ᶜ (l σ)
  set O₀ := connectedComponentIn (range n₀)ᶜ (l 0)
  set I₁ := connectedComponentIn (range n₁)ᶜ (l σ)
  set O₁ := connectedComponentIn (range n₁)ᶜ (l a)
  have hp₀ : IsSidePair (range n₀) I₀ O₀ := (F.isSidePair H hl hn₀ f₀ h0 hσ₀).symm
  have hp₁ : IsSidePair (range n₁) I₁ O₁ := F.isSidePair H hl hn₁ f₁ hσ₁ ha
  have hcover : I₀ ∪ I₁ = univ := by
    refine eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx => ?_
    show x ∈ connectedComponentIn (range n₁)ᶜ (l σ)
    rw [F.comp_eq hl hn₁ f₁ (t' := s₀) (.inl ⟨hσ₁, hσ₀.trans hσ₁⟩)]
    refine (F.far_subset hl hn₁ hn₀ f₁ f₀ (t' := 0) (by nlinarith)).1 ?_
    by_cases hxm : x ∈ range n₀
    · exact .inr hxm
    · exact .inl ((hp₀.union_eq.symm ▸ hxm : x ∈ I₀ ∪ O₀).resolve_left hx)
  set N : ℤ := ((N₀ + N₁ + N₂ : ℕ) + 1) * M
  have htail : ∀ n, (N ≤ n → ((N₀ + N₁ + N₂ : ℕ) : ℤ) ≤ n / M) ∧
      (n < -N → n / M ≤ -((N₀ + N₁ + N₂ : ℕ) : ℤ)) := fun n =>
    ⟨fun hn => (Int.le_ediv_iff_mul_le hM).2 (by linarith),
      fun hn => Int.lt_add_one_iff.1 ((Int.ediv_lt_iff_lt_mul hM).2 (by linarith))⟩
  have hlinked : D.Linked l U V (range n₀) I₀ O₀ (range n₁) I₁ O₁ g len := by
    refine ⟨continuousOn_univ.1 hl.continuousOn, hl, hUV, hp₀, hp₁, hcover, hgp, hchain, hcorner,
      fun n t ht htl => ?_, ⟨N, fun n hn => ?_, fun n hn => ?_⟩, fun C hC => ?_⟩
    · rcases hgp.isSeg n with h | h
      · exact absurd (H.hPiece l _ _ _ hl h ht htl) (hcorner n)
      · exact H.vPiece l _ _ _ U V hl hUV h ht htl (hcorner n) (hchain n ▸ hcorner (n + 1))
    · have := (htail n).1 hn
      exact (hgK n).trans fun x hx => ⟨hpU ▸ hp (n / M) (by omega) hx, hN₀ (n / M) (by omega) hx,
        hN₁ (n / M) (by omega) hx⟩
    · have := (htail n).2 hn
      exact (hgK n).trans fun x hx => ⟨hqV ▸ hq (n / M) (by omega) hx, hN₀ (n / M) (by omega) hx,
        hN₁ (n / M) (by omega) hx⟩
    · obtain ⟨T, hT⟩ := (H.proper l hl C hC).bddAbove
      obtain ⟨T', hT'⟩ := (H.proper l hl C hC).bddBelow
      refine ⟨max (max (T + 1) (-T' + 1)) (a + 1), fun t ht => ?_⟩
      simp only [ge_iff_le, max_le_iff] at ht
      refine ⟨⟨?_, fun hc => ?_⟩, ⟨?_, fun hc => ?_⟩⟩
      · show l (-t) ∈ connectedComponentIn (range n₀)ᶜ (l 0)
        rw [F.comp_eq hl hn₀ f₀ (t' := -t) (.inl ⟨h0, by linarith⟩)]
        exact mem_connectedComponentIn
          (F.sides l n₀ hl hn₀ s₀ 0 (-t) σ f₀.symm (by linarith) hσ₀).2.1.1
      · linarith [hT' hc]
      · show l t ∈ connectedComponentIn (range n₁)ᶜ (l a)
        rw [F.comp_eq hl hn₁ f₁ (t' := t) (.inr ⟨ha, by linarith⟩)]
        exact mem_connectedComponentIn
          (F.sides l n₁ hl hn₁ s₁ 0 σ t f₁.symm hσ₁ (by linarith)).2.1.2
      · linarith [hT hc]
  -- the line of `α` reaches far into both outer sides
  have hreach : ∀ (n m' : ℝ → X) (s t t' : ℝ), D.IsVSeg n univ → D.IsVSeg m' univ → n 0 = l s →
      m' 0 = l t → (t' - t) * (s - t) < 0 → Separates α (range m') → ∀ C' : Set X, IsCompact C' →
      ((range L ∩ connectedComponentIn (range n)ᶜ (l t)) \ C').Nonempty := by
    intro n m' s t t' hn hm' e et hst hsep C' hC'
    obtain ⟨N', hN'⟩ := F.exists_tail_far hl hn hm' e et hst hsep hC hCp hy hy'
    obtain ⟨N'', hN''⟩ := exists_forall_disjoint (finite_zpow_inter hα hC hC' D)
    have hmem : ∀ k : ℤ, α ^ k • L 0 ∈ range L := fun k => by
      have key : ∀ k : ℤ, L k = α ^ k • L 0 := fun k => by
        induction k using Int.induction_on with
        | zero => simp
        | succ k ih => rw [Int.cast_add, Int.cast_one, hLp, ih, add_comm (k : ℤ), zpow_one_add,
            mul_smul]
        | pred k ih =>
          have := hLp ((-(k : ℤ) - 1 : ℤ) : ℝ)
          rw [show ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring,
            ih] at this
          rw [sub_eq_add_neg (-(k : ℤ)) 1, add_comm (-(k : ℤ)), zpow_add, zpow_neg_one, mul_smul,
            this, inv_smul_smul]
          congr 1
          push_cast
          ring
      exact ⟨k, key k⟩
    rcases hN' with h | h
    · exact ⟨_, ⟨hmem (N' + N'' : ℕ), h _ (by omega) ⟨_, hy, rfl⟩⟩,
        fun hc => (hN'' _ (by omega)).le_bot ⟨⟨_, hy, rfl⟩, hc⟩⟩
    · exact ⟨_, ⟨hmem (-(N' + N'' : ℕ)), h _ (by omega) ⟨_, hy, rfl⟩⟩,
        fun hc => (hN'' _ (by omega)).le_bot ⟨⟨_, hy, rfl⟩, hc⟩⟩
  obtain ⟨x, hxL, hxg⟩ := hlinked.inter_nonempty Q (isPreconnected_range hL) fun C' hC' =>
    ⟨hreach n₀ m₀ s₀ 0 (-1) hn₀ hm₀ f₀ e₀ (by nlinarith) t₀ C' hC',
      hreach n₁ m₁ s₁ a (a + 1) hn₁ hm₁ f₁ e₁ (by nlinarith) t₁ C' hC'⟩
  obtain ⟨n, t, ht, e⟩ := mem_iUnion.1 hxg
  obtain ⟨z, hz, e'⟩ := hgK n ⟨t, ht, e⟩
  exact connectedComponentIn_subset _ _ (hPW hz) (hZsmul _ z (e' ▸ hLZ hxL))

/-- **Crossing.** A transformation which is long enough crosses, for every choice of periodic
lines, a translate of any transformation with an anchor of length `ε`. -/
theorem exists_inter_nonempty_of_long (F : LeafFacts D) (H : CrossFacts D) (Q : ParityFacts D)
    (hmin : D.IsMinimal)
    (hgen : ∀ γ c, 0 ≤ c → D.HLong γ c → ∃ l m₀ m₁ a, c ≤ a ∧ D.IsHSeg l univ ∧ D.IsVSeg m₀ univ ∧
      D.IsVSeg m₁ univ ∧ m₀ 0 = l 0 ∧ m₁ 0 = l a ∧ Separates γ (range m₀) ∧
      Separates γ (range m₁)) {ε : ℝ} (hε : 0 < ε) :
    ∃ H₀, ∀ α β, D.HLong α H₀ → D.VAnchor β ε → ∀ L L' : ℝ → X, Continuous L → Continuous L' →
      (∀ t, L (t + 1) = α • L t) → (∀ t, L' (t + 1) = β • L' t) →
      ∃ a : G, (range L ∩ (a • ·) '' range L').Nonempty := by
  obtain ⟨H₁, hH₁, hmeet⟩ := hmin ε hε
  refine ⟨H₁ + 100 * ε, fun α β hα hβ L L' hL hL' hLp hLp' => ?_⟩
  obtain ⟨l, m₀, m₁, a, ha, hl, hm₀, hm₁, e₀, e₁, t₀, t₁⟩ := hgen α _ (by positivity) hα
  obtain ⟨g, hg, hanchor⟩ := hβ
  obtain ⟨δ, s, hs, t, ht, e⟩ := hmeet (fun u => l (u + 46 * ε)) g
    (hl.comp_add_const (46 * ε) (mapsTo_univ _ _)) hg
  set σ := s + 46 * ε
  -- the leaf seen from the anchor
  have hlg : D.IsHSeg (fun u => δ⁻¹ • l (u + σ)) univ :=
    (hl.comp_add_const σ (mapsTo_univ _ _)).smul δ⁻¹
  obtain ⟨hsep, hbeside⟩ := hanchor t ht _ hlg (by simp [σ, e])
  have hrange : (δ • ·) '' range (fun u => δ⁻¹ • l (u + σ)) = range l := by
    ext x
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u + σ, by simp⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨u - σ, rfl⟩, by simp⟩
  -- generic distances
  have hpick : ∀ b, ∃ c ∈ Ioo b (b + ε), ∃ n, D.IsVSeg n univ ∧ n 0 = l c := fun b => by
    by_contra hcon
    push Not at hcon
    exact Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 (lt_add_of_pos_right b hε))
      ((F.countable_incomplete l hl).mono fun (c : ℝ) (hc : c ∈ Ioo b (b + ε)) =>
        fun (h : ∃ n, D.IsVSeg n univ ∧ n 0 = l c) =>
          hcon c hc h.choose h.choose_spec.1 h.choose_spec.2)
  obtain ⟨s₀, hs₀, n₀, hn₀, f₀⟩ := hpick (σ - 42 * ε)
  obtain ⟨s₁, hs₁, n₁, hn₁, f₁⟩ := hpick (σ + 41 * ε)
  have hside : ∀ (c : ℝ) (n : ℝ → X), D.IsVSeg n univ → n 0 = l c → 40 * ε ≤ |c - σ| →
      EndsBeside (δ * β * δ⁻¹) (range n) (l σ) := by
    intro c n hn fn hc
    have h := (hbeside (c - σ) hc (fun u => δ⁻¹ • n u) (hn.smul _) (by simp [fn])).conj δ
    have e' : (δ • ·) '' range (fun u => δ⁻¹ • n u) = range n := by
      rw [← range_comp]
      exact congrArg range (funext fun u => by simp)
    rwa [e', show δ • g t = l σ from e.symm] at h
  obtain ⟨k, hk⟩ := not_disjoint_of_configuration F H Q (β := δ * β * δ⁻¹) (a := a) (σ := σ) hl
    hm₀ hm₁ hn₀ hn₁ e₀ e₁ f₀ f₁ (by linarith [hs₀.1, hs.1]) (by linarith [hs₀.2])
    (by linarith [hs₁.1]) (by linarith [hs₁.2, hs.2]) t₀ t₁ (hrange ▸ hsep.conj δ)
    (hside s₀ n₀ hn₀ f₀ (le_abs.2 (.inr (by linarith [hs₀.2]))))
    (hside s₁ n₁ hn₁ f₁ (le_abs.2 (.inl (by linarith [hs₁.1]))))
    hL ((continuous_const_smul δ).comp hL') hLp (L' := fun u => δ • L' u)
    (fun u => by simp [hLp', mul_smul])
  refine ⟨k * δ, ?_⟩
  rwa [show (fun u => δ • L' u) = (δ • ·) ∘ L' from rfl, range_comp, image_image,
    show (fun x => k • δ • x) = ((k * δ) • · : X → X) from funext fun x => (mul_smul k δ x).symm]
    at hk

end Surface.FlatCover
