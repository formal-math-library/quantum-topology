/-
The relative Kauffman skein module of the cylinder: the closure of a coned relative link by an
outer system is a framed link, and the number of its components.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.ClosureWindows
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Matchings
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Topology.FinitePieces

/-!
# The closure of a coned relative link of the cylinder by an outer system

A coned relative link of the cylinder together with an outer system, a family of rectangles
outside the cylinder that join the framed points in pairs, is a framed link of Euclidean space.

## Main statements

* `Skein.IsFramedPoints.notMem_interior`, `Skein.RelKauffmanCylinder.IsOuterSystem.
  disjoint_interior_arcSet`: framed points, and the rectangles of an outer system, do not meet
  the interior of the cylinder.
* `Skein.RelKauffmanCylinder.exists_closure`: the closure is swept out by a family of bands which
  carries the cross strips of the relative link.
* `Skein.RelKauffmanCylinder.card_le_of_pieces`: two families of `n` connected closed sets each,
  glued at `2n` points along two matchings, have a union with at most `n` components, and with
  exactly `n` if and only if the matchings agree.
* `Skein.RelKauffmanCylinder.exists_closure_matched`: the closure of `n` rectangles of type `m`
  by an outer system of type `m'` has at most `n` bands, and exactly `n` if and only if
  `m = m'`.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ## The outer system and the interior of the cylinder -/

/-- Framed points on the boundary of a region of a manifold without boundary do not lie in the
interior of the region. -/
theorem _root_.Skein.IsFramedPoints.notMem_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*}
    [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W]
    [BoundarylessManifold I W] {N : Set W} {k : ℕ}
    {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I N ξ) (i : Fin k) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : ξ i t ∉ interior N := by
  have h := hξ.2.2.2 i t ht
  rw [regionBoundary, ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty,
    union_empty] at h
  exact h.2

/-- The rectangles of an outer system do not meet the interior of the cylinder. -/
theorem IsOuterSystem.disjoint_interior_arcSet {n : ℕ} {ξ : Fin (2 * n) → ℝ → E3}
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ) {m' : Equiv.Perm (Fin (2 * n))} {ε' : ℝ}
    {c : Fin n → ℝ × ℝ → E3} (hc : IsOuterSystem ε' ξ m' c) :
    Disjoint (interior cyl) (arcSet c) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨j, s, t, hs0, hs1, ht, rfl⟩
  have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
  obtain ⟨i, hi⟩ := hc.2.2.2.2.1 j
  rcases hc.2.2.2.1 j (s, t) ⟨⟨hs0, hs1⟩, ht'⟩ (interior_subset hx) with h | h
  · obtain rfl : s = 0 := h
    rw [(hi t ht').1] at hx
    exact hξ.notMem_interior i ht' hx
  · obtain rfl : s = 1 := h
    rw [(hi t ht').2] at hx
    exact hξ.notMem_interior (m' i) ⟨by linarith [ht'.2], by linarith [ht'.1]⟩ hx

/-! ## The closure is a framed link -/

/-- **The closure is a framed link.**  A coned relative link together with an outer system
is swept out by a family of bands; a band of the relative link that carries a strip of a standard
picture gives a band of the closure that carries it. -/
theorem exists_closure {n k m : ℕ} (ξ : Fin (2 * n) → ℝ → E3)
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ) (m' : Equiv.Perm (Fin (2 * n))) {ε ε' : ℝ} (hε : 0 < ε)
    (hε' : 0 < ε') {c : Fin n → ℝ × ℝ → E3} (hc : IsOuterSystem ε' ξ m' c)
    {b : Fin k → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3}
    (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) (ha : IsConed ε a) :
    ∃ (N : ℕ) (B : Fin N → ℝ × ℝ → E3), IsBandFamily 𝓘(ℝ, E3) B ∧
      bandSet B = bandSet b ∪ arcSet a ∪ arcSet c ∧
      ∀ (φ : E3 → E3) (σ : ℝ × ℝ → E3), IsCrossStrip b φ σ ∨ IsArcCrossStrip a φ σ →
        IsCrossStrip B φ σ := by
  obtain ⟨N, B, hB, hset, hwin⟩ := exists_closure_windows ξ hξ m' hε hε' hc h ha
  have hdisj : Disjoint (bandSet b) (bandSet B) := by
    rw [hset, Set.disjoint_left]
    rintro x ⟨i, s, t, ht, rfl⟩ (⟨j, s', t', hs0, hs1, ht', hx⟩ | hx)
    · exact h.2.2.2.2.2.1 i j s t ht (s', t') ⟨⟨hs0, hs1⟩, abs_le.mp ht'⟩ hx.symm
    · exact Set.disjoint_left.mp (hc.disjoint_interior_arcSet hξ) (h.2.1 i s t ht) hx
  refine ⟨k + N, Fin.append b B, h.1.append hB hdisj, ?_, ?_⟩
  · rw [bandSet_append, hset, union_assoc]
  · rintro φ σ (⟨i, t₀, c₀, e, hc₀, he, hσ⟩ | ⟨j, t₀, c₀, e, hc₀, he, hσ⟩)
    · refine ⟨Fin.castAdd N i, t₀, c₀, e, hc₀, he, fun t ht s hs => ?_⟩
      rw [Fin.append_left]
      exact hσ t ht s hs
    · obtain ⟨i, α, w, e', hw, he', hwin⟩ := hwin j
      refine ⟨Fin.natAdd k i, α + w * t₀, w * c₀, e' * e, mul_ne_zero hw hc₀, ?_,
        fun t ht s hs => ?_⟩
      · rw [abs_mul, he, he', mul_one]
      · obtain ⟨h0, h1, h2⟩ := hσ t ht s hs
        have hes : |e * s| ≤ 1 := by
          rw [abs_mul, he, one_mul]
          exact abs_le.mpr hs
        rw [Fin.append_right, ← h2, ← hwin (t₀ + c₀ * t) (e * s) h0 h1 hes]
        congr 2
        · ring
        · ring

/-! ## The components of the closure of a link of rectangles -/

/-- The set swept out by one rectangle: the image of `[0, 1] × [-1, 1]`. -/
def rectSet (r : ℝ × ℝ → E3) : Set E3 :=
  r '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)

/-- The set swept out by a family of rectangles is the union of the sets swept out by the
rectangles. -/
theorem arcSet_eq_iUnion_rectSet {m : ℕ} (a : Fin m → ℝ × ℝ → E3) :
    arcSet a = ⋃ j, rectSet (a j) := by
  ext x
  simp only [arcSet, rectSet, mem_ofPred_eq, mem_iUnion, mem_image, mem_prod, mem_Icc, Prod.exists,
    abs_le]
  constructor
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    exact ⟨j, s, t, ⟨⟨hs0, hs1⟩, ht⟩, rfl⟩
  · rintro ⟨j, s, t, ⟨⟨hs0, hs1⟩, ht⟩, rfl⟩
    exact ⟨j, s, t, hs0, hs1, ht, rfl⟩

/-- The set swept out by a rectangle that is continuous on `[0, 1] × [-1, 1]` is compact. -/
theorem isCompact_rectSet {r : ℝ × ℝ → E3}
    (hr : ContinuousOn r (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) : IsCompact (rectSet r) :=
  (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hr

/-- The set swept out by a rectangle that is continuous on `[0, 1] × [-1, 1]` is connected. -/
theorem isConnected_rectSet {r : ℝ × ℝ → E3}
    (hr : ContinuousOn r (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) : IsConnected (rectSet r) :=
  ((isConnected_Icc (by norm_num)).prod (isConnected_Icc (by norm_num))).image _ hr

/-- The centre of the first end of a rectangle lies in the set swept out by it. -/
theorem zero_mem_rectSet (r : ℝ × ℝ → E3) : r (0, 0) ∈ rectSet r :=
  ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, zero_le_one⟩⟩, rfl⟩

/-- The centre of the second end of a rectangle lies in the set swept out by it. -/
theorem one_mem_rectSet (r : ℝ × ℝ → E3) : r (1, 0) ∈ rectSet r :=
  ⟨(1, 0), ⟨⟨zero_le_one, le_rfl⟩, ⟨by norm_num, zero_le_one⟩⟩, rfl⟩

/-- The framed point `ξ i` is an end of the rectangle `r`: its centre is the centre of one of the
two ends. -/
def IsEndOf {k : ℕ} (ξ : Fin k → ℝ → E3) (r : ℝ × ℝ → E3) (i : Fin k) : Prop :=
  r (0, 0) = ξ i 0 ∨ r (1, 0) = ξ i 0

/-- The centre of an end of a rectangle lies in the set swept out by it. -/
theorem IsEndOf.mem_rectSet {k : ℕ} {ξ : Fin k → ℝ → E3} {r : ℝ × ℝ → E3} {i : Fin k}
    (h : IsEndOf ξ r i) : ξ i 0 ∈ rectSet r := by
  rcases h with h | h
  · exact h ▸ zero_mem_rectSet r
  · exact h ▸ one_mem_rectSet r

/-- The centres of distinct framed points are distinct. -/
theorem eq_of_center_eq {k : ℕ} {ξ : Fin k → ℝ → E3} (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    {i j : Fin k} (h : ξ i 0 = ξ j 0) : i = j :=
  (hξ.2.2.1 i j 0 ⟨by norm_num, zero_le_one⟩ 0 ⟨by norm_num, zero_le_one⟩ h).1

/-- If a rectangle joins the framed point `i₀` to the framed point `g i₀` for an involution `g`,
the other end of an end `i` is `g i`. -/
theorem IsEndOf.map {k : ℕ} {ξ : Fin k → ℝ → E3} (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    {g : Equiv.Perm (Fin k)} (hg : g * g = 1) {r : ℝ × ℝ → E3}
    (hr : ∃ i₀, r (0, 0) = ξ i₀ 0 ∧ r (1, 0) = ξ (g i₀) 0) {i : Fin k} (h : IsEndOf ξ r i) :
    IsEndOf ξ r (g i) := by
  obtain ⟨i₀, h0, h1⟩ := hr
  rcases h with h | h
  · have : i₀ = i := eq_of_center_eq hξ (h0.symm.trans h)
    subst this
    exact Or.inr h1
  · have : g i₀ = i := eq_of_center_eq hξ (h1.symm.trans h)
    subst this
    have h2 : g (g i₀) = i₀ := by
      rw [← Equiv.Perm.mul_apply, hg, Equiv.Perm.one_apply]
    exact Or.inl (by rw [h2]; exact h0)

/-- If a rectangle joins the framed point `i₀` to the framed point `g i₀` for an involution `g`,
two ends of it are equal or exchanged by `g`. -/
theorem IsEndOf.eq_or_eq {k : ℕ} {ξ : Fin k → ℝ → E3} (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    {g : Equiv.Perm (Fin k)} (hg : g * g = 1) {r : ℝ × ℝ → E3}
    (hr : ∃ i₀, r (0, 0) = ξ i₀ 0 ∧ r (1, 0) = ξ (g i₀) 0) {i i' : Fin k} (h : IsEndOf ξ r i)
    (h' : IsEndOf ξ r i') : i' = i ∨ i' = g i := by
  obtain ⟨i₀, h0, h1⟩ := hr
  have h2 : g (g i₀) = i₀ := by
    rw [← Equiv.Perm.mul_apply, hg, Equiv.Perm.one_apply]
  have e : ∀ {x : Fin k}, IsEndOf ξ r x → x = i₀ ∨ x = g i₀ := by
    rintro x (hx | hx)
    · exact Or.inl (eq_of_center_eq hξ (hx.symm.trans h0))
    · exact Or.inr (eq_of_center_eq hξ (hx.symm.trans h1))
  rcases e h with rfl | rfl <;> rcases e h' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr h2.symm
  · exact Or.inl rfl

/-- The sets swept out by the rectangles of a family of pairwise disjoint embedded rectangles are
pairwise disjoint. -/
theorem pairwise_disjoint_rectSet {m : ℕ} {a : Fin m → ℝ × ℝ → E3}
    (hinj : ∀ j j', ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      a j p = a j' p' → j = j' ∧ p = p') : Pairwise (Disjoint on fun j => rectSet (a j)) := by
  intro j j' hne
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨p, hp, rfl⟩ ⟨p', hp', hx⟩
  exact hne (hinj j' j p' hp' p hp hx).1.symm

/-- The two ends of a rectangle of an outer system of type `m'` are exchanged by `m'`. -/
theorem exists_ends_of_isOuterSystem {n : ℕ} {ξ : Fin (2 * n) → ℝ → E3}
    {m' : Equiv.Perm (Fin (2 * n))} {ε' : ℝ} {c : Fin n → ℝ × ℝ → E3}
    (hc : IsOuterSystem ε' ξ m' c) (j : Fin n) :
    ∃ i, c j (0, 0) = ξ i 0 ∧ c j (1, 0) = ξ (m' i) 0 := by
  obtain ⟨i, hi⟩ := hc.2.2.2.2.1 j
  have h0 := hi 0 ⟨by norm_num, zero_le_one⟩
  rw [neg_zero] at h0
  exact ⟨i, h0⟩

/-- A rectangle of a relative link of the cylinder and a rectangle of an outer system that meet
have a common end: they meet in the cylinder, hence at an end of the outer rectangle, which is a
framed point, hence in the boundary, hence at an end of the inner rectangle. -/
theorem exists_isEndOf_of_inter_nonempty {n k m : ℕ} {ξ : Fin (2 * n) → ℝ → E3}
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ) {m' : Equiv.Perm (Fin (2 * n))} {ε' : ℝ}
    {c : Fin n → ℝ × ℝ → E3} (hc : IsOuterSystem ε' ξ m' c) {b : Fin k → ℝ × ℝ → E3}
    {a : Fin m → ℝ × ℝ → E3} (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) (j : Fin m) (j' : Fin n)
    (hne : (rectSet (a j) ∩ rectSet (c j')).Nonempty) :
    ∃ i, IsEndOf ξ (a j) i ∧ IsEndOf ξ (c j') i := by
  obtain ⟨x, ⟨p, hp, rfl⟩, ⟨p', hp', hx⟩⟩ := hne
  have hcyl := h.2.2.2.2.2.2.1 j p hp
  have hx' : c j' p' ∈ cyl := hx ▸ hcyl.1
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hout : ∃ i₁, ∃ τ ∈ Icc (-1 : ℝ) 1, c j' p' = ξ i₁ τ ∧ IsEndOf ξ (c j') i₁ := by
    obtain ⟨i, hi⟩ := hc.2.2.2.2.1 j'
    obtain ⟨s', t'⟩ := p'
    have ht' : t' ∈ Icc (-1 : ℝ) 1 := hp'.2
    rcases hc.2.2.2.1 j' (s', t') hp' hx' with hs | hs
    · have hs' : s' = 0 := hs
      subst hs'
      exact ⟨i, t', ht', (hi t' ht').1, Or.inl (hi 0 h0).1⟩
    · have hs' : s' = 1 := hs
      subst hs'
      refine ⟨m' i, -t', ⟨by linarith [ht'.2], by linarith [ht'.1]⟩, (hi t' ht').2, Or.inr ?_⟩
      have h1 := (hi 0 h0).2
      rwa [neg_zero] at h1
  obtain ⟨i₁, τ, hτ, hxτ, hend⟩ := hout
  refine ⟨i₁, ?_, hend⟩
  have hbd : a j p ∈ regionBoundary 𝓘(ℝ, E3) cyl := by
    rw [← hx, hxτ]
    exact hξ.2.2.2 i₁ τ hτ
  obtain ⟨i₂, i₂', hi₂⟩ := h.2.2.2.2.2.2.2.1 j
  obtain ⟨s, t⟩ := p
  have ht : t ∈ Icc (-1 : ℝ) 1 := hp.2
  rcases hcyl.2.mp hbd with hs | hs
  · have hs' : s = 0 := hs
    subst hs'
    have e1 : ξ i₂ (-t) = ξ i₁ τ := by rw [← (hi₂ t ht).1, ← hx, hxτ]
    have e2 : i₂ = i₁ :=
      (hξ.2.2.1 i₂ i₁ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ τ hτ e1).1
    subst e2
    have h1 := (hi₂ 0 h0).1
    rw [neg_zero] at h1
    exact Or.inl h1
  · have hs' : s = 1 := hs
    subst hs'
    have e1 : ξ i₂' t = ξ i₁ τ := by rw [← (hi₂ t ht).2, ← hx, hxτ]
    have e2 : i₂' = i₁ := (hξ.2.2.1 i₂' i₁ t ht τ hτ e1).1
    subst e2
    exact Or.inr (hi₂ 0 h0).2

/-- **The pieces of a closure.**  Let `P` and `Q` be two families of `n` pairwise disjoint closed
connected sets, and let `2n` points `z i` be marked on them by the relations `EP j i` and
`EQ j i` (the point `z i` is a marked point of `P j`, of `Q j`): every set carries a marked
point, every point is marked on a set of either family, the marked points of a set `P j` are
preserved by the matching `m`, those of a set `Q j` are two points exchanged by the matching
`m'`, and sets `P j`, `Q j'` that meet have a marked point in common.  If the union of all these
sets is the union of pairwise disjoint closed connected sets `D k`, there are at most `n` of
these, and exactly `n` if and only if `m = m'`. -/
theorem card_le_of_pieces {X : Type*} [TopologicalSpace X] {n : ℕ} {κ : Type*} [Fintype κ]
    (m m' : Matching n) (z : Fin (2 * n) → X) {P Q : Fin n → Set X} {D : κ → Set X}
    (EP EQ : Fin n → Fin (2 * n) → Prop)
    (hD : ∀ k, IsConnected (D k)) (hDcl : ∀ k, IsClosed (D k)) (hDd : Pairwise (Disjoint on D))
    (hDU : ⋃ k, D k = (⋃ j, P j) ∪ ⋃ j, Q j)
    (hPc : ∀ j, IsPreconnected (P j)) (hPcl : ∀ j, IsClosed (P j))
    (hPd : Pairwise (Disjoint on P))
    (hQc : ∀ j, IsPreconnected (Q j)) (hQcl : ∀ j, IsClosed (Q j))
    (hQd : Pairwise (Disjoint on Q))
    (hP0 : ∀ j i, EP j i → z i ∈ P j) (hP1 : ∀ j i, EP j i → EP j (m.1 i))
    (hP2 : ∀ j, ∃ i, EP j i) (hP3 : ∀ i, ∃ j, EP j i)
    (hQ0 : ∀ j i, EQ j i → z i ∈ Q j) (hQ1 : ∀ j i, EQ j i → EQ j (m'.1 i))
    (hQ2 : ∀ j, ∃ i, EQ j i) (hQ3 : ∀ i, ∃ j, EQ j i)
    (hQ4 : ∀ j i i', EQ j i → EQ j i' → i' = i ∨ i' = m'.1 i)
    (hPQ : ∀ j j', (P j ∩ Q j').Nonempty → ∃ i, EP j i ∧ EQ j' i) :
    Fintype.card κ ≤ n ∧ (Fintype.card κ = n ↔ m = m') := by
  classical
  have hsubP : ∀ j, P j ⊆ ⋃ k, D k := fun j =>
    hDU ▸ subset_union_of_subset_left (subset_iUnion P j) _
  have hsubQ : ∀ j, Q j ⊆ ⋃ k, D k := fun j =>
    hDU ▸ subset_union_of_subset_right (subset_iUnion Q j) _
  have hz : ∀ i, ∃ k, z i ∈ D k := by
    intro i
    obtain ⟨j, hj⟩ := hP3 i
    exact mem_iUnion.mp (hsubP j (hP0 j i hj))
  choose f hf using hz
  have key : ∀ T : Set X, IsPreconnected T → T ⊆ ⋃ k, D k → ∀ i i', z i ∈ T → z i' ∈ T →
      f i = f i' := by
    intro T hT hTsub i i' hi hi'
    have h1 : T ⊆ D (f i) :=
      FinitePieces.subset_of_inter_nonempty hDcl hDd hT hTsub ⟨z i, hi, hf i⟩
    by_contra hne
    exact (hDd hne).le_bot ⟨h1 hi', hf i'⟩
  have hfm : ∀ i, f (m.1 i) = f i := by
    intro i
    obtain ⟨j, hj⟩ := hP3 i
    exact key (P j) (hPc j) (hsubP j) _ _ (hP0 j _ (hP1 j i hj)) (hP0 j i hj)
  have hfm' : ∀ i, f (m'.1 i) = f i := by
    intro i
    obtain ⟨j, hj⟩ := hQ3 i
    exact key (Q j) (hQc j) (hsubQ j) _ _ (hQ0 j _ (hQ1 j i hj)) (hQ0 j i hj)
  have hsurj : Function.Surjective f := by
    intro k
    obtain ⟨x, hx⟩ := (hD k).nonempty
    have hx' : x ∈ (⋃ j, P j) ∪ ⋃ j, Q j := hDU ▸ mem_iUnion.mpr ⟨k, hx⟩
    rcases hx' with hx' | hx'
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx'
      obtain ⟨i, hi⟩ := hP2 j
      have h1 : P j ⊆ D k :=
        FinitePieces.subset_of_inter_nonempty hDcl hDd (hPc j) (hsubP j) ⟨x, hj, hx⟩
      refine ⟨i, ?_⟩
      by_contra hne
      exact (hDd hne).le_bot ⟨hf i, h1 (hP0 j i hi)⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx'
      obtain ⟨i, hi⟩ := hQ2 j
      have h1 : Q j ⊆ D k :=
        FinitePieces.subset_of_inter_nonempty hDcl hDd (hQc j) (hsubQ j) ⟨x, hj, hx⟩
      refine ⟨i, ?_⟩
      by_contra hne
      exact (hDd hne).le_bot ⟨hf i, h1 (hQ0 j i hi)⟩
  obtain ⟨hle, himp⟩ := card_le_of_matchings m.1 m'.1 m.2.2 m'.2.2 f hsurj hfm hfm'
  refine ⟨hle, fun h => Subtype.ext (himp h), ?_⟩
  rintro rfl
  refine le_antisymm hle ?_
  have hG2 : ∀ j₁ j₂ j', (∃ i, EP j₁ i ∧ EQ j' i) → (∃ i, EP j₂ i ∧ EQ j' i) → j₁ = j₂ := by
    rintro j₁ j₂ j' ⟨i₁, h1, h1'⟩ ⟨i₂, h2, h2'⟩
    have hP4 : ∀ i, EP j₁ i → EP j₂ i → j₁ = j₂ := by
      intro i hi hi'
      by_contra hne
      exact (hPd hne).le_bot ⟨hP0 _ _ hi, hP0 _ _ hi'⟩
    rcases hQ4 j' i₁ i₂ h1' h2' with rfl | rfl
    · exact hP4 _ h1 h2
    · exact hP4 _ (hP1 _ _ h1) h2
  set U : Fin n → Set X := fun j => P j ∪ ⋃ j' ∈ {j' | ∃ i, EP j i ∧ EQ j' i}, Q j' with hU
  have hUcl : ∀ j, IsClosed (U j) := fun j =>
    (hPcl j).union ((Set.toFinite _).isClosed_biUnion fun j' _ => hQcl j')
  have hUd : Pairwise (Disjoint on U) := by
    intro j₁ j₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x (hx | hx) (hx' | hx')
    · exact (hPd hne).le_bot ⟨hx, hx'⟩
    · obtain ⟨j', hj', hxj'⟩ := mem_iUnion₂.mp hx'
      exact hne (hG2 _ _ j' (hPQ _ _ ⟨x, hx, hxj'⟩) hj')
    · obtain ⟨j', hj', hxj'⟩ := mem_iUnion₂.mp hx
      exact hne (hG2 _ _ j' hj' (hPQ _ _ ⟨x, hx', hxj'⟩))
    · obtain ⟨j₁', hj₁', hxj₁'⟩ := mem_iUnion₂.mp hx
      obtain ⟨j₂', hj₂', hxj₂'⟩ := mem_iUnion₂.mp hx'
      have h12 : j₁' = j₂' := by
        by_contra hne'
        exact (hQd hne').le_bot ⟨hxj₁', hxj₂'⟩
      subst h12
      exact hne (hG2 _ _ _ hj₁' hj₂')
  have hUcov : ⋃ k, D k ⊆ ⋃ j, U j := by
    rw [hDU]
    rintro x (hx | hx)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨j, Or.inl hj⟩
    · obtain ⟨j', hj'⟩ := mem_iUnion.mp hx
      obtain ⟨i, hi⟩ := hQ2 j'
      obtain ⟨j, hj⟩ := hP3 i
      exact mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion₂.mpr ⟨j', ⟨i, hj, hi⟩, hj'⟩)⟩
  choose i₀ hi₀ using hP2
  have hDsub : ∀ j, D (f (i₀ j)) ⊆ U j := fun j =>
    FinitePieces.subset_of_inter_nonempty hUcl hUd (hD _).isPreconnected
      ((subset_iUnion D _).trans hUcov) ⟨z (i₀ j), hf _, Or.inl (hP0 _ _ (hi₀ j))⟩
  have hinj : Function.Injective fun j => f (i₀ j) := by
    intro j₁ j₂ h12
    have h12' : f (i₀ j₁) = f (i₀ j₂) := h12
    by_contra hne
    obtain ⟨x, hx⟩ := (hD (f (i₀ j₁))).nonempty
    exact (hUd hne).le_bot ⟨hDsub j₁ hx, hDsub j₂ (h12' ▸ hx)⟩
  simpa using Fintype.card_le_of_injective _ hinj

/-- **The components of the closure of a link of rectangles.**  If the coned relative link
consists of `n` rectangles of type `m` (no annulus) and the outer system has type `m'`, the
closure has at most `n` bands, exactly `n` if and only if `m = m'`, and at least one unless
`n = 0`. -/
theorem exists_closure_matched {n : ℕ} (ξ : Fin (2 * n) → ℝ → E3)
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ) (m m' : Matching n) {ε ε' : ℝ} (hε : 0 < ε)
    (hε' : 0 < ε') {c : Fin n → ℝ × ℝ → E3} (hc : IsOuterSystem ε' ξ m'.1 c)
    {a : Fin n → ℝ × ℝ → E3}
    (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ (fun i : Fin 0 => i.elim0) a) (ha : IsConed ε a)
    (hm : ∀ j, ∃ i, a j (0, 0) = ξ i 0 ∧ a j (1, 0) = ξ (m.1 i) 0) :
    ∃ (N : ℕ) (B : Fin N → ℝ × ℝ → E3), IsBandFamily 𝓘(ℝ, E3) B ∧
      bandSet B = arcSet a ∪ arcSet c ∧ N ≤ n ∧ (N = n ↔ m = m') ∧ (0 < n → 0 < N) := by
  obtain ⟨N, B, hB, hset, -⟩ := exists_closure_windows ξ hξ m'.1 hε hε' hc h ha
  have hca : ∀ j, ContinuousOn (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun j =>
    (h.2.2.1 j).continuousOn
  have hcc : ∀ j, ContinuousOn (c j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun j =>
    (hc.1 j).continuousOn
  have hDU : ⋃ k, band B k = (⋃ j, rectSet (a j)) ∪ ⋃ j, rectSet (c j) := by
    rw [← bandSet_eq_iUnion, hset, arcSet_eq_iUnion_rectSet, arcSet_eq_iUnion_rectSet]
  have hcard := card_le_of_pieces m m' (fun i => ξ i 0) (P := fun j => rectSet (a j))
    (Q := fun j => rectSet (c j)) (D := band B) (fun j i => IsEndOf ξ (a j) i)
    (fun j i => IsEndOf ξ (c j) i) hB.isConnected_band (fun i => (hB.isCompact_band i).isClosed)
    hB.pairwise_disjoint_band hDU (fun j => (isConnected_rectSet (hca j)).isPreconnected)
    (fun j => (isCompact_rectSet (hca j)).isClosed) (pairwise_disjoint_rectSet h.2.2.2.2.1)
    (fun j => (isConnected_rectSet (hcc j)).isPreconnected)
    (fun j => (isCompact_rectSet (hcc j)).isClosed) (pairwise_disjoint_rectSet hc.2.2.1)
    (fun j i hi => hi.mem_rectSet) (fun j i hi => hi.map hξ m.2.1 (hm j))
    (fun j => (hm j).imp fun i hi => Or.inl hi.1) h.2.2.2.2.2.2.2.2
    (fun j i hi => hi.mem_rectSet)
    (fun j i hi => hi.map hξ m'.2.1 (exists_ends_of_isOuterSystem hc j))
    (fun j => (exists_ends_of_isOuterSystem hc j).imp fun i hi => Or.inl hi.1) hc.2.2.2.2.2.1
    (fun j i i' hi hi' => hi.eq_or_eq hξ m'.2.1 (exists_ends_of_isOuterSystem hc j) hi')
    (fun j j' hne => exists_isEndOf_of_inter_nonempty hξ hc h j j' hne)
  rw [Fintype.card_fin] at hcard
  refine ⟨N, B, hB, hset, hcard.1, hcard.2, fun hn => ?_⟩
  have hmem : a ⟨0, hn⟩ (0, 0) ∈ bandSet B := by
    rw [hset]
    exact Or.inl ⟨⟨0, hn⟩, 0, 0, le_rfl, zero_le_one, by norm_num, rfl⟩
  obtain ⟨i, -⟩ := hmem
  exact i.pos

end RelKauffmanCylinder

end Skein
