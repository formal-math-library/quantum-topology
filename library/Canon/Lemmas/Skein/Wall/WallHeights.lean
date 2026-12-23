/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.VerticalPush
import Canon.Lemmas.Skein.Wall.WallFinite

/-!
# Distinct heights on the wall, by vertical diffeomorphisms

Finitely many germs of tangles whose cores cross the wall `W × ℝ` transversally are carried to
germs whose wall points have distinct heights by a smooth family of diffeomorphisms of the
thickened surface which move the points along the vertical lines only.  The cores have finitely
many wall points (`Skein.KRel.IsCoreTransverse.finite_wallParams`), over finitely many points
`x₁, …, x_r` of the wall.  At each `x_k` one vertical push (`Skein.KRel.exists_vertical_push`)
raises the wall points over `x_k` by `t_k` and fixes the points over the other `x_l`; the pushes
are applied all at once.  Wall points over one `x_k` have distinct heights already, because the
cores are embedded, and they move together; for `k ≠ l` the shifts `t_k - t_l` avoid the finitely
many differences of heights of wall points.  Shifts smaller than half the smallest gap between
the heights of wall points keep distinct heights distinct at all times.

## Main results

* `Skein.KRel.IsTangleGerm.sameParam_of_core_eq`: the cores of a germ of a tangle are embedded
  and pairwise disjoint.
* `Skein.KRel.exists_pos_forall_vertical_mem`: small vertical displacements keep a compact set
  inside an open set.
* `Skein.KRel.exists_diffeomorph_family_of_finset`: finitely many vertical pushes at once.
* `Skein.KRel.exists_diffeomorph_family_hasDistinctWallHeights`: distinct heights on the wall by
  vertical diffeomorphisms.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ### The cores of a germ are embedded -/

section Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **The cores of a germ of a tangle are embedded and pairwise disjoint**: two parameters with
the same core point are the same point of the tangle. -/
theorem IsTangleGerm.sameParam_of_core_eq (hg : IsTangleGerm I X c a) {k k' : Fin n ⊕ Fin m}
    {s s' : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (hs' : s' ∈ coreDom (n := n) (m := m) k') (h : core c a k s = core c a k' s') :
    SameParam k k' s s' := by
  rcases k with i | j <;> rcases k' with i' | j'
  · obtain ⟨rfl, z, hz⟩ := hg.closed.2.2.2.1 i i' s s' h
    exact ⟨rfl, Or.inr ⟨rfl, z, hz⟩⟩
  · exact absurd h (hg.closed_ne_arc i s j' s' hs')
  · exact absurd h.symm (hg.closed_ne_arc i' s' j s hs)
  · obtain ⟨rfl, rfl⟩ := hg.arc_injective j j' s hs s' hs' h
    exact SameParam.rfl

end Core

/-! ### Small vertical displacements -/

/-- **Small vertical displacements keep a compact set inside an open set.** -/
theorem exists_pos_forall_vertical_mem {S : Type*} [TopologicalSpace S] {K U : Set (S × ℝ)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ > 0, ∀ p ∈ K, ∀ y : ℝ, |y - p.2| < δ → (p.1, y) ∈ U := by
  have hf : Continuous fun q : (S × ℝ) × ℝ => (q.1.1, q.1.2 + q.2) := by fun_prop
  have hsub : K ×ˢ ({0} : Set ℝ) ⊆ (fun q : (S × ℝ) × ℝ => (q.1.1, q.1.2 + q.2)) ⁻¹' U := by
    rintro ⟨p, y⟩ ⟨hp, hy⟩
    obtain rfl : y = 0 := hy
    simpa using hKU hp
  obtain ⟨u, v, -, hv, hKu, h0v, huv⟩ :=
    generalized_tube_lemma hK isCompact_singleton (hU.preimage hf) hsub
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  refine ⟨δ, hδ, fun p hp y hy => ?_⟩
  have hmem : y - p.2 ∈ Metric.ball (0 : ℝ) δ := by simpa [Real.dist_eq] using hy
  simpa using huv (mk_mem_prod (hKu hp) (hδv hmem))

/-- **Generic small shifts.**  For a finite set `F` of real numbers there are numbers `t x` of
absolute value less than `b` whose differences `t x - t x'`, for distinct `x`, `x'` of a finite
set, avoid `F`. -/
theorem exists_forall_abs_lt_forall_sub_notMem {α : Type*} (B : Finset α) {F : Set ℝ}
    (hF : F.Finite) {b : ℝ} (hb : 0 < b) :
    ∃ t : α → ℝ, (∀ x, |t x| < b) ∧ ∀ x ∈ B, ∀ x' ∈ B, x ≠ x' → t x - t x' ∉ F := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, fun _ => by simpa using hb, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert x₀ B hx₀ ih =>
    obtain ⟨t, htb, htF⟩ := ih
    have hbad : ((fun q : α × ℝ => t q.1 + q.2) '' (B : Set α) ×ˢ F ∪
        (fun q : α × ℝ => t q.1 - q.2) '' (B : Set α) ×ˢ F).Finite :=
      ((B.finite_toSet.prod hF).image _).union ((B.finite_toSet.prod hF).image _)
    obtain ⟨τ, hτb, hτ⟩ := ((Ioo_infinite (neg_lt_self hb)).sdiff hbad).nonempty
    refine ⟨Function.update t x₀ τ, fun x => ?_, fun x hx x' hx' hne => ?_⟩
    · rcases eq_or_ne x x₀ with rfl | hx
      · rw [Function.update_self]
        exact abs_lt.2 hτb
      · rw [Function.update_of_ne hx]
        exact htb x
    · rcases Finset.mem_insert.1 hx with hxe | hxB <;>
        rcases Finset.mem_insert.1 hx' with hxe' | hx'B
      · exact absurd (hxe.trans hxe'.symm) hne
      · subst hxe
        have hx'0 : x' ≠ x := fun h => hx₀ (h ▸ hx'B)
        rw [Function.update_self, Function.update_of_ne hx'0]
        exact fun hmem => hτ (Or.inl ⟨(x', τ - t x'), ⟨hx'B, hmem⟩, by simp⟩)
      · subst hxe'
        have hx0 : x ≠ x' := fun h => hx₀ (h ▸ hxB)
        rw [Function.update_self, Function.update_of_ne hx0]
        exact fun hmem => hτ (Or.inr ⟨(x, t x - τ), ⟨hxB, hmem⟩, by simp⟩)
      · rw [Function.update_of_ne fun h : x = x₀ => hx₀ (h ▸ hxB),
          Function.update_of_ne fun h : x' = x₀ => hx₀ (h ▸ hx'B)]
        exact htF x hxB x' hx'B hne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-! ### Finitely many vertical pushes at once -/

/-- **Finitely many vertical pushes at once.**  For every point `x` of a finite set `B` of the
surface let `φ` be a smooth family of diffeomorphisms of the thickened surface, starting at the
identity, which move points along the vertical lines only, move only points over `R x`, never by
more than `|t x|`, and at the times `v ≥ 1` raise by `t x` the points over `x` whose height is in
`[-h, h]`.  If no point of `B` lies in the set `R x'` of another one, there is one such family
which moves only points over the union of the sets `R x`, never by more than the sum of the
`|t x|`, and at the times `v ≥ 1` raises by `t x` the points over every `x` of `B` whose height
is in `[-h, h]`. -/
theorem exists_diffeomorph_family_of_finset (B : Finset S) (R : S → Set S) (t : S → ℝ) (h : ℝ)
    (hR : ∀ x ∈ B, ∀ x' ∈ B, x ≠ x' → x ∉ R x')
    (hφ : ∀ x ∈ B, ∃ φ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × S × ℝ => φ q.1 q.2) ∧ (∀ p, φ 0 p = p) ∧
      (∀ v p, (φ v p).1 = p.1) ∧ (∀ v p, p.1 ∉ R x → φ v p = p) ∧
      (∀ v p, |(φ v p).2 - p.2| ≤ |t x|) ∧
      ∀ v, 1 ≤ v → ∀ y ∈ Icc (-h) h, φ v (x, y) = (x, y + t x)) :
    ∃ Ψ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × S × ℝ => Ψ q.1 q.2) ∧ (∀ p, Ψ 0 p = p) ∧
      (∀ v p, (Ψ v p).1 = p.1) ∧ (∀ v p, (∀ x ∈ B, p.1 ∉ R x) → Ψ v p = p) ∧
      (∀ v p, |(Ψ v p).2 - p.2| ≤ ∑ x ∈ B, |t x|) ∧
      ∀ v, 1 ≤ v → ∀ x ∈ B, ∀ y ∈ Icc (-h) h, Ψ v (x, y) = (x, y + t x) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Diffeomorph.refl _ _ _, contMDiff_snd, fun p => rfl, fun v p => rfl,
      fun v p _ => rfl, fun v p => by simp, fun v _ x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert x₀ B hx₀ ih =>
    obtain ⟨Ψ, hΨ, hΨ0, hΨv, hΨfix, hΨd, hΨ1⟩ := ih
      (fun x hx x' hx' => hR x (Finset.mem_insert_of_mem hx) x' (Finset.mem_insert_of_mem hx'))
      fun x hx => hφ x (Finset.mem_insert_of_mem hx)
    obtain ⟨φ, hφs, hφ0, hφv, hφfix, hφd, hφ1⟩ := hφ x₀ (Finset.mem_insert_self x₀ B)
    refine ⟨fun v => (φ v).trans (Ψ v), ?_, fun p => ?_, fun v p => ?_, fun v p hp => ?_,
      fun v p => ?_, fun v hv x hx y hy => ?_⟩
    · exact hΨ.comp (contMDiff_fst.prodMk hφs)
    · show Ψ 0 (φ 0 p) = p
      rw [hφ0, hΨ0]
    · show (Ψ v (φ v p)).1 = p.1
      rw [hΨv, hφv]
    · show Ψ v (φ v p) = p
      rw [hφfix v p (hp x₀ (Finset.mem_insert_self x₀ B))]
      exact hΨfix v p fun x hx => hp x (Finset.mem_insert_of_mem hx)
    · show |(Ψ v (φ v p)).2 - p.2| ≤ _
      rw [Finset.sum_insert hx₀]
      have h1 := hΨd v (φ v p)
      have h2 := hφd v p
      have h3 := abs_add_le ((Ψ v (φ v p)).2 - (φ v p).2) ((φ v p).2 - p.2)
      rw [sub_add_sub_cancel] at h3
      linarith
    · show Ψ v (φ v (x, y)) = (x, y + t x)
      rcases Finset.mem_insert.1 hx with hxe | hxB
      · subst hxe
        rw [hφ1 v hv y hy]
        exact hΨfix v _ fun x' hx' => hR x (Finset.mem_insert_self _ _) x'
          (Finset.mem_insert_of_mem hx') fun h => hx₀ (h ▸ hx')
      · rw [hφfix v (x, y) (hR x hx x₀ (Finset.mem_insert_self _ _) fun h => hx₀ (h ▸ hxB))]
        exact hΨ1 v hv x hxB y hy

/-! ### Distinct heights on the wall -/

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- **Distinct heights on the wall, by vertical diffeomorphisms.**  Finitely many germs of
tangles whose cores cross the wall transversally are carried to germs whose wall points have
distinct heights by the end of one smooth family of diffeomorphisms `Ψ v` of the thickened
surface, starting at the identity, which move points along the vertical lines only, fix the
points over a closed set `Q` off the wall and over the boundary, map given compact sets `K k`
into given open sets `U k` containing them, and keep the heights distinct, at all times, for the
germs whose wall points have distinct heights. -/
theorem exists_diffeomorph_family_hasDistinctWallHeights [T2Space S]
    (o : Manifold.Orientation I S) {W X : Set S} (hW : IsClosed W)
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source) {ι : Type*} [Finite ι]
    {n m : ι → ℕ} {c : ∀ j, Fin (n j) → ℝ × ℝ → S × ℝ} {a : ∀ j, Fin (m j) → ℝ × ℝ → S × ℝ}
    (hg : ∀ j, IsTangleGerm I X (c j) (a j)) (htr : ∀ j, IsCoreTransverse o W (c j) (a j))
    {Q : Set S} (hQ : IsClosed Q) (hQW : Disjoint Q W) {κ : Type*} [Finite κ]
    {K U : κ → Set (S × ℝ)} (hK : ∀ k, IsCompact (K k)) (hU : ∀ k, IsOpen (U k))
    (hKU : ∀ k, K k ⊆ U k) :
    ∃ Ψ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × S × ℝ => Ψ q.1 q.2) ∧ (∀ x, Ψ 0 x = x) ∧
      (∀ v x, (Ψ v x).1 = x.1) ∧ (∀ v x, x.1 ∈ Q ∪ I.boundary S → Ψ v x = x) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ k, Ψ v '' K k ⊆ U k) ∧
      (∀ j, HasDistinctWallHeights W (fun i q => Ψ 1 (c j i q)) (fun i q => Ψ 1 (a j i q))) ∧
      ∀ j, HasDistinctWallHeights W (c j) (a j) → ∀ v ∈ Icc (0 : ℝ) 1,
        HasDistinctWallHeights W (fun i q => Ψ v (c j i q)) (fun i q => Ψ v (a j i q)) := by
  classical
  -- The wall points of the cores of all the germs form a finite set `P`.
  let P : Set (S × ℝ) := ⋃ j, (fun x : (Fin (n j) ⊕ Fin (m j)) × ℝ => core (c j) (a j) x.1 x.2) ''
    wallParams W (c j) (a j)
  have hPfin : P.Finite :=
    finite_iUnion fun j => ((htr j).finite_wallParams hW hchart (hg j)).image _
  have hPW : ∀ p ∈ P, p.1 ∈ W := by
    intro p hp
    obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.1 hp
    exact hx.2.2
  have hPmem : ∀ j (k : Fin (n j) ⊕ Fin (m j)), ∀ s ∈ coreDom (n := n j) (m := m j) k,
      (core (c j) (a j) k s).1 ∈ W → core (c j) (a j) k s ∈ P := by
    intro j k s hs hsW
    rcases k with i | i
    · have hcore : core (c j) (a j) (Sum.inl i) (Int.fract s) = core (c j) (a j) (Sum.inl i) s :=
        SameParam.core_eq (hg j) ⟨rfl, Or.inr ⟨rfl, ⌊s⌋, (Int.fract_add_floor s).symm⟩⟩
      refine mem_iUnion.2 ⟨j, (Sum.inl i, Int.fract s),
        ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, fun _ => Int.fract_lt_one s, ?_⟩, hcore⟩
      show (core (c j) (a j) (Sum.inl i) (Int.fract s)).1 ∈ W
      rw [hcore]
      exact hsW
    · exact mem_iUnion.2 ⟨j, (Sum.inr i, s), ⟨hs, fun h => (Bool.false_ne_true h).elim, hsW⟩, rfl⟩
  -- Their base points form a finite set `B` of points of the wall; their heights are bounded.
  have hBfin : (Prod.fst '' P).Finite := hPfin.image _
  have hB : ∀ p ∈ P, p.1 ∈ hBfin.toFinset := fun p hp =>
    hBfin.mem_toFinset.2 (mem_image_of_mem _ hp)
  have hBW : ∀ x ∈ hBfin.toFinset, x ∈ W := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hBfin.mem_toFinset.1 hx
    exact hPW p hp
  generalize hBfin.toFinset = B at hB hBW
  obtain ⟨h, hh⟩ : ∃ h : ℝ, ∀ p ∈ P, p.2 ∈ Icc (-h) h := by
    obtain ⟨h, hh⟩ := (hPfin.image fun p : S × ℝ => |p.2|).bddAbove
    exact ⟨h, fun p hp => abs_le.1 (hh (mem_image_of_mem _ hp))⟩
  -- The differences of the heights of the wall points, and the smallest gap between them.
  let F : Set ℝ := (fun q : (S × ℝ) × S × ℝ => q.2.2 - q.1.2) '' P ×ˢ P
  have hF : F.Finite := (hPfin.prod hPfin).image _
  have hFmem : ∀ p ∈ P, ∀ p' ∈ P, p'.2 - p.2 ∈ F := fun p hp p' hp' =>
    ⟨(p, p'), ⟨hp, hp'⟩, rfl⟩
  obtain ⟨γ, hγ, hγF⟩ : ∃ γ > 0, ∀ d ∈ F, d ≠ 0 → γ ≤ |d| := by
    obtain ⟨γ, hγ, hball⟩ := Metric.isOpen_iff.1
      (hF.subset (sdiff_subset (t := {0}))).isClosed.isOpen_compl 0 fun h0 => h0.2 rfl
    exact ⟨γ, hγ, fun d hd hd0 => le_of_not_gt fun hlt =>
      hball (show d ∈ Metric.ball (0 : ℝ) γ by simpa [Real.dist_eq] using hlt) ⟨hd, hd0⟩⟩
  -- One vertical push at every base point, supported off `Q`, the boundary and the other
  -- base points.
  have key : ∀ x ∈ B, ∃ R : Set S, ∃ ε > 0, Disjoint R (Q ∪ I.boundary S) ∧
      (∀ x' ∈ B, x' ≠ x → x' ∉ R) ∧ ∀ t : ℝ, |t| < ε →
        ∃ φ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
          ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
            (fun q : ℝ × S × ℝ => φ q.1 q.2) ∧ (∀ p, φ 0 p = p) ∧
          (∀ v p, (φ v p).1 = p.1) ∧ (∀ v p, p.1 ∉ R → φ v p = p) ∧
          (∀ v p, |(φ v p).2 - p.2| ≤ |t|) ∧
          ∀ v, 1 ≤ v → ∀ y ∈ Icc (-h) h, φ v (x, y) = (x, y + t) := by
    intro x hx
    obtain ⟨e, ψ, hψ, hxe⟩ := hchart x (hBW x hx)
    have hN : Qᶜ \ ((B : Set S) \ {x}) ∈ 𝓝 x :=
      (hQ.isOpen_compl.sdiff (B.finite_toSet.subset sdiff_subset).isClosed).mem_nhds
        ⟨fun hxQ => hQW.le_bot ⟨hxQ, hBW x hx⟩, fun hx' => hx'.2 rfl⟩
    obtain ⟨D, hD, -, ε, hε, hφ⟩ := exists_vertical_push hψ.isFibreChart hψ.height hxe hN h
    refine ⟨(Qᶜ \ ((B : Set S) \ {x})) ∩ e.source, ε, hε, ?_, fun x' hx' hne hmem =>
      hmem.1.2 ⟨hx', hne⟩, fun t ht => ?_⟩
    · rw [Set.disjoint_left]
      rintro y ⟨⟨hyQ, -⟩, hye⟩ (hy | hy)
      · exact hyQ hy
      · exact (ModelWithCorners.disjoint_interior_boundary (I := I) (M := S)).le_bot
          ⟨hψ.isInteriorPoint hye, hy⟩
    · obtain ⟨φ, h1, h2, h3, h4, h5, h6⟩ := hφ t ht
      exact ⟨φ, h1, h2, h3, h4, h5, fun v hv y hy => h6 v hv (x, y) (mem_of_mem_nhds hD) hy⟩
  choose! R ε hε hRQ hRB hφ using key
  -- The bound `δ` of the total displacement.
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, ∀ p ∈ K k, ∀ y : ℝ, |y - p.2| ≤ δ → (p.1, y) ∈ U k := by
    refine Filter.eventually_all.2 fun k => ?_
    obtain ⟨δ, hδ, hδK⟩ := exists_pos_forall_vertical_mem (hK k) (hU k) (hKU k)
    filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ' p hp y hy using
      hδK p hp y (hy.trans_lt hδ'.2)
  have hε' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ B, δ < ε x :=
    (Filter.eventually_all_finset B).2 fun x hx => by
      filter_upwards [Ioo_mem_nhdsGT (hε x hx)] with δ hδ using hδ.2
  have hγ' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < γ / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hγ)] with δ hδ using hδ.2
  obtain ⟨δ, ⟨hδK, hδε, hδγ⟩, hδ0⟩ := ((hδ.and (hε'.and hγ')).and self_mem_nhdsWithin).exists
  have hδ0 : 0 < δ := hδ0
  -- Generic shifts.
  have hcard : (0 : ℝ) < B.card + 1 := by positivity
  obtain ⟨t, htb, htF⟩ := exists_forall_abs_lt_forall_sub_notMem B hF (div_pos hδ0 hcard)
  have htδ : ∀ x, |t x| < δ := fun x =>
    (htb x).trans_le (div_le_self hδ0.le (by linarith [(Nat.cast_nonneg B.card : (0 : ℝ) ≤ _)]))
  have hsum : ∑ x ∈ B, |t x| ≤ δ := by
    calc ∑ x ∈ B, |t x| ≤ ∑ _x ∈ B, δ / (B.card + 1) :=
          Finset.sum_le_sum fun x _ => (htb x).le
      _ = B.card * (δ / (B.card + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ δ := by
        rw [← mul_div_assoc, div_le_iff₀ hcard]
        nlinarith [(Nat.cast_nonneg B.card : (0 : ℝ) ≤ _)]
  -- The pushes at once.
  obtain ⟨Ψ, hΨ, hΨ0, hΨv, hΨfix, hΨd, hΨ1⟩ := exists_diffeomorph_family_of_finset (I := I) B R
    t h (fun x hx x' hx' hne => hRB x' hx' x hx hne)
    fun x hx => hφ x hx (t x) ((htδ x).trans (hδε x hx))
  refine ⟨Ψ, hΨ, hΨ0, hΨv, fun v p hp => hΨfix v p fun x hx hpR =>
    (hRQ x hx).le_bot ⟨hpR, hp⟩, ?_, ?_, ?_⟩
  · rintro v - k _ ⟨p, hp, rfl⟩
    have h1 : Ψ v p = (p.1, (Ψ v p).2) := Prod.ext (hΨv v p) rfl
    rw [h1]
    exact hδK k p hp _ ((hΨd v p).trans hsum)
  · intro j k k' s hs s' hs' hsW hs'W _ hheight
    simp only [core_comp] at hsW hs'W hheight
    rw [hΨv] at hsW hs'W
    have hp := hPmem j k s hs hsW
    have hp' := hPmem j k' s' hs' hs'W
    have e1 : Ψ 1 (core (c j) (a j) k s) = ((core (c j) (a j) k s).1,
        (core (c j) (a j) k s).2 + t (core (c j) (a j) k s).1) :=
      hΨ1 1 le_rfl _ (hB _ hp) _ (hh _ hp)
    have e2 : Ψ 1 (core (c j) (a j) k' s') = ((core (c j) (a j) k' s').1,
        (core (c j) (a j) k' s').2 + t (core (c j) (a j) k' s').1) :=
      hΨ1 1 le_rfl _ (hB _ hp') _ (hh _ hp')
    rw [e1, e2] at hheight
    by_cases hpp : (core (c j) (a j) k s).1 = (core (c j) (a j) k' s').1
    · refine (hg j).sameParam_of_core_eq hs hs' (Prod.ext hpp ?_)
      rw [hpp] at hheight
      exact add_right_cancel hheight
    · have h1 := htF _ (hB _ hp) _ (hB _ hp') hpp
      have h2 := hFmem _ hp _ hp'
      rw [show (core (c j) (a j) k' s').2 - (core (c j) (a j) k s).2 =
        t (core (c j) (a j) k s).1 - t (core (c j) (a j) k' s').1 by linarith] at h2
      exact absurd h2 h1
  · intro j hd v _ k k' s hs s' hs' hsW hs'W hcomp hheight
    simp only [core_comp] at hsW hs'W hcomp hheight
    rw [hΨv] at hsW hs'W
    rw [hΨv, hΨv] at hcomp
    have hp := hPmem j k s hs hsW
    have hp' := hPmem j k' s' hs' hs'W
    refine hd k k' s hs s' hs' hsW hs'W hcomp ?_
    by_contra hne
    have hgap := hγF _ (hFmem _ hp _ hp') (sub_ne_zero.2 (Ne.symm hne))
    have h1 := abs_le.1 ((hΨd v (core (c j) (a j) k s)).trans hsum)
    have h2 := abs_le.1 ((hΨd v (core (c j) (a j) k' s')).trans hsum)
    rcases le_abs.1 hgap with h3 | h3 <;> linarith

end Skein.KRel
