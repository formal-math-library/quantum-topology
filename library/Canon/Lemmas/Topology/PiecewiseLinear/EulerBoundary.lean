/-
The Euler characteristic of the boundary of a combinatorial manifold.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Adapted
import Canon.Lemmas.HandleCalculus.Collapse.Euler
import Canon.Lemmas.FurtherNotions.LinkInvariance.BoundaryRule
import Canon.Lemmas.Topology.SpineModels.EulerSums
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary

/-!
# Euler characteristics of boundaries and unions

The Euler characteristic of a finite complex is its alternating number of faces.

* `Geometry.SimplicialComplex.IsCombinatorialManifoldWithBoundary.euler_sum`: the faces off the
  boundary of a combinatorial manifold have, up to the sign of the dimension, the same Euler
  characteristic as the manifold.
* `Geometry.SimplicialComplex.euler_sum_union`: the Euler characteristic of a union of two
  polyhedra.
* `Geometry.SimplicialComplex.euler_sum_eq_one_of_ball_removed`: a closed combinatorial 3-manifold
  without an open ball has Euler characteristic one.
-/

open Finset

/-- The sign of a nonempty set by its dimension and by its size. -/
theorem Finset.neg_one_pow_card_sub_one {α : Type*} {a : Finset α} (ha : a.Nonempty) :
    (-1 : ℤ) ^ (a.card - 1) = -(-1) ^ a.card := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ha.card_pos
  rw [hk, Nat.add_sub_cancel, pow_succ, mul_neg_one, neg_neg]

/-- The alternating number of nonempty subsets of a nonempty set. -/
theorem Finset.sum_erase_empty_powerset {α : Type*} [DecidableEq α] {x : Finset α}
    (hx : x.Nonempty) : ∑ a ∈ x.powerset.erase ∅, (-1 : ℤ) ^ (a.card - 1) = 1 := by
  rw [sum_congr rfl fun a ha => neg_one_pow_card_sub_one
    (nonempty_iff_ne_empty.2 (mem_erase.1 ha).1), sum_neg_distrib,
    sum_erase_eq_sub (empty_mem_powerset x), sum_powerset_neg_one_pow_card_of_nonempty hx]
  simp

namespace Geometry.SimplicialComplex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}

/-- The Euler characteristic of a complex that is PL homeomorphic to an abstract complex. -/
theorem euler_sum_of_plEquiv_onFinsupp {m : ℕ} {P : PreAbstractSimplicialComplex (Fin m)}
    {F : Finset (Finset (Fin m))} (hF : ∀ a, a ∈ F ↔ a ∈ P.faces) (e : PLEquiv K (onFinsupp P))
    (hK : K.faces.Finite) :
    ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card - 1) = ∑ a ∈ F, (-1 : ℤ) ^ (a.card - 1) := by
  rw [← SpineModels.euler_sum_realise P F hF]
  refine HandleCalculus.euler_sum_eq_of_plEquiv (e.trans (PLEquiv.ofLinearBijOn
    (finite_faces_onFinsupp P) (SpineModels.finite_faces_realise P) Finsupp.lcoeFun ?_)) hK _
  rw [SpineModels.realise, space_imageOfInjOn]
  exact (SpineModels.injOn_lcoeFun _).bijOn_image

/-- A combinatorial ball has Euler characteristic one. -/
theorem IsCombinatorialBall.euler_sum {m : ℕ} (h : K.IsCombinatorialBall m)
    (hK : K.faces.Finite) : ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card - 1) = 1 := by
  obtain ⟨e⟩ := h
  rw [euler_sum_of_plEquiv_onFinsupp (F := univ.powerset.erase ∅) (fun a => ?_) e hK,
    sum_erase_empty_powerset univ_nonempty]
  exact (show a ∈ univ.powerset.erase ∅ ↔ a.Nonempty by simp [nonempty_iff_ne_empty])

/-- A combinatorial sphere of dimension `m` has Euler characteristic `1 + (-1) ^ m`. -/
theorem IsCombinatorialSphere.euler_sum {m : ℕ} (h : K.IsCombinatorialSphere m)
    (hK : K.faces.Finite) : ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card - 1) = 1 + (-1) ^ m := by
  obtain ⟨e⟩ := h
  rw [euler_sum_of_plEquiv_onFinsupp (F := (univ.powerset.erase ∅).erase univ) (fun a => ?_) e hK]
  · rw [sum_erase_eq_sub (by simp [univ_nonempty.ne_empty]), sum_erase_empty_powerset univ_nonempty]
    simp [pow_succ]
  · exact (show a ∈ (univ.powerset.erase ∅).erase univ ↔ a.Nonempty ∧ a ≠ univ by
      simp [nonempty_iff_ne_empty, and_comm])

open scoped Classical in
/-- **The Euler characteristic of the boundary**: the faces off the boundary count as the manifold,
with the sign of its dimension. -/
theorem IsCombinatorialManifoldWithBoundary.euler_sum {n : ℕ}
    (h : K.IsCombinatorialManifoldWithBoundary n) (hK : K.faces.Finite)
    (hb : (K.boundary n).faces.Finite) :
    ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card - 1) = (-1) ^ n *
      (∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card - 1) -
        ∑ s ∈ hb.toFinset, (-1 : ℤ) ^ (s.card - 1)) := by
  have hlink : ∀ s, (K.link s).faces.Finite := fun s => hK.subset fun t ht => ht.1
  have h1 : ∀ w ∈ hK.toFinset, ∑ s ∈ hK.toFinset with s ⊆ w, (-1 : ℤ) ^ (w.card + s.card) =
      (-1) ^ (w.card - 1) := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    have hwne := K.nonempty_of_mem_faces hw
    have hset : {s ∈ hK.toFinset | s ⊆ w} = w.powerset.erase ∅ := by
      ext s
      simp only [mem_filter, Set.Finite.mem_toFinset, mem_erase, mem_powerset]
      exact ⟨fun hs => ⟨(K.nonempty_of_mem_faces hs.1).ne_empty, hs.2⟩,
        fun hs => ⟨K.down_closed hw hs.2 (nonempty_iff_ne_empty.2 hs.1), hs.2⟩⟩
    have hsum := sum_erase_empty_powerset hwne
    rw [sum_congr rfl fun a ha => neg_one_pow_card_sub_one
      (nonempty_iff_ne_empty.2 (mem_erase.1 ha).1), sum_neg_distrib] at hsum
    rw [hset, sum_congr rfl fun s _ => pow_add _ _ _, ← mul_sum, neg_one_pow_card_sub_one hwne]
    linear_combination -(-1 : ℤ) ^ w.card * hsum
  have h2 : ∀ s ∈ hK.toFinset, ∑ w ∈ hK.toFinset with s ⊆ w, (-1 : ℤ) ^ (w.card + s.card) =
      1 - ∑ t ∈ (hlink s).toFinset, (-1 : ℤ) ^ (t.card - 1) := by
    intro s hs
    rw [Set.Finite.mem_toFinset] at hs
    have hset : {w ∈ hK.toFinset | s ⊆ w} = insert s ((hlink s).toFinset.image (s ∪ ·)) := by
      ext w
      simp only [mem_filter, Set.Finite.mem_toFinset, mem_insert, mem_image]
      constructor
      · rintro ⟨hw, hsw⟩
        refine or_iff_not_imp_left.2 fun hne => ⟨w \ s, ⟨K.down_closed hw sdiff_subset
          (sdiff_nonempty.2 fun h' => hne (h'.antisymm hsw)), disjoint_sdiff, ?_⟩,
          union_sdiff_of_subset hsw⟩
        rwa [union_sdiff_of_subset hsw]
      · rintro (rfl | ⟨t, ht, rfl⟩)
        exacts [⟨hs, subset_rfl⟩, ⟨ht.2.2, subset_union_left⟩]
    have hdisj : ∀ t ∈ (hlink s).toFinset, t.Nonempty ∧ Disjoint s t := fun t ht => by
      rw [Set.Finite.mem_toFinset] at ht
      exact ⟨K.nonempty_of_mem_faces ht.1, ht.2.1⟩
    rw [hset, sum_insert, sum_image, sub_eq_add_neg, ← sum_neg_distrib]
    · refine congrArg₂ (· + ·) (Even.neg_one_pow ⟨_, rfl⟩) (sum_congr rfl fun t ht => ?_)
      obtain ⟨hne, hd⟩ := hdisj t ht
      rw [neg_one_pow_card_sub_one hne, neg_neg, card_union_of_disjoint hd, add_right_comm, pow_add,
        Even.neg_one_pow ⟨_, rfl⟩, one_mul]
    · intro t ht u hu htu
      rw [← sdiff_eq_self_of_disjoint (hdisj t ht).2.symm, ← union_sdiff_left,
        show s ∪ t = s ∪ u from htu, union_sdiff_left,
        sdiff_eq_self_of_disjoint (hdisj u hu).2.symm]
    · rintro hmem
      obtain ⟨t, ht, hst⟩ := mem_image.1 hmem
      obtain ⟨⟨x, hx⟩, hd⟩ := hdisj t ht
      exact disjoint_left.1 hd (hst ▸ mem_union_right s hx) hx
  have h3 : ∀ s ∈ hK.toFinset, 1 - ∑ t ∈ (hlink s).toFinset, (-1 : ℤ) ^ (t.card - 1) =
      if s ∈ hb.toFinset then 0 else (-1) ^ n * (-1) ^ (s.card - 1) := by
    intro s hs
    rw [Set.Finite.mem_toFinset] at hs
    have hfree := FurtherNotions.LinkInvariance.exists_free_iff_isCombinatorialBall_link h hs
    obtain ⟨hcard, hsb⟩ := FurtherNotions.LinkInvariance.card_le_and_link_face h hs
    split_ifs with hmem
    · rw [Set.Finite.mem_toFinset] at hmem
      rw [(hfree.1 hmem.2).2.euler_sum, sub_self]
    · rw [Set.Finite.mem_toFinset] at hmem
      by_cases hn : s.card ≤ n
      · have hsphere := (hsb hn).resolve_right fun h' => hmem ⟨hs, hfree.2 ⟨hn, h'⟩⟩
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (K.nonempty_of_mem_faces hs).card_pos
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hn
        rw [hsphere.euler_sum, hj, Nat.add_sub_cancel_left, hk, Nat.add_sub_cancel]
        have : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
        linear_combination (-1 : ℤ) ^ j * this
      · have hempty : (hlink s).toFinset = ∅ := by
          refine eq_empty_of_forall_notMem fun t ht => ?_
          rw [Set.Finite.mem_toFinset] at ht
          have := (FurtherNotions.LinkInvariance.card_le_and_link_face h ht.2.2).1
          rw [card_union_of_disjoint ht.2.1] at this
          have := (K.nonempty_of_mem_faces ht.1).card_pos
          omega
        rw [hempty, sum_empty, show s.card = n + 1 by omega, Nat.add_sub_cancel, ← pow_add,
          Even.neg_one_pow ⟨_, rfl⟩, sub_zero]
  have hsub : hb.toFinset ⊆ hK.toFinset := Set.Finite.toFinset_subset_toFinset.2 fun t ht => ht.1
  rw [mul_sub, mul_sum, mul_sum, eq_sub_iff_add_eq, ← sum_congr rfl h1,
    sum_comm' (t' := hK.toFinset) (s' := fun s => {w ∈ hK.toFinset | s ⊆ w}) (by simp; tauto),
    sum_congr rfl h2, sum_congr rfl h3, ← sum_sdiff hsub, ← sum_sdiff hsub,
    sum_congr rfl fun s hs => if_neg (mem_sdiff.1 hs).2, sum_eq_zero fun s hs => if_pos hs,
    add_zero]

/-- **The Euler characteristic of a union** of two polyhedra. -/
theorem euler_sum_union {A B I : SimplicialComplex ℝ E} (hK : K.faces.Finite) (hA : A.faces.Finite)
    (hB : B.faces.Finite) (hI : I.faces.Finite) (hunion : A.space ∪ B.space = K.space)
    (hinter : A.space ∩ B.space = I.space) :
    ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card - 1) + ∑ s ∈ hI.toFinset, (-1 : ℤ) ^ (s.card - 1) =
      ∑ s ∈ hA.toFinset, (-1 : ℤ) ^ (s.card - 1) + ∑ s ∈ hB.toFinset, (-1 : ℤ) ^ (s.card - 1) := by
  classical
  obtain ⟨M, T, hM, hMs, hT⟩ := HandleCalculus.exists_common_triangulation ![A, B, I] fun i => by
    fin_cases i <;> assumption
  have hfin : ∀ i, (T i).faces.Finite := fun i => hM.subset (hT i).1
  have hIA : I.space ⊆ A.space := hinter ▸ Set.inter_subset_left
  have hMK : M.space = K.space := by
    rw [hMs, ← hunion]
    refine Set.Subset.antisymm (Set.iUnion_subset fun i => ?_) (Set.union_subset
      (Set.subset_iUnion_of_subset 0 subset_rfl) (Set.subset_iUnion_of_subset 1 subset_rfl))
    fin_cases i
    exacts [Set.subset_union_left, Set.subset_union_right, hIA.trans Set.subset_union_left]
  have hmem : ∀ i σ, σ ∈ (T i).faces ↔
      σ ∈ M.faces ∧ convexHull ℝ (σ : Set E) ⊆ (![A, B, I] i).space := fun i σ =>
    ⟨fun h => ⟨(hT i).1 h, (hT i).2.1 ▸ (T i).convexHull_subset_space h⟩,
      fun h => (hT i).2.2.2 σ h.1 h.2⟩
  have key : ∀ i, ∀ σ ∈ M.faces, ∑ v ∈ σ, (σ.card : ℝ)⁻¹ • v ∈ (![A, B, I] i).space →
      σ ∈ (T i).faces := fun i σ hσ hc => by
    rw [← (hT i).2.1] at hc
    obtain ⟨τ, hτ, hcτ⟩ := mem_space_iff.1 hc
    have hne := M.nonempty_of_mem_faces hσ
    have := M.inter_subset_convexHull hσ ((hT i).1 hτ)
      ⟨HandleCalculus.centre_mem_convexHull hne, hcτ⟩
    rw [← coe_inter] at this
    exact (T i).down_closed hτ (inter_eq_left.1 (HandleCalculus.eq_of_centre_mem (M.indep hσ) hne
      inter_subset_left this)) hne
  rw [← HandleCalculus.euler_sum_eq_of_homeomorph (.setCongr hMK) hM hK,
    ← HandleCalculus.euler_sum_eq_of_homeomorph (L := A) (.setCongr (hT 0).2.1) (hfin 0) hA,
    ← HandleCalculus.euler_sum_eq_of_homeomorph (L := B) (.setCongr (hT 1).2.1) (hfin 1) hB,
    ← HandleCalculus.euler_sum_eq_of_homeomorph (L := I) (.setCongr (hT 2).2.1) (hfin 2) hI]
  refine Eq.trans ?_ sum_union_inter
  congr 2 <;> ext σ <;> simp only [Set.Finite.mem_toFinset, mem_union, mem_inter]
  · refine ⟨fun hσ => ?_, fun h => h.elim (fun h => (hT 0).1 h) fun h => (hT 1).1 h⟩
    have hc : ∑ v ∈ σ, (σ.card : ℝ)⁻¹ • v ∈ A.space ∪ B.space := hunion ▸ hMK ▸
      M.convexHull_subset_space hσ
        (HandleCalculus.centre_mem_convexHull (M.nonempty_of_mem_faces hσ))
    exact hc.imp (key 0 σ hσ) (key 1 σ hσ)
  · rw [hmem, hmem, hmem]
    change _ ∧ _ ⊆ I.space ↔ (_ ∧ _ ⊆ A.space) ∧ _ ∧ _ ⊆ B.space
    rw [← hinter, Set.subset_inter_iff]
    tauto

open scoped Classical in
/-- A closed combinatorial 3-manifold without an open ball has Euler characteristic one. -/
theorem euler_sum_eq_one_of_ball_removed {N B : SimplicialComplex ℝ E}
    (h : K.IsCombinatorialManifoldWithBoundary 3) (hclosed : (K.boundary 3).space = ∅)
    (hB : B.IsCombinatorialBall 3) (hBK : B.space ⊆ K.space)
    (hN : N.space = K.space \ (B.space \ (B.boundary 3).space)) (hNfin : N.faces.Finite) :
    ∑ s ∈ hNfin.toFinset, (-1 : ℤ) ^ (s.card - 1) = 1 := by
  have hK := h.1
  have hBfin : B.faces.Finite := hB.elim fun e => e.isPLMap_toFun.1
  have hfin : ∀ {L : SimplicialComplex ℝ E}, L.faces.Finite → (L.boundary 3).faces.Finite :=
    fun hL => hL.subset fun t ht => ht.1
  have hbd : (B.boundary 3).space ⊆ B.space := Set.iUnion₂_subset fun s hs =>
    B.convexHull_subset_space hs.1
  have h1 := h.euler_sum hK (hfin hK)
  have h2 := (FurtherNotions.LinkInvariance.isCombinatorialManifoldWithBoundary_of_sphere_or_ball
    (.inr hB)).euler_sum hBfin (hfin hBfin)
  have h3 := euler_sum_union (K := K) (A := N) (B := B) (I := B.boundary 3) hK hNfin hBfin
    (hfin hBfin)
    (by ext x; have := @hBK x; have := @hbd x; simp only [hN, Set.mem_union, Set.mem_sdiff]; tauto)
    (by ext x; have := @hBK x; have := @hbd x
        simp only [hN, Set.mem_inter_iff, Set.mem_sdiff]; tauto)
  have h4 : (hfin hK).toFinset = ∅ := eq_empty_of_forall_notMem fun t ht => by
    rw [Set.Finite.mem_toFinset] at ht
    obtain ⟨x, hx⟩ := (K.boundary 3).nonempty_of_mem_faces ht
    exact hclosed.subset ((K.boundary 3).subset_space ht hx)
  rw [hB.euler_sum hBfin] at h2 h3
  rw [h4, sum_empty] at h1
  linarith

end Geometry.SimplicialComplex
