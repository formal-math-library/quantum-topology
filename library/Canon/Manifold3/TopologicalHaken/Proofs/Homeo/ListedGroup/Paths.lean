/-
Paths between the labels of a listed complex are walks.
-/
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.Words
import Canon.Lemmas.NormalSurfaces.EdgeGroup.Walks
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.ListTriangulation

/-!
# Paths of a listed complex and their walks

The transport of the edge group of the used labels, read in the numbered pairs, gives every path of
the space of a list an element of the group of the face words.  A straight step goes to its pair,
a path between labels goes to a walk, and two paths with the same ends and the same value are
homotopic.

## Main definitions and results

* `LowDimensionalTopology.ListedGroup.labelVertex`, `stepPath`, `labelTransport`.
* `LowDimensionalTopology.ListedGroup.exists_walk_of_path`, `exists_walkPath`.
* `LowDimensionalTopology.ListedGroup.homotopic_iff_labelTransport`: the value decides homotopy.
-/

open Set Topology unitInterval
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (GenWord wordGroup wordVal walkVal labelPoint labelPoint_mem
  faceSet faceSet_subset convex_faceSet)
open NormalSurfaces.Haken (usedLabels usedComplex labelAt memberNumbers listTriangulation)
open NormalSurfaces.EdgeGroup (Presentation edgeTransport edgeCocycle starVertex)
open AbstractSimplicialComplex (closedFace)

noncomputable section

namespace LowDimensionalTopology.ListedGroup

variable {c : ℕ × List (List ℕ)} {a b : ℕ} {l : List ℕ}

/-- The point of a label. -/
def labelVertex (h : SameMember c a a) : tetrahedraSpace c :=
  ⟨labelPoint c.1 a, by
    obtain ⟨ha, -, m, hm, ham, -⟩ := h
    exact faceSet_subset hm (List.Subset.refl m) (labelPoint_mem ha ham)⟩

theorem coe_labelVertex (h : SameMember c a a) :
    (labelVertex h : Fin (c.1 + 1) → ℝ) = labelPoint c.1 a := rfl

/-- The segment between two labels of a member lies in the face of the member. -/
theorem exists_member_segment (h : SameMember c a b) : ∃ m ∈ c.2, ∀ t : I,
    (1 - (t : ℝ)) • labelPoint c.1 a + (t : ℝ) • labelPoint c.1 b ∈ faceSet c.1 m := by
  obtain ⟨ha, hb, m, hm, ham, hbm⟩ := h
  exact ⟨m, hm, fun t => convex_faceSet c.1 m (labelPoint_mem ha ham) (labelPoint_mem hb hbm)
    (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)⟩

/-- The straight path between two labels of a member. -/
def stepPath (h : SameMember c a b) : Path (labelVertex h.left) (labelVertex h.right) where
  toFun t := ⟨(1 - (t : ℝ)) • labelPoint c.1 a + (t : ℝ) • labelPoint c.1 b, by
    obtain ⟨m, hm, hseg⟩ := exists_member_segment h
    exact faceSet_subset hm (List.Subset.refl m) (hseg t)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [labelVertex])
  target' := Subtype.ext (by simp [labelVertex])

theorem coe_stepPath (h : SameMember c a b) (t : I) : (stepPath h t : Fin (c.1 + 1) → ℝ) =
    (1 - (t : ℝ)) • labelPoint c.1 a + (t : ℝ) • labelPoint c.1 b := rfl

variable (c) in
open scoped Classical in
/-- The generators of the edge group of the used labels as numbered pairs. -/
def toWords : Presentation (usedComplex c) →* wordGroup (faceWords c) :=
  PresentedGroup.toGroup (f := fun p => if ∃ s ∈ (usedComplex c).faces, p.1 ∈ s ∧ p.2 ∈ s then
      stepVal c (labelAt p.1) (labelAt p.2) else 1) (by
    rintro _ (⟨i, j, rfl, hno⟩ | ⟨i, j, k, rfl, t, ht, hi, hj, hk⟩)
    · rw [FreeGroup.lift_apply_of]
      exact if_neg hno
    · obtain ⟨-, m, hm, htm⟩ := id ht
      have hin : ∀ u ∈ t, (labelAt u : ℕ) ∈ m := fun u hu => (Finset.mem_filter.1 (htm hu)).2
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [if_pos ⟨t, ht, hi, hj⟩, if_pos ⟨t, ht, hj, hk⟩, if_pos ⟨t, ht, hi, hk⟩, mul_inv_eq_one]
      exact stepVal_mul hm (hin i hi) (hin j hj) (hin k hk) (Nat.lt_succ_iff.1 (labelAt i).isLt)
        (Nat.lt_succ_iff.1 (labelAt j).isLt) (Nat.lt_succ_iff.1 (labelAt k).isLt))

theorem toWords_of {i j : Fin (usedLabels c).length}
    (h : ∃ s ∈ (usedComplex c).faces, i ∈ s ∧ j ∈ s) :
    toWords c (PresentedGroup.of (i, j)) = stepVal c (labelAt i) (labelAt j) :=
  (PresentedGroup.toGroup.of _).trans (if_pos h)

/-- A numbered pair as a pair of used labels. -/
def ofPair (c : ℕ × List (List ℕ)) (k : ℕ) : Presentation (usedComplex c) :=
  if h : (usedLabels c).idxOf k.unpair.1 < (usedLabels c).length ∧
      (usedLabels c).idxOf k.unpair.2 < (usedLabels c).length then
    PresentedGroup.of (⟨_, h.1⟩, ⟨_, h.2⟩) else 1

theorem ofPair_labelAt (i j : Fin (usedLabels c).length) :
    ofPair c (Nat.pair (labelAt i : ℕ) (labelAt j)) = PresentedGroup.of (i, j) := by
  rw [ofPair]
  simp only [Nat.unpair_pair]
  rw [dif_pos ⟨by simp [NormalSurfaces.Haken.idxOf_labelAt],
    by simp [NormalSurfaces.Haken.idxOf_labelAt]⟩]
  exact congrArg PresentedGroup.of (Prod.ext (Fin.ext (NormalSurfaces.Haken.idxOf_labelAt i))
    (Fin.ext (NormalSurfaces.Haken.idxOf_labelAt j)))

variable (c) in
/-- The numbered pairs back in the edge group of the used labels. -/
def ofWords : wordGroup (faceWords c) →* Presentation (usedComplex c) :=
  PresentedGroup.toGroup (f := ofPair c) fun r hr => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
    obtain ⟨m, hm, a, ha, b, hb, e, he, ⟨h1, h2, h3⟩, rfl⟩ := mem_faceWords.1 hw
    rw [show FreeGroup.mk (faceWord a b e) = FreeGroup.of (Nat.pair a b) *
      FreeGroup.of (Nat.pair b e) * (FreeGroup.of (Nat.pair a e))⁻¹ from rfl]
    have hex : ∀ v ∈ m, v ≤ c.1 → ∃ i : Fin (usedLabels c).length,
        (labelAt i : ℕ) = v ∧ i ∈ memberNumbers (d := c) m := fun v hv hle => by
      obtain ⟨i, hi⟩ :=
        NormalSurfaces.Haken.exists_labelAt_eq (v := ⟨v, Nat.lt_succ_of_le hle⟩) hm hv
      exact ⟨i, by rw [hi], Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hi]; exact hv⟩⟩
    obtain ⟨i, rfl, hi⟩ := hex a ha h1
    obtain ⟨j, rfl, hj⟩ := hex b hb h2
    obtain ⟨k, rfl, hk⟩ := hex e he h3
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, ofPair_labelAt, mul_inv_eq_one]
    exact NormalSurfaces.EdgeGroup.of_mul_of (K := usedComplex c)
      (s := memberNumbers m) ⟨⟨i, hi⟩, m, hm, subset_rfl⟩ hi hj hk

/-- The numbered pairs lose nothing. -/
theorem toWords_injective : Function.Injective (toWords c) := by
  classical
  have h : (ofWords c).comp (toWords c) = MonoidHom.id _ := by
    refine PresentedGroup.ext fun p => ?_
    by_cases hp : ∃ s ∈ (usedComplex c).faces, p.1 ∈ s ∧ p.2 ∈ s
    · rw [MonoidHom.comp_apply, toWords_of hp, ofWords, stepVal, PresentedGroup.toGroup.of,
        ofPair_labelAt]
      rfl
    · rw [MonoidHom.comp_apply, toWords, PresentedGroup.toGroup.of, if_neg hp, map_one,
        MonoidHom.id_apply]
      exact (PresentedGroup.one_of_mem (rels := NormalSurfaces.EdgeGroup.edgeRels (usedComplex c))
        (.inl ⟨p.1, p.2, rfl, hp⟩)).symm
  exact Function.LeftInverse.injective fun g => DFunLike.congr_fun h g

variable (c) in
/-- The weights of a point at the used labels. -/
def usedPoint : C(tetrahedraSpace c, (usedComplex c).stdRealization) :=
  ⟨(listTriangulation c).homeo.symm, (listTriangulation c).homeo.symm.continuous⟩

variable (c) in
/-- The value of a path in the numbered pairs. -/
def labelTransport : PathTransport (tetrahedraSpace c) (wordGroup (faceWords c)) where
  toFun γ := toWords c ((edgeTransport (usedComplex c)).toFun (γ.map (usedPoint c).continuous))
  map_trans γ γ' := by rw [Path.map_trans, (edgeTransport _).map_trans, map_mul]
  map_homotopic h :=
    congrArg (toWords c) ((edgeTransport _).map_homotopic (h.map (usedPoint c)))

/-- The star vertex of the point of a label is that label. -/
theorem labelAt_starVertex (h : SameMember c a a) :
    (labelAt (starVertex (usedComplex c) (usedPoint c (labelVertex h))) : ℕ) = a := by
  by_contra hne
  have hpos : 0 < labelPoint c.1 a (labelAt (starVertex (usedComplex c)
      (usedPoint c (labelVertex h)))) :=
    NormalSurfaces.EdgeGroup.mem_openStar_starVertex (usedComplex c) (usedPoint c (labelVertex h))
  simp [labelPoint, hne] at hpos

/-- The weights of a point of the face of a member lie on the numbers of the member. -/
theorem usedPoint_mem_closedFace {m : List ℕ} (x : tetrahedraSpace c)
    (hx : (x : Fin (c.1 + 1) → ℝ) ∈ faceSet c.1 m) :
    ((usedPoint c x : (usedComplex c).stdRealization) : Fin (usedLabels c).length → ℝ) ∈
      closedFace (memberNumbers m) := by
  obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 (usedPoint c x).2
  exact ⟨hs.1, fun i hi => (NormalSurfaces.Conjugacy.mem_faceSet.1 hx).2 _ fun hm =>
    hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩)⟩

/-- **A straight step goes to its pair.** -/
theorem labelTransport_stepPath (h : SameMember c a b) :
    (labelTransport c).toFun (stepPath h) = stepVal c a b := by
  obtain ⟨m, hm, hseg⟩ := exists_member_segment h
  have hmem : ∀ (v : ℕ) (hv : SameMember c v v), labelPoint c.1 v ∈ faceSet c.1 m →
      starVertex (usedComplex c) (usedPoint c (labelVertex hv)) ∈ memberNumbers m :=
    fun v hv hvm => AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero
      (usedPoint_mem_closedFace _ hvm) (ne_of_gt
        (NormalSurfaces.EdgeGroup.mem_openStar_starVertex (usedComplex c) _))
  have hi := hmem a h.left (by simpa using hseg 0)
  have hj := hmem b h.right (by simpa using hseg 1)
  have hs : memberNumbers m ∈ (usedComplex c).faces := ⟨⟨_, hi⟩, m, hm, subset_rfl⟩
  show toWords c _ = _
  rw [NormalSurfaces.EdgeGroup.edgeTransport_of_mem_closedFace (usedComplex c) hs _
    fun t => usedPoint_mem_closedFace (stepPath h t) (hseg t), edgeCocycle,
    toWords_of ⟨_, hs, hi, hj⟩, labelAt_starVertex, labelAt_starVertex]

/-- The steps of a walk compose to a path on which every transport takes the value of the walk. -/
theorem exists_walkPath (hl : isWalk c a b l) :
    ∃ γ : Path (labelVertex (sameMember_left hl)) (labelVertex (sameMember_right hl)),
      ∀ {G : Type} [Group G] (τ : PathTransport (tetrahedraSpace c) G) (val : ℕ → ℕ → G),
        (∀ x y (h : SameMember c x y), τ.toFun (stepPath h) = val x y) →
          τ.toFun γ = walkVal val l := by
  induction hl using walk_induction with
  | base hb =>
    exact ⟨Path.refl _, fun τ val _ => τ.map_refl _⟩
  | step a x r ha hax hr ih =>
    obtain ⟨γ, hγ⟩ := ih
    exact ⟨(stepPath hax).trans γ, fun τ val hval => by
      rw [τ.map_trans, hval _ _ hax, hγ τ val hval, walkVal]⟩

/-- A path along a walk has the value of the walk. -/
theorem exists_path_of_walk (hl : isWalk c a b l) (ha : SameMember c a a) (hb : SameMember c b b) :
    ∃ γ : Path (labelVertex ha) (labelVertex hb),
      (labelTransport c).toFun γ = walkVal (stepVal c) l :=
  (exists_walkPath hl).imp fun _ hγ => hγ _ _ fun _ _ h => labelTransport_stepPath h

/-- **Paths between labels are walks.** -/
theorem exists_walk_of_path {ha : SameMember c a a} {hb : SameMember c b b}
    (γ : Path (labelVertex ha) (labelVertex hb)) :
    ∃ l, isWalk c a b l ∧ (labelTransport c).toFun γ = walkVal (stepVal c) l := by
  obtain ⟨w, hchain, hlast, hval⟩ := NormalSurfaces.EdgeGroup.exists_walk
    (K := usedComplex c) (𝓕 := (usedComplex c).faces) subset_rfl
    (γ.map (usedPoint c).continuous) fun t => by
      obtain ⟨s, hs, hmem⟩ := mem_iUnion₂.1 (γ.map (usedPoint c).continuous t).2
      exact ⟨s, hs, hmem⟩
  have key : ∀ (w : List (Fin (usedLabels c).length)) (i : Fin (usedLabels c).length),
      (i :: w).IsChain (NormalSurfaces.EdgeGroup.InFace (usedComplex c).faces) →
      isWalk c (labelAt i : ℕ) (labelAt ((i :: w).getLast (List.cons_ne_nil _ _)) : ℕ)
          ((i :: w).map fun j => (labelAt j : ℕ)) ∧
        toWords c (NormalSurfaces.EdgeGroup.walkVal (usedComplex c) i w) =
          walkVal (stepVal c) ((i :: w).map fun j => (labelAt j : ℕ)) := by
    intro w
    induction w with
    | nil =>
      intro i _
      obtain ⟨m, hm, hi⟩ := NormalSurfaces.Haken.exists_mem_labelAt i
      exact ⟨isWalk_singleton.2 ⟨rfl, rfl, Nat.lt_succ_iff.1 (labelAt i).isLt,
        Nat.lt_succ_iff.1 (labelAt i).isLt, m, hm, hi, hi⟩, map_one _⟩
    | cons j r ih =>
      intro i hchain
      obtain ⟨⟨s, hs, his, hjs⟩, hr⟩ := List.isChain_cons_cons.1 hchain
      obtain ⟨hw, hv⟩ := ih j hr
      obtain ⟨-, m, hm, hsm⟩ := id hs
      have hin : ∀ u ∈ s, (labelAt u : ℕ) ∈ m := fun u hu => (Finset.mem_filter.1 (hsm hu)).2
      refine ⟨?_, ?_⟩
      · rw [List.getLast_cons_cons, List.map_cons, List.map_cons]
        rw [List.map_cons] at hw
        exact isWalk_cons_cons.2 ⟨rfl, ⟨Nat.lt_succ_iff.1 (labelAt i).isLt,
          Nat.lt_succ_iff.1 (labelAt j).isLt, m, hm, hin i his, hin j hjs⟩, hw⟩
      · rw [NormalSurfaces.EdgeGroup.walkVal, map_mul, toWords_of ⟨s, hs, his, hjs⟩, hv]
        rfl
  obtain ⟨hw, hv⟩ := key w _ hchain
  rw [hlast, labelAt_starVertex hb, labelAt_starVertex ha] at hw
  refine ⟨_, hw, ?_⟩
  show toWords c _ = _
  rw [hval, hv]

/-- **The value decides homotopy.** -/
theorem homotopic_iff_labelTransport {x y : tetrahedraSpace c} {γ δ : Path x y} :
    γ.Homotopic δ ↔ (labelTransport c).toFun γ = (labelTransport c).toFun δ := by
  refine ⟨fun h => (labelTransport c).map_homotopic h, fun h => ?_⟩
  replace h := toWords_injective h
  set K := usedComplex c
  set γ' := γ.map (usedPoint c).continuous
  set δ' := δ.map (usedPoint c).continuous
  have hloop : (edgeTransport K).toFun (γ'.trans δ'.symm) = 1 := by
    rw [(edgeTransport K).map_trans, h, ← (edgeTransport K).map_trans,
      (edgeTransport K).map_homotopic ⟨(Path.Homotopy.reflTransSymm δ').symm⟩,
      (edgeTransport K).map_refl]
  obtain ⟨f, -, hf⟩ := NormalSurfaces.EdgeGroup.exists_baseTransport_eq K (usedPoint c x)
  have hone := hf (γ'.trans δ'.symm)
  rw [hloop, map_one, mul_one, inv_mul_cancel, NormalSurfaces.EdgeGroup.baseTransport_loop,
    inv_eq_one, FundamentalGroup.one_def] at hone
  have hq : Path.Homotopic.Quotient.mk γ' = Path.Homotopic.Quotient.mk δ' := by
    have h1 : (Path.Homotopic.Quotient.mk γ').trans (Path.Homotopic.Quotient.mk δ').symm =
        Path.Homotopic.Quotient.refl _ := by
      rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
      exact hone
    rw [← Path.Homotopic.Quotient.trans_refl (Path.Homotopic.Quotient.mk γ'),
      ← Path.Homotopic.Quotient.symm_trans (Path.Homotopic.Quotient.mk δ'),
      ← Path.Homotopic.Quotient.trans_assoc, h1, Path.Homotopic.Quotient.refl_trans]
  obtain ⟨F⟩ := Path.Homotopic.Quotient.exact hq
  exact ⟨{
    toFun := fun p => (listTriangulation c).homeo (F p)
    continuous_toFun := (listTriangulation c).homeo.continuous.comp F.continuous
    map_zero_left := fun t =>
      (congrArg (listTriangulation c).homeo (F.map_zero_left t)).trans
        ((listTriangulation c).homeo.apply_symm_apply _)
    map_one_left := fun t =>
      (congrArg (listTriangulation c).homeo (F.map_one_left t)).trans
        ((listTriangulation c).homeo.apply_symm_apply _)
    prop' := fun s t ht => (congrArg (listTriangulation c).homeo (F.prop' s t ht)).trans
      ((listTriangulation c).homeo.apply_symm_apply _) }⟩

end LowDimensionalTopology.ListedGroup
