import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelConnected
import Canon.Other.Proofs.Lemmas.Topology.CompleteCover
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Contractible

/-!
# Regions of the dual graph cut by the vertices of their face

In a triangulated three-manifold let a convex condition on the weights of the triangles and
tetrahedra force a face to have positive weight. The points of positive height above where the
condition holds are covered by one piece for each vertex of the face: the points with a vertex or
edge of positive weight through it. These pieces are simply connected, two of them meet in a path
connected set and three do not meet, so the fundamental group is read off the complete graph on
the vertices of the face.

## Main definitions

* `Canon.IsSideCondition`, `Canon.sideRegion`, `Canon.vertexPiece`

## Main results

* `Canon.IsSideCondition.isSimplyConnected_vertexPiece`
* `Canon.IsSideCondition.exists_transitions`
* `Canon.IsSideCondition.exists_triangle`
-/

noncomputable section

open Set Topology
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)

/-- The weights of the faces at a point. -/
def weightsAt (x : K.space) : Finset E → ℝ :=
  fun r ↦ faceWeight hK r x

/-- The points of positive height above where a condition on the weights holds. -/
def sideRegion (D : Set (Finset E → ℝ)) : Set K.space :=
  {x | 0 < sideHeight hK 3 x ∧ weightsAt hK x ∈ D}

/-- The points of such a region with a vertex or an edge of positive weight through a vertex. -/
def vertexPiece (D : Set (Finset E → ℝ)) (u : E) : Set K.space :=
  {x | x ∈ sideRegion hK D ∧ ∃ r ∈ K.faces, u ∈ r ∧ r.card ≤ 2 ∧ 0 < faceWeight hK r x}

/-- A convex condition on the weights of the triangles and tetrahedra that gives a face positive
weight, with weights of total one half on faces above it which satisfy the condition and are
positive where it holds. -/
structure IsSideCondition (D : Set (Finset E → ℝ)) (V : Finset E) : Prop where
  convex : Convex ℝ D
  congr : ∀ ⦃l l' : Finset E → ℝ⦄, (∀ r ∈ K.faces, 3 ≤ r.card → l r = l' r) → l ∈ D → l' ∈ D
  isOpen : IsOpen (weightsAt hK ⁻¹' D)
  mem_faces : V ∈ K.faces
  three_le_card : 3 ≤ V.card
  pos : ∀ x, weightsAt hK x ∈ D → 0 < faceWeight hK V x
  exists_centre : ∃ l : Finset E → ℝ, (∀ r, 0 ≤ l r) ∧
    ∑ r ∈ hK.toFinset, l r = 1 / 2 ∧ l ∈ D ∧
    (∀ r, 0 < l r → r ∈ K.faces ∧ V ⊆ r) ∧
    (∀ a b, 0 < l a → 0 < l b → a ⊆ b ∨ b ⊆ a) ∧
    ∀ r, 0 < l r → ∀ x, weightsAt hK x ∈ D → 0 < faceWeight hK r x

namespace IsSideCondition

variable {hK} {D : Set (Finset E → ℝ)} {V : Finset E} (hD : IsSideCondition hK D V)
  (hpure : ∀ r ∈ K.faces, ∃ q ∈ topFaces hK 3, r ⊆ q)
include hD

theorem isOpen_sideRegion : IsOpen (sideRegion hK D) :=
  (isOpen_lt continuous_const (sideHeight hK 3).continuous).inter hD.isOpen

theorem isOpen_vertexPiece (u : E) : IsOpen (vertexPiece hK D u) := by
  have : vertexPiece hK D u = sideRegion hK D ∩
      ⋃ r ∈ {r | r ∈ K.faces ∧ u ∈ r ∧ r.card ≤ 2}, faceStar hK r := by
    ext x
    simp [vertexPiece, faceStar, and_assoc]
  rw [this]
  exact hD.isOpen_sideRegion.inter (isOpen_biUnion fun r _ ↦ isOpen_faceStar hK r)

/-- A small face of positive weight at a point of the region lies in the face. -/
theorem subset_of_pos {x : K.space} (hx : x ∈ sideRegion hK D) {r : Finset E} (hr : r ∈ K.faces)
    (hc : r.card ≤ 2) (hpos : 0 < faceWeight hK r x) : r ⊆ V := by
  rcases subset_or_subset_of_faceWeight_pos hK hr hD.mem_faces hpos (hD.pos x hx.2) with h | h
  · exact h
  · have := Finset.card_le_card h
    have := hD.three_le_card
    omega

include hpure

/-- The pieces of the vertices of the face cover the region. -/
theorem exists_mem_vertexPiece {x : K.space} (hx : x ∈ sideRegion hK D) :
    ∃ u ∈ V, x ∈ vertexPiece hK D u := by
  obtain ⟨r, hr, hrx⟩ : ∃ r ∈ hK.toFinset \ sideFaces hK 3, 0 < faceWeight hK r x := by
    by_contra! h
    have hsub : sideFaces hK 3 ⊆ hK.toFinset := Finset.filter_subset _ _
    have := Finset.sum_sdiff (f := fun r ↦ faceWeight hK r x) hsub
    rw [sum_faceWeight hK hpure x.2,
      Finset.sum_eq_zero fun r hr ↦ le_antisymm (h r hr) (faceWeight_nonneg hK)] at this
    have h0 : 0 < 1 - ∑ r ∈ sideFaces hK 3, faceWeight hK r x := hx.1
    linarith
  rw [Finset.mem_sdiff, Finite.mem_toFinset, mem_sideFaces] at hr
  obtain ⟨q, hq, hrq⟩ := hpure r hr.1
  have h4 := (Finset.card_le_card hrq).trans_eq ((mem_topFaces hK).1 hq).2
  have hc : r.card ≤ 2 := by
    by_contra hlt
    exact hr.2 ⟨hr.1, by omega⟩
  obtain ⟨u, hu⟩ := K.nonempty_of_mem_faces hr.1
  exact ⟨u, hD.subset_of_pos hx hr.1 hc hrx hu, hx, r, hr.1, hu, hc, hrx⟩

omit hpure hD in
/-- At a point of the pieces of two vertices the edge between them has positive weight. -/
theorem pair_pos {u v : E} (huv : u ≠ v) {x : K.space} (hu : x ∈ vertexPiece hK D u)
    (hv : x ∈ vertexPiece hK D v) : {u, v} ∈ K.faces ∧ 0 < faceWeight hK {u, v} x := by
  obtain ⟨-, r, hr, hur, hrc, hrx⟩ := hu
  obtain ⟨-, s, hs, hvs, hsc, hsx⟩ := hv
  have h2 : ({u, v} : Finset E).card = 2 := Finset.card_pair huv
  rcases subset_or_subset_of_faceWeight_pos hK hr hs hrx hsx with h | h
  · have e : ({u, v} : Finset E) = s := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset (h hur) (Finset.singleton_subset_iff.2 hvs)) (by omega)
    exact e ▸ ⟨hs, hsx⟩
  · have e : ({u, v} : Finset E) = r := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hur (Finset.singleton_subset_iff.2 (h hvs))) (by omega)
    exact e ▸ ⟨hr, hrx⟩

omit hpure hD in
/-- The pieces of three vertices do not meet. -/
theorem eq_or_eq_or_eq {u v w : E} {x : K.space} (hu : x ∈ vertexPiece hK D u)
    (hv : x ∈ vertexPiece hK D v) (hw : x ∈ vertexPiece hK D w) : u = v ∨ v = w ∨ u = w := by
  by_contra! h
  obtain ⟨huv, hvw, huw⟩ := h
  obtain ⟨h₁, h₁'⟩ := pair_pos huv hu hv
  obtain ⟨h₂, h₂'⟩ := pair_pos hvw hv hw
  rcases subset_or_subset_of_faceWeight_pos hK h₁ h₂ h₁' h₂' with h | h
  · simpa [huv, huw] using h (Finset.mem_insert_self u _)
  · simpa [huw.symm, hvw.symm] using h (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))

/-- A small face inside the face has a centre in the region: weight one half on it, and one half
as the condition gives on the faces above. -/
theorem exists_centre_point {q : Finset E} (hq : q.Nonempty) (hqV : q ⊆ V)
    (hqc : q.card ≤ 2) : ∃ c : K.space, c ∈ sideRegion hK D ∧ 0 < faceWeight hK q c ∧
      ∀ r ∈ K.faces, 0 < faceWeight hK r c → r = q ∨ V ⊆ r ∧
        ∀ x, weightsAt hK x ∈ D → 0 < faceWeight hK r x := by
  obtain ⟨l, hl, hl1, hlD, hlV, hchain, hlpos⟩ := hD.exists_centre
  have hqK := K.down_closed hD.mem_faces hqV hq
  have hlq : l q = 0 := le_antisymm (not_lt.1 fun h ↦ by
    have := Finset.card_le_card (hlV q h).2
    have := hD.three_le_card
    omega) (hl q)
  obtain ⟨hmem, hw⟩ := faceWeight_combination hK hpure
    (l := fun r ↦ l r + if r = q then 1 / 2 else 0)
    (fun r _ ↦ add_nonneg (hl r) (by split_ifs <;> norm_num))
    (by
      rw [Finset.sum_add_distrib, hl1, Finset.sum_ite_eq', if_pos (hK.mem_toFinset.2 hqK)]
      norm_num)
    (fun a ha b hb ha' hb' ↦ by
      have key : ∀ r, 0 < l r + (if r = q then 1 / 2 else 0) → r = q ∨ 0 < l r := fun r h ↦ by
        by_cases hr : r = q
        · exact .inl hr
        · exact .inr (by simpa [hr] using h)
      rcases key a ha' with rfl | ha'' <;> rcases key b hb' with rfl | hb''
      · exact .inl subset_rfl
      · exact .inl (hqV.trans (hlV b hb'').2)
      · exact .inr (hqV.trans (hlV a ha'').2)
      · -- both positive where the condition holds, hence nested
        exact hchain a b ha'' hb'')
  refine ⟨⟨_, hmem⟩, ⟨?_, hD.congr (fun r hr hrc ↦ ?_) hlD⟩, ?_, fun r hr h ↦ ?_⟩
  · change 0 < 1 - ∑ r ∈ sideFaces hK 3, faceWeight hK r _
    have hle : ∑ r ∈ sideFaces hK 3, l r ≤ 1 / 2 := hl1 ▸
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ ↦ hl r
    rw [Finset.sum_congr rfl fun r hr ↦ hw r ((mem_sideFaces hK).1 hr).1,
      Finset.sum_add_distrib, Finset.sum_ite_eq', if_neg fun h ↦ by
        have := ((mem_sideFaces hK).1 h).2
        omega]
    linarith
  · change l r = faceWeight hK r _
    rw [hw r hr, if_neg fun h ↦ by subst h; omega, add_zero]
  · rw [hw q hqK, if_pos rfl, hlq]
    norm_num
  · rw [hw r hr] at h
    by_cases hrq : r = q
    · exact .inl hrq
    · rw [if_neg hrq, add_zero] at h
      exact .inr ⟨(hlV r h).2, hlpos r h⟩

omit hpure in
/-- Weights between those of two points of the region are those of a point of it. -/
theorem mem_sideRegion_of_affine {x y z : K.space}
    (hx : x ∈ sideRegion hK D) (hy : y ∈ sideRegion hK D) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hz : ∀ r ∈ K.faces,
      faceWeight hK r z = (1 - u) * faceWeight hK r x + u * faceWeight hK r y) :
    z ∈ sideRegion hK D := by
  refine ⟨?_, hD.congr (fun r hr _ ↦ ?_)
    (hD.convex hx.2 hy.2 (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u))⟩
  · show 0 < sideHeight hK 3 z
    rw [sideHeight_apply, Finset.sum_congr rfl fun r hr ↦ hz r ((mem_sideFaces hK).1 hr).1,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hx' : 0 < 1 - ∑ r ∈ sideFaces hK 3, faceWeight hK r x := hx.1
    have hy' : 0 < 1 - ∑ r ∈ sideFaces hK 3, faceWeight hK r y := hy.1
    rcases hu.1.eq_or_lt with rfl | hu'
    · simpa using hx'
    · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) hx'.le, mul_pos hu' hy']
  · change (1 - u) * faceWeight hK r x + u * faceWeight hK r y = faceWeight hK r z
    rw [hz r hr]

omit hpure in
/-- Weights between those of two points of the piece of a vertex are those of a point of it. -/
theorem mem_vertexPiece_of_affine {w : E} {x y z : K.space} (hx : x ∈ vertexPiece hK D w)
    (hy : y ∈ vertexPiece hK D w) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hz : ∀ r ∈ K.faces,
      faceWeight hK r z = (1 - u) * faceWeight hK r x + u * faceWeight hK r y) :
    z ∈ vertexPiece hK D w := by
  refine ⟨hD.mem_sideRegion_of_affine hx.1 hy.1 hu hz, ?_⟩
  rcases hu.1.eq_or_lt with rfl | hu'
  · obtain ⟨r, hr, hwr, hc, hpos⟩ := hx.2
    exact ⟨r, hr, hwr, hc, by rw [hz r hr]; simpa using hpos⟩
  · obtain ⟨r, hr, hwr, hc, hpos⟩ := hy.2
    exact ⟨r, hr, hwr, hc, by
      rw [hz r hr]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) (faceWeight_nonneg hK))
        (mul_pos hu' hpos)⟩

omit hD in
omit [FiniteDimensional ℝ E] in
/-- The straight homotopy between two maps into a set of points, when the weights may be taken
affine along the segments and keep in the set. -/
private theorem homotopic_of_nested {P : Set K.space} (f g : C(P, P))
    (hchain : ∀ x : P, ∀ a ∈ K.faces, ∀ b ∈ K.faces,
      (0 < faceWeight hK a (f x).1 ∨ 0 < faceWeight hK a (g x).1) →
      (0 < faceWeight hK b (f x).1 ∨ 0 < faceWeight hK b (g x).1) → a ⊆ b ∨ b ⊆ a)
    (hmem : ∀ x : P, ∀ z : K.space, ∀ u ∈ Icc (0 : ℝ) 1, (∀ r ∈ K.faces, faceWeight hK r z =
      (1 - u) * faceWeight hK r (f x).1 + u * faceWeight hK r (g x).1) → z ∈ P) :
    f.Homotopic g := by
  have key := fun (p : I × P) ↦ faceWeight_segment hK hpure (hchain p.2) (u := p.1) p.1.2
  exact ⟨{
    toFun := fun p ↦ ⟨⟨_, (key p).1⟩, hmem p.2 ⟨_, (key p).1⟩ p.1 p.1.2 (key p).2⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      fun_prop
    map_zero_left := fun x ↦ Subtype.ext (Subtype.ext (by simp))
    map_one_left := fun x ↦ Subtype.ext (Subtype.ext (by simp)) }⟩

/-- Moving the weights of the other vertices to their edges with one vertex is a homotopy of its
piece, after which every face of positive weight holds the vertex. -/
private theorem exists_shift {u : E} (huV : u ∈ V) :
    ∃ F : C(vertexPiece hK D u, vertexPiece hK D u), (ContinuousMap.id _).Homotopic F ∧
      ∀ x, ∀ r ∈ K.faces, 0 < faceWeight hK r (F x).1 → u ∈ r := by
  set P := vertexPiece hK D u
  -- the weights after the first step
  let l : K.space → Finset E → ℝ := fun x r ↦ faceWeight hK r x +
    ∑ v ∈ V.erase u, faceWeight hK {v} x *
      ((if r = {u, v} then 1 else 0) - (if r = {v} then 1 else 0))
  have hedge : ∀ v ∈ V.erase u, {u, v} ∈ K.faces ∧ {v} ∈ K.faces := fun v hv ↦
    ⟨K.down_closed hD.mem_faces
        (Finset.insert_subset huV (Finset.singleton_subset_iff.2 (Finset.mem_of_mem_erase hv)))
        (Finset.insert_nonempty _ _),
      K.down_closed hD.mem_faces (Finset.singleton_subset_iff.2 (Finset.mem_of_mem_erase hv))
        (Finset.singleton_nonempty v)⟩
  have hne : ∀ v ∈ V.erase u, ∀ v' : E, ({u, v} : Finset E) ≠ {v'} := fun v hv v' h ↦ by
    have := congrArg Finset.card h
    rw [Finset.card_pair (Finset.ne_of_mem_erase hv).symm, Finset.card_singleton] at this
    omega
  have hsingle : ∀ x, ∀ v ∈ V.erase u, l x {v} = 0 := fun x v hv ↦ by
    simp only [l]
    rw [Finset.sum_eq_single_of_mem v hv fun v' hv' hne' ↦ by
      rw [if_neg (hne v' hv' v).symm, if_neg (by simp [hne'.symm]), sub_zero, mul_zero],
      if_neg (hne v hv v).symm, if_pos rfl]
    ring
  have hother : ∀ x r, (∀ v ∈ V.erase u, r ≠ {v}) → l x r = faceWeight hK r x +
      ∑ v ∈ V.erase u, if r = {u, v} then faceWeight hK {v} x else 0 := fun x r h ↦ by
    simp only [l]
    refine congrArg _ (Finset.sum_congr rfl fun v hv ↦ ?_)
    rw [if_neg (h v hv), sub_zero, mul_ite, mul_one, mul_zero]
  have hge : ∀ (x : K.space) r, (∀ v ∈ V.erase u, r ≠ {v}) → faceWeight hK r x ≤ l x r :=
    fun x r h ↦ by
    rw [hother x r h]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun v _ ↦ by
      split_ifs <;> first | exact faceWeight_nonneg hK | exact le_rfl)
  have hnn : ∀ x, ∀ r ∈ K.faces, 0 ≤ l x r := fun x r _ ↦ by
    by_cases h : ∀ v ∈ V.erase u, r ≠ {v}
    · exact (faceWeight_nonneg hK).trans (hge x r h)
    · push Not at h
      obtain ⟨v, hv, rfl⟩ := h
      exact (hsingle x v hv).ge
  have hsupp : ∀ x : P, ∀ r ∈ K.faces, 0 < l x.1 r → 0 < faceWeight hK r x.1 := fun x r hr h ↦ by
    have hns : ∀ v ∈ V.erase u, r ≠ {v} := fun v hv e ↦ by
      rw [e, hsingle x.1 v hv] at h
      exact h.false
    by_contra hx0
    rw [hother x.1 r hns, le_antisymm (not_lt.1 hx0) (faceWeight_nonneg hK), zero_add] at h
    obtain ⟨v, hv, hvpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    by_cases hre : r = {u, v}
    · rw [if_pos hre] at hvpos
      have hxv : x.1 ∈ vertexPiece hK D v := ⟨x.2.1, {v}, (hedge v hv).2,
        Finset.mem_singleton_self v, by simp, lt_of_le_of_ne' (faceWeight_nonneg hK) hvpos⟩
      exact hx0 (hre ▸ (pair_pos (Finset.ne_of_mem_erase hv).symm x.2 hxv).2)
    · exact hvpos (if_neg hre)
  let Φ : K.space → E := fun x ↦ (x : E) +
    ∑ v ∈ V.erase u, faceWeight hK {v} x • (faceCentre {u, v} - faceCentre {v})
  have hcomb : ∀ x : P, Φ x.1 ∈ K.space ∧
      ∀ r ∈ K.faces, faceWeight hK r (Φ x.1) = l x.1 r := fun x ↦ by
    have h := faceWeight_combination hK hpure (l := l x.1) (hnn x.1) ?_
      fun a ha b hb ha' hb' ↦ subset_or_subset_of_faceWeight_pos hK ha hb
        (hsupp x a ha ha') (hsupp x b hb hb')
    · have e : ∑ r ∈ hK.toFinset, l x.1 r • faceCentre r = Φ x.1 := by
        simp only [l, Φ, add_smul, Finset.sum_smul, mul_smul, sub_smul, ite_smul, one_smul,
          zero_smul, Finset.sum_add_distrib]
        rw [sum_faceWeight_smul_faceCentre hK hpure x.1.2, Finset.sum_comm]
        refine congrArg _ (Finset.sum_congr rfl fun v hv ↦ ?_)
        rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
          if_pos (hK.mem_toFinset.2 (hedge v hv).1), if_pos (hK.mem_toFinset.2 (hedge v hv).2)]
      rwa [e] at h
    · simp only [l, Finset.sum_add_distrib, sum_faceWeight hK hpure x.1.2]
      rw [Finset.sum_comm, Finset.sum_eq_zero fun v hv ↦ ?_, add_zero]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
        if_pos (hK.mem_toFinset.2 (hedge v hv).1), if_pos (hK.mem_toFinset.2 (hedge v hv).2),
        sub_self, mul_zero]
  have hbig : ∀ (x : K.space), ∀ r : Finset E, 3 ≤ r.card → l x r = faceWeight hK r x :=
    fun x r hr ↦ by
    rw [hother x r fun v _ h ↦ by subst h; simp at hr, Finset.sum_eq_zero, add_zero]
    intro v hv
    rw [if_neg]
    rintro rfl
    have := Finset.card_pair (Finset.ne_of_mem_erase hv).symm
    omega
  have hΦP : ∀ x : P, (⟨Φ x.1, (hcomb x).1⟩ : K.space) ∈ P := fun x ↦ by
    obtain ⟨hreg, r, hr, hur, hrc, hrx⟩ := x.2
    refine ⟨⟨?_, hD.congr (fun s hs hsc ↦ ?_) hreg.2⟩, r, hr, hur, hrc, ?_⟩
    · show 0 < sideHeight hK 3 _
      rw [sideHeight_apply, Finset.sum_congr rfl fun s hs ↦ ((hcomb x).2 s
        ((mem_sideFaces hK).1 hs).1).trans (hbig x.1 s (by
          have := ((mem_sideFaces hK).1 hs).2
          omega))]
      exact hreg.1
    · change faceWeight hK s x.1 = faceWeight hK s (Φ x.1)
      rw [(hcomb x).2 s hs, hbig x.1 s hsc]
    · change 0 < faceWeight hK r (Φ x.1)
      rw [(hcomb x).2 r hr]
      refine hrx.trans_le (hge x.1 r fun v hv h ↦ ?_)
      rw [h, Finset.mem_singleton] at hur
      exact Finset.ne_of_mem_erase hv hur.symm
  let F : C(P, P) := ⟨fun x ↦ ⟨⟨Φ x.1, (hcomb x).1⟩, hΦP x⟩, by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_subtype_val.comp continuous_subtype_val).add
      (continuous_finsetSum _ fun v _ ↦ ((continuous_faceWeight hK {v}).comp
        continuous_subtype_val).smul continuous_const)⟩
  have h₁ : (ContinuousMap.id P).Homotopic F := by
    refine homotopic_of_nested hpure _ _ (fun x a ha b hb ha' hb' ↦ ?_)
      fun x z s hs hz ↦ hD.mem_vertexPiece_of_affine x.2 (hΦP x) hs hz
    have key : ∀ r ∈ K.faces, (0 < faceWeight hK r x.1 ∨ 0 < faceWeight hK r (Φ x.1)) →
        0 < faceWeight hK r x.1 := by
      rintro r hr (h | h)
      · exact h
      · exact hsupp x r hr (((hcomb x).2 r hr) ▸ h)
    exact subset_or_subset_of_faceWeight_pos hK ha hb (key a ha ha') (key b hb hb')
  refine ⟨F, h₁, fun x r hr (h : 0 < faceWeight hK r (Φ x.1)) ↦ ?_⟩
  obtain ⟨-, r₀, hr₀, hur₀, hr₀c, hr₀x⟩ := hΦP x
  rcases subset_or_subset_of_faceWeight_pos hK hr hr₀ h hr₀x with h' | h'
  · obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hr
    by_contra hu
    have hrV := hD.subset_of_pos (hΦP x).1 hr ((Finset.card_le_card h').trans hr₀c) h
    have hr1 : r = {v} := Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw ↦ by
      have hlt : r.card < 2 := lt_of_lt_of_le (Finset.card_lt_card
        (h'.ssubset_of_ne fun e ↦ hu (e ▸ hur₀))) hr₀c
      exact Finset.card_le_one.1 (by omega) w hw v hv⟩
    rw [(hcomb x).2 r hr, hr1, hsingle x.1 v (Finset.mem_erase.2
      ⟨fun e ↦ hu (e ▸ hv), hrV hv⟩)] at h
    exact h.false
  · exact h' hur₀

/-- The piece of a vertex of the face is contractible, in two straight steps: first the weights of
the other vertices go to their edges with this one, then all go to its centre. -/
theorem isSimplyConnected_vertexPiece {u : E} (huV : u ∈ V) :
    IsSimplyConnected (vertexPiece hK D u) := by
  set P := vertexPiece hK D u
  obtain ⟨c, hcR, hcu, hcpos⟩ := hD.exists_centre_point hpure (Finset.singleton_nonempty u)
    (Finset.singleton_subset_iff.2 huV) (by simp)
  have huK := K.down_closed hD.mem_faces (Finset.singleton_subset_iff.2 huV)
    (Finset.singleton_nonempty u)
  have hc : c ∈ P := ⟨hcR, {u}, huK, Finset.mem_singleton_self u, by simp, hcu⟩
  obtain ⟨F, h₁, hall⟩ := hD.exists_shift hpure huV
  have h₂ : F.Homotopic (ContinuousMap.const P (⟨c, hc⟩ : P)) := by
    refine homotopic_of_nested hpure _ _ (fun x a ha b hb ha' hb' ↦ ?_)
      fun x z s hs hz ↦ hD.mem_vertexPiece_of_affine (F x).2 hc hs hz
    have key : ∀ r ∈ K.faces, (0 < faceWeight hK r (F x).1 ∨ 0 < faceWeight hK r c) →
        r = {u} ∨ u ∈ r ∧ 0 < faceWeight hK r (F x).1 := by
      rintro r hr (h | h)
      · exact .inr ⟨hall x r hr h, h⟩
      · exact (hcpos r hr h).imp_right fun h' ↦ ⟨h'.1 huV, h'.2 _ (F x).2.1.2⟩
    rcases key a ha ha' with rfl | ⟨hua, hax⟩ <;> rcases key b hb hb' with rfl | ⟨hub, hbx⟩
    · exact .inl subset_rfl
    · exact .inl (Finset.singleton_subset_iff.2 hub)
    · exact .inr (Finset.singleton_subset_iff.2 hua)
    · exact subset_or_subset_of_faceWeight_pos hK ha hb hax hbx
  have : ContractibleSpace P :=
    (contractible_iff_id_nullhomotopic P).2 ⟨⟨c, hc⟩, h₁.trans h₂⟩
  exact SimplyConnectedSpace.ofContractible P

/-- The pieces of two vertices of the face meet in a path connected set. -/
theorem isPathConnected_inter {u v : E} (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v) :
    IsPathConnected (vertexPiece hK D u ∩ vertexPiece hK D v) := by
  have hq : ({u, v} : Finset E) ⊆ V := Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv)
  obtain ⟨c, hcR, hcq, hcpos⟩ :=
    hD.exists_centre_point hpure (Finset.insert_nonempty _ _) hq Finset.card_le_two
  have hK2 := K.down_closed hD.mem_faces hq (Finset.insert_nonempty _ _)
  have hc : c ∈ vertexPiece hK D u ∩ vertexPiece hK D v :=
    ⟨⟨hcR, {u, v}, hK2, by simp, Finset.card_le_two, hcq⟩,
      ⟨hcR, {u, v}, hK2, by simp, Finset.card_le_two, hcq⟩⟩
  refine ⟨c, hc, fun {x} hx ↦ (joinedIn_of_faceWeight
    (S := vertexPiece hK D u ∩ vertexPiece hK D v) hK hpure (fun a ha b hb ha' hb' ↦ ?_)
    fun z s hs hz ↦ ⟨hD.mem_vertexPiece_of_affine hx.1 hc.1 hs hz,
      hD.mem_vertexPiece_of_affine hx.2 hc.2 hs hz⟩).symm⟩
  have key : ∀ r ∈ K.faces, (0 < faceWeight hK r x ∨ 0 < faceWeight hK r c) →
      0 < faceWeight hK r x := by
    rintro r hr (h | h)
    · exact h
    · rcases hcpos r hr h with rfl | h'
      · exact (pair_pos huv hx.1 hx.2).2
      · exact h'.2 x hx.1.1.2
  exact subset_or_subset_of_faceWeight_pos hK ha hb (key a ha ha') (key b hb hb')

/-- The transitions between the pieces of the vertices generate the fundamental group of the region,
freely but for those of one vertex, and a loop through three pieces is a product of three. -/
theorem exists_transitions {u₀ : E} (hu₀ : u₀ ∈ V) :
    IsPathConnected (sideRegion hK D) ∧
    ∃ (x : sideRegion hK D) (_ : (x : K.space) ∈ vertexPiece hK D u₀)
      (t : V → V → FundamentalGroup (sideRegion hK D) x),
      (∀ i, t i i = 1) ∧ (∀ i j, t j i = (t i j)⁻¹) ∧ (∀ i, t ⟨u₀, hu₀⟩ i = 1) ∧
      Subgroup.closure (range fun q : V × V ↦ t q.1 q.2) = ⊤ ∧
      (∀ {H : Type} [Group H] (a : V → V → H), (∀ i, a i i = 1) →
        (∀ i j, a j i = (a i j)⁻¹) → (∀ i, a ⟨u₀, hu₀⟩ i = 1) →
        ∃ ψ : FundamentalGroup (sideRegion hK D) x →* H, ∀ i j, ψ (t i j) = a i j) ∧
      ∀ {i j k : V} {a b c : sideRegion hK D} (α : Path a b) (β : Path b c) (γ : Path c a),
        (∀ s, (α s : K.space) ∈ vertexPiece hK D i) → (∀ s, (β s : K.space) ∈ vertexPiece hK D j) →
        (∀ s, (γ s : K.space) ∈ vertexPiece hK D k) →
          IsLoopClass (t k i * t j k * t i j) (cls ((α.trans β).trans γ)) := by
  let P : V → Set (sideRegion hK D) := fun i ↦ Subtype.val ⁻¹' vertexPiece hK D i
  have himg : ∀ s : Set K.space, s ⊆ sideRegion hK D →
      Subtype.val '' (Subtype.val ⁻¹' s : Set (sideRegion hK D)) = s := fun s hs ↦ by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hs]
  obtain ⟨c, hc⟩ := (hD.isSimplyConnected_vertexPiece hpure hu₀).nonempty
  obtain ⟨hconn, t, h1, h2, h3, h4, h5, h6⟩ := exists_transitions_of_cover (P := P)
    (fun i ↦ (hD.isOpen_vertexPiece i).preimage continuous_subtype_val)
    (fun x ↦ by
      obtain ⟨u, hu, hxu⟩ := hD.exists_mem_vertexPiece hpure x.2
      exact ⟨⟨u, hu⟩, hxu⟩)
    (fun i ↦ (IsEmbedding.subtypeVal.isSimplyConnected_image).1 (by
      rw [himg _ fun x hx ↦ hx.1]
      exact hD.isSimplyConnected_vertexPiece hpure i.2))
    (fun i j hij ↦ by
      rw [IsInducing.subtypeVal.isPathConnected_iff, ← preimage_inter,
        himg _ fun x hx ↦ hx.1.1]
      exact hD.isPathConnected_inter hpure i.2 j.2 (Subtype.coe_injective.ne hij))
    (fun i j k x hi hj hk ↦ by
      exact (eq_or_eq_or_eq hi hj hk).imp Subtype.ext (Or.imp Subtype.ext Subtype.ext))
    (o := ⟨u₀, hu₀⟩) (x₀ := ⟨c, hc.1⟩) hc
  refine ⟨?_, ⟨c, hc.1⟩, hc, t, h1, h2, h3, h4, h5, fun α β γ hα hβ hγ ↦
    h6 α β γ (range_subset_iff.2 hα) (range_subset_iff.2 hβ) (range_subset_iff.2 hγ)⟩
  simpa using hconn.image continuous_subtype_val

/-- There is a loop through the pieces of three vertices of the face in turn. -/
theorem exists_triangle {u v w : E} (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V) (huv : u ≠ v)
    (hvw : v ≠ w) (hwu : w ≠ u) :
    ∃ (a b c : sideRegion hK D) (α : Path a b) (β : Path b c) (γ : Path c a),
      (∀ s, (α s : K.space) ∈ vertexPiece hK D u) ∧ (∀ s, (β s : K.space) ∈ vertexPiece hK D v) ∧
        ∀ s, (γ s : K.space) ∈ vertexPiece hK D w := by
  have hcorner : ∀ p q, p ∈ V → q ∈ V → p ≠ q → ∃ a : sideRegion hK D,
      (a : K.space) ∈ vertexPiece hK D p ∧ (a : K.space) ∈ vertexPiece hK D q := by
    intro p q hp hq hpq
    obtain ⟨a, ha, ha'⟩ := (hD.isPathConnected_inter hpure hp hq hpq).nonempty
    exact ⟨⟨a, ha.1⟩, ha, ha'⟩
  have hpath : ∀ p ∈ V, ∀ a b : sideRegion hK D, (a : K.space) ∈ vertexPiece hK D p →
      (b : K.space) ∈ vertexPiece hK D p →
      ∃ α : Path a b, ∀ s, (α s : K.space) ∈ vertexPiece hK D p := fun p hp a b ha hb ↦ by
    have h := ((hD.isSimplyConnected_vertexPiece hpure hp).isPathConnected).joinedIn _ ha _ hb
    exact ⟨pathInSet h.somePath fun s ↦ (h.somePath_mem s).1, h.somePath_mem⟩
  obtain ⟨a, haw, hau⟩ := hcorner w u hw hu hwu
  obtain ⟨b, hbu, hbv⟩ := hcorner u v hu hv huv
  obtain ⟨c, hcv, hcw⟩ := hcorner v w hv hw hvw
  obtain ⟨α, hα⟩ := hpath u hu a b hau hbu
  obtain ⟨β, hβ⟩ := hpath v hv b c hbv hcv
  obtain ⟨γ, hγ⟩ := hpath w hw c a hcw haw
  exact ⟨a, b, c, α, β, γ, hα, hβ, hγ⟩

end IsSideCondition

end Canon
