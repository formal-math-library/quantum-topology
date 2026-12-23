import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceLens
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.HitNeighbours
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.LensSides
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.ReturningPiece
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SupportedMoves

/-!
# Returns over a segment of a side

In a family of disjoint transverse paths, a piece with both ends on one side bends to the lens arc
over the segment between its ends. A piece of the family which enters under this arc has its ends
on the segment, so a hit inside the segment gives a return over a shorter segment, and without such
hits nothing of the family is under the arc.

## Main results

* `Canon.IdealTriangulation.IsSegmentReturn.exists_straighten`
* `Canon.IdealTriangulation.IsSegmentReturn.exists_shorter`
* `Canon.IdealTriangulation.IsSegmentReturn.lens_free`
-/

noncomputable section

open scoped Topology
open Set Filter

namespace Canon.IdealTriangulation

private abbrev E := EuclideanSpace ℝ (Fin 2)

/-- Outside the open segment between its ends the lens height is zero. -/
lemma lensHeight_eq_zero {A B x : ℝ} (h : x ∉ Ioo (min A B) (max A B)) :
    lensHeight A B x = 0 := by
  rw [lensHeight, max_eq_left, zero_div]
  rcases not_and_or.1 h with h | h <;> rcases le_total A B with hab | hab <;>
    simp [hab] at h <;> nlinarith

/-- Inside the diamond the lens stays inside. -/
lemma abs_add_lensHeight_lt {A B x : ℝ} (hA : A ∈ Icc (-1 : ℝ) 1) (hB : B ∈ Icc (-1 : ℝ) 1)
    (hx : |x| < 1) : |x| + lensHeight A B x < 1 :=
  (abs_add_lensHeight_le hA hB hx.le).2 hx

variable {S : MarkedSurface} {T : IdealTriangulation S} [TopologicalSpace ModularWord]
  [DiscreteTopology ModularWord] {ι : Type*} {δ : ι → ℝ → S.carrier}

/-- A family of transverse marked paths without common inner points, each with a lift that joins
the ends of a Farey edge. -/
structure IsChordFamily (T : IdealTriangulation S) (δ : ι → ℝ → S.carrier) : Prop where
  isMarkedPath : ∀ i, IsMarkedPath (δ i)
  isTransverse : ∀ i, T.IsTransverse (δ i)
  disjoint : Pairwise fun i j => Disjoint (δ i '' Ioo 0 1) (δ j '' Ioo 0 1)
  exists_lift : ∀ i, ∃ G c c', T.LiftJoins T.fareyCocycle (δ i) G c c' ∧
    FareyCusp.IsEdge (T.cuspFarey c) (T.cuspFarey c')

/-- An isotopy that keeps transversality keeps a chord family. -/
lemma IsChordFamily.comp (hδ : T.IsChordFamily δ) {ψ : S.carrier ≃ₜ S.carrier}
    (hψ : MarkedSurface.IsIsotopicToId ψ) (htr : ∀ i, T.IsTransverse (ψ ∘ δ i)) :
    T.IsChordFamily fun i => ψ ∘ δ i where
  isMarkedPath i := (hδ.isMarkedPath i).comp ψ fun _ hp => hψ.apply_marked hp
  isTransverse := htr
  disjoint i j hij := by
    simp only [image_comp]
    exact (disjoint_image_iff ψ.injective).2 (hδ.disjoint hij)
  exists_lift i := by
    obtain ⟨G, c, c', h, he⟩ := hδ.exists_lift i
    obtain ⟨G', h'⟩ := h.exists_comp_isotopicToId (hδ.isMarkedPath i) hψ
    exact ⟨G', c, c', h', he⟩

/-- An inner point of one path is on no other path of the family and at no other time. -/
lemma IsChordFamily.eq_of_apply_eq (hδ : T.IsChordFamily δ) {i j : ι} {s t : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (h : δ j t = δ i s) : j = i ∧ t = s := by
  have ht' : t ∈ Ioo (0 : ℝ) 1 := by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    exacts [((hδ.isMarkedPath i).notMem_marked s hs (h ▸ (hδ.isMarkedPath j).zero_mem)).elim,
      ((hδ.isMarkedPath i).notMem_marked s hs (h ▸ (hδ.isMarkedPath j).one_mem)).elim, ht']
  obtain rfl : j = i := by_contra fun hne =>
    disjoint_left.1 (hδ.disjoint hne) ⟨t, ht', h⟩ ⟨s, hs, rfl⟩
  exact ⟨rfl, (hδ.isMarkedPath j).injOn ht' hs h⟩

omit [TopologicalSpace ModularWord] [DiscreteTopology ModularWord] in
/-- The image of an inner point of a side is the image of no other point of the closed side. -/
lemma eq_of_face_sidePath_eq {f : Fin T.numFaces} {k : Fin 3} {a r : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) (h : T.face f (sidePath k a) = T.face f (sidePath k r)) : a = r := by
  have hw : ∀ {s}, s ∈ Ioo (0 : ℝ) 1 → sidePath k s ∈ stdTriangleSide k := fun hs =>
    sidePath_image k ▸ mem_image_of_mem _ hs
  have hm : T.face f (sidePath k r) ∉ S.marked := fun hmem => by
    obtain ⟨t, ht, e⟩ := (T.face_side f k).mapsTo (hw hr)
    exact (T.edge _).notMem_marked t ht (e ▸ hmem)
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ha with rfl | rfl | ha'
  · exact (hm (h ▸ by simpa [sidePath] using T.face_vertex_mem_marked f k)).elim
  · exact (hm (h ▸ by simpa [sidePath] using T.face_vertex_mem_marked f (k + 1))).elim
  · exact sidePath_injective k ((T.face_side f k).injOn (hw ha') (hw hr) h)

/-- A piece of the path from one point of a side to another, one end at a hit; the points are
given by their positions in `[-1, 1]` along the side. -/
structure IsSegmentReturn (T : IdealTriangulation S) (γ : ℝ → S.carrier) (f : Fin T.numFaces)
    (k : Fin 3) (u v : ℝ) (z : ℝ → E) (A B : ℝ) : Prop where
  isFacePiece : T.IsFacePiece γ f u v z
  left_mem : A ∈ Icc (-1 : ℝ) 1
  right_mem : B ∈ Icc (-1 : ℝ) 1
  left_eq : z u = sidePath k ((1 + A) / 2)
  right_eq : z v = sidePath k ((1 + B) / 2)
  hit : u ∈ T.edgeHits γ ∨ v ∈ T.edgeHits γ

/-- The hits of the family strictly inside a segment of a side. -/
def innerHits (T : IdealTriangulation S) (δ : ι → ℝ → S.carrier) (f : Fin T.numFaces) (k : Fin 3)
    (A B : ℝ) : Set (ι × ℝ) :=
  {p | p.2 ∈ T.edgeHits (δ p.1) ∧
    ∃ x ∈ Ioo (min A B) (max A B), δ p.1 p.2 = T.face f (sidePath k ((1 + x) / 2))}

/-- There are finitely many inner hits. -/
lemma IsChordFamily.finite_innerHits [Finite ι] (hδ : T.IsChordFamily δ) (f : Fin T.numFaces)
    (k : Fin 3) (A B : ℝ) : (T.innerHits δ f k A B).Finite :=
  (Set.finite_iUnion fun i => ((hδ.isTransverse i).1.image (Prod.mk i))).subset
    fun p hp => mem_iUnion.2 ⟨p.1, p.2, hp.1, rfl⟩

namespace IsSegmentReturn

variable {γ : ℝ → S.carrier} {f : Fin T.numFaces} {k : Fin 3} {u v A B : ℝ} {z : ℝ → E}

omit [TopologicalSpace ModularWord] [DiscreteTopology ModularWord]

/-- The open segment of a return is in the open side. -/
lemma half_mem_Ioo (h : T.IsSegmentReturn γ f k u v z A B) {x : ℝ}
    (hx : x ∈ Ioo (min A B) (max A B)) : (1 + x) / 2 ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hx.1, le_min h.left_mem.1 h.right_mem.1],
    by linarith [hx.2, max_le h.left_mem.2 h.right_mem.2]⟩

/-- A return starts at the start or at a hit. -/
lemma left_eq_or_mem (h : T.IsSegmentReturn γ f k u v z A B) (hγ : IsMarkedPath γ) :
    u = 0 ∨ u ∈ T.edgeHits γ :=
  h.isFacePiece.left_eq_or_mem hγ (h.left_eq ▸ sidePath_notMem_interior _ _)

/-- A return stops at the end or at a hit. -/
lemma right_eq_or_mem (h : T.IsSegmentReturn γ f k u v z A B) (hγ : IsMarkedPath γ) :
    v = 1 ∨ v ∈ T.edgeHits γ :=
  h.isFacePiece.right_eq_or_mem hγ (h.right_eq ▸ sidePath_notMem_interior _ _)

/-- A return runs between two different points. -/
lemma ne (h : T.IsSegmentReturn γ f k u v z A B) (hγ : IsMarkedPath γ) : A ≠ B := by
  rintro rfl
  have hp := h.isFacePiece
  have e : γ u = γ v := by
    rw [← hp.face_eq u (left_mem_Icc.2 hp.lt.le), ← hp.face_eq v (right_mem_Icc.2 hp.lt.le),
      h.left_eq, h.right_eq]
  rcases h.hit with hu | hv
  · exact hγ.apply_ne ⟨hp.nonneg.trans hp.lt.le, hp.le_one⟩ hu.1 hp.lt.ne' e.symm
  · exact hγ.apply_ne ⟨hp.nonneg, hp.lt.le.trans hp.le_one⟩ hv.1 hp.lt.ne e

end IsSegmentReturn

/-- The lens arc over the segment between two positions. -/
def lensCurve (k : Fin 3) (A B : ℝ) : Set E :=
  (fun x => diamondPoint k id x (lensHeight A B x)) '' Ioo (min A B) (max A B)

variable {f : Fin T.numFaces} {k : Fin 3} {i : ι} {u v A B : ℝ} {z : ℝ → E}

namespace IsSegmentReturn

/-- A return bends to the lens arc, keeping all hits. -/
lemma exists_straighten (hR : T.IsSegmentReturn (δ i) f k u v z A B) (hδ : T.IsChordFamily δ) :
    ∃ ψ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId ψ ∧
      T.IsChordFamily (fun j => ψ ∘ δ j) ∧ (∀ j, T.edgeHits (ψ ∘ δ j) = T.edgeHits (δ j)) ∧
      T.innerHits (fun j => ψ ∘ δ j) f k A B = T.innerHits δ f k A B ∧
      ∃ z', T.IsSegmentReturn (ψ ∘ δ i) f k u v z' A B ∧ z' '' Ioo u v = lensCurve k A B := by
  obtain ⟨χ, ψ, hψ, hχ, hψf, hψχ, himg⟩ := T.exists_isIsotopicToId_face_lens f k hR.isFacePiece.lt
    hR.isFacePiece.continuousOn hR.isFacePiece.mapsTo (hR.isFacePiece.injOn (hδ.isMarkedPath i))
    hR.left_mem hR.right_mem (hR.ne (hδ.isMarkedPath i)) hR.left_eq hR.right_eq
  refine ⟨ψ, hψ, hδ.comp hψ fun j =>
    (hδ.isTransverse j).comp_supported (hδ.isMarkedPath j) hχ hψf hψχ,
    fun j => edgeHits_comp_of_supported hψf, ?_, χ ∘ z,
    ⟨hR.isFacePiece.comp_supported hχ hψχ, hR.left_mem, hR.right_mem, ?_, ?_, ?_⟩,
    by rw [image_comp]; exact himg⟩
  · ext ⟨j, t⟩
    simp only [innerHits, mem_ofPred_eq, edgeHits_comp_of_supported hψf, Function.comp_apply]
    refine and_congr_right fun ht => ?_
    rw [hψf _ fun h => ?_]
    obtain ⟨-, n, hn⟩ := ht
    exact disjoint_left.1 (T.edge_face_disjoint n f) hn h
  · rw [Function.comp_apply, hR.left_eq, hχ _ (sidePath_notMem_interior _ _)]
  · rw [Function.comp_apply, hR.right_eq, hχ _ (sidePath_notMem_interior _ _)]
  · simpa only [edgeHits_comp_of_supported hψf] using hR.hit

/-- Another piece of the family does not meet a straightened return. -/
lemma notMem_lensCurve (hR : T.IsSegmentReturn (δ i) f k u v z A B) (hδ : T.IsChordFamily δ)
    (hlens : z '' Ioo u v = lensCurve k A B) {j : ι} {u' v' : ℝ} {z' : ℝ → E}
    (hp : T.IsFacePiece (δ j) f u' v' z') (hu : u' = 0 ∨ u' ∈ T.edgeHits (δ j))
    (hv : v' = 1 ∨ v' ∈ T.edgeHits (δ j)) (hne : j = i → u' ≠ u) {s : ℝ} (hs : s ∈ Ioo u' v') :
    z' s ∉ lensCurve k A B := by
  rw [← hlens]
  rintro ⟨t, ht, e⟩
  have hp' := hR.isFacePiece
  obtain ⟨hij, rfl⟩ := hδ.eq_of_apply_eq (i := i) (j := j) (hp'.Ioo_subset ht)
    (Ioo_subset_Icc_self (hp.Ioo_subset hs)) (by
      rw [← hp.face_eq s (Ioo_subset_Icc_self hs), ← hp'.face_eq t (Ioo_subset_Icc_self ht), e])
  subst hij
  exact hne rfl (hp.eq_of_overlap hp' hu hv (hR.left_eq_or_mem (hδ.isMarkedPath _))
    (hR.right_eq_or_mem (hδ.isMarkedPath _)) hs ht).1

/-- A piece which meets the region under the straightened return ends on the segment. -/
lemma exists_end_mem (hR : T.IsSegmentReturn (δ i) f k u v z A B) (hδ : T.IsChordFamily δ)
    (hlens : z '' Ioo u v = lensCurve k A B) {j : ι} {u' v' : ℝ} {z' : ℝ → E}
    (hp : T.IsFacePiece (δ j) f u' v' z') (hu : u' = 0 ∨ u' ∈ T.edgeHits (δ j))
    (hv : v' = 1 ∨ v' ∈ T.edgeHits (δ j)) (hne : j = i → u' ≠ u) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc u' v')
    (hstart : ∃ x ∈ Ioo (min A B) (max A B), ∃ y ∈ Ico 0 (lensHeight A B x),
      z' s₀ = diamondPoint k id x y) {e : ℝ} (he : e = u' ∨ e = v') :
    ∃ x ∈ Icc (min A B) (max A B), z' e = sidePath k ((1 + x) / 2) := by
  have hlo : -1 ≤ min A B := le_min hR.left_mem.1 hR.right_mem.1
  have hhi : max A B ≤ 1 := max_le hR.left_mem.2 hR.right_mem.2
  have heI : e ∈ Icc u' v' := by
    rcases he with rfl | rfl
    exacts [left_mem_Icc.2 hp.lt.le, right_mem_Icc.2 hp.lt.le]
  have hbd : δ j e ∈ S.marked ∨ ∃ n, δ j e ∈ (T.edge n).inner := by
    rcases he with rfl | rfl
    · rcases hu with rfl | h
      exacts [.inl (hδ.isMarkedPath j).zero_mem, .inr h.2]
    · rcases hv with rfl | h
      exacts [.inl (hδ.isMarkedPath j).one_mem, .inr h.2]
  obtain ⟨x, hx, hxe⟩ := exists_end_eq_of_lens hlo hhi (continuous_lensHeight A B)
    (fun x hx => ⟨lensHeight_pos hx, abs_add_lensHeight_lt hR.left_mem hR.right_mem
      (abs_lt.2 ⟨hlo.trans_lt hx.1, hx.2.trans_le hhi⟩)⟩)
    (fun x hx => lensHeight_eq_zero hx) hp.lt hp.continuousOn hp.mapsTo
    (fun s hs x hx e' => hR.notMem_lensCurve hδ hlens hp hu hv hne hs ⟨x, hx, e'.symm⟩)
    hs₀ hstart heI fun hi => by
      rw [← hp.face_eq e heI] at hbd
      rcases hbd with h | ⟨n, h⟩
      · exact T.notMem_marked f _ hi h
      · exact disjoint_left.1 (T.edge_face_disjoint n f) h ⟨_, hi, rfl⟩
  refine ⟨x, hx, hxe.trans ?_⟩
  rw [diamondPoint_zero k (abs_le.2 ⟨hlo.trans hx.1, hx.2.trans hhi⟩)]
  rfl

/-- A hit inside the segment of a straightened return gives a return over less. -/
lemma exists_shorter (hR : T.IsSegmentReturn (δ i) f k u v z A B) (hδ : T.IsChordFamily δ)
    (hlens : z '' Ioo u v = lensCurve k A B) {p : ι × ℝ} (hp : p ∈ T.innerHits δ f k A B) :
    ∃ j u' v' z' A' B', T.IsSegmentReturn (δ j) f k u' v' z' A' B' ∧
      T.innerHits δ f k A' B' ⊂ T.innerHits δ f k A B := by
  obtain ⟨j, t⟩ := p
  obtain ⟨ht : t ∈ T.edgeHits (δ j), x, hx, he⟩ := hp
  change δ j t = _ at he
  have hr := hR.half_mem_Ioo hx
  have hlo : -1 ≤ min A B := le_min hR.left_mem.1 hR.right_mem.1
  have hhi : max A B ≤ 1 := max_le hR.left_mem.2 hR.right_mem.2
  obtain ⟨u', v', z', hp', hu, hv, hor, hzt⟩ := (hδ.isTransverse j).exists_piece_at_side
    (hδ.isMarkedPath j) ht (sidePath_image k ▸ mem_image_of_mem _ hr) he.symm
  have hne : j = i → u' ≠ u := by
    rintro rfl rfl
    have hR' := hR.isFacePiece
    obtain ⟨m, hm₁, hm₂⟩ := exists_between (lt_min hR'.lt hp'.lt)
    obtain ⟨-, rfl⟩ := hp'.eq_of_overlap hR' hu hv (hR.left_eq_or_mem (hδ.isMarkedPath _))
      (hR.right_eq_or_mem (hδ.isMarkedPath _)) ⟨hm₁, hm₂.trans_le (min_le_right _ _)⟩
      ⟨hm₁, hm₂.trans_le (min_le_left _ _)⟩
    rcases hor with rfl | rfl
    · rw [← hR'.face_eq _ (left_mem_Icc.2 hR'.lt.le), hR.left_eq] at he
      have := eq_of_face_sidePath_eq ⟨by linarith [hR.left_mem.1], by linarith [hR.left_mem.2]⟩
        hr he
      rcases le_total A B with h | h <;> simp [h] at hx <;> linarith [hx.1, hx.2]
    · rw [← hR'.face_eq _ (right_mem_Icc.2 hR'.lt.le), hR.right_eq] at he
      have := eq_of_face_sidePath_eq ⟨by linarith [hR.right_mem.1], by linarith [hR.right_mem.2]⟩
        hr he
      rcases le_total A B with h | h <;> simp [h] at hx <;> linarith [hx.1, hx.2]
  have htI : t ∈ Icc u' v' := by
    rcases hor with rfl | rfl
    exacts [left_mem_Icc.2 hp'.lt.le, right_mem_Icc.2 hp'.lt.le]
  have hend := fun e => hR.exists_end_mem hδ hlens hp' hu hv hne htI ⟨x, hx, 0,
    left_mem_Ico.2 (lensHeight_pos hx), by
      rw [hzt, diamondPoint_zero k (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)]; rfl⟩
    (e := e)
  have key : ∀ A' B', (A' = x ∨ B' = x) → A' ∈ Icc (min A B) (max A B) →
      B' ∈ Icc (min A B) (max A B) → T.innerHits δ f k A' B' ⊂ T.innerHits δ f k A B := by
    intro A' B' hor' hA hB
    have hsub : T.innerHits δ f k A' B' ⊆ T.innerHits δ f k A B := by
      rintro p ⟨hp, y, hy, e⟩
      exact ⟨hp, y, ⟨(le_min hA.1 hB.1).trans_lt hy.1, hy.2.trans_le (max_le hA.2 hB.2)⟩, e⟩
    refine (ssubset_iff_of_subset hsub).2 ⟨(j, t), ⟨ht, x, hx, he⟩, ?_⟩
    · rintro ⟨-, y, hy, e⟩
      change δ j t = _ at e
      have hyI : (1 + y) / 2 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hy.1, le_min hA.1 hB.1],
          by linarith [hy.2, max_le hA.2 hB.2]⟩
      obtain rfl : y = x := by linarith [eq_of_face_sidePath_eq hyI hr (e.symm.trans he)]
      rcases hor' with rfl | rfl
      · rcases le_total A' B' with h | h <;> simp [h] at hy
      · rcases le_total A' B' with h | h <;> simp [h] at hy
  rcases hor with rfl | rfl
  · obtain ⟨x', hx', e'⟩ := hend v' (.inr rfl)
    exact ⟨j, u', v', z', x, x', ⟨hp', ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ⟨hlo.trans hx'.1, hx'.2.trans hhi⟩, hzt, e', .inl ht⟩,
      key x x' (.inl rfl) (Ioo_subset_Icc_self hx) hx'⟩
  · obtain ⟨x', hx', e'⟩ := hend u' (.inl rfl)
    exact ⟨j, u', v', z', x', x, ⟨hp', ⟨hlo.trans hx'.1, hx'.2.trans hhi⟩,
      ⟨by linarith [hx.1], by linarith [hx.2]⟩, e', hzt, .inr ht⟩,
      key x' x (.inr rfl) hx' (Ioo_subset_Icc_self hx)⟩

/-- Without inner hits nothing of the family is under a straightened return. -/
lemma lens_free (hR : T.IsSegmentReturn (δ i) f k u v z A B) (hδ : T.IsChordFamily δ)
    (hlens : z '' Ioo u v = lensCurve k A B) (hM : T.innerHits δ f k A B = ∅) {j : ι} {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) {x y : ℝ} (hx : x ∈ Ioo (min A B) (max A B))
    (hy : y ∈ Ico 0 (lensHeight A B x)) : δ j s ≠ T.face f (diamondPoint k id x y) := by
  intro he
  have hlo : -1 ≤ min A B := le_min hR.left_mem.1 hR.right_mem.1
  have hhi : max A B ≤ 1 := max_le hR.left_mem.2 hR.right_mem.2
  have hx1 : |x| < 1 := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have inner : ∀ {l : ι} {t w : ℝ}, t ∈ Ioo (0 : ℝ) 1 → w ∈ Ioo (min A B) (max A B) →
      δ l t ≠ T.face f (sidePath k ((1 + w) / 2)) := fun {l t w} ht hw e =>
    eq_empty_iff_forall_notMem.1 hM (l, t) ⟨⟨ht, T.side f k, show δ l t ∈ _ from e ▸
      (T.face_side f k).mapsTo (sidePath_image k ▸ mem_image_of_mem _ (hR.half_mem_Ioo hw))⟩,
      w, hw, e⟩
  rcases hy.1.eq_or_lt with rfl | hy0
  · rw [diamondPoint_zero k hx1.le] at he
    exact inner hs hx he
  have hlt : |x| + y < 1 := by
    linarith [abs_add_lensHeight_lt hR.left_mem hR.right_mem hx1, hy.2]
  have hw : diamondPoint k id x y ∈ stdTriangleInterior :=
    ((diamondPoint_mem_sector_iff k (bijOn_id _) (.inl ⟨rfl, rfl⟩) hlt.le hy0).2 hlt).1
  have hsH : s ∉ T.edgeHits (δ j) := fun ⟨_, n, hn⟩ =>
    disjoint_left.1 (T.edge_face_disjoint n f) (he ▸ hn) ⟨_, hw, rfl⟩
  obtain ⟨g, u', v', z', hp', hu, hv, hsI⟩ :=
    (hδ.isTransverse j).exists_piece_around (hδ.isMarkedPath j) hs hsH
  obtain ⟨rfl, hzs⟩ := T.eq_of_face_eq_interior (hp'.mem_stdTriangle (Ioo_subset_Icc_self hsI)) hw
    ((hp'.face_eq s (Ioo_subset_Icc_self hsI)).trans he)
  have hR' := hR.isFacePiece
  have hu₀ := hR.left_eq_or_mem (hδ.isMarkedPath i)
  have hv₀ := hR.right_eq_or_mem (hδ.isMarkedPath i)
  have hne : j = i → u' ≠ u := by
    rintro rfl rfl
    obtain ⟨m, hm₁, hm₂⟩ := exists_between (lt_min hR'.lt hp'.lt)
    obtain ⟨-, rfl⟩ := hp'.eq_of_overlap hR' hu hv hu₀ hv₀ ⟨hm₁, hm₂.trans_le (min_le_right _ _)⟩
      ⟨hm₁, hm₂.trans_le (min_le_left _ _)⟩
    obtain ⟨-, hzeq⟩ := T.eq_of_face_eq_interior (hR'.mem_stdTriangle (Ioo_subset_Icc_self hsI))
      (hp'.mapsTo hsI) ((hR'.face_eq s (Ioo_subset_Icc_self hsI)).trans
        (hp'.face_eq s (Ioo_subset_Icc_self hsI)).symm)
    obtain ⟨x', hx', hxe⟩ := hlens.subset (mem_image_of_mem z hsI)
    obtain ⟨hxx, hyy⟩ := diamondPoint_inj k (bijOn_id _) (abs_add_lensHeight_lt hR.left_mem
      hR.right_mem (abs_lt.2 ⟨hlo.trans_lt hx'.1, hx'.2.trans_le hhi⟩)) hlt
      ((hxe.trans hzeq).trans hzs)
    subst hxx
    exact hy.2.ne hyy.symm
  have hend : ∀ {e}, e = u' ∨ e = v' → ∃ w ∈ Icc (min A B) (max A B),
      z' e = sidePath k ((1 + w) / 2) := fun he' =>
    hR.exists_end_mem hδ hlens hp' hu hv hne (Ioo_subset_Icc_self hsI) ⟨x, hx, y, hy, hzs⟩ he'
  have hnohit : ∀ {e}, e = u' ∨ e = v' → e ∉ T.edgeHits (δ j) := by
    intro e he' heH
    obtain ⟨w, hwI, hwe⟩ := hend he'
    have heI : e ∈ Icc u' v' := by
      rcases he' with rfl | rfl
      exacts [left_mem_Icc.2 hp'.lt.le, right_mem_Icc.2 hp'.lt.le]
    have hje : δ j e = T.face g (sidePath k ((1 + w) / 2)) := by rw [← hp'.face_eq e heI, hwe]
    have hwo : z' e ∈ stdTriangleSide k := by
      have hb : (1 + w) / 2 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hwI.1], by linarith [hwI.2]⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hb with h | h | h
      · exact ((hδ.isMarkedPath j).notMem_marked e heH.1 (by
          rw [hje, h]; simpa [sidePath] using T.face_vertex_mem_marked g k)).elim
      · exact ((hδ.isMarkedPath j).notMem_marked e heH.1 (by
          rw [hje, h]; simpa [sidePath] using T.face_vertex_mem_marked g (k + 1))).elim
      · exact hwe ▸ sidePath_image k ▸ mem_image_of_mem _ h
    have hwAB : w = A ∨ w = B := by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hwI with h | h | h
      · rcases min_cases A B with ⟨h', -⟩ | ⟨h', -⟩ <;> simp [h, h']
      · rcases max_cases A B with ⟨h', -⟩ | ⟨h', -⟩ <;> simp [h, h']
      · exact (inner heH.1 h hje).elim
    rcases hwAB with rfl | rfl
    · have e₀ : δ i u = δ j e := by
        rw [hje, ← hR'.face_eq u (left_mem_Icc.2 hR'.lt.le), hR.left_eq]
      obtain ⟨rfl, rfl⟩ := hδ.eq_of_apply_eq heH.1 ⟨hR'.nonneg, hR'.lt.le.trans hR'.le_one⟩ e₀
      rcases he' with rfl | rfl
      · exact hne rfl rfl
      · exact (hδ.isTransverse _).not_two_pieces_at_side heH hp' hR' hwo
          (hR.left_eq ▸ hwe ▸ hwo)
    · have e₀ : δ i v = δ j e := by
        rw [hje, ← hR'.face_eq v (right_mem_Icc.2 hR'.lt.le), hR.right_eq]
      obtain ⟨rfl, rfl⟩ := hδ.eq_of_apply_eq heH.1 ⟨hR'.nonneg.trans hR'.lt.le, hR'.le_one⟩ e₀
      rcases he' with rfl | rfl
      · exact (hδ.isTransverse _).not_two_pieces_at_side heH hR' hp'
          (hR.right_eq ▸ hwe ▸ hwo) hwo
      · obtain ⟨m, hm₁, hm₂⟩ := exists_between (max_lt hp'.lt hR'.lt)
        exact hne rfl (hp'.eq_of_overlap hR' hu hv hu₀ hv₀
          ⟨(le_max_left _ _).trans_lt hm₁, hm₂⟩ ⟨(le_max_right _ _).trans_lt hm₁, hm₂⟩).1
  obtain rfl : u' = 0 := hu.resolve_right (hnohit (.inl rfl))
  obtain rfl : v' = 1 := hv.resolve_right (hnohit (.inr rfl))
  obtain ⟨G, c, c', hG, hedge⟩ := hδ.exists_lift j
  refine hp'.ends_ne_of_isEdge (hδ.isMarkedPath j) hG hedge ?_
  obtain ⟨w₀, hw₀, e₀⟩ := hend (e := 0) (.inl rfl)
  obtain ⟨w₁, hw₁, e₁⟩ := hend (e := 1) (.inr rfl)
  have vert : ∀ {e w}, e ∈ Icc (0 : ℝ) 1 → δ j e ∈ S.marked → w ∈ Icc (min A B) (max A B) →
      z' e = sidePath k ((1 + w) / 2) → w = -1 ∨ w = 1 := by
    intro e w he' hm hwI hwe
    have hb : (1 + w) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hwI.1], by linarith [hwI.2]⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hb with h | h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
    · rw [← hp'.face_eq e he', hwe] at hm
      obtain ⟨t, ht, e'⟩ := (T.face_side g k).mapsTo (sidePath_image k ▸ mem_image_of_mem _ h)
      exact ((T.edge _).notMem_marked t ht (e' ▸ hm)).elim
  have hA : |A| < 1 ∨ |B| < 1 := by
    have key : ∀ {e w}, e ∈ T.edgeHits (δ i) → e ∈ Icc u v → z e = sidePath k ((1 + w) / 2) →
        w ∈ Icc (-1 : ℝ) 1 → |w| < 1 := by
      intro e w heH heI hwe hwI
      refine abs_lt.2 ⟨hwI.1.lt_of_ne fun h => ?_, hwI.2.lt_of_ne fun h => ?_⟩ <;>
        refine (hδ.isMarkedPath i).notMem_marked e heH.1 ?_ <;>
        rw [← hR'.face_eq e heI, hwe]
      · subst h; simpa [sidePath] using T.face_vertex_mem_marked g k
      · subst h; simpa [sidePath] using T.face_vertex_mem_marked g (k + 1)
    exact hR.hit.imp (fun h => key h (left_mem_Icc.2 hR'.lt.le) hR.left_eq hR.left_mem)
      fun h => key h (right_mem_Icc.2 hR'.lt.le) hR.right_eq hR.right_mem
  have hw : w₀ = w₁ := by
    have hnot : ¬(min A B = -1 ∧ max A B = 1) := fun ⟨h₁, h₂⟩ => by
      rcases le_total A B with h | h <;> simp [h] at h₁ h₂ <;> subst h₁ <;> subst h₂ <;>
        simp at hA
    rcases vert (left_mem_Icc.2 zero_le_one) (hδ.isMarkedPath j).zero_mem hw₀ e₀ with h | h <;>
      rcases vert (right_mem_Icc.2 zero_le_one) (hδ.isMarkedPath j).one_mem hw₁ e₁ with h' | h' <;>
      subst h <;> subst h' <;> first
        | rfl
        | exact absurd ⟨le_antisymm (by linarith [hw₀.1, hw₁.1]) hlo,
            le_antisymm hhi (by linarith [hw₀.2, hw₁.2])⟩ hnot
  rw [e₀, e₁, hw]

end IsSegmentReturn

end Canon.IdealTriangulation

end
