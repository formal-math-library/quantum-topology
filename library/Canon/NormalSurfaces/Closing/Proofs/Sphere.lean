/-
A gluing that closes is a union of spheres.
-/
import Canon.Lemmas.NormalSurfaces.Closing.Failure
import Canon.Lemmas.NormalSurfaces.Crushing.Basic
import Canon.NormalSurfaces.BallJoins.Proofs.Blocks
import Canon.NormalSurfaces.Closing.Proofs.Body
import Canon.NormalSurfaces.Closing.Proofs.Cores

/-!
# Closing gluings are spheres

Let the growth reach all edges.  By the count, the faces not spent are two slots fewer than twice
the tetrahedra for each class.  In a class the body is one ball, so its sphere is connected, and
it is where the body meets the cut cores; hence the faces not spent join the tetrahedra of the
class in one tree and the cut cores form one ball too.  The class fills a component of the space,
two balls with one sphere, hence a 3-sphere.

## Main results

* `NormalSurfaces.isSphereUnion_of_closes`: the components are 3-spheres.
-/

open Set Metric Topology TetrahedralGluing

namespace NormalSurfaces

/-- A ball inside a set is one of that set as a space. -/
private theorem isBallPair_preimage_val {M : Type*} [TopologicalSpace M] {E : Type*}
    [NormedAddCommGroup E] {s A T : Set M} (hA : A ⊆ s) (h : BallCut.IsBallPair E A T) :
    BallCut.IsBallPair E ((↑) ⁻¹' A : Set s) ((↑) ⁻¹' T) := by
  obtain ⟨a, ha⟩ := h
  let j : ((↑) ⁻¹' A : Set s) ≃ₜ A :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hA y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨j.trans a, fun x => ha (j x)⟩

/-- A ball is the closure of itself less its sphere. -/
private theorem subset_closure_sdiff_of_isBallPair {M : Type*} [TopologicalSpace M] {A T : Set M}
    (h : BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) A T) : A ⊆ closure (A \ T) := by
  obtain ⟨a, ha⟩ := h
  intro x hx
  have hd : Dense {p : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 | ‖p.1‖ < 1} := by
    intro p
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage]
    refine closure_mono ?_ ((closure_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero).symm.subset
      p.2)
    exact fun y hy => ⟨⟨y, ball_subset_closedBall hy⟩, mem_ball_zero_iff.1 hy, rfl⟩
  have hsub := map_mem_closure (f := fun q => (a.symm q : M))
    (continuous_subtype_val.comp a.symm.continuous) (hd (a ⟨x, hx⟩))
    (t := A \ T) fun q hq => ⟨(a.symm q).2, fun hT => by
      have := (ha (a.symm q)).1 hT
      rw [Homeomorph.apply_symm_apply] at this
      exact absurd this (ne_of_lt hq)⟩
  simpa using hsub

/-- A connected union of balls in an open and closed set is a ball. -/
private theorem exists_isBallPair_inter {M : Type*} [TopologicalSpace M] [T2Space M]
    {S U : Set M} (hS : IsBallUnion S) (hU : IsClopen U) (h : IsConnected (S ∩ U)) :
    ∃ T, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (S ∩ U) T := by
  obtain ⟨ι, _, B, hd, hB, rfl⟩ := hS
  obtain ⟨i, hi⟩ := exists_subset_of_isConnected_of_subset_iUnion
    (fun j => (hB j).choose_spec.isClosed) hd h inter_subset_left
  obtain ⟨x, hx⟩ := h.nonempty
  obtain ⟨T, hT⟩ := hB i
  have hU' : B i ⊆ U :=
    hT.isConnected.isPreconnected.subset_isClopen hU ⟨x, hi hx, hx.2⟩
  rw [subset_antisymm hi (subset_inter (subset_iUnion B i) hU')]
  exact ⟨T, hT⟩

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {K : Set g.EndPair}
  {F : Finset (Fin n × Fin 4)}

/-- Corners of one vertex are at one class. -/
private theorem tetClass_eq_of_endPair_eq (hK : ∀ t i j, i ≠ j → g.endPair (t, i, j) ∈ K)
    {t s : Fin n} {a b : Fin 4} (h : g.endPair (t, a, a) = g.endPair (s, b, b)) :
    tetClass g K t = tetClass g K s := by
  rw [← mk_corner_eq_tetClass hK t a, ← mk_corner_eq_tetClass hK s b]
  exact congrArg _ (Subtype.ext h)

/-- The point of coordinate `3 / 4` at one corner, none at the next and `1 / 8` elsewhere. -/
private theorem exists_cornerPlatePoint {u a : Fin 4} (hua : u ≠ a) :
    ∃ y : stdSimplex ℝ (Fin 4), (y : Fin 4 → ℝ) u = 3 / 4 ∧ y ∈ plateHalf a := by
  let w : Fin 4 → ℝ := fun c => if c = u then 3 / 4 else if c = a then 0 else 1 / 8
  have h0 : ∀ c, 0 ≤ w c ∧ w c ≤ 3 / 4 := fun c => by
    simp only [w]
    split_ifs <;> norm_num
  refine ⟨⟨w, fun c => (h0 c).1, ?_⟩, if_pos rfl,
    mem_crushedCore_iff.2 ⟨fun c => (h0 c).2, fun c e hce => ?_⟩, ?_⟩
  · fin_cases u <;> fin_cases a <;> simp [w, Fin.sum_univ_four] at hua ⊢ <;> norm_num
  · show 1 / 16 ≤ w c + w e
    simp only [w]
    split_ifs <;> (try subst_vars) <;> first | exact absurd rfl hce | norm_num
  · show w a ≤ _
    simp [w, hua.symm]

/-- A set that connects the two ends of every edge of a class connects all its corners. -/
theorem connectedComponentIn_vertex_eq (hK : ∀ t i j, i ≠ j → g.endPair (t, i, j) ∈ K)
    (hedge : ∀ C ∈ K, g.tail C ≠ C) (t₀ : Fin n) {X : Set g.space}
    (hcolumn : ∀ (t : Fin n) (u v : Fin 4) (y : stdSimplex ℝ (Fin 4)),
      tetClass g K t = tetClass g K t₀ → u ≠ v → (y : Fin 4 → ℝ) u ≤ 3 / 4 →
      (y : Fin 4 → ℝ) v ≤ 3 / 4 → 15 / 16 ≤ (y : Fin 4 → ℝ) u + (y : Fin 4 → ℝ) v →
      connectedComponentIn X (Quot.mk g.Glued ⟨t, y⟩) = connectedComponentIn X (g.vertex t u))
    {t : Fin n} (a : Fin 4) (ht : tetClass g K t = tetClass g K t₀) :
    connectedComponentIn X (g.vertex t a) = connectedComponentIn X (g.vertex t₀ 0) := by
  classical
  set r := g.endPair (t₀, 0, 0)
  -- the component of a vertex
  let H : g.EndPair → Set g.space :=
    Quot.lift (fun x => connectedComponentIn X (g.vertex x.1 x.2.1)) fun x _ ⟨a, hi, _, h⟩ => by
      subst h
      exact congrArg _ (vertex_vertexMap g hi).symm
  have hH : ∀ u v, EdgesConnect g K u v → EdgesConnect g K u r → H u = H v := by
    intro u v h
    induction h with
    | rel u v h =>
      obtain ⟨C, hC, rfl, rfl⟩ := h
      intro hr
      obtain ⟨⟨t, i, j⟩, rfl⟩ := g.exists_endPair C
      have hij : i ≠ j := fun e => hedge _ hC (by rw [g.tail_endPair, ← e])
      have ht : tetClass g K t = tetClass g K t₀ :=
        (mk_corner_eq_tetClass hK t i).symm.trans (Quotient.sound hr)
      let w : Fin 4 → ℝ := fun e => if e = i ∨ e = j then 1 / 2 else 0
      let z : stdSimplex ℝ (Fin 4) := ⟨w, fun e => by simp only [w]; split_ifs <;> norm_num, by
        fin_cases i <;> fin_cases j <;> simp [w, Fin.sum_univ_four] at hij ⊢ <;> norm_num⟩
      have hzi : (z : Fin 4 → ℝ) i = 1 / 2 := if_pos (.inl rfl)
      have hzj : (z : Fin 4 → ℝ) j = 1 / 2 := if_pos (.inr rfl)
      exact (hcolumn t i j z ht hij (by linarith) (by linarith) (by linarith)).symm.trans
        (hcolumn t j i z ht hij.symm (by linarith) (by linarith) (by linarith))
    | refl u => exact fun _ => rfl
    | symm u v h ih => exact fun hr => (ih (.trans _ _ _ h hr)).symm
    | trans u v w h _ ih ih' =>
      exact fun hr => (ih hr).trans (ih' (.trans _ _ _ (.symm _ _ h) hr))
  have h : EdgesConnect g K (g.endPair (t, a, a)) r :=
    Quotient.exact ((mk_corner_eq_tetClass hK t a).trans ht)
  exact hH _ _ h h

/-- **The body over a class is connected.** -/
theorem isConnected_grownBody_inter_classPiece (hM : TopManifold.IsClosedManifold 3 g.space)
    (hK : ∀ t i j, i ≠ j → g.endPair (t, i, j) ∈ K)
    (hedge : ∀ C ∈ K, g.tail C ≠ C) (hF : ∀ f ∈ F, g.partner f ∈ F) (t₀ : Fin n) :
    IsConnected (grownBody g K F ∩ classPiece g K (tetClass g K t₀)) := by
  classical
  have := hM.2.1
  have hrev := g.hasNoReversedEdge_of_isClosedManifold hM
  set X := grownBody g K F ∩ classPiece g K (tetClass g K t₀)
  have hmem : ∀ {q : Σ _ : Fin n, stdSimplex ℝ (Fin 4)}, q ∈ grownPart g K F →
      tetClass g K q.1 = tetClass g K t₀ → Quot.mk g.Glued q ∈ X := fun {q} hq h =>
    ⟨⟨q, hq, rfl⟩, (mk_mem_classPiece_iff hK).2 h⟩
  have hjoin : ∀ {S : Set g.space}, IsConnected S → S ⊆ X → ∀ {p q}, p ∈ S → q ∈ S →
      connectedComponentIn X p = connectedComponentIn X q := fun {S} hS hSX {p q} hp hq =>
    connectedComponentIn_eq (hS.isPreconnected.subset_connectedComponentIn hp hSX hq)
  have hcorner : ∀ (t : Fin n) (a : Fin 4),
      g.vertex t a ∈ vertexBall g (g.vertex t a) := fun t a =>
    ⟨⟨t, ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩⟩, ⟨a, rfl, by simp; norm_num⟩, rfl⟩
  -- a corner and what is in its vertex ball
  have hvertex : ∀ (t : Fin n) (a : Fin 4) (y : stdSimplex ℝ (Fin 4)),
      tetClass g K t = tetClass g K t₀ → 3 / 4 ≤ (y : Fin 4 → ℝ) a →
      connectedComponentIn X (Quot.mk g.Glued ⟨t, y⟩) = connectedComponentIn X (g.vertex t a) := by
    intro t a y ht hy
    obtain ⟨T, hT⟩ := exists_isBallPair_vertexBall hM t a
    refine hjoin hT.isConnected ?_ ⟨⟨t, y⟩, ⟨a, rfl, hy⟩, rfl⟩ (hcorner t a)
    rintro _ ⟨q, ⟨b, hb, hb'⟩, rfl⟩
    exact hmem (.inl ⟨b, hb'⟩)
      ((tetClass_eq_of_endPair_eq hK ((g.vertex_eq_vertex_iff (q.1, b) (t, a)).1 hb)).trans ht)
  -- a column and the corner at its tail
  have hcolumn : ∀ (t : Fin n) (u v : Fin 4) (y : stdSimplex ℝ (Fin 4)),
      tetClass g K t = tetClass g K t₀ → u ≠ v → (y : Fin 4 → ℝ) u ≤ 3 / 4 →
      (y : Fin 4 → ℝ) v ≤ 3 / 4 → 15 / 16 ≤ (y : Fin 4 → ℝ) u + (y : Fin 4 → ℝ) v →
      connectedComponentIn X (Quot.mk g.Glued ⟨t, y⟩) = connectedComponentIn X (g.vertex t u) := by
    intro t u v y ht huv hu hv hs
    let w : Fin 4 → ℝ := fun e => if e = u then 3 / 4 else if e = v then 1 / 4 else 0
    let z : stdSimplex ℝ (Fin 4) := ⟨w, fun e => by simp only [w]; split_ifs <;> norm_num, by
      fin_cases u <;> fin_cases v <;> simp [w, Fin.sum_univ_four] at huv ⊢ <;> norm_num⟩
    have hzu : (z : Fin 4 → ℝ) u = 3 / 4 := if_pos rfl
    have hzv : (z : Fin 4 → ℝ) v = 1 / 4 := by
      show w v = _
      simp [w, huv.symm]
    rw [← hvertex t u z ht hzu.ge]
    refine hjoin (isBallPair_edgeColumn hrev t huv).isConnected ?_
      ⟨⟨t, y⟩, ⟨u, v, huv, rfl, hu, hv, hs⟩, rfl⟩
      ⟨⟨t, z⟩, ⟨u, v, huv, rfl, hzu.le, by linarith, by linarith⟩, rfl⟩
    rintro _ ⟨q, ⟨i, j, hij, hC, -, -, hs'⟩, rfl⟩
    exact hmem (.inr (.inl ⟨i, j, hij, hK _ _ _ hij, hs'⟩))
      ((tetClass_eq_of_endPair_eq hK (congrArg g.tail hC)).trans ht)
  have hsame : ∀ (t : Fin n) (a : Fin 4), tetClass g K t = tetClass g K t₀ →
      connectedComponentIn X (g.vertex t a) = connectedComponentIn X (g.vertex t₀ 0) :=
    fun _ a => connectedComponentIn_vertex_eq hK hedge t₀ hcolumn a
  have hbase : g.vertex t₀ 0 ∈ X :=
    hmem (.inl ⟨0, by simp; norm_num⟩) rfl
  refine ⟨⟨_, hbase⟩, ?_⟩
  have hsub : X ⊆ connectedComponentIn X (g.vertex t₀ 0) := by
    intro p hp
    obtain ⟨⟨t, y⟩, rfl⟩ := Quot.exists_rep p
    have ht : tetClass g K t = tetClass g K t₀ := (mk_mem_classPiece_iff hK).1 hp.2
    suffices key : ∃ a, connectedComponentIn X (Quot.mk g.Glued ⟨t, y⟩) =
        connectedComponentIn X (g.vertex t a) by
      obtain ⟨a, ha⟩ := key
      rw [← hsame t a ht, ← ha]
      exact mem_connectedComponentIn hp
    rcases (mk_mem_glueImage_iff g (glued_mem_grownPart g hF)).1 hp.1 with
      ⟨a, ha⟩ | ⟨u, v, huv, -, hs⟩ | ⟨a, ha, hy⟩
    · exact ⟨a, hvertex t a y ht ha⟩
    · dsimp only at hs
      rcases le_total (3 / 4) ((y : Fin 4 → ℝ) u) with hu | hu
      · exact ⟨u, hvertex t u y ht hu⟩
      rcases le_total (3 / 4) ((y : Fin 4 → ℝ) v) with hv | hv
      · exact ⟨v, hvertex t v y ht hv⟩
      exact ⟨u, hcolumn t u v y ht huv hu hv hs⟩
    · dsimp only at ha hy
      obtain ⟨u, hu⟩ := exists_ne a
      obtain ⟨z, hzu, hz⟩ := exists_cornerPlatePoint hu
      refine ⟨u, ?_⟩
      rw [← hvertex t u z ht hzu.ge]
      obtain ⟨T, hT, -⟩ := exists_isBallPair_facePlate (g := g) (t, a)
      refine hjoin hT.isConnected ?_
        ⟨⟨t, y⟩, ⟨a, Finset.mem_insert_self _ _, hy⟩, rfl⟩
        ⟨⟨t, z⟩, ⟨a, Finset.mem_insert_self _ _, hz⟩, rfl⟩
      rintro _ ⟨q, ⟨b, hb, hq⟩, rfl⟩
      rcases Finset.mem_insert.1 hb with e | e
      · exact hmem (.inr (.inr ⟨b, e ▸ ha, hq⟩))
          ((congrArg (tetClass g K) (congrArg Prod.fst e :)).trans ht)
      · replace e := Finset.mem_singleton.1 e
        exact hmem (.inr (.inr ⟨b, e ▸ hF _ ha, hq⟩))
          ((congrArg (tetClass g K) (congrArg Prod.fst e :)).trans
            ((tetClass_partner hK (t, a)).trans ht))
  rw [hsub.antisymm (connectedComponentIn_subset _ _)]
  exact isPreconnected_connectedComponentIn

/-- The frontier of the body over a class is where it meets the cut cores. -/
private theorem frontier_grownBody_inter (hK : ∀ t i j, i ≠ j → g.endPair (t, i, j) ∈ K)
    (hF : ∀ f ∈ F, g.partner f ∈ F) (c : Quotient (connectSetoid g K)) :
    frontier (grownBody g K F ∩ classPiece g K c) =
      (grownBody g K F ∩ classPiece g K c) ∩ (cutCores g F univ ∩ classPiece g K c) := by
  have hcl : IsClosed (grownBody g K F ∩ classPiece g K c) :=
    (isClosed_glueImage g isClosed_grownPart).inter (isClosed_classPiece c)
  rw [hcl.frontier_eq]
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx, hxi⟩
    refine ⟨hx, ?_, hx.2⟩
    by_contra hB
    refine hxi (mem_interior.2 ⟨(cutCores g F univ)ᶜ ∩ classPiece g K c, fun y hy => ⟨?_, hy.2⟩,
      (isClosed_cutCores univ).isOpen_compl.inter (isOpen_classPiece hK c), hB, hx.2⟩)
    exact ((eq_univ_iff_forall.1 (grownBody_union_cutCores g hK (F := F))) y).resolve_right hy.1
  · rintro x ⟨hx, hxB, -⟩
    refine ⟨hx, fun hxi => ?_⟩
    obtain ⟨y, hy, hy'⟩ := _root_.mem_closure_iff.1
      (grownBody_inter_cutCores_subset_closure hF ⟨hx.1, hxB⟩) _ isOpen_interior hxi
    exact hy' (interior_subset hy).1

/-- The faces not spent join each class. -/
private theorem class_subset_of_closed (hM : TopManifold.IsClosedManifold 3 g.space)
    (hK : ∀ t i j, i ≠ j → g.endPair (t, i, j) ∈ K) (hedge : ∀ C ∈ K, g.tail C ≠ C)
    (hF : ∀ f ∈ F, g.partner f ∈ F) (hS : IsBallUnion (grownBody g K F)) (D : Set (Fin n))
    (hD : ∀ f : Fin n × Fin 4, f.1 ∈ D → f ∉ F → (g.partner f).1 ∈ D) :
    ∀ t ∈ D, ∀ u, tetClass g K u = tetClass g K t → u ∈ D := by
  intro t ht u hu
  by_contra huD
  have := hM.2.1
  set c := tetClass g K t
  set U := classPiece g K c
  set D' := {s | tetClass g K s = c ∧ s ∉ D}
  have hD' : ∀ f : Fin n × Fin 4, f.1 ∈ D' → f ∉ F → (g.partner f).1 ∈ D' := fun f hf hfF =>
    ⟨(tetClass_partner hK f).trans hf.1, fun hm => hf.2 (by
      have := hD _ hm fun h => hfF (g.partner_partner f ▸ hF _ h)
      rwa [g.partner_partner] at this)⟩
  obtain ⟨T, hT⟩ := exists_isBallPair_inter hS ⟨isClosed_classPiece c, isOpen_classPiece hK c⟩
    (isConnected_grownBody_inter_classPiece hM hK hedge hF t)
  have hconn := isConnected_rim (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num) hT
  rw [inter_eq_frontier_of_isBallPair hM hT, frontier_grownBody_inter hK hF] at hconn
  have hpoint : ∀ s, tetClass g K s = c → ∀ E : Set (Fin n), s ∈ E →
      ((grownBody g K F ∩ U ∩ (cutCores g F univ ∩ U)) ∩ cutCores g F E).Nonempty := by
    intro s hs E hsE
    let w : Fin 4 → ℝ := fun e => if e = 0 then 3 / 4 else 1 / 12
    let z : stdSimplex ℝ (Fin 4) := ⟨w, fun e => by simp only [w]; split_ifs <;> norm_num, by
      simp [w, Fin.sum_univ_four]; norm_num⟩
    have hcore : ∀ E : Set (Fin n), s ∈ E → (⟨s, z⟩ : Σ _ : Fin n, stdSimplex ℝ (Fin 4)) ∈
        corePart F E := fun E hsE => by
      refine ⟨hsE, mem_crushedCore_iff.2 ⟨fun e => ?_, fun e e' _ => ?_⟩, fun e _ => ?_⟩
      · show w e ≤ 3 / 4
        simp only [w]
        split_ifs <;> norm_num
      · show 1 / 16 ≤ w e + w e'
        simp only [w]
        split_ifs <;> norm_num
      · show 1 / 64 ≤ w e
        simp only [w]
        split_ifs <;> norm_num
    have hU : Quot.mk g.Glued ⟨s, z⟩ ∈ U := (mk_mem_classPiece_iff hK).2 hs
    exact ⟨_, ⟨⟨⟨_, .inl ⟨0, (show w 0 = 3 / 4 from if_pos rfl).ge⟩, rfl⟩, hU⟩,
      ⟨_, hcore univ trivial, rfl⟩, hU⟩,
      _, hcore E hsE, rfl⟩
  obtain ⟨p, -, hp, hp'⟩ := isPreconnected_closed_iff.1 hconn.isPreconnected _ _
    (isClosed_cutCores D) (isClosed_cutCores D')
    (fun p hp => by
      obtain ⟨q, ⟨-, h1, h2⟩, rfl⟩ := hp.2.1
      have hq : tetClass g K q.1 = c := (mk_mem_classPiece_iff hK).1 hp.2.2
      by_cases hqD : q.1 ∈ D
      exacts [.inl ⟨q, ⟨hqD, h1, h2⟩, rfl⟩, .inr ⟨q, ⟨⟨hq, hqD⟩, h1, h2⟩, rfl⟩])
    (hpoint t rfl D ht) (hpoint u hu D' ⟨hu, huD⟩)
  obtain ⟨q, rfl⟩ := Quot.exists_rep p
  rw [cutCores, mk_mem_glueImage_iff g (glued_mem_corePart g hF hD)] at hp
  rw [cutCores, mk_mem_glueImage_iff g (glued_mem_corePart g hF hD')] at hp'
  exact hp'.1.2 hp.1

/-- The cut cores over a class are connected. -/
private theorem isConnected_cutCores_inter (hK : ∀ t i j, i ≠ j → g.endPair (t, i, j) ∈ K)
    (hF : ∀ f ∈ F, g.partner f ∈ F)
    (hconn : ∀ D : Set (Fin n), (∀ f : Fin n × Fin 4, f.1 ∈ D → f ∉ F → (g.partner f).1 ∈ D) →
      ∀ t ∈ D, ∀ u, tetClass g K u = tetClass g K t → u ∈ D) (t₀ : Fin n) :
    IsConnected (cutCores g F univ ∩ classPiece g K (tetClass g K t₀)) := by
  classical
  set X := cutCores g F univ ∩ classPiece g K (tetClass g K t₀)
  let q : Fin n → stdSimplex ℝ (Fin 4) → g.space := fun t y => Quot.mk g.Glued ⟨t, y⟩
  let box : Fin n → Set (stdSimplex ℝ (Fin 4)) := fun t =>
    boxBody (cutFloor (Finset.univ.filter fun a => (t, a) ∈ F)) fun _ => 3 / 4
  have hbox : ∀ {t y}, y ∈ crushedCore → (∀ a, (t, a) ∈ F → 1 / 64 ≤ (y : Fin 4 → ℝ) a) →
      y ∈ box t := fun hy h =>
    mem_cutBox_iff.2 ⟨hy, fun a ha => h a (Finset.mem_filter.1 ha).2⟩
  have hX : ∀ {t}, tetClass g K t = tetClass g K t₀ → q t '' box t ⊆ X := by
    rintro t ht _ ⟨y, hy, rfl⟩
    obtain ⟨h1, h2⟩ := mem_cutBox_iff.1 hy
    exact ⟨⟨⟨t, y⟩, ⟨trivial, h1, fun a ha => h2 a (by simp [ha])⟩, rfl⟩,
      (mk_mem_classPiece_iff hK).2 ht⟩
  have hjoin : ∀ {t}, tetClass g K t = tetClass g K t₀ → ∀ {p p'}, p ∈ q t '' box t →
      p' ∈ q t '' box t → connectedComponentIn X p = connectedComponentIn X p' :=
    fun {t} ht {p p'} hp hp' =>
      connectedComponentIn_eq (((isBallPair_cutBox _).isConnected.image (q t)
        (continuous_quot_mk.comp (@continuous_sigmaMk (Fin n) (fun _ => stdSimplex ℝ (Fin 4)) _ t)
          ).continuousOn).isPreconnected.subset_connectedComponentIn hp (hX ht) hp')
  let mid : stdSimplex ℝ (Fin 4) := ⟨fun _ => 1 / 4, fun _ => by norm_num, by simp⟩
  have hmid : ∀ t, q t mid ∈ q t '' box t := fun t => ⟨mid, hbox
    (mem_crushedCore_iff.2 ⟨fun _ => show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num,
      fun _ _ _ => show (1 / 16 : ℝ) ≤ 1 / 4 + 1 / 4 by norm_num⟩)
    (fun _ _ => show (1 / 64 : ℝ) ≤ 1 / 4 by norm_num), rfl⟩
  set D := {t | tetClass g K t = tetClass g K t₀ ∧
    connectedComponentIn X (q t mid) = connectedComponentIn X (q t₀ mid)}
  have hD : ∀ f : Fin n × Fin 4, f.1 ∈ D → f ∉ F → (g.partner f).1 ∈ D := by
    rintro f ⟨hc, he⟩ hf
    have hc' := (tetClass_partner hK f).trans hc
    refine ⟨hc', ?_⟩
    let w : Fin 4 → ℝ := fun e => if e = f.2 then 0 else 1 / 3
    let z : stdSimplex ℝ (Fin 4) := ⟨w, fun e => by simp only [w]; split_ifs <;> norm_num, by
      obtain ⟨t, a⟩ := f
      fin_cases a <;> simp [w, Fin.sum_univ_four] <;> norm_num⟩
    have hz0 : (z : Fin 4 → ℝ) f.2 = 0 := if_pos rfl
    have hzcore : z ∈ crushedCore := mem_crushedCore_iff.2 ⟨fun e => by
      show w e ≤ 3 / 4
      simp only [w]
      split_ifs <;> norm_num, fun e e' hne => by
      show 1 / 16 ≤ w e + w e'
      simp only [w]
      split_ifs <;> (try subst_vars) <;> first | exact absurd rfl hne | norm_num⟩
    have hzF : ∀ a, (f.1, a) ∈ F → 1 / 64 ≤ (z : Fin 4 → ℝ) a := fun a ha => by
      have : a ≠ f.2 := fun e => hf (by rw [e] at ha; exact ha)
      show 1 / 64 ≤ w a
      simp only [w, if_neg this]
      norm_num
    have hglue := glued_acrossFace g (a := f.2) (y := ⟨f.1, z⟩) hz0
    obtain ⟨-, h2, h3⟩ := glued_mem_corePart g (D := univ) hF (fun _ _ _ => trivial) ⟨f.1, z⟩
      ⟨trivial, hzcore, hzF⟩ _ hglue
    rw [← he, hjoin hc (hmid f.1) ⟨z, hbox hzcore hzF, rfl⟩,
      hjoin hc' (hmid _) ⟨_, hbox h2 h3, rfl⟩]
    exact congrArg _ (Quot.sound hglue).symm
  have hall : ∀ t, tetClass g K t = tetClass g K t₀ → t ∈ D := hconn D hD t₀ ⟨rfl, rfl⟩
  refine ⟨⟨_, hX rfl (hmid t₀)⟩, ?_⟩
  have hsub : X ⊆ connectedComponentIn X (q t₀ mid) := by
    rintro _ ⟨⟨⟨t, y⟩, ⟨-, h1, h2⟩, rfl⟩, hc⟩
    have ht := (mk_mem_classPiece_iff hK).1 hc
    have hy : q t y ∈ q t '' box t := ⟨y, hbox h1 h2, rfl⟩
    rw [← (hall t ht).2, hjoin ht (hmid t) hy]
    exact mem_connectedComponentIn (hX ht hy)
  rw [hsub.antisymm (connectedComponentIn_subset _ _)]
  exact isPreconnected_connectedComponentIn

/-- **A closed manifold glued from tetrahedra that closes is a union of 3-spheres.** -/
theorem isSphereUnion_of_closes {n : ℕ} (g : TetrahedralGluing (Fin n))
    (hM : TopManifold.IsClosedManifold 3 g.space) (h : Closes g) : IsSphereUnion g.space := by
  classical
  obtain ⟨K, hKg, hK⟩ := h
  have := hM.2.1
  have hedge : ∀ C ∈ K, g.tail C ≠ C := fun C hC => hKg.tail_ne hC
  obtain ⟨F, hF, -, hS, hcount⟩ := exists_isBallUnion_grownBody hM hKg
  have hKset : K = {C : g.EndPair | g.tail C ≠ C} := by
    refine Subset.antisymm hedge fun C hC => ?_
    obtain ⟨⟨t, i, j⟩, rfl⟩ := g.exists_endPair C
    exact hK t i j fun e => hC (by rw [g.tail_endPair, ← e])
  have hV : {v : g.EndPair | g.tail v = v}.ncard = Nat.card g.Vertices :=
    (Nat.card_coe_set_eq _).symm
  have hFcard : F.card = 2 * n + 2 * vertexClassCount g K := by
    have h2 := two_mul_ncard_edges (g := g) fun v hv =>
      isSphericalVertex_of_isClosedManifold g hM hv
    rw [← hKset, hV] at h2
    omega
  have hconn := fun D hD => class_subset_of_closed hM hK hedge hF hS D hD
  have hB := isBallUnion_cutCores hM hK hF hFcard hconn
  intro p
  obtain ⟨⟨t, y⟩, rfl⟩ := Quot.exists_rep p
  set U := classPiece g K (tetClass g K t)
  have hU : IsClopen U := ⟨isClosed_classPiece _, isOpen_classPiece hK _⟩
  have hAc := isConnected_grownBody_inter_classPiece hM hK hedge hF t
  have hBc := isConnected_cutCores_inter hK hF hconn t
  obtain ⟨T, hT⟩ := exists_isBallPair_inter hS hU hAc
  obtain ⟨R, hR⟩ := exists_isBallPair_inter hB hU hBc
  set A := grownBody g K F ∩ U
  set B := cutCores g F univ ∩ U
  have hcover : A ∪ B = U := by
    rw [← union_inter_distrib_right, grownBody_union_cutCores g hK, univ_inter]
  have hfA : frontier A = A ∩ B := frontier_grownBody_inter hK hF _
  have hfB : frontier B = A ∩ B := by
    rw [hR.isClosed.frontier_eq]
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx, hxi⟩
      refine ⟨by_contra fun hA => hxi (mem_interior.2 ⟨Aᶜ ∩ U, fun z hz => ?_,
        hT.isClosed.isOpen_compl.inter hU.isOpen, hA, hx.2⟩), hx⟩
      exact (hcover.superset hz.2).resolve_left hz.1
    · rintro x ⟨hxA, hxB⟩
      refine ⟨hxB, fun hxi => ?_⟩
      obtain ⟨z, hz, hzA, hzf⟩ := _root_.mem_closure_iff.1
        (subset_closure_sdiff_of_isBallPair (isBallPair_frontier hM hT) hxA) _ isOpen_interior hxi
      exact hzf (hfA ▸ ⟨hzA, interior_subset hz⟩)
  have hne : (A ∩ B).Nonempty := by
    rw [← hfA, ← inter_eq_frontier_of_isBallPair hM hT]
    exact (isConnected_rim (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) hT).nonempty
  have hUc : IsConnected U := hcover ▸ hAc.union hne hBc
  have hmemU : Quot.mk g.Glued ⟨t, y⟩ ∈ U := (mk_mem_classPiece_iff hK).2 rfl
  rw [show connectedComponent (Quot.mk g.Glued ⟨t, y⟩) = U from
    (hU.connectedComponent_subset hmemU).antisymm
      (hUc.subset_connectedComponent hmemU)]
  have h1 := isBallPair_preimage_val (s := U) inter_subset_right (isBallPair_frontier hM hT)
  have h2 := isBallPair_preimage_val (s := U) inter_subset_right
    (isBallPair_congr_rim (T' := frontier A) (isBallPair_frontier hM hR) (by rw [hfA, hfB]))
  refine nonempty_homeomorph_sphere_of_isBallPair h1 h2 ?_ ?_ ?_
  · rw [← preimage_union, hcover, Subtype.coe_preimage_self]
  · rw [← preimage_inter, ← hfA]
  · rw [← preimage_inter, ← preimage_inter, hfA]
    congr 1
    ext x
    simp only [A, B, mem_inter_iff]
    tauto

end NormalSurfaces
