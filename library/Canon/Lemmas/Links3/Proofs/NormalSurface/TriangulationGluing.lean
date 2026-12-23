import Canon.Lemmas.NormalSurfaces.Decide.SimplicialPairing
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.CylinderAdjacency
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.VertexStar
import Canon.Topology.PiecewiseLinear.PartialGluing

/-!
# A triangulated 3-manifold as a gluing of tetrahedra

The tetrahedra of a triangulation, numbered, with their vertices in increasing order, are glued
along the triangles that two of them have in common.  When the triangulated space is a 3-manifold
with boundary, the space of this gluing is the manifold.

## Main definitions and results

* `Published3.Links.TriangulationGluing.gluing`: the gluing of a triangulated 3-manifold.
* `Published3.Links.TriangulationGluing.homeo`: its space is the manifold.
-/

open Set NormalSurfaces NormalSurfaces.IsPairingOf

noncomputable section

namespace Published3.Links.TriangulationGluing

section Labels

variable {m N : ℕ} (V : Fin m → Fin 4 → Fin N)

/-- The partial gluing `G` of tetrahedra with labelled corners pairs the faces with the same labels
and leaves the others free. -/
structure IsGluingOf (G : PartialGluing m) : Prop where
  /-- Glued faces lie in different tetrahedra and have the same labels. -/
  glued : ∀ i a j b σ, G.pairing (i, a) = some ((j, b), σ) →
    j ≠ i ∧ ∀ c, c ≠ a → V j (σ c) = V i c
  /-- The labels of a free face are in no other tetrahedron. -/
  free : ∀ i a, G.pairing (i, a) = none → ∀ j, j ≠ i → ¬ triangleSet V i a ⊆ tetraSet V j

variable {V} (hV : ∀ i, Function.Injective (V i))

include hV in
/-- If no triangle is in more than two tetrahedra, the faces with the same labels can be glued. -/
theorem exists_isGluingOf
    (htwo : ∀ i a j k, j ≠ i → k ≠ i → triangleSet V i a ⊆ tetraSet V j →
      triangleSet V i a ⊆ tetraSet V k → j = k) :
    ∃ G : PartialGluing m, IsGluingOf V G := by
  classical
  let P : Fin m × Fin 4 → Prop := fun f => ∃ j, j ≠ f.1 ∧ triangleSet V f.1 f.2 ⊆ tetraSet V j
  let other : ∀ f, P f → Fin m := fun f h => h.choose
  have hother : ∀ f (h : P f), other f h ≠ f.1 ∧ triangleSet V f.1 f.2 ⊆ tetraSet V (other f h) :=
    fun f h => h.choose_spec
  let perm : ∀ f, P f → Equiv.Perm (Fin 4) := fun f h =>
    (exists_perm_of_subset hV (hother f h).2).choose
  have hperm : ∀ f (h : P f) b, b ≠ f.2 → V (other f h) (perm f h b) = V f.1 b := fun f h =>
    (exists_perm_of_subset hV (hother f h).2).choose_spec
  let pairing : Fin m × Fin 4 → Option ((Fin m × Fin 4) × Equiv.Perm (Fin 4)) := fun f =>
    if h : P f then some ((other f h, perm f h f.2), perm f h) else none
  have hpair : ∀ f g σ, pairing f = some (g, σ) →
      ∃ h : P f, g = (other f h, perm f h f.2) ∧ σ = perm f h := by
    intro f g σ e
    by_cases h : P f
    · rw [show pairing f = some ((other f h, perm f h f.2), perm f h) from dif_pos h] at e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact ⟨h, rfl, rfl⟩
    · rw [show pairing f = none from dif_neg h] at e
      cases e
  refine ⟨{
    pairing := pairing
    pairing_symm := fun f g σ e => ?_
    pairing_ne := fun f g σ e => ?_
    pairing_opposite := fun f g σ e => ?_ }, ?_, ?_⟩
  · obtain ⟨h, rfl, rfl⟩ := hpair f g σ e
    obtain ⟨i, a⟩ := f
    set j := other (i, a) h
    set ρ := perm (i, a) h
    have hinv : ∀ b, b ≠ ρ a → V i (ρ⁻¹ b) = V j b := fun b hb => by
      rw [← hperm (i, a) h _ fun e => hb (Equiv.Perm.inv_eq_iff_eq.1 e)]
      exact congrArg (V j) (ρ.apply_symm_apply b)
    have hsub : triangleSet V j (ρ a) ⊆ tetraSet V i := fun v hv => by
      obtain ⟨b, hb, rfl⟩ := (mem_triangleSet V).1 hv
      exact (mem_tetraSet V).2 ⟨ρ⁻¹ b, hinv b hb⟩
    have h' : P (j, ρ a) := ⟨i, (hother (i, a) h).1.symm, hsub⟩
    have hi : other (j, ρ a) h' = i :=
      htwo j (ρ a) _ _ (hother _ h').1 (hother (i, a) h).1.symm (hother _ h').2 hsub
    have hρ : perm (j, ρ a) h' = ρ⁻¹ := perm_eq_of_match hV (j := i)
      (fun b hb => by rw [← hperm (j, ρ a) h' b hb, hi]) hinv
    rw [show pairing (j, ρ a) = some ((other _ h', perm _ h' (ρ a)), perm _ h') from dif_pos h', hi,
      hρ]
    simp
  · obtain ⟨h, rfl, rfl⟩ := hpair f g σ e
    exact fun e => (hother f h).1 (congrArg Prod.fst e)
  · obtain ⟨h, rfl, rfl⟩ := hpair f g σ e
    rfl
  · intro i a j b σ e
    obtain ⟨h, hg, rfl⟩ := hpair _ _ _ e
    obtain ⟨rfl, -⟩ := Prod.mk.inj hg
    exact ⟨(hother _ h).1, hperm _ h⟩
  · intro i a e j hj hsub
    have h : P (i, a) := ⟨j, hj, hsub⟩
    have := (show pairing (i, a) = some _ from dif_pos h).symm.trans e
    cases this

namespace IsGluingOf

variable {G : PartialGluing m} (hG : IsGluingOf V G)

include hG in
/-- The labels of a glued face are labels of the tetrahedron across it. -/
theorem triangleSet_subset_of_pairing {i j : Fin m} {a b : Fin 4} {σ : Equiv.Perm (Fin 4)}
    (h : G.pairing (i, a) = some ((j, b), σ)) : triangleSet V i a ⊆ tetraSet V j := fun v hv => by
  obtain ⟨c, hc, rfl⟩ := (mem_triangleSet V).1 hv
  exact (mem_tetraSet V).2 ⟨_, (hG.glued i a j b σ h).2 c hc⟩

include hG in
/-- If no triangle is in more than two tetrahedra, a face is glued to the other tetrahedron with its
labels. -/
theorem exists_pairing_eq
    (htwo : ∀ i a j k, j ≠ i → k ≠ i → triangleSet V i a ⊆ tetraSet V j →
      triangleSet V i a ⊆ tetraSet V k → j = k)
    {i j : Fin m} {a : Fin 4} (hj : j ≠ i) (h : triangleSet V i a ⊆ tetraSet V j) :
    ∃ b σ, G.pairing (i, a) = some ((j, b), σ) := by
  rcases e : G.pairing (i, a) with _ | ⟨⟨k, b⟩, σ⟩
  · exact absurd h (hG.free i a e j hj)
  · obtain rfl := htwo i a k j (hG.glued i a k b σ e).1 hj (hG.triangleSet_subset_of_pairing e) h
    exact ⟨b, σ, rfl⟩

include hG in
/-- Glued points have the same weights on the labels. -/
theorem toRealisation_eq_of_glued {p q : Σ _ : Fin m, stdSimplex ℝ (Fin 4)} (h : G.Glued p q) :
    toRealisation V p = toRealisation V q := by
  obtain ⟨i, x⟩ := p
  obtain ⟨j, y⟩ := q
  obtain ⟨a, ⟨k, b⟩, σ, hpair, hxa, hk, hxy⟩ := h
  obtain rfl : k = j := hk
  funext v
  rw [toRealisation_apply, toRealisation_apply,
    ← Equiv.sum_comp σ fun d => if V k d = v then (y : Fin 4 → ℝ) d else 0]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [hxy]
  rcases eq_or_ne c a with rfl | hc
  · have hxa' : (x : Fin 4 → ℝ) c = 0 := hxa
    simp [hxa']
  · rw [(hG.glued i a k b σ hpair).2 c hc]

include hV hG in
/-- One step across a triangle that contains all labels of a point keeps the point. -/
theorem exists_glued_step
    (htwo : ∀ i a j k, j ≠ i → k ≠ i → triangleSet V i a ⊆ tetraSet V j →
      triangleSet V i a ⊆ tetraSet V k → j = k)
    {i j : Fin m} {x : stdSimplex ℝ (Fin 4)} {s : Finset (Fin N)}
    (hsupp : ∀ v, toRealisation V ⟨i, x⟩ v ≠ 0 → v ∈ s)
    (hsj : s ⊆ tetraSet V j) (hc : (tetraSet V i ∩ tetraSet V j).card = 3) :
    ∃ y, Quot.mk G.Glued ⟨i, x⟩ = Quot.mk G.Glued ⟨j, y⟩ := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (tetraSet V i \ tetraSet V j).card = 1 by
    rw [Finset.card_sdiff, Finset.inter_comm, hc, card_tetraSet hV])
  obtain ⟨hvi, hvj⟩ := Finset.mem_sdiff.1 (hv ▸ Finset.mem_singleton_self v)
  obtain ⟨a, rfl⟩ := (mem_tetraSet V).1 hvi
  have hij : j ≠ i := fun e => hvj (e ▸ hvi)
  have hsub : triangleSet V i a ⊆ tetraSet V j := fun w hw => by
    by_contra hwj
    obtain ⟨b, hb, rfl⟩ := (mem_triangleSet V).1 hw
    exact hb (hV i (Finset.mem_singleton.1 (hv ▸ Finset.mem_sdiff.2
      ⟨triangleSet_subset i a hw, hwj⟩)))
  obtain ⟨b, σ, hpair⟩ := hG.exists_pairing_eq htwo hij hsub
  have hxa : (x : Fin 4 → ℝ) a = 0 := by
    by_contra hne
    exact hvj (hsj (hsupp _ (by rwa [toRealisation_apply_vertex hV])))
  refine ⟨stdSimplex.map σ x, Quot.sound ⟨a, (j, b), σ, hpair, hxa, rfl, fun c => ?_⟩⟩
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    show Finset.univ.filter (fun b => σ b = σ c) = {c} by ext b; simp]
  simp

include hV hG in
/-- **The space of the gluing is the union of the closed simplices**, if the tetrahedra at each
simplex are joined through triangles at it. -/
theorem exists_homeomorph
    (htwo : ∀ i a j k, j ≠ i → k ≠ i → triangleSet V i a ⊆ tetraSet V j →
      triangleSet V i a ⊆ tetraSet V k → j = k)
    (hconn : ∀ i j (s : Finset (Fin N)), s.Nonempty → s ⊆ tetraSet V i → s ⊆ tetraSet V j →
      Relation.ReflTransGen (fun k l => (s ⊆ tetraSet V k ∧ s ⊆ tetraSet V l) ∧
        (tetraSet V k ∩ tetraSet V l).card = 3) i j) :
    ∃ e : G.space ≃ₜ
        (⋃ i, AbstractSimplicialComplex.closedFace (tetraSet V i) : Set (Fin N → ℝ)),
      ∀ p, (e (Quot.mk G.Glued p) : Fin N → ℝ) = toRealisation V p := by
  classical
  let φ : G.space → (⋃ i, AbstractSimplicialComplex.closedFace (tetraSet V i) : Set (Fin N → ℝ)) :=
    Quot.lift (fun p => ⟨toRealisation V p, mem_iUnion.2 ⟨p.1, toRealisation_mem p⟩⟩)
      fun p q h => Subtype.ext (hG.toRealisation_eq_of_glued h)
  have hφc : Continuous φ := by
    refine continuous_quot_lift _ (Continuous.subtype_mk (continuous_sigma fun i => ?_) _)
    exact continuous_subtype_val.comp (stdSimplex.continuous_map (V i))
  have hinj : Function.Injective φ := by
    intro P Q h
    induction P using Quot.ind with
    | mk p =>
    induction Q using Quot.ind with
    | mk q =>
    obtain ⟨i, x⟩ := p
    obtain ⟨j, y⟩ := q
    let ψ : G.space → Fin N → ℝ := fun P => φ P
    have h : toRealisation V ⟨i, x⟩ = toRealisation V ⟨j, y⟩ := congrArg
      (fun P : (⋃ i, AbstractSimplicialComplex.closedFace (tetraSet V i) : Set (Fin N → ℝ)) => P.1)
      h
    set s : Finset (Fin N) := Finset.univ.filter fun v => toRealisation V ⟨i, x⟩ v ≠ 0
    have hs : ∀ k z, toRealisation V ⟨k, z⟩ = toRealisation V ⟨i, x⟩ → s ⊆ tetraSet V k := by
      intro k z hz v hv
      by_contra hvk
      exact (Finset.mem_filter.1 hv).2 (hz ▸ (toRealisation_mem ⟨k, z⟩).2 v hvk)
    have hne : s.Nonempty := by
      rw [Finset.filter_nonempty_iff]
      by_contra hall
      push Not at hall
      have := (toRealisation_mem (V := V) ⟨i, x⟩).1.2
      simp [Finset.sum_eq_zero fun v hv => hall v hv] at this
    suffices H : ∀ k, Relation.ReflTransGen (fun k l =>
        (s ⊆ tetraSet V k ∧ s ⊆ tetraSet V l) ∧ (tetraSet V k ∩ tetraSet V l).card = 3) i k →
        ∃ z, Quot.mk G.Glued ⟨i, x⟩ = Quot.mk G.Glued ⟨k, z⟩ by
      obtain ⟨z, hz⟩ := H j (hconn i j s hne (hs _ x rfl) (hs _ y h.symm))
      rw [hz]
      have e' : toRealisation V ⟨j, z⟩ = toRealisation V ⟨j, y⟩ := (congrArg ψ hz).symm.trans h
      suffices z = y by rw [this]
      ext b
      simpa only [toRealisation_apply_vertex hV] using congrFun e' (V j b)
    intro k hk
    induction hk with
    | refl => exact ⟨x, rfl⟩
    | @tail k l _ hstep ih =>
      obtain ⟨z, hz⟩ := ih
      have hzx : toRealisation V ⟨k, z⟩ = toRealisation V ⟨i, x⟩ := (congrArg ψ hz).symm
      obtain ⟨w, hw⟩ := hG.exists_glued_step hV htwo (x := z) (s := s)
        (fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ v, hzx ▸ hv⟩) hstep.1.2 hstep.2
      exact ⟨w, hz.trans hw⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨w, hw⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    obtain ⟨x, hx⟩ := exists_toRealisation_eq hV hi
    exact ⟨Quot.mk _ ⟨i, x⟩, Subtype.ext hx⟩
  have : CompactSpace G.space := inferInstanceAs (CompactSpace (Quot G.Glued))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hinj, hsurj⟩) hφc,
    fun _ => rfl⟩

end IsGluingOf

end Labels

section Manifold

open Canon (IsTopologicalManifoldWithBoundary)

variable {M : Type*} [TopologicalSpace M] (T : Canon.Triangulation M)

/-- The tetrahedra of a triangulation, numbered. -/
def tetEquiv : Fin T.numTetrahedra ≃
    {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} :=
  (T.simplicesOfDim 3).equivFin.symm.trans (Equiv.subtypeEquivRight fun s => by
    classical
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ s)))

/-- The vertices of a numbered tetrahedron, in increasing order. -/
def corner (t : Fin T.numTetrahedra) : Fin 4 → Fin T.numVertices :=
  (tetEquiv T t).1.orderEmbOfFin (tetEquiv T t).2.2

/-- The vertices of a tetrahedron are different. -/
theorem corner_injective (t : Fin T.numTetrahedra) : Function.Injective (corner T t) :=
  ((tetEquiv T t).1.orderEmbOfFin (tetEquiv T t).2.2).injective

/-- The vertices of a numbered tetrahedron, as a set. -/
theorem tetraSet_corner (t : Fin T.numTetrahedra) : tetraSet (corner T) t = (tetEquiv T t).1 :=
  Finset.coe_injective (by simp [tetraSet, corner])

/-- A numbered tetrahedron is one. -/
theorem tetraSet_mem_tets (t : Fin T.numTetrahedra) :
    tetraSet (corner T) t ∈ T.tetraComplex.tets := by
  rw [tetraSet_corner]
  exact T.mem_tets.2 (tetEquiv T t).2

/-- Every tetrahedron is numbered. -/
theorem exists_tetraSet_eq {s : Finset (Fin T.numVertices)} (hs : s ∈ T.tetraComplex.tets) :
    ∃ t, tetraSet (corner T) t = s :=
  ⟨(tetEquiv T).symm ⟨s, T.mem_tets.1 hs⟩, by rw [tetraSet_corner, Equiv.apply_symm_apply]⟩

/-- Different numbers belong to different tetrahedra. -/
theorem tetraSet_injective : Function.Injective (tetraSet (corner T)) := fun i j h => by
  rw [tetraSet_corner, tetraSet_corner] at h
  exact (tetEquiv T).injective (Subtype.ext h)

variable {T}

/-- In a manifold no triangle is in more than two tetrahedra. -/
theorem eq_of_triangleSet_subset (hM : IsTopologicalManifoldWithBoundary 3 M)
    (i : Fin T.numTetrahedra) (a : Fin 4) (j k : Fin T.numTetrahedra) (hj : j ≠ i) (hk : k ≠ i)
    (hFj : triangleSet (corner T) i a ⊆ tetraSet (corner T) j)
    (hFk : triangleSet (corner T) i a ⊆ tetraSet (corner T) k) : j = k := by
  classical
  by_contra hjk
  have hF := triangleSet_subset (V := corner T) i a
  have hle := (T.isPseudoManifold_tetraComplex hM).card_tetsAt_le (triangleSet (corner T) i a)
    ((Canon.TetraComplex.mem_triangles _).2 ⟨_, tetraSet_mem_tets T i, hF,
      card_triangleSet (corner_injective T) i a⟩)
  have hsub : ({i, j, k} : Finset (Fin T.numTetrahedra)).image (tetraSet (corner T)) ⊆
      T.tetraComplex.tetsAt (triangleSet (corner T) i a) := by
    intro s hs
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hs
    refine Finset.mem_filter.2 ⟨tetraSet_mem_tets T l, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    exacts [hF, hFj, hFk]
  have h3 := (Finset.card_le_card hsub).trans hle
  rw [Finset.card_image_of_injective _ (tetraSet_injective T), Finset.card_insert_of_notMem (by
    simp [hj.symm, hk.symm]), Finset.card_pair hjk] at h3
  omega

/-- In a manifold the tetrahedra at a simplex are joined through triangles at it. -/
theorem reflTransGen_tetraSet (hM : IsTopologicalManifoldWithBoundary 3 M)
    (i j : Fin T.numTetrahedra) (s : Finset (Fin T.numVertices)) (hs : s.Nonempty)
    (hi : s ⊆ tetraSet (corner T) i) (hj : s ⊆ tetraSet (corner T) j) :
    Relation.ReflTransGen (fun k l =>
      (s ⊆ tetraSet (corner T) k ∧ s ⊆ tetraSet (corner T) l) ∧
        (tetraSet (corner T) k ∩ tetraSet (corner T) l).card = 3) i j := by
  classical
  -- a walk through tetrahedra is a walk through their numbers
  have lift : ∀ (e : Finset (Fin T.numVertices)), e = s → ∀ g, Relation.ReflTransGen
      (Canon.Bistellar.StarAdj T.tetraComplex.tets e) (tetraSet (corner T) i) g →
      ∀ k, tetraSet (corner T) k = g → Relation.ReflTransGen (fun k l =>
        (s ⊆ tetraSet (corner T) k ∧ s ⊆ tetraSet (corner T) l) ∧
          (tetraSet (corner T) k ∩ tetraSet (corner T) l).card = 3) i k := by
    rintro e rfl g hg
    induction hg with
    | refl => exact fun k hk => by rw [tetraSet_injective T hk]
    | @tail f g _ hfg ih =>
      rintro k rfl
      obtain ⟨l, rfl⟩ := exists_tetraSet_eq T hfg.1
      exact (ih l rfl).tail ⟨⟨hfg.2.2.1, hfg.2.2.2.1⟩, hfg.2.2.2.2⟩
  rcases eq_or_ne i j with rfl | hij
  · exact .refl
  have hcard : (tetraSet (corner T) i ∩ tetraSet (corner T) j).card ≤ 3 := by
    by_contra hlt
    have h4 := card_tetraSet (corner_injective T)
    have h₁ : tetraSet (corner T) i ∩ tetraSet (corner T) j = tetraSet (corner T) i :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h4]; omega)
    have h₂ : tetraSet (corner T) i ∩ tetraSet (corner T) j = tetraSet (corner T) j :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h4]; omega)
    exact hij (tetraSet_injective T (h₁.symm.trans h₂))
  have hsc := Finset.card_le_card (Finset.subset_inter hi hj)
  have hpos := Finset.card_pos.2 hs
  obtain h1 | h2 | h3 : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
    exact lift {v} rfl _ (T.reflTransGen_starAdj_vertex hM (tetraSet_mem_tets T i)
      (tetraSet_mem_tets T j) (Finset.singleton_subset_iff.1 hi)
      (Finset.singleton_subset_iff.1 hj)) j rfl
  · exact lift s rfl _ (T.reflTransGen_starAdj hM h2 (tetraSet_mem_tets T i)
      (tetraSet_mem_tets T j) hi hj) j rfl
  · exact .single ⟨⟨hi, hj⟩, le_antisymm hcard (h3 ▸ hsc)⟩

variable (T) in
/-- **The gluing of a triangulated 3-manifold**: the numbered tetrahedra, with their vertices in
increasing order, are glued along the triangles that two of them have in common. -/
def gluing (hM : IsTopologicalManifoldWithBoundary 3 M) : PartialGluing T.numTetrahedra :=
  (exists_isGluingOf (corner_injective T) (eq_of_triangleSet_subset hM)).choose

/-- Glued faces have the same vertices, and free faces are in one tetrahedron. -/
theorem isGluingOf_gluing (hM : IsTopologicalManifoldWithBoundary 3 M) :
    IsGluingOf (corner T) (gluing T hM) :=
  (exists_isGluingOf (corner_injective T) (eq_of_triangleSet_subset hM)).choose_spec

/-- The tetrahedra of a triangulated manifold fill the realisation. -/
theorem iUnion_closedFace (hM : IsTopologicalManifoldWithBoundary 3 M) :
    (⋃ i, AbstractSimplicialComplex.closedFace (tetraSet (corner T) i)) =
      Canon.geometricRealization T.complex := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion₂.2 ⟨_, (T.mem_tets.1 (tetraSet_mem_tets T i)).1, hi⟩
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    obtain ⟨t, ht, hst⟩ := Canon.Triangulation.exists_tet_superset
      (T.isPLManifoldSet_geometricComplex hM) hs
    obtain ⟨i, rfl⟩ := exists_tetraSet_eq T ht
    exact mem_iUnion.2 ⟨i, hxs.1, fun v hv => hxs.2 v fun h => hv (hst h)⟩

variable (T) in
/-- **The space of the gluing of a triangulated 3-manifold is the manifold.** -/
def homeo (hM : IsTopologicalManifoldWithBoundary 3 M) : (gluing T hM).space ≃ₜ M :=
  ((isGluingOf_gluing hM).exists_homeomorph (corner_injective T) (eq_of_triangleSet_subset hM)
    (reflTransGen_tetraSet hM)).choose.trans
      ((Homeomorph.setCongr (iUnion_closedFace hM)).trans T.homeo)

/-- The points of a tetrahedron of the gluing are those of the tetrahedron of the triangulation with
the same weights on the vertices. -/
theorem homeo_mk (hM : IsTopologicalManifoldWithBoundary 3 M) (t : Fin T.numTetrahedra)
    (x : stdSimplex ℝ (Fin 4)) :
    ∃ h : toRealisation (corner T) ⟨t, x⟩ ∈ Canon.geometricRealization T.complex,
      homeo T hM (Quot.mk _ ⟨t, x⟩) = T.homeo ⟨_, h⟩ := by
  have h := ((isGluingOf_gluing hM).exists_homeomorph (corner_injective T)
    (eq_of_triangleSet_subset hM) (reflTransGen_tetraSet hM)).choose_spec ⟨t, x⟩
  have hmem : toRealisation (corner T) ⟨t, x⟩ ∈ Canon.geometricRealization T.complex :=
    iUnion_closedFace hM ▸ mem_iUnion.2 ⟨t, toRealisation_mem ⟨t, x⟩⟩
  exact ⟨hmem, congrArg T.homeo (Subtype.ext h)⟩

end Manifold

end Published3.Links.TriangulationGluing
