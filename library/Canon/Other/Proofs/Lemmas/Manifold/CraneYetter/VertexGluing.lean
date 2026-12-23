import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.VertexSide

/-!
# The level set and one sphere, joined by balls

A ball in the level set away from the meetings of the chambers lies in one chamber, so it is a
ball in the sphere of that vertex. Hence a space glued from the level set less such balls and one
further sphere less as many balls is glued from one sphere for each vertex and the further one,
along a pair of balls for each edge and for each of the balls in the level set. If every vertex
spans a simplex with the vertex of the chamber of some ball, the pairs connect all the spheres.

## Main definitions

* `Canon.CraneYetter.soleChamber`: the points of the level set lying in one chamber only.

## Main results

* `Canon.CraneYetter.isOpen_soleChamber`, `EdgeBalls.dense_soleChamber`;
* `Canon.CraneYetter.EdgeBalls.exists_pulledDisc`: a disc away from the meetings is a disc in the
  sphere of one vertex;
* `Canon.CraneYetter.EdgeBalls.exists_gluing`: the spheres of the vertices and the further one.
-/

open Set Metric Function Topology

noncomputable section

namespace Canon.CraneYetter

open PLSmoothing

private abbrev E := EuclideanSpace ℝ (Fin 3)

section Sole

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (K : AbstractSimplicialComplex V)
  (c : ℝ)

/-- The points of the level set lying in one chamber only. -/
def soleChamber : Set (levelSet K c) :=
  {y | ∀ v w, y.1 ∈ chamber c K v → y.1 ∈ chamber c K w → v = w}

variable {K c}

theorem isClosed_chamber (v : V) : IsClosed (chamber c K v) := by
  have hK : IsClosed (geometricRealization K) :=
    (toFinite _).isClosed_biUnion fun f _ ↦ isClosed_closedSimplex f
  have h : IsClosed {x : V → ℝ | (∀ u, x u ≤ x v) ∧ x v + spread (update x v 0) = c} := by
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun u ↦ isClosed_le (continuous_apply u) (continuous_apply v)).inter
      (isClosed_eq ((continuous_apply v).add
        (continuous_spread.comp (continuous_id.update v continuous_const))) continuous_const)
  exact hK.inter h

theorem isOpen_soleChamber : IsOpen (soleChamber K c) := by
  have h : (soleChamber K c)ᶜ = ⋃ (p : V × V) (_ : p.1 ≠ p.2),
      Subtype.val ⁻¹' (chamber c K p.1 ∩ chamber c K p.2) := by
    ext y
    simp [soleChamber, and_comm]
  rw [← isClosed_compl_iff, h]
  exact isClosed_iUnion_of_finite fun p ↦ isClosed_iUnion_of_finite fun _ ↦
    ((isClosed_chamber _).inter (isClosed_chamber _)).preimage continuous_subtype_val

end Sole

variable {V : Type} [DecidableEq V] [Fintype V] {W : OrientedCombinatorialFourManifold V} {c : ℝ}

namespace EdgeBalls

variable (D : EdgeBalls W c)

/-- The sphere of a vertex without the closed balls. -/
private def off (v : V) : Set SphereThree :=
  {q | ∀ e b, piece e b = v → q ∉ D.disc e b '' closedBall 0 1}

private theorem off_subset (v : V) : D.off v ⊆ D.exterior v :=
  fun _ hq e b he h ↦ hq e b he (image_mono ball_subset_closedBall h)

private theorem isOpen_off (v : V) : IsOpen (D.off v) := by
  have h : (D.off v)ᶜ = ⋃ (e) (b) (_ : piece e b = v), D.disc e b '' closedBall 0 1 := by
    ext q
    simp only [mem_compl_iff, off, mem_ofPred_eq, not_forall, not_not, mem_iUnion]
  rw [← isClosed_compl_iff, h]
  exact isClosed_iUnion_of_finite fun e ↦ isClosed_iUnion_of_finite fun b ↦
    isClosed_iUnion_of_finite fun _ ↦ ((isCompact_closedBall (0 : E) 1).image
      (D.isOpenEmbedding_disc e b).continuous).isClosed

private theorem isCompact_exterior (v : V) : IsCompact (D.exterior v) := by
  have h : (D.exterior v)ᶜ = ⋃ (e) (b) (_ : piece e b = v), D.disc e b '' ball 0 1 := by
    ext q
    simp only [mem_compl_iff, exterior, mem_ofPred_eq, not_forall, not_not, mem_iUnion]
  exact (isOpen_compl_iff.1 <| h ▸ isOpen_iUnion fun e ↦ isOpen_iUnion fun b ↦ isOpen_iUnion
    fun _ ↦ (D.isOpenEmbedding_disc e b).isOpenMap _ isOpen_ball).isCompact

variable (h0 : 0 < c)
include h0

/-- Two points of the balls at one vertex which coincide have one edge, end and parameter. -/
private theorem eq_of_disc_eq {e e' : W.Simplex 1} {b b' : Bool} {z z' : E}
    (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1) (hv : piece e b = piece e' b')
    (h : D.disc e b z = D.disc e' b' z') : e = e' ∧ b = b' ∧ z = z' := by
  have hp : (e, b) = (e', b') := by
    by_contra hne
    exact disjoint_left.1 (D.disjoint_disc h0 hne)
      ⟨_, mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz), rfl⟩
      ⟨_, mem_image_of_mem _ (mem_closedBall_zero_iff.2 hz'),
        Sigma.ext hv.symm (heq_of_eq h.symm)⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  exact ⟨rfl, rfl, (D.isOpenEmbedding_disc e b).injective h⟩

/-- A point of a boundary sphere is outside the open balls. -/
private theorem disc_mem_exterior (e : W.Simplex 1) (b : Bool) {z : E}
    (hz : z ∈ sphere (0 : E) 1) : D.disc e b z ∈ D.exterior (piece e b) := by
  rintro e' b' he ⟨z', hz', h⟩
  rw [mem_sphere_zero_iff_norm] at hz
  rw [mem_ball_zero_iff] at hz'
  obtain ⟨-, -, rfl⟩ := D.eq_of_disc_eq h0 hz'.le hz.le he h
  exact hz'.ne hz

/-- Beside each point outside the open balls is one outside the closed ones. -/
private theorem exterior_subset_closure_off (v : V) : D.exterior v ⊆ closure (D.off v) := by
  intro q hq
  by_cases hoff : q ∈ D.off v
  · exact subset_closure hoff
  obtain ⟨e, b, rfl, z, hz, rfl⟩ : ∃ e b, piece e b = v ∧ q ∈ D.disc e b '' closedBall 0 1 := by
    simpa only [off, mem_ofPred_eq, not_forall, not_not, exists_prop] using hoff
  rw [mem_closedBall_zero_iff] at hz
  have hz1 : ‖z‖ = 1 := hz.antisymm (not_lt.1 fun h ↦
    hq e b rfl ⟨z, mem_ball_zero_iff.2 h, rfl⟩)
  set others : Set SphereThree :=
    ⋃ (p : W.Simplex 1 × Bool) (_ : piece p.1 p.2 = piece e b) (_ : p ≠ (e, b)),
      D.disc p.1 p.2 '' closedBall 0 1
  have hoth : IsClosed others := isClosed_iUnion_of_finite fun p ↦ isClosed_iUnion_of_finite
    fun _ ↦ isClosed_iUnion_of_finite fun _ ↦ ((isCompact_closedBall (0 : E) 1).image
      (D.isOpenEmbedding_disc p.1 p.2).continuous).isClosed
  have hcont : Continuous fun t : ℝ ↦ D.disc e b ((1 + t) • z) :=
    (D.isOpenEmbedding_disc e b).continuous.comp (by fun_prop)
  have hat : D.disc e b ((1 + (0 : ℝ)) • z) ∉ others := by
    simp only [others, mem_iUnion, not_exists, add_zero, one_smul]
    rintro ⟨e', b'⟩ hv hne ⟨z', hz', h⟩
    obtain ⟨rfl, rfl, -⟩ := D.eq_of_disc_eq h0 (mem_closedBall_zero_iff.1 hz') hz hv h
    exact hne rfl
  refine mem_closure_of_tendsto ((hcont.tendsto' (0 : ℝ) _
    (by rw [add_zero, one_smul])).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((hoth.isOpen_compl.preimage hcont).mem_nhds hat), self_mem_nhdsWithin] with t ht ht0
  rintro e' b' hv ⟨z', hz', h⟩
  by_cases hne : (e', b') = (e, b)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
    have := congrArg norm ((D.isOpenEmbedding_disc e' b').injective h)
    rw [norm_smul, Real.norm_of_nonneg (by linarith [mem_Ioi.1 ht0] : (0 : ℝ) ≤ 1 + t), hz1]
      at this
    linarith [mem_closedBall_zero_iff.1 hz', mem_Ioi.1 ht0]
  · exact ht (mem_iUnion.2 ⟨(e', b'), mem_iUnion.2 ⟨hv, mem_iUnion.2 ⟨hne, z', hz', h⟩⟩⟩)

variable (h1 : c < 1) (hV : 3 ≤ Fintype.card V)
include h1 hV

private theorem chamberMap_mem_levelSet [Nonempty V] {v : V} {q : SphereThree}
    (hq : q ∈ D.exterior v) : D.chamberMap v q ∈ levelSet W.toAbstractSimplicialComplex c :=
  ((mem_chamber_iff hV).1 ((D.bijOn_chamberMap h0 h1 v).mapsTo hq)).1

omit hV in
/-- A point outside the closed balls goes into one chamber only. -/
private theorem eq_of_mem_off [Nonempty V] {v w : V} {q : SphereThree} (hq : q ∈ D.off v)
    (hw : D.chamberMap v q ∈ chamber c W.toAbstractSimplicialComplex w) : v = w := by
  obtain ⟨q', hq', he⟩ := (D.bijOn_chamberMap h0 h1 w).surjOn hw
  rcases (D.chamberMap_eq_iff h0 h1 (D.off_subset v hq) hq').1 he.symm with
    ⟨h, -⟩ | ⟨e, b, z, hz, hv, -, hqz, -⟩
  · exact h
  · exact absurd ⟨z, sphere_subset_closedBall hz, hqz.symm⟩ (hq e b hv)

omit hV in
/-- A point outside the open balls going into one chamber only is outside the closed ones. -/
private theorem mem_off [Nonempty V] {v : V} {q : SphereThree} (hq : q ∈ D.exterior v)
    (h : ∀ w, D.chamberMap v q ∈ chamber c W.toAbstractSimplicialComplex w → v = w) :
    q ∈ D.off v := by
  rintro e b rfl ⟨z, hz, rfl⟩
  have hz1 : z ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.2
    ((mem_closedBall_zero_iff.1 hz).antisymm (not_lt.1 fun h ↦
      hq e b rfl ⟨z, mem_ball_zero_iff.2 h, rfl⟩))
  have hq' := D.disc_mem_exterior h0 e (!b) hz1
  exact piece_ne e b (h _ ((D.chamberMap_eq_iff h0 h1 hq hq').2
    (Or.inr ⟨e, b, z, hz1, rfl, rfl, rfl, rfl⟩) ▸ (D.bijOn_chamberMap h0 h1 _).mapsTo hq'))

/-- The points in one chamber only are dense in the level set. -/
theorem dense_soleChamber [Nonempty V] :
    Dense (soleChamber W.toAbstractSimplicialComplex c) := by
  obtain ⟨D⟩ := nonempty_edgeBalls (W := W) h0 h1
  intro y
  obtain ⟨v, q, hq, hy⟩ := mem_iUnion.1 ((D.iUnion_image_chamberMap h0 h1 hV).symm.subset y.2)
  rw [closure_subtype, ← hy]
  refine closure_mono ?_ (((D.continuousOn_chamberMap h0 h1 v).continuousWithinAt hq
    |>.mono (D.off_subset v)).mem_closure_image (D.exterior_subset_closure_off h0 v hq))
  rintro _ ⟨q', hq', rfl⟩
  exact ⟨⟨_, D.chamberMap_mem_levelSet h0 h1 hV (D.off_subset v hq')⟩, fun u w hu hw ↦
    (D.eq_of_mem_off h0 h1 hq' hu).symm.trans (D.eq_of_mem_off h0 h1 hq' hw), rfl⟩

/-- A disc in the level set away from the meetings of the chambers is a disc in the sphere of one
vertex, away from the balls of the edges. -/
theorem exists_pulledDisc [Nonempty V] {g : E → levelSet W.toAbstractSimplicialComplex c}
    (hg : IsOpenEmbedding g) (hG : range g ⊆ soleChamber W.toAbstractSimplicialComplex c) :
    ∃ (v : V) (h : E → SphereThree), IsOpenEmbedding h ∧
      (∀ z e b, piece e b = v → h z ∉ D.disc e b '' closedBall 0 1) ∧
      (∀ z, h z ∈ D.exterior v) ∧ ∀ z, D.chamberMap v (h z) = (g z).1 := by
  obtain ⟨v, hv⟩ : ∃ v, (g 0).1 ∈ chamber c W.toAbstractSimplicialComplex v :=
    mem_iUnion.1 ((iUnion_chamber_eq_levelSet hV).symm.subset (g 0).2)
  have hall : ∀ z, (g z).1 ∈ chamber c W.toAbstractSimplicialComplex v := by
    have hval : Continuous fun z ↦ (g z).1 := continuous_subtype_val.comp hg.continuous
    have hcl : IsClosed ((fun z ↦ (g z).1) ⁻¹' chamber c W.toAbstractSimplicialComplex v) :=
      (isClosed_chamber v).preimage hval
    have hop : IsClosed ((fun z ↦ (g z).1) ⁻¹' chamber c W.toAbstractSimplicialComplex v)ᶜ := by
      have : ((fun z ↦ (g z).1) ⁻¹' chamber c W.toAbstractSimplicialComplex v)ᶜ =
          ⋃ (w) (_ : w ≠ v), (fun z ↦ (g z).1) ⁻¹' chamber c W.toAbstractSimplicialComplex w := by
        ext z
        simp only [mem_compl_iff, mem_preimage, mem_iUnion, exists_prop]
        refine ⟨fun hz ↦ ?_, fun ⟨w, hw, hz⟩ h ↦ hw (hG (mem_range_self z) w v hz h)⟩
        obtain ⟨w, hw⟩ := mem_iUnion.1 ((iUnion_chamber_eq_levelSet hV).symm.subset (g z).2)
        exact ⟨w, fun e ↦ hz (e ▸ hw), hw⟩
      rw [this]
      exact isClosed_iUnion_of_finite fun w ↦ isClosed_iUnion_of_finite fun _ ↦
        (isClosed_chamber w).preimage hval
    have huniv := (IsClopen.eq_univ ⟨hcl, isClosed_compl_iff.1 hop⟩ ⟨0, hv⟩)
    exact fun z ↦ huniv.symm.subset (mem_univ z)
  choose h hh he using fun z ↦ (D.bijOn_chamberMap h0 h1 v).surjOn (hall z)
  have hoff : ∀ z, h z ∈ D.off v := fun z ↦ D.mem_off h0 h1 (hh z) fun w hw ↦
    hG (mem_range_self z) v w (hall z) (he z ▸ hw)
  have hinj : Injective h := fun a b hab ↦
    hg.injective (Subtype.ext (by rw [← he a, hab, he b]))
  refine ⟨v, h, IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ hinj ?_,
    fun z e b hb ↦ hoff z e b hb, hh, he⟩
  · refine continuous_iff_isClosed.2 fun F hF ↦ ?_
    have hc : IsClosed (D.chamberMap v '' (D.exterior v ∩ F)) :=
      (((D.isCompact_exterior v).inter_right hF).image_of_continuousOn
        ((D.continuousOn_chamberMap h0 h1 v).mono inter_subset_left)).isClosed
    convert hc.preimage (continuous_subtype_val.comp hg.continuous) using 1
    ext z
    simp only [mem_preimage, comp_apply]
    refine ⟨fun hz ↦ ⟨h z, ⟨hh z, hz⟩, he z⟩, fun ⟨q, ⟨hq, hqF⟩, hqe⟩ ↦ ?_⟩
    rwa [(D.bijOn_chamberMap h0 h1 v).injOn (hh z) hq ((he z).trans hqe.symm)]
  · intro U hU
    obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 (hg.isOpenMap U hU)
    have himage : h '' U = D.off v ∩ D.chamberMap v ⁻¹' O := by
      refine Subset.antisymm ?_ fun q hq ↦ ?_
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨hoff z, ?_⟩
        rw [mem_preimage, he z]
        exact hOU.symm.subset (mem_image_of_mem g hz)
      · obtain ⟨z, hz, hzq⟩ := hOU.subset
          (show (⟨_, D.chamberMap_mem_levelSet h0 h1 hV (D.off_subset v hq.1)⟩ :
            levelSet W.toAbstractSimplicialComplex c) ∈ Subtype.val ⁻¹' O from hq.2)
        exact ⟨z, hz, (D.bijOn_chamberMap h0 h1 v).injOn (hh z) (D.off_subset v hq.1)
          ((he z).trans (congrArg Subtype.val hzq))⟩
    rw [himage]
    exact ((D.continuousOn_chamberMap h0 h1 v).mono (D.off_subset v)).isOpen_inter_preimage
      (D.isOpen_off v) hO

/-- **The level set joined to a sphere by balls is glued from spheres.** If `fY` and `fO` glue the
level set less balls `disc i`, each in one chamber and carried by a simplex, to a sphere less
balls `star i`, along the boundary spheres with the same parameters, and each vertex is in one of
these simplices, then one sphere for each vertex and one more, with a pair of balls for each edge
and each `i`, are glued to the same space, and the pairs connect the spheres. -/
theorem exists_gluing [Nonempty V] {ι N : Type*} [TopologicalSpace N]
    {disc : ι → E → levelSet W.toAbstractSimplicialComplex c}
    (hdisc : ∀ i, IsOpenEmbedding (disc i))
    (hsole : ∀ i, range (disc i) ⊆ soleChamber W.toAbstractSimplicialComplex c)
    (hdisj : Pairwise fun i i' ↦ Disjoint (disc i '' closedBall 0 1) (disc i' '' closedBall 0 1))
    {star : ι → E → SphereThree} (hstar : ∀ i, IsOpenEmbedding (star i))
    (hstardisj : Pairwise fun i i' ↦
      Disjoint (star i '' closedBall 0 1) (star i' '' closedBall 0 1))
    {fY : levelSet W.toAbstractSimplicialComplex c → N} {fO : SphereThree → N}
    (hfY : ContinuousOn fY (⋃ i, disc i '' ball 0 1)ᶜ)
    (hfO : ContinuousOn fO (⋃ i, star i '' ball 0 1)ᶜ)
    (hsurj : fY '' (⋃ i, disc i '' ball 0 1)ᶜ ∪ fO '' (⋃ i, star i '' ball 0 1)ᶜ = univ)
    (hinjY : InjOn fY (⋃ i, disc i '' ball 0 1)ᶜ)
    (hinjO : InjOn fO (⋃ i, star i '' ball 0 1)ᶜ)
    (hiff : ∀ y ∈ (⋃ i, disc i '' ball 0 1)ᶜ, ∀ q ∈ (⋃ i, star i '' ball 0 1)ᶜ,
      fY y = fO q ↔ ∃ i, ∃ z ∈ sphere (0 : E) 1, y = disc i z ∧ q = star i z)
    {simplex : ι → Finset V} (hface : ∀ i, simplex i ∈ W.faces)
    (hzero : ∀ i z, ∀ v ∉ simplex i, (disc i z).1 v = 0) (hcover : ∀ v, ∃ i, v ∈ simplex i) :
    ∃ (piece' : W.Simplex 1 ⊕ ι → Bool → Option V)
      (disc' : W.Simplex 1 ⊕ ι → Bool → E → SphereThree) (f : Option V → SphereThree → N),
      (∀ s b, IsOpenEmbedding (disc' s b)) ∧
      (∀ p p' : (W.Simplex 1 ⊕ ι) × Bool, p ≠ p' → piece' p.1 p.2 = piece' p'.1 p'.2 →
        Disjoint (disc' p.1 p.2 '' closedBall 0 1) (disc' p'.1 p'.2 '' closedBall 0 1)) ∧
      (∀ a, ContinuousOn (f a) (⋃ (s) (b) (_ : piece' s b = a), disc' s b '' ball 0 1)ᶜ) ∧
      (∀ n, ∃ a, ∃ q ∈ (⋃ (s) (b) (_ : piece' s b = a), disc' s b '' ball 0 1)ᶜ, f a q = n) ∧
      (∀ a, ∀ q ∈ (⋃ (s) (b) (_ : piece' s b = a), disc' s b '' ball 0 1)ᶜ,
        ∀ a', ∀ q' ∈ (⋃ (s) (b) (_ : piece' s b = a'), disc' s b '' ball 0 1)ᶜ,
          f a q = f a' q' ↔ (a = a' ∧ q = q') ∨ ∃ s b, ∃ z ∈ sphere (0 : E) 1,
            piece' s b = a ∧ piece' s (!b) = a' ∧ q = disc' s b z ∧ q' = disc' s (!b) z) ∧
      ∀ a a', Relation.ReflTransGen
        (fun a a' ↦ ∃ s b, piece' s b = a ∧ piece' s (!b) = a') a a' := by
  classical
  obtain ⟨D⟩ := nonempty_edgeBalls (W := W) h0 h1
  choose owner h hh hoff hext he using fun i ↦
    D.exists_pulledDisc h0 h1 hV (hdisc i) (hsole i)
  let piece' : W.Simplex 1 ⊕ ι → Bool → Option V :=
    Sum.elim (fun e b ↦ some (piece e b)) fun i b ↦ cond b (some (owner i)) none
  let disc' : W.Simplex 1 ⊕ ι → Bool → E → SphereThree :=
    Sum.elim D.disc fun i b ↦ cond b (h i) (star i)
  have hmem : ∀ a q, q ∈ (⋃ (s) (b) (_ : piece' s b = a), disc' s b '' ball 0 1)ᶜ ↔
      ∀ s b, piece' s b = a → q ∉ disc' s b '' ball 0 1 := fun a q ↦ by
    simp only [mem_compl_iff, mem_iUnion, not_exists]
  let F : (V → ℝ) → N := fun x ↦
    if hx : x ∈ levelSet W.toAbstractSimplicialComplex c then fY ⟨x, hx⟩ else fO (toSphereThree 0)
  let f : Option V → SphereThree → N := fun a ↦ a.elim fO fun v ↦ F ∘ D.chamberMap v
  let Y := levelSet W.toAbstractSimplicialComplex c
  let B : Set Y := ⋃ i, disc i '' ball 0 1
  have hF : ∀ (x : V → ℝ) (hx : x ∈ Y), F x = fY ⟨x, hx⟩ := fun x hx ↦ dif_pos hx
  -- the point of the level set of a point outside all the open balls at a vertex
  have hsome : ∀ v q, (∀ s b, piece' s b = some v → q ∉ disc' s b '' ball 0 1) →
      q ∈ D.exterior v ∧ ∀ hq : D.chamberMap v q ∈ Y, (⟨_, hq⟩ : Y) ∉ B := by
    intro v q hq
    have hq' : q ∈ D.exterior v := fun e b hb ↦ hq (.inl e) b (congrArg some hb)
    refine ⟨hq', fun hy hB ↦ ?_⟩
    obtain ⟨i, z, hz, hzq⟩ := mem_iUnion.1 hB
    have hv : owner i = v := hsole i (mem_range_self z) _ _
      (he i z ▸ (D.bijOn_chamberMap h0 h1 _).mapsTo (hext i z))
      ((congrArg Subtype.val hzq : (disc i z).1 = _) ▸
        (D.bijOn_chamberMap h0 h1 v).mapsTo hq')
    subst hv
    exact hq (.inr i) true rfl ⟨z, hz, (D.bijOn_chamberMap h0 h1 _).injOn (hext i z) hq'
      ((he i z).trans (congrArg Subtype.val hzq))⟩
  have hnone : ∀ q, (∀ s b, piece' s b = none → q ∉ disc' s b '' ball 0 1) →
      q ∈ (⋃ i, star i '' ball 0 1)ᶜ := fun q hq hmem ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
    exact hq (.inr i) false rfl hi
  have hedge : ∀ v w, ({v, w} : Finset V) ∈ W.faces → Relation.ReflTransGen
      (fun a a' ↦ ∃ s b, piece' s b = a ∧ piece' s (!b) = a') (some v) (some w) := by
    intro v w hvw
    rcases eq_or_ne w v with rfl | hne
    · exact .refl
    obtain ⟨e, b, rfl, rfl⟩ := exists_piece hne hvw
    exact .single ⟨.inl e, b, rfl, rfl⟩
  have htonone : ∀ a, Relation.ReflTransGen
      (fun a a' ↦ ∃ s b, piece' s b = a ∧ piece' s (!b) = a') a none := by
    rintro (_ | v)
    · exact .refl
    obtain ⟨i, hi⟩ := hcover v
    have howner : owner i ∈ simplex i := by
      by_contra hn
      have hc := (D.bijOn_chamberMap h0 h1 (owner i)).mapsTo (hext i 0)
      rw [he] at hc
      exact (pos_lt_one_of_mem_chamber h1 hc).1.ne' (hzero i 0 _ hn)
    exact (hedge v (owner i) ((W.toAbstractSimplicialComplex.isRelLowerSet_faces (hface i)).2
      (Finset.insert_subset hi (Finset.singleton_subset_iff.2 howner))
      (Finset.insert_nonempty _ _))).tail ⟨.inr i, true, rfl, rfl⟩
  refine ⟨piece', disc', f, ?_, ?_, ?_, ?_, ?_, fun a a' ↦ (htonone a).trans ?_⟩
  · rintro (e | i) (_ | _)
    exacts [D.isOpenEmbedding_disc e _, D.isOpenEmbedding_disc e _, hstar i, hh i]
  · rintro ⟨s, b⟩ ⟨s', b'⟩ hne hpp
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hd⟩
    have hp : piece' s' b' = piece' s b := hpp.symm
    change disc' s' b' z' = disc' s b z at hd
    rcases s with e | i <;> rcases s' with e' | i'
    · obtain ⟨rfl, rfl, -⟩ := D.eq_of_disc_eq h0 (mem_closedBall_zero_iff.1 hz')
        (mem_closedBall_zero_iff.1 hz) (Option.some.inj hp) hd
      exact hne rfl
    · cases b'
      · exact absurd hp (Option.some_ne_none _).symm
      · exact hoff i' z' e b (Option.some.inj hp).symm ⟨z, hz, hd.symm⟩
    · cases b
      · exact absurd hp (Option.some_ne_none _)
      · exact hoff i z e' b' (Option.some.inj hp) ⟨z', hz', hd⟩
    · cases b <;> cases b'
      · exact disjoint_left.1 (hstardisj (fun e : i = i' ↦ hne (by rw [e])))
          ⟨z, hz, rfl⟩ ⟨z', hz', hd⟩
      · exact Option.some_ne_none _ hp
      · exact Option.some_ne_none _ hp.symm
      · refine disjoint_left.1 (hdisj (fun e : i = i' ↦ hne (by rw [e]))) ⟨z, hz, rfl⟩ ⟨z', hz', ?_⟩
        have hp' : owner i' = owner i := Option.some.inj hp
        refine Subtype.ext ?_
        rw [← he i' z', ← he i z, hp']
        exact congrArg _ hd
  · rintro (_ | v)
    · exact hfO.mono fun q hq ↦ hnone q ((hmem _ q).1 hq)
    · intro q hq
      obtain ⟨hq', hqB⟩ := hsome v q ((hmem _ q).1 hq)
      have hy := D.chamberMap_mem_levelSet h0 h1 hV hq'
      have hFc : ContinuousWithinAt F (Subtype.val '' Bᶜ) (D.chamberMap v q) := by
        have h₁ := hfY ⟨_, hy⟩ (hqB hy)
        rw [ContinuousWithinAt, ← hF _ hy] at h₁
        rw [ContinuousWithinAt, show D.chamberMap v q = Subtype.val (⟨_, hy⟩ : Y) from rfl,
          ← IsInducing.subtypeVal.map_nhdsWithin_eq, Filter.tendsto_map'_iff]
        exact h₁.congr fun y ↦ (hF y.1 y.2).symm
      exact hFc.comp ((D.continuousOn_chamberMap h0 h1 v q hq').mono fun x hx ↦
        (hsome v x ((hmem _ x).1 hx)).1) fun x hx ↦
          ⟨⟨_, D.chamberMap_mem_levelSet h0 h1 hV (hsome v x ((hmem _ x).1 hx)).1⟩,
            (hsome v x ((hmem _ x).1 hx)).2 _, rfl⟩
  · intro n
    rcases hsurj.symm.subset (mem_univ n) with ⟨y, hy, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨v, q, hq, hqy⟩ :=
        mem_iUnion.1 ((D.iUnion_image_chamberMap h0 h1 hV).symm.subset y.2)
      refine ⟨some v, q, (hmem _ q).2 ?_, ?_⟩
      · rintro (e | i) b hb hmem
        · exact hq e b (Option.some.inj hb) hmem
        · cases b
          · exact (Option.some_ne_none v) hb.symm
          · obtain rfl : owner i = v := Option.some.inj hb
            obtain ⟨z, hz, rfl⟩ := hmem
            refine hy (mem_iUnion.2 ⟨i, z, hz, Subtype.ext ?_⟩)
            rw [← hqy]
            exact (he i z).symm
      · show F (D.chamberMap v q) = fY y
        rw [hqy, hF _ y.2]
    · refine ⟨none, q, (hmem _ q).2 ?_, rfl⟩
      rintro (e | i) b hb hmem
      · exact Option.some_ne_none _ hb
      · cases b
        · exact hq (mem_iUnion.2 ⟨i, hmem⟩)
        · exact Option.some_ne_none _ hb
  · -- equal images
    have cross : ∀ v q q', (∀ s b, piece' s b = some v → q ∉ disc' s b '' ball 0 1) →
        (∀ s b, piece' s b = none → q' ∉ disc' s b '' ball 0 1) →
        (f (some v) q = f none q' ↔ ∃ i, ∃ z ∈ sphere (0 : E) 1,
          owner i = v ∧ q = h i z ∧ q' = star i z) := by
      intro v q q' hq hq'
      obtain ⟨hqe, hqB⟩ := hsome v q hq
      have hy := D.chamberMap_mem_levelSet h0 h1 hV hqe
      show F _ = fO q' ↔ _
      rw [hF _ hy, hiff _ (hqB hy) _ (hnone q' hq')]
      refine exists_congr fun i ↦ exists_congr fun z ↦ and_congr_right fun hz ↦ ⟨?_, ?_⟩
      · rintro ⟨hyz, hq'z⟩
        have hx : D.chamberMap v q = (disc i z).1 := congrArg Subtype.val hyz
        have hv : owner i = v := hsole i (mem_range_self z) _ _
          (he i z ▸ (D.bijOn_chamberMap h0 h1 _).mapsTo (hext i z))
          (hx ▸ (D.bijOn_chamberMap h0 h1 v).mapsTo hqe)
        subst hv
        exact ⟨rfl, (D.bijOn_chamberMap h0 h1 _).injOn hqe (hext i z) (hx.trans (he i z).symm),
          hq'z⟩
      · rintro ⟨rfl, rfl, hq'z⟩
        exact ⟨Subtype.ext (he i z), hq'z⟩
    suffices main : ∀ a a' q q', (∀ s b, piece' s b = a → q ∉ disc' s b '' ball 0 1) →
        (∀ s b, piece' s b = a' → q' ∉ disc' s b '' ball 0 1) →
        (f a q = f a' q' ↔ (a = a' ∧ q = q') ∨ ∃ s b, ∃ z ∈ sphere (0 : E) 1,
          piece' s b = a ∧ piece' s (!b) = a' ∧ q = disc' s b z ∧ q' = disc' s (!b) z) from
      fun a q hq a' q' hq' ↦ main a a' q q' ((hmem a q).1 hq) ((hmem a' q').1 hq')
    rintro (_ | v) (_ | w) q q' hq hq'
    · refine ⟨fun heq ↦ Or.inl ⟨rfl, hinjO (hnone q hq) (hnone q' hq') heq⟩, ?_⟩
      rintro (⟨-, rfl⟩ | ⟨s, b, z, -, hp, hp', -⟩)
      · rfl
      · rcases s with e | i
        · exact absurd hp (Option.some_ne_none _)
        · cases b
          · exact absurd hp' (Option.some_ne_none _)
          · exact absurd hp (Option.some_ne_none _)
    · rw [eq_comm, cross w q' q hq' hq]
      constructor
      · rintro ⟨i, z, hz, rfl, rfl, rfl⟩
        exact Or.inr ⟨.inr i, false, z, hz, rfl, rfl, rfl, rfl⟩
      · rintro (⟨h, -⟩ | ⟨e | i, b, z, hz, hp, hp', hq, hq'⟩)
        · exact absurd h.symm (Option.some_ne_none _)
        · exact absurd hp (Option.some_ne_none _)
        · cases b
          · exact ⟨i, z, hz, Option.some.inj hp', hq', hq⟩
          · exact absurd hp (Option.some_ne_none _)
    · rw [cross v q q' hq hq']
      constructor
      · rintro ⟨i, z, hz, rfl, rfl, rfl⟩
        exact Or.inr ⟨.inr i, true, z, hz, rfl, rfl, rfl, rfl⟩
      · rintro (⟨h, -⟩ | ⟨e | i, b, z, hz, hp, hp', hq, hq'⟩)
        · exact absurd h (Option.some_ne_none _)
        · exact absurd hp' (Option.some_ne_none _)
        · cases b
          · exact absurd hp.symm (Option.some_ne_none _)
          · exact ⟨i, z, hz, Option.some.inj hp, hq, hq'⟩
    · obtain ⟨hqe, hqB⟩ := hsome v q hq
      obtain ⟨hqe', hqB'⟩ := hsome w q' hq'
      have hy := D.chamberMap_mem_levelSet h0 h1 hV hqe
      have hy' := D.chamberMap_mem_levelSet h0 h1 hV hqe'
      show F _ = F _ ↔ _
      rw [hF _ hy, hF _ hy', (hinjY.eq_iff (hqB hy) (hqB' hy')), Subtype.mk.injEq,
        D.chamberMap_eq_iff h0 h1 hqe hqe']
      refine or_congr (and_congr_left' Option.some_inj.symm) ⟨?_, ?_⟩
      · rintro ⟨e, b, z, hz, rfl, rfl, rfl, rfl⟩
        exact ⟨.inl e, b, z, hz, rfl, rfl, rfl, rfl⟩
      · rintro ⟨e | i, b, z, hz, hp, hp', hq, hq'⟩
        · exact ⟨e, b, z, hz, Option.some.inj hp, Option.some.inj hp', hq, hq'⟩
        · cases b
          · exact absurd hp.symm (Option.some_ne_none _)
          · exact absurd hp'.symm (Option.some_ne_none _)
  · have hsymm : ∀ {x y}, Relation.ReflTransGen
        (fun a a' ↦ ∃ s b, piece' s b = a ∧ piece' s (!b) = a') x y → Relation.ReflTransGen
        (fun a a' ↦ ∃ s b, piece' s b = a ∧ piece' s (!b) = a') y x := fun {x y} hxy ↦ by
      induction hxy with
      | refl => exact .refl
      | tail _ hstep ih =>
        obtain ⟨s, b, hb, hb'⟩ := hstep
        exact .head ⟨s, !b, hb', by rwa [Bool.not_not]⟩ ih
    exact hsymm (htonone a')

end EdgeBalls

end Canon.CraneYetter

end
