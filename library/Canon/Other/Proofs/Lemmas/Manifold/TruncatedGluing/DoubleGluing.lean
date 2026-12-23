import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.TetrahedronDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationTubes
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.DoubleDiscs
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.DualHandlebody
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.VertexDisc

/-!
# Surgery on a chain mail glues a double and the sphere

Let two copies of a cut-off complex make a double. A placement of the dual handlebody sees the
first copy with one sense, as the handlebody is connected, and after exchanging the copies with
the positive one. Then the manifold presented by the link of a banded placement is glued from the
double and the sphere along the spheres round the cells of the vertices that are not ideal and of
the tetrahedra.

## Main results

* `Canon.TruncatedGluing.exists_preserving_copies`
* `Canon.TruncatedGluing.DoubleDiscs.isGlued_sphereData`
-/

open Set Metric Topology Function Filter
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TruncatedGluing

open ChainMail

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} [Nontrivial (Fin n)] {T : OrientedSingularManifold (Fin n)} {I : Set (Fin n)}
  {L : SpatialFramedLink} {P : Placement T L} {D : ClosedOrientedManifold 3}
  {h h' : ChainMail.Space T → D.carrier}

/-- The dual handlebody below height `1/2` is off the ideal cells. -/
theorem height_lt_subset_offIdeal : {x | height x < 1 / 2} ⊆ offIdeal T I :=
  fun _ hx => offCells_subset_offIdeal (mem_offCells_of_height_lt hx)

/-- What the placement followed by a copy does below height `1/2`. -/
theorem IsDoubleCopies.sphereMap_comp (hd : IsDoubleCopies T I D h h') (P : Placement T L)
    {g : D.carrier → ChainMail.Space T} (hg : LeftInvOn g h (offIdeal T I)) :
    IsOpen (h '' {x | height x < 1 / 2}) ∧
      ContinuousOn (sphereMap P ∘ g) (h '' {x | height x < 1 / 2}) ∧
        InjOn (sphereMap P ∘ g) (h '' {x | height x < 1 / 2}) := by
  have hoff : {x : ChainMail.Space T | height x < 1 / 2} ⊆ offCells T := fun x hx =>
    mem_offCells_of_height_lt hx
  have hlow : {x : ChainMail.Space T | height x < 1 / 2} ⊆ lowSet T (2 / 3) := fun x hx =>
    mem_lowSet_of_height_lt (by norm_num : (1 : ℝ) / 2 ≤ 2 / 3) hx
  exact ⟨hd.isCellChart.isOpen_image (isOpen_lt continuous_height continuous_const) hoff,
    hd.isCellChart.continuousOn_injOn_comp (hg.mono offCells_subset_offIdeal) hoff
      (continuousOn_sphereMap.mono hlow) (injOn_sphereMap.mono hlow)⟩

/-- A placement that preserves orientation through the first copy reverses it through the
second. -/
theorem IsDoubleCopies.sphereMap_right (hd : IsDoubleCopies T I D h h')
    {o : ManifoldOrientation (𝓡 3) SphereThree}
    {g g' : D.carrier → ChainMail.Space T} (hg : LeftInvOn g h (offIdeal T I))
    (hg' : LeftInvOn g' h' (offIdeal T I)) {x : ChainMail.Space T} (hx : height x < 1 / 2)
    (hp : IsTopologicallyOrientationPreservingAt D.orientation o (sphereMap P ∘ g) (h x)) :
    IsTopologicallyOrientationPreservingAt D.orientation (-o) (sphereMap P ∘ g') (h' x) := by
  have : Nonempty (ChainMail.Space T) := ⟨x⟩
  have hoff : {x : ChainMail.Space T | height x < 1 / 2} ⊆ offCells T := fun x hx =>
    mem_offCells_of_height_lt hx
  obtain ⟨hU, hc, hi⟩ := hd.sphereMap_comp P hg
  obtain ⟨hU', -, -⟩ := hd.swap.sphereMap_comp P hg'
  obtain ⟨hc', hi'⟩ := hd.swap.isCellChart.continuousOn_injOn_comp
    (hg'.mono offCells_subset_offIdeal) hoff (hd.isCellChart.continuousOn.mono hoff)
    (hd.isCellChart.injOn.mono hoff)
  have hm : (h ∘ g') (h' x) ∈ h '' {x | height x < 1 / 2} := by
    rw [comp_apply, hg' (height_lt_subset_offIdeal hx)]
    exact mem_image_of_mem h hx
  refine ((isTopologicallyOrientationPreservingAt_comp_iff (o' := -D.orientation) (o'' := -o)
    (g := sphereMap P ∘ g) hU'
    (mem_image_of_mem h' hx) hc' hi' hU hm hc hi
    (hd.swap.reversing g' hg' x (height_lt_subset_offIdeal hx))).2 ?_).congr
    (eventuallyEq_of_mem (hU'.mem_nhds (mem_image_of_mem h' hx)) ?_)
  · rw [comp_apply, hg' (height_lt_subset_offIdeal hx)]
    exact hp.neg
  · rintro _ ⟨z, hz, rfl⟩
    simp [hg' (height_lt_subset_offIdeal hz), hg (height_lt_subset_offIdeal hz)]

/-- **The senses of the copies.** In a connected truncated complex one of the two copies of a
double is seen by a placement with the positive sense on all of the dual handlebody. -/
theorem exists_preserving_copies [ConnectedSpace D.carrier]
    (hd : IsDoubleCopies T I D h h') (P : Placement T L) (t : T.Simplex 3)
    (hlink : ∀ v, (SimplicialComplex.linkGraph T.toAbstractSimplicialComplex {v}).Connected)
    (hconn : IsPreconnected (idealSpace T I)) :
    ∃ h₁ h₂, IsDoubleCopies T I D h₁ h₂ ∧ ∃ g, LeftInvOn g h₁ (offIdeal T I) ∧
      ∀ x, height x < 1 / 2 → IsTopologicallyOrientationPreservingAt D.orientation
        (ManifoldOrientation.sphere 3) (sphereMap P ∘ g) (h₁ x) := by
  set K := {x : ChainMail.Space T | height x < 1 / 2}
  have hoff : K ⊆ offIdeal T I := height_lt_subset_offIdeal
  have : Nonempty (ChainMail.Space T) :=
    ⟨t.toRealization SimplexSphere.barycentre⟩
  set g := invFunOn h (offIdeal T I)
  have hg : LeftInvOn g h (offIdeal T I) :=
    (hd.injOn_left.mono offIdeal_subset_cutSpace).leftInvOn_invFunOn
  obtain ⟨hU, hc, hi⟩ := hd.sphereMap_comp P hg
  obtain ⟨d₀, hd₀, hcell, -⟩ := exists_tetDisc t
  obtain ⟨d, hde, -, hrange⟩ := exists_disc_inside hd₀
    (isOpen_lt continuous_height continuous_const : IsOpen K) (hcell.trans_subset fun x hx =>
      show height x < 1 / 2 from
        ((mem_lowSet_iff_cutHeight (by norm_num) x).1 hx.1).trans_lt (by norm_num))
  have hK : ∀ z, d z ∈ K := fun z => (hrange (mem_range_self z)).1
  have hlow : ∀ z, d z ∈ lowSet T (2 / 3) := fun z =>
    mem_lowSet_of_height_lt (by norm_num : (1 : ℝ) / 2 ≤ 2 / 3) (hK z)
  have hp₁ := DoubleDiscs.isOpenEmbedding_left hd hde fun z => hoff (hK z)
  have hp₂ : IsOpenEmbedding (toSphereThree ∘ P.cellMap d hlow) := by
    obtain ⟨e, hes, hef⟩ := PLSmoothing.exists_openPartialHomeomorph_of_injOn (n := 3)
      (fun y : E => by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ y)
      (fun y : SphereThree => by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ y)
      isOpen_univ contMDiff_toSphereThree.continuous.continuousOn toSphereThree_injective.injOn
    exact (hef ▸ e.isOpenEmbedding hes).comp (P.isOpenEmbedding_cellMap hlow hde)
  have hsome : IsTopologicallyOrientationPreservingAt D.orientation
        (ManifoldOrientation.sphere 3) (sphereMap P ∘ g) (h (d 0)) ∨
      IsTopologicallyOrientationPreservingAt D.orientation
        (-ManifoldOrientation.sphere 3) (sphereMap P ∘ g) (h (d 0)) := by
    have key : ∀ {o : ManifoldOrientation (𝓡 3) E} {os : ManifoldOrientation (𝓡 3) SphereThree},
        IsTopologicallyOrientationPreserving o D.orientation (h ∘ d) →
        IsTopologicallyOrientationPreserving o os (toSphereThree ∘ P.cellMap d hlow) →
        IsTopologicallyOrientationPreservingAt D.orientation os (sphereMap P ∘ g) (h (d 0)) :=
      fun h₁ h₂ => (isTopologicallyOrientationPreservingAt_comp_iff (g := sphereMap P ∘ g)
        isOpen_univ (mem_univ (0 : E)) hp₁.continuous.continuousOn hp₁.injective.injOn hU
        (mem_image_of_mem h (hK 0)) hc hi (h₁.at 0)).1
        ((h₂.at 0).congr (Eventually.of_forall fun w => by
          show toSphereThree (P.cellMap d hlow w) = sphereMap P (g (h (d w)))
          rw [hg (hoff (hK w)), sphereMap_of_mem (hlow w)]
          rfl))
    have : ConnectedSpace SphereThree := Subtype.connectedSpace
      (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
        0 zero_le_one)
    rcases isTopologicallyOrientationPreserving_or_neg D.orientation hp₁ with h₁ | h₁ <;>
      rcases isTopologicallyOrientationPreserving_or_neg (ManifoldOrientation.sphere 3) hp₂
        with h₂ | h₂
    · exact Or.inl (key h₁ h₂)
    · have := h₂.neg_orientations
      rw [neg_neg] at this
      exact Or.inr (key h₁ this)
    · exact Or.inr (key h₁ h₂.neg_orientations)
    · exact Or.inl (key h₁ h₂)
  have hKc : IsPreconnected (h '' K) := (isPreconnected_height_lt hlink hconn).image h
    (hd.continuousOn_left.mono (hoff.trans offIdeal_subset_cutSpace))
  have hall : ∀ {o : ManifoldOrientation (𝓡 3) SphereThree},
      IsTopologicallyOrientationPreservingAt D.orientation o (sphereMap P ∘ g) (h (d 0)) →
      ∀ x ∈ K, IsTopologicallyOrientationPreservingAt D.orientation o (sphereMap P ∘ g) (h x) :=
    fun ho x hx => (at_iff_of_isPreconnected hU hc hi hKc subset_rfl (mem_image_of_mem h hx)
      (mem_image_of_mem h (hK 0))).2 ho
  rcases hsome with ho | ho
  · exact ⟨h, h', hd, g, hg, hall ho⟩
  · have hg' : LeftInvOn (invFunOn h' (offIdeal T I)) h' (offIdeal T I) :=
      (hd.injOn_right.mono offIdeal_subset_cutSpace).leftInvOn_invFunOn
    refine ⟨h', h, hd.swap, _, hg', fun x hx => ?_⟩
    have := hd.sphereMap_right hg hg' hx (hall ho x hx)
    rwa [neg_neg] at this

omit [Nontrivial (Fin n)] in
/-- A point on the boundary of the cell of an ideal vertex is a limit of points off the cells. -/
theorem mem_closure_offCells {x : ChainMail.Space T} {i : Fin n} (hx : x ∈ vertexCell T i)
    (hx' : x ∉ _root_.interior (vertexCell T i)) : x ∈ closure (offCells T) := by
  have hO : IsOpen {y : ChainMail.Space T | ∀ v, v ≠ i → y ∉ vertexCell T v} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun _ =>
      (isClosed_vertexCell v).isOpen_compl
  refine _root_.mem_closure_iff.2 fun U hU hxU => ?_
  obtain ⟨y, ⟨hyU, hyO⟩, hy⟩ := _root_.mem_closure_iff.1
    (closure_compl (s := vertexCell T i) ▸ hx' : x ∈ closure (vertexCell T i)ᶜ)
    _ (hU.inter hO) ⟨hxU, fun v hv h => Set.disjoint_left.1 (disjoint_vertexCell hv) h hx⟩
  exact ⟨y, hyU, fun v => if hv : v = i then hv ▸ hy else hyO v hv⟩

namespace DoubleDiscs

variable (C : DoubleDiscs P I D h) (hd : IsDoubleCopies T I D h h')
include hd

omit [Nontrivial (Fin n)] in
/-- The points of the first copy that avoid the open balls. -/
theorem mem_exterior_left {x : ChainMail.Space T} (hx : x ∈ cutSpace T I) :
    (⟨0, h x⟩ : (C.sphereData hd).Parts) ∈ (C.sphereData hd).exterior ↔
      ∀ v, v ∉ I → x ∉ _root_.interior (vertexCell T v) := by
  have hsub := offIdeal_subset_cutSpace (T := T) (I := I)
  have hcross : ∀ {z}, z ∈ offIdeal T I → h' z ≠ h x := fun {z} hz e => by
    obtain ⟨rfl, i, hi, hxi⟩ := (hd.eq_iff x hx z (hsub hz)).1 e.symm
    exact hz i hi hxi
  simp only [SphereGluingData.exterior, mem_compl_iff, mem_iUnion, not_exists, Sum.forall,
    Bool.forall_bool]
  constructor
  · rintro ⟨hv, -⟩ v hvI hxv
    rw [← C.image_vertex ⟨v, hvI⟩, ← image_ball_eq_interior (C.isOpenEmbedding_vertex _)] at hxv
    obtain ⟨z, hz, e⟩ := hxv
    exact (hv ⟨v, hvI⟩).2 ⟨z, hz, congrArg
      (Sigma.mk (β := fun a => ((C.sphereData hd).part a).carrier) 0) (congrArg h e)⟩
  · intro hx'
    refine ⟨fun v => ⟨?_, ?_⟩, fun t => ⟨?_, ?_⟩⟩ <;> rintro ⟨z, hz, e⟩
    · exact hcross (C.vertex_mem v z) (eq_of_heq (Sigma.mk.inj e).2)
    · refine hx' v.1 v.2 ?_
      rw [← C.image_vertex v, ← image_ball_eq_interior (C.isOpenEmbedding_vertex _)]
      exact ⟨z, hz, hd.injOn_left (hsub (C.vertex_mem v z)) hx (eq_of_heq (Sigma.mk.inj e).2)⟩
    · exact absurd (congrArg Sigma.fst e) (by simp [SphereGluingData.discIn, sphereData])
    · exact hcross (C.tet_mem_offIdeal t z) (eq_of_heq (Sigma.mk.inj e).2)

omit [Nontrivial (Fin n)] in
/-- The points of the second copy that avoid the open balls. -/
theorem mem_exterior_right {x : ChainMail.Space T} (hx : x ∈ cutSpace T I) :
    (⟨0, h' x⟩ : (C.sphereData hd).Parts) ∈ (C.sphereData hd).exterior ↔
      (∀ v, v ∉ I → x ∉ _root_.interior (vertexCell T v)) ∧
        ∀ t, x ∉ _root_.interior (tetCell T t) := by
  have hsub := offIdeal_subset_cutSpace (T := T) (I := I)
  have hcross : ∀ {z}, z ∈ offIdeal T I → h z ≠ h' x := fun {z} hz e => by
    obtain ⟨-, i, hi, hzi⟩ := (hd.eq_iff z (hsub hz) x hx).1 e
    exact hz i hi hzi
  simp only [SphereGluingData.exterior, mem_compl_iff, mem_iUnion, not_exists, Sum.forall,
    Bool.forall_bool]
  constructor
  · rintro ⟨hv, ht⟩
    refine ⟨fun v hvI hxv => ?_, fun t hxt => ?_⟩
    · rw [← C.image_vertex ⟨v, hvI⟩, ← image_ball_eq_interior (C.isOpenEmbedding_vertex _)] at hxv
      obtain ⟨z, hz, e⟩ := hxv
      exact (hv ⟨v, hvI⟩).1 ⟨z, hz, congrArg
        (Sigma.mk (β := fun a => ((C.sphereData hd).part a).carrier) 0) (congrArg h' e)⟩
    · rw [← C.image_tet t, ← image_ball_eq_interior (C.isOpenEmbedding_tet _)] at hxt
      obtain ⟨z, hz, e⟩ := hxt
      exact (ht t).2 ⟨z, hz, congrArg
        (Sigma.mk (β := fun a => ((C.sphereData hd).part a).carrier) 0) (congrArg h' e)⟩
  · rintro ⟨hxv, hxt⟩
    refine ⟨fun v => ⟨?_, ?_⟩, fun t => ⟨?_, ?_⟩⟩ <;> rintro ⟨z, hz, e⟩
    · refine hxv v.1 v.2 ?_
      rw [← C.image_vertex v, ← image_ball_eq_interior (C.isOpenEmbedding_vertex _)]
      exact ⟨z, hz, hd.injOn_right (hsub (C.vertex_mem v z)) hx (eq_of_heq (Sigma.mk.inj e).2)⟩
    · exact hcross (C.vertex_mem v z) (eq_of_heq (Sigma.mk.inj e).2)
    · exact absurd (congrArg Sigma.fst e) (by simp [SphereGluingData.discIn, sphereData])
    · refine hxt t ?_
      rw [← C.image_tet t, ← image_ball_eq_interior (C.isOpenEmbedding_tet _)]
      exact ⟨z, hz,
        hd.injOn_right (hsub (C.tet_mem_offIdeal t z)) hx (eq_of_heq (Sigma.mk.inj e).2)⟩

omit [Nontrivial (Fin n)] in
/-- The sphere without the open balls lacks the placed open cells of the tetrahedra. -/
theorem mem_exterior_sphere (q : SphereThree) :
    (⟨1, q⟩ : (C.sphereData hd).Parts) ∈ (C.sphereData hd).exterior ↔
      ∀ t, q ∉ toSphereThree '' (P.map '' {x | x.1 ∈ _root_.interior (tetCell T t)}) := by
  simp only [SphereGluingData.exterior, mem_compl_iff, mem_iUnion, not_exists, Sum.forall,
    Bool.forall_bool, ← C.image_tet, ← image_ball_eq_interior (C.isOpenEmbedding_tet _),
    ← P.image_cellMap (C.tet_mem _), ← image_comp]
  constructor
  · rintro ⟨-, ht⟩ t ⟨z, hz, e⟩
    exact (ht t).1 ⟨z, hz,
      congrArg (Sigma.mk (β := fun a => ((C.sphereData hd).part a).carrier) 1) e⟩
  · intro hx
    refine ⟨fun v => ⟨?_, ?_⟩, fun t => ⟨?_, ?_⟩⟩ <;> rintro ⟨z, hz, e⟩
    · exact absurd (congrArg Sigma.fst e) (by simp [SphereGluingData.discIn, sphereData])
    · exact absurd (congrArg Sigma.fst e) (by simp [SphereGluingData.discIn, sphereData])
    · exact hx t ⟨z, hz, eq_of_heq (Sigma.mk.inj e).2⟩
    · exact absurd (congrArg Sigma.fst e) (by simp [SphereGluingData.discIn, sphereData])

/-- **Gluing.** The manifold presented by a banded chain mail is glued from the double and the
sphere along the spheres round the cells of the vertices that are not ideal and of the
tetrahedra. -/
theorem isGlued_sphereData (hB : P.IsBanded) {g : D.carrier → ChainMail.Space T}
    (hg : LeftInvOn g h (offIdeal T I))
    (hpres : ∀ x, height x < 1 / 2 → IsTopologicallyOrientationPreservingAt D.orientation
      (ManifoldOrientation.sphere 3) (sphereMap P ∘ g) (h x))
    (N : ClosedOrientedManifold 3) (hN : L.IsSurgeryPresentation N.orientation) :
    (C.sphereData hd).IsGlued N := by
  classical
  have hne : Nonempty (ChainMail.Space T) := by
    obtain ⟨v, -, -⟩ := exists_pair_ne (Fin n)
    exact ⟨⟨Pi.single v 1, mem_iUnion₂.2 ⟨{v}, T.singleton_mem v, single_mem_stdSimplex ℝ v,
      fun u hu => Pi.single_eq_of_ne (by simpa using hu) 1⟩⟩⟩
  obtain ⟨ψ, σ, gl⟩ := hN.exists_gluing_along P.hasTubeFramings
  obtain ⟨f₁, f₂, f₃, ⟨hc₁, hi₁⟩, ⟨hc₂, hi₂⟩, ⟨hc₃, hi₃⟩, hcover, h12, h13, h23, hf₁, hf₂, hf₃⟩ :=
    exists_pieces hB hd.isCellChart gl
  have hsub := offIdeal_subset_cutSpace (T := T) (I := I)
  set g₁ := invFunOn h (cutSpace T I)
  set g₂ := invFunOn h' (cutSpace T I)
  have hg₁ : LeftInvOn g₁ h (cutSpace T I) := hd.injOn_left.leftInvOn_invFunOn
  have hg₂ : LeftInvOn g₂ h' (cutSpace T I) := hd.injOn_right.leftInvOn_invFunOn
  have hfirst : firstPiece T ⊆ cutSpace T I := fun x hx i _ => mem_firstPiece_iff.1 hx i
  have hsecond : secondPiece T ⊆ firstPiece T := fun x hx =>
    mem_firstPiece_iff.2 (mem_secondPiece_iff.1 hx).1
  have hclosed₁ : IsClosed (firstPiece T) := by
    rw [show firstPiece T = {x | ∀ v, x ∉ _root_.interior (vertexCell T v)} from
      Set.ext fun x => mem_firstPiece_iff]
    simp only [ofPred_forall]
    exact isClosed_iInter fun v => isOpen_interior.isClosed_compl
  have hclosed₂ : IsClosed (secondPiece T) := by
    rw [show secondPiece T = {x | (∀ v, x ∉ _root_.interior (vertexCell T v)) ∧
      ∀ t, x ∉ _root_.interior (tetCell T t)} from Set.ext fun x => mem_secondPiece_iff]
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun v => isOpen_interior.isClosed_compl).inter
      (isClosed_iInter fun t => isOpen_interior.isClosed_compl)
  -- the map on the double
  let G : D.carrier → N.carrier := fun y =>
    if y ∈ h '' cutSpace T I then f₁ (g₁ y) else f₂ (g₂ y)
  have hGl : ∀ x ∈ cutSpace T I, G (h x) = f₁ x := fun x hx => by
    show ite _ _ _ = _
    rw [if_pos (mem_image_of_mem h hx), hg₁ hx]
  have hGr : ∀ z ∈ secondPiece T, G (h' z) = f₂ z := fun z hz => by
    show ite _ _ _ = _
    have hzc := hfirst (hsecond hz)
    split_ifs with hm
    · obtain ⟨x, hx, e⟩ := hm
      obtain ⟨rfl, i, -, hxi⟩ := (hd.eq_iff x hx z hzc).1 e
      rw [← e, hg₁ hx]
      exact (h12 x (hsecond hz) x hz).2 ⟨rfl, i, hxi⟩
    · rw [hg₂ hzc]
  let f : ∀ a, ((C.sphereData hd).part a).carrier → N.carrier
    | 0 => G
    | 1 => f₃
  have hext₀ : ∀ y, (⟨0, y⟩ : (C.sphereData hd).Parts) ∈ (C.sphereData hd).exterior →
      (∃ x ∈ firstPiece T, h x = y) ∨ ∃ z ∈ secondPiece T, h' z = y := fun y hy => by
    rcases hd.union_eq.symm.subset (mem_univ y) with ⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩
    · refine Or.inl ⟨x, mem_firstPiece_iff.2 fun v => ?_, rfl⟩
      by_cases hv : v ∈ I
      · exact hx v hv
      · exact (C.mem_exterior_left hd hx).1 hy v hv
    · obtain ⟨hzv, hzt⟩ := (C.mem_exterior_right hd hz).1 hy
      refine Or.inr ⟨z, mem_secondPiece_iff.2 ⟨fun v => ?_, hzt⟩, rfl⟩
      by_cases hv : v ∈ I
      · exact hz v hv
      · exact hzv v hv
  have hthird : ∀ {q : SphereThree}, (⟨1, q⟩ : (C.sphereData hd).Parts) ∈
      (C.sphereData hd).exterior → q ∈ thirdPiece P := fun hq =>
    (mem_thirdPiece_iff P).2 ((C.mem_exterior_sphere hd _).1 hq)
  have hGc : ContinuousOn G
      (Sigma.mk (β := fun a => ((C.sphereData hd).part a).carrier) 0 ⁻¹'
        (C.sphereData hd).exterior) := by
    refine ContinuousOn.mono ?_ (fun y hy => (hext₀ y hy).imp id id :
      _ ⊆ h '' firstPiece T ∪ h' '' secondPiece T)
    have hcomp : ∀ {k : ChainMail.Space T → D.carrier} {F : ChainMail.Space T → N.carrier}
        {A : Set (ChainMail.Space T)}, IsClosed A → A ⊆ cutSpace T I →
        ContinuousOn k (cutSpace T I) → InjOn k (cutSpace T I) → ContinuousOn F A →
        (∀ x ∈ A, G (k x) = F x) → IsClosed (k '' A) ∧ ContinuousOn G (k '' A) :=
      fun {k F A} hA hAc hk hki hF hFG =>
      ⟨(hA.isCompact.image_of_continuousOn (hk.mono hAc)).isClosed,
        (hF.comp (continuousOn_invFunOn hA.isCompact (hk.mono hAc) (hki.mono hAc))
          fun y hy => invFunOn_mem hy).congr fun y hy => by
            obtain ⟨x, hx, rfl⟩ := hy
            rw [hFG x hx, comp_apply, (hki.mono hAc).leftInvOn_invFunOn hx]⟩
    obtain ⟨hcl₁, hG₁⟩ := hcomp hclosed₁ hfirst hd.continuousOn_left hd.injOn_left hc₁
      fun x hx => hGl x (hfirst hx)
    obtain ⟨hcl₂, hG₂⟩ := hcomp hclosed₂ (hsecond.trans hfirst) hd.continuousOn_right
      hd.injOn_right hc₂ hGr
    exact hG₁.union_of_isClosed hG₂ hcl₁ hcl₂
  -- two points with one image
  have hmeet₁ : ∀ x ∈ firstPiece T, ∀ z ∈ secondPiece T, f₁ x = f₂ z → h x = h' z ∨
      ∃ s b, ∃ v ∈ sphere (0 : E) 1, (⟨0, h x⟩ : (C.sphereData hd).Parts) =
        (C.sphereData hd).discIn s b v ∧ (⟨0, h' z⟩ : (C.sphereData hd).Parts) =
        (C.sphereData hd).discIn s (!b) v := by
    intro x hx z hz e
    obtain ⟨rfl, v, hv⟩ := (h12 x hx z hz).1 e
    by_cases hvI : v ∈ I
    · exact Or.inl ((hd.eq_iff x (hfirst hx) x (hfirst hx)).2 ⟨rfl, v, hvI, hv⟩)
    · obtain ⟨w, hw, rfl⟩ := exists_sphere_eq_of_mem (C.isOpenEmbedding_vertex ⟨v, hvI⟩)
        ((C.image_vertex ⟨v, hvI⟩).symm ▸ hv)
        ((C.image_vertex ⟨v, hvI⟩).symm ▸ mem_firstPiece_iff.1 hx v)
      exact Or.inr ⟨.inl ⟨v, hvI⟩, true, w, hw, rfl, rfl⟩
  have hmeet₂ : ∀ z ∈ secondPiece T, ∀ q ∈ thirdPiece P, f₂ z = f₃ q →
      ∃ t, ∃ v ∈ sphere (0 : E) 1, (⟨0, h' z⟩ : (C.sphereData hd).Parts) =
        (C.sphereData hd).discIn (.inr t) true v ∧ (⟨1, q⟩ : (C.sphereData hd).Parts) =
        (C.sphereData hd).discIn (.inr t) false v := by
    intro z hz q hq e
    obtain ⟨rfl, t, ht⟩ := (h23 z hz q hq).1 e
    obtain ⟨w, hw, rfl⟩ := exists_sphere_eq_of_mem (C.isOpenEmbedding_tet t)
      ((C.image_tet t).symm ▸ ht) ((C.image_tet t).symm ▸ (mem_secondPiece_iff.1 hz).2 t)
    exact ⟨t, w, hw, rfl, congrArg
      (Sigma.mk (β := fun a => ((C.sphereData hd).part a).carrier) 1)
      (sphereMap_of_mem (C.tet_mem t w))⟩
  have hsame : ∀ s b, ∀ v ∈ sphere (0 : E) 1, (C.sphereData hd).discIn s b v ∈
      (C.sphereData hd).exterior → (C.sphereData hd).discIn s (!b) v ∈
      (C.sphereData hd).exterior → f _ ((C.sphereData hd).discIn s b v).2 =
        f _ ((C.sphereData hd).discIn s (!b) v).2 := by
    intro s b v hv
    suffices key : (C.sphereData hd).discIn s true v ∈ (C.sphereData hd).exterior →
        (C.sphereData hd).discIn s false v ∈ (C.sphereData hd).exterior →
        f _ ((C.sphereData hd).discIn s true v).2 = f _ ((C.sphereData hd).discIn s false v).2 by
      cases b
      · exact fun h₁ h₂ => (key h₂ h₁).symm
      · exact key
    intro e₁ e₂
    have hv' : v ∈ closedBall (0 : E) 1 := sphere_subset_closedBall hv
    rcases s with ⟨w, hw⟩ | t
    · have hc : C.vertex ⟨w, hw⟩ v ∈ cutSpace T I := hsub (C.vertex_mem _ v)
      have m₁ : C.vertex ⟨w, hw⟩ v ∈ firstPiece T := mem_firstPiece_iff.2 fun u => by
        by_cases hu : u ∈ I
        · exact hc u hu
        · exact (C.mem_exterior_left hd hc).1 e₁ u hu
      obtain ⟨hv₂, ht₂⟩ := (C.mem_exterior_right hd hc).1 e₂
      have m₂ : C.vertex ⟨w, hw⟩ v ∈ secondPiece T := mem_secondPiece_iff.2
        ⟨mem_firstPiece_iff.1 m₁, ht₂⟩
      show G (h _) = G (h' _)
      rw [hGl _ hc, hGr _ m₂]
      exact (h12 _ m₁ _ m₂).2 ⟨rfl, w, (C.image_vertex ⟨w, hw⟩).subset (mem_image_of_mem _ hv')⟩
    · have hc : C.tet t v ∈ cutSpace T I := hsub (C.tet_mem_offIdeal _ v)
      obtain ⟨hv₁, ht₁⟩ := (C.mem_exterior_right hd hc).1 e₁
      have m₁ : C.tet t v ∈ secondPiece T := mem_secondPiece_iff.2 ⟨fun u => by
        by_cases hu : u ∈ I
        · exact hc u hu
        · exact hv₁ u hu, ht₁⟩
      show G (h' _) = f₃ _
      rw [hGr _ m₁]
      exact (h23 _ m₁ _ (hthird e₂)).2 ⟨(sphereMap_of_mem (C.tet_mem t v)).symm, t,
        (C.image_tet t).subset (mem_image_of_mem _ hv')⟩
  have heq : ∀ x ∈ (C.sphereData hd).exterior, ∀ y ∈ (C.sphereData hd).exterior,
      f x.1 x.2 = f y.1 y.2 → x = y ∨ ∃ s b, ∃ v ∈ sphere (0 : E) 1,
        x = (C.sphereData hd).discIn s b v ∧ y = (C.sphereData hd).discIn s (!b) v := by
    rintro ⟨a, x⟩ hx ⟨b, y⟩ hy e
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    · change G x = G y at e
      rcases hext₀ x hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;>
        rcases hext₀ y hy with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · rw [hGl p (hfirst hp), hGl r (hfirst hr)] at e
        exact Or.inl (by rw [hi₁ hp hr e])
      · rw [hGl p (hfirst hp), hGr r hr] at e
        rcases hmeet₁ p hp r hr e with he | he
        · exact Or.inl (congrArg _ he)
        · exact Or.inr he
      · rw [hGr p hp, hGl r (hfirst hr)] at e
        rcases hmeet₁ r hr p hp e.symm with he | ⟨s, b, v, hv, h₁, h₂⟩
        · exact Or.inl (congrArg _ he.symm)
        · exact Or.inr ⟨s, !b, v, hv, h₂, by rwa [Bool.not_not]⟩
      · rw [hGr p hp, hGr r hr] at e
        exact Or.inl (by rw [hi₂ hp hr e])
    · change G x = f₃ y at e
      rcases hext₀ x hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [hGl p (hfirst hp)] at e
        exact absurd e (h13 p hp y (hthird hy))
      · rw [hGr p hp] at e
        obtain ⟨t, v, hv, h₁, h₂⟩ := hmeet₂ p hp y (hthird hy) e
        exact Or.inr ⟨.inr t, true, v, hv, h₁, h₂⟩
    · change f₃ x = G y at e
      rcases hext₀ y hy with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [hGl p (hfirst hp)] at e
        exact absurd e.symm (h13 p hp x (hthird hx))
      · rw [hGr p hp] at e
        obtain ⟨t, v, hv, h₁, h₂⟩ := hmeet₂ p hp x (hthird hx) e.symm
        exact Or.inr ⟨.inr t, false, v, hv, h₂, h₁⟩
    · exact Or.inl (congrArg _ (hi₃ (hthird hx) (hthird hy) e))
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, x⟩ hx
    rw [ContinuousWithinAt, ← (IsOpenEmbedding.sigmaMk
      (σ := fun a => ((C.sphereData hd).part a).carrier) (i := a)).map_nhdsWithin_preimage_eq,
      Filter.tendsto_map'_iff]
    refine (continuous_sigmaMk (σ := fun _ : Unit => N.carrier) (i := ())).continuousAt.tendsto.comp
      ?_
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · exact hGc x hx
    · exact (hc₃.mono fun q hq => hthird hq) x hx
  · rintro ⟨u, y⟩ -
    rcases hcover.symm.subset (mem_univ y) with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨q, hq, rfl⟩
    · exact ⟨⟨0, h x⟩, (C.mem_exterior_left hd (hfirst hx)).2 fun v _ => mem_firstPiece_iff.1 hx v,
        congrArg (Sigma.mk u) (hGl x (hfirst hx))⟩
    · exact ⟨⟨0, h' x⟩, (C.mem_exterior_right hd (hfirst (hsecond hx))).2
        ⟨fun v _ => (mem_secondPiece_iff.1 hx).1 v, (mem_secondPiece_iff.1 hx).2⟩,
        congrArg (Sigma.mk u) (hGr x hx)⟩
    · exact ⟨⟨1, q⟩, (C.mem_exterior_sphere hd q).2 ((mem_thirdPiece_iff P).1 hq), rfl⟩
  · rintro x hx y hy
    constructor
    · exact fun e => heq x hx y hy (congrArg Sigma.snd e :)
    · rintro (rfl | ⟨s, b, v, hv, rfl, rfl⟩)
      · rfl
      · exact congrArg (Sigma.mk (β := fun _ : Unit => N.carrier) ()) (hsame s b v hv hx hy)
  · -- orientations
    have hch : IsOrientedCellChart P D h g₁ := by
      refine ⟨hd.isCellChart, hg₁.mono (offCells_subset_offIdeal.trans hsub), fun t => ?_⟩
      have h0 : C.tet t 0 ∈ tetCell T t :=
        (C.image_tet t).subset (mem_image_of_mem _ (mem_closedBall_self zero_le_one))
      have hh : height (C.tet t 0) < 1 / 2 :=
        ((mem_lowSet_iff_cutHeight (by norm_num) _).1 h0.1).trans_lt (by norm_num)
      obtain ⟨hU, -, -⟩ := hd.sphereMap_comp P hg
      refine ⟨_, h0, (hpres _ hh).congr (eventuallyEq_of_mem
        (hU.mem_nhds (mem_image_of_mem h hh)) ?_)⟩
      rintro _ ⟨z, hz, rfl⟩
      simp [hg (height_lt_subset_offIdeal hz), hg₁ (hsub (height_lt_subset_offIdeal hz))]
    have hch' : IsOrientedCellChart P D.reverse h' g₂ := by
      refine ⟨hd.swap.isCellChart, hg₂.mono (offCells_subset_offIdeal.trans hsub), fun t => ?_⟩
      have h0 : C.tet t 0 ∈ tetCell T t :=
        (C.image_tet t).subset (mem_image_of_mem _ (mem_closedBall_self zero_le_one))
      have hh : height (C.tet t 0) < 1 / 2 :=
        ((mem_lowSet_iff_cutHeight (by norm_num) _).1 h0.1).trans_lt (by norm_num)
      have := (hd.sphereMap_right hg (hg₂.mono hsub) hh (hpres _ hh)).neg
      rw [neg_neg] at this
      exact ⟨_, h0, this⟩
    intro a
    have hint : ∀ {x : ((C.sphereData hd).part a).carrier}, x ∈ (C.sphereData hd).interior a →
        ∀ s b, ∀ z ∈ closedBall (0 : E) 1, (⟨a, x⟩ : (C.sphereData hd).Parts) ≠
          (C.sphereData hd).discIn s b z := fun hx s b z hz e =>
      SphereGluingData.notMem_interior_of_eq_discIn (mem_closedBall_zero_iff.1 hz) e hx
    refine isTopologicallyOrientationPreserving_iff_forall_at.2
      ⟨continuousOn_iff_continuous_domRestrict.1 ?_, fun x =>
        (isTopologicallyOrientationPreservingAt_restrict_iff x).2 ?_⟩
    · obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
      · exact hGc.mono fun y hy => SphereGluingData.mk_mem_exterior_of_mem_interior hy
      · exact hc₃.mono fun y hy =>
          hthird (SphereGluingData.mk_mem_exterior_of_mem_interior hy)
    obtain ⟨x, hx⟩ := x
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · let U : Set D.carrier := {y | (⟨0, y⟩ : (C.sphereData hd).Parts) ∉
        ⋃ (s) (b), (C.sphereData hd).discIn s b '' closedBall 0 1}
      have hU : IsOpen U := ((C.sphereData hd).interior 0).isOpen
      have hUc : ContinuousOn G U :=
        hGc.mono fun y hy => SphereGluingData.mk_mem_exterior_of_mem_interior hy
      have hUi : InjOn G U := fun y hy z hz e => by
        rcases heq ⟨0, y⟩ (SphereGluingData.mk_mem_exterior_of_mem_interior hy) ⟨0, z⟩
          (SphereGluingData.mk_mem_exterior_of_mem_interior hz) e with e' | ⟨s, b, v, hv, e', -⟩
        · exact eq_of_heq (Sigma.mk.inj e').2
        · exact absurd e' (hint hy s b v (sphere_subset_closedBall hv))
      have hcellv : ∀ {k : ChainMail.Space T → D.carrier} {z}, (k = h ∨ k = h') → k z ∈ U →
          ∀ v, v ∉ I → z ∉ vertexCell T v := by
        intro k z hk hz v hv hzv
        obtain ⟨w, hw, rfl⟩ := (C.image_vertex ⟨v, hv⟩).symm.subset hzv
        rcases hk with rfl | rfl
        · exact hint hz (.inl ⟨v, hv⟩) true w hw rfl
        · exact hint hz (.inl ⟨v, hv⟩) false w hw rfl
      have hon : ∀ z ∈ offCells T, h z ∈ U → IsTopologicallyOrientationPreservingAt D.orientation
          N.orientation G (h z) := fun z hz _ =>
        (hch.firstPiece_preserving gl hc₁ hi₁ hf₁ hz).congr (eventuallyEq_of_mem
          ((hd.isCellChart.isOpen_image isOpen_offCells subset_rfl).mem_nhds
            (mem_image_of_mem h hz)) fun y ⟨w, hw, e⟩ => by
              subst e
              have hwc := hsub (offCells_subset_offIdeal hw)
              show f₁ (g₁ (h w)) = G (h w)
              rw [hg₁ hwc, hGl w hwc])
      have hseam : ∀ z ∈ cutSpace T I, ∀ {i}, i ∈ I → z ∈ vertexCell T i → h z ∈ U →
          IsTopologicallyOrientationPreservingAt D.orientation N.orientation G (h z) := by
        intro z hz i hi hzi hx
        have hcl := mem_closure_offCells hzi (hz i hi)
        obtain ⟨V, hV, hVo, hzV⟩ := _root_.eventually_nhds_iff.1
          (IsTopologicallyOrientationPreservingAt.eventually_iff (o := D.orientation)
            (o' := N.orientation) hU hUc hUi hx)
        have hnear : ∀ᶠ w in 𝓝[offCells T] z, h w ∈ V ∩ U := by
          refine (((hd.continuousOn_left z hz).mono
            (offCells_subset_offIdeal.trans hsub)).tendsto.eventually
              ((hVo.inter hU).mem_nhds ⟨hzV, hx⟩))
        have : (𝓝[offCells T] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
        obtain ⟨w, ⟨hwV, hwU⟩, hw⟩ := (hnear.and self_mem_nhdsWithin).exists
        exact (hV (h w) hwV).1 (hon w hw hwU)
      show IsTopologicallyOrientationPreservingAt D.orientation N.orientation G x
      rcases hd.union_eq.symm.subset (mem_univ x) with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · by_cases hzI : ∀ i ∈ I, z ∉ vertexCell T i
        · exact hon z (fun v => if hv : v ∈ I then hzI v hv else hcellv (Or.inl rfl) hx v hv) hx
        -- a point of the seam
        push Not at hzI
        obtain ⟨i, hi, hzi⟩ := hzI
        exact hseam z hz hi hzi hx
      · by_cases hzI : ∀ i ∈ I, z ∉ vertexCell T i
        · have hzo : z ∈ offCells T := fun v =>
            if hv : v ∈ I then hzI v hv else hcellv (Or.inr rfl) hx v hv
          have hzt : ∀ t, z ∉ tetCell T t := fun t ht => by
            obtain ⟨w, hw, rfl⟩ := (C.image_tet t).symm.subset ht
            exact hint hx (.inr t) true w hw rfl
          have := hch'.secondPiece_reversing gl hc₂ hi₂ hf₂ hzo hzt
          rw [show -(D.reverse).orientation = D.orientation from neg_neg _] at this
          refine this.congr (eventuallyEq_of_mem
            (((hd.swap.isCellChart.isOpen_image isOpen_offCells subset_rfl).inter hU).mem_nhds
              ⟨mem_image_of_mem h' hzo, hx⟩) fun y hy => ?_)
          obtain ⟨⟨w, hw, rfl⟩, hyU⟩ := hy
          have hwc := hsub (offCells_subset_offIdeal hw)
          show f₂ (g₂ (h' w)) = G (h' w)
          rw [hg₂ hwc]
          refine Eq.trans (congrArg f₂ (hg₂ hwc).symm) (if_neg ?_).symm
          rintro ⟨p, hp, e⟩
          obtain ⟨rfl, i, hi, hpi⟩ := (hd.eq_iff p hp w hwc).1 e
          exact hw i hpi
        -- a point of the seam is one of the first copy
        push Not at hzI
        obtain ⟨i, hi, hzi⟩ := hzI
        have e := (hd.eq_iff z hz z hz).2 ⟨rfl, i, hi, hzi⟩
        rw [← e] at hx ⊢
        exact hseam z hz hi hzi hx
    · refine thirdPiece_preserving hd.isCellChart gl hc₃ hi₃ hf₃ fun t ht => ?_
      obtain ⟨_, hy, e'⟩ := ht
      obtain ⟨z, hz, rfl⟩ := (C.image_tet t).symm.subset hy
      exact hint hx (.inr t) false z hz (congrArg
        (Sigma.mk (β := fun a => ((C.sphereData hd).part a).carrier) 1)
        (show x = C.sphereDisc t z from e'.symm.trans (sphereMap_of_mem (C.tet_mem t z))))

end DoubleDiscs

end Canon.TruncatedGluing

end
