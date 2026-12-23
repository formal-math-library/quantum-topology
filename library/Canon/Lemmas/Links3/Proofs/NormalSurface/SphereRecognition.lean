import Canon.Lemmas.TopologicalTheories.SkeinFloer.Regularity
import Canon.Lemmas.Links3.Proofs.NormalSurface.CrushedPotentials
import Canon.Lemmas.Links3.Proofs.NormalSurface.Crushing
import Canon.Lemmas.Links3.Proofs.NormalSurface.GluingInclusion
import Canon.Manifold3.SphereRecognition.Proofs
import Canon.Published3.NormalSurface.SphereRecognition

/-!
# The recognition of the 3-sphere

The program `NormalSurfaces.recogniseSphere` crushes the components of a triangulation one after the
other along normal spheres of its choice, and looks for octagonal spheres. Casson's algorithm, the
official notion `Published3.IsRecognisedAsSphere`, crushes the whole triangulation along any
non-trivial normal spheres, and asks for almost normal spheres at the end. For every triangulation
of a closed 3-manifold the answers are the same, since both are right.

A closed 3-manifold with the homology of the 3-sphere has no coverings with a group of order two or
three. Crushing keeps this property, so that no summands get lost.

## Main results

* `isRecognisedAsSphere_iff`: the answer of Casson's algorithm is that the space of a triangulation
  is the 3-sphere exactly when it is.
* `recogniseSphere_iff`: the program gives the same answer.
-/

open Metric NormalSurface NormalSurfaces Set TetrahedralGluing Topology

namespace Published3.Links.SphereRecognition

open GluingInclusion

/-- A path connected space with perfect fundamental groups has no coverings with a commutative
group. -/
theorem hasPotentials_of_isPerfect {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (h : ∀ x : X, Group.IsPerfect (FundamentalGroup X x))
    {A : Type*} [CommGroup A] : HasPotentials A X := fun φ hφ => by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hx : ∀ δ, hφ.holonomy x δ = 1 := fun δ =>
    Abelianization.commutator_subset_ker (hφ.holonomy x) ((h x).commutator_eq_top ▸ mem_univ δ)
  obtain ⟨s, -, hs⟩ := hφ.isCoveringMap.exists_continuousMap_section_of_forall_monodromy_eq
    ⟨⟨x, 1⟩, rfl⟩ fun δ => Subtype.ext (IsLocalCocycle.Total.ext
      (hφ.isCoveringMap.monodromy δ _).2 (inv_eq_one.1 (hx δ)))
  exact ⟨_, isPotential_of_section hφ s hs⟩

variable {τ : Type} [Finite τ] {g : TetrahedralGluing τ}

/-- Crushing does not depend on the names of the tetrahedra. -/
theorem nonempty_homeomorph_crush_reindex {σ : Type} [Finite σ] (e : τ ≃ σ)
    (q : σ → Option (Fin 3)) :
    Nonempty ((crush g (q ∘ e)).space ≃ₜ (crush (g.reindex e) q).space) := by
  let d : Survivor (q ∘ e) ≃ Survivor q := e.subtypeEquiv fun _ => Iff.rfl
  have h : IsCrushing (g.reindex e) q ((crush g (q ∘ e)).reindex d) := fun t a =>
    (isCrushing_crush g (q ∘ e) (d.symm t) a).lift (fun x => ((e x.1.1, x.1.2), x.2)) <| by
      rintro x _ ⟨k, hk, rfl⟩
      exact ⟨k, hk, by simp [TetrahedralGluing.reindex]⟩
  rw [← h.eq (isCrushing_crush _ q)]
  exact (((crush g (q ∘ e)).isIso_reindex d).exists_homeomorph).nonempty.map id

/-- What crushing keeps: the space is a closed 3-manifold, the tetrahedra have coherent signs, and
there are no coverings with a group of order two or three. -/
structure IsStage (g : TetrahedralGluing τ) : Prop where
  /-- The space is a closed 3-manifold. -/
  isClosedManifold : TopManifold.IsClosedManifold 3 g.space
  /-- The tetrahedra have coherent signs. -/
  exists_isSigning : ∃ μ, IsSigning g μ
  /-- Coverings with a group of order two are trivial. -/
  two : HasPotentials (Multiplicative (ZMod 2)) g.space
  /-- Coverings with a group of order three are trivial. -/
  three : HasPotentials (Multiplicative (ZMod 3)) g.space

/-- **One step.** Crushing along a non-trivial normal sphere keeps what is asked of a stage, and the
property that all components are 3-spheres, both ways. It leaves fewer tetrahedra. -/
theorem IsStage.crush (hg : IsStage g) {S : Set g.space} {x : τ × Fin 10 → ℕ}
    (hS : IsNontrivialNormalSphere g S) (hx : g.HasPieceCoordinates S x) :
    let q := polarization fun t k => x (t, (k.natAdd 4).castAdd 3)
    IsStage (NormalSurfaces.crush g q) ∧
      (IsSphereUnion g.space ↔ IsSphereUnion (NormalSurfaces.crush g q).space) ∧
      Nat.card (uncrushed q) < Nat.card τ := by
  let e := Finite.equivFin τ
  obtain ⟨ι, hι, -⟩ := exists_isInclusion_reindex g e
  obtain ⟨y, rfl⟩ : ∃ y : Fin (Nat.card τ) × Fin 10 → ℕ, x = fun p => y (e p.1, p.2) :=
    ⟨fun p => x (e.symm p.1, p.2), by simp⟩
  have hM := hg.isClosedManifold.of_homeomorph ι
  have hrev := (g.reindex e).hasNoReversedEdge_of_isClosedManifold hM
  have hy : IsCrushingSphere (g.reindex e) y := (Crushing.isCrushingSphere_iff hrev).2
    ⟨_, (hι.hasPieceCoordinates_image_iff e.surjective).2 hx,
      hι.isNontrivialNormalSphere_image_iff.2 hS⟩
  have hq : (polarization fun t k => y (e t, (k.natAdd 4).castAdd 3)) = squareTypes y ∘ e := by
    have hk : ∀ k : Fin 3, (k.natAdd 4).castAdd 3 = (⟨k.val + 4, by omega⟩ : Fin 10) := fun k =>
      Fin.ext (add_comm _ _)
    funext t
    simp only [polarization, squareTypes, hk, Function.comp_apply]
  simp only [hq]
  obtain ⟨μ, hμ⟩ := hg.exists_isSigning
  have hμ' := hμ.reindex e
  have hchk : HasExactSmallCocycles (g.reindex e) :=
    ⟨fun _ hc => (hg.two.of_homeomorph ι.symm).isExactCocycle hrev hc,
      fun _ hc => (hg.three.of_homeomorph ι.symm).isExactCocycle hrev hc⟩
  obtain ⟨j⟩ := nonempty_homeomorph_crush_reindex (g := g) e (squareTypes y)
  obtain ⟨hM', hiff⟩ := hy.isClosedManifold_crush_and_iff hM hμ' hchk
  obtain ⟨h2, h3⟩ := CrushedPotentials.hasPotentials_crush hy hM hμ' hchk
  obtain ⟨t, ht⟩ := e.surjective.exists.1 hy.exists_square
  exact ⟨⟨hM'.of_homeomorph j.symm, ⟨_, isSigning_crush hμ⟩, h2.of_homeomorph j,
    h3.of_homeomorph j⟩, ⟨fun H => (hiff.1 (H.of_homeomorph ι)).of_homeomorph j.symm,
      fun H => (hiff.2 (H.of_homeomorph j)).of_homeomorph ι.symm⟩,
    Finite.card_subtype_lt (x := t) ht⟩

/-- The component of a point is the space of a triangulation by numbered tetrahedra. -/
theorem IsStage.exists_component (hg : IsStage g) (v : g.space) :
    ∃ (n : ℕ) (C : TetrahedralGluing (Fin n)) (φ : Fin n → τ) (ι : C.space → g.space),
      IsInclusion C g φ ι ∧ range ι = connectedComponent v ∧ ConnectedSpace C.space ∧
        TopManifold.IsClosedManifold 3 C.space ∧ HasSigns C := by
  let G := g.reindex (Finite.equivFin τ)
  obtain ⟨j, -, hj⟩ : ∃ j : g.space ≃ₜ G.space, _ ∧ _ := exists_isInclusion_reindex g _
  obtain ⟨⟨t, z⟩, hz⟩ := Quot.exists_rep (j v)
  obtain ⟨i, hi⟩ := exists_componentEmb_eq G (r := t) (t := t) fun _ _ => rfl
  have hv : componentMap G t (Quot.mk _ ⟨i, z⟩) = j v := by
    rw [← hz]
    exact congrArg (Quot.mk G.Glued) (Sigma.ext hi HEq.rfl)
  obtain ⟨μ, hμ⟩ := hg.exists_isSigning
  refine ⟨_, _, _, _, hj.comp (isInclusion_componentMap G t), ?_,
    connectedSpace_componentGluing G t,
    isClosedManifold_componentGluing G (hg.isClosedManifold.of_homeomorph j) t,
    hasSigns_componentGluing G ⟨_, hμ.reindex _⟩ t⟩
  rw [range_comp, range_componentMap G t (Quot.mk _ ⟨i, z⟩), hv]
  simpa [connectedComponentIn_univ] using j.symm.image_connectedComponentIn (mem_univ (j v))

/-- **The last stage.** When there are no non-trivial normal spheres, a component is a 3-sphere
exactly when it contains an almost normal sphere. -/
theorem IsStage.exists_almostNormal_iff (hg : IsStage g)
    (hN : ∀ S, ¬ IsNontrivialNormalSphere g S) (v : g.space) :
    (∃ S ⊆ connectedComponent v, g.IsAlmostNormalSurface S ∧ ¬ g.HasParallelTube S ∧
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ↔
      Nonempty (connectedComponent v ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨n, C, φ, ι, hι, hv, hcon, hM, hs⟩ := hg.exists_component v
  have hrev := C.hasNoReversedEdge_of_isClosedManifold hM
  have hlink := forall_normalSphere_isVertexLink_of_find hrev
    (Option.eq_none_iff_forall_ne_some.2 fun l hl => by
      obtain ⟨y, -, hy⟩ := exists_crushingSphere_of_find hrev hs hl
      obtain ⟨S, -, hS⟩ := (Crushing.isCrushingSphere_iff hrev).1 hy
      exact hN _ (hι.isNontrivialNormalSphere_image_iff.2 hS))
  have he : Nonempty (connectedComponent v ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      Nonempty (C.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    rw [← hv]
    exact ⟨fun ⟨e⟩ => ⟨hι.isEmbedding.toHomeomorph.trans e⟩,
      fun ⟨e⟩ => ⟨hι.isEmbedding.toHomeomorph.symm.trans e⟩⟩
  rw [he, ← hv, exists_subset_range_and_iff]
  simp only [hι.isAlmostNormalSurface_image_iff, hι.hasParallelTube_image_iff,
    hι.nonempty_homeomorph_image_iff]
  constructor
  · obtain ⟨μ, hμ⟩ := hs
    exact homeomorph_sphere_of_almostNormal_sphere_proved C hM
      (nonempty_orientation_of_isSigning hM hμ) hlink
  · intro h
    by_cases h2 : ∃ p q : Fin n × Fin 4, C.vertex p.1 p.2 ≠ C.vertex q.1 q.2
    · obtain ⟨p, q, hpq⟩ := h2
      exact exists_almostNormal_sphere_of_two_vertices C hM hpq
    · push Not at h2
      obtain ⟨S, ⟨t, A, B, hA, hS⟩, hS'⟩ :=
        exists_octagonal_sphere_of_homeomorph_sphere C hM hlink h2 h
      exact ⟨S, ⟨t, A, B, .inl hA, hS⟩,
        not_hasParallelTube_of_isOctagonalAlmostNormalSurface ⟨t, A, B, hA, hS⟩, hS'⟩

/-- A normal surface has coordinates. -/
theorem exists_hasPieceCoordinates {S : Set g.space} (hS : g.IsNormalSurface S) :
    ∃ x, g.HasPieceCoordinates S x := by
  obtain ⟨ι, hι, -⟩ := exists_isInclusion_reindex g (Finite.equivFin τ)
  obtain ⟨y, hy, -⟩ :=
    exists_hasPieceCoordinates_of_isNormalSurface (hι.isNormalSurface_image_iff.2 hS)
  exact ⟨_, (hι.hasPieceCoordinates_image_iff (Finite.equivFin τ).surjective).1 hy⟩

/-- What crushing several times keeps. -/
theorem IsStage.of_reflTransGen (hg : IsStage g) {g' : Σ τ : Type, TetrahedralGluing τ}
    (h : Relation.ReflTransGen IsSphereCrushing ⟨τ, g⟩ g') :
    Finite g'.1 ∧ IsStage g'.2 ∧ (IsSphereUnion g.space ↔ IsSphereUnion g'.2.space) := by
  induction h with
  | refl => exact ⟨inferInstance, hg, Iff.rfl⟩
  | tail _ h ih =>
    obtain ⟨_, hb, hi⟩ := ih
    obtain ⟨S, x, h', hS, hx, hc, rfl⟩ := h
    obtain rfl := (Crushing.isCrushing_iff_eq_crush _ _ _).1 hc
    obtain ⟨h1, h2, -⟩ := hb.crush hS hx
    exact ⟨Subtype.finite, h1, hi.trans h2⟩

/-- **The reduction** succeeds exactly when all components are 3-spheres. -/
theorem IsStage.hasSphereReduction_iff (hg : IsStage g) :
    HasSphereReduction g ↔ IsSphereUnion g.space := by
  constructor
  · rintro ⟨g', hg', hN, hS⟩
    obtain ⟨_, h, hi⟩ := hg.of_reflTransGen hg'
    exact hi.2 fun v => (h.exists_almostNormal_iff hN v).1 (hS v)
  · intro h
    induction hn : Nat.card τ using Nat.strong_induction_on generalizing τ with | _ n ih
    by_cases hN : ∃ S, IsNontrivialNormalSphere g S
    · obtain ⟨S, hS⟩ := hN
      obtain ⟨x, hx⟩ := exists_hasPieceCoordinates hS.1
      obtain ⟨h1, h2, h3⟩ := hg.crush hS hx
      obtain ⟨g', hg', h'⟩ := ih _ (hn ▸ h3) h1 (h2.1 h) rfl
      exact ⟨g', .head ⟨S, x, _, hS, hx, isCrushing_crush _ _, rfl⟩ hg', h'⟩
    · push Not at hN
      exact ⟨⟨τ, g⟩, .refl, hN, fun v => (hg.exists_almostNormal_iff hN v).2 (h v)⟩

omit [Finite τ] in
/-- A closed 3-manifold with the homology of the 3-sphere is a stage. -/
theorem isStage_of_hasHomologyOfSphere (hM : TopManifold.IsClosedManifold 3 g.space)
    (hH : AlgebraicTopology.HasHomologyOfSphere ℤ 3 g.space) : IsStage g := by
  obtain ⟨hp, hperf⟩ :=
    FarTopology.SkeinFloer.isPerfect_fundamentalGroup_of_hasHomologyOfSphere (by norm_num) hH
  have := hM.chartedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) g.space
  have : Subsingleton (AlgebraicTopology.singularHomology ℤ 1
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    AlgebraicTopology.subsingleton_singularHomology_sphere one_ne_zero (by norm_num)
  exact ⟨hM, exists_isSigning_of_subsingleton_homology hM (hH 1).some.toEquiv.subsingleton,
    hasPotentials_of_isPerfect hperf, hasPotentials_of_isPerfect hperf⟩

/-- **Casson's algorithm is right**: its answer is that the space is the 3-sphere exactly when it
is. -/
theorem isRecognisedAsSphere_iff (g : TetrahedralGluing τ) :
    IsRecognisedAsSphere g ↔ Nonempty (g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have key (hM : TopManifold.IsClosedManifold 3 g.space)
      (hH : AlgebraicTopology.HasHomologyOfSphere ℤ 3 g.space) :
      HasSphereReduction g ↔ Nonempty (g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    have := (FarTopology.SkeinFloer.isPerfect_fundamentalGroup_of_hasHomologyOfSphere
      (by norm_num) hH).1
    rw [(isStage_of_hasHomologyOfSphere hM hH).hasSphereReduction_iff,
      isSphereUnion_iff_of_connectedSpace]
  refine ⟨fun ⟨hM, hH, h⟩ => (key hM hH).1 h, fun ⟨e⟩ => ?_⟩
  have hM := (TopManifold.isClosedManifold_sphere 3).of_homeomorph e.symm
  have hH : AlgebraicTopology.HasHomologyOfSphere ℤ 3 g.space := fun n =>
    ⟨(((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso
        (TopCat.isoOfHomeo (X := TopCat.of g.space) (Y := TopCat.of _) e)).toLinearEquiv⟩
  exact ⟨hM, hH, (key hM hH).2 ⟨e⟩⟩

/-- **The program and Casson's algorithm** give the same answer for every triangulation of a closed
3-manifold. -/
theorem recogniseSphere_iff {n : ℕ} (g : TetrahedralGluing (Fin n))
    (hM : TopManifold.IsClosedManifold 3 g.space) :
    recogniseSphere g.numberList = true ↔ IsRecognisedAsSphere g :=
  (NormalSurfaces.recogniseSphere_iff isSoundStep
    ⟨@homeomorph_sphere_of_almostNormal_sphere_proved, fun g _ hM _ hN hv h =>
      exists_octagonal_sphere_of_homeomorph_sphere g hM hN hv h⟩ g hM).trans
    (isRecognisedAsSphere_iff g).symm

end Published3.Links.SphereRecognition
