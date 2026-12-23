/-
First properties of incompressible subsets, and the link with essential discs.
-/
import Canon.Manifold3.Incompressible
import Canon.Lemmas.Manifold3.LoopContractible
import Canon.Manifold3.EssentialDisc
import Canon.Lemmas.Topology.DiscCone
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.CurveSystem
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Compressing discs, essential discs and simply connected subsets

* `Manifold3.isLoopContractible_of_forall_nullhomotopic`: in a subset all of whose loops are
  null-homotopic, the boundary loop of every compressing disc is null-homotopic (discs, spheres).
* `Manifold3.isPi1Injective_of_simplyConnectedSpace`: a simply connected subset is π₁-injective.
* `Manifold3.IsEssentialDiscRel B D`: a compressing disc for an arbitrary subset `B`, that is, a
  disc properly embedded relative to `B` whose boundary circle is not null-homotopic in `B`.
* `Manifold3.not_isLoopContractible_of_isEssentialDiscRel`: an essential disc of a pair
  `(X, B)` is a compressing disc for `B`.
* `Manifold3.IsProperDiscRel.isCompact`, `.nonempty_homeomorph`, `.boundsDisk_inter`,
  `.isSimpleClosedCurve_preimage`, `.not_subset`, `.inter_nonempty`: a properly embedded disc is
  a compact copy of the closed disc that meets the boundary in a simple closed curve, which
  bounds the disc in the ambient space.
* `Manifold3.IsEssentialDiscRel.not_boundsDisk`: the boundary of an essential disc bounds no disc
  in the boundary of the ambient space; `Manifold3.not_isEssentialDiscRel_of_simplyConnectedSpace`:
  a pair with simply connected boundary, such as a ball, has no essential disc.
* `Manifold3.isProperDiscRel_image_iff`, `Manifold3.isEssentialDiscRel_image_iff`: invariance
  under homeomorphisms of the ambient space.
* `Manifold3.isProperDisc_iff_of_boundary_eq`, `Manifold3.isEssentialDisc_iff_of_boundary_eq`:
  the notions `Manifold3.IsProperDisc`, `Manifold3.IsEssentialDisc` read at the boundary of the
  ambient space as a topological 3-manifold, whenever that boundary is known;
  `Manifold3.isEssentialDisc_of_rel`: a compressing disc for the boundary is an essential disc,
  since a curve that bounds a disc is null-homotopic;
  `Manifold3.isProperDisc_image_iff`, `Manifold3.isEssentialDisc_image_iff`: they are invariant
  under homeomorphisms;
  `Manifold3.isLoopIncompressible_boundary_iff_not_exists_isEssentialDisc`: the boundary
  satisfies the loop condition exactly when there is no essential disc.
* `Manifold3.IsLoopIncompressible.isLoopContractible`,
  `Manifold3.IsLoopContractible.isLoopIncompressible`: the loop condition gives its homotopy
  form, and the homotopy form gives the loop condition on a subset in which every contractible
  simple closed curve bounds a disc.
-/

open Topology

namespace Manifold3

/-- The boundary circle of a disc `d` with `d ⁻¹' S = ∂D²` is mapped into `S`. -/
theorem apply_toClosedBall_mem {M : Type*} {S : Set M} (d : Metric.closedBall (0 : ℂ) 1 → M)
    (hS : d ⁻¹' S = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) (u : Circle) :
    d (Circle.toClosedBall u) ∈ S := by
  have h : Circle.toClosedBall u ∈ d ⁻¹' S := by
    rw [hS]
    exact Circle.norm_coe u
  exact h

variable {M : Type*} [TopologicalSpace M]

/-- The boundary circle of a disc `d` that meets `S` exactly along its boundary circle, as a
loop in `S`. -/
noncomputable def boundaryLoop {S : Set M} (d : Metric.closedBall (0 : ℂ) 1 → M)
    (hd : Continuous d) (hS : d ⁻¹' S = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) :
    C(Circle, S) where
  toFun u := ⟨d (Circle.toClosedBall u), apply_toClosedBall_mem d hS u⟩
  continuous_toFun :=
    (hd.comp Circle.toClosedBall.continuous).subtype_mk (apply_toClosedBall_mem d hS)

theorem boundaryLoop_coe {S : Set M} (d : Metric.closedBall (0 : ℂ) 1 → M)
    (hd : Continuous d) (hS : d ⁻¹' S = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) (u : Circle) :
    (boundaryLoop d hd hS u : M) = d (Circle.toClosedBall u) := rfl

/-- The boundary loop of an embedded disc is an embedding of the circle. -/
theorem isEmbedding_boundaryLoop {S : Set M} {d : Metric.closedBall (0 : ℂ) 1 → M}
    (hd : IsEmbedding d) (hS : d ⁻¹' S = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) :
    IsEmbedding (boundaryLoop d hd.continuous hS) := by
  refine IsEmbedding.of_comp (boundaryLoop d hd.continuous hS).continuous
    continuous_subtype_val ?_
  exact hd.comp Circle.isEmbedding_toClosedBall

/-- The boundary loop of a disc `d` meeting `S` in its boundary circle runs over the points of
`S` that lie on the disc. -/
theorem range_boundaryLoop {S : Set M} (d : Metric.closedBall (0 : ℂ) 1 → M)
    (hd : Continuous d) (hS : d ⁻¹' S = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) :
    Set.range (boundaryLoop d hd hS) = (Subtype.val : S → M) ⁻¹' Set.range d := by
  ext s
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨Circle.toClosedBall u, rfl⟩
  · rintro ⟨z, hz⟩
    have hzS : z ∈ d ⁻¹' S := by
      change d z ∈ S
      rw [hz]
      exact s.2
    rw [hS] at hzS
    refine ⟨Circle.ofNormOne z hzS, Subtype.ext ?_⟩
    rw [boundaryLoop_coe, Circle.toClosedBall_ofNormOne, hz]

/-- If the boundary loop of `d` is null-homotopic in `S`, it extends to a map of the disc into
`S`. -/
theorem exists_extension_of_nullhomotopic_boundaryLoop {S : Set M}
    (d : Metric.closedBall (0 : ℂ) 1 → M) (hd : Continuous d)
    (hS : d ⁻¹' S = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) (h : (boundaryLoop d hd hS).Nullhomotopic) :
    ∃ g : Metric.closedBall (0 : ℂ) 1 → M, Continuous g ∧ Set.range g ⊆ S ∧
      ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g z = d z := by
  obtain ⟨G, hG⟩ := Circle.exists_extension_closedBall_of_nullhomotopic h
  refine ⟨fun z => (G z : M), continuous_subtype_val.comp G.continuous, ?_, fun z hz => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact (G z).2
  · change (G z : M) = d z
    rw [← Circle.toClosedBall_ofNormOne z hz, hG, boundaryLoop_coe]

/-- The boundary loop of a disc `d` meeting `S` in its boundary circle runs over the boundary
circle of the disc, seen as a subset of `S`. -/
theorem range_boundaryLoop_eq_preimage_image {S : Set M} (d : Metric.closedBall (0 : ℂ) 1 → M)
    (hd : Continuous d) (hS : d ⁻¹' S = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) :
    Set.range (boundaryLoop d hd hS) =
      (Subtype.val : S → M) ⁻¹' (d '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) := by
  rw [range_boundaryLoop]
  ext s
  constructor
  · rintro ⟨z, hz⟩
    have hzS : z ∈ d ⁻¹' S := by
      change d z ∈ S
      rw [hz]
      exact s.2
    rw [hS] at hzS
    exact ⟨z, hzS, hz⟩
  · rintro ⟨z, -, hz⟩
    exact ⟨z, hz⟩

/-- If the boundary loop of a disc `d` extends to a map of the disc into `S`, it is
null-homotopic in `S`. -/
theorem nullhomotopic_boundaryLoop_of_extension {S : Set M}
    {d : Metric.closedBall (0 : ℂ) 1 → M} (hd : Continuous d)
    (hS : d ⁻¹' S = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1})
    {g : Metric.closedBall (0 : ℂ) 1 → M} (hg : Continuous g) (hgS : Set.range g ⊆ S)
    (hgd : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g z = d z) :
    (boundaryLoop d hd hS).Nullhomotopic := by
  let G : C(Metric.closedBall (0 : ℂ) 1, S) :=
    ⟨fun z => ⟨g z, hgS (Set.mem_range_self z)⟩, hg.subtype_mk _⟩
  have e : boundaryLoop d hd hS = G.comp Circle.toClosedBall := by
    ext u
    change d (Circle.toClosedBall u) = g (Circle.toClosedBall u)
    exact (hgd _ (Circle.norm_coe u)).symm
  rw [e]
  exact Circle.nullhomotopic_of_extends_closedBall G

/-- **The loop condition gives its homotopy form.** If the boundary circle of every compressing
disc of `S` bounds a disc in `S`, then the boundary loop of every compressing disc extends to a
map of the disc into `S`: a curve that bounds a disc is null-homotopic. -/
theorem IsLoopIncompressible.isLoopContractible {S : Set M} (h : IsLoopIncompressible S) :
    IsLoopContractible S := by
  intro d hd hS
  obtain ⟨γ, hγ, hγr, hγn⟩ := (h d hd hS).isContractibleCurve
  exact exists_extension_of_nullhomotopic_boundaryLoop d hd.continuous hS
    (Circle.nullhomotopic_of_range_eq hγ (isEmbedding_boundaryLoop hd hS)
      (by rw [hγr, range_boundaryLoop_eq_preimage_image]) hγn)

/-- **The homotopy form gives the loop condition on a surface.** Let `S` be a subset in which
every contractible simple closed curve bounds a disc, as on a surface.  If the boundary loop of
every compressing disc of `S` is null-homotopic in `S`, then the boundary circle of every
compressing disc bounds a disc in `S`. -/
theorem IsLoopContractible.isLoopIncompressible {S : Set M} (h : IsLoopContractible S)
    (hS : ∀ C : Set S, Surface.IsContractibleCurve C → Surface.BoundsDisk C) :
    IsLoopIncompressible S := by
  intro d hd hpre
  obtain ⟨g, hg, hgS, hgd⟩ := h d hd hpre
  exact hS _ ⟨boundaryLoop d hd.continuous hpre, isEmbedding_boundaryLoop hd hpre,
    range_boundaryLoop_eq_preimage_image d hd.continuous hpre,
    nullhomotopic_boundaryLoop_of_extension hd.continuous hpre hg hgS hgd⟩

/-- A subset in which every loop is null-homotopic satisfies the loop condition in its homotopy
form: this is why spheres and discs are set aside when the word incompressible is used. -/
theorem isLoopContractible_of_forall_nullhomotopic {S : Set M}
    (h : ∀ γ : C(Circle, S), γ.Nullhomotopic) : IsLoopContractible S := fun d hd hS =>
  exists_extension_of_nullhomotopic_boundaryLoop d hd.continuous hS (h _)

/-- A contractible subset is incompressible. -/
theorem isLoopContractible_of_contractibleSpace {S : Set M} [ContractibleSpace S] :
    IsLoopContractible S :=
  isLoopContractible_of_forall_nullhomotopic Circle.nullhomotopic_of_contractibleSpace

/-- A simply connected subset is π₁-injective: its fundamental groups are trivial. -/
theorem isPi1Injective_of_simplyConnectedSpace {S : Set M} [SimplyConnectedSpace S] :
    IsPi1Injective S := by
  intro x a b _
  exact Subsingleton.elim a b

/-- `D` is a compressing disc of the subset `B` of the space `X`: a disc properly embedded
relative to `B` whose boundary circle `D ∩ B`, seen in the subspace `B`, is not a contractible
curve.  For the boundary of `X` such a disc is an essential disc (`Manifold3.IsEssentialDisc`),
whose boundary circle is asked to bound no disc in the boundary. -/
def IsEssentialDiscRel (B D : Set M) : Prop :=
  IsProperDiscRel B D ∧ ¬ Surface.IsContractibleCurve (X := B) (Subtype.val ⁻¹' D)

/-- An essential disc of the pair `(X, B)` compresses `B`: its boundary circle is not
null-homotopic in `B`, so `B` is not incompressible in `X`. -/
theorem not_isLoopContractible_of_isEssentialDiscRel {B D : Set M} (h : IsEssentialDiscRel B D) :
    ¬ IsLoopContractible B := by
  obtain ⟨⟨f, hf, hfD, hfB⟩, hcurve⟩ := h
  intro hB
  obtain ⟨g, hg, hgB, hgf⟩ := hB f hf hfB
  apply hcurve
  refine ⟨boundaryLoop f hf.continuous hfB, isEmbedding_boundaryLoop hf hfB, ?_, ?_⟩
  · rw [range_boundaryLoop, hfD]
  · let G : C(Metric.closedBall (0 : ℂ) 1, B) :=
      ⟨fun z => ⟨g z, hgB (Set.mem_range_self z)⟩, hg.subtype_mk _⟩
    have e : boundaryLoop f hf.continuous hfB = G.comp Circle.toClosedBall := by
      ext u
      change f (Circle.toClosedBall u) = g (Circle.toClosedBall u)
      exact (hgf _ (Circle.norm_coe u)).symm
    rw [e]
    exact Circle.nullhomotopic_of_extends_closedBall G

/-! ### Properly embedded discs -/

/-- A properly embedded disc is compact. -/
theorem IsProperDiscRel.isCompact {B D : Set M} (h : IsProperDiscRel B D) : IsCompact D := by
  obtain ⟨f, hf, rfl, -⟩ := h
  exact isCompact_range hf.continuous

/-- A properly embedded disc is homeomorphic to the closed unit disc. -/
theorem IsProperDiscRel.nonempty_homeomorph {B D : Set M} (h : IsProperDiscRel B D) :
    Nonempty (D ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨f, hf, rfl, -⟩ := h
  exact ⟨hf.toHomeomorph.symm⟩

/-- The points of a properly embedded disc on the boundary form a curve that bounds a disc in
the ambient space: the disc itself. -/
theorem IsProperDiscRel.boundsDisk_inter {B D : Set M} (h : IsProperDiscRel B D) :
    Surface.BoundsDisk (D ∩ B) := by
  obtain ⟨f, hf, rfl, hB⟩ := h
  refine ⟨f, hf, ?_⟩
  rw [← hB, Set.image_preimage_eq_range_inter]

/-- A properly embedded disc meets the boundary in a simple closed curve. -/
theorem IsProperDiscRel.isSimpleClosedCurve_inter {B D : Set M} (h : IsProperDiscRel B D) :
    Surface.IsSimpleClosedCurve (D ∩ B) :=
  h.boundsDisk_inter.isSimpleClosedCurve

/-- The boundary curve of a properly embedded disc is contractible in the ambient space. -/
theorem IsProperDiscRel.isContractibleCurve_inter {B D : Set M} (h : IsProperDiscRel B D) :
    Surface.IsContractibleCurve (D ∩ B) :=
  h.boundsDisk_inter.isContractibleCurve

/-- Seen inside the boundary, the trace of a properly embedded disc is a simple closed curve. -/
theorem IsProperDiscRel.isSimpleClosedCurve_preimage {B D : Set M} (h : IsProperDiscRel B D) :
    Surface.IsSimpleClosedCurve (X := B) (Subtype.val ⁻¹' D) := by
  obtain ⟨f, hf, rfl, hB⟩ := h
  exact ⟨boundaryLoop f hf.continuous hB, isEmbedding_boundaryLoop hf hB,
    range_boundaryLoop f hf.continuous hB⟩

/-- A properly embedded disc has a point off the boundary: the image of the centre. -/
theorem IsProperDiscRel.nonempty_diff {B D : Set M} (h : IsProperDiscRel B D) : (D \ B).Nonempty := by
  obtain ⟨f, -, rfl, hB⟩ := h
  refine ⟨f ⟨0, Metric.mem_closedBall_self zero_le_one⟩, Set.mem_range_self _, fun h0 => ?_⟩
  have h1 : (⟨0, Metric.mem_closedBall_self zero_le_one⟩ : Metric.closedBall (0 : ℂ) 1) ∈
      f ⁻¹' B := h0
  rw [hB] at h1
  have h2 : ‖(0 : ℂ)‖ = 1 := h1
  simp at h2

/-- A properly embedded disc does not lie in the boundary. -/
theorem IsProperDiscRel.not_subset {B D : Set M} (h : IsProperDiscRel B D) : ¬ D ⊆ B := by
  obtain ⟨x, hxD, hxB⟩ := h.nonempty_diff
  exact fun hDB => hxB (hDB hxD)

/-- A properly embedded disc reaches the boundary. -/
theorem IsProperDiscRel.inter_nonempty {B D : Set M} (h : IsProperDiscRel B D) : (D ∩ B).Nonempty := by
  obtain ⟨f, -, rfl, hB⟩ := h
  have h1 : (⟨1, by simp⟩ : Metric.closedBall (0 : ℂ) 1) ∈ f ⁻¹' B := by
    rw [hB]
    change ‖(1 : ℂ)‖ = 1
    simp
  exact ⟨_, Set.mem_range_self _, h1⟩

/-- The image of a properly embedded disc under a homeomorphism of the ambient space is properly
embedded with respect to the image of the boundary. -/
theorem IsProperDiscRel.image {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N) {B D : Set M}
    (h : IsProperDiscRel B D) : IsProperDiscRel (e '' B) (e '' D) := by
  obtain ⟨f, hf, rfl, hB⟩ := h
  refine ⟨e ∘ f, e.isEmbedding.comp hf, Set.range_comp e f, ?_⟩
  rw [Set.preimage_comp, e.injective.preimage_image, hB]

/-- Being a properly embedded disc is invariant under homeomorphisms of the ambient space. -/
theorem isProperDiscRel_image_iff {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N) {B D : Set M} :
    IsProperDiscRel (e '' B) (e '' D) ↔ IsProperDiscRel B D := by
  refine ⟨fun h => ?_, IsProperDiscRel.image e⟩
  have h' := h.image e.symm
  rwa [← Set.image_comp, ← Set.image_comp, e.symm_comp_self, Set.image_id, Set.image_id] at h'

/-! ### Essential discs -/

/-- An essential disc is properly embedded. -/
theorem IsEssentialDiscRel.isProperDiscRel {B D : Set M} (h : IsEssentialDiscRel B D) :
    IsProperDiscRel B D :=
  h.1

/-- The boundary curve of an essential disc does not bound a disc in the boundary of the ambient
space. -/
theorem IsEssentialDiscRel.not_boundsDisk {B D : Set M} (h : IsEssentialDiscRel B D) :
    ¬ Surface.BoundsDisk (X := B) (Subtype.val ⁻¹' D) := fun hb =>
  h.2 hb.isContractibleCurve

/-- A pair whose boundary is simply connected, such as a ball with its boundary sphere, has no
essential disc. -/
theorem not_isEssentialDiscRel_of_simplyConnectedSpace {B D : Set M} [SimplyConnectedSpace B] :
    ¬ IsEssentialDiscRel B D := fun h =>
  h.2 (Surface.CurveSystem.isContractibleCurve_of_simplyConnectedSpace
    h.1.isSimpleClosedCurve_preimage)

/-- A homeomorphism of the ambient space carries the trace of a set on `B` to the trace of its
image on the image of `B`. -/
theorem image_homeomorph_preimage_val {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N)
    (B D : Set M) :
    (e.image B) '' ((Subtype.val : B → M) ⁻¹' D) = (Subtype.val : (e '' B) → N) ⁻¹' (e '' D) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hxD, hxy⟩
    have hxB : x ∈ B := by
      obtain ⟨b, hb, hby⟩ := y.2
      rw [← hxy] at hby
      rwa [← e.injective hby]
    exact ⟨⟨x, hxB⟩, hxD, Subtype.ext hxy⟩

/-- The image of an essential disc under a homeomorphism of the ambient space is essential with
respect to the image of the boundary. -/
theorem IsEssentialDiscRel.image {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N) {B D : Set M}
    (h : IsEssentialDiscRel B D) : IsEssentialDiscRel (e '' B) (e '' D) := by
  refine ⟨h.1.image e, fun hc => h.2 ?_⟩
  rw [← image_homeomorph_preimage_val] at hc
  exact (Surface.isContractibleCurve_image_homeomorph (e.image B) _).1 hc

/-- Being an essential disc is invariant under homeomorphisms of the ambient space. -/
theorem isEssentialDiscRel_image_iff {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N) {B D : Set M} :
    IsEssentialDiscRel (e '' B) (e '' D) ↔ IsEssentialDiscRel B D := by
  refine ⟨fun h => ?_, IsEssentialDiscRel.image e⟩
  have h' := h.image e.symm
  rwa [← Set.image_comp, ← Set.image_comp, e.symm_comp_self, Set.image_id, Set.image_id] at h'

/-! ### Discs relative to the boundary of the ambient space -/

/-- A properly embedded disc is a disc properly embedded relative to the boundary of the ambient
space. -/
theorem isProperDisc_iff_rel {D : Set M} :
    IsProperDisc D ↔ IsProperDiscRel (TopManifold.boundary 3 M) D :=
  Iff.rfl

/-- A properly embedded disc is a disc properly embedded relative to the boundary of the ambient
space, whenever that boundary is known. -/
theorem isProperDisc_iff_of_boundary_eq {B D : Set M} (hB : TopManifold.boundary 3 M = B) :
    IsProperDisc D ↔ IsProperDiscRel B D := by
  subst hB
  rfl

/-- A properly embedded disc whose boundary circle is not null-homotopic in the boundary of the
ambient space is an essential disc: a curve that bounds a disc is null-homotopic. -/
theorem isEssentialDisc_of_rel {D : Set M}
    (h : IsEssentialDiscRel (TopManifold.boundary 3 M) D) : IsEssentialDisc D :=
  ⟨h.1, h.not_boundsDisk⟩

/-- A disc that is essential relative to the boundary of the ambient space is an essential disc,
whenever that boundary is known. -/
theorem isEssentialDisc_of_rel_of_boundary_eq {B D : Set M} (hB : TopManifold.boundary 3 M = B)
    (h : IsEssentialDiscRel B D) : IsEssentialDisc D := by
  subst hB
  exact isEssentialDisc_of_rel h

/-- An essential disc is a disc properly embedded relative to the boundary of the ambient space
whose boundary circle bounds no disc in that boundary, whenever that boundary is known. -/
theorem isEssentialDisc_iff_of_boundary_eq {B D : Set M} (hB : TopManifold.boundary 3 M = B) :
    IsEssentialDisc D ↔
      IsProperDiscRel B D ∧ ¬ Surface.BoundsDisk (X := B) (Subtype.val ⁻¹' D) := by
  subst hB
  rfl

/-- Being a properly embedded disc is invariant under homeomorphisms. -/
theorem isProperDisc_image_iff {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N) {D : Set M} :
    IsProperDisc (e '' D) ↔ IsProperDisc D := by
  rw [isProperDisc_iff_rel, isProperDisc_iff_rel, ← TopManifold.image_boundary e,
    isProperDiscRel_image_iff]

/-- Being an essential disc is invariant under homeomorphisms. -/
theorem isEssentialDisc_image_iff {N : Type*} [TopologicalSpace N] (e : M ≃ₜ N) {D : Set M} :
    IsEssentialDisc (e '' D) ↔ IsEssentialDisc D := by
  rw [isEssentialDisc_iff_of_boundary_eq (TopManifold.image_boundary e).symm,
    isProperDiscRel_image_iff, ← image_homeomorph_preimage_val,
    Surface.boundsDisk_image_homeomorph]
  rfl

/-- The boundary of the ambient space satisfies the loop condition exactly when the space has no
essential disc: both say that the boundary circle of every properly embedded disc bounds a disc
in the boundary. -/
theorem isLoopIncompressible_boundary_iff_not_exists_isEssentialDisc :
    IsLoopIncompressible (TopManifold.boundary 3 M) ↔ ¬ ∃ D : Set M, IsEssentialDisc D := by
  constructor
  · rintro h ⟨D, ⟨f, hf, rfl, hfB⟩, hD⟩
    apply hD
    have hb := h f hf hfB
    rwa [← range_boundaryLoop_eq_preimage_image f hf.continuous hfB, range_boundaryLoop] at hb
  · intro h d hd hdB
    by_contra hno
    refine h ⟨Set.range d, ⟨d, hd, rfl, hdB⟩, ?_⟩
    rwa [← range_boundaryLoop d hd.continuous hdB, range_boundaryLoop_eq_preimage_image]

/-- If the ambient space has no essential disc, its boundary satisfies the loop condition. -/
theorem isLoopIncompressible_boundary_of_not_exists_isEssentialDisc
    (h : ¬ ∃ D : Set M, IsEssentialDisc D) : IsLoopIncompressible (TopManifold.boundary 3 M) :=
  isLoopIncompressible_boundary_iff_not_exists_isEssentialDisc.2 h

end Manifold3
