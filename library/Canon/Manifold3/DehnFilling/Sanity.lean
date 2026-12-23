/-
Tests for Dehn filling.
-/
import Canon.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFillingUnique
import Canon.Lemmas.Manifold3.DehnFillingExists
import Canon.Lemmas.Manifold3.DehnFillingSlope
import Canon.Lemmas.Manifold3.DehnFillingBoundary
import Canon.Lemmas.Manifold3.DehnFillingHausdorff
import Canon.Lemmas.Manifold3.DehnFillingManifold
import Canon.Lemmas.Manifold3.DehnFillingAnnulus
import Canon.Lemmas.Manifold3.AnnulusOuterFilling
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Torus.CircleCurve
import Canon.Lemmas.Topology.SphereDouble
import Canon.Lemmas.Topology.CliffordSplitting
import Canon.Lemmas.Topology.GluedSpace
import Canon.Lemmas.Topology.SolidTorusRadial
import Canon.Lemmas.Topology.NotHomeomorph
import Canon.Lemmas.Surgery.UnknotFilling
import Canon.Manifold3.LensSpace
import Canon.Surgery.Witnesses.UnknotLensSpace
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for `Manifold3.IsDehnFilling`

* First properties: the space that is filled is a 3-manifold and the tori are connected
  components of its boundary, for which it is enough that they lie in the boundary; the empty
  filling, invariance under homeomorphisms and reindexing, the slope curves are simple closed
  curves on the tori, the tori are closed, pairwise disjoint and homeomorphic to `S¹ × S¹`, each
  slope curve bounds an embedded disc in the filled space, the filled space is a Hausdorff
  3-manifold whose boundary is the part of the boundary of `N` that is not filled, compactness
  and connectedness pass to it, Dehn filling is the inverse of drilling out a solid torus,
  filling along several tori is filling along one after the other.
* Slopes, uniqueness and existence: the filled space is determined up to homeomorphism, and it
  only depends on the images of the slope curves and on their isotopy classes on the tori; for
  a torus embedded in the boundary it is the space obtained by gluing a solid torus to `N` along
  the torus; a filling exists exactly for pairwise disjoint tori embedded in the boundary of a
  3-manifold, and on a parametrised torus the curve `u ↦ (u ^ p, u ^ q)` is a slope exactly for
  coprime `p`, `q`; the slope curves are essential on the tori; a torus with a collar in `N` is
  two-sided in the filled space.
* Examples and values: the solid torus filled along its meridian is `S² × S¹`, filled along its
  longitude it is the three-sphere, and neither is the other; the exterior of the unknot of the
  three-sphere filled along its longitude is `S¹ × S²`; the thickened torus filled along both
  boundary tori, once around the hole and once along it, is the three-sphere, and filled along
  one of them, with any slope, it is the solid torus; the solid torus
  filled along the curve `u ↦ (u ^ (-q), u ^ p)` is the lens space `L(p, q)`, its fundamental
  group is cyclic of order `p`, and it is the three-sphere only for `p = 1`.
* Non-examples: a circle in place of a torus, a surface and a space with an isolated point in
  place of a 3-manifold, a torus in the interior of the manifold, a constant curve, a curve off
  the torus, two solid tori attached along the same torus, the solid torus as its own filling, a
  space with a further component.
-/

namespace Manifold3

open Set Metric Topology
open scoped NNReal

section Properties

variable {ι : Type*} [Finite ι] {N : Type*} [TopologicalSpace N] {T : ι → Set N}
  {c : ι → Circle → N} {M : Type*} [TopologicalSpace M]

/-- Degenerate case. With no torus to fill along, the Dehn fillings of a 3-manifold `N` are
exactly the spaces homeomorphic to `N`, and a space that is not a 3-manifold has none. -/
theorem isDehnFilling_iff_nonempty_homeomorph_of_isEmpty [IsEmpty ι] :
    IsDehnFilling N T c M ↔ TopManifold.IsTopologicalManifold 3 N ∧ Nonempty (N ≃ₜ M) := by
  constructor
  · rintro ⟨hN, -, j, g, hj, -, -, hcov, -⟩
    have hsurj : Function.Surjective j := by
      rw [← Set.range_eq_univ]
      simpa using hcov
    exact ⟨hN, ⟨hj.isEmbedding.toHomeomorphOfSurjective hsurj⟩⟩
  · rintro ⟨hN, ⟨e⟩⟩
    refine ⟨hN, fun i => isEmptyElim i, e, fun i => isEmptyElim i, e.isClosedEmbedding,
      fun i => isEmptyElim i, fun i => isEmptyElim i, ?_, fun i => isEmptyElim i,
      fun i => isEmptyElim i, fun i => isEmptyElim i⟩
    simp [e.surjective.range_eq]

/-- Property. Being a Dehn filling with given tori and slopes only depends on the homeomorphism
type of the filled space. -/
theorem isDehnFilling_congr_right {M' : Type*} [TopologicalSpace M'] (f : M ≃ₜ M') :
    IsDehnFilling N T c M ↔ IsDehnFilling N T c M' :=
  ⟨fun h => h.of_homeomorph_right f, fun h => h.of_homeomorph_right f.symm⟩

/-- Uniqueness. The filled space is determined up to homeomorphism by the tori and the slope
curves: if `M` is a Dehn filling of `N` along `T`, `c`, then the Dehn fillings of `N` along `T`,
`c` are exactly the spaces homeomorphic to `M`. -/
theorem IsDehnFilling.iff_nonempty_homeomorph {M' : Type*} [TopologicalSpace M']
    (h : IsDehnFilling N T c M) : IsDehnFilling N T c M' ↔ Nonempty (M ≃ₜ M') :=
  ⟨fun h' => h.nonempty_homeomorph h', fun ⟨e⟩ => h.of_homeomorph_right e⟩

/-- Property. A homeomorphism of the space that is filled carries the tori and the slope curves
along: the fillings of `N` along `T`, `c` are the fillings of a homeomorphic copy along the
images of the tori and of the curves. -/
theorem isDehnFilling_image_iff {N' : Type*} [TopologicalSpace N'] (e : N ≃ₜ N') :
    IsDehnFilling N' (fun i => e '' T i) (fun i u => e (c i u)) M ↔ IsDehnFilling N T c M := by
  refine ⟨fun h => ?_, fun h => h.of_homeomorph e⟩
  have h' := h.of_homeomorph e.symm
  have hT : (fun i => e.symm '' (e '' T i)) = T := by
    funext i
    rw [← Set.image_comp]
    simp
  have hc : (fun i u => e.symm (e (c i u))) = c := by
    funext i u
    simp
  rwa [hT, hc] at h'

/-- Property. The tori and their slope curves may be reindexed. -/
theorem IsDehnFilling.reindex {κ : Type*} [Finite κ] (σ : κ ≃ ι) (h : IsDehnFilling N T c M) :
    IsDehnFilling N (fun k => T (σ k)) (fun k => c (σ k)) M := by
  obtain ⟨hN, hT, j, g, hj, hg, hdis, hcov, hint, hbd, hmer⟩ := h
  refine ⟨hN, fun k => hT _, j, fun k => g (σ k), hj, fun k => hg _,
    fun i k hik => hdis _ _ (σ.injective.ne hik), ?_, fun k => hint _, fun k => hbd _,
    fun k u => hmer _ u⟩
  rw [← hcov]
  congr 1
  exact σ.surjective.iUnion_comp (fun i => Set.range (g i))

/-- Property. For a 3-manifold `N` and subsets `T i` of its boundary, the Dehn fillings are the
spaces obtained by attaching solid tori to `N` along the `T i`: that the `T i` are whole
components of the boundary is then automatic. -/
theorem isDehnFilling_iff_subset_boundary :
    IsDehnFilling N T c M ↔ TopManifold.IsTopologicalManifold 3 N ∧
      (∀ i, T i ⊆ TopManifold.boundary 3 N) ∧ ∃ j : N → M, IsDehnFillingVia j T c :=
  ⟨fun h => ⟨h.isTopologicalManifold, h.subset_boundary, h.exists_via⟩,
    fun ⟨hN, hT, _, hj⟩ => hj.isDehnFilling_of_subset_boundary hN hT⟩

/-- Property. Each torus of a Dehn filling is connected. -/
theorem IsDehnFilling.isConnected_torus (h : IsDehnFilling N T c M) (i : ι) :
    IsConnected (T i) := by
  obtain ⟨x, hx, hTx⟩ := h.exists_eq_component i
  rw [hTx]
  exact isConnected_connectedComponentIn_iff.2 hx

/-- Property. Each torus of a Dehn filling is a whole component of the boundary of `N`: a
connected subset of the boundary that contains the torus is the torus. -/
theorem IsDehnFilling.eq_torus_of_isPreconnected (h : IsDehnFilling N T c M) (i : ι) {S : Set N}
    (hS : IsPreconnected S) (hSb : S ⊆ TopManifold.boundary 3 N) (hTS : T i ⊆ S) : S = T i := by
  obtain ⟨x, hx, hTx⟩ := h.exists_eq_component i
  have hxS : x ∈ S := hTS (hTx ▸ mem_connectedComponentIn hx)
  exact (hTx ▸ hS.subset_connectedComponentIn hxS hSb).antisymm hTS

/-- Property. Each slope curve of a Dehn filling is a simple closed curve on its torus: it is
continuous and injective, and its values lie in the torus. -/
theorem IsDehnFilling.curve (h : IsDehnFilling N T c M) (i : ι) :
    Continuous (c i) ∧ Function.Injective (c i) ∧ ∀ u, c i u ∈ T i := by
  obtain ⟨-, -, j, g, hj, hg, hdis, hcov, hint, hbd, hmer⟩ := h
  have hm : Continuous solidTorusMeridian := by
    unfold solidTorusMeridian
    fun_prop
  have hmi : Function.Injective solidTorusMeridian := by
    intro u v huv
    have := congrArg (fun x : Metric.closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ)) huv
    exact Subtype.ext this
  have hcomp : j ∘ c i = g i ∘ solidTorusMeridian := by
    funext u; exact (hmer i u).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hj.isEmbedding.continuous_iff, hcomp]
    exact (hg i).continuous.comp hm
  · have : Function.Injective (j ∘ c i) := by
      rw [hcomp]; exact (hg i).injective.comp hmi
    exact Function.Injective.of_comp this
  · intro u
    have hmem : j (c i u) ∈ j '' T i := by
      rw [← hbd i, ← hmer i u]
      refine Set.mem_image_of_mem _ ?_
      exact Circle.norm_coe u
    obtain ⟨x, hx, hxe⟩ := hmem
    rwa [← hj.injective hxe]

/-- Property. The subsets along which a Dehn filling is made are tori: each is homeomorphic to
`S¹ × S¹`. -/
theorem IsDehnFilling.nonempty_homeomorph_torus (h : IsDehnFilling N T c M) (i : ι) :
    Nonempty (T i ≃ₜ Circle × Circle) := by
  obtain ⟨-, -, j, g, hj, hg, hdis, hcov, hint, hbd, hmer⟩ := h
  have e1 : T i ≃ₜ j '' T i := hj.isEmbedding.homeomorphImage (T i)
  have e2 : {x : Metric.closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1} ≃ₜ
      g i '' {x | ‖(x.1 : ℂ)‖ = 1} := (hg i).isEmbedding.homeomorphImage _
  have e3 : (g i '' {x | ‖(x.1 : ℂ)‖ = 1}) ≃ₜ j '' T i := Homeomorph.setCongr (hbd i)
  have e4 : Circle × Circle ≃ₜ {x : Metric.closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1} :=
    isEmbedding_torusToSolidTorus.toHomeomorph.trans (Homeomorph.setCongr range_torusToSolidTorus)
  exact ⟨e1.trans (e3.symm.trans (e2.symm.trans e4.symm))⟩

/-- Property. The tori of a Dehn filling are closed subsets. -/
theorem IsDehnFilling.isClosed_torus (h : IsDehnFilling N T c M) (i : ι) : IsClosed (T i) := by
  obtain ⟨-, -, j, g, hj, hg, hdis, hcov, hint, hbd, hmer⟩ := h
  have : T i = j ⁻¹' (Set.range j ∩ Set.range (g i)) := by
    rw [hint i, Set.preimage_image_eq _ hj.injective]
  rw [this]
  exact (hj.isClosed_range.inter (hg i).isClosed_range).preimage hj.continuous

/-- Property. Distinct tori of a Dehn filling are disjoint. -/
theorem IsDehnFilling.disjoint_torus (h : IsDehnFilling N T c M) {i k : ι} (hik : i ≠ k) :
    Disjoint (T i) (T k) := by
  obtain ⟨-, -, j, g, hj, hg, hdis, hcov, hint, hbd, hmer⟩ := h
  rw [Set.disjoint_left]
  intro x hxi hxk
  have h1 : j x ∈ Set.range (g i) := by
    have : j x ∈ j '' T i := Set.mem_image_of_mem _ hxi
    rw [← hint i] at this; exact this.2
  have h2 : j x ∈ Set.range (g k) := by
    have : j x ∈ j '' T k := Set.mem_image_of_mem _ hxk
    rw [← hint k] at this; exact this.2
  exact Set.disjoint_left.mp (hdis i k hik) h1 h2

/-- Property. Each slope curve of a Dehn filling bounds an embedded closed disc in the filled
space, and the interior of the disc lies outside the image of the space that was filled. -/
theorem IsDehnFilling.exists_disc (h : IsDehnFilling N T c M) :
    ∃ j : N → M, IsClosedEmbedding j ∧ ∀ i, ∃ d : closedBall (0 : ℂ) 1 → M,
      IsClosedEmbedding d ∧ (∀ u : Circle, d ⟨u, mem_closedBall_zero_iff.mpr
        (Circle.norm_coe u).le⟩ = j (c i u)) ∧
        ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → d z ∉ range j := by
  obtain ⟨-, -, j, g, hj, hg, hdis, hcov, hint, hbd, hmer⟩ := h
  refine ⟨j, hj, fun i => ⟨fun z => g i (z, 1), ?_, fun u => hmer i u, ?_⟩⟩
  · have hs : IsClosedEmbedding (fun z : closedBall (0 : ℂ) 1 => (z, (1 : Circle))) := by
      refine ⟨isEmbedding_prodMkLeft 1, ?_⟩
      have : range (fun z : closedBall (0 : ℂ) 1 => (z, (1 : Circle))) = Prod.snd ⁻¹' {1} := by
        ext x
        constructor
        · rintro ⟨z, rfl⟩; rfl
        · intro hx; exact ⟨x.1, Prod.ext rfl (Eq.symm hx)⟩
      rw [this]
      exact isClosed_singleton.preimage continuous_snd
    exact (hg i).comp hs
  · intro z hz hzj
    have h1 : g i (z, 1) ∈ range j ∩ range (g i) := ⟨hzj, mem_range_self _⟩
    rw [hint i, ← hbd i] at h1
    obtain ⟨x, hx, hxe⟩ := h1
    have := (hg i).injective hxe
    rw [this] at hx
    exact absurd hx (ne_of_lt hz)

/-- Property. A Dehn filling of a compact space is compact. -/
theorem IsDehnFilling.compactSpace [CompactSpace N] (h : IsDehnFilling N T c M) :
    CompactSpace M :=
  h.compactSpace_filling

/-- Property. A Dehn filling of a connected space is connected. -/
theorem IsDehnFilling.connectedSpace [ConnectedSpace N] (h : IsDehnFilling N T c M) :
    ConnectedSpace M :=
  h.connectedSpace_filling

/-- Property. A Dehn filling is a Hausdorff space. -/
theorem IsDehnFilling.t2Space (h : IsDehnFilling N T c M) : T2Space M := by
  have := h.isTopologicalManifold.t2Space
  obtain ⟨j, g, hg⟩ := h.exists_gluing
  exact hg.t2Space

/-- Property. A Dehn filling of a 3-manifold is a 3-manifold. -/
theorem IsDehnFilling.isTopologicalManifold_filled (h : IsDehnFilling N T c M) :
    TopManifold.IsTopologicalManifold 3 M :=
  h.isTopologicalManifold_filling

/-- Property. The boundary of a Dehn filling is the part of the boundary of `N` that is not
filled: `N` embeds in the filled space so that the boundary points of `N` off the tori `T i` go
onto the boundary of the filled space. -/
theorem IsDehnFilling.exists_isClosedEmbedding_boundary_eq (h : IsDehnFilling N T c M) :
    ∃ j : N → M, IsClosedEmbedding j ∧
      TopManifold.boundary 3 M = j '' (TopManifold.boundary 3 N \ ⋃ i, T i) :=
  h.exists_boundary_eq

/-- Property. Filling all the boundary components of a 3-manifold gives a 3-manifold without
boundary. -/
theorem IsDehnFilling.boundary_eq_empty_of_iUnion_eq (h : IsDehnFilling N T c M)
    (hT : ⋃ i, T i = TopManifold.boundary 3 N) : TopManifold.boundary 3 M = ∅ :=
  h.boundary_eq_empty hT

/-- Property. A filling that leaves a boundary component open has boundary: if some boundary
point of `N` lies on none of the tori, the filled space has nonempty boundary. -/
theorem IsDehnFilling.boundary_nonempty (h : IsDehnFilling N T c M) {x : N}
    (hx : x ∈ TopManifold.boundary 3 N) (hxT : ∀ i, x ∉ T i) :
    (TopManifold.boundary 3 M).Nonempty := by
  obtain ⟨j, -, hj⟩ := h.exists_boundary_eq
  rw [hj]
  exact ⟨j x, x, ⟨hx, by simpa using hxT⟩, rfl⟩

/-- Property. The slope curves may be reparametrised by homeomorphisms of the circle: the fillings
stay the same. In particular the curves may be run backwards. -/
theorem isDehnFilling_comp_homeomorph_iff (σ : ι → Circle ≃ₜ Circle) :
    IsDehnFilling N T (fun i u => c i (σ i u)) M ↔ IsDehnFilling N T c M := by
  refine ⟨fun h => ?_, fun h => h.comp_homeomorph σ⟩
  have h2 := h.comp_homeomorph fun i => (σ i).symm
  simpa only [Homeomorph.apply_symm_apply] using h2

/-- Property. A Dehn filling only depends on the images of the slope curves, the simple closed
curves on the tori, and not on their parametrisations. -/
theorem IsDehnFilling.of_range_curve_eq {c' : ι → Circle → N} (h : IsDehnFilling N T c M)
    (hc' : ∀ i, IsEmbedding (c' i)) (hr : ∀ i, range (c' i) = range (c i)) :
    IsDehnFilling N T c' M := by
  have hc : ∀ i, IsEmbedding (c i) := by
    intro i
    have hcont := (h.curve i).1
    obtain ⟨-, -, j, g, hj, hg, hdis, hcov, hint, hbd, hmer⟩ := h
    have hm : IsEmbedding solidTorusMeridian := by
      have hcm : Continuous solidTorusMeridian := by
        unfold solidTorusMeridian
        fun_prop
      refine (hcm.isClosedEmbedding fun u v huv => ?_).isEmbedding
      exact Subtype.ext (congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ)) huv)
    have hcomp : j ∘ c i = g i ∘ solidTorusMeridian := by
      funext u; exact (hmer i u).symm
    have h1 : IsEmbedding (j ∘ c i) := by
      rw [hcomp]; exact (hg i).isEmbedding.comp hm
    exact IsEmbedding.of_comp hcont hj.continuous h1
  have hex : ∀ i, ∃ φ : Circle ≃ₜ Circle, ∀ z, c' i z = c i (φ z) := fun i =>
    Circle.exists_homeomorph_of_range_eq (hc i) (hc' i) (hr i).symm
  choose φ hφ using hex
  have h2 := h.comp_homeomorph φ
  have : c' = fun i u => c i (φ i u) := by
    funext i u; exact hφ i u
  rwa [this]

/-- Property (slopes). A slope is an isotopy class of simple closed curves on the torus: if, for
each `i`, `H i` is an isotopy of the torus `T i` (a continuous family of bijections of `T i`,
starting at the identity) and the curve `c' i` is the image of the curve `c i` under the end of
the isotopy, then the Dehn fillings along the curves `c' i` and along the curves `c i` are the
same spaces. -/
theorem isDehnFilling_isotopy_iff {c' : ι → Circle → N}
    (H : ∀ i, unitInterval × T i → T i) (hH : ∀ i, Continuous (H i))
    (hbij : ∀ i t, Function.Bijective fun x => H i (t, x)) (h0 : ∀ i x, H i (0, x) = x)
    (hc : ∀ i u, ∃ y : T i, (y : N) = c i u ∧ (H i (1, y) : N) = c' i u) :
    IsDehnFilling N T c' M ↔ IsDehnFilling N T c M := by
  refine ⟨fun h => ?_, fun h => h.of_isotopy H hH hbij h0 hc⟩
  -- the tori are compact Hausdorff spaces, so that the inverse isotopies are continuous
  have hcomp : ∀ i, CompactSpace (T i) := fun i =>
    (h.nonempty_homeomorph_torus i).some.symm.compactSpace
  have ht2 : ∀ i, T2Space (T i) := fun i => (h.nonempty_homeomorph_torus i).some.symm.t2Space
  let Φ : ∀ i, unitInterval × T i ≃ unitInterval × T i := fun i =>
    Equiv.ofBijective (fun p => (p.1, H i p)) ⟨fun p p' hpp' => by
      obtain ⟨t, x⟩ := p
      obtain ⟨t', x'⟩ := p'
      have h1 : t = t' := congrArg (fun z : unitInterval × T i => z.1) hpp'
      subst h1
      have h2 : H i (t, x) = H i (t, x') := congrArg (fun z : unitInterval × T i => z.2) hpp'
      exact Prod.ext rfl ((hbij i t).1 h2), fun p => by
      obtain ⟨x, hx⟩ := (hbij i p.1).2 p.2
      exact ⟨(p.1, x), Prod.ext rfl hx⟩⟩
  have hΦ : ∀ i, Continuous (Φ i) := fun i => continuous_fst.prodMk (hH i)
  let Ψ : ∀ i, unitInterval × T i ≃ₜ unitInterval × T i := fun i =>
    (hΦ i).homeoOfEquivCompactToT2
  have hΨ1 : ∀ i p, ((Ψ i).symm p).1 = p.1 := fun i p => by
    have : (Ψ i ((Ψ i).symm p)).1 = ((Ψ i).symm p).1 := rfl
    rw [(Ψ i).apply_symm_apply] at this
    exact this.symm
  have hΨ2 : ∀ i p, H i (p.1, ((Ψ i).symm p).2) = p.2 := fun i p => by
    have : (Ψ i ((Ψ i).symm p)).2 = H i ((Ψ i).symm p) := rfl
    rw [(Ψ i).apply_symm_apply] at this
    rw [this, ← hΨ1 i p]
  have hΨ3 : ∀ i t x, ((Ψ i).symm (t, H i (t, x))).2 = x := fun i t x => by
    have : (Ψ i).symm (Ψ i (t, x)) = (t, x) := (Ψ i).symm_apply_apply _
    exact congrArg Prod.snd this
  refine h.of_isotopy (fun i p => ((Ψ i).symm p).2)
    (fun i => continuous_snd.comp (Ψ i).symm.continuous) (fun i t => ⟨fun x y hxy => ?_, fun y => ?_⟩)
    (fun i x => ?_) fun i u => ?_
  · have h1 := hΨ2 i (t, x)
    have h2 := hΨ2 i (t, y)
    simp only at h1 h2 hxy
    rw [← h1, ← h2, hxy]
  · exact ⟨H i (t, y), hΨ3 i t y⟩
  · have := hΨ3 i 0 x
    rwa [h0] at this
  · obtain ⟨y, hy, hy'⟩ := hc i u
    exact ⟨H i (1, y), hy', by rw [hΨ3 i 1 y]; exact hy⟩

/-- Property (drilling and refilling). Let `N` be a 3-manifold. If the image of a closed embedding
`j : N → M` is the complement of the interior of a solid torus `g (D² × S¹)` embedded in `M`, and
the torus `g (∂D² × S¹)` comes from the boundary of `N`, then `M` is the Dehn filling of `N`
along this torus with slope the meridian of that solid torus. -/
theorem isDehnFilling_of_range_eq_compl {j : N → M} {g : closedBall (0 : ℂ) 1 × Circle → M}
    {c : Circle → N} (hN : TopManifold.IsTopologicalManifold 3 N) (hj : IsClosedEmbedding j)
    (hg : IsClosedEmbedding g) (hr : range j = (g '' {x | ‖(x.1 : ℂ)‖ < 1})ᶜ)
    (hb : j ⁻¹' (g '' {x | ‖(x.1 : ℂ)‖ = 1}) ⊆ TopManifold.boundary 3 N)
    (hc : ∀ u, j (c u) = g (solidTorusMeridian u)) :
    IsDehnFilling N (fun _ : Unit => j ⁻¹' (g '' {x | ‖(x.1 : ℂ)‖ = 1})) (fun _ => c) M := by
  refine IsDehnFillingGluing.isDehnFilling_of_subset_boundary (j := j) (g := fun _ => g)
    ⟨hj, fun _ => hg, fun i k hik => absurd (Subsingleton.elim i k) hik,
      ?_, fun _ => ?_, fun _ => ?_, fun _ u => (hc u).symm⟩ hN fun _ => hb
  · rw [iUnion_const, hr]
    refine eq_univ_of_forall fun m => ?_
    by_cases hm : m ∈ g '' {x | ‖(x.1 : ℂ)‖ < 1}
    · exact Or.inr (image_subset_range _ _ hm)
    · exact Or.inl hm
  · rw [image_preimage_eq_inter_range, hr]
    ext m
    constructor
    · rintro ⟨hm, x, rfl⟩
      have h1 : ‖(x.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.1.2
      have h2 : ¬ ‖(x.1 : ℂ)‖ < 1 := fun h => hm ⟨x, h, rfl⟩
      exact ⟨⟨x, le_antisymm h1 (not_lt.mp h2), rfl⟩, hm⟩
    · rintro ⟨⟨x, -, rfl⟩, hm⟩
      exact ⟨hm, mem_range_self x⟩
  · rw [image_preimage_eq_inter_range, hr]
    ext m
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      rintro ⟨y, hy, hxy⟩
      rw [hg.injective hxy] at hy
      exact absurd hx (ne_of_lt hy)
    · exact fun h => h.1

/-- The notion of the sources (Dehn filling is the inverse of drilling). A space `M` is a Dehn
filling along one torus `T` with slope `c` exactly if `N` is a 3-manifold, `T` lies in its
boundary, and `N` embeds in `M` as the complement of the interior of an embedded solid torus
`g (D² × S¹)`, with `T` going to the boundary torus `g (∂D² × S¹)` and `c` to the meridian of the
solid torus, so that `c` bounds the disc `g (D² × {1})` in `M`. -/
theorem isDehnFilling_iff_exists_solidTorus {T : Set N} {c : Circle → N} :
    IsDehnFilling N (fun _ : Unit => T) (fun _ => c) M ↔
      TopManifold.IsTopologicalManifold 3 N ∧ T ⊆ TopManifold.boundary 3 N ∧
      ∃ (j : N → M) (g : closedBall (0 : ℂ) 1 × Circle → M), IsClosedEmbedding j ∧
        IsClosedEmbedding g ∧ range j = (g '' {x | ‖(x.1 : ℂ)‖ < 1})ᶜ ∧
        j ⁻¹' (g '' {x | ‖(x.1 : ℂ)‖ = 1}) = T ∧ ∀ u, j (c u) = g (solidTorusMeridian u) := by
  constructor
  · intro h
    refine ⟨h.isTopologicalManifold, h.subset_boundary (), ?_⟩
    obtain ⟨-, -, j, g, hj, hg, -, hcov, hint, hbd, hmer⟩ := h
    refine ⟨j, g (), hj, hg (), ?_, ?_, fun u => (hmer () u).symm⟩
    · ext m
      constructor
      · rintro hm ⟨x, hx, rfl⟩
        have h1 : g () x ∈ range j ∩ range (g ()) := ⟨hm, mem_range_self x⟩
        rw [hint (), ← hbd ()] at h1
        obtain ⟨y, hy, hxy⟩ := h1
        rw [(hg ()).injective hxy] at hy
        exact absurd hy (ne_of_lt hx)
      · intro hm
        have h1 : m ∈ range j ∪ ⋃ i, range (g i) := by rw [hcov]; exact mem_univ m
        rcases h1 with h1 | h1
        · exact h1
        · obtain ⟨i, x, rfl⟩ := mem_iUnion.mp h1
          have h2 : ‖(x.1 : ℂ)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp x.1.2) (not_lt.mp fun h => hm ⟨x, h, rfl⟩)
          have h3 : g () x ∈ j '' T := by
            rw [← hbd ()]; exact ⟨x, h2, rfl⟩
          exact image_subset_range _ _ h3
    · rw [hbd (), preimage_image_eq _ hj.injective]
  · rintro ⟨hN, hT, j, g, hj, hg, hr, rfl, hc⟩
    exact isDehnFilling_of_range_eq_compl hN hj hg hr hT hc

/-- Property (attaching solid tori in two steps). If `j₁` attaches solid tori to `N` along the
subsets `T i`, and `j₂` attaches further solid tori to the result along the images of subsets
`T' k` of `N` disjoint from the `T i`, then the composite `j₂ ∘ j₁` attaches all of them to
`N`. -/
theorem IsDehnFillingVia.sum {κ : Type*} [Finite κ] {M₁ : Type*} [TopologicalSpace M₁]
    {T' : κ → Set N} {c' : κ → Circle → N} {j₁ : N → M₁} {j₂ : M₁ → M}
    (h₁ : IsDehnFillingVia j₁ T c)
    (h₂ : IsDehnFillingVia j₂ (fun k => j₁ '' T' k) (fun k u => j₁ (c' k u)))
    (hd : ∀ i k, Disjoint (T i) (T' k)) :
    IsDehnFillingVia (j₂ ∘ j₁) (Sum.elim T T') (Sum.elim c c') := by
  obtain ⟨g₁, hj₁, hg₁, hdis₁, hcov₁, hint₁, hbd₁, hmer₁⟩ := h₁
  obtain ⟨g₂, hj₂, hg₂, hdis₂, hcov₂, hint₂, hbd₂, hmer₂⟩ := h₂
  -- an old solid torus does not meet a new one
  have hmix : ∀ i k, Disjoint (range (j₂ ∘ g₁ i)) (range (g₂ k)) := by
    intro i k
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ hx
    have h1 : j₂ (g₁ i x) ∈ range j₂ ∩ range (g₂ k) := ⟨mem_range_self _, hx⟩
    rw [hint₂ k] at h1
    obtain ⟨_, ⟨t, ht, rfl⟩, h2⟩ := h1
    have h3 : j₁ t ∈ range j₁ ∩ range (g₁ i) := ⟨mem_range_self t, x, (hj₂.injective h2).symm⟩
    rw [hint₁ i] at h3
    obtain ⟨t', ht', h4⟩ := h3
    rw [hj₁.injective h4] at ht'
    exact Set.disjoint_left.mp (hd i k) ht' ht
  refine ⟨Sum.elim (fun i => j₂ ∘ g₁ i) g₂, hj₂.comp hj₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | k)
    · exact hj₂.comp (hg₁ i)
    · exact hg₂ k
  · rintro (i | k) (i' | k') hne
    · simp only [Sum.elim_inl, range_comp]
      exact (Set.disjoint_image_iff hj₂.injective).2 (hdis₁ i i' fun h => hne (by rw [h]))
    · exact hmix i k'
    · exact (hmix i' k).symm
    · exact hdis₂ k k' fun h => hne (by rw [h])
  · refine eq_univ_of_forall fun x => ?_
    have hx : x ∈ range j₂ ∪ ⋃ k, range (g₂ k) := hcov₂ ▸ mem_univ x
    rcases hx with ⟨y, rfl⟩ | hx
    · have hy : y ∈ range j₁ ∪ ⋃ i, range (g₁ i) := hcov₁ ▸ mem_univ y
      rcases hy with ⟨n, rfl⟩ | hy
      · exact Or.inl ⟨n, rfl⟩
      · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy
        exact Or.inr (mem_iUnion.2 ⟨Sum.inl i, z, rfl⟩)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      exact Or.inr (mem_iUnion.2 ⟨Sum.inr k, hk⟩)
  · rintro (i | k)
    · simp only [Sum.elim_inl, range_comp, image_comp]
      rw [← image_inter hj₂.injective, hint₁ i]
    · simp only [Sum.elim_inr, image_comp]
      rw [← hint₂ k, range_comp]
      ext x
      constructor
      · rintro ⟨⟨y, -, rfl⟩, hx⟩
        exact ⟨mem_range_self y, hx⟩
      · intro hx
        refine ⟨?_, hx.2⟩
        rw [hint₂ k] at hx
        obtain ⟨_, ⟨t, -, rfl⟩, rfl⟩ := hx
        exact ⟨j₁ t, mem_range_self t, rfl⟩
  · rintro (i | k)
    · simp only [Sum.elim_inl, image_comp]
      rw [hbd₁ i]
    · simp only [Sum.elim_inr, image_comp]
      exact hbd₂ k
  · rintro (i | k) u
    · exact congrArg j₂ (hmer₁ i u)
    · exact hmer₂ k u

/-- Property (filling one torus after the other). Let `N` be a 3-manifold with boundary tori
`T i` and `T' k`, the first disjoint from the second. Let `j₁` exhibit `M₁` as obtained from `N`
by attaching solid tori along the `T i`, and let `M` be a Dehn filling of `M₁` along the images
of the tori `T' k`. Then `M` is the Dehn filling of `N` along all the tori `T i` and `T' k`. -/
theorem IsDehnFilling.sum {κ : Type*} [Finite κ] {M₁ : Type*} [TopologicalSpace M₁]
    {T' : κ → Set N} {c' : κ → Circle → N} {j₁ : N → M₁}
    (hN : TopManifold.IsTopologicalManifold 3 N) (hT : ∀ i, T i ⊆ TopManifold.boundary 3 N)
    (hT' : ∀ k, T' k ⊆ TopManifold.boundary 3 N) (h₁ : IsDehnFillingVia j₁ T c)
    (h₂ : IsDehnFilling M₁ (fun k => j₁ '' T' k) (fun k u => j₁ (c' k u)) M)
    (hd : ∀ i k, Disjoint (T i) (T' k)) :
    IsDehnFilling N (Sum.elim T T') (Sum.elim c c') M := by
  obtain ⟨j₂, h₂⟩ := h₂.exists_via
  refine (h₁.sum h₂ hd).isDehnFilling_of_subset_boundary hN ?_
  rintro (i | k)
  · exact hT i
  · exact hT' k

/-- Property (splitting an attachment in two steps). If `j` attaches solid tori to `N` along two
families of subsets, then the union `M₁` of `N` and the solid tori of the first family is obtained
from `N` by attaching these, and the whole space is obtained from `M₁` by attaching the solid
tori of the second family. -/
theorem IsDehnFillingVia.exists_of_sum {κ : Type*} [Finite κ] {T' : κ → Set N}
    {c' : κ → Circle → N} {j : N → M} (h : IsDehnFillingVia j (Sum.elim T T') (Sum.elim c c')) :
    ∃ (M₁ : Set M) (j₁ : N → M₁), IsDehnFillingVia j₁ T c ∧
      IsDehnFillingVia (Subtype.val : M₁ → M) (fun k => j₁ '' T' k)
        (fun k u => j₁ (c' k u)) := by
  obtain ⟨g, hj, hg, hdis, hcov, hint, hbd, hmer⟩ := h
  have hintl : ∀ i, range j ∩ range (g (Sum.inl i)) = j '' T i := fun i => hint (Sum.inl i)
  have hintr : ∀ k, range j ∩ range (g (Sum.inr k)) = j '' T' k := fun k => hint (Sum.inr k)
  have hbdl : ∀ i, g (Sum.inl i) '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' T i := fun i =>
    hbd (Sum.inl i)
  have hbdr : ∀ k, g (Sum.inr k) '' {x | ‖(x.1 : ℂ)‖ = 1} = j '' T' k := fun k =>
    hbd (Sum.inr k)
  let M₁ : Set M := range j ∪ ⋃ i, range (g (Sum.inl i))
  have hM₁ : IsClosed M₁ :=
    hj.isClosed_range.union (isClosed_iUnion_of_finite fun i => (hg _).isClosed_range)
  have hval : IsClosedEmbedding (Subtype.val : M₁ → M) := hM₁.isClosedEmbedding_subtypeVal
  let j₁ : N → M₁ := fun n => ⟨j n, Or.inl (mem_range_self n)⟩
  let g₁ : ι → closedBall (0 : ℂ) 1 × Circle → M₁ := fun i x =>
    ⟨g (Sum.inl i) x, Or.inr (mem_iUnion.2 ⟨i, mem_range_self x⟩)⟩
  refine ⟨M₁, j₁, ⟨g₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun k => g (Sum.inr k), hval, fun k => hg _, ?_, ?_, ?_, ?_, ?_⟩
  · exact (IsClosedEmbedding.of_comp_iff hval).1 hj
  · exact fun i => (IsClosedEmbedding.of_comp_iff hval).1 (hg (Sum.inl i))
  · intro i i' hne
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Set.disjoint_left.mp (hdis (Sum.inl i) (Sum.inl i') fun h => hne (Sum.inl_injective h))
      (mem_range_self x) ⟨y, congrArg Subtype.val hy⟩
  · refine eq_univ_of_forall fun y => ?_
    rcases y.2 with ⟨n, hn⟩ | hy
    · exact Or.inl ⟨n, Subtype.ext hn⟩
    · obtain ⟨i, x, hx⟩ := mem_iUnion.1 hy
      exact Or.inr (mem_iUnion.2 ⟨i, x, Subtype.ext hx⟩)
  · intro i
    ext y
    constructor
    · rintro ⟨⟨n, rfl⟩, x, hx⟩
      have h1 : j n ∈ range j ∩ range (g (Sum.inl i)) :=
        ⟨mem_range_self n, x, congrArg Subtype.val hx⟩
      rw [hintl i] at h1
      obtain ⟨t, ht, h2⟩ := h1
      exact ⟨t, ht, Subtype.ext h2⟩
    · rintro ⟨t, ht, rfl⟩
      have h1 : j t ∈ range j ∩ range (g (Sum.inl i)) := by
        rw [hintl i]
        exact mem_image_of_mem j ht
      obtain ⟨x, hx⟩ := h1.2
      exact ⟨mem_range_self t, x, Subtype.ext hx⟩
  · intro i
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 : g (Sum.inl i) x ∈ j '' T i := by
        rw [← hbdl i]
        exact mem_image_of_mem _ hx
      obtain ⟨t, ht, h2⟩ := h1
      exact ⟨t, ht, Subtype.ext h2⟩
    · rintro ⟨t, ht, rfl⟩
      have h1 : j t ∈ g (Sum.inl i) '' {x | ‖(x.1 : ℂ)‖ = 1} := by
        rw [hbdl i]
        exact mem_image_of_mem j ht
      obtain ⟨x, hx, h2⟩ := h1
      exact ⟨x, hx, Subtype.ext h2⟩
  · exact fun i u => Subtype.ext (hmer (Sum.inl i) u)
  · exact fun k k' hne => hdis (Sum.inr k) (Sum.inr k') fun h => hne (Sum.inr_injective h)
  · refine eq_univ_of_forall fun x => ?_
    have hx : x ∈ range j ∪ ⋃ s, range (g s) := hcov ▸ mem_univ x
    rcases hx with hx | hx
    · exact Or.inl ⟨⟨x, Or.inl hx⟩, rfl⟩
    · obtain ⟨i | k, hs⟩ := mem_iUnion.1 hx
      · exact Or.inl ⟨⟨x, Or.inr (mem_iUnion.2 ⟨i, hs⟩)⟩, rfl⟩
      · exact Or.inr (mem_iUnion.2 ⟨k, hs⟩)
  · intro k
    rw [Subtype.range_coe, image_image]
    ext x
    constructor
    · rintro ⟨hx | hx, hxk⟩
      · have h1 : x ∈ range j ∩ range (g (Sum.inr k)) := ⟨hx, hxk⟩
        rwa [hintr k] at h1
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact absurd hxk (Set.disjoint_left.mp (hdis (Sum.inl i) (Sum.inr k) Sum.inl_ne_inr) hi)
    · intro hx
      have h1 : x ∈ range j ∩ range (g (Sum.inr k)) := by
        rw [hintr k]
        exact hx
      exact ⟨Or.inl h1.1, h1.2⟩
  · intro k
    rw [image_image]
    exact hbdr k
  · exact fun k u => hmer (Sum.inr k) u

/-- Property (filling one torus after the other). A Dehn filling of `N` along two families of
tori is a Dehn filling along the first family followed by a Dehn filling of the result along the
second family: the intermediate space is the union `M₁` of `N` and the solid tori of the first
family inside the filled space `M`, the map `j₁` includes `N` in it, and the tori and slopes of
the second family are carried into `M₁` by `j₁`. -/
theorem isDehnFilling_sum_iff {κ : Type*} [Finite κ] {T' : κ → Set N} {c' : κ → Circle → N} :
    IsDehnFilling N (Sum.elim T T') (Sum.elim c c') M ↔
      ∃ (M₁ : Set M) (j₁ : N → M₁), IsDehnFilling N T c M₁ ∧ IsDehnFillingVia j₁ T c ∧
        IsDehnFilling M₁ (fun k => j₁ '' T' k) (fun k u => j₁ (c' k u)) M := by
  constructor
  · intro h
    have hN := h.isTopologicalManifold
    have hT : ∀ i, T i ⊆ TopManifold.boundary 3 N := fun i => h.subset_boundary (Sum.inl i)
    have hT' : ∀ k, T' k ⊆ TopManifold.boundary 3 N := fun k => h.subset_boundary (Sum.inr k)
    have hd : ∀ i k, Disjoint (T i) (T' k) := fun i k =>
      h.disjoint_torus (i := Sum.inl i) (k := Sum.inr k) Sum.inl_ne_inr
    obtain ⟨j, hj⟩ := h.exists_via
    obtain ⟨M₁, j₁, h₁, h₂⟩ := hj.exists_of_sum
    have h₀ : IsDehnFilling N T c M₁ := h₁.isDehnFilling_of_subset_boundary hN hT
    refine ⟨M₁, j₁, h₀, h₁,
      h₂.isDehnFilling_of_subset_boundary h₀.isTopologicalManifold_filling fun k => ?_⟩
    obtain ⟨g₁, hg₁⟩ := h₁
    rw [hg₁.boundary_eq hN hT]
    refine image_mono fun x hx => ⟨hT' k hx, ?_⟩
    simp only [mem_iUnion, not_exists]
    exact fun i hi => Set.disjoint_left.mp (hd i k) hi hx
  · rintro ⟨M₁, j₁, h₀, h₁, h₂⟩
    have hN := h₀.isTopologicalManifold
    have hT := h₀.subset_boundary
    obtain ⟨g₁, hg₁⟩ := h₁
    have hsub : ∀ k, T' k ⊆ TopManifold.boundary 3 N \ ⋃ i, T i := by
      intro k x hx
      have h1 : j₁ x ∈ TopManifold.boundary 3 M₁ :=
        h₂.subset_boundary k (mem_image_of_mem _ hx)
      rw [hg₁.boundary_eq hN hT] at h1
      obtain ⟨y, hy, hxy⟩ := h1
      rwa [← hg₁.1.injective hxy]
    refine IsDehnFilling.sum hN hT (fun k x hx => (hsub k hx).1) ⟨g₁, hg₁⟩ h₂ fun i k => ?_
    rw [Set.disjoint_left]
    exact fun x hxi hxk => (hsub k hxk).2 (mem_iUnion.2 ⟨i, hxi⟩)

end Properties

section Existence

universe u v

variable {N : Type*} [TopologicalSpace N] {M : Type*} [TopologicalSpace M]

/-- The space obtained by gluing the solid torus to `N` along a closed embedding `τ` of the
torus, with its two inclusions, is a Dehn filling of `N`. -/
theorem isDehnFillingGluing_gluedSpace {τ : Circle × Circle → N} (hτ : IsClosedEmbedding τ) :
    IsDehnFillingGluing (GluedSpace.inl τ torusToSolidTorus)
      (fun _ : Unit => GluedSpace.inr τ torusToSolidTorus) (fun _ => range τ)
      (fun _ u => τ (u, 1)) := by
  have hb : IsClosedEmbedding torusToSolidTorus :=
    ⟨isEmbedding_torusToSolidTorus, by
      rw [range_torusToSolidTorus]
      exact isClosed_eq (by fun_prop) continuous_const⟩
  refine ⟨GluedSpace.isClosedEmbedding_inl hτ hb, fun _ => GluedSpace.isClosedEmbedding_inr hτ hb,
    fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, fun _ => ?_, fun _ => ?_,
    fun _ u => (GluedSpace.inl_seam (u, 1)).symm⟩
  · rw [iUnion_const]
    refine eq_univ_of_forall fun x => ?_
    rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl (mem_range_self p)
    · exact Or.inr (mem_range_self q)
  · ext x
    constructor
    · rintro ⟨⟨p, rfl⟩, ⟨q, hq⟩⟩
      obtain ⟨y, rfl, -⟩ :=
        (GluedSpace.inl_eq_inr_iff hτ.injective hb.injective).mp hq.symm
      exact ⟨τ y, mem_range_self y, rfl⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨mem_range_self _, ⟨torusToSolidTorus y, (GluedSpace.inl_seam y).symm⟩⟩
  · rw [← range_torusToSolidTorus]
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨τ y, mem_range_self y, GluedSpace.inl_seam y⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨torusToSolidTorus y, mem_range_self y, (GluedSpace.inl_seam y).symm⟩

/-- Existence. Let `τ` be a closed embedding of the torus `S¹ × S¹` into the boundary of a
3-manifold `N`. The space obtained from the disjoint union of `N` and the solid torus `D² × S¹`
by identifying each point `(u, v)` of the boundary torus `∂D² × S¹` with `τ (u, v)` is a Dehn
filling of `N` along the torus `τ (S¹ × S¹)`, with slope the curve `u ↦ τ (u, 1)`. -/
theorem isDehnFilling_gluedSpace (hN : TopManifold.IsTopologicalManifold 3 N)
    {τ : Circle × Circle → N} (hτ : IsClosedEmbedding τ)
    (hb : range τ ⊆ TopManifold.boundary 3 N) :
    IsDehnFilling N (fun _ : Unit => range τ) (fun _ u => τ (u, 1))
      (GluedSpace τ torusToSolidTorus) :=
  (isDehnFillingGluing_gluedSpace hτ).isDehnFilling_of_subset_boundary hN fun _ => hb

/-- The notion of the sources. For a closed embedding `τ` of the torus into the boundary of a
3-manifold `N`, the Dehn fillings of `N` along the torus `τ (S¹ × S¹)` with slope `u ↦ τ (u, 1)`
are exactly the spaces homeomorphic to the space obtained by gluing the solid torus `D² × S¹` to
`N` along `τ`. -/
theorem isDehnFilling_iff_nonempty_homeomorph_gluedSpace
    (hN : TopManifold.IsTopologicalManifold 3 N) {τ : Circle × Circle → N}
    (hτ : IsClosedEmbedding τ) (hb : range τ ⊆ TopManifold.boundary 3 N) :
    IsDehnFilling N (fun _ : Unit => range τ) (fun _ u => τ (u, 1)) M ↔
      Nonempty (GluedSpace τ torusToSolidTorus ≃ₜ M) :=
  (isDehnFilling_gluedSpace hN hτ hb).iff_nonempty_homeomorph

/-- Property. The tori and the slope curves of a Dehn filling come from embedded tori: there are
closed embeddings `φ i` of the torus `S¹ × S¹` into `N`, with pairwise disjoint images, such that
`T i` is the image of `φ i` and the slope curve `c i` is the curve `u ↦ φ i (u, 1)`. -/
theorem IsDehnFilling.exists_torus {ι : Type*} [Finite ι] {N : Type*} [TopologicalSpace N]
    {T : ι → Set N} {c : ι → Circle → N} {M : Type*} [TopologicalSpace M]
    (h : IsDehnFilling N T c M) :
    ∃ φ : ι → Circle × Circle → N, (∀ i, IsClosedEmbedding (φ i)) ∧
      (∀ i k, i ≠ k → Disjoint (range (φ i)) (range (φ k))) ∧
      (∀ i, range (φ i) = T i) ∧ ∀ i u, φ i (u, 1) = c i u := by
  have hcl := h.isClosed_torus
  have hdj := fun i k (hik : i ≠ k) => h.disjoint_torus hik
  obtain ⟨-, -, j, g, hj, hg, hdis, hcov, hint, hbd, hmer⟩ := h
  have hex : ∀ i, ∃ a : Circle × Circle ≃ₜ T i, ∀ p, j (a p) = g i (torusToSolidTorus p) := by
    intro i
    refine exists_homeomorph_of_range_eq_image (b := g i ∘ torusToSolidTorus)
      ((hg i).isEmbedding.comp isEmbedding_torusToSolidTorus) hj.isEmbedding ?_
    rw [range_comp, range_torusToSolidTorus]
    exact hbd i
  choose a ha using hex
  have hr : ∀ i, range (fun p => (a i p : N)) = T i := by
    intro i
    have : (fun p => (a i p : N)) = Subtype.val ∘ a i := rfl
    rw [this, range_comp, (a i).surjective.range_eq, image_univ, Subtype.range_coe]
  refine ⟨fun i p => (a i p : N), fun i => ?_, fun i k hik => ?_, hr, fun i u => ?_⟩
  · refine ⟨IsEmbedding.subtypeVal.comp (a i).isEmbedding, ?_⟩
    rw [hr]
    exact hcl i
  · rw [hr, hr]
    exact hdj i k hik
  · apply hj.injective
    rw [ha, torusToSolidTorus_one]
    exact hmer i u

/-- Property. Each slope curve of a Dehn filling is essential on its torus: as a map of the circle
into the torus it is not null-homotopic. -/
theorem IsDehnFilling.not_nullhomotopic_curve {ι : Type*} [Finite ι] {N : Type*}
    [TopologicalSpace N] {T : ι → Set N} {c : ι → Circle → N} {M : Type*} [TopologicalSpace M]
    (h : IsDehnFilling N T c M) (i : ι)
    (γ : C(Circle, T i)) (hγ : ∀ u, (γ u : N) = c i u) : ¬ γ.Nullhomotopic := by
  obtain ⟨φ, hφ, -, hT, hc⟩ := h.exists_torus
  -- the torus `T i` retracts onto the circle along which the slope curve runs
  let e : Circle × Circle ≃ₜ T i :=
    (hφ i).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (hT i))
  have he : ∀ p, (e p : N) = φ i p := fun p => rfl
  refine Circle.not_nullhomotopic_of_comp_eq_id γ
    ⟨fun x => (e.symm x).1, continuous_fst.comp e.symm.continuous⟩ fun u => ?_
  have h1 : γ u = e (u, 1) := Subtype.ext (by rw [hγ, he, hc])
  show (e.symm (γ u)).1 = u
  rw [h1, e.symm_apply_apply]

/-- Existence. The tori and slope curves along which a space can be filled are exactly those
coming from finitely many pairwise disjoint tori embedded in the boundary of a 3-manifold: the
space `N` is a 3-manifold, `T i` lies in its boundary and is the image of a closed embedding
`φ i` of the torus `S¹ × S¹`, and `c i` is the curve `u ↦ φ i (u, 1)`. -/
theorem exists_isDehnFilling_iff {ι : Type u} [Finite ι] {N : Type v} [TopologicalSpace N]
    (T : ι → Set N) (c : ι → Circle → N) :
    (∃ (M : Type (max u v)) (_ : TopologicalSpace M), IsDehnFilling N T c M) ↔
      TopManifold.IsTopologicalManifold 3 N ∧ (∀ i, T i ⊆ TopManifold.boundary 3 N) ∧
      ∃ φ : ι → Circle × Circle → N, (∀ i, IsClosedEmbedding (φ i)) ∧
        (∀ i k, i ≠ k → Disjoint (range (φ i)) (range (φ k))) ∧
        (∀ i, range (φ i) = T i) ∧ ∀ i u, φ i (u, 1) = c i u := by
  constructor
  · rintro ⟨M, _, h⟩
    exact ⟨h.isTopologicalManifold, h.subset_boundary, h.exists_torus⟩
  · rintro ⟨hN, hb, φ, hφ, hdisj, hT, hc⟩
    obtain ⟨M, tM, hM⟩ := exists_isDehnFilling φ hφ hdisj hN fun i => (hT i).symm ▸ hb i
    refine ⟨M, tM, ?_⟩
    have h1 : (fun i => range (φ i)) = T := funext hT
    have h2 : (fun i u => φ i (u, 1)) = c := by
      funext i u
      exact hc i u
    rwa [h1, h2] at hM

/-- Property. If the torus along which `N` is filled has a collar in `N`, as a boundary torus of
a manifold has, then it is two-sided in the filled space: the collar, run backwards, extends to
an open embedding of `ℝ × (S¹ × S¹)` into the filled space. So the filled space is a
3-manifold near the torus. -/
theorem IsDehnFilling.exists_bicollar {κ : ℝ≥0 × (Circle × Circle) → N}
    (h : IsDehnFilling N (fun _ : Unit => range fun y => κ (0, y)) (fun _ u => κ (0, (u, 1))) M)
    (hκ : IsOpenEmbedding κ) :
    ∃ (j : N → M) (β : ℝ × (Circle × Circle) → M), IsClosedEmbedding j ∧ IsOpenEmbedding β ∧
      ∀ (s : ℝ) (y : Circle × Circle), s ≤ 0 → β (s, y) = j (κ ((-s).toNNReal, y)) := by
  have hτ : IsClosedEmbedding fun y : Circle × Circle => κ (0, y) :=
    ⟨hκ.isEmbedding.comp (isEmbedding_prodMkRight 0), h.isClosed_torus ()⟩
  obtain ⟨j, hj⟩ := h.exists_via
  obtain ⟨e, he⟩ := IsDehnFillingVia.exists_homeomorph ⟨_, isDehnFillingGluing_gluedSpace hτ⟩ hj
  have hb : IsClosedEmbedding torusToSolidTorus :=
    ⟨isEmbedding_torusToSolidTorus, by
      rw [range_torusToSolidTorus]
      exact isClosed_eq (by fun_prop) continuous_const⟩
  obtain ⟨g, hj', -⟩ := hj
  refine ⟨j, e ∘ GluedSpace.bicollar (fun y : Circle × Circle => κ (0, y)) torusToSolidTorus κ
    Complex.solidTorusCollar, hj', ?_, fun s y hs => ?_⟩
  · exact e.isOpenEmbedding.comp (GluedSpace.isOpenEmbedding_bicollar hτ.injective hb.injective hκ
      Complex.isOpenEmbedding_solidTorusCollar (fun _ => rfl) Complex.solidTorusCollar_zero)
  · rw [Function.comp_apply, GluedSpace.bicollar_of_nonpos hs, he]

/-- Existence (the slopes of a parametrised torus). Let `τ` be a closed embedding of the torus
`S¹ × S¹` into the boundary of a 3-manifold `N`. The curve `u ↦ τ (u ^ p, u ^ q)`, which runs `p`
times along the first and `q` times along the second circle, is the slope of a Dehn filling of
`N` along the torus exactly if `p` and `q` are coprime. -/
theorem exists_isDehnFilling_zpow_iff {N : Type v} [TopologicalSpace N]
    (hN : TopManifold.IsTopologicalManifold 3 N) {τ : Circle × Circle → N}
    (hτ : IsClosedEmbedding τ) (hb : range τ ⊆ TopManifold.boundary 3 N) (p q : ℤ) :
    (∃ (M : Type v) (_ : TopologicalSpace M),
        IsDehnFilling N (fun _ : Unit => range τ) (fun _ u => τ (u ^ p, u ^ q)) M) ↔
      IsCoprime p q := by
  constructor
  · rintro ⟨M, _, h⟩
    refine Torus.slopeMap_injective_iff.1 fun u v huv => ?_
    exact (h.curve ()).2.1 (congrArg τ huv)
  · rintro ⟨a, b, hab⟩
    -- the change of coordinates of the torus that takes the first circle to the slope curve
    let A : Circle × Circle ≃ₜ Circle × Circle :=
      { toFun := fun x => (x.1 ^ p * x.2 ^ (-b), x.1 ^ q * x.2 ^ a)
        invFun := fun x => (x.1 ^ a * x.2 ^ b, x.1 ^ (-q) * x.2 ^ p)
        left_inv := fun x =>
          Prod.ext (Torus.unimodular_inv_fst hab x.1 x.2) (Torus.unimodular_inv_snd hab x.1 x.2)
        right_inv := fun x =>
          Prod.ext (Torus.unimodular_fst hab x.1 x.2) (Torus.unimodular_snd hab x.1 x.2)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hA : ∀ u : Circle, A (u, 1) = (u ^ p, u ^ q) := fun u =>
      Prod.ext (by show u ^ p * 1 ^ (-b) = u ^ p; rw [one_zpow, mul_one])
        (by show u ^ q * 1 ^ a = u ^ q; rw [one_zpow, mul_one])
    have hr : range (τ ∘ A) = range τ := A.surjective.range_comp τ
    have h := isDehnFilling_gluedSpace hN (hτ.comp A.isClosedEmbedding) (hr ▸ hb)
    have hc : (fun (_ : Unit) (u : Circle) => (τ ∘ A) (u, 1)) = fun _ u => τ (u ^ p, u ^ q) := by
      funext _ u
      exact congrArg τ (hA u)
    rw [hr, hc] at h
    exact ⟨_, _, h⟩

/-- Property (a slope is a quotient `p/q`). On a torus parametrised by `τ`, the pairs `(p, q)`
and `(-p, -q)` give the same slope: the fillings along the curves `u ↦ τ (u ^ (-p), u ^ (-q))`
and `u ↦ τ (u ^ p, u ^ q)` are the same spaces. -/
theorem isDehnFilling_zpow_neg_iff {N : Type*} [TopologicalSpace N] {M : Type*}
    [TopologicalSpace M] (τ : Circle × Circle → N) (p q : ℤ) :
    IsDehnFilling N (fun _ : Unit => range τ) (fun _ u => τ (u ^ (-p), u ^ (-q))) M ↔
      IsDehnFilling N (fun _ : Unit => range τ) (fun _ u => τ (u ^ p, u ^ q)) M := by
  have h := isDehnFilling_comp_homeomorph_iff (N := N) (M := M) (T := fun _ : Unit => range τ)
    (c := fun _ u => τ (u ^ p, u ^ q)) (fun _ => Homeomorph.inv Circle)
  have hc : (fun (_ : Unit) (u : Circle) => τ (u ^ (-p), u ^ (-q))) =
      fun _ u => τ ((Homeomorph.inv Circle u) ^ p, (Homeomorph.inv Circle u) ^ q) := by
    funext _ u
    simp [zpow_neg]
  rw [hc]
  exact h

end Existence

section Examples

/-- Example. Filling the solid torus `D² × S¹` along its boundary torus, with slope its own
meridian, gives `S² × S¹`: the solid torus goes onto the lower hemisphere times the circle, the
new solid torus onto the upper hemisphere times the circle. -/
theorem isDehnFilling_solidTorus_meridian :
    IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Unit => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ => solidTorusMeridian) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  refine IsDehnFillingGluing.isDehnFilling_solidTorus (j := Complex.hemisphereProd (-1))
    (g := fun _ => Complex.hemisphereProd 1) ⟨Complex.isClosedEmbedding_hemisphereProd _,
      fun _ => Complex.isClosedEmbedding_hemisphereProd _,
      fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, ?_, ?_, ?_⟩
  · rw [Set.iUnion_const, Set.union_comm]
    exact Complex.range_hemisphereProd_union
  · intro _
    rw [Set.inter_comm]
    exact Complex.range_hemisphereProd_inter (-1)
  · intro _
    rw [← Complex.range_hemisphereProd_inter 1, ← Complex.range_hemisphereProd_inter (-1)]
  · intro _ u
    exact Complex.hemisphereProd_eq_iff.mpr ⟨rfl, Or.inr (Circle.norm_coe u)⟩

/-- Example. Filling the solid torus `D² × S¹` along its boundary torus, with slope its longitude
`{1} × S¹`, gives the three-sphere: in complex coordinates `(a, b)` of the unit sphere of
four-space the solid torus goes onto the part `|a| ≤ |b|`, the new solid torus onto the part
`|b| ≤ |a|`. -/
theorem isDehnFilling_solidTorus_longitude :
    IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Unit => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨1, mem_closedBall_zero_iff.mpr norm_one.le⟩, u))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  refine IsDehnFillingGluing.isDehnFilling_solidTorus (j := Complex.cliffordInner)
    (g := fun _ => Complex.cliffordOuter) ⟨Complex.isClosedEmbedding_cliffordInner,
      fun _ => Complex.isClosedEmbedding_cliffordOuter,
      fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, fun _ => ?_, fun _ => ?_,
      fun _ u => ?_⟩
  · rw [Set.iUnion_const]
    exact Complex.range_cliffordInner_union
  · exact Complex.range_cliffordInner_inter
  · rw [← Complex.range_cliffordInner_inter, ← Complex.range_cliffordInner_inter']
  · exact (Complex.cliffordInner_eq_cliffordOuter_iff.mpr ⟨norm_one, rfl, Circle.coe_one⟩).symm

/-- Value. The Dehn fillings of the solid torus along its meridian are the spaces homeomorphic to
`S² × S¹`. -/
theorem isDehnFilling_solidTorus_meridian_iff {M : Type*} [TopologicalSpace M] :
    IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Unit => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ => solidTorusMeridian) M ↔
      Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle ≃ₜ M) :=
  isDehnFilling_solidTorus_meridian.iff_nonempty_homeomorph

/-- Value. The Dehn fillings of the solid torus along its longitude are the spaces homeomorphic
to the three-sphere. -/
theorem isDehnFilling_solidTorus_longitude_iff {M : Type*} [TopologicalSpace M] :
    IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Unit => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨1, mem_closedBall_zero_iff.mpr norm_one.le⟩, u)) M ↔
      Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ M) :=
  isDehnFilling_solidTorus_longitude.iff_nonempty_homeomorph

/-- Example. Filling the exterior of the unknot of the three-sphere along its boundary torus,
with slope the longitude of the radial tube of the unknot, gives `S¹ × S²`. -/
theorem isDehnFilling_unknot_exterior_longitude :
    IsDehnFilling Surgery.Unknot.Exterior (fun _ : Fin 1 => Surgery.Unknot.boundaryTorus)
      (fun _ : Fin 1 => Surgery.Unknot.longitude)
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Surgery.Unknot.isDehnFilling_exterior_longitude

/-- Example (two tori). The thickened torus `A × S¹`, where `A` is the annulus `1 ≤ ‖z‖ ≤ 2` of
the complex plane, is the exterior of the Hopf link in the three-sphere. Filling it along the
curve `u ↦ (u, 1)` of the inner boundary torus `‖z‖ = 1` and along the curve `u ↦ (2, u)` of the
outer boundary torus `‖z‖ = 2` gives the three-sphere: the first solid torus fills the hole of
the annulus, which gives the solid torus of radius `2`, and the second one is attached to it
along its longitude. -/
theorem isDehnFilling_thickenedTorus :
    IsDehnFilling (↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) 1) × Circle)
      (Sum.elim (fun _ : Unit => {x | ‖(x.1 : ℂ)‖ = 1}) (fun _ : Unit => {x | ‖(x.1 : ℂ)‖ = 2}))
      (Sum.elim
        (fun _ u => (⟨(u : ℂ), mem_closedBall_zero_iff.mpr (by rw [Circle.norm_coe]; norm_num),
          fun h => by rw [mem_ball_zero_iff, Circle.norm_coe] at h; exact lt_irrefl _ h⟩, 1))
        (fun _ u => (⟨2, mem_closedBall_zero_iff.mpr (by norm_num),
          fun h => by rw [mem_ball_zero_iff] at h; norm_num at h⟩, u)))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have : CompactSpace ↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : ℂ) 2).diff isOpen_ball)
  -- the thickened torus is a 3-manifold, with the two tori as boundary
  have hS : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 2 \ ball (0 : ℂ) 1 ↔
      ‖z - 0‖ ≤ 2 ∧ ∀ _ : Unit, (1 : ℝ) ≤ ‖z - 0‖ := fun z => by
    simp only [mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, sub_zero,
      forall_const]
  have hN : TopManifold.IsTopologicalManifold 3
      (↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) 1) × Circle) :=
    TopManifold.isTopologicalManifold_prod_circle_of_roundHoles (a₀ := 0) (R := 2)
      (b := fun _ : Unit => 0) (r := fun _ => 1) two_pos (fun _ => one_pos) hS
      (fun _ => by norm_num) fun j k hjk => absurd (Subsingleton.elim j k) hjk
  have hbdry : TopManifold.boundary 3 (↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) 1) × Circle) =
      {p | ‖(p.1 : ℂ)‖ = 2 ∨ ‖(p.1 : ℂ)‖ = 1} := by
    rw [TopManifold.boundary_prod_circle_of_roundHoles (a₀ := 0) (R := 2)
      (b := fun _ : Unit => 0) (r := fun _ => 1) two_pos (fun _ => one_pos) hS
      (fun _ => by norm_num) fun j k hjk => absurd (Subsingleton.elim j k) hjk]
    simp only [sub_zero, exists_const]
  -- the solid torus of radius `2`, with the thickened torus and the solid torus of radius `1`
  let j₁ : ↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) 1) × Circle → closedBall (0 : ℂ) 2 × Circle :=
    fun x => (⟨(x.1 : ℂ), x.1.2.1⟩, x.2)
  let g₁ : closedBall (0 : ℂ) 1 × Circle → closedBall (0 : ℂ) 2 × Circle := fun x =>
    (⟨(x.1 : ℂ), closedBall_subset_closedBall one_le_two x.1.2⟩, x.2)
  have hj₁ : IsClosedEmbedding j₁ := by
    refine Continuous.isClosedEmbedding (by fun_prop) fun x y hxy => ?_
    exact Prod.ext (Subtype.ext (congrArg (fun z : closedBall (0 : ℂ) 2 × Circle => (z.1 : ℂ)) hxy))
      (congrArg (fun z : closedBall (0 : ℂ) 2 × Circle => z.2) hxy)
  have hg₁ : IsClosedEmbedding g₁ := by
    refine Continuous.isClosedEmbedding (by fun_prop) fun x y hxy => ?_
    exact Prod.ext (Subtype.ext (congrArg (fun z : closedBall (0 : ℂ) 2 × Circle => (z.1 : ℂ)) hxy))
      (congrArg (fun z : closedBall (0 : ℂ) 2 × Circle => z.2) hxy)
  have hrj : range j₁ = {y | 1 ≤ ‖(y.1 : ℂ)‖} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have h := x.1.2.2
      rw [mem_ball_zero_iff, not_lt] at h
      exact h
    · intro hy
      exact ⟨(⟨(y.1 : ℂ), y.1.2, fun h => by
        rw [mem_ball_zero_iff] at h; exact absurd hy (not_le.mpr h)⟩, y.2), rfl⟩
  have hrg : range g₁ = {y | ‖(y.1 : ℂ)‖ ≤ 1} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_closedBall_zero_iff.mp x.1.2
    · intro hy
      exact ⟨(⟨(y.1 : ℂ), mem_closedBall_zero_iff.mpr hy⟩, y.2), rfl⟩
  have himj : ∀ r : ℝ, j₁ '' {x | ‖(x.1 : ℂ)‖ = r} = {y | 1 ≤ ‖(y.1 : ℂ)‖ ∧ ‖(y.1 : ℂ)‖ = r} := by
    intro r
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 : j₁ x ∈ {y : closedBall (0 : ℂ) 2 × Circle | 1 ≤ ‖(y.1 : ℂ)‖} := by
        rw [← hrj]; exact mem_range_self x
      exact ⟨h1, hx⟩
    · rintro ⟨h1, h2⟩
      have h3 : y ∈ range j₁ := by rw [hrj]; exact h1
      obtain ⟨x, rfl⟩ := h3
      exact ⟨x, h2, rfl⟩
  have h₁ : IsDehnFillingVia j₁ (fun _ : Unit => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨(u : ℂ), mem_closedBall_zero_iff.mpr (by rw [Circle.norm_coe]; norm_num),
        fun h => by rw [mem_ball_zero_iff, Circle.norm_coe] at h; exact lt_irrefl _ h⟩, 1)) := by
    refine ⟨fun _ => g₁, hj₁, fun _ => hg₁, fun i k hik => absurd (Subsingleton.elim i k) hik,
      ?_, fun _ => ?_, fun _ => ?_, fun _ u => rfl⟩
    · rw [iUnion_const, hrj, hrg]
      exact eq_univ_of_forall fun y => (le_total 1 ‖(y.1 : ℂ)‖).imp id id
    · rw [hrj, hrg, himj]
      ext y
      exact ⟨fun h => ⟨h.1, le_antisymm h.2 h.1⟩, fun h => ⟨h.1, h.2.le⟩⟩
    · rw [himj]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨le_of_eq (Eq.symm hx), hx⟩
      · rintro ⟨-, h2⟩
        exact ⟨(⟨(y.1 : ℂ), mem_closedBall_zero_iff.mpr h2.le⟩, y.2), h2, rfl⟩
  -- the solid torus of radius `2` is the standard solid torus, scaled
  let s : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 2 :=
    { toFun := fun z => ⟨2 * (z : ℂ), by
        have := mem_closedBall_zero_iff.mp z.2
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]
        linarith⟩
      invFun := fun w => ⟨(w : ℂ) / 2, by
        have := mem_closedBall_zero_iff.mp w.2
        rw [mem_closedBall_zero_iff, norm_div, Complex.norm_ofNat]
        linarith⟩
      left_inv := fun z => Subtype.ext (by simp)
      right_inv := fun w => Subtype.ext (by simp; ring)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 2 × Circle :=
    s.prodCongr (Homeomorph.refl Circle)
  have h₂ : IsDehnFilling (closedBall (0 : ℂ) 2 × Circle)
      (fun _ : Unit => j₁ '' {x | ‖(x.1 : ℂ)‖ = 2})
      (fun _ u => j₁ (⟨2, mem_closedBall_zero_iff.mpr (by norm_num),
          fun h => by rw [mem_ball_zero_iff] at h; norm_num at h⟩, u))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    have h := (isDehnFilling_image_iff e).2 isDehnFilling_solidTorus_longitude
    have hT : (fun _ : Unit => e '' {x : closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1}) =
        fun _ : Unit => j₁ '' {x | ‖(x.1 : ℂ)‖ = 2} := by
      funext _
      rw [himj]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        have h2 : ‖((e x).1 : ℂ)‖ = 2 := by
          show ‖2 * (x.1 : ℂ)‖ = 2
          rw [norm_mul, Complex.norm_ofNat, show ‖(x.1 : ℂ)‖ = 1 from hx, mul_one]
        exact ⟨by rw [h2]; norm_num, h2⟩
      · rintro ⟨-, h2⟩
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        show ‖(y.1 : ℂ) / 2‖ = 1
        rw [norm_div, Complex.norm_ofNat, h2, div_self two_ne_zero]
    have hc : (fun (_ : Unit) (u : Circle) =>
        e (⟨1, mem_closedBall_zero_iff.mpr norm_one.le⟩, u)) =
        fun _ u => j₁ (⟨2, mem_closedBall_zero_iff.mpr (by norm_num),
          fun h => by rw [mem_ball_zero_iff] at h; norm_num at h⟩, u) := by
      funext _ u
      exact Prod.ext (Subtype.ext (by show (2 : ℂ) * 1 = 2; rw [mul_one])) rfl
    rw [hT, hc] at h
    exact h
  refine IsDehnFilling.sum hN (fun _ => hbdry ▸ fun p hp => Or.inr hp)
    (fun _ => hbdry ▸ fun p hp => Or.inl hp) h₁ h₂ fun _ _ => ?_
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 : ‖(x.1 : ℂ)‖ = 1 := hx
  have h2 : ‖(x.1 : ℂ)‖ = 2 := hx'
  rw [h1] at h2
  norm_num at h2

/-- Example (one of two boundary tori, every slope). The thickened torus `A × S¹`, where `A` is
the annulus `1/4 ≤ ‖z‖ ≤ 2`, has two boundary tori. Filling only the outer one `‖z‖ = 2`, along a
curve `γ` with the coordinates `t ↦ (2 t ^ β, t ^ α)` for coprime `α`, `β`, gives the solid
torus, whose boundary is what is left of the inner torus. For the exterior of the Hopf link this
says that erasing one component leaves the unknot, whose exterior is a solid torus. -/
theorem isDehnFilling_thickenedTorus_outer {α β : ℤ} (h : IsCoprime α β)
    (γ : Circle → ↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) × Circle)
    (hγ : ∀ t, ((γ t).1 : ℂ) = 2 * ((t ^ β : Circle) : ℂ) ∧ (γ t).2 = t ^ α) :
    IsDehnFilling (↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) × Circle)
      (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 2}) (fun _ => γ) (closedBall (0 : ℂ) 1 × Circle) := by
  obtain ⟨a, b, hab⟩ := h
  exact AnnulusOuterFilling.isDehnFilling_outer (a := b) (c := a) (by linarith) γ hγ

end Examples

section LensSpaces

universe u

/-- Value (lens spaces). For `p ≥ 1` and `q` coprime to `p`, the spaces obtained from the solid
torus by filling along the curve `u ↦ (u ^ (-q), u ^ p)` of its boundary torus are the spaces
homeomorphic to the lens space `L(p, q)`. -/
theorem isDehnFilling_solidTorus_lensSpace_iff (p : ℕ) (hp : 0 < p) (q : ℤ)
    (hpq : IsCoprime (p : ℤ) q) {M : Type*} [TopologicalSpace M] :
    IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨((u ^ (-q) : Circle) : ℂ),
        mem_closedBall_zero_iff.2 (u ^ (-q)).norm_coe.le⟩, u ^ p)) M ↔
      Nonempty (LensSpace p q ≃ₜ M) :=
  (Surgery.Unknot.isDehnFilling_solidTorus_lensSpace p hp q hpq).iff_nonempty_homeomorph

/-- Example (the lens spaces `L(5, 2)` and `L(5, 3)`). The fillings of the solid torus along the
curves `u ↦ (u ^ (-2), u ^ 5)` and `u ↦ (u ^ (-3), u ^ 5)`, which give `L(5, 2)` and `L(5, 3)`,
give the same spaces: the two lens spaces are homeomorphic, by the exchange of the two solid
tori. -/
theorem isDehnFilling_solidTorus_five_two_iff_five_three {M : Type*} [TopologicalSpace M] :
    IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
        (fun _ u => (⟨((u ^ (-2 : ℤ) : Circle) : ℂ),
          mem_closedBall_zero_iff.2 (u ^ (-2 : ℤ)).norm_coe.le⟩, u ^ 5)) M ↔
      IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
        (fun _ u => (⟨((u ^ (-3 : ℤ) : Circle) : ℂ),
          mem_closedBall_zero_iff.2 (u ^ (-3 : ℤ)).norm_coe.le⟩, u ^ 5)) M := by
  have h2 := isDehnFilling_solidTorus_lensSpace_iff 5 (by norm_num) 2
    (by rw [Int.isCoprime_iff_gcd_eq_one]; norm_num) (M := M)
  have h3 := isDehnFilling_solidTorus_lensSpace_iff 5 (by norm_num) 3
    (by rw [Int.isCoprime_iff_gcd_eq_one]; norm_num) (M := M)
  obtain ⟨e, -⟩ := ComplexSphere.exists_homeomorph_of_mul_modEq_one
    (f := LensSpace.mk 5 2) (g := LensSpace.mk 5 3) isQuotientMap_quotient_mk'
    isQuotientMap_quotient_mk' (Circle.exp_two_pi_div_pow_self 5)
    (fun _ _ => Quotient.eq (r := lensSetoid 5 2)) (fun _ _ => Quotient.eq (r := lensSetoid 5 3))
    (by decide)
  have h23 : Nonempty (LensSpace 5 2 ≃ₜ M) ↔ Nonempty (LensSpace 5 3 ≃ₜ M) :=
    ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩
  exact h2.trans (h23.trans h3.symm)

/-- Value. The solid torus filled along the curve `u ↦ (u ^ q, u ^ p)` of its boundary torus,
which winds `q` times around the disc factor and `p` times around the circle factor, is the
three-sphere exactly when `p = ± 1`. -/
theorem isDehnFilling_solidTorus_zpow_sphere_iff (p q : ℤ) :
    IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨((u ^ q : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ q).norm_coe.le⟩,
        u ^ p)) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔ p = 1 ∨ p = -1 := by
  rw [← Surgery.Unknot.isDehnSurgery_tube_zero_iff,
    Surgery.Unknot.isDehnSurgery_tube_zero_sphere_iff]

/-- Value. The fundamental group of a space obtained from the solid torus by filling along the
curve `u ↦ (u ^ q, u ^ p)` of its boundary torus is cyclic of order `|p|`, and infinite cyclic
for `p = 0`. -/
theorem nonempty_fundamentalGroup_mulEquiv_of_isDehnFilling_solidTorus {p q : ℤ} {M : Type u}
    [TopologicalSpace M]
    (h : IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨((u ^ q : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ q).norm_coe.le⟩,
        u ^ p)) M) (x : M) :
    Nonempty (FundamentalGroup M x ≃* Multiplicative (ZMod p.natAbs)) :=
  Surgery.Unknot.nonempty_fundamentalGroup_mulEquiv_of_isDehnSurgery
    ((Surgery.Unknot.isDehnSurgery_tube_zero_iff p q M).2 h) x

end LensSpaces

section NonExamples

/-- Non-example. The slope matters: the solid torus filled along its longitude is not
`S² × S¹`, since the three-sphere is simply connected and `S² × S¹` is not. -/
theorem not_isDehnFilling_solidTorus_longitude_sphere_prod :
    ¬ IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Unit => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨1, mem_closedBall_zero_iff.mpr norm_one.le⟩, u))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  intro h
  obtain ⟨e⟩ := h.nonempty_homeomorph isDehnFilling_solidTorus_longitude
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨Complex.hemisphere 1 ⟨0, by simp⟩⟩
  exact Circle.not_simplyConnectedSpace_prod _ e.toHomotopyEquiv.simplyConnectedSpace

/-- Non-example. The slope matters: the solid torus filled along its meridian is not the
three-sphere. -/
theorem not_isDehnFilling_solidTorus_meridian_sphere :
    ¬ IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Unit => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ => solidTorusMeridian) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  intro h
  obtain ⟨e⟩ := isDehnFilling_solidTorus_meridian.nonempty_homeomorph h
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨Complex.hemisphere 1 ⟨0, by simp⟩⟩
  exact Circle.not_simplyConnectedSpace_prod _ e.toHomotopyEquiv.simplyConnectedSpace

/-- Non-example. A circle is not a torus: no space is a Dehn filling of the circle along the
circle itself. -/
theorem not_isDehnFilling_circle (M : Type*) [TopologicalSpace M] :
    ¬ IsDehnFilling Circle (fun _ : Unit => Set.univ) (fun _ => id) M := by
  rintro ⟨-, -, j, g, hj, hg, hdis, hcov, hint, hbd, hmer⟩
  have hmem : g () (⟨1, by simp⟩, -1) ∈ j '' (Set.univ : Set Circle) := by
    rw [← hbd ()]
    exact Set.mem_image_of_mem _ (by simp)
  obtain ⟨x, -, hx⟩ := hmem
  have h2 : g () (solidTorusMeridian x) = g () (⟨1, by simp⟩, -1) := by
    rw [hmer () x]; exact hx
  have h3 := congrArg Prod.snd ((hg ()).injective h2)
  have h4 : (1 : Circle) = -1 := h3
  have h5 := congrArg (fun z : Circle => (z : ℂ)) h4
  norm_num at h5

/-- Non-example. The solid torus is not a Dehn filling of its meridian circle: a solid torus is
attached along a torus, not along a curve. -/
theorem not_isDehnFilling_circle_solidTorus :
    ¬ IsDehnFilling Circle (fun _ : Unit => Set.univ) (fun _ => id)
      (closedBall (0 : ℂ) 1 × Circle) :=
  not_isDehnFilling_circle _

/-- Non-example. A constant curve is not a slope: no space is a Dehn filling along a constant
curve. -/
theorem not_isDehnFilling_const {N : Type*} [TopologicalSpace N] (T : Set N) (x : N)
    (M : Type*) [TopologicalSpace M] :
    ¬ IsDehnFilling N (fun _ : Unit => T) (fun _ _ => x) M := by
  intro h
  have h1 := (h.curve ()).2.1 (a₁ := 1) (a₂ := -1) rfl
  have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
  norm_num at h2

/-- Non-example. The slope curve must lie on the torus along which the solid torus is attached:
the solid torus filled along its meridian is not a Dehn filling along the empty set. -/
theorem not_isDehnFilling_solidTorus_empty :
    ¬ IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Unit => (∅ : Set _))
      (fun _ => solidTorusMeridian) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  intro h
  exact (h.curve ()).2.2 1

/-- Non-example. Two solid tori cannot be attached along the same torus: no space is a Dehn
filling of the solid torus along its boundary torus taken twice. -/
theorem not_isDehnFilling_same_torus (M : Type*) [TopologicalSpace M] :
    ¬ IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Bool => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ => solidTorusMeridian) M := by
  intro h
  have hd := h.disjoint_torus (i := true) (k := false) (by decide)
  have h1 : solidTorusMeridian 1 ∈ {x : closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1} :=
    Circle.norm_coe 1
  exact Set.disjoint_left.mp hd h1 h1

/-- Non-example. The double `S² × S¹` of the solid torus is not obtained from it by attaching two
solid tori along its boundary torus. -/
theorem not_isDehnFilling_same_torus_sphere_prod :
    ¬ IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Bool => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ => solidTorusMeridian) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
  not_isDehnFilling_same_torus _

/-- Attaching a solid torus to a torus along the torus itself gives a solid torus: the inclusion
of the boundary torus is a gluing map. -/
theorem isDehnFillingVia_torusToSolidTorus :
    IsDehnFillingVia torusToSolidTorus (fun _ : Unit => (Set.univ : Set (Circle × Circle)))
      (fun _ u => (u, 1)) := by
  have hb : IsClosedEmbedding torusToSolidTorus :=
    ⟨isEmbedding_torusToSolidTorus, by
      rw [range_torusToSolidTorus]
      exact isClosed_eq (by fun_prop) continuous_const⟩
  refine ⟨fun _ => id, hb, fun _ => IsClosedEmbedding.id,
    fun i k hik => absurd (Subsingleton.elim i k) hik, ?_, fun _ => ?_, fun _ => ?_,
    fun _ _ => rfl⟩
  · rw [Set.iUnion_const, Set.range_id, Set.union_univ]
  · rw [Set.range_id, Set.inter_univ, Set.image_univ]
  · rw [Set.image_id, Set.image_univ, range_torusToSolidTorus]

/-- Non-example. Only 3-manifolds are filled: the torus is a surface, so no space is a Dehn
filling of the torus along itself, although a solid torus can be attached to it. -/
theorem not_isDehnFilling_torus (M : Type*) [TopologicalSpace M] :
    ¬ IsDehnFilling (Circle × Circle) (fun _ : Unit => Set.univ) (fun _ u => (u, 1)) M := by
  intro h
  have h32 : 3 = 2 := h.isTopologicalManifold.dim_unique TopManifold.isTopologicalManifold_torus
  omega

/-- Non-example. The solid torus is not a Dehn filling of the torus. -/
theorem not_isDehnFilling_torus_solidTorus :
    ¬ IsDehnFilling (Circle × Circle) (fun _ : Unit => Set.univ) (fun _ u => (u, 1))
      (closedBall (0 : ℂ) 1 × Circle) :=
  not_isDehnFilling_torus _

/-- Non-example. Only 3-manifolds are filled: the solid torus together with an isolated point is
not a 3-manifold, so it has no Dehn filling along the boundary torus of the solid torus; in
particular `S² × S¹` together with an isolated point is not one. -/
theorem not_isDehnFilling_solidTorus_sum_point_left (M : Type*) [TopologicalSpace M] :
    ¬ IsDehnFilling ((closedBall (0 : ℂ) 1 × Circle) ⊕ Unit)
      (fun _ : Unit => Sum.inl '' {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => Sum.inl (solidTorusMeridian u)) M := by
  intro h
  exact TopManifold.not_isTopologicalManifold_of_discreteTopology
    (h.isTopologicalManifold.of_isOpenEmbedding
      (IsOpenEmbedding.inr : IsOpenEmbedding
        (Sum.inr : Unit → (closedBall (0 : ℂ) 1 × Circle) ⊕ Unit)))

/-- Non-example. The same with the filled space named: `S² × S¹` together with an isolated point
is not a Dehn filling of the solid torus together with an isolated point. -/
theorem not_isDehnFilling_solidTorus_sum_point_sum_point :
    ¬ IsDehnFilling ((closedBall (0 : ℂ) 1 × Circle) ⊕ Unit)
      (fun _ : Unit => Sum.inl '' {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => Sum.inl (solidTorusMeridian u))
      ((sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) ⊕ Unit) :=
  not_isDehnFilling_solidTorus_sum_point_left _

/-- Non-example. The torus must be a boundary component: no space is a Dehn filling of the
thickened torus `T² × [0, 1]` along its middle torus `T² × {1/2}`, which lies in the interior. -/
theorem not_isDehnFilling_thickenedTorus_middle (M : Type*) [TopologicalSpace M] :
    ¬ IsDehnFilling ((Circle × Circle) × unitInterval)
      (fun _ : Unit => {x | (x.2 : ℝ) = 1 / 2})
      (fun _ u => ((u, 1), ⟨1 / 2, by norm_num, by norm_num⟩)) M := by
  intro h
  have h1 := h.subset_boundary ()
    (show (((1 : Circle), (1 : Circle)), (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) ∈
      {x : (Circle × Circle) × unitInterval | (x.2 : ℝ) = 1 / 2} from rfl)
  rw [TopManifold.boundary_torus_prod_unitInterval] at h1
  rcases h1 with h1 | h1
  · have h2 := congrArg (fun t : unitInterval => (t : ℝ)) h1
    norm_num at h2
  · have h2 := congrArg (fun t : unitInterval => (t : ℝ)) h1
    norm_num at h2

/-- Non-example. A closed manifold has no Dehn filling: no space is a Dehn filling of the 3-torus
`T² × S¹` along its torus `T² × {1}`, which is not a boundary component. -/
theorem not_isDehnFilling_threeTorus (M : Type*) [TopologicalSpace M] :
    ¬ IsDehnFilling ((Circle × Circle) × Circle) (fun _ : Unit => {x | x.2 = 1})
      (fun _ u => ((u, 1), 1)) M := by
  intro h
  have h1 := h.subset_boundary ()
    (show (((1 : Circle), (1 : Circle)), (1 : Circle)) ∈
      {x : (Circle × Circle) × Circle | x.2 = 1} from rfl)
  rw [TopManifold.boundary_torus_prod_circle] at h1
  exact h1

/-- A solid torus can be glued to the 3-torus `T² × S¹` along its torus `T² × {1}`: the
inclusion of the 3-torus into the glued space is a gluing map. -/
theorem isDehnFillingVia_threeTorus_gluedSpace :
    IsDehnFillingVia
      (GluedSpace.inl (fun p : Circle × Circle => (p, (1 : Circle))) torusToSolidTorus)
      (fun _ : Unit => {x : (Circle × Circle) × Circle | x.2 = 1}) (fun _ u => ((u, 1), 1)) := by
  have hτ : IsClosedEmbedding fun p : Circle × Circle => (p, (1 : Circle)) :=
    Continuous.isClosedEmbedding (by fun_prop) fun p q hpq => congrArg Prod.fst hpq
  have hr : range (fun p : Circle × Circle => (p, (1 : Circle))) =
      {x : (Circle × Circle) × Circle | x.2 = 1} := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      rfl
    · intro hx
      exact ⟨x.1, Prod.ext rfl (Eq.symm hx)⟩
  have h := isDehnFillingGluing_gluedSpace hτ
  rw [hr] at h
  exact ⟨_, h⟩

/-- Non-example. The space obtained by gluing a solid torus to the 3-torus `T² × S¹` along its
torus `T² × {1}` is not a Dehn filling of the 3-torus. -/
theorem not_isDehnFilling_threeTorus_gluedSpace :
    ¬ IsDehnFilling ((Circle × Circle) × Circle) (fun _ : Unit => {x | x.2 = 1})
      (fun _ u => ((u, 1), 1))
      (GluedSpace (fun p : Circle × Circle => (p, (1 : Circle))) torusToSolidTorus) :=
  not_isDehnFilling_threeTorus _

/-- `S² × S¹` has empty boundary. -/
theorem boundary_sphere_prod_circle :
    TopManifold.boundary 3 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) = ∅ :=
  TopManifold.boundary_eq_empty_of_forall_exists_chart fun p =>
    TopManifold.exists_chart_prod (k := 2) (m := 1)
      ⟨chartAt (EuclideanSpace ℝ (Fin 2)) p.1, mem_chart_source _ p.1⟩
      (TopManifold.exists_chart_circle p.2)

/-- Non-example. The new solid torus meets the manifold that is filled only along the torus: the
solid torus is not its own Dehn filling along its meridian, since that filling is `S² × S¹`,
which has no boundary. -/
theorem not_isDehnFilling_solidTorus_self :
    ¬ IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Unit => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ => solidTorusMeridian) (closedBall (0 : ℂ) 1 × Circle) := by
  intro h
  obtain ⟨e⟩ := isDehnFilling_solidTorus_meridian.nonempty_homeomorph h
  have h1 := TopManifold.image_boundary (n := 3) e
  rw [boundary_sphere_prod_circle, Set.image_empty, TopManifold.boundary_solidTorus] at h1
  have h2 : solidTorusMeridian 1 ∈ {x : closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1} :=
    Circle.norm_coe 1
  rw [← h1] at h2
  exact h2

/-- Non-example. The filled space has no further pieces: `S² × S¹` together with an isolated
point is not a Dehn filling of the solid torus. -/
theorem not_isDehnFilling_solidTorus_sum_point :
    ¬ IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Unit => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ => solidTorusMeridian)
      ((sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) ⊕ Unit) := by
  intro h
  have := connectedSpace_closedBall_prod_circle
  have hc := h.connectedSpace
  have hpre : IsPreconnected (Set.univ : Set ((sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
      ⊕ Unit)) := isPreconnected_univ
  have hcl : IsClopen (Set.range (Sum.inr : Unit → (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Circle) ⊕ Unit)) := ⟨isClosed_range_inr, isOpen_range_inr⟩
  have huniv := isClopen_iff.mp hcl
  rcases huniv with h0 | h1
  · exact (Set.range_nonempty (Sum.inr : Unit → _)).ne_empty h0
  · have : (Sum.inl ((Complex.hemisphere 1 ⟨0, by simp⟩), (1 : Circle)) :
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) ⊕ Unit) ∈
        Set.range (Sum.inr : Unit → _) := by rw [h1]; exact Set.mem_univ _
    obtain ⟨u, hu⟩ := this
    exact Sum.inr_ne_inl hu

end NonExamples

end Manifold3
