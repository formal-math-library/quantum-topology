/-
First properties of meridional planar surfaces.
-/
import Canon.Lemmas.Manifold3.BoundaryParallel
import Canon.Lemmas.Published5.BoundaryCrossing
import Canon.Lemmas.Published5.TubeExterior
import Canon.Lemmas.TopManifold.Closed
import Canon.Published5.IntersectionGraph

/-!
# First properties of meridional planar surfaces

## Main definitions and results

* `Published5.MeridionalSurface.boundaryTorus`: the coordinates on the boundary of the exterior.
* `Published5.MeridionalSurface.torus_mem_surface_iff`: the boundary of the surface consists of the
  circles over the punctures.
* `Published5.MeridionalSurface.Coorientation.eventually_sign_side`: the knot changes sides at each
  puncture.
* `Published5.MeridionalSurface.ofZeros`, `Published5.MeridionalSurface.Coorientation.ofCrosses`:
  surfaces and sides given by a function on the exterior.
* `Published5.MeridionalSurface.not_isInessential_of_ne`: a subset with a path between two boundary
  circles is essential.
* `Published5.MeridionalSurface.IsTransverse.symm`: transversality is symmetric.
-/

open Set Topology

namespace Published5.MeridionalSurface

variable {M M' X : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace X]
  {ν : Circle × ℂ → M} {ν' : Circle × ℂ → M'}

section Torus

variable (P : MeridionalSurface ν X)

/-- The coordinates on the boundary of the exterior. -/
noncomputable def boundaryTorus : Circle × Circle ≃ₜ TopManifold.boundary 3 X :=
  have := P.isClosedManifold.t2Space
  ((IsTube.of_isOpenEmbedding P.isOpenEmbedding).boundaryTorus
    (TopManifold.isClosedManifold_iff_isTopologicalManifold.1
    P.isClosedManifold).2.2).trans (P.exterior.symm.subtype fun x =>
      (TopManifold.mem_boundary_iff_of_isOpenEmbedding P.exterior.symm.isOpenEmbedding x).symm)

@[simp] theorem coe_boundaryTorus (p : Circle × Circle) : (P.boundaryTorus p : X) = P.torus p := rfl

theorem continuous_torus : Continuous P.torus :=
  continuous_subtype_val.comp P.boundaryTorus.continuous

theorem torus_mem_boundary (p : Circle × Circle) : P.torus p ∈ TopManifold.boundary 3 X :=
  (P.boundaryTorus p).2

theorem injective_torus : Function.Injective P.torus :=
  Subtype.val_injective.comp P.boundaryTorus.injective

theorem exists_torus_eq {x : X} (hx : x ∈ TopManifold.boundary 3 X) : ∃ p, P.torus p = x :=
  (P.boundaryTorus.surjective ⟨x, hx⟩).imp fun _ => congrArg Subtype.val

theorem coe_exterior_torus (p : Circle × Circle) : (P.exterior (P.torus p) : M) = ν (p.1, p.2) := by
  rw [torus, P.exterior.apply_symm_apply]

theorem torus_eq_of_coe_exterior {x : X} {p : Circle × Circle}
    (h : (P.exterior x : M) = ν (p.1, p.2)) :
    P.torus p = x :=
  P.exterior.injective (Subtype.ext ((P.coe_exterior_torus p).trans h.symm))

/-- The boundary of the surface consists of the circles over the punctures. -/
theorem torus_mem_surface_iff (z w : Circle) : P.torus (z, w) ∈ P.surface ↔ z ∈ P.punctures := by
  obtain ⟨Z, -, hZ⟩ := P.exists_meridians
  have h : ∀ w, P.torus (z, w) ∈ P.surface ↔ z ∈ Z := fun w => by
    refine (and_iff_left (P.torus_mem_boundary (z, w))).symm.trans ((hZ _).trans ?_)
    rw [coe_exterior_torus]
    constructor
    · rintro ⟨z', hz', w', h⟩
      have h1 : z = z' := congrArg Prod.fst (P.isOpenEmbedding.injective h)
      exact h1 ▸ hz'
    · exact fun hz => ⟨z, hz, w, rfl⟩
  exact (h w).trans (h 1).symm

/-- The knot crosses the surface. -/
theorem nonempty_punctures : P.punctures.Nonempty := by
  obtain ⟨Z, ⟨z, hz⟩, hZ⟩ := P.exists_meridians
  refine ⟨z, ((hZ _).2 ⟨z, hz, 1, P.coe_exterior_torus _⟩).1⟩

/-- Around a puncture there is no other one. -/
theorem eventually_eq_of_mem_punctures {z : Circle} (hz : z ∈ P.punctures) :
    ∀ᶠ y in 𝓝 z, y ∈ P.punctures → y = z := by
  rw [← map_mul_circleExp z, Filter.eventually_map]
  filter_upwards
    [eventually_eq_zero_of_mem P.boundaryTorus P.isProperSubmanifold P.torus_mem_surface_iff hz]
    with s hs hs'
  rw [hs hs', Circle.exp_zero, mul_one]

instance discreteTopology_punctures : DiscreteTopology P.punctures := by
  refine discreteTopology_subtype_iff'.2 fun z hz => ?_
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 (P.eventually_eq_of_mem_punctures hz)
  refine ⟨U, hUo, ?_⟩
  ext y
  exact ⟨fun hy => hU y hy.1 hy.2, fun hy => by rw [mem_singleton_iff.1 hy]; exact ⟨hzU, hz⟩⟩

/-- Points joined by a path in the boundary of the surface lie over one puncture. -/
theorem fst_eq_of_path {x y : TopManifold.boundary 3 X} (γ : Path x y)
    (hγ : ∀ t, (γ t : X) ∈ P.surface) :
    (P.boundaryTorus.symm x).1 = (P.boundaryTorus.symm y).1 := by
  have h := (isPreconnected_univ (α := unitInterval)).constant_of_mapsTo (T := P.punctures)
    (f := fun t => (P.boundaryTorus.symm (γ t)).1)
    (isDiscrete_iff_discreteTopology.2 P.discreteTopology_punctures)
    (continuous_fst.comp (P.boundaryTorus.symm.continuous.comp γ.continuous)).continuousOn
    (fun t _ => by
      rw [← P.torus_mem_surface_iff _ (P.boundaryTorus.symm (γ t)).2, Prod.mk.eta,
        ← coe_boundaryTorus, P.boundaryTorus.apply_symm_apply]
      exact hγ t) (mem_univ 0) (mem_univ 1)
  simpa using h

/-- A subset of the surface with a path between two boundary circles is essential. -/
theorem not_isInessential_of_ne {A : Set X} (hA : A ⊆ P.surface) {x y : X} (h : JoinedIn A x y)
    {z z' w w' : Circle} (hx : x = P.torus (z, w)) (hy : y = P.torus (z', w')) (hne : z ≠ z') :
    ¬ P.IsInessential A := by
  intro hpar
  subst hx hy
  have hx : P.torus (z, w) ∈ P.surface := hA h.source_mem
  have hy : P.torus (z', w') ∈ P.surface := hA h.target_mem
  obtain ⟨γ, hγ⟩ := h
  have h1 : JoinedIn {u : P.surface | (u : X) ∈ A} ⟨_, hx⟩ ⟨_, hy⟩ :=
    ⟨{ toFun := fun t => ⟨γ t, hA (hγ t)⟩
       continuous_toFun := by fun_prop
       source' := Subtype.ext γ.source
       target' := Subtype.ext γ.target }, hγ⟩
  obtain ⟨δ, hδ⟩ := hpar.joinedIn h1 (P.torus_mem_boundary _) (P.torus_mem_boundary _)
  refine hne ?_
  simpa using P.fst_eq_of_path (x := P.boundaryTorus (z, w)) (y := P.boundaryTorus (z', w'))
    { toFun := fun t => ⟨δ t, hδ t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (show (δ 0 : X) = _ from congrArg Subtype.val δ.source)
      target' := Subtype.ext (show (δ 1 : X) = _ from congrArg Subtype.val δ.target) }
    fun t => (δ t).2

end Torus

/-- Transversality is symmetric. -/
theorem IsTransverse.symm {P : MeridionalSurface ν X} {Q : MeridionalSurface ν' X}
    (h : IsTransverse P Q) : IsTransverse Q P := fun x hx => by
  obtain ⟨Φ, hΦ, hy⟩ := h x hx.symm
  exact ⟨Φ.trans exchange.toOpenPartialHomeomorph, ⟨hΦ, mem_univ _⟩, fun y hys => (hy y hys.1).symm⟩

namespace Coorientation

variable {P : MeridionalSurface ν X} (c : P.Coorientation)

theorem changesSign_side {x : X} (hx : x ∈ P.surface) : ChangesSign c.side x
  | .zero => Filter.Frequently.filter_mono (f := pure x)
      (Filter.frequently_pure.2 (sign_eq_zero_iff.2 ((c.side_eq_zero_iff x).2 hx))) (pure_le_nhds x)
  | .neg => (c.frequently_side x hx).2.mono fun _ => sign_neg
  | .pos => (c.frequently_side x hx).1.mono fun _ => sign_pos

/-- Near a puncture the side function has the sign of the puncture after it and the other sign
before it. -/
theorem eventually_sign_side (z : P.punctures) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w, (SignType.sign (c.side (P.torus (z * Circle.exp s, w))) : ℤ) =
      P.sign c z * SignType.sign s := by
  obtain ⟨r, hr0, hr⟩ :=
    exists_sign_eq P.boundaryTorus P.isProperSubmanifold P.torus_mem_surface_iff
    c.side_eq_zero_iff c.continuousAt_side (fun _ => c.changesSign_side) z.2
  simp only [coe_boundaryTorus] at hr
  have hpos := hr.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  rcases lt_or_gt_of_ne hr0 with h | h
  · have h1 : P.sign c z = -1 := if_neg fun h1 => by
      obtain ⟨s, ⟨hs, hs0⟩, hs1⟩ := ((hpos.and self_mem_nhdsWithin).and h1).exists
      have h2 := hs 1
      rw [sign_pos hs1, sign_neg (mul_neg_of_neg_of_pos h hs0)] at h2
      exact absurd h2 (by decide)
    filter_upwards [hr] with s hs w
    rw [hs, sign_mul, SignType.coe_mul, sign_neg h, h1]
    rfl
  · have h1 : P.sign c z = 1 := if_pos <| by
      filter_upwards [hpos, self_mem_nhdsWithin] with s hs hs0
      rw [← sign_eq_one_iff, hs, sign_pos (mul_pos h hs0)]
    filter_upwards [hr] with s hs w
    rw [hs, sign_mul, SignType.coe_mul, sign_pos h, h1]
    rfl

/-- The surface determines the signs of the side function near it up to a common sign. -/
theorem eventually_sign_eq_or_eq_neg {P' : MeridionalSurface ν' X} (c' : P'.Coorientation)
    (h : P'.surface = P.surface) :
    (∀ᶠ x in 𝓝ˢ P.surface, SignType.sign (c'.side x) = SignType.sign (c.side x)) ∨
      ∀ᶠ x in 𝓝ˢ P.surface, SignType.sign (c'.side x) = -SignType.sign (c.side x) := by
  obtain ⟨x, hx⟩ := P.isPlanar.1.nonempty
  exact Published5.eventually_sign_eq_or_eq_neg P.isProperSubmanifold P.isPlanar.1.isPreconnected
    c.side_eq_zero_iff (h ▸ c'.side_eq_zero_iff) c.continuousAt_side
      (h ▸ c'.continuousAt_side) hx hx
    (c.changesSign_side hx) (c'.changesSign_side (h ▸ hx))

end Coorientation

section OfZeros

variable {τ : Circle × Circle ≃ₜ TopManifold.boundary 3 X} {h : X → ℝ}

/-- A function on the exterior that changes its sign across its zeros on the boundary, which are
meridians, gives a meridional surface if its zeros form a connected planar surface. -/
def ofZeros (hM : TopManifold.IsClosedManifold 3 M) (hν : IsOpenEmbedding ν)
    (E : X ≃ₜ Knot.neighbourhoodExterior ν) (hE : ∀ p, (E (τ p) : M) = ν (p.1, p.2))
    (hS : TopManifold.IsProperSubmanifold 3 2 {x | h x = 0})
    (hplane : IsConnected {x | h x = 0} ∧ ∃ f : {x | h x = 0} → ℂ, IsEmbedding f)
    (hne : ∃ p, h (τ p) = 0)
    (hcross : ∀ p, h (τ p) = 0 → ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w,
      SignType.sign (h (τ (p.1 * Circle.exp s, w))) = SignType.sign (c * s)) :
    MeridionalSurface ν X where
  isClosedManifold := hM
  isOpenEmbedding := hν
  exterior := E
  surface := {x | h x = 0}
  isProperSubmanifold := hS
  isPlanar := hplane
  exists_meridians := exists_meridian_circles (Subtype.val_injective.comp E.injective) hE hne hcross

/-- The function then tells the two sides of the surface apart. -/
def Coorientation.ofCrosses {P : MeridionalSurface ν X} (hP : P.surface = {x | h x = 0})
    (hcont : ∀ᶠ x in 𝓝ˢ {x | h x = 0}, ContinuousAt h x) (hne : ∃ p, h (τ p) = 0)
    (hcross : ∀ p, h (τ p) = 0 → ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w,
      SignType.sign (h (τ (p.1 * Circle.exp s, w))) = SignType.sign (c * s)) :
    P.Coorientation where
  side := h
  side_eq_zero_iff _ := hP ▸ Iff.rfl
  continuousAt_side := hP ▸ hcont
  frequently_side := hP ▸ forall_frequently (hP ▸ P.isProperSubmanifold)
    (hP ▸ P.isPlanar.1.isPreconnected) hcont hne hcross

end OfZeros

end Published5.MeridionalSurface
