/-
Isotopies of a surface into the boundary that keep its boundary fixed, and the boundary slope of
an essential surface.
-/
import Canon.Slope.EssentialBoundarySlope
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.Slope.BoundarySlope
import Canon.Lemmas.Slope.SlopeCurveLoop
import Canon.Lemmas.Surface.TorusSeparation
import Canon.Lemmas.TopManifold.Boundary

/-!
# Pushing a surface into the boundary with its boundary fixed

If a subset `F` of a space `M` is isotopic into the boundary of `M` with its own boundary fixed,
the last stage of the isotopy is a map of `F` into the boundary of `M` that fixes the boundary
points of `F`.  Two consequences obstruct such an isotopy.

* Every path of `F` between boundary points of `F` is homotopic in `M`, with fixed end points, to
  a path in the boundary of `M` (`IsIsotopicIntoBoundaryRelBoundary.exists_homotopic`).
* Every loop of boundary points of `F` that is null-homotopic in `F` is null-homotopic in the
  boundary of `M` (`IsIsotopicIntoBoundaryRelBoundary.nullhomotopic`).

The condition is invariant under homeomorphisms of the ambient space
(`isIsotopicIntoBoundaryRelBoundary_image_iff`).

The boundary slope of an essential surface is unique (`Knot.Tube.IsBoundarySlopeOf.unique`), and
it is the quotient of any pair that the surface has as a boundary slope
(`Knot.Tube.isBoundarySlopeOf_iff_of_hasBoundarySlope`).  The boundary circles of the surface
bound no disc of the boundary torus (`Knot.Tube.IsBoundarySlopeOf.exists_loop_not_boundsDisk`).
-/

open scoped Manifold ContDiff
open Set Topology unitInterval

namespace Manifold3

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {F : Set M}

/-- If `F` is isotopic into the boundary of `M` with its boundary fixed, every path of `F`
between two boundary points of `F` is homotopic in `M`, with fixed end points, to a path in the
boundary of `M`: the isotopy moves the path, and its end points stay where they are. -/
theorem IsIsotopicIntoBoundaryRelBoundary.exists_homotopic
    (h : IsIsotopicIntoBoundaryRelBoundary F) {x y : F} (α : Path x y)
    (hx : x ∈ TopManifold.boundary 2 F) (hy : y ∈ TopManifold.boundary 2 F) :
    ∃ β : Path (x : M) (y : M), range β ⊆ TopManifold.boundary 3 M ∧
      (α.map continuous_subtype_val).Homotopic β := by
  obtain ⟨h, hc, -, h0, hfix, h1⟩ := h
  let β : Path (x : M) (y : M) :=
    { toFun := fun s => h (α s, 1)
      continuous_toFun := hc.comp (by fun_prop)
      source' := by rw [α.source]; exact hfix x hx 1
      target' := by rw [α.target]; exact hfix y hy 1 }
  refine ⟨β, ?_, ⟨?_⟩⟩
  · rintro _ ⟨s, rfl⟩
    exact h1 (α s)
  · exact
      { toFun := fun p => h (α p.2, p.1)
        continuous_toFun := hc.comp (by fun_prop)
        map_zero_left := fun s => h0 (α s)
        map_one_left := fun s => rfl
        prop' := by
          intro t s hs
          rcases hs with rfl | hs
          · show h (α 0, t) = (α.map continuous_subtype_val) 0
            rw [α.source, Path.source]
            exact hfix x hx t
          · rw [mem_singleton_iff] at hs
            subst hs
            show h (α 1, t) = (α.map continuous_subtype_val) 1
            rw [α.target, Path.target]
            exact hfix y hy t }

/-- If `F` is isotopic into the boundary of `M` with its boundary fixed, a loop of boundary
points of `F` that is null-homotopic in `F` is null-homotopic in the boundary of `M`: the last
stage of the isotopy carries a contraction of the loop into the boundary and does not move the
loop.  The boundary of `M` is given as a set `B`. -/
theorem IsIsotopicIntoBoundaryRelBoundary.nullhomotopic
    (h : IsIsotopicIntoBoundaryRelBoundary F) {B : Set M} (hB : TopManifold.boundary 3 M = B)
    (c : C(Circle, F)) (hc : ∀ u, c u ∈ TopManifold.boundary 2 F) (hnull : c.Nullhomotopic)
    (γ : C(Circle, B)) (hγ : ∀ u, (γ u : M) = c u) : γ.Nullhomotopic := by
  obtain ⟨h, hcont, -, -, hfix, h1⟩ := h
  let r : C(F, B) :=
    ⟨fun x => ⟨h (x, 1), hB ▸ h1 x⟩, Continuous.subtype_mk (hcont.comp (by fun_prop)) _⟩
  have hr : γ = r.comp c := by
    ext u
    show (γ u : M) = h (c u, 1)
    rw [hfix (c u) (hc u) 1, hγ u]
  rw [hr]
  exact hnull.comp_right r

/-- A homeomorphism of the ambient space carries a set that is isotopic into the boundary with
its boundary fixed to such a set. -/
theorem IsIsotopicIntoBoundaryRelBoundary.image (e : M ≃ₜ N)
    (h : IsIsotopicIntoBoundaryRelBoundary F) : IsIsotopicIntoBoundaryRelBoundary (e '' F) := by
  obtain ⟨h, hc, hemb, h0, hfix, h1⟩ := h
  refine ⟨fun p => e (h ((e.image F).symm p.1, p.2)), ?_, fun t => ?_, fun y => ?_,
    fun y hy t => ?_, fun y => ?_⟩
  · exact e.continuous.comp (hc.comp (by fun_prop))
  · exact e.isEmbedding.comp ((hemb t).comp (e.image F).symm.isEmbedding)
  · show e (h ((e.image F).symm y, 0)) = y
    rw [h0]
    exact congrArg Subtype.val ((e.image F).apply_symm_apply y)
  · show e (h ((e.image F).symm y, t)) = y
    have hy' : (e.image F).symm y ∈ TopManifold.boundary 2 F := by
      rw [← TopManifold.preimage_boundary (e.image F)]
      show (e.image F) ((e.image F).symm y) ∈ TopManifold.boundary 2 ↥(e '' F)
      rwa [(e.image F).apply_symm_apply]
    rw [hfix _ hy' t]
    exact congrArg Subtype.val ((e.image F).apply_symm_apply y)
  · rw [← TopManifold.image_boundary (n := 3) e]
    exact mem_image_of_mem e (h1 _)

/-- Being isotopic into the boundary with the boundary fixed is invariant under homeomorphisms
of the ambient space. -/
theorem isIsotopicIntoBoundaryRelBoundary_image_iff (e : M ≃ₜ N) :
    IsIsotopicIntoBoundaryRelBoundary (e '' F) ↔ IsIsotopicIntoBoundaryRelBoundary F := by
  refine ⟨fun h => ?_, fun h => h.image e⟩
  have h' := h.image e.symm
  rwa [← image_comp, e.symm_comp_self, image_id] at h'

end Manifold3

namespace Knot.Tube

/-- **A slope curve bounds no disc of the boundary torus.**  In the angular coordinates
`(u, w) ↦ T i (arg u, w)` of the `i`-th boundary torus of a tube, a simple closed curve of slope
`p/q` is the image of an embedded circle of the torus `Circle × Circle` that does not bound a
disc of the torus: its class `(q, p)` is not zero, `p` and `q` being coprime. -/
theorem IsSlopeCurve.exists_loop_not_boundsDisk {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n} {T : Tube L}
    {i : Fin n} {C : Set M} {p q : ℤ} (hC : T.IsSlopeCurve i C p q) :
    ∃ γ : C(Circle, Circle × Circle), Function.Injective γ ∧
      (range fun u : Circle => T i (Complex.arg ((γ u).1 : ℂ), ((γ u).2 : ℂ))) = C ∧
      ¬ Surface.BoundsDisk (range γ) := by
  obtain ⟨γ, hγ, hrange, hq, hp⟩ := hC.exists_loop
  refine ⟨γ, hγ, hrange, fun h => ?_⟩
  have hemb : IsEmbedding γ := (γ.continuous.isClosedEmbedding hγ).isEmbedding
  have h0 := (Surface.boundsDisk_range_torus_iff_loopClass_eq_zero hemb).1 h
  have h1 : Circle.degree (ContinuousMap.fst.comp γ) = 0 := congrFun h0 0
  have h2 : Circle.degree (ContinuousMap.snd.comp γ) = 0 := congrFun h0 1
  rw [hq] at h1
  rw [hp] at h2
  have hc := hC.isCoprime
  rw [h1, h2] at hc
  exact not_isCoprime_zero_zero hc

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Link (𝓡 3) M 1} {T : Tube K} {o : Manifold.Orientation (𝓡 3) M}
  {F : Set ↥T.exterior} {s s' : OnePoint ℚ}

/-- The quotient in `ℚ ∪ {∞}` of a pair of integers does not change when both change sign. -/
theorem slope_ofPair_neg_neg (a b : ℤ) : Slope.ofPair (-a) (-b) = Slope.ofPair a b := by
  unfold Slope.ofPair
  by_cases hb : b = 0
  · simp [hb]
  · rw [if_neg (neg_ne_zero.2 hb), if_neg hb]
    push_cast
    rw [neg_div_neg_eq]

/-- An essential surface with a boundary slope is connected. -/
theorem IsBoundarySlopeOf.isConnected (h : T.IsBoundarySlopeOf o F s) : IsConnected F := h.1

/-- An essential surface with a boundary slope is two-sided. -/
theorem IsBoundarySlopeOf.isTwoSided (h : T.IsBoundarySlopeOf o F s) : Manifold3.IsTwoSided F :=
  h.2.1

/-- An essential surface with a boundary slope is injective on fundamental groups. -/
theorem IsBoundarySlopeOf.isPi1Injective (h : T.IsBoundarySlopeOf o F s) :
    Manifold3.IsPi1Injective F := h.2.2.1

/-- An essential surface with a boundary slope is not isotopic into the boundary with its
boundary fixed. -/
theorem IsBoundarySlopeOf.not_isIsotopicIntoBoundaryRelBoundary
    (h : T.IsBoundarySlopeOf o F s) : ¬ Manifold3.IsIsotopicIntoBoundaryRelBoundary F :=
  h.2.2.2.1

/-- The boundary slope of an essential surface is the quotient `b/a` of a pair for which the
surface has boundary slope `b/a` in the canonical tube. -/
theorem IsBoundarySlopeOf.exists_hasBoundarySlope (h : T.IsBoundarySlopeOf o F s) :
    ∃ a b : ℤ, T.HasBoundarySlope o F b a ∧ s = Slope.ofPair b a := h.2.2.2.2

/-- **No boundary circle of an essential surface with a boundary slope bounds a disc in the
boundary torus.**  The boundary of the surface is not empty, and in the angular coordinates
`(u, w) ↦ T 0 (arg u, w)` of the boundary torus each of its components is the image of an
embedded circle of the torus `Circle × Circle` that bounds no disc of the torus. -/
theorem IsBoundarySlopeOf.exists_loop_not_boundsDisk (h : T.IsBoundarySlopeOf o F s) :
    (Subtype.val '' F ∩ T.boundaryTorus 0).Nonempty ∧
      ∀ x ∈ Subtype.val '' F ∩ T.boundaryTorus 0,
        ∃ γ : C(Circle, Circle × Circle), Function.Injective γ ∧
          (range fun u : Circle => T 0 (Complex.arg ((γ u).1 : ℂ), ((γ u).2 : ℂ))) =
            connectedComponentIn (Subtype.val '' F ∩ T.boundaryTorus 0) x ∧
          ¬ Surface.BoundsDisk (range γ) := by
  obtain ⟨a, b, hab, -⟩ := h.exists_hasBoundarySlope
  exact ⟨hab.hasSlopeCurves.1, fun x hx => (hab.hasSlopeCurves.2 x hx).exists_loop_not_boundsDisk⟩

/-- If a surface has boundary slope `p/q` in a canonical tube, then a point `s` of `ℚ ∪ {∞}` is
its boundary slope as an essential surface exactly when the surface is essential and
`s = p/q`: the two pairs that the surface admits have the same quotient. -/
theorem isBoundarySlopeOf_iff_of_hasBoundarySlope [T2Space M] {p q : ℤ}
    (hF : T.HasBoundarySlope o F p q) :
    T.IsBoundarySlopeOf o F s ↔ IsConnected F ∧ Manifold3.IsTwoSided F ∧
      Manifold3.IsPi1Injective F ∧ ¬ Manifold3.IsIsotopicIntoBoundaryRelBoundary F ∧
        s = Slope.ofPair p q := by
  constructor
  · rintro ⟨h1, h2, h3, h4, a, b, hab, rfl⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    rcases hF.eq_or_eq_neg hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact slope_ofPair_neg_neg p q
  · rintro ⟨h1, h2, h3, h4, rfl⟩
    exact ⟨h1, h2, h3, h4, q, p, hF, rfl⟩

/-- **The boundary slope of an essential surface is unique**: it does not depend on the boundary
circle chosen, nor on the direction in which the circle is run through. -/
theorem IsBoundarySlopeOf.unique [T2Space M] (h : T.IsBoundarySlopeOf o F s)
    (h' : T.IsBoundarySlopeOf o F s') : s = s' := by
  obtain ⟨a, b, hab, rfl⟩ := h.exists_hasBoundarySlope
  exact ((isBoundarySlopeOf_iff_of_hasBoundarySlope hab).1 h').2.2.2.2.symm

/-- An essential surface has boundary slope `∞` exactly when its boundary circles are meridians
of the knot. -/
theorem IsBoundarySlopeOf.eq_infty_iff [T2Space M] (h : T.IsBoundarySlopeOf o F s) :
    s = OnePoint.infty ↔ T.HasBoundarySlope o F 1 0 := by
  obtain ⟨a, b, hab, rfl⟩ := h.exists_hasBoundarySlope
  constructor
  · intro hs
    have ha : a = 0 := by
      by_contra ha
      unfold Slope.ofPair at hs
      rw [if_neg ha] at hs
      exact OnePoint.coe_ne_infty _ hs
    subst ha
    have hb : b = 1 ∨ b = -1 := by
      have h1 : IsUnit b := isCoprime_zero_right.1 hab.isCoprime
      exact Int.isUnit_iff.1 h1
    rcases hb with rfl | rfl
    · exact hab
    · simpa using hab.neg
  · intro h10
    rcases hab.eq_or_eq_neg h10 with ⟨-, h0⟩ | ⟨-, h0⟩
    · unfold Slope.ofPair
      rw [if_pos h0.symm]
    · unfold Slope.ofPair
      rw [if_pos (by omega)]

/-- A homeomorphism of exteriors that carries surfaces of a given boundary slope to surfaces of
that boundary slope carries an essential surface to an essential surface of the same boundary
slope: connectedness, two-sidedness, injectivity on fundamental groups and the absence of an
isotopy into the boundary are invariant under homeomorphisms. -/
theorem IsBoundarySlopeOf.image {T' : Tube K} (e : ↥T.exterior ≃ₜ ↥T'.exterior)
    (he : ∀ p q : ℤ, T.HasBoundarySlope o F p q → T'.HasBoundarySlope o (e '' F) p q)
    (h : T.IsBoundarySlopeOf o F s) : T'.IsBoundarySlopeOf o (e '' F) s := by
  obtain ⟨h1, h2, h3, h4, a, b, hab, rfl⟩ := h
  exact ⟨h1.image e e.continuous.continuousOn, (Manifold3.isTwoSided_image_homeomorph_iff e).2 h2,
    h3.image e, fun h5 => h4 ((Manifold3.isIsotopicIntoBoundaryRelBoundary_image_iff e).1 h5),
    a, b, he b a hab, rfl⟩

/-- If the boundary slope of an essential surface, in the sense of an injective surface that is
not parallel to the boundary, is `s`, and the surface is also essential in the sense of
incompressibility and boundary-incompressibility, then `s` is the quotient of a pair `(p, q)`
that is a boundary slope of the knot. -/
theorem IsBoundarySlopeOf.exists_isBoundarySlope (h : T.IsBoundarySlopeOf o F s)
    (hF : Manifold3.IsEssentialSurface F) :
    ∃ p q : ℤ, Knot.IsBoundarySlope o K p q ∧ s = Slope.ofPair p q := by
  obtain ⟨a, b, hab, rfl⟩ := h.exists_hasBoundarySlope
  have hc := hab.isCoprime
  refine ⟨b, a, ⟨?_, b, a, hc, mul_comm b a, T, F, hF, hab⟩, rfl⟩
  by_contra h0
  rw [not_or, not_not, not_not] at h0
  rw [h0.1, h0.2] at hc
  exact not_isCoprime_zero_zero hc

end Knot.Tube
