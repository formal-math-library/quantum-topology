/-
Tests for finite type invariants of integral homology 3-spheres.
-/
import Canon.Manifold3.FiniteType
import Canon.Manifold3.FiniteType.Witnesses.YGraphRow
import Canon.Manifold3.HomologySphere.Sanity
import Canon.Manifold3.OrientedSurgery.Sanity
import Canon.Knot.Framing.Sanity
import Canon.Knot.UnitFramed.Sanity
import Canon.Knot.IntFramed
import Canon.Knot.Standard
import Canon.Knot.Seifert.Sanity
import Canon.Knot.LinkingNumber
import Canon.Clasper.Graph.Sanity
import Canon.Clasper.YFiltration
import Canon.Lemmas.Checks.Manifold3.BoundaryFiltration
import Canon.Lemmas.Checks.Manifold3.LinkBracketFraming
import Canon.Lemmas.Checks.Manifold3.YGraphBracket
import Canon.Lemmas.Clasper.TubeSurgery
import Canon.Lemmas.Clasper.SphereYSimplyConnected
import Canon.Lemmas.Clasper.SurgeryStage
import Canon.Lemmas.Clasper.YSurgery
import Canon.Lemmas.Clasper.YHomology
import Canon.Lemmas.Clasper.TorusY.Surgery
import Canon.Lemmas.FundamentalGroup.FlatTorus
import Canon.Lemmas.DehnSurgery.BorromeanSurgery
import Canon.Lemmas.Combinatorics.SubsetSums
import Canon.Lemmas.Knot.BorromeanDiscs
import Canon.Lemmas.Knot.SphereTubeWinding
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Knot.SeifertNullHomologous
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.OpenBookSeifert
import Canon.Lemmas.Knot.TorusKnotFraming
import Canon.Lemmas.Knot.TrefoilFibration
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Manifold3.AlgebraicallySplitFiltration
import Canon.Lemmas.Manifold3.BoundaryLink
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.Manifold3.SphereQuotientOrientation
import Canon.Lemmas.Manifold3.SurgeryHomologySphere
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Manifold.Orientation.Sphere
import Canon.WRT.LinkTrace
import Mathlib.Analysis.Convex.Contractible
import Canon.Lemmas.ComplementaryLemmas.GraphClasper.Disconnected
import Canon.Lemmas.ComplementaryLemmas.PoincareSphere.Chirality

/-!
# Tests for finite type invariants of integral homology 3-spheres

* The set of homology spheres: the 3-sphere has a class, every element is a class, and two
  homology spheres have the same class exactly when an orientation-preserving diffeomorphism
  carries one to the other; the Poincaré homology sphere, with any orientation, has a class
  other than that of the 3-sphere, and other than that of its mirror image.
* Algebraically split links: links with at most one component in a homology sphere, links whose
  components bound discs off the other components, the trivial links of the 3-sphere (those of
  `ℝ³` are outside the domain), every link of the 3-sphere exactly when its linking numbers
  vanish, the Borromean rings (each curve
  bounds a disc off each of the other two); the great circle of the 3-sphere with the parallel
  of its tube with `k` twists is algebraically split exactly for `k = 0` (for `k = ±1` it is
  the Hopf link), in agreement with the linking number of the 3-sphere.
* Boundary links: a knot with a Seifert surface, every knot of the 3-sphere, such as the trefoil,
  the trivial links of `ℝ³` and of the 3-sphere, sublinks; every component of a boundary link has
  a Seifert surface off the other components; a boundary link is algebraically split, so the Hopf
  link is not a boundary link.
* Y-graphs: the Y-clasper of the 3-sphere is one, with a closed surgery result; they have three
  edges and are allowable; surgery on one is a `Y_1`-surgery; the empty clasper, the standard
  clasper with two disk-leaves and a clasper with one node and three leaves that is not connected
  are not Y-graphs.  Surgery on the Y-clasper of the 3-sphere gives
  an integral homology sphere, so this Y-graph has an alternating sum, a member of the submodule
  of index `1` of the filtration by Y-graphs.  More generally, surgery on any Y-graph in an
  integral homology sphere exists and gives an integral homology sphere, so every Y-graph in a
  homology sphere has an alternating sum.
* Surgery on a Y-graph can change the manifold: the Y-clasper of the flat 3-torus, whose leaves
  run around the three circles, is a Y-graph, and surgery along the six solid tori of its framed
  link gives manifolds with a non-commutative fundamental group, none of them homeomorphic to
  the torus.  The torus is not an integral homology sphere, so this Y-graph has no alternating
  sum in the free module on the set of homology spheres.
* Alternating sums: for the empty link it is the class of the manifold, for a knot the class of
  the manifold minus the class of the surgered one; it is unique, and exists only in a homology
  sphere; a framed knot of the 3-sphere has one exactly when it is unit-framed; for the great
  circle of the 3-sphere with framing `±1` it is `0`, and with framing `0` there is none; for
  the trefoil with framing `1` it is the class of the 3-sphere minus another class; the
  augmentation kills the alternating sums of non-empty links and families.
* Alternating sums of links with several components: an algebraically split link of the
  3-sphere has one exactly when it is unit-framed (the surgery along every sublink exists and
  gives an integral homology sphere), and a framed link of the 3-sphere that has one is
  unit-framed; the Borromean rings with framings `±1` have one, a member of the submodule of
  index `3` of the filtration by algebraically split links; the Hopf link with equal framings
  `±1` has none, although each of its components has one.
* Framed links: in an integral homology sphere an algebraically split link with framings `±1` has
  exactly one alternating sum, whatever tube gives the framings; its unit-framed tubes have one
  exactly when they preserve the orientation, and the mirror image of the tube of the great circle
  of the 3-sphere with framing `±1` has none.
* Disjoint Y-graphs in an integral homology sphere have exactly one alternating sum, whatever solid
  tori are taken around their framed links.
* The three filtrations start with the whole module, decrease and lie in the kernel of the
  augmentation from index `1` on.
* Finite type invariants: an invariant has degree `d` for one of the three filtrations exactly
  when it vanishes at the alternating sums of the links or families with `d + 1` members; the
  augmentation has every degree for the three filtrations; an invariant of degree `0` does not
  change under surgery on a knot with framing `±1`, or on a Y-graph; the coefficient of the
  class of the 3-sphere is not of degree `0` for the links, as surgery on the trefoil shows;
  sums and multiples; an invariant of degree `d` factors through the quotient by the submodule
  of index `d + 1`; the filtration by boundary links lies in the filtration by algebraically
  split links, so an invariant of `F^as`-degree `d` has `F^b`-degree `d`; with respect to a
  family that is none of the three filtrations no linear form has a degree.
* Surgery in stages: the alternating sum of `d + 1` disjoint Y-graphs is the alternating sum of
  the first `d` of them minus an alternating sum of `d` disjoint Y-graphs in the manifold
  obtained by surgery on the last one; so the filtration by Y-graphs is decreasing, and an
  invariant of `F^Y`-degree `d` has every larger `F^Y`-degree.  The manifolds in the alternating
  sum of a family of Y-graphs in `M` are `Y_1`-equivalent to `M`; so in a homology sphere they
  are homology spheres by themselves, and the alternating sum of a family of disjoint Y-graphs
  exists as soon as the surgeries along its subfamilies exist.
* Non-zero alternating sums of Y-graphs: surgery on the Y-clasper of the 3-sphere whose leaves are
  unknots with one twist gives a homology sphere which is not simply connected, so its alternating
  sum is not zero; for every `d`, the alternating sum of `d` disjoint copies of it contains the
  class of the 3-sphere with the coefficient `1`.  So no submodule of the filtration by Y-graphs is
  zero, and the coefficient of the class of the 3-sphere is of no `F^Y`-degree.
* Link with the clasper filtration of Habiro (`Clasper.yFiltration`, on the free abelian group
  on the manifolds `Y_1`-equivalent to a given one): the alternating sum of a family of `d`
  Y-graphs is an alternating sum of an allowable scheme of degree `d` there, and an invariant
  of degree `d` in that sense kills the alternating sums of `d + 1` Y-graphs.
-/

namespace Manifold3.FiniteTypeSanity

open scoped Manifold ContDiff

open Metric unitInterval

universe u

/-! ### The set of homology spheres -/

/-- The 3-sphere with its standard orientation, as a closed oriented 3-manifold. -/
noncomputable def sphere : BordismB.ClosedOrientedManifold 3 where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  orientation := Manifold.sphereOrientation 3

/-- The 3-sphere is an integral homology sphere. -/
theorem isIntegralHomologySphere_sphere : IsIntegralHomologySphere (𝓡 3) sphere.carrier :=
  Manifold3.isIntegralHomologySphere_sphere

/-- Orientation-preserving diffeomorphism is an equivalence relation on the closed oriented
3-manifolds which are integral homology spheres. -/
theorem diffeomorphic_equivalence :
    Equivalence fun M N : {M : BordismB.ClosedOrientedManifold 3 //
      IsIntegralHomologySphere (𝓡 3) M.carrier} =>
      M.1.orientation.Diffeomorphic N.1.orientation where
  refl M := ⟨Diffeomorph.refl _ _ _, M.1.orientation.preserves_diffeomorph_refl⟩
  symm := fun ⟨f, hf⟩ => ⟨f.symm, hf.diffeomorph_symm⟩
  trans := fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f.trans g, hf.diffeomorph_trans hg⟩

/-- Two integral homology spheres have the same class exactly when some orientation-preserving
diffeomorphism carries one to the other. -/
theorem mk_eq_mk_iff (M M' : BordismB.ClosedOrientedManifold 3)
    (h : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (h' : IsIntegralHomologySphere (𝓡 3) M'.carrier) :
    HomologySphereClass.mk M h = HomologySphereClass.mk M' h' ↔
      M.orientation.Diffeomorphic M'.orientation := by
  constructor
  · intro e
    exact diffeomorphic_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact e)
  · intro e
    exact Quot.sound e

/-- Every element of the set of homology spheres is the class of an integral homology sphere. -/
theorem exists_mk_eq (x : HomologySphereClass) :
    ∃ (M : BordismB.ClosedOrientedManifold 3) (h : IsIntegralHomologySphere (𝓡 3) M.carrier),
      HomologySphereClass.mk M h = x := by
  induction x using Quot.ind with
  | mk a => exact ⟨a.1, a.2, rfl⟩

/-- Example. A closed oriented 3-manifold has the class of the 3-sphere exactly when some
orientation-preserving diffeomorphism carries the 3-sphere to it. -/
theorem mk_sphere_eq_iff (M : BordismB.ClosedOrientedManifold 3)
    (h : IsIntegralHomologySphere (𝓡 3) M.carrier) :
    HomologySphereClass.mk sphere isIntegralHomologySphere_sphere = HomologySphereClass.mk M h ↔
      (Manifold.sphereOrientation 3).Diffeomorphic M.orientation :=
  mk_eq_mk_iff sphere M _ h

/-- Example. The set of homology spheres has more than one element: the Poincaré homology
sphere has an orientation, and with each of its orientations its class is not the class of the
3-sphere. -/
theorem mk_poincareSphere_ne_mk_sphere :
    Nonempty (Manifold.Orientation (𝓡 3) PoincareSphere) ∧
      ∀ o : Manifold.Orientation (𝓡 3) PoincareSphere,
        HomologySphereClass.mk { carrier := PoincareSphere, orientation := o }
            isIntegralHomologySphere_poincareSphere ≠
          HomologySphereClass.mk sphere isIntegralHomologySphere_sphere := by
  refine ⟨SphereQuotient.isOrientable Quaternion.binaryIcosahedral, fun o e => ?_⟩
  obtain ⟨f, -⟩ := (mk_eq_mk_iff _ _ _ _).1 e
  exact PoincareSphere.not_nonempty_homeomorph_sphere ⟨f.toHomeomorph⟩

/-- Example. The orientation matters: the Poincaré homology sphere is not diffeomorphic to its
mirror image by an orientation-preserving diffeomorphism, so the two orientations of the one
manifold have different classes. -/
theorem mk_poincareSphere_ne_mk_neg (o : Manifold.Orientation (𝓡 3) PoincareSphere) :
    HomologySphereClass.mk { carrier := PoincareSphere, orientation := o }
        isIntegralHomologySphere_poincareSphere ≠
      HomologySphereClass.mk { carrier := PoincareSphere, orientation := -o }
        isIntegralHomologySphere_poincareSphere :=
  fun e => ComplementaryLemmas.PoincareSphere.not_diffeomorphic_neg o ((mk_eq_mk_iff _ _ _ _).1 e)

/-! ### Algebraically split links -/

section Links

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- A link is algebraically split exactly when it lies in an integral homology sphere and, for
any two distinct components, every
homomorphism from the fundamental group of the complement of the first one to a commutative
group kills the loop which runs once along the second one. -/
theorem isAlgebraicallySplit_iff_forall_monoidHom (L : Knot.Link (𝓡 3) M n) :
    IsAlgebraicallySplit L ↔ IsIntegralHomologySphere (𝓡 3) M ∧
      ∀ (i j : Fin n) (h : i ≠ j) (A : Type u) [CommGroup A]
      (φ : FundamentalGroup ↥(Set.range (L i))ᶜ (linkingBase L h) →* A),
      φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (componentLoop L h))) = 1 := by
  constructor
  · intro hL
    refine ⟨hL.1, fun i j h A _ φ => ?_⟩
    have h1 := congrArg (Abelianization.lift φ) (hL.2 i j h)
    rw [map_one] at h1
    exact h1
  · intro hL
    exact ⟨hL.1, fun i j h => hL.2 i j h _ Abelianization.of⟩

/-- Outside the integral homology spheres no link is algebraically split, whatever its
components: this is the stated default. -/
theorem not_isAlgebraicallySplit_of_not_isIntegralHomologySphere (L : Knot.Link (𝓡 3) M n)
    (hM : ¬ IsIntegralHomologySphere (𝓡 3) M) : ¬ IsAlgebraicallySplit L :=
  fun h => hM h.1

/-- A link with at most one component in an integral homology sphere is algebraically split. -/
theorem isAlgebraicallySplit_of_le_one (hM : IsIntegralHomologySphere (𝓡 3) M)
    (L : Knot.Link (𝓡 3) M n) (hn : n ≤ 1) : IsAlgebraicallySplit L :=
  ⟨hM, fun i j h => absurd (Fin.ext (by omega)) h⟩

/-- The components of a sublink of an algebraically split link are pairwise unlinked as well. -/
theorem isAlgebraicallySplit_sublink {m : ℕ} (L : Knot.Link (𝓡 3) M n) (f : Fin m ↪ Fin n)
    (hL : IsAlgebraicallySplit L) : IsAlgebraicallySplit (L.sublink f) :=
  ⟨hL.1, fun i j h => hL.2 (f i) (f j) (f.injective.ne h)⟩

/-- A component that bounds a disc in the complement of another component has trivial class in
the first homology of that complement. -/
theorem linkingHomology_eq_one_of_disc (L : Knot.Link (𝓡 3) M n) {i j : Fin n} (h : i ≠ j)
    (F : closedBall (0 : ℂ) 1 → M) (hF : Continuous F)
    (hL : ∀ (t : ℝ) (ht : Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1),
      F ⟨Complex.exp (t * Complex.I), ht⟩ = L j t)
    (hi : ∀ z, F z ∉ Set.range (L i)) :
    linkingHomology L h = 1 := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have hmem : ∀ s : I, Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) ∈
      closedBall (0 : ℂ) 1 := by
    intro s
    rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]
  let c : Path (⟨Complex.exp (((2 * Real.pi * (0 : I) : ℝ) : ℂ) * Complex.I), hmem 0⟩ :
      closedBall (0 : ℂ) 1)
      ⟨Complex.exp (((2 * Real.pi * (0 : I) : ℝ) : ℂ) * Complex.I), hmem 0⟩ :=
    { toFun := fun s => ⟨Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I), hmem s⟩
      continuous_toFun := by fun_prop
      source' := rfl
      target' := by
        apply Subtype.ext
        simp only [Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero, Complex.ofReal_zero,
          zero_mul, Complex.exp_zero]
        push_cast
        exact Complex.exp_two_pi_mul_I }
  -- a loop that factors through a simply connected space is trivial in the fundamental group
  have key : ∀ {x : ↥(Set.range (L i))ᶜ} (γ : Path x x)
      (G : closedBall (0 : ℂ) 1 → ↥(Set.range (L i))ᶜ) (hG : Continuous G)
      {d : closedBall (0 : ℂ) 1} (c : Path d d) (_ : ∀ s, G (c s) = γ s),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = 1 := by
    intro x γ G hG d c hc
    have hx : G d = x := by
      have := hc 0
      simpa using this
    subst hx
    have hγ : γ = c.map hG := Path.ext (funext fun s => (hc s).symm)
    rw [hγ]
    have h1 : (c.map hG).Homotopic ((Path.refl d).map hG) :=
      (SimplyConnectedSpace.paths_homotopic c (Path.refl d)).map ⟨G, hG⟩
    have h2 : (Path.refl d).map hG = Path.refl (G d) := by
      ext s
      rfl
    rw [h2] at h1
    exact Quotient.sound h1
  unfold linkingHomology
  rw [key (componentLoop L h)
    (fun z => (⟨F z, hi z⟩ : ↥(Set.range (L i))ᶜ)) (Continuous.subtype_mk hF _) c
    (fun s => Subtype.ext (hL _ _)), map_one]

/-- A link of a homology sphere in which every component bounds a disc that misses the other
components is algebraically split.  The disc of the component `j` is a continuous map `F j` of the closed unit
disc of the plane which restricts to the component on the unit circle. -/
theorem isAlgebraicallySplit_of_discs (hM : IsIntegralHomologySphere (𝓡 3) M)
    (L : Knot.Link (𝓡 3) M n)
    (F : Fin n → closedBall (0 : ℂ) 1 → M) (hF : ∀ j, Continuous (F j))
    (hL : ∀ (j : Fin n) (t : ℝ) (ht : Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1),
      F j ⟨Complex.exp (t * Complex.I), ht⟩ = L j t)
    (hi : ∀ i j : Fin n, i ≠ j → ∀ z, F j z ∉ Set.range (L i)) :
    IsAlgebraicallySplit L :=
  ⟨hM, fun i j h => linkingHomology_eq_one_of_disc L h (F j) (hF j) (hL j) (hi i j h)⟩

end Links

/-- The flat disc bounded by the `j`-th circle of the trivial link of `ℝ³`. -/
noncomputable def flatDisc (j : ℕ) (z : closedBall (0 : ℂ) 1) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 * (j : ℝ) + (z : ℂ).re, (z : ℂ).im, 0]

/-- In `ℝ³` each circle of a trivial link is null-homologous in the complement of each other
one: the circles bound disjoint flat discs. -/
theorem linkingHomology_unlink {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    linkingHomology (Knot.unlink n) h = 1 := by
  refine linkingHomology_eq_one_of_disc _ h (flatDisc j) ?_ ?_ ?_
  · unfold flatDisc
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · simp
      fun_prop
    · simp
      fun_prop
    · simp
      exact continuous_const
  · intro t ht
    show flatDisc j _ = Knot.unlinkCurve j t
    simp [flatDisc, Knot.unlinkCurve, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · rintro z ⟨s, hs⟩
    have hs' : Knot.unlinkCurve i s = flatDisc j z := hs
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hs'
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hs'
    simp [flatDisc, Knot.unlinkCurve] at h0 h1
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have hz2 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := by
      have := Complex.sq_norm (z : ℂ)
      rw [Complex.normSq_apply] at this
      nlinarith [norm_nonneg (z : ℂ)]
    have hre : |(z : ℂ).re| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith
    have hcos := Real.cos_le_one s
    have hcos' := Real.neg_one_le_cos s
    have hij : (i : ℝ) ≠ (j : ℝ) := fun e => h (Fin.ext (by exact_mod_cast e))
    have hre' := abs_le.1 hre
    rcases lt_or_gt_of_ne (fun e => h (Fin.ext e) : (i : ℕ) ≠ (j : ℕ)) with hlt | hgt
    · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
      linarith

/-- Example. The Borromean rings are algebraically split: each of the three curves bounds, for
each of the other two, a disc in the 3-sphere that misses it. -/
theorem isAlgebraicallySplit_borromeanRings : IsAlgebraicallySplit Knot.borromeanRings := by
  refine ⟨isIntegralHomologySphere_sphere, fun i j h => ?_⟩
  have hij : ∀ i j : Fin 3, i ≠ j → i = j + 1 ∨ i = j + 2 := by decide
  rcases hij i j h with rfl | rfl
  · exact linkingHomology_eq_one_of_disc _ h (Knot.borromeanCap j one_ne_zero)
      (Knot.continuous_borromeanCap j one_ne_zero) (Knot.borromeanCap_exp j one_ne_zero)
      (Knot.borromeanCap_notMem_range_add_one j one_pos)
  · exact linkingHomology_eq_one_of_disc _ h (Knot.borromeanCap j (neg_ne_zero.2 one_ne_zero))
      (Knot.continuous_borromeanCap j _) (Knot.borromeanCap_exp j _)
      (Knot.borromeanCap_notMem_range_add_two j (by norm_num))

/-- The great circle of the 3-sphere together with the parallel of its tube with `k` twists, a
link with two components: the unlink for `k = 0`, the Hopf link for `k = 1` and `k = -1`. -/
noncomputable def twistedPair (k : ℤ) :
    Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  (Knot.SphereTube.tube k).corePair 0

/-- The first component of the twisted pair is the great circle, and the second one is the
parallel of the tube with `k` twists. -/
theorem twistedPair_apply (k : ℤ) (t : ℝ) :
    twistedPair k 0 t = Knot.SphereTube.tubeMap 0 (t, 0) ∧
      twistedPair k 1 t = Knot.SphereTube.tubeMap k (t, 1) := by
  unfold twistedPair
  rw [Knot.Tube.corePair_zero, Knot.Tube.corePair_one]
  exact ⟨rfl, rfl⟩

/-- The image of the first component of the twisted pair is the great circle. -/
theorem range_twistedPair_zero (k : ℤ) : Set.range (twistedPair k 0) = Sphere3.greatCircle := by
  have h : twistedPair k 0 = Knot.SphereTube.greatCircle 0 :=
    funext fun t => (twistedPair_apply k t).1
  rw [h, Knot.SphereTube.range_greatCircle]

/-- In the complement of the great circle, the class of the parallel of the tube with `k` twists
is trivial exactly when `k = 0`: the parallel winds `k` times around the circle. -/
theorem linkingHomology_twistedPair_eq_one_iff (k : ℤ) :
    linkingHomology (twistedPair k) (i := 0) (j := 1) (by decide) = 1 ↔ k = 0 := by
  unfold linkingHomology
  rw [← map_one Abelianization.of,
    Knot.SphereTube.abelianization_of_eq_iff (range_twistedPair_zero k), map_one]
  have h1 := Sphere3.groupEquivOfEq_congr (range_twistedPair_zero k)
    (Knot.SphereTube.range_greatCircle 0)
    (componentLoop (twistedPair k) (i := 0) (j := 1) (by decide))
    ((Knot.SphereTube.tube k).parallelLoop 0) (fun s => (twistedPair_apply k _).2)
  rw [h1, Knot.SphereTube.groupEquivOfEq_parallel k (Knot.SphereTube.range_greatCircle 0) _
      (fun _ => rfl), ← ofAdd_zero,
    Multiplicative.ofAdd.injective.eq_iff]

/-- The disc `z ↦ (Re z, Im z, -√(1 - |z|²), 0)`, `|z| ≤ 1`, in the 3-sphere: the lower half of
the great 2-sphere `x₃ = 0`, bounded by the great circle. -/
noncomputable def lowerDisc (z : closedBall (0 : ℂ) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[(z : ℂ).re, (z : ℂ).im, -Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2), 0], by
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have h1 : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      Sphere3.norm_sq_eq]
    simp only [Matrix.cons_val]
    have h2 : ‖(z : ℂ)‖ ^ 2 = (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    simp
    rw [Real.sq_sqrt h1, h2]
    ring⟩

/-- The great circle is null-homologous in the complement of the parallel of its untwisted
tube: it bounds the lower half of a great 2-sphere, which the parallel misses. -/
theorem linkingHomology_twistedPair_zero :
    linkingHomology (twistedPair 0) (i := 1) (j := 0) (by decide) = 1 := by
  have hc : Continuous lowerDisc := by
    unfold lowerDisc
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
    · simp
      fun_prop
    · simp
      exact continuous_const
  refine linkingHomology_eq_one_of_disc _ _ lowerDisc hc ?_ ?_
  · intro t ht
    rw [(twistedPair_apply _ _).1]
    apply Subtype.ext
    rw [Knot.SphereTube.coe_tubeMap, Knot.SphereTube.tubeFun_zero]
    simp [lowerDisc, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · rintro z ⟨s, hs⟩
    rw [(twistedPair_apply _ _).2] at hs
    have h2 := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 2) hs
    simp only [Knot.SphereTube.coe_tubeMap, Knot.SphereTube.tubeFun_apply_two] at h2
    have h3 : (lowerDisc z).1 2 = -Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) := by
      simp [lowerDisc]
    rw [h3] at h2
    have h4 : 0 < (Knot.SphereTube.rho (s, 1))⁻¹ * (Knot.SphereTube.twist 0 (s, 1)).re := by
      have : Knot.SphereTube.twist 0 (s, 1) = 1 := by simp [Knot.SphereTube.twist]
      rw [this]
      simpa using Knot.SphereTube.rho_pos (s, 1)
    have h5 := Real.sqrt_nonneg (1 - ‖(z : ℂ)‖ ^ 2)
    linarith

/-- Value. The great circle of the 3-sphere and the parallel of its tube with `k` twists form an
algebraically split link exactly when `k = 0`.  For `k = 1` and `k = -1` the link is the Hopf
link, which is not algebraically split. -/
theorem isAlgebraicallySplit_twistedPair_iff (k : ℤ) :
    IsAlgebraicallySplit (twistedPair k) ↔ k = 0 := by
  constructor
  · intro h
    exact (linkingHomology_twistedPair_eq_one_iff k).1 (h.2 0 1 (by decide))
  · rintro rfl
    refine ⟨isIntegralHomologySphere_sphere, fun i j h => ?_⟩
    have key : ∀ (i j : Fin 2) (h : i ≠ j), (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide
    rcases key i j h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (linkingHomology_twistedPair_eq_one_iff 0).2 rfl
    · exact linkingHomology_twistedPair_zero

/-- Non-example. The Hopf link, the great circle with the parallel of its tube with one twist,
is not algebraically split. -/
theorem not_isAlgebraicallySplit_hopf : ¬ IsAlgebraicallySplit (twistedPair 1) := fun h =>
  one_ne_zero ((isAlgebraicallySplit_twistedPair_iff 1).1 h)

/-- Agreement with the linking number of the 3-sphere. On the great circle with the parallel of
its tube with `k` twists, being algebraically split, which is read in the homology of the
complements, is the vanishing of the linking number of the two components. -/
theorem isAlgebraicallySplit_twistedPair_iff_sphereLinkingNumber (k : ℤ) :
    IsAlgebraicallySplit (twistedPair k) ↔ (twistedPair k).sphereLinkingNumber 0 1 = 0 := by
  rw [isAlgebraicallySplit_twistedPair_iff]
  unfold twistedPair
  rw [Knot.SphereTube.sphereLinkingNumber_corePair_tube]

/-- **The notion of the source in the 3-sphere, for every link.**  A link of the 3-sphere is
algebraically split exactly when the linking number of any two distinct components, given by the
integral of Gauss, is zero: the class of one component in the first homology of the complement
of the other is the meridian raised to their linking number, and the meridian has infinite
order. -/
theorem isAlgebraicallySplit_sphere_iff_sphereLinkingNumber {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsAlgebraicallySplit L ↔ ∀ i j, i ≠ j → L.sphereLinkingNumber i j = 0 := by
  obtain ⟨T, -, hT, -⟩ :=
    Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (Set.subset_univ _)
  have key : ∀ (i j : Fin n) (h : i ≠ j),
      linkingHomology L h = 1 ↔ L.sphereLinkingNumber i j = 0 := by
    intro i j h
    have hpos := (Knot.Tube.preservesOrientation_sphere_iff T).1 hT i (0, 0)
    have : PathConnectedSpace ↥(Set.range (L i))ᶜ := L.pathConnectedSpace_compl_range_sphere i
    let δ : Path (linkingBase L h) (T.framingBase i) := PathConnectedSpace.somePath _ _
    have h1 := T.abelianization_component_eq_meridian_zpow h hpos (componentLoop L h)
      (T.meridianLoop i) δ (fun _ => rfl) (fun _ => rfl)
    have h2 : Abelianization.of (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (componentLoop L h)))) =
        MulEquiv.abelianizationCongr (FundamentalGroup.fundamentalGroupMulEquivOfPath δ)
          (linkingHomology L h) := rfl
    constructor
    · intro h3
      rw [h2, h3, map_one] at h1
      exact T.abelianization_meridian_zpow_injective_sphere i (T.meridianLoop i) (fun _ => rfl)
        (show _ ^ L.sphereLinkingNumber i j = _ ^ (0 : ℤ) by rw [← h1, zpow_zero])
    · intro h3
      rw [h3, zpow_zero, h2] at h1
      exact (EmbeddingLike.map_eq_one_iff).1 h1
  exact ⟨fun hL i j h => (key i j h).1 (hL.2 i j h),
    fun hL => ⟨isIntegralHomologySphere_sphere, fun i j h => (key i j h).2 (hL i j h)⟩⟩

/-- In the 3-sphere the notion is `Knot.Link.IsAlgebraicallySplit`, which is written with the
linking numbers of the 3-sphere. -/
theorem isAlgebraicallySplit_sphere_iff {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsAlgebraicallySplit L ↔ L.IsAlgebraicallySplit :=
  isAlgebraicallySplit_sphere_iff_sphereLinkingNumber L

/-- Example. The trivial links, taken in the 3-sphere, are algebraically split. -/
theorem isAlgebraicallySplit_unlink (n : ℕ) :
    IsAlgebraicallySplit (Knot.unlink n).toSphere :=
  (isAlgebraicallySplit_sphere_iff _).2
    ((Knot.Link.isAlgebraicallySplit_toSphere _).2 fun i j _ =>
      Knot.Link.linkingNumber_unlink n i j)

/-- Non-example outside the domain. A trivial link in `ℝ³`, which is no homology sphere, is not
algebraically split, though its circles are null-homologous in each other's complements. -/
theorem not_isAlgebraicallySplit_unlink_euclidean (n : ℕ) :
    ¬ IsAlgebraicallySplit (Knot.unlink n) :=
  not_isAlgebraicallySplit_of_not_isIntegralHomologySphere _
    not_isIntegralHomologySphere_euclideanSpace

section Links

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-! ### Boundary links -/

/-- A knot with a Seifert surface is a boundary link. -/
theorem isBoundaryLink_of_isSeifertSurface (K : Knot.Link (𝓡 3) M 1) {F : Set M}
    (hF : Knot.IsSeifertSurface K F) : K.IsBoundaryLink := by
  refine ⟨fun _ => F, fun i => ?_, fun i j h => absurd (Subsingleton.elim i j) h⟩
  have hK : K.component i = K := by
    apply Knot.Link.ext
    intro j t
    have : i = j := Subsingleton.elim i j
    subst this
    rfl
  rw [hK]
  exact hF

/-- Every component of a boundary link has a Seifert surface that misses the other components. -/
theorem exists_isSeifertSurface_of_isBoundaryLink {L : Knot.Link (𝓡 3) M n}
    (h : L.IsBoundaryLink) (i : Fin n) :
    ∃ F : Set M, Knot.IsSeifertSurface (L.component i) F ∧
      ∀ j, j ≠ i → Disjoint F (Set.range (L j)) := by
  obtain ⟨F, hF, hd⟩ := h
  refine ⟨F i, hF i, fun j hj => ?_⟩
  refine (hd hj.symm).mono_right ?_
  refine subset_trans ?_ (hF j).carrier_subset
  intro x hx
  exact Set.mem_iUnion.2 ⟨0, hx⟩

/-- A sublink of a boundary link is a boundary link. -/
theorem isBoundaryLink_sublink {m : ℕ} {L : Knot.Link (𝓡 3) M n} (f : Fin m ↪ Fin n)
    (h : L.IsBoundaryLink) : (L.sublink f).IsBoundaryLink := by
  obtain ⟨F, hF, hd⟩ := h
  exact ⟨fun i => F (f i), fun i => hF (f i), fun i j hij => hd (f.injective.ne hij)⟩

/-- A component of a boundary link bounds a Seifert surface that misses every other component,
so it is null-homologous in the complement of each of them. -/
theorem linkingHomology_eq_one_of_isBoundaryLink {L : Knot.Link (𝓡 3) M n}
    (h : L.IsBoundaryLink) {i j : Fin n} (hij : i ≠ j) : linkingHomology L hij = 1 := by
  obtain ⟨F, hF, hd⟩ := exists_isSeifertSurface_of_isBoundaryLink h j
  exact hF.abelianization_knot_eq_one (hd i hij) (componentLoop L hij) fun t => rfl

/-- Property. A boundary link has Seifert surfaces such that each component avoids the surfaces
of all the other components and is null-homologous in the complement of their union.  Surfaces
that only miss the other components, and may cross one another, need not have this property. -/
theorem exists_surfaces_abelianization_component_eq_one {L : Knot.Link (𝓡 3) M n}
    (h : L.IsBoundaryLink) :
    ∃ F : Fin n → Set M, (∀ i, Knot.IsSeifertSurface (L.component i) (F i)) ∧
      ∀ j, (∀ t, L j t ∉ ⋃ i ∈ {i | i ≠ j}, F i) ∧
        ∀ {x : ↥(⋃ i ∈ {i | i ≠ j}, F i)ᶜ} (ℓ : Path x x),
          (∀ t : unitInterval, ((ℓ t : ↥(⋃ i ∈ {i | i ≠ j}, F i)ᶜ) : M) =
            L j (2 * Real.pi * t)) →
          Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) = 1 := by
  obtain ⟨F, hF, hd⟩ := h
  refine ⟨F, hF, fun j => ?_⟩
  have hdisj : Disjoint (F j) (⋃ i ∈ {i | i ≠ j}, F i) := by
    rw [Set.disjoint_iUnion₂_right]
    exact fun i hi => hd (Ne.symm hi)
  refine ⟨fun t => ?_, fun ℓ hℓ => (hF j).abelianization_knot_eq_one hdisj ℓ hℓ⟩
  exact Set.disjoint_left.1 hdisj ((hF j).carrier_subset (Set.mem_iUnion.2 ⟨0, t, rfl⟩))

/-- Property. A boundary link in an integral homology sphere is algebraically split. -/
theorem isAlgebraicallySplit_of_isBoundaryLink (hM : IsIntegralHomologySphere (𝓡 3) M)
    {L : Knot.Link (𝓡 3) M n} (h : L.IsBoundaryLink) : IsAlgebraicallySplit L :=
  ⟨hM, fun _ _ hij => linkingHomology_eq_one_of_isBoundaryLink h hij⟩

end Links

/-- Value. The great circle of the 3-sphere and the parallel of its tube with `k` twists bound
disjoint Seifert surfaces only if `k = 0`: for `k ≠ 0` no Seifert surface of one of the two
circles misses the other circle. -/
theorem eq_zero_of_isBoundaryLink_twistedPair {k : ℤ} (h : (twistedPair k).IsBoundaryLink) :
    k = 0 :=
  (isAlgebraicallySplit_twistedPair_iff k).1 (isAlgebraicallySplit_of_isBoundaryLink isIntegralHomologySphere_sphere h)

/-- Non-example. The Hopf link, the great circle with the parallel of its tube with one twist,
is not a boundary link. -/
theorem not_isBoundaryLink_hopf : ¬ (twistedPair 1).IsBoundaryLink := fun h =>
  one_ne_zero (eq_zero_of_isBoundaryLink_twistedPair h)

/-- Example. The unknot of the 3-sphere is a boundary link: it bounds a page of the open book,
half of a great 2-sphere. -/
theorem isBoundaryLink_unknot_toSphere : Knot.unknot.toSphere.IsBoundaryLink :=
  isBoundaryLink_of_isSeifertSurface _ (Knot.OpenBook.isSeifertSurface_page 1)

/-- The translation of `ℝ³` by the vector `v`, as a diffeomorphism. -/
noncomputable def translation (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toEquiv := Equiv.addRight v
  contMDiff_toFun := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_id.add contDiff_const
  contMDiff_invFun := by
    rw [contMDiff_iff_contDiff]
    exact contDiff_id.sub contDiff_const

/-- The flat unit disc of the plane `x₂ = 0` with centre `(3 i, 0, 0)`. -/
def flatDiscSet (i : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 2 = 0 ∧ (x 0 - 3 * (i : ℝ)) ^ 2 + x 1 ^ 2 ≤ 1}

/-- Example. The trivial links of `ℝ³` are boundary links: the `i`-th circle bounds the flat
unit disc with centre `(3 i, 0, 0)`, and these discs are disjoint. -/
theorem isBoundaryLink_unlink (n : ℕ) : (Knot.unlink n).IsBoundaryLink := by
  have translation_apply : ∀ v x : EuclideanSpace ℝ (Fin 3), translation v x = x + v :=
    fun _ _ => rfl
  refine ⟨fun i => flatDiscSet i, fun i => ?_, fun i j h => ?_⟩
  · have h1 := Knot.IsSeifertSurface.image (translation !₂[3 * (i : ℝ), 0, 0]) le_rfl
      (K := Knot.unknot) (K' := (Knot.unlink n).component i) ?_
      Knot.SeifertSanity.isSeifertSurface_unknot_disc
    · have h2 : (translation !₂[3 * (i : ℝ), 0, 0]) ''
          {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} = flatDiscSet i := by
        ext x
        simp only [Set.mem_image, Set.mem_ofPred_eq, flatDiscSet]
        constructor
        · rintro ⟨y, ⟨hy2, hy⟩, rfl⟩
          rw [translation_apply]
          simpa [hy2] using hy
        · rintro ⟨hx2, hx⟩
          refine ⟨x - !₂[3 * (i : ℝ), 0, 0], ⟨by simp [hx2], by simpa using hx⟩, ?_⟩
          rw [translation_apply, sub_add_cancel]
      rw [h2] at h1
      exact h1
    · ext x
      simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨j, t, rfl⟩
        refine ⟨Knot.unknotCurve t, ⟨0, t, rfl⟩, ?_⟩
        rw [translation_apply]
        show Knot.unknotCurve t + !₂[3 * (i : ℝ), 0, 0] = Knot.unlinkCurve i t
        ext l
        fin_cases l <;> simp [Knot.unknotCurve, Knot.unlinkCurve, add_comm]
      · rintro ⟨y, ⟨j, t, rfl⟩, rfl⟩
        refine ⟨0, t, ?_⟩
        rw [translation_apply]
        show Knot.unlinkCurve i t = Knot.unknotCurve t + !₂[3 * (i : ℝ), 0, 0]
        ext l
        fin_cases l <;> simp [Knot.unknotCurve, Knot.unlinkCurve, add_comm]
  · show Disjoint (flatDiscSet i) (flatDiscSet j)
    rw [Set.disjoint_left]
    rintro x ⟨-, hx⟩ ⟨-, hx'⟩
    have hne : (i : ℕ) ≠ (j : ℕ) := fun e => h (Fin.ext e)
    have h1 : |x 0 - 3 * (i : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x 1)]
    have h2 : |x 0 - 3 * (j : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (x 1)]
    have h1' := abs_le.1 h1
    have h2' := abs_le.1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
      linarith

/-- Example. The trivial links, taken in the 3-sphere, are boundary links, among them the one with
two components. -/
theorem isBoundaryLink_unlink_toSphere (n : ℕ) : (Knot.unlink n).toSphere.IsBoundaryLink :=
  (isBoundaryLink_unlink n).toSphere

/-- Example. Every knot of the 3-sphere is a boundary link, because it has a Seifert surface. -/
theorem isBoundaryLink_knot
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    K.IsBoundaryLink :=
  K.isBoundaryLink_sphere

/-- Example. The trefoil `T(2, 3)` of the 3-sphere is a boundary link: it bounds a torus with one
boundary circle, the image of a Milnor fibre of `z₁³ - z₂²` under the exchange of the two
complex coordinates. -/
theorem isBoundaryLink_trefoil : (Knot.torusKnot 2 3 (by decide)).IsBoundaryLink := by
  have h32 : Int.gcd 3 2 = 1 := by decide
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    Manifold.fact_finrank_euclideanSpace_succ 3
  refine isBoundaryLink_of_isSeifertSurface _
    (Knot.IsSeifertSurface.image (Manifold.sphereDiffeomorph (n := 3) Manifold.swapPairs) le_top
      (K := Knot.torusKnot 3 2 h32) ?_ (Knot.TrefoilFibre.isSeifertSurface_closedFibre h32 1))
  have key : ∀ (i : Fin 1) (t : ℝ), Manifold.sphereDiffeomorph (n := 3) Manifold.swapPairs
      (Knot.torusKnot 3 2 h32 i t) = Knot.torusKnot 2 3 (by decide) i t := by
    intro i t
    apply Subtype.ext
    rw [Manifold.coe_sphereDiffeomorph, Knot.TorusKnotTube.coe_torusKnot,
      Knot.TorusKnotTube.coe_torusKnot, Manifold.swapPairs_apply]
    ext j
    fin_cases j <;> simp [Knot.torusPoint]
  ext x
  simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨_, ⟨i, t, rfl⟩, key i t⟩
  · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
    exact ⟨i, t, (key i t).symm⟩

/-! ### Y-graphs -/

section YGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold J 1 X] {o : Manifold.Orientation J X} {γ : Set X}

/-- A graph clasper is a Y-graph exactly when it is connected and allowable with one node and
three edges.  So a Y-graph has three edges, each joining the node with a leaf. -/
theorem isYGraph_iff_numEdges (G : Clasper.GraphClasper o γ) :
    G.IsYGraph ↔ IsConnected G.carrier ∧ G.IsAllowable ∧ G.numNodes = 1 ∧ G.numEdges = 3 := by
  have h2 := G.two_mul_numEdges
  constructor
  · rintro ⟨h1, h3, h0, hc⟩
    refine ⟨hc, (Clasper.GraphClasper.isAllowable_iff_of_isConnected hc).2 ⟨h0, by omega⟩, h1,
      by omega⟩
  · rintro ⟨hc, ha, h1, h3⟩
    have h0 := ha.1
    exact ⟨h1, by omega, h0, hc⟩

/-- A Y-graph is an allowable clasper: it has no disk-leaf and its one component has a node. -/
theorem isAllowable_of_isYGraph {G : Clasper.GraphClasper o γ} (h : G.IsYGraph) :
    G.IsAllowable :=
  ((isYGraph_iff_numEdges G).1 h).2.1

/-- Non-example. The empty clasper is not a Y-graph. -/
theorem not_isYGraph_empty (o : Manifold.Orientation J X) (γ : Set X) :
    ¬ (Clasper.GraphClasper.empty o γ).IsYGraph := fun h =>
  absurd h.1 (by simp [Clasper.GraphClasper.empty])

end YGraph

/-- Non-example. The standard clasper made of two disk-leaves and one edge is not a Y-graph. -/
theorem not_isYGraph_trivialTree : ¬ Clasper.trivialTree.IsYGraph := fun h =>
  absurd h.1 (by simp [Clasper.trivialTree])

/-- Non-example. One node and three leaves without a disk-leaf do not make a Y-graph: when an
edge joins the node with itself, one of the leaves is joined with the node and the two others
with each other, so the surface is not connected. -/
theorem exists_not_isYGraph :
    ∃ G : Clasper.GraphClasper Clasper.stdOr (∅ : Set (ℝ × ℂ)), G.numNodes = 1 ∧
      G.numLeaves = 3 ∧ G.numDiskLeaves = 0 ∧ ¬ G.IsYGraph := by
  obtain ⟨G, h1, h2, h3, h⟩ := ComplementaryLemmas.GraphClasper.exists_disconnected
  exact ⟨G, h1, h2, h3, fun hG => h hG.2.2.2⟩

/-- Surgery on a Y-graph is a `Y_1`-surgery: a surgery on a connected allowable graph clasper
with one node. -/
theorem isYSurgery_of_isYGraph {M N : BordismB.ClosedOrientedManifold 3}
    {G : Clasper.GraphClasper M.orientation (∅ : Set M.carrier)} (h : G.IsYGraph)
    (hS : G.IsSurgeryResult N.orientation) : Clasper.IsYSurgery 1 M N :=
  ⟨G, h.2.2.2, isAllowable_of_isYGraph h, h.1, hS⟩

/-- Example. The Y-clasper of the 3-sphere, a disc joined by three bands to three annuli, is a
Y-graph in a homology sphere, and surgery on it can be carried out: some closed oriented
3-manifold is obtained from the 3-sphere by surgery on it, which is a `Y_1`-surgery. -/
theorem isYGraph_sphereY :
    (Clasper.sphereY : Clasper.GraphClasper sphere.orientation ∅).IsYGraph ∧
      ∃ N : BordismB.ClosedOrientedManifold 3,
        Clasper.GraphClasper.IsSurgeryResult (oM := sphere.orientation) Clasper.sphereY
          N.orientation ∧ Clasper.IsYSurgery 1 sphere N := by
  have hY : (Clasper.sphereY : Clasper.GraphClasper sphere.orientation ∅).IsYGraph :=
    ⟨rfl, rfl, rfl, Clasper.isConnected_sphereY_carrier⟩
  obtain ⟨N, hN⟩ := Clasper.GraphClasper.exists_isSurgeryResult sphere
    (Clasper.sphereY : Clasper.GraphClasper sphere.orientation ∅)
  exact ⟨hY, N, hN, isYSurgery_of_isYGraph hY hN⟩

/-- Example (a Y-graph whose surgery changes the manifold).  The Y-clasper of the flat 3-torus,
a disc joined by three bands to three annuli which run around the three circles of the torus,
is a Y-graph.  Some closed oriented 3-manifold obtained from the torus by surgery on it, which
is a `Y_1`-surgery, has a non-commutative fundamental group; the fundamental group of the torus
is commutative, so this manifold is not homeomorphic to the torus. -/
theorem isYGraph_torusY :
    Clasper.TorusY.torusY.IsYGraph ∧
      ∃ N : BordismB.ClosedOrientedManifold 3,
        Clasper.TorusY.torusY.IsSurgeryResult N.orientation ∧
        Clasper.IsYSurgery 1 InstantonFloer.TorusAxis.closedManifold N ∧
        (∃ (b : N.carrier) (p q : FundamentalGroup N.carrier b), p * q ≠ q * p) ∧
        ¬ Nonempty (N.carrier ≃ₜ Manifold.FlatTorus 3) := by
  have hY : Clasper.TorusY.torusY.IsYGraph :=
    ⟨rfl, rfl, rfl, Clasper.TorusY.isConnected_torusY_carrier⟩
  obtain ⟨N, hN, b, p, q, hpq⟩ := Clasper.TorusY.exists_isSurgeryResult_torusY_mul_ne_mul
  exact ⟨hY, N, hN, isYSurgery_of_isYGraph (M := InstantonFloer.TorusAxis.closedManifold) hY hN,
    ⟨b, p, q, hpq⟩, fun ⟨f⟩ => hpq (FundamentalGroup.mul_comm_of_homeomorph f
      (Clasper.TorusY.mul_comm_fundamentalGroup_flatTorus 3) b p q)⟩

/-- Non-example. The flat 3-torus is not an integral homology sphere: its fundamental group is
`ℤ³`, so its first homology is not trivial. -/
theorem not_isIntegralHomologySphere_flatTorus :
    ¬ IsIntegralHomologySphere (𝓡 3) (Manifold.FlatTorus 3) := fun h => by
  have := Manifold.FlatTorus.pathConnectedSpace 3
  exact Abelianization.not_subsingleton_of_surjective
    (Manifold.FlatTorus.windingEquiv 3).toMonoidHom (Manifold.FlatTorus.windingEquiv 3).surjective
    ((Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv
      (0 : Manifold.FlatTorus 3)).1 h.2.2.2.2.2)

/-! ### Alternating sums -/

/-- The augmentation of the free module on the set of homology spheres: the linear form with
the value `1` on every homology sphere. -/
noncomputable def augmentation (R : Type*) [CommRing R] : (HomologySphereClass →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun _ => (1 : R)

/-- The augmentation of a multiple of a homology sphere is the coefficient. -/
theorem augmentation_single (R : Type*) [CommRing R] (c : HomologySphereClass) (r : R) :
    augmentation R (Finsupp.single c r) = r := by
  simp [augmentation]

section Brackets

variable (R : Type*) [CommRing R] {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
  {L : Knot.Link (𝓡 3) M.carrier d}

/-- The alternating sum of a framed link is unique. -/
theorem isLinkBracket_unique (T : Knot.Tube L) {x y : HomologySphereClass →₀ R}
    (hx : IsLinkBracket R T x) (hy : IsLinkBracket R T y) : x = y := by
  obtain ⟨W, hW, hS, rfl⟩ := hx
  obtain ⟨W', hW', hS', rfl⟩ := hy
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [(mk_eq_mk_iff (W s) (W' s) (hW s) (hW' s)).2 ((hS s).diffeomorphic (hS' s))]

/-- The alternating sum of a family of disjoint Y-graphs is unique: it does not depend on the solid
tori around their framed links, nor on the manifolds taken as results of the surgeries. -/
theorem isYBracket_unique (S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (κ κ' : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier) {x y : HomologySphereClass →₀ R}
    (hx : IsYBracket R S κ x) (hy : IsYBracket R S κ' y) : x = y :=
  Checks.YGraphBracket.isYBracket_unique hx hy

/-- The alternating sum of a framed link exists only in a homology sphere: the term of the
sublink without components is the class of the ambient manifold. -/
theorem isIntegralHomologySphere_of_isLinkBracket (T : Knot.Tube L)
    {x : HomologySphereClass →₀ R} (hx : IsLinkBracket R T x) :
    IsIntegralHomologySphere (𝓡 3) M.carrier := by
  obtain ⟨W, hW, hS, -⟩ := hx
  have : IsEmpty ↥(∅ : Finset (Fin d)) := ⟨fun i => Finset.notMem_empty _ i.2⟩
  obtain ⟨f, -⟩ := (Clasper.isTubeSurgery_of_isEmpty_iff _ _ _).1 (hS ∅)
  exact (hW ∅).of_homeomorph f.symm.toHomeomorph (by simp)

/-- The alternating sum of a family of Y-graphs exists only in a homology sphere. -/
theorem isIntegralHomologySphere_of_isYBracket
    (S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier) {x : HomologySphereClass →₀ R}
    (hx : IsYBracket R S κ x) : IsIntegralHomologySphere (𝓡 3) M.carrier := by
  obtain ⟨U, W, hW, -, -, hS, -⟩ := hx
  have : IsEmpty (Σ i : ((∅ : Finset (Fin d)) : Type), Fin (S i).numEdges × Bool) :=
    ⟨fun p => Finset.notMem_empty _ p.1.2⟩
  obtain ⟨f, -⟩ := (Clasper.isTubeSurgery_of_isEmpty_iff _ _ _).1 (hS ∅)
  exact (hW ∅).of_homeomorph f.symm.toHomeomorph (by simp)

/-- The augmentation kills the alternating sum of a link with at least one component. -/
theorem augmentation_eq_zero_of_isLinkBracket (T : Knot.Tube L) (hd : 0 < d)
    {x : HomologySphereClass →₀ R} (hx : IsLinkBracket R T x) : augmentation R x = 0 := by
  obtain ⟨W, hW, hS, rfl⟩ := hx
  rw [map_sum]
  simp only [map_smul, augmentation_single, smul_eq_mul, mul_one]
  exact Finset.sum_neg_one_pow_card_fin R hd

/-- The augmentation kills the alternating sum of a non-empty family of Y-graphs. -/
theorem augmentation_eq_zero_of_isYBracket
    (S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier) (hd : 0 < d)
    {x : HomologySphereClass →₀ R} (hx : IsYBracket R S κ x) : augmentation R x = 0 := by
  obtain ⟨U, W, hW, -, -, -, rfl⟩ := hx
  rw [map_sum]
  simp only [map_smul, augmentation_single, smul_eq_mul, mul_one]
  exact Finset.sum_neg_one_pow_card_fin R hd

end Brackets

section Empty

variable (R : Type*) [CommRing R] {M : BordismB.ClosedOrientedManifold 3}
  (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)

include hM in
/-- The alternating sum of the link without components in a homology sphere is the class of
that homology sphere. -/
theorem isLinkBracket_zero_iff {L : Knot.Link (𝓡 3) M.carrier 0} (T : Knot.Tube L)
    (x : HomologySphereClass →₀ R) :
    IsLinkBracket R T x ↔ x = Finsupp.single (HomologySphereClass.mk M hM) 1 := by
  have hemp : ∀ s : Finset (Fin 0), IsEmpty ↥s := fun s => ⟨fun i => i.1.elim0⟩
  constructor
  · rintro ⟨W, hW, hS, rfl⟩
    have := hemp ∅
    rw [Finset.sum_finset_fin_zero, Finset.card_empty, pow_zero, one_smul,
      (mk_eq_mk_iff M (W ∅) hM (hW ∅)).2
        ((Clasper.isTubeSurgery_of_isEmpty_iff _ _ _).1 (hS ∅))]
  · rintro rfl
    refine ⟨fun _ => M, fun _ => hM, fun s => ?_, ?_⟩
    · have := hemp s
      exact Clasper.isTubeSurgery_of_isEmpty_self _ _
    · rw [Finset.sum_finset_fin_zero, Finset.card_empty, pow_zero, one_smul]

include hM in
/-- The alternating sum of the empty family of Y-graphs in a homology sphere is the class of
that homology sphere. -/
theorem isYBracket_zero_iff (S : Fin 0 → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier) (x : HomologySphereClass →₀ R) :
    IsYBracket R S κ x ↔ x = Finsupp.single (HomologySphereClass.mk M hM) 1 := by
  have hemp : ∀ s : Finset (Fin 0), IsEmpty (Σ i : s, Fin (S i).numEdges × Bool) :=
    fun s => ⟨fun p => p.1.1.elim0⟩
  constructor
  · rintro ⟨U, W, hW, -, -, hS, rfl⟩
    have := hemp ∅
    rw [Finset.sum_finset_fin_zero, Finset.card_empty, pow_zero, one_smul,
      (mk_eq_mk_iff M (W ∅) hM (hW ∅)).2
        ((Clasper.isTubeSurgery_of_isEmpty_iff _ _ _).1 (hS ∅))]
  · rintro rfl
    refine ⟨fun i => i.elim0, fun _ => M, fun _ => hM,
      fun i => i.elim0, fun i => i.elim0, fun s => ?_, ?_⟩
    · have := hemp s
      exact Clasper.isTubeSurgery_of_isEmpty_self _ _
    · rw [Finset.sum_finset_fin_zero, Finset.card_empty, pow_zero, one_smul]

end Empty

section Knot

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- Surgery along the solid torus of a tube around a knot, framed by its parallel, is the
surgery with coefficient `0 / 1` along that tube. -/
theorem isTubeSurgery_knot_iff {L : Knot.Link (𝓡 3) X 1} (T : Knot.Tube L)
    (oX : Manifold.Orientation (𝓡 3) X) (oN : Manifold.Orientation (𝓡 3) N) :
    Clasper.IsTubeSurgery oX (fun i : Fin 1 => T i) oN ↔
      IsOrientedDehnSurgery oX T (fun _ => 0) (fun _ => 1) oN := by
  constructor
  · rintro ⟨c, e, L', T', hT', hS⟩
    have hc : c = 1 := Fin.equiv_iff_eq.1 ⟨e⟩
    subst hc
    have he : ∀ j, e j = j := fun j => Subsingleton.elim _ _
    have hL : L' = L := by
      apply Knot.Link.ext
      intro i t
      rw [← T'.core, ← T.core, hT', he]
    subst hL
    have hT : T' = T := by
      have h : T'.toFun = T.toFun := by
        funext i
        have := hT' i
        rw [he] at this
        exact this
      cases h1 : T'
      cases h2 : T
      rw [h1, h2] at h
      cases h
      rfl
    rw [← hT]
    exact hS
  · intro h
    exact ⟨1, Equiv.refl _, L, T, fun j => rfl, h⟩

/-- Surgery along the one solid torus picked out by the full subset of the components of a
knot. -/
theorem isTubeSurgery_singleton_iff {L : Knot.Link (𝓡 3) X 1} (T : Knot.Tube L)
    (oX : Manifold.Orientation (𝓡 3) X) (oN : Manifold.Orientation (𝓡 3) N) :
    Clasper.IsTubeSurgery oX (fun i : (({0} : Finset (Fin 1)) : Type) => T i) oN ↔
      IsOrientedDehnSurgery oX T (fun _ => 0) (fun _ => 1) oN := by
  rw [← isTubeSurgery_knot_iff]
  exact Clasper.isTubeSurgery_reindex_iff (κ := fun i : Fin 1 => T i)
    (⟨Subtype.val, fun i => ⟨i, by simp [Subsingleton.elim i 0]⟩, fun _ => rfl, fun _ => rfl⟩ :
      (({0} : Finset (Fin 1)) : Type) ≃ Fin 1)

end Knot

/-- The alternating sum of a framed knot `K` in a homology sphere `M` is the class of `M` minus
the class of the homology sphere obtained from `M` by surgery along `K`, that is, by the surgery
with coefficient `0 / 1` with respect to the meridian and the parallel of the tube. -/
theorem isLinkBracket_one_iff (R : Type*) [CommRing R] {M : BordismB.ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier) {L : Knot.Link (𝓡 3) M.carrier 1}
    (T : Knot.Tube L) (x : HomologySphereClass →₀ R) :
    IsLinkBracket R T x ↔ ∃ (W : BordismB.ClosedOrientedManifold 3)
      (hW : IsIntegralHomologySphere (𝓡 3) W.carrier),
      IsOrientedDehnSurgery M.orientation T (fun _ => 0) (fun _ => 1) W.orientation ∧
      x = Finsupp.single (HomologySphereClass.mk M hM) 1 -
        Finsupp.single (HomologySphereClass.mk W hW) 1 := by
  constructor
  · rintro ⟨W, hW, hS, rfl⟩
    refine ⟨W {0}, hW {0}, (isTubeSurgery_singleton_iff T _ _).1 (hS {0}), ?_⟩
    have : IsEmpty ↥(∅ : Finset (Fin 1)) := ⟨fun i => Finset.notMem_empty _ i.2⟩
    rw [Finset.sum_finset_fin_one, Finset.card_empty, pow_zero, one_smul, Finset.card_singleton,
      pow_one, neg_smul, one_smul, ← sub_eq_add_neg,
      (mk_eq_mk_iff M (W ∅) hM (hW ∅)).2
        ((Clasper.isTubeSurgery_of_isEmpty_iff _ _ _).1 (hS ∅))]
  · rintro ⟨W, hW, hS, rfl⟩
    have key : ∀ P : BordismB.ClosedOrientedManifold 3, P = M ∨ P = W →
        IsIntegralHomologySphere (𝓡 3) P.carrier := by
      rintro P (rfl | rfl)
      exacts [hM, hW]
    have key0 : ∀ P : BordismB.ClosedOrientedManifold 3, P = M →
        Clasper.IsTubeSurgery M.orientation (fun i : ((∅ : Finset (Fin 1)) : Type) => T i)
          P.orientation := by
      rintro P rfl
      have : IsEmpty ↥(∅ : Finset (Fin 1)) := ⟨fun i => Finset.notMem_empty _ i.2⟩
      exact Clasper.isTubeSurgery_of_isEmpty_self _ _
    have key1 : ∀ P : BordismB.ClosedOrientedManifold 3, P = W →
        Clasper.IsTubeSurgery M.orientation (fun i : (({0} : Finset (Fin 1)) : Type) => T i)
          P.orientation := by
      rintro P rfl
      exact (isTubeSurgery_singleton_iff T _ _).2 hS
    refine ⟨fun s => if s = ∅ then M else W, fun s => key _ ?_, fun s => ?_, ?_⟩
    · by_cases hs : s = ∅
      · exact Or.inl (if_pos hs)
      · exact Or.inr (if_neg hs)
    · have hs : s = ∅ ∨ s = {0} := by
        revert s
        decide
      rcases hs with rfl | rfl
      · exact key0 _ (if_pos rfl)
      · exact key1 _ (if_neg (by decide))
    · rw [Finset.sum_finset_fin_one, Finset.card_empty, pow_zero, one_smul, Finset.card_singleton,
        pow_one, neg_smul, one_smul, ← sub_eq_add_neg]
      rfl

/-- Surgery along the tube of the great circle with `k` twists, framed by its parallel, is the
surgery with coefficient `k / 1` along the untwisted tube. -/
theorem isOrientedDehnSurgery_tube_iff (k : ℤ) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (oN : Manifold.Orientation (𝓡 3) N) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (Knot.SphereTube.tube k) (fun _ => 0)
        (fun _ => 1) oN ↔
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0) (fun _ => k)
        (fun _ => 1) oN := by
  rw [Knot.SphereTube.tube_eq_twist k, OrientedSurgerySanity.isOrientedDehnSurgery_twist_iff]
  simp only [zero_add, mul_one]

/-- Surgery on the great circle of the 3-sphere with framing `1` or `-1` gives the 3-sphere. -/
theorem isOrientedDehnSurgery_tube_sphere (k : ℤ) (hk : k = 1 ∨ k = -1) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (Knot.SphereTube.tube k) (fun _ => 0)
      (fun _ => 1) (Manifold.sphereOrientation 3) := by
  rw [isOrientedDehnSurgery_tube_iff]
  rcases hk with rfl | rfl
  · exact OrientedSurgerySanity.unknot_surgery_sphere 1
  · have h := OrientedSurgerySanity.isOrientedDehnSurgery_neg
      (OrientedSurgerySanity.unknot_surgery_sphere (-1))
    have h1 : (-(fun _ : Fin 1 => (1 : ℤ))) = fun _ => -1 := rfl
    have h2 : (-(fun _ : Fin 1 => (-1 : ℤ))) = fun _ => 1 := by
      funext i
      simp
    rw [h1, h2] at h
    exact h

/-- Value. The alternating sum of the great circle of the 3-sphere with framing `1` or `-1` is
zero: surgery along it gives the 3-sphere back, so the sum is the class of the 3-sphere minus
itself. -/
theorem isLinkBracket_tube_iff (R : Type*) [CommRing R] (k : ℤ) (hk : k = 1 ∨ k = -1)
    (x : HomologySphereClass →₀ R) :
    IsLinkBracket R (M := sphere) (Knot.SphereTube.tube k) x ↔ x = 0 := by
  have h0 : IsLinkBracket R (M := sphere) (Knot.SphereTube.tube k) 0 :=
    (isLinkBracket_one_iff R isIntegralHomologySphere_sphere _ _).2
      ⟨sphere, isIntegralHomologySphere_sphere, isOrientedDehnSurgery_tube_sphere k hk,
        (sub_self _).symm⟩
  exact ⟨fun h => isLinkBracket_unique R _ h h0, fun h => h ▸ h0⟩

/-- Non-example. The great circle of the 3-sphere with framing `0` has no alternating sum:
surgery along it does not give an integral homology sphere. -/
theorem not_isLinkBracket_tube_zero (R : Type*) [CommRing R] (x : HomologySphereClass →₀ R) :
    ¬ IsLinkBracket R (M := sphere) (Knot.SphereTube.tube 0) x := by
  intro h
  obtain ⟨W, hW, hS, -⟩ := (isLinkBracket_one_iff R isIntegralHomologySphere_sphere _ _).1 h
  exact OrientedSurgerySanity.not_isIntegralHomologySphere_of_zero_surgery hS hW

/-- The source's domain. A framed knot of the 3-sphere, in a tube that preserves the orientation,
has an alternating sum exactly when it is unit-framed. -/
theorem exists_isLinkBracket_sphere_iff (R : Type*) [CommRing R]
    {K : Knot.Link (𝓡 3) sphere.carrier 1} (T : Knot.Tube K)
    (hT : T.PreservesOrientation sphere.orientation) :
    (∃ x : HomologySphereClass →₀ R, IsLinkBracket R (M := sphere) T x) ↔ T.HasUnitFraming := by
  obtain ⟨k, hk, -⟩ := T.existsUnique_hasFraming_sphere 0
  have hu : T.HasUnitFraming ↔ k = 1 ∨ k = -1 := by
    rw [Knot.UnitFramedSanity.hasUnitFraming_iff]
    constructor
    · intro h
      exact (h 0).imp (fun h1 => hk.unique_sphere h1) fun h1 => hk.unique_sphere h1
    · rintro (rfl | rfl) i
      · exact Or.inl (Subsingleton.elim i 0 ▸ hk)
      · exact Or.inr (Subsingleton.elim i 0 ▸ hk)
  rw [hu]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨W, hW, hS, -⟩ := (isLinkBracket_one_iff R isIntegralHomologySphere_sphere T x).1 hx
    simpa using (hS.isIntegralHomologySphere_iff hk).1 hW
  · intro h
    obtain ⟨W, hS⟩ := exists_closed_isOrientedDehnSurgery sphere T hT
      (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_zero_left.2 isUnit_one
    have hW : IsIntegralHomologySphere (𝓡 3) W.carrier :=
      (hS.isIntegralHomologySphere_iff hk).2 (by simpa using h)
    exact ⟨_, (isLinkBracket_one_iff R isIntegralHomologySphere_sphere T _).2 ⟨W, hW, hS, rfl⟩⟩

/-- Value. A knot whose alternating sum is not trivial: the trefoil `T(2, 3)` of the 3-sphere
has a tube with framing `1`, surgery along it gives an integral homology sphere `W` whose class
is not the class of the 3-sphere, and the alternating sum is the class of the 3-sphere minus the
class of `W`. -/
theorem exists_isLinkBracket_trefoil (R : Type*) [CommRing R] :
    ∃ (T : Knot.Tube (Knot.torusKnot 2 3 (by decide))) (W : BordismB.ClosedOrientedManifold 3)
      (hW : IsIntegralHomologySphere (𝓡 3) W.carrier),
      T.HasFraming 0 1 ∧ T.HasUnitFraming ∧
      HomologySphereClass.mk W hW ≠
        HomologySphereClass.mk sphere isIntegralHomologySphere_sphere ∧
      IsOrientedDehnSurgery sphere.orientation T (fun _ => 0) (fun _ => 1) W.orientation ∧
      IsLinkBracket R (M := sphere) T
        (Finsupp.single (HomologySphereClass.mk sphere isIntegralHomologySphere_sphere) 1 -
          Finsupp.single (HomologySphereClass.mk W hW) 1) := by
  have h23 : Int.gcd 2 3 = 1 := by decide
  obtain ⟨N, _, _, _, _, oN, hs, hH, -, hne⟩ :=
    Manifold3.exists_isOrientedDehnSurgery_trefoil_not_simplyConnectedSpace h23
  have hf : ((Knot.TorusKnotTube.tube 2 3 h23 (-6)).twist fun _ => 1).HasFraming 0 1 := by
    have h0 := (Knot.TorusKnotTube.hasFraming_tube 2 3 h23 (-6)).twist fun _ => 1
    simpa using h0
  have hs' : IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
      ((Knot.TorusKnotTube.tube 2 3 h23 (-6)).twist fun _ => 1) (fun _ => 0) (fun _ => 1) oN := by
    rw [OrientedSurgerySanity.isOrientedDehnSurgery_twist_iff]
    simpa using hs
  have : CompactSpace N := hH.2.2.1
  have hs'' : IsOrientedDehnSurgery sphere.orientation
      ((Knot.TorusKnotTube.tube 2 3 h23 (-6)).twist fun _ => 1) (fun _ => 0) (fun _ => 1)
      (BordismB.ClosedOrientedManifold.orientation { carrier := N, orientation := oN }) := hs'
  refine ⟨_, { carrier := N, orientation := oN }, hH, hf, ⟨fun _ => 1, fun i => ?_⟩, ?_, hs'', ?_⟩
  · rw [Subsingleton.elim i 0]
    exact hf
  · intro e
    obtain ⟨f, -⟩ := (mk_eq_mk_iff _ _ _ _).1 e
    exact hne.false f.toHomeomorph
  · exact (isLinkBracket_one_iff R isIntegralHomologySphere_sphere _ _).2 ⟨_, hH, hs'', rfl⟩

section Several

variable {d : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) d}

/-- Surgery along the solid tori of a set `s` of components of a link of the 3-sphere, in a tube
that preserves the orientation, exists: it is the surgery with coefficients `0 / 1` along the
tube of the sublink formed by these components, listed in increasing order. -/
theorem exists_isTubeSurgery_sublink (T : Knot.Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (s : Finset (Fin d)) :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      Clasper.IsTubeSurgery sphere.orientation (fun i : s => T i) N.orientation ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
        (T.sublink (s.orderEmbOfFin rfl).toEmbedding) (fun _ => 0) (fun _ => 1)
        N.orientation := by
  obtain ⟨N, hN⟩ := exists_closed_isOrientedDehnSurgery sphere
    (T.sublink (s.orderEmbOfFin rfl).toEmbedding) (fun j => hT _)
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_zero_left.2 isUnit_one
  exact ⟨N, ⟨s.card, (s.orderIsoOfFin rfl).toEquiv, _, _, fun j => rfl, hN⟩, hN⟩

/-- Surgery along a sublink of an algebraically split link of the 3-sphere with framings `1` or
`-1` gives an integral homology sphere. -/
theorem isIntegralHomologySphere_of_isOrientedDehnSurgery_sublink (T : Knot.Tube L)
    (hL : IsAlgebraicallySplit L) (hu : T.HasUnitFraming) {m : ℕ} (f : Fin m ↪ Fin d)
    {N : BordismB.ClosedOrientedManifold 3}
    (hN : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (T.sublink f) (fun _ => 0)
      (fun _ => 1) N.orientation) :
    IsIntegralHomologySphere (𝓡 3) N.carrier := by
  obtain ⟨ε, hε⟩ := hu
  have h0 : ((T.sublink f).twist fun j => -(ε (f j) : ℤ)).IsZeroFramed := fun j => by
    have h1 : (T.sublink f).HasFraming j (ε (f j)) := hε (f j)
    have h := h1.twist fun j => -(ε (f j) : ℤ)
    rw [add_neg_cancel] at h
    exact h.trans (zpow_zero _)
  have hs : IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
      ((T.sublink f).twist fun j => -(ε (f j) : ℤ)) (fun j => (ε (f j) : ℤ)) (fun _ => 1)
      N.orientation := by
    rw [OrientedSurgerySanity.isOrientedDehnSurgery_twist_iff]
    simpa using hN
  exact hs.isIntegralHomologySphere_of_isAlgebraicallySplit
    (fun j => Int.isUnit_iff.1 (ε (f j)).isUnit) h0 (isAlgebraicallySplit_sublink L f hL).2

/-- A framed link of the 3-sphere that has an alternating sum is unit-framed: surgery along each
single component gives an integral homology sphere, so the framing of the component is `1` or
`-1`. -/
theorem hasUnitFraming_of_isLinkBracket_sphere (R : Type*) [CommRing R] (T : Knot.Tube L)
    {x : HomologySphereClass →₀ R} (hx : IsLinkBracket R (M := sphere) T x) :
    T.HasUnitFraming := by
  obtain ⟨W, hW, hS, -⟩ := hx
  have hT : T.PreservesOrientation (Manifold.sphereOrientation 3) := fun j =>
    (hS {j}).preserves ⟨j, Finset.mem_singleton_self j⟩
  rw [Knot.UnitFramedSanity.hasUnitFraming_iff]
  intro i
  obtain ⟨N, hN, hN'⟩ := exists_isTubeSurgery_sublink T hT {i}
  obtain ⟨g, -⟩ := (hS {i}).diffeomorphic hN
  have hZ : IsIntegralHomologySphere (𝓡 3) N.carrier :=
    (hW {i}).of_homeomorph g.toHomeomorph (by simp)
  have hsub : Subsingleton (Fin ({i} : Finset (Fin d)).card) := by
    rw [Finset.card_singleton]
    infer_instance
  have b : Fin ({i} : Finset (Fin d)).card := ⟨0, by simp⟩
  have hb : (({i} : Finset (Fin d)).orderEmbOfFin rfl).toEmbedding b = i :=
    Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ rfl b)
  obtain ⟨k, hk, -⟩ := T.existsUnique_hasFraming_sphere i
  have hk' : (T.sublink (({i} : Finset (Fin d)).orderEmbOfFin rfl).toEmbedding).HasFraming b k := by
    rw [Knot.UnitFramedSanity.hasFraming_sublink_iff, hb]
    exact hk
  have h := hN'.eq_one_or_eq_neg_one_of_isIntegralHomologySphere b hk'
    (fun j h => absurd (Subsingleton.elim b j) h) hZ
  simp only [zero_add, mul_one] at h
  rcases h with rfl | rfl
  · exact Or.inl hk
  · exact Or.inr hk

/-- The source's domain, several components.  An algebraically split link of the 3-sphere, in a
tube that preserves the orientation, has an alternating sum exactly when it is unit-framed: then
the surgery along every sublink exists and gives an integral homology sphere. -/
theorem exists_isLinkBracket_sphere_iff_of_isAlgebraicallySplit (R : Type*) [CommRing R]
    (T : Knot.Tube L) (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hL : IsAlgebraicallySplit L) :
    (∃ x : HomologySphereClass →₀ R, IsLinkBracket R (M := sphere) T x) ↔ T.HasUnitFraming := by
  constructor
  · rintro ⟨x, hx⟩
    exact hasUnitFraming_of_isLinkBracket_sphere R T hx
  · intro hu
    choose W hW hS using exists_isTubeSurgery_sublink T hT
    exact ⟨_, W, fun s => isIntegralHomologySphere_of_isOrientedDehnSurgery_sublink T hL hu _
      (hS s), hW, rfl⟩

end Several

/-- Example with three components.  For any signs `ε a` the Borromean rings have a tube with
the framings `ε a` that preserves the orientation of the 3-sphere; the link so framed has an
alternating sum, a sum of eight terms, which lies in the submodule of index `3` of the
filtration by algebraically split links. -/
theorem exists_isLinkBracket_borromeanRings (R : Type*) [CommRing R] (ε : Fin 3 → ℤˣ) :
    ∃ (T : Knot.Tube Knot.borromeanRings) (x : HomologySphereClass →₀ R),
      (∀ a, T.HasFraming a (ε a)) ∧ IsLinkBracket R (M := sphere) T x ∧
        x ∈ asFiltration R 3 := by
  obtain ⟨T, hT, hf⟩ := Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq
    Knot.borromeanRings fun a => (ε a : ℤ)
  have hfr : ∀ a, T.HasFraming a (ε a) := fun a => (T.hasFraming_iff_corePair hT a _).2 (hf a)
  obtain ⟨x, hx⟩ := (exists_isLinkBracket_sphere_iff_of_isAlgebraicallySplit R T hT
    isAlgebraicallySplit_borromeanRings).2 ⟨ε, hfr⟩
  exact ⟨T, x, hfr, hx, Submodule.subset_span ⟨sphere, _, T, isIntegralHomologySphere_sphere,
    isAlgebraicallySplit_borromeanRings, ⟨ε, hfr⟩, hx⟩⟩

/-- For either sign `ε` the Hopf link, the great circle of the 3-sphere with the parallel of its
tube with one twist, has a tube that preserves the orientation of the sphere and has the
framing `ε` on both components. -/
theorem exists_tube_hopf_hasFraming (ε : ℤˣ) :
    ∃ T : Knot.Tube (twistedPair 1), T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ i, T.HasFraming i ε := by
  obtain ⟨T, hT, hf⟩ := Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq
    (twistedPair 1) fun _ => (ε : ℤ)
  exact ⟨T, hT, fun i => (T.hasFraming_iff_corePair hT i _).2 (hf i)⟩

/-- Non-example with two components.  Let the Hopf link be framed with the same sign `ε` on both
components, by a tube that preserves the orientation.  The framed link is unit-framed, and each
of its components, framed by its own solid torus, has an alternating sum; but the link has
none: its components are linked, and the surgery along both is not an integral homology
sphere. -/
theorem not_isLinkBracket_hopf (R : Type*) [CommRing R] (T : Knot.Tube (twistedPair 1))
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (ε : ℤˣ)
    (hf : ∀ i, T.HasFraming i ε) :
    T.HasUnitFraming ∧
      (∀ i : Fin 2, ∃ y : HomologySphereClass →₀ R, IsLinkBracket R (M := sphere)
        (T.sublink ⟨fun _ : Fin 1 => i, fun _ _ _ => Subsingleton.elim _ _⟩) y) ∧
      ∀ x : HomologySphereClass →₀ R, ¬ IsLinkBracket R (M := sphere) T x := by
  refine ⟨⟨fun _ => ε, hf⟩, fun i => (exists_isLinkBracket_sphere_iff R
    (T.sublink ⟨fun _ : Fin 1 => i, fun _ _ _ => Subsingleton.elim _ _⟩) fun _ => hT i).2
    ⟨fun _ => ε, fun _ => hf i⟩, ?_⟩
  rintro x ⟨W, hW, hS, -⟩
  obtain ⟨N, hN⟩ := exists_closed_isOrientedDehnSurgery sphere T hT
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_zero_left.2 isUnit_one
  have hN' : Clasper.IsTubeSurgery sphere.orientation
      (fun i : (Finset.univ : Finset (Fin 2)) => T i) N.orientation :=
    ⟨2, (Equiv.subtypeUnivEquiv fun i => Finset.mem_univ i).symm, _, T, fun j => rfl, hN⟩
  obtain ⟨g, -⟩ := (hS Finset.univ).diffeomorphic hN'
  have hZ : IsIntegralHomologySphere (𝓡 3) N.carrier :=
    (hW Finset.univ).of_homeomorph g.toHomeomorph (by simp)
  have hl : (twistedPair 1).sphereLinkingNumber 0 1 = 1 :=
    Knot.SphereTube.sphereLinkingNumber_corePair_tube 1
  have hl' : (twistedPair 1).sphereLinkingNumber 1 0 = 1 := by
    rw [Knot.Link.sphereLinkingNumber_symm, hl]
  refine hN.not_isIntegralHomologySphere_of_linkingNumber (k := fun _ => (ε : ℤ)) hf
    (x := ![1, -(ε : ℤ)]) (fun h => one_ne_zero (congrFun h 0)) (fun i => ?_) hZ
  have hε : (ε : ℤ) * ε = 1 := by
    rcases Int.isUnit_iff.1 ε.isUnit with h | h <;> simp [h]
  fin_cases i
  · simp [Fin.sum_univ_two, hl']
  · simp [Fin.sum_univ_two, hl, hε]

/-- The source's alternating sum.  An algebraically split link in an integral homology sphere, with
a framing `1` or `-1` on each component, has exactly one alternating sum, whatever tube gives the
framings. -/
theorem existsUnique_isLinkBracket (R : Type*) [CommRing R] {d : ℕ}
    {M : BordismB.ClosedOrientedManifold 3} {L : Knot.Link (𝓡 3) M.carrier d}
    (hL : IsAlgebraicallySplit L) (ε : Fin d → ℤˣ) :
    ∃! x : HomologySphereClass →₀ R, ∃ T : Knot.Tube L,
      (∀ i, T.HasFraming i (ε i)) ∧ IsLinkBracket R T x :=
  Checks.LinkBracket.existsUnique_isLinkBracket R hL ε

/-- The tubes that have an alternating sum.  A unit-framed tube of an algebraically split link in an
integral homology sphere has one exactly when it preserves the orientation, as surgery asks. -/
theorem exists_isLinkBracket_iff_preservesOrientation (R : Type*) [CommRing R] {d : ℕ}
    {M : BordismB.ClosedOrientedManifold 3} {L : Knot.Link (𝓡 3) M.carrier d} {T : Knot.Tube L}
    (hL : IsAlgebraicallySplit L) (hT : T.HasUnitFraming) :
    (∃ x : HomologySphereClass →₀ R, IsLinkBracket R T x) ↔ T.PreservesOrientation M.orientation :=
  Checks.LinkBracket.exists_isLinkBracket_iff R hL hT

/-- Non-example.  The tube of the great circle of the 3-sphere with framing `1` or `-1` has a
mirror image `(t, w) ↦ T (t, conj w)` with the same solid torus and the same parallel.  It is
unit-framed too, but reverses the orientation, so it has no alternating sum. -/
theorem not_isLinkBracket_conj_tube (R : Type*) [CommRing R] (k : ℤ) (hk : k = 1 ∨ k = -1) :
    (Knot.SphereTube.tube k).conj.HasUnitFraming ∧
      ∀ x : HomologySphereClass →₀ R,
        ¬ IsLinkBracket R (M := sphere) (Knot.SphereTube.tube k).conj x := by
  refine ⟨(Knot.UnitFramedSanity.hasUnitFraming_iff _).2 fun i => ?_, fun x ⟨W, _, hS, _⟩ => ?_⟩
  · rw [Knot.SphereTube.hasFraming_conj_tube_iff, Knot.SphereTube.hasFraming_conj_tube_iff]
    omega
  · have h := (Knot.SphereTube.tube k).conj.preserves_comp_discConj 0
      (o := -Manifold.sphereOrientation 3) (by
        rw [Manifold.Orientation.neg_neg]
        exact (hS Finset.univ).preserves ⟨0, Finset.mem_univ 0⟩)
    refine (Knot.SphereTube.tube k).not_preserves_neg 0
      (Knot.SphereTube.preservesOrientation_tube k 0) ?_
    rwa [show (fun p => (Knot.SphereTube.tube k).conj 0 (Knot.Tube.discConj p)) =
      Knot.SphereTube.tube k 0 from funext ((Knot.SphereTube.tube k).conj_conj_apply 0)] at h

/-- The alternating sum of a single Y-graph `G` in a homology sphere `M`, with solid tori `κ 0`
around its framed link, is the class of `M` minus the class of a homology sphere obtained from
`M` by surgery along these solid tori; a single clasper that is not a Y-graph has no alternating
sum. -/
theorem isYBracket_one_iff (R : Type*) [CommRing R] {M : BordismB.ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (S : Fin 1 → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier)
    (x : HomologySphereClass →₀ R) :
    IsYBracket R S κ x ↔ (S 0).IsYGraph ∧ (∃ U, (S 0).IsSurgeryTube U (κ 0)) ∧
      ∃ (W : BordismB.ClosedOrientedManifold 3)
        (hW : IsIntegralHomologySphere (𝓡 3) W.carrier),
        Clasper.IsTubeSurgery M.orientation (κ 0) W.orientation ∧
        x = Finsupp.single (HomologySphereClass.mk M hM) 1 -
          Finsupp.single (HomologySphereClass.mk W hW) 1 := by
  let hu : Unique ↥({0} : Finset (Fin 1)) :=
    { default := ⟨0, Finset.mem_singleton_self 0⟩
      uniq := fun i => Subtype.ext (Subsingleton.elim _ _) }
  have hemp : IsEmpty (Σ i : ((∅ : Finset (Fin 1)) : Type), Fin (S i).numEdges × Bool) :=
    ⟨fun p => Finset.notMem_empty _ p.1.2⟩
  have hre : ∀ W : BordismB.ClosedOrientedManifold 3,
      Clasper.IsTubeSurgery M.orientation (κ 0) W.orientation ↔
        Clasper.IsTubeSurgery M.orientation
          (fun p : (Σ i : (({0} : Finset (Fin 1)) : Type), Fin (S i).numEdges × Bool) =>
            κ p.1 p.2) W.orientation := fun W =>
    Clasper.isTubeSurgery_reindex_iff
      (κ := fun p : (Σ i : (({0} : Finset (Fin 1)) : Type), Fin (S i).numEdges × Bool) =>
        κ p.1 p.2)
      (Equiv.uniqueSigma
        (fun i : (({0} : Finset (Fin 1)) : Type) => Fin (S i).numEdges × Bool)).symm
  constructor
  · rintro ⟨U, W, hW, hκ, -, hS, rfl⟩
    refine ⟨(hκ 0).1, ⟨U 0, (hκ 0).2⟩, W {0}, hW {0}, (hre _).2 (hS {0}), ?_⟩
    rw [Finset.sum_finset_fin_one, Finset.card_empty, pow_zero, one_smul, Finset.card_singleton,
      pow_one, neg_smul, one_smul, ← sub_eq_add_neg,
      (mk_eq_mk_iff M (W ∅) hM (hW ∅)).2
        ((Clasper.isTubeSurgery_of_isEmpty_iff _ _ _).1 (hS ∅))]
  · rintro ⟨hG, ⟨U, hκ⟩, W, hW, hS, rfl⟩
    have hS0 : ∀ i : Fin 1, (S i).IsYGraph ∧ (S i).IsSurgeryTube U (κ i) := by
      intro i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact ⟨hG, hκ⟩
    have key : ∀ P : BordismB.ClosedOrientedManifold 3, P = M ∨ P = W →
        IsIntegralHomologySphere (𝓡 3) P.carrier := by
      rintro P (rfl | rfl)
      exacts [hM, hW]
    have key0 : ∀ P : BordismB.ClosedOrientedManifold 3, P = M →
        Clasper.IsTubeSurgery M.orientation
          (fun p : (Σ i : ((∅ : Finset (Fin 1)) : Type), Fin (S i).numEdges × Bool) =>
            κ p.1 p.2) P.orientation := by
      rintro P rfl
      exact Clasper.isTubeSurgery_of_isEmpty_self _ _
    have key1 : ∀ P : BordismB.ClosedOrientedManifold 3, P = W →
        Clasper.IsTubeSurgery M.orientation
          (fun p : (Σ i : (({0} : Finset (Fin 1)) : Type), Fin (S i).numEdges × Bool) =>
            κ p.1 p.2) P.orientation := by
      rintro P rfl
      exact (hre _).1 hS
    refine ⟨fun _ => U, fun s => if s = ∅ then M else W, fun s => key _ ?_, hS0,
      fun i j h => absurd (Subsingleton.elim i j) h, fun s => ?_, ?_⟩
    · by_cases hs : s = ∅
      · exact Or.inl (if_pos hs)
      · exact Or.inr (if_neg hs)
    · have hs : s = ∅ ∨ s = {0} := by
        revert s
        decide
      rcases hs with rfl | rfl
      · exact key0 _ (if_pos rfl)
      · exact key1 _ (if_neg (by decide))
    · rw [Finset.sum_finset_fin_one, Finset.card_empty, pow_zero, one_smul, Finset.card_singleton,
        pow_one, neg_smul, one_smul, ← sub_eq_add_neg]
      rfl

/-- Non-example (a Y-graph outside the homology spheres), and surgery on a Y-graph is not
trivial.  The Y-clasper of the flat 3-torus is a Y-graph with a system `κ` of six solid tori
around its framed link.  Surgery along them exists, and every closed oriented 3-manifold
obtained from the torus in this way has a non-commutative fundamental group, so none of them
is homeomorphic to the torus.  But the torus is not an integral homology sphere, so this
Y-graph has no alternating sum in the free module on the set of homology spheres. -/
theorem not_isYBracket_torusY (R : Type*) [CommRing R] :
    ∃ (U : Set (Manifold.FlatTorus 3))
      (κ : Fin Clasper.TorusY.torusY.numEdges × Bool → ℝ × ℂ → Manifold.FlatTorus 3),
      Clasper.TorusY.torusY.IsYGraph ∧ Clasper.TorusY.torusY.IsSurgeryTube U κ ∧
      (∃ Q : BordismB.ClosedOrientedManifold 3,
        Clasper.IsTubeSurgery (Manifold.FlatTorus.orientation 3) κ Q.orientation) ∧
      (∀ Q : BordismB.ClosedOrientedManifold 3,
        Clasper.IsTubeSurgery (Manifold.FlatTorus.orientation 3) κ Q.orientation →
          (∃ (b : Q.carrier) (p q : FundamentalGroup Q.carrier b), p * q ≠ q * p) ∧
            ¬ Nonempty (Q.carrier ≃ₜ Manifold.FlatTorus 3)) ∧
      ∀ x : HomologySphereClass →₀ R,
        ¬ IsYBracket R (M := InstantonFloer.TorusAxis.closedManifold)
          (fun _ : Fin 1 => Clasper.TorusY.torusY) (fun _ => κ) x := by
  obtain ⟨c, e, L, T, W, hT, hW, -⟩ := Clasper.TorusY.exists_isOrientedDehnSurgery_mul_ne_mul
  have key : ∀ Q : BordismB.ClosedOrientedManifold 3,
      Clasper.IsTubeSurgery (Manifold.FlatTorus.orientation 3)
        (fun v => Clasper.placeTube Clasper.TorusY.torusYChart Clasper.discCompress
          (Clasper.flatYEnds.symm v)) Q.orientation →
      ∃ (b : Q.carrier) (p q : FundamentalGroup Q.carrier b), p * q ≠ q * p :=
    fun _ ⟨_, _, _, _, hT', hs⟩ => Clasper.TorusY.exists_mul_ne_mul_of_isOrientedDehnSurgery
      Clasper.isDiscCompression_discCompress hT' hs
  refine ⟨_, _, ⟨rfl, rfl, rfl, Clasper.TorusY.isConnected_torusY_carrier⟩,
    Clasper.TorusY.isSurgeryTube_torusY, ⟨W, c, e, L, T, hT, hW⟩, fun Q hQ => ?_, fun x hx => ?_⟩
  · obtain ⟨b, p, q, hpq⟩ := key Q hQ
    exact ⟨⟨b, p, q, hpq⟩, fun ⟨f⟩ => hpq (FundamentalGroup.mul_comm_of_homeomorph f
      (Clasper.TorusY.mul_comm_fundamentalGroup_flatTorus 3) b p q)⟩
  · exact not_isIntegralHomologySphere_flatTorus
      (isIntegralHomologySphere_of_isYBracket R _ _ hx)

/-! ### The three filtrations -/

section Filtrations

variable (R : Type*) [CommRing R]

/-- A submodule of the free module on the set of homology spheres that contains the class of
every homology sphere is the whole module. -/
theorem eq_top_of_forall_single_mem (F : Submodule R (HomologySphereClass →₀ R))
    (h : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (hM : IsIntegralHomologySphere (𝓡 3) M.carrier),
      Finsupp.single (HomologySphereClass.mk M hM) (1 : R) ∈ F) : F = ⊤ := by
  refine (Submodule.eq_top_iff').2 fun x => ?_
  induction x using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | single c r =>
    obtain ⟨M, hM, rfl⟩ := exists_mk_eq c
    have h1 := F.smul_mem r (h M hM)
    rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at h1

/-- The filtration by algebraically split links starts with the whole module: the link without
components in a homology sphere gives the class of that homology sphere. -/
theorem asFiltration_zero : asFiltration R 0 = ⊤ := by
  refine eq_top_of_forall_single_mem R _ fun M hM => Submodule.subset_span ?_
  exact ⟨M, Clasper.TubeSurgery.emptyLink M.carrier, Clasper.TubeSurgery.emptyTube M.carrier, hM,
    ⟨hM, fun i => i.elim0⟩, Knot.UnitFramedSanity.hasUnitFraming_of_eq_zero _ rfl,
    (isLinkBracket_zero_iff R hM _ _).2 rfl⟩

/-- The filtration by boundary links starts with the whole module. -/
theorem boundaryFiltration_zero : boundaryFiltration R 0 = ⊤ := by
  refine eq_top_of_forall_single_mem R _ fun M hM => Submodule.subset_span ?_
  exact ⟨M, Clasper.TubeSurgery.emptyLink M.carrier, Clasper.TubeSurgery.emptyTube M.carrier, hM,
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
    Knot.UnitFramedSanity.hasUnitFraming_of_eq_zero _ rfl,
    (isLinkBracket_zero_iff R hM _ _).2 rfl⟩

/-- The filtration by Y-graphs starts with the whole module: the empty family of Y-graphs in a
homology sphere gives the class of that homology sphere. -/
theorem yFiltration_zero : yFiltration R 0 = ⊤ := by
  refine eq_top_of_forall_single_mem R _ fun M hM => Submodule.subset_span ?_
  exact ⟨M, fun i => i.elim0, fun i => i.elim0, hM, (isYBracket_zero_iff R hM _ _ _).2 rfl⟩

/-- From index `1` on, the filtration by algebraically split links lies in the kernel of the
augmentation. -/
theorem asFiltration_le_ker_augmentation {d : ℕ} (hd : 0 < d) :
    asFiltration R d ≤ LinearMap.ker (augmentation R) := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨M, L, T, -, -, -, hx⟩
  exact augmentation_eq_zero_of_isLinkBracket R T hd hx

/-- From index `1` on, the filtration by boundary links lies in the kernel of the
augmentation. -/
theorem boundaryFiltration_le_ker_augmentation {d : ℕ} (hd : 0 < d) :
    boundaryFiltration R d ≤ LinearMap.ker (augmentation R) := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨M, L, T, -, -, -, hx⟩
  exact augmentation_eq_zero_of_isLinkBracket R T hd hx

/-- From index `1` on, the filtration by Y-graphs lies in the kernel of the augmentation. -/
theorem yFiltration_le_ker_augmentation {d : ℕ} (hd : 0 < d) :
    yFiltration R d ≤ LinearMap.ker (augmentation R) := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨M, S, κ, -, hx⟩
  exact augmentation_eq_zero_of_isYBracket R S κ hd hx

/-- Non-example. Over a non-trivial ring the class of a homology sphere does not lie in any of
the three submodules of index `d ≥ 1`, so these are proper submodules. -/
theorem single_notMem_filtrations [Nontrivial R] {d : ℕ} (hd : 0 < d) (c : HomologySphereClass) :
    Finsupp.single c (1 : R) ∉ asFiltration R d ∧
      Finsupp.single c (1 : R) ∉ boundaryFiltration R d ∧
      Finsupp.single c (1 : R) ∉ yFiltration R d := by
  have key : ∀ F : Submodule R (HomologySphereClass →₀ R),
      F ≤ LinearMap.ker (augmentation R) → Finsupp.single c (1 : R) ∉ F := by
    intro F hF h
    have h1 := hF h
    rw [LinearMap.mem_ker, augmentation_single] at h1
    exact one_ne_zero h1
  exact ⟨key _ (asFiltration_le_ker_augmentation R hd),
    key _ (boundaryFiltration_le_ker_augmentation R hd),
    key _ (yFiltration_le_ker_augmentation R hd)⟩

/-- The difference of the classes of a homology sphere and of the homology sphere obtained from
it by surgery along a knot with framing `1` or `-1` lies in the submodule of index `1` of the
filtration by algebraically split links, and in that of the filtration by boundary links when
the knot has a Seifert surface. -/
theorem sub_mem_asFiltration_one {M W : BordismB.ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hW : IsIntegralHomologySphere (𝓡 3) W.carrier) {K : Knot.Link (𝓡 3) M.carrier 1}
    (T : Knot.Tube K) (hT : T.HasUnitFraming)
    (hS : IsOrientedDehnSurgery M.orientation T (fun _ => 0) (fun _ => 1) W.orientation) :
    Finsupp.single (HomologySphereClass.mk M hM) (1 : R) -
        Finsupp.single (HomologySphereClass.mk W hW) 1 ∈ asFiltration R 1 ∧
      (K.IsBoundaryLink → Finsupp.single (HomologySphereClass.mk M hM) (1 : R) -
        Finsupp.single (HomologySphereClass.mk W hW) 1 ∈ boundaryFiltration R 1) := by
  have hx : IsLinkBracket R T (Finsupp.single (HomologySphereClass.mk M hM) (1 : R) -
      Finsupp.single (HomologySphereClass.mk W hW) 1) :=
    (isLinkBracket_one_iff R hM T _).2 ⟨W, hW, hS, rfl⟩
  refine ⟨Submodule.subset_span ⟨M, K, T, hM, ?_, hT, hx⟩,
    fun hK => Submodule.subset_span ⟨M, K, T, hM, hK, hT, hx⟩⟩
  exact isAlgebraicallySplit_of_le_one hM K le_rfl

/-- The difference of the classes of a homology sphere and of a homology sphere obtained from it
by surgery on a Y-graph lies in the submodule of index `1` of the filtration by Y-graphs. -/
theorem sub_mem_yFiltration_one {M W : BordismB.ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hW : IsIntegralHomologySphere (𝓡 3) W.carrier)
    {G : Clasper.GraphClasper M.orientation (∅ : Set M.carrier)} (hG : G.IsYGraph)
    (hS : G.IsSurgeryResult W.orientation) :
    Finsupp.single (HomologySphereClass.mk M hM) (1 : R) -
      Finsupp.single (HomologySphereClass.mk W hW) 1 ∈ yFiltration R 1 := by
  obtain ⟨U, κ, hκ, hT⟩ := hS
  exact Submodule.subset_span ⟨M, fun _ => G, fun _ => κ, hM,
    (isYBracket_one_iff R hM _ _ _).2 ⟨hG, ⟨U, hκ⟩, W, hW, hT, rfl⟩⟩

/-- Surgery on a Y-graph in an integral homology sphere gives an integral homology sphere, so
the condition on the surgered manifolds in the alternating sum of a Y-graph holds for every
Y-graph and every choice of the solid tori around its framed link. -/
theorem isIntegralHomologySphere_of_isYGraph_of_isSurgeryResult
    {M W : BordismB.ClosedOrientedManifold 3} (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    {G : Clasper.GraphClasper M.orientation (∅ : Set M.carrier)} (hG : G.IsYGraph)
    (hS : G.IsSurgeryResult W.orientation) : IsIntegralHomologySphere (𝓡 3) W.carrier :=
  (hS.isIntegralHomologySphere_iff hG.2.2.2 (isAllowable_of_isYGraph hG)).1 hM

/-- Every Y-graph `G` in an integral homology sphere `M` has an alternating sum: surgery on `G`
exists and gives an integral homology sphere `W`, so for suitable solid tori around the framed
link of `G` the class of `M` minus the class of `W` is the alternating sum of the family with
the one member `G`, an element of the submodule of index `1` of the filtration by Y-graphs. -/
theorem exists_isYBracket_of_isYGraph {M : BordismB.ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (G : Clasper.GraphClasper M.orientation (∅ : Set M.carrier)) (hG : G.IsYGraph) :
    ∃ (κ : Fin G.numEdges × Bool → ℝ × ℂ → M.carrier) (W : BordismB.ClosedOrientedManifold 3)
      (hW : IsIntegralHomologySphere (𝓡 3) W.carrier),
      G.IsSurgeryResult W.orientation ∧
        IsYBracket R (fun _ : Fin 1 => G) (fun _ => κ)
          (Finsupp.single (HomologySphereClass.mk M hM) 1 -
            Finsupp.single (HomologySphereClass.mk W hW) 1) ∧
        Finsupp.single (HomologySphereClass.mk M hM) (1 : R) -
          Finsupp.single (HomologySphereClass.mk W hW) 1 ∈ yFiltration R 1 := by
  obtain ⟨W, U, κ, hκ, hT⟩ := G.exists_isSurgeryResult M
  have hS : G.IsSurgeryResult W.orientation := ⟨U, κ, hκ, hT⟩
  have hW := isIntegralHomologySphere_of_isYGraph_of_isSurgeryResult hM hG hS
  exact ⟨κ, W, hW, hS, (isYBracket_one_iff R hM _ _ _).2 ⟨hG, ⟨U, hκ⟩, W, hW, hT, rfl⟩,
    sub_mem_yFiltration_one R hM hW hG hS⟩

end Filtrations

/-- The source's alternating sum.  A family of disjoint Y-graphs in an integral homology sphere has
exactly one alternating sum, whatever solid tori are taken around their framed links. -/
theorem existsUnique_isYBracket (R : Type*) [CommRing R] {d : ℕ}
    {M : BordismB.ClosedOrientedManifold 3} (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
    (hS : ∀ i, (S i).IsYGraph) (hd : Pairwise fun i j => Disjoint (S i).carrier (S j).carrier) :
    ∃! x : HomologySphereClass →₀ R, ∃ κ, IsYBracket R S κ x :=
  Checks.YGraphBracket.existsUnique_isYBracket R hM hS hd

/-- Example. The alternating sum of a Y-graph exists: surgery on the Y-clasper of the 3-sphere,
along the solid tori of its framed link of six components, gives an integral homology sphere `N`
(the result is simply connected: the leaves bound discs), so the class of the sphere minus the
class of `N` is the alternating sum of the family with the one member `Clasper.sphereY`, and it
lies in the submodule of index `1` of the filtration by Y-graphs. -/
theorem exists_isYBracket_sphereY (R : Type*) [CommRing R] :
    ∃ (κ : Fin 1 → Fin Clasper.sphereY.numEdges × Bool → ℝ × ℂ → sphere.carrier)
      (x : HomologySphereClass →₀ R),
      IsYBracket R (M := sphere) (fun _ : Fin 1 => Clasper.sphereY) κ x ∧
        x ∈ yFiltration R 1 := by
  obtain ⟨N, hN, U, κ, hκ, hT⟩ := Clasper.exists_isIntegralHomologySphere_isSurgeryResult_sphereY
  exact ⟨fun _ => κ, _, (isYBracket_one_iff R isIntegralHomologySphere_sphere _ _ _).2
      ⟨isYGraph_sphereY.1, ⟨U, hκ⟩, N, hN, hT, rfl⟩,
    sub_mem_yFiltration_one R isIntegralHomologySphere_sphere hN isYGraph_sphereY.1
      ⟨U, κ, hκ, hT⟩⟩

/-! ### Finite type invariants -/

section FiniteType

variable {R : Type*} [CommRing R]

/-- The notion of the source for the filtration by algebraically split links. An invariant has
`F^as`-degree `d` exactly when it vanishes at the alternating sum of every algebraically split
link with `d + 1` components and framings `1` or `-1` in a homology sphere. -/
theorem isFiniteTypeOfDegree_asFiltration_iff (d : ℕ)
    (v : (HomologySphereClass →₀ R) →ₗ[R] R) :
    IsFiniteTypeOfDegree (asFiltration R) d v ↔ ∀ (M : BordismB.ClosedOrientedManifold 3)
      (L : Knot.Link (𝓡 3) M.carrier (d + 1)) (T : Knot.Tube L) (x : HomologySphereClass →₀ R),
      IsIntegralHomologySphere (𝓡 3) M.carrier → IsAlgebraicallySplit L → T.HasUnitFraming →
      IsLinkBracket R T x → v x = 0 := by
  constructor
  · intro h M L T x hM hL hT hx
    exact h.2 (Submodule.subset_span ⟨M, L, T, hM, hL, hT, hx⟩)
  · intro h
    refine ⟨Or.inl rfl, Submodule.span_le.2 ?_⟩
    rintro x ⟨M, L, T, hM, hL, hT, hx⟩
    exact h M L T x hM hL hT hx

/-- The notion of the source for the filtration by boundary links. An invariant has
`F^b`-degree `d` exactly when it vanishes at the alternating sum of every boundary link with
`d + 1` components and framings `1` or `-1` in a homology sphere. -/
theorem isFiniteTypeOfDegree_boundaryFiltration_iff (d : ℕ)
    (v : (HomologySphereClass →₀ R) →ₗ[R] R) :
    IsFiniteTypeOfDegree (boundaryFiltration R) d v ↔
      ∀ (M : BordismB.ClosedOrientedManifold 3)
      (L : Knot.Link (𝓡 3) M.carrier (d + 1)) (T : Knot.Tube L) (x : HomologySphereClass →₀ R),
      IsIntegralHomologySphere (𝓡 3) M.carrier → L.IsBoundaryLink → T.HasUnitFraming →
      IsLinkBracket R T x → v x = 0 := by
  constructor
  · intro h M L T x hM hL hT hx
    exact h.2 (Submodule.subset_span ⟨M, L, T, hM, hL, hT, hx⟩)
  · intro h
    refine ⟨Or.inr (Or.inl rfl), Submodule.span_le.2 ?_⟩
    rintro x ⟨M, L, T, hM, hL, hT, hx⟩
    exact h M L T x hM hL hT hx

/-- The notion of the source for the filtration by Y-graphs. An invariant has `F^Y`-degree `d`
exactly when it vanishes at the alternating sum of every family of `d + 1` disjoint Y-graphs in
a homology sphere, for all solid tori around their framed links. -/
theorem isFiniteTypeOfDegree_yFiltration_iff (d : ℕ)
    (v : (HomologySphereClass →₀ R) →ₗ[R] R) :
    IsFiniteTypeOfDegree (yFiltration R) d v ↔ ∀ (M : BordismB.ClosedOrientedManifold 3)
      (S : Fin (d + 1) → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
      (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier)
      (x : HomologySphereClass →₀ R),
      IsIntegralHomologySphere (𝓡 3) M.carrier → IsYBracket R S κ x → v x = 0 := by
  constructor
  · intro h M S κ x hM hx
    exact h.2 (Submodule.subset_span ⟨M, S, κ, hM, hx⟩)
  · intro h
    refine ⟨Or.inr (Or.inr rfl), Submodule.span_le.2 ?_⟩
    rintro x ⟨M, S, κ, hM, hx⟩
    exact h M S κ x hM hx

/-- The zero form is a finite type invariant of every degree, for each of the three
filtrations. -/
theorem isFiniteTypeOfDegree_zero (d : ℕ) :
    IsFiniteTypeOfDegree (asFiltration R) d (0 : (HomologySphereClass →₀ R) →ₗ[R] R) ∧
      IsFiniteTypeOfDegree (boundaryFiltration R) d (0 : (HomologySphereClass →₀ R) →ₗ[R] R) ∧
      IsFiniteTypeOfDegree (yFiltration R) d (0 : (HomologySphereClass →₀ R) →ₗ[R] R) :=
  ⟨⟨Or.inl rfl, fun _ _ => rfl⟩, ⟨Or.inr (Or.inl rfl), fun _ _ => rfl⟩,
    ⟨Or.inr (Or.inr rfl), fun _ _ => rfl⟩⟩

/-- Sums and multiples of finite type invariants of degree `d` for one filtration are such
invariants. -/
theorem isFiniteTypeOfDegree_add_smul (F : ℕ → Submodule R (HomologySphereClass →₀ R)) (d : ℕ)
    (v w : (HomologySphereClass →₀ R) →ₗ[R] R) (r : R) (hv : IsFiniteTypeOfDegree F d v)
    (hw : IsFiniteTypeOfDegree F d w) : IsFiniteTypeOfDegree F d (v + r • w) := by
  refine ⟨hv.1, fun x hx => ?_⟩
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.mem_ker.1 (hv.2 hx), LinearMap.mem_ker.1 (hw.2 hx), smul_zero, add_zero]

/-- A finite type invariant of `F`-degree `d` factors through the quotient of the free module
by the submodule `F (d + 1)`, and for each of the three filtrations every linear form that
factors so is one. -/
theorem isFiniteTypeOfDegree_iff_exists_comp_mkQ
    (F : ℕ → Submodule R (HomologySphereClass →₀ R)) (d : ℕ)
    (v : (HomologySphereClass →₀ R) →ₗ[R] R) :
    IsFiniteTypeOfDegree F d v ↔
      (F = asFiltration R ∨ F = boundaryFiltration R ∨ F = yFiltration R) ∧
        ∃ w : ((HomologySphereClass →₀ R) ⧸ F (d + 1)) →ₗ[R] R, v = w ∘ₗ (F (d + 1)).mkQ := by
  constructor
  · intro h
    exact ⟨h.1, (F (d + 1)).liftQ v h.2, ((F (d + 1)).liftQ_mkQ v h.2).symm⟩
  · rintro ⟨hF, w, rfl⟩
    refine ⟨hF, fun x hx => ?_⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2 hx, map_zero]

/-- The alternating sums of boundary links are among those of algebraically split links: the
submodule of index `d` of the filtration by boundary links lies in that of the filtration by
algebraically split links. -/
theorem boundaryFiltration_le_asFiltration (d : ℕ) :
    boundaryFiltration R d ≤ asFiltration R d :=
  Submodule.span_mono fun _ ⟨M, L, T, hM, hL, hT, hx⟩ =>
    ⟨M, L, T, hM, isAlgebraicallySplit_of_isBoundaryLink hM hL, hT, hx⟩

/-- A finite type invariant of `F^as`-degree `d` is a finite type invariant of `F^b`-degree
`d`. -/
theorem isFiniteTypeOfDegree_boundaryFiltration_of_asFiltration {d : ℕ}
    {v : (HomologySphereClass →₀ R) →ₗ[R] R} (h : IsFiniteTypeOfDegree (asFiltration R) d v) :
    IsFiniteTypeOfDegree (boundaryFiltration R) d v :=
  ⟨Or.inr (Or.inl rfl), (boundaryFiltration_le_asFiltration (d + 1)).trans h.2⟩

/-- Example. The augmentation is a finite type invariant of degree `d`, for every `d` and in
particular of degree `0`, for each of the three filtrations. -/
theorem isFiniteTypeOfDegree_augmentation (d : ℕ) :
    IsFiniteTypeOfDegree (asFiltration R) d (augmentation R) ∧
      IsFiniteTypeOfDegree (boundaryFiltration R) d (augmentation R) ∧
      IsFiniteTypeOfDegree (yFiltration R) d (augmentation R) :=
  ⟨⟨Or.inl rfl, asFiltration_le_ker_augmentation R (Nat.succ_pos d)⟩,
    ⟨Or.inr (Or.inl rfl), boundaryFiltration_le_ker_augmentation R (Nat.succ_pos d)⟩,
    ⟨Or.inr (Or.inr rfl), yFiltration_le_ker_augmentation R (Nat.succ_pos d)⟩⟩

/-- Non-example. Over a non-trivial ring the family of zero submodules is none of the three
filtrations, so no linear form, not even the zero form, is a finite type invariant of any
degree with respect to it. -/
theorem not_isFiniteTypeOfDegree_bot [Nontrivial R] (d : ℕ)
    (v : (HomologySphereClass →₀ R) →ₗ[R] R) :
    ¬ IsFiniteTypeOfDegree (fun _ => (⊥ : Submodule R (HomologySphereClass →₀ R))) d v := by
  have hne : (⊥ : Submodule R (HomologySphereClass →₀ R)) ≠ ⊤ := by
    intro h
    have h1 : Finsupp.single (HomologySphereClass.mk sphere isIntegralHomologySphere_sphere)
        (1 : R) ∈ (⊥ : Submodule R (HomologySphereClass →₀ R)) := h ▸ Submodule.mem_top
    exact one_ne_zero (Finsupp.single_eq_zero.1 ((Submodule.mem_bot R).1 h1))
  rintro ⟨h | h | h, -⟩
  · exact hne ((congrFun h 0).trans (asFiltration_zero R))
  · exact hne ((congrFun h 0).trans (boundaryFiltration_zero R))
  · exact hne ((congrFun h 0).trans (yFiltration_zero R))

/-- An invariant of `F^as`-degree `0` does not change under surgery along a knot with framing
`1` or `-1`; the same holds for an invariant of `F^b`-degree `0` when the knot has a Seifert
surface. -/
theorem eq_of_isFiniteTypeOfDegree_zero {v : (HomologySphereClass →₀ R) →ₗ[R] R}
    {M W : BordismB.ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hW : IsIntegralHomologySphere (𝓡 3) W.carrier) {K : Knot.Link (𝓡 3) M.carrier 1}
    (T : Knot.Tube K) (hT : T.HasUnitFraming)
    (hS : IsOrientedDehnSurgery M.orientation T (fun _ => 0) (fun _ => 1) W.orientation) :
    (IsFiniteTypeOfDegree (asFiltration R) 0 v →
        v (Finsupp.single (HomologySphereClass.mk M hM) 1) =
          v (Finsupp.single (HomologySphereClass.mk W hW) 1)) ∧
      (IsFiniteTypeOfDegree (boundaryFiltration R) 0 v → K.IsBoundaryLink →
        v (Finsupp.single (HomologySphereClass.mk M hM) 1) =
          v (Finsupp.single (HomologySphereClass.mk W hW) 1)) := by
  have h := sub_mem_asFiltration_one R hM hW T hT hS
  constructor
  · intro hv
    have h1 := LinearMap.mem_ker.1 (hv.2 h.1)
    rwa [map_sub, sub_eq_zero] at h1
  · intro hv hK
    have h1 := LinearMap.mem_ker.1 (hv.2 (h.2 hK))
    rwa [map_sub, sub_eq_zero] at h1

/-- Non-example. Over a non-trivial ring the coefficient of the class of the 3-sphere is a
linear form which is neither of `F^as`-degree `0` nor of `F^b`-degree `0`: the trefoil is an
algebraically split link and a boundary link with one component, and the form takes the value
`1` at the alternating sum of the trefoil with framing `1`, the class of the 3-sphere minus
another class. -/
theorem not_isFiniteTypeOfDegree_zero_lapply [Nontrivial R] :
    ¬ IsFiniteTypeOfDegree (asFiltration R) 0 (Finsupp.lapply (R := R)
        (HomologySphereClass.mk sphere isIntegralHomologySphere_sphere)) ∧
      ¬ IsFiniteTypeOfDegree (boundaryFiltration R) 0 (Finsupp.lapply (R := R)
        (HomologySphereClass.mk sphere isIntegralHomologySphere_sphere)) := by
  obtain ⟨T, W, hW, -, hT, hne, hs, -⟩ := exists_isLinkBracket_trefoil R
  have h := eq_of_isFiniteTypeOfDegree_zero (v := Finsupp.lapply (R := R)
    (HomologySphereClass.mk sphere isIntegralHomologySphere_sphere))
    isIntegralHomologySphere_sphere hW T hT hs
  constructor
  · intro hv
    have h1 := h.1 hv
    simp [Finsupp.lapply_apply, hne] at h1
  · intro hv
    have h1 := h.2 hv isBoundaryLink_trefoil
    simp [Finsupp.lapply_apply, hne] at h1

/-- An invariant of `F^Y`-degree `0` does not change under surgery on a Y-graph. -/
theorem eq_of_isFiniteTypeOfDegree_yFiltration_zero {v : (HomologySphereClass →₀ R) →ₗ[R] R}
    (hv : IsFiniteTypeOfDegree (yFiltration R) 0 v) {M W : BordismB.ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hW : IsIntegralHomologySphere (𝓡 3) W.carrier)
    {G : Clasper.GraphClasper M.orientation (∅ : Set M.carrier)} (hG : G.IsYGraph)
    (hS : G.IsSurgeryResult W.orientation) :
    v (Finsupp.single (HomologySphereClass.mk M hM) 1) =
      v (Finsupp.single (HomologySphereClass.mk W hW) 1) := by
  have h := LinearMap.mem_ker.1 (hv.2 (sub_mem_yFiltration_one R hM hW hG hS))
  rwa [map_sub, sub_eq_zero] at h

end FiniteType

/-! ### Surgery in stages -/

section Stages

variable {R : Type*} [CommRing R] {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}

/-- The alternating sum of `d + 1` disjoint Y-graphs, in two stages.  It is the alternating sum
of the first `d` Y-graphs in `M`, with their solid tori, minus an alternating sum of `d`
disjoint Y-graphs in the manifold `M'` obtained from `M` by surgery along the solid tori of the
last Y-graph, which is an integral homology sphere. -/
theorem exists_sub_of_isYBracket_succ
    {S : Fin (d + 1) → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
    {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier}
    {x : HomologySphereClass →₀ R} (h : IsYBracket R S κ x) :
    ∃ (x₁ x₂ : HomologySphereClass →₀ R) (M' : BordismB.ClosedOrientedManifold 3)
      (S' : Fin d → Clasper.GraphClasper M'.orientation (∅ : Set M'.carrier))
      (κ' : ∀ i, Fin (S' i).numEdges × Bool → ℝ × ℂ → M'.carrier),
      IsIntegralHomologySphere (𝓡 3) M'.carrier ∧
      Clasper.IsTubeSurgery M.orientation (κ (Fin.last d)) M'.orientation ∧
      IsYBracket R (fun i => S i.castSucc) (fun i => κ i.castSucc) x₁ ∧
      IsYBracket R S' κ' x₂ ∧ x = x₁ - x₂ := by
  classical
  obtain ⟨U, W, hW, hS, hU, hT, hx⟩ := h
  obtain ⟨j, S', U', κ', hjc, hS', hU', hst⟩ := Clasper.exists_stage_family S
    (fun i => (hS i).2) hU {Fin.last d} Fin.castSuccEmb
    (fun i => by simp [Fin.castSucc_ne_last]) (hT {Fin.last d})
  let hu : Unique ↥({Fin.last d} : Finset (Fin (d + 1))) :=
    { default := ⟨Fin.last d, Finset.mem_singleton_self _⟩
      uniq := fun i => Subtype.ext (Finset.mem_singleton.1 i.2) }
  refine ⟨∑ s : Finset (Fin d), (-1 : R) ^ s.card •
      Finsupp.single (HomologySphereClass.mk (W (s.map Fin.castSuccEmb)) (hW _)) 1,
    ∑ s : Finset (Fin d), (-1 : R) ^ s.card • Finsupp.single (HomologySphereClass.mk
      (W (insert (Fin.last d) (s.map Fin.castSuccEmb))) (hW _)) 1,
    W {Fin.last d}, S', κ', hW _, ?_,
    ⟨fun i => U i.castSucc, fun s => W (s.map Fin.castSuccEmb),
      fun s => hW _, fun i => hS i.castSucc, fun i i' hii' =>
        hU (fun h => hii' (Fin.castSucc_injective _ h)), fun s => ?_, rfl⟩,
    ⟨U', fun s => W (insert (Fin.last d) (s.map Fin.castSuccEmb)), fun s => hW _,
      fun i => ⟨⟨(hS' i).1.trans (hS _).1.1, (hS' i).2.1.trans (hS _).1.2.1,
        (hS' i).2.2.1.trans (hS _).1.2.2.1, ?_⟩, (hS' i).2.2.2.2⟩, hU', fun s => ?_, rfl⟩, ?_⟩
  · exact (Clasper.isTubeSurgery_reindex_iff
      (κ := fun p : (Σ i : (({Fin.last d} : Finset (Fin (d + 1))) : Type),
        Fin (S i).numEdges × Bool) => κ p.1 p.2)
      (Equiv.uniqueSigma
        (fun i : (({Fin.last d} : Finset (Fin (d + 1))) : Type) =>
          Fin (S i).numEdges × Bool)).symm).2 (hT {Fin.last d})
  · exact (Clasper.isTubeSurgery_sigma_map_iff (fun i => κ i) (s.map Fin.castSuccEmb)
      Fin.castSuccEmb s (fun k => by simp)).1 (hT _)
  · rw [(hS' i).2.2.2.1]
    exact (hS _).1.2.2.2.image j (hjc.mono fun x hx => Set.mem_iUnion.2
      ⟨i, Clasper.GraphClasper.IsSurgeryTube.carrier_subset (hS _).2 hx⟩)
  · exact hst s _ (fun k => by simp) (hT _)
  · rw [hx, Finset.sum_finset_fin_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_map]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map,
        pow_succ, mul_neg_one, neg_smul]

/-- The filtration by Y-graphs is decreasing: the submodule of index `d + 1` lies in the
submodule of index `d`. -/
theorem yFiltration_succ_le (R : Type*) [CommRing R] (d : ℕ) :
    yFiltration R (d + 1) ≤ yFiltration R d := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨M, S, κ, hM, hx⟩
  obtain ⟨x₁, x₂, M', S', κ', hM', -, h₁, h₂, rfl⟩ := exists_sub_of_isYBracket_succ hx
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨M, _, _, hM, h₁⟩)
    (Submodule.subset_span ⟨M', S', κ', hM', h₂⟩)

/-- The filtration by algebraically split links is a decreasing family of submodules. -/
theorem antitone_asFiltration (R : Type*) [CommRing R] : Antitone (asFiltration R) :=
  Manifold3.antitone_asFiltration R

/-- The filtration by boundary links is a decreasing family of submodules. -/
theorem antitone_boundaryFiltration (R : Type*) [CommRing R] : Antitone (boundaryFiltration R) :=
  Checks.BoundaryFiltration.antitone_boundaryFiltration R

/-- The filtration by Y-graphs is a decreasing family of submodules. -/
theorem antitone_yFiltration (R : Type*) [CommRing R] : Antitone (yFiltration R) :=
  antitone_nat_of_succ_le (yFiltration_succ_le R)

/-- A finite type invariant of `F^Y`-degree `d` is of `F^Y`-degree `e` for every `e ≥ d`. -/
theorem isFiniteTypeOfDegree_yFiltration_of_le {d e : ℕ} (hde : d ≤ e)
    {v : (HomologySphereClass →₀ R) →ₗ[R] R} (h : IsFiniteTypeOfDegree (yFiltration R) d v) :
    IsFiniteTypeOfDegree (yFiltration R) e v :=
  ⟨h.1, (antitone_yFiltration R (Nat.succ_le_succ hde)).trans h.2⟩

/-- Every manifold in the alternating sum of a family of disjoint Y-graphs in `M` is
`Y_1`-equivalent to `M`: the surgeries can be done one Y-graph at a time, the Y-graphs not yet
used being carried into the manifold obtained so far. -/
theorem yEquivalent_of_forall_isTubeSurgery
    {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
    {U : Fin d → Set M.carrier} {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier}
    {W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3}
    (hS : ∀ i, (S i).IsYGraph ∧ (S i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hT : ∀ s : Finset (Fin d), Clasper.IsTubeSurgery M.orientation
      (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) (W s).orientation)
    (s : Finset (Fin d)) : Clasper.YEquivalent 1 M (W s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hemp : IsEmpty (Σ i : ((∅ : Finset (Fin d)) : Type), Fin (S i).numEdges × Bool) :=
      ⟨fun p => Finset.notMem_empty _ p.1.2⟩
    exact Relation.EqvGen.rel _ _
      (Or.inr ((Clasper.isTubeSurgery_of_isEmpty_iff _ _ _).1 (hT ∅)))
  | insert i s his ih =>
    obtain ⟨j, S', U', κ', hjc, hS', -, hst⟩ := Clasper.exists_stage_family S
      (fun i => (hS i).2) hU s (Function.Embedding.punit i) (fun _ => his) (hT s)
    let hu : Unique ↥({PUnit.unit} : Finset PUnit.{1}) :=
      { default := ⟨PUnit.unit, Finset.mem_singleton_self _⟩
        uniq := fun u => Subtype.ext (Subsingleton.elim _ _) }
    have hY : (S' PUnit.unit).IsYGraph :=
      ⟨(hS' _).1.trans (hS i).1.1, (hS' _).2.1.trans (hS i).1.2.1,
        (hS' _).2.2.1.trans (hS i).1.2.2.1, by
          rw [(hS' _).2.2.2.1]
          exact (hS i).1.2.2.2.image j (hjc.mono fun x hx => Set.mem_iUnion.2
            ⟨PUnit.unit, Clasper.GraphClasper.IsSurgeryTube.carrier_subset (hS i).2 hx⟩)⟩
    have hc : ∀ k, k ∈ insert i s ↔
        k ∈ s ∨ ∃ u ∈ ({PUnit.unit} : Finset PUnit.{1}), Function.Embedding.punit i u = k := by
      intro k
      rw [Finset.mem_insert]
      constructor
      · rintro (rfl | h)
        · exact Or.inr ⟨PUnit.unit, Finset.mem_singleton_self _, rfl⟩
        · exact Or.inl h
      · rintro (h | ⟨u, -, rfl⟩)
        · exact Or.inr h
        · exact Or.inl rfl
    have hR : (S' PUnit.unit).IsSurgeryResult (W (insert i s)).orientation := by
      refine ⟨U' _, κ' _, (hS' _).2.2.2.2, ?_⟩
      exact (Clasper.isTubeSurgery_reindex_iff
        (κ := fun p : (Σ u : (({PUnit.unit} : Finset PUnit.{1}) : Type),
          Fin (S' u).numEdges × Bool) => κ' p.1 p.2)
        (Equiv.uniqueSigma
          (fun u : (({PUnit.unit} : Finset PUnit.{1}) : Type) =>
            Fin (S' u).numEdges × Bool)).symm).2
        (hst {PUnit.unit} (insert i s) hc (hT (insert i s)))
    exact Relation.EqvGen.trans _ _ _ ih
      (Relation.EqvGen.rel _ _ (Or.inl (isYSurgery_of_isYGraph hY hR)))

/-- In an integral homology sphere the alternating sum of a family of disjoint Y-graphs asks
nothing of the surgered manifolds: as soon as the surgeries along the subfamilies exist, their
results are integral homology spheres, being `Y_1`-equivalent to `M`, and the alternating sum
is the signed sum of their classes. -/
theorem exists_isYBracket_of_forall_isTubeSurgery (R : Type*) [CommRing R]
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
    {U : Fin d → Set M.carrier} {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier}
    {W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3}
    (hS : ∀ i, (S i).IsYGraph ∧ (S i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hT : ∀ s : Finset (Fin d), Clasper.IsTubeSurgery M.orientation
      (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) (W s).orientation) :
    ∃ hW : ∀ s, IsIntegralHomologySphere (𝓡 3) (W s).carrier,
      IsYBracket R S κ (∑ s : Finset (Fin d),
        (-1 : R) ^ s.card • Finsupp.single (HomologySphereClass.mk (W s) (hW s)) 1) :=
  ⟨fun s => (yEquivalent_of_forall_isTubeSurgery hS hU hT s).isIntegralHomologySphere_iff.1 hM,
    U, W, _, hS, hU, hT, rfl⟩

end Stages

/-! ### Y-graphs with a non-zero alternating sum -/

/-- Example (a Y-graph whose alternating sum is not zero).  The Y-clasper of the 3-sphere whose
three leaves are unknots with one twist is a Y-graph.  Surgery on it gives an integral homology
sphere `W` which is not simply connected, so its alternating sum, the class of the 3-sphere minus
the class of `W`, is a non-zero element of the submodule of index `1` of the filtration by
Y-graphs. -/
theorem exists_isYBracket_twistedY (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (κ : Fin 1 → Fin Clasper.twistedY.numEdges × Bool → ℝ × ℂ → sphere.carrier)
      (W : BordismB.ClosedOrientedManifold 3) (hW : IsIntegralHomologySphere (𝓡 3) W.carrier),
      ¬ SimplyConnectedSpace W.carrier ∧
      IsYBracket R (M := sphere) (fun _ : Fin 1 => Clasper.twistedY) κ
        (Finsupp.single (HomologySphereClass.mk sphere isIntegralHomologySphere_sphere) 1 -
          Finsupp.single (HomologySphereClass.mk W hW) 1) ∧
      Finsupp.single (HomologySphereClass.mk sphere isIntegralHomologySphere_sphere) (1 : R) -
        Finsupp.single (HomologySphereClass.mk W hW) 1 ∈ yFiltration R 1 ∧
      Finsupp.single (HomologySphereClass.mk sphere isIntegralHomologySphere_sphere) (1 : R) -
        Finsupp.single (HomologySphereClass.mk W hW) 1 ≠ 0 := by
  have hY : (Clasper.twistedY : Clasper.GraphClasper sphere.orientation ∅).IsYGraph :=
    ⟨rfl, rfl, rfl, Clasper.isConnected_twistedY_carrier⟩
  obtain ⟨W, c, e, L, T, hT, hs, hr⟩ := Clasper.exists_isSurgeryResult_twistedY
  have hπ : ¬ SimplyConnectedSpace W.carrier :=
    Clasper.not_simplyConnectedSpace_of_isOrientedDehnSurgery_twistedY
      Clasper.isDiscCompression_discCompress hT hs
  have hW := isIntegralHomologySphere_of_isYGraph_of_isSurgeryResult
    isIntegralHomologySphere_sphere hY hr
  have hne : HomologySphereClass.mk sphere isIntegralHomologySphere_sphere ≠
      HomologySphereClass.mk W hW := by
    intro h
    obtain ⟨f, -⟩ := (mk_sphere_eq_iff W hW).1 h
    have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    exact hπ f.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  have hm := sub_mem_yFiltration_one R isIntegralHomologySphere_sphere hW hY hr
  obtain ⟨U, κ, hκ, hT'⟩ := hr
  refine ⟨fun _ => κ, W, hW, hπ, (isYBracket_one_iff R isIntegralHomologySphere_sphere _ _ _).2
    ⟨hY, ⟨U, hκ⟩, W, hW, hT', rfl⟩, hm, fun h => ?_⟩
  have h1 := congrArg (fun x : HomologySphereClass →₀ R =>
    x (HomologySphereClass.mk sphere isIntegralHomologySphere_sphere)) h
  simp [hne.symm] at h1

/-- Example (`d` Y-graphs with a non-zero alternating sum).  For every `d` there are `d` disjoint
Y-graphs in the 3-sphere, translates of the Y-clasper whose leaves are unknots with one twist,
whose alternating sum `x` has the coefficient `1` at the class of the 3-sphere: surgery on one or
more of them gives a homology sphere which is not simply connected. -/
theorem exists_isYBracket_apply_sphere_eq_one (R : Type*) [CommRing R] (d : ℕ) :
    ∃ (S : Fin d → Clasper.GraphClasper sphere.orientation (∅ : Set sphere.carrier))
      (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → sphere.carrier)
      (x : HomologySphereClass →₀ R), IsYBracket R S κ x ∧ x ∈ yFiltration R d ∧
        x (HomologySphereClass.mk sphere isIntegralHomologySphere_sphere) = 1 := by
  classical
  have hU : Pairwise fun i j : Fin d => Disjoint (YGraphRow.nbhd i) (YGraphRow.nbhd j) :=
    fun i j h => YGraphRow.disjoint_nbhd fun e => h (Fin.ext e)
  have hex : ∀ s : Finset (Fin d), ∃ N : BordismB.ClosedOrientedManifold 3,
      Clasper.IsTubeSurgery sphere.orientation
        (fun p : (Σ _ : s, Fin 3 × Bool) => YGraphRow.tube p.1 p.2) N.orientation := fun s =>
    Clasper.GraphClasper.exists_isTubeSurgery_sigma sphere (U := fun i : s => YGraphRow.nbhd i)
      (κ := fun i : s => YGraphRow.tube i) (fun i j h => hU fun e => h (Subtype.ext e))
      (fun i => YGraphRow.tube_mem i) fun i =>
        (YGraphRow.isAtlas_graph i).exists_tube Clasper.isDiscCompression_discCompress
  choose W hW using hex
  obtain ⟨hH, hx⟩ := exists_isYBracket_of_forall_isTubeSurgery R (M := sphere)
    isIntegralHomologySphere_sphere (S := fun i : Fin d => YGraphRow.graph i)
    (U := fun i => YGraphRow.nbhd i) (κ := fun i => YGraphRow.tube i) (W := W)
    (fun i => ⟨YGraphRow.isYGraph_graph i, YGraphRow.isSurgeryTube_graph i⟩) hU hW
  refine ⟨_, _, _, hx, Submodule.subset_span ⟨sphere, _, _, isIntegralHomologySphere_sphere, hx⟩,
    ?_⟩
  have hmk : ∀ s, HomologySphereClass.mk (W s) (hH s) =
      HomologySphereClass.mk sphere isIntegralHomologySphere_sphere ↔ s = ∅ := by
    intro s
    rw [eq_comm, mk_sphere_eq_iff]
    constructor
    · rintro ⟨f, -⟩
      by_contra hs
      have : Nonempty s := (Finset.nonempty_iff_ne_empty.2 hs).to_subtype
      have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
        EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
      exact YGraphRow.not_simplyConnectedSpace (f := fun i : s => ((i : Fin d) : ℕ))
        (fun i j h => Subtype.ext (Fin.ext h)) (hW s)
        f.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
    · rintro rfl
      have : IsEmpty (Σ _ : ((∅ : Finset (Fin d)) : Type), Fin 3 × Bool) :=
        ⟨fun p => Finset.notMem_empty _ p.1.2⟩
      exact (Clasper.isTubeSurgery_of_isEmpty_iff _ _ _).1 (hW ∅)
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single ∅]
  · simp [(hmk ∅).2 rfl]
  · intro s _ hs
    rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun h => hs ((hmk s).1 h.symm)), smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Over a non-trivial ring no submodule of the filtration by Y-graphs is zero. -/
theorem yFiltration_ne_bot (R : Type*) [CommRing R] [Nontrivial R] (d : ℕ) :
    yFiltration R d ≠ ⊥ := by
  obtain ⟨S, κ, x, -, hx, h1⟩ := exists_isYBracket_apply_sphere_eq_one R d
  intro h
  rw [h, Submodule.mem_bot] at hx
  rw [hx, Finsupp.zero_apply] at h1
  exact zero_ne_one h1

/-- Non-example. Over a non-trivial ring the coefficient of the class of the 3-sphere is a linear
form that is of no `F^Y`-degree. -/
theorem not_isFiniteTypeOfDegree_yFiltration_lapply {R : Type*} [CommRing R] [Nontrivial R]
    (d : ℕ) : ¬ IsFiniteTypeOfDegree (yFiltration R) d (Finsupp.lapply (R := R)
      (HomologySphereClass.mk sphere isIntegralHomologySphere_sphere)) := by
  intro h
  obtain ⟨S, κ, x, -, hx, h1⟩ := exists_isYBracket_apply_sphere_eq_one R (d + 1)
  exact one_ne_zero (h1.symm.trans (h.2 hx))

/-! ### Link with the clasper filtration of Habiro -/

section ClasperFiltration

variable {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
  {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
  {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier}

/-- Link with the alternating sums of Habiro.  The alternating sum of a family of `d` disjoint
Y-graphs in `M` is taken over manifolds `W s` which are `Y_1`-equivalent to `M`, and the same
alternating sum, written in the free abelian group on the classes of the manifolds
`Y_1`-equivalent to `M`, is the alternating sum of a family of disjoint connected allowable graph
claspers with `d` nodes in total. -/
theorem exists_isSchemeBracket_of_isYBracket {x : HomologySphereClass →₀ ℤ}
    (h : IsYBracket ℤ S κ x) :
    ∃ (W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3)
      (hW : ∀ s, IsIntegralHomologySphere (𝓡 3) (W s).carrier)
      (hY : ∀ s, Clasper.YEquivalent 1 M (W s)),
      x = ∑ s : Finset (Fin d),
        (-1 : ℤ) ^ s.card • Finsupp.single (HomologySphereClass.mk (W s) (hW s)) 1 ∧
      Clasper.IsSchemeBracket M d (∑ s : Finset (Fin d),
        (-1 : ℤ) ^ s.card • FreeAbelianGroup.of (Clasper.YClass.mk M (W s) (hY s))) := by
  obtain ⟨U, W, hW, hS, hU, hT, hx⟩ := h
  have hY := yEquivalent_of_forall_isTubeSurgery hS hU hT
  refine ⟨W, hW, hY, hx, ⟨M, d, S, U, κ, W, hY, Relation.EqvGen.refl M, fun i => ?_, hU,
    ?_, hT, rfl⟩⟩
  · exact ⟨(hS i).1.2.2.2, isAllowable_of_isYGraph (hS i).1, (hS i).2⟩
  · simp [fun i => (hS i).1.1]

/-- Link of the two filtrations.  The alternating sum of a family of `d` disjoint Y-graphs in an
integral homology sphere `M` lies in the submodule of index `d` of the filtration by Y-graphs,
and the same alternating sum, written in the free abelian group on the classes of the manifolds
`Y_1`-equivalent to `M`, lies in the subgroup of index `d` of the clasper filtration of `M`. -/
theorem mem_yFiltration_and_mem_clasper_yFiltration {x : HomologySphereClass →₀ ℤ}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier) (h : IsYBracket ℤ S κ x) :
    x ∈ yFiltration ℤ d ∧
      ∃ (W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3)
        (hW : ∀ s, IsIntegralHomologySphere (𝓡 3) (W s).carrier)
        (hY : ∀ s, Clasper.YEquivalent 1 M (W s)),
        x = ∑ s : Finset (Fin d),
          (-1 : ℤ) ^ s.card • Finsupp.single (HomologySphereClass.mk (W s) (hW s)) 1 ∧
        (∑ s : Finset (Fin d), (-1 : ℤ) ^ s.card •
          FreeAbelianGroup.of (Clasper.YClass.mk M (W s) (hY s))) ∈ Clasper.yFiltration M d := by
  obtain ⟨W, hW, hY, hx, hB⟩ := exists_isSchemeBracket_of_isYBracket h
  exact ⟨Submodule.subset_span ⟨M, S, κ, hM, h⟩, W, hW, hY, hx, AddSubgroup.subset_closure hB⟩

/-- Link of the two notions of degree.  Let `v` be a finite type invariant of degree `d` in the
sense of Goussarov and Habiro on the manifolds `Y_1`-equivalent to `M`, and let `w` be a linear
form on the free module on the homology spheres which takes the same values as `v` on the
homology spheres `Y_1`-equivalent to `M`.  Then `w` vanishes at the alternating sum of every
family of `d + 1` disjoint Y-graphs in `M`: on these sums `w` behaves as an invariant of degree
`d` for the filtration by Y-graphs. -/
theorem apply_eq_zero_of_isYInvariantOfDegree
    {S : Fin (d + 1) → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
    {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier}
    {v : FreeAbelianGroup (Clasper.YClass M) →+ ℤ} (hv : Clasper.IsYInvariantOfDegree M d v)
    {w : (HomologySphereClass →₀ ℤ) →ₗ[ℤ] ℤ}
    (hw : ∀ (N : BordismB.ClosedOrientedManifold 3)
      (hN : IsIntegralHomologySphere (𝓡 3) N.carrier) (hY : Clasper.YEquivalent 1 M N),
      w (Finsupp.single (HomologySphereClass.mk N hN) 1) =
        v (FreeAbelianGroup.of (Clasper.YClass.mk M N hY)))
    {x : HomologySphereClass →₀ ℤ} (h : IsYBracket ℤ S κ x) : w x = 0 := by
  obtain ⟨W, hW, hY, hx, hB⟩ := exists_isSchemeBracket_of_isYBracket h
  have h0 := hv _ (AddSubgroup.subset_closure hB)
  rw [map_sum] at h0
  rw [hx, map_sum, ← h0]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_zsmul, map_zsmul, hw (W s) (hW s) (hY s)]

/-- Link of the two filtrations in index `1`, written out.  The alternating sum
of a single Y-graph in `M` is the class of a manifold `W ∅`, diffeomorphic to `M`, minus the
class of the manifold `W {0}` obtained from `M` by surgery on the Y-graph; both manifolds are
`Y_1`-equivalent to `M`, and the same difference, written in the free abelian group on the
classes of the manifolds `Y_1`-equivalent to `M`, lies in the subgroup of index `1` of the
clasper filtration of `M`. -/
theorem exists_mem_clasper_yFiltration_one
    {S : Fin 1 → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
    {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier}
    {x : HomologySphereClass →₀ ℤ} (h : IsYBracket ℤ S κ x) :
    ∃ (W : Finset (Fin 1) → BordismB.ClosedOrientedManifold 3)
      (hW : ∀ s, IsIntegralHomologySphere (𝓡 3) (W s).carrier)
      (hY : ∀ s, Clasper.YEquivalent 1 M (W s)),
      x = Finsupp.single (HomologySphereClass.mk (W ∅) (hW ∅)) 1 -
        Finsupp.single (HomologySphereClass.mk (W {0}) (hW {0})) 1 ∧
      FreeAbelianGroup.of (Clasper.YClass.mk M (W ∅) (hY ∅)) -
        FreeAbelianGroup.of (Clasper.YClass.mk M (W {0}) (hY {0})) ∈ Clasper.yFiltration M 1 := by
  obtain ⟨U, W, hW, hS, hU, hT, hx⟩ := id h
  let hu : Unique ↥({0} : Finset (Fin 1)) :=
    { default := ⟨0, Finset.mem_singleton_self 0⟩
      uniq := fun i => Subtype.ext (Subsingleton.elim _ _) }
  have hemp : IsEmpty (Σ i : ((∅ : Finset (Fin 1)) : Type), Fin (S i).numEdges × Bool) :=
    ⟨fun p => Finset.notMem_empty _ p.1.2⟩
  have hY : ∀ s, Clasper.YEquivalent 1 M (W s) := by
    intro s
    have hs : s = ∅ ∨ s = {0} := by
      revert s
      decide
    rcases hs with rfl | rfl
    · exact Relation.EqvGen.rel _ _
        (Or.inr ((Clasper.isTubeSurgery_of_isEmpty_iff _ _ _).1 (hT ∅)))
    · refine Relation.EqvGen.rel _ _ (Or.inl (isYSurgery_of_isYGraph (hS 0).1
        ⟨U 0, κ 0, (hS 0).2, ?_⟩))
      exact (Clasper.isTubeSurgery_reindex_iff
        (κ := fun p : (Σ i : (({0} : Finset (Fin 1)) : Type), Fin (S i).numEdges × Bool) =>
          κ p.1 p.2)
        (Equiv.uniqueSigma
          (fun i : (({0} : Finset (Fin 1)) : Type) => Fin (S i).numEdges × Bool)).symm).2
        (hT {0})
  have hB : Clasper.IsSchemeBracket M 1 (∑ s : Finset (Fin 1),
      (-1 : ℤ) ^ s.card • FreeAbelianGroup.of (Clasper.YClass.mk M (W s) (hY s))) :=
    ⟨M, 1, S, U, κ, W, hY, Relation.EqvGen.refl M,
      fun i => ⟨(hS i).1.2.2.2, isAllowable_of_isYGraph (hS i).1, (hS i).2⟩, hU,
      by simp [fun i => (hS i).1.1], hT, rfl⟩
  refine ⟨W, hW, hY, ?_, ?_⟩
  · rw [hx, Finset.sum_finset_fin_one, Finset.card_empty, pow_zero, one_smul, Finset.card_singleton,
      pow_one, neg_smul, one_smul, ← sub_eq_add_neg]
  · have hmem : _ ∈ Clasper.yFiltration M 1 := AddSubgroup.subset_closure hB
    rw [Finset.sum_finset_fin_one, Finset.card_empty, pow_zero, one_smul, Finset.card_singleton,
      pow_one, neg_smul, one_smul, ← sub_eq_add_neg] at hmem
    exact hmem

end ClasperFiltration

end Manifold3.FiniteTypeSanity
