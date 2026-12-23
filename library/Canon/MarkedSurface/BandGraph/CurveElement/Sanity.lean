/-
Tests of the elements of curves and of collections of arcs and loops.
-/
import Canon.Cluster.SemifieldSeed.Sanity
import Canon.Cluster.TropicalSemifield.Sanity
import Canon.Lemmas.Cluster.SemifieldSeed.RankOneCoeff
import Canon.Lemmas.FurtherTheory.MarkedSurface.ArcVariable
import Canon.Lemmas.FurtherTheory.MarkedSurface.BraceletValue
import Canon.Lemmas.FurtherTheory.MarkedSurface.MatchingSums
import Canon.Lemmas.Supplements.MarkedSurface.ElementMem
import Canon.Lemmas.FurtherNotions.ClosedLoopSeparation
import Canon.Lemmas.FurtherNotions.MatchingNumbers
import Canon.MarkedSurface.BandGraph.CurveElement
import Canon.MarkedSurface.BandGraph.Collection.Sanity
import Canon.MarkedSurface.BandGraph.Witnesses.Bordered

/-!
# The elements of curves in the square and in the annulus

The element that satisfies the defining equation is the chosen one. A generalized arc that contracts
has `0`, a boundary segment `1` and a contractible loop `-2`, a kink changes the sign, and homotopic
and reversed curves have one element. In the square, cut along a diagonal, the other diagonal has
`2 / x`, and two copies of it have the square of this. In the annulus without coefficients the core
has `u = (x₀² + 1 + x₁²) / (x₀ x₁)`, twice round it has `u² - 2`, and two cores have `u²`.

The `k`-th bracelet of a loop, as a closed loop, has up to a coefficient the `k`-th Chebyshev
polynomial of the element of the loop. For principal coefficients that is the source's formula, with
the product of the coefficients of the crossed arcs, whichever closed path is taken round the loop:
the core of the annulus twice round has `u² - 2 y₀ y₁`.

On every surface a bangle is multiplicative and `1` for the empty collection, and for principal
coefficients it is the product of the sums of `y(P) x(P)` over the crossing monomials. The element
of an arc or loop satisfies the separation formula, with an `F`-polynomial and a `g`-vector that do
not depend on the coefficients. For principal coefficients arcs, loops, bracelets and bangles have
leading terms.

With two marked points the elements of all curves and bangles lie in the cluster algebra. Those of
arcs and of loops that do not contract are positive in every cluster. The elements of the arcs are
the cluster variables, every cluster consists of those of the arcs of an ideal triangulation, and
every cluster monomial is the element of a collection. In the square with a coefficient `y` the
other diagonal has `(y + 1) / ((y ⊕ 1) x)`. The core of the annulus twice round has a sum of seven
terms, for the good matchings of its band graph, and its snake graphs have eight perfect matchings.
-/

noncomputable section

namespace MarkedSurface.CurveElementTest

open scoped Manifold ContDiff
open TestLoops ClusterAlgebra Cluster Cluster.SemifieldSeed SquareModel CollectionTest FurtherTheory
  Polynomial

attribute [local instance] fact_finrank_plane

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)}
  (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
  (hTri : IsIdealTriangulation (Set.range T)) (R : Realisation o T) (hB : S₀.B = R.matrix)

/-- A number is the element of a curve exactly when it is the chosen one. -/
theorem curveElement_eq (c) (z : F) :
    IsCurveElement R S₀ c z ↔ curveElement hS hbd hT hTri R hB c = z := by
  have h := existsUnique_isCurveElement hS hbd hT hTri R hB c
  exact ⟨fun hz => h.unique h.exists.choose_spec hz, fun e => e ▸ h.exists.choose_spec⟩

/-- The element of an arc of the triangulation is its variable. -/
theorem curveElement_arc (i : Fin n) :
    curveElement hS hbd hT hTri R hB (Sum.inl (T i)) = S₀.x i :=
  (curveElement_eq hS hbd hT hTri R hB _ _).1 ⟨hbd, Or.inl ⟨i, rfl, rfl⟩⟩

/-- **A contractible kink changes the sign.** -/
theorem curveElement_kink (c) (k : ℕ) :
    curveElement hS hbd hT hTri R hB (Sum.inl (Sum.inr (c, k + 1))) =
      -curveElement hS hbd hT hTri R hB (Sum.inl (Sum.inr (c, k))) := by
  rw [← curveElement_eq, isCurveElement_succ_iff, neg_neg, curveElement_eq]

/-- **Paths between marked points**: a path that stays at its start has `0`, one that runs along an
edge of the triangulation has the variable of the arc, or `1` along a boundary segment, and
homotopic paths and the reversed path have the same element. -/
theorem curveElement_path {a b : M} (γ : Path (a : S) b) :
    let x := fun {a b : M} (γ : Path (a : S) b) =>
      curveElement hS hbd hT hTri R hB (Sum.inl (Sum.inr (Sum.inl ⟨a, b, γ⟩, 0)))
    ((∀ t, γ t = a) → x γ = 0) ∧
      (∀ e, Set.BijOn γ (Set.Ioo 0 1) (Subtype.val '' R.triangulation.edgeSet e) →
        x γ = Sum.elim S₀.x (fun _ => 1) e) ∧
      (∀ η, γ.Homotopic η → x η = x γ) ∧ x γ.symm = x γ := by
  intro x
  have key := fun {a b : M} (γ : Path (a : S) b) z =>
    curveElement_eq hS hbd hT hTri R hB (Sum.inl (Sum.inr (Sum.inl ⟨a, b, γ⟩, 0))) z
  refine ⟨fun h => (key γ _).1 ⟨hbd, 0, by simp, Or.inl ⟨γ, .refl _, h, rfl⟩⟩,
    fun e h => (key γ _).1 ⟨hbd, _, by simp, Or.inr (Or.inl ⟨γ, e, .refl _, h, rfl⟩)⟩,
    fun η h => (key η _).1 ?_,
    (key γ.symm _).1 ((isCurveElement_symm_iff hS hbd hT hTri).2 ((key γ _).2 rfl))⟩
  have hiff : ∀ δ, η.Homotopic δ ↔ γ.Homotopic δ := fun δ => ⟨h.trans, h.symm.trans⟩
  simpa only [IsCurveElement, CrossingPath.FollowsPath, hiff] using (key γ _).2 rfl

/-- **Closed loops**: a contractible loop has `-2`, and homotopic loops and the reversed loop have
the same element. -/
theorem curveElement_closedLoop (ζ ζ' : C(Circle, {x : S // x ∉ (↑M : Set S)})) :
    let x := fun ζ => curveElement hS hbd hT hTri R hB (Sum.inl (Sum.inr (Sum.inr ζ, 0)))
    (ζ.Nullhomotopic → x ζ = -2) ∧ (ζ.Homotopic ζ' → x ζ' = x ζ) ∧
      ((∀ u, ζ' u = ζ u⁻¹) → x ζ' = x ζ) := by
  intro x
  have spec := fun ζ => ((curveElement_eq hS hbd hT hTri R hB
    (Sum.inl (Sum.inr (Sum.inr ζ, 0))) _).2 rfl).2
  exact ⟨fun h => by simpa using (isLoopElement_iff_of_nullhomotopic hbd h 0 _).1 (spec ζ),
    fun h => ((spec ζ).of_homotopic h).unique_of_reverse (Or.inl rfl) (spec ζ'),
    fun h => (spec ζ).unique_of_reverse (Or.inr h) (spec ζ')⟩

/-- An essential loop has the element of its parametrisations. -/
theorem curveElement_inr {ℓ : EssentialLoop (𝓡∂ 2) M}
    {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})} (hζ : ℓ.IsParametrisation ζ) :
    curveElement hS hbd hT hTri R hB (Sum.inr ℓ) =
      curveElement hS hbd hT hTri R hB (Sum.inl (Sum.inr (Sum.inr ζ, 0))) :=
  (curveElement_eq hS hbd hT hTri R hB _ _).1
    ((isCurveElement_iff_isLoopElement hS hbd hT hTri hζ).2
      ((curveElement_eq hS hbd hT hTri R hB _ _).2 rfl))

/-- **The element of a bracelet is a Chebyshev polynomial of the element of the loop**: a
coefficient `a k` times `T k (x_ℓ)` with coefficient `∏ y / s²`, the product over the arcs crossed
by a closed path `c` of the loop, whatever the parametrisation. In a tropical semifield `s` and all
`a k` are one if `1` absorbs the coefficients. -/
theorem curveElement_turned {ℓ : EssentialLoop (𝓡∂ 2) M} {d : ℕ}
    {c : CrossingPath R.triangulation.side d} (hc : c.RunsAround ℓ) :
    ∃ (s : P) (a : ℕ → P), a 1 = 1 ∧
      (1 + 1 = (1 : P) → (∀ i, 1 + S₀.y i = 1) → s = 1 ∧ ∀ k, a k = 1) ∧
      ∀ ζ, ℓ.IsParametrisation ζ → ∀ k, 1 ≤ k →
        curveElement hS hbd hT hTri R hB
            (Sum.inl (Sum.inr (Sum.inr (ζ.comp ⟨fun u => u ^ k, continuous_pow k⟩), 0))) =
          SemifieldSeed.coeff (a k) *
            (dickson 1 (SemifieldSeed.coeff ((∏ j, S₀.y (c.label j)) / s ^ 2)) k).eval
              (curveElement hS hbd hT hTri R hB (Sum.inr ℓ)) := by
  obtain ⟨x, s, a, ha, hp, h⟩ := exists_isLoopElement_pow hbd S₀ hc
  refine ⟨s, a, ha, hp, fun ζ hζ k hk => ?_⟩
  rw [(curveElement_eq hS hbd hT hTri R hB (Sum.inr ℓ) x).1 ⟨hbd, ζ, hζ, (h ζ hζ).1⟩]
  exact (curveElement_eq hS hbd hT hTri R hB _ _).1 ⟨hbd, (h ζ hζ).2 k hk⟩

/-- The bracelet of a loop does not depend on the parametrisation. -/
theorem curveElement_bracelet {ℓ : EssentialLoop (𝓡∂ 2) M}
    {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})} (hζ : ℓ.IsParametrisation ζ) (k : ℕ)
    (hk : 1 ≤ k) :
    curveElement hS hbd hT hTri R hB (Sum.inl (Sum.inr (Sum.inr (ℓ.bracelet k), 0))) =
      curveElement hS hbd hT hTri R hB
        (Sum.inl (Sum.inr (Sum.inr (ζ.comp ⟨fun u => u ^ k, continuous_pow k⟩), 0))) := by
  obtain ⟨d, c, hr⟩ := ℓ.exists_runsAround R
  obtain ⟨s, a, -, -, h⟩ := curveElement_turned hS hbd hT hTri R hB hr
  exact (h _ ℓ.exists_isParametrisation.choose_spec k hk).trans (h ζ hζ k hk).symm

/-- **The source's formula `x_Brac_k = T_k(x_ℓ)`**: for principal coefficients the bracelet has the
`k`-th Chebyshev polynomial of the element of the loop, with coefficient the product of the `y` of
the arcs that the loop crosses. -/
theorem curveElement_bracelet_principal (hy : IsTropicalSemifield S₀.y)
    {ℓ : EssentialLoop (𝓡∂ 2) M} {d : ℕ} {c : CrossingPath R.triangulation.side d}
    (hc : c.RunsAround ℓ) (k : ℕ) (hk : 1 ≤ k) :
    curveElement hS hbd hT hTri R hB (Sum.inl (Sum.inr (Sum.inr (ℓ.bracelet k), 0))) =
      (dickson 1 (SemifieldSeed.coeff (∏ j, S₀.y (c.label j))) k).eval
        (curveElement hS hbd hT hTri R hB (Sum.inr ℓ)) := by
  obtain ⟨s, a, -, hp, h⟩ := curveElement_turned hS hbd hT hTri R hB hc
  obtain ⟨h1, hy⟩ := one_add_eq_one_of_isTropicalSemifield hy
  obtain ⟨rfl, ha⟩ := hp h1 hy
  refine (h _ ℓ.exists_isParametrisation.choose_spec k hk).trans ?_
  rw [ha, map_one, one_mul, one_pow, div_one]

/-- An arc has the element of the paths that trace it. -/
theorem curveElement_inl {γ : Arc (𝓡∂ 2) M} {a b : M} {η : Path (a : S) b}
    (hγ : γ.IsRepresentative (Set.range η)) (hinj : Set.InjOn η (Set.Ioo 0 1))
    (hM : ∀ t ∈ Set.Ioo 0 1, η t ∉ M) :
    curveElement hS hbd hT hTri R hB (Sum.inl γ) =
      curveElement hS hbd hT hTri R hB (Sum.inl (Sum.inr (Sum.inl ⟨a, b, η⟩, 0))) :=
  (curveElement_eq hS hbd hT hTri R hB (Sum.inl γ) _).1
    ((isCurveElement_arc_iff hS hbd hT hTri hγ hinj hM).2
      ((curveElement_eq hS hbd hT hTri R hB _ _).2 rfl))

/-- No arc and no essential loop has the value `0` of a curve cutting out a monogon or the value
`-2` of a contractible loop. -/
theorem curveElement_ne (c : CurveClass (𝓡∂ 2) M) :
    curveElement hS hbd hT hTri R hB (c.map Sum.inl id) ≠ 0 ∧
      curveElement hS hbd hT hTri R hB (c.map Sum.inl id) ≠ -2 := by
  have h := element_add_natCast_ne_zero
    ((curveElement_eq hS hbd hT hTri R hB (c.map Sum.inl id) _).2 rfl)
  exact ⟨fun e => h 0 (by simp [e]), fun e => h 2 (by simp [e])⟩

end General

/-- In the square the cut diagonal has `x` and the other `2 / x`, and two copies of the other have
`(2 / x) ^ 2`. -/
theorem exists_square_elements : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (_ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2))
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 1 → Arc (𝓡∂ 2) M)
    (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) (R : Realisation o T)
    (hB : RankOneExample.seed.B = R.matrix) (γ : Arc (𝓡∂ 2) M),
    let x := RankOneExample.seed.x 0
    curveElement hS hbd hT hTri R hB (Sum.inl (T 0)) = x ∧
      curveElement hS hbd hT hTri R hB (Sum.inl γ) = 2 / x ∧
      ∀ μ : CompatibleCollection (𝓡∂ 2) M, μ.1 = Finsupp.single (Sum.inl γ) 2 →
        bangleElement hS hbd hT hTri R hB μ = (2 / x) ^ 2 := by
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, _,
    CutSquare.arcs, CutSquare.isBordered, CutSquare.forall_mem_boundary,
    CutSquare.isIdealTriangulation.1, CutSquare.isIdealTriangulation.2, CutSquare.realisation,
    CutSquare.seed_B, diameterArc 0, curveElement_arc _ _ _ _ _ _ 0, ?_⟩
  have h0 := (curveElement_eq (S₀ := RankOneExample.seed) CutSquare.isBordered
    CutSquare.forall_mem_boundary CutSquare.isIdealTriangulation.1
    CutSquare.isIdealTriangulation.2 CutSquare.realisation CutSquare.seed_B
    (Sum.inl (diameterArc 0)) _).1 ((isCurveElement_square _).2.2 rfl)
  refine ⟨h0, ?_⟩
  rintro ⟨m, hm⟩ (rfl : m = _)
  exact (elements_arc _ _ (fun _ => 1) _ 2).1.trans (congrArg (· ^ 2) h0)

open AnnulusBand in
/-- The core of the annulus without coefficients has `u = (x₀² + 1 + x₁²) / (x₀ x₁)`, the closed
loop that runs twice along it has `u ^ 2 - 2`, and two copies of the core have `u ^ 2`. -/
def AnnulusElements : Prop := ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (_ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2))
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) (R : Realisation o T)
    (hB : (seed 1).B = R.matrix) (ℓ : EssentialLoop (𝓡∂ 2) M),
    let u := ((seed 1).x 0 ^ 2 + 1 + (seed 1).x 1 ^ 2) / ((seed 1).x 0 * (seed 1).x 1)
    curveElement hS hbd hT hTri R hB (Sum.inr ℓ) = u ∧
      curveElement hS hbd hT hTri R hB (Sum.inl (Sum.inr (Sum.inr (ℓ.bracelet 2), 0))) =
        u ^ 2 - 2 ∧
      ∀ μ : CompatibleCollection (𝓡∂ 2) M, μ.1 = Finsupp.single (Sum.inr ℓ) 2 →
        bangleElement hS hbd hT hTri R hB μ = u ^ 2

/-- A loop of the annulus without coefficients. -/
theorem exists_annulus_elements : AnnulusElements := by
  unfold AnnulusElements
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, _,
    AnnulusModel.arcs, AnnulusModel.isBordered, AnnulusModel.forall_mem_boundary,
    AnnulusModel.isIdealTriangulation.1, AnnulusModel.isIdealTriangulation.2,
    AnnulusModel.realisation, AnnulusModel.seed_B 1, TestLoops.core, ?_⟩
  intro u
  have h0 := (curveElement_eq AnnulusModel.isBordered AnnulusModel.forall_mem_boundary
    AnnulusModel.isIdealTriangulation.1 AnnulusModel.isIdealTriangulation.2
    AnnulusModel.realisation (AnnulusModel.seed_B 1) (Sum.inr TestLoops.core) u).1
      ((isCurveElement_core u).2 rfl)
  have h1 := (one_add_eq_one_of_isTropicalSemifield
    (Cluster.TropicalSemifieldSanity.pi_isTropical (Fin 2))).1
  obtain ⟨s, a, -, hp, h⟩ := curveElement_turned AnnulusModel.isBordered
    AnnulusModel.forall_mem_boundary AnnulusModel.isIdealTriangulation.1
    AnnulusModel.isIdealTriangulation.2 AnnulusModel.realisation (AnnulusModel.seed_B 1)
    TestLoops.runsAround_corePath
  obtain ⟨rfl, ha⟩ := hp h1 fun _ => h1
  refine ⟨h0, (h _ TestLoops.core.exists_isParametrisation.choose_spec 2 one_le_two).trans ?_, ?_⟩
  · rw [h0, ha, dickson_two]
    simp [AnnulusBand.seed]
    norm_num
  · rintro ⟨m, hm⟩ (rfl : m = _)
    exact (bangle_loop _ _ _ 2).trans (congrArg (· ^ 2) h0)

open AnnulusBand in
/-- **The elements of the annulus for principal coefficients.** A loop has `u` with
`x₀ x₁ u = x₀² + y₁ + y₀ y₁ x₁²`, twice round it has `u ^ 2 - 2 y₀ y₁`, and two copies of it have
`u ^ 2`. A contractible loop has `-2`, and `2` with a kink. A boundary circle `β` has `1`, and `-1`
with a kink; once more round it crosses itself and has `u`, and back along itself it has `0`. -/
def AnnulusBracelets : Prop := ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (_ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2))
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) (R : Realisation o T)
    (hB : (seed gens).B = R.matrix) (ℓ : EssentialLoop (𝓡∂ 2) M)
    (p : {x : S // x ∉ (↑M : Set S)}) (a : M) (β : Path (a : S) a),
    let x := curveElement hS hbd hT hTri R hB
    let u := x (Sum.inr ℓ)
    let y : AnnulusBand.F := SemifieldSeed.coeff (gens 0 * gens 1)
    let point := fun k => Sum.inl (Sum.inr (Sum.inr (ContinuousMap.const Circle p), k))
    let path := fun (γ : Path (a : S) a) k => Sum.inl (Sum.inr (Sum.inl ⟨a, a, γ⟩, k))
    y ≠ 1 ∧
      (seed gens).x 0 * (seed gens).x 1 * u = (seed gens).x 0 ^ 2 +
        (SemifieldSeed.coeff (gens 1) + y * (seed gens).x 1 ^ 2) ∧
      x (Sum.inl (Sum.inr (Sum.inr (ℓ.bracelet 2), 0))) = u ^ 2 - 2 * y ∧
      (∀ μ : CompatibleCollection (𝓡∂ 2) M, μ.1 = Finsupp.single (Sum.inr ℓ) 2 →
        bangleElement hS hbd hT hTri R hB μ = u ^ 2) ∧
      x (point 0) = -2 ∧ x (point 1) = 2 ∧
      x (path β 0) = 1 ∧ x (path β 1) = -1 ∧
      x (path (β.trans β) 0) = u ∧ x (path (β.trans β.symm) 0) = 0

open AnnulusBand in
/-- The elements of the annulus for principal coefficients. -/
theorem exists_annulus_bracelets : AnnulusBracelets := by
  unfold AnnulusBracelets
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, _,
    AnnulusModel.arcs, AnnulusModel.isBordered, AnnulusModel.forall_mem_boundary,
    AnnulusModel.isIdealTriangulation.1, AnnulusModel.isIdealTriangulation.2,
    AnnulusModel.realisation, AnnulusModel.seed_B gens, TestLoops.core, TestLoops.turned 0 1,
    TwiceRound.mark, TwiceRound.once, ?_⟩
  intro x u y point path
  have key := fun c => curveElement_eq (S₀ := seed gens) AnnulusModel.isBordered
    AnnulusModel.forall_mem_boundary AnnulusModel.isIdealTriangulation.1
    AnnulusModel.isIdealTriangulation.2 AnnulusModel.realisation (AnnulusModel.seed_B gens) c
  have hpoint : x (point 0) = -2 :=
    (curveElement_closedLoop _ _ _ _ _ _ _ (.const _ (TestLoops.turned 0 1))).1 ⟨_, .refl _⟩
  have hcircle : x (path TwiceRound.once 0) = 1 :=
    (key _ _).1 (isCurveElement_boundaryCircle.1.2 rfl)
  refine ⟨fun e => ?_, ?_, ?_, ?_, hpoint,
    (curveElement_kink _ _ _ _ _ _ _ 0).trans (neg_eq_iff_eq_neg.2 hpoint),
    hcircle, (curveElement_kink _ _ _ _ _ _ _ 0).trans (congrArg Neg.neg hcircle),
    (key _ _).1 (isCurveElement_twiceRound.2 ((key _ _).2 rfl)),
    (key _ _).1 (isCurveElement_boundaryCircle.2.2 rfl)⟩
  · have e' := (seed gens).algebraicIndependent.algebraMap_injective (e.trans (map_one _).symm)
    rw [← map_one (MonoidAlgebra.of ℤ AnnulusBand.P)] at e'
    have := congrArg Tropical.untrop (congrFun (MonoidAlgebra.of_injective e') 0)
    simp [gens, TropicalSemifield.gen, Pi.mulSingle, Function.update] at this
  · have e := (LoopElementTest.isLoopElement_core_iff (seed gens) u).1
      ((key (Sum.inr TestLoops.core) u).2 rfl).2
    simpa [show (seed gens).y = gens from rfl, gens_add.1, y] using e
  · refine (curveElement_bracelet_principal (S₀ := seed gens) AnnulusModel.isBordered
      AnnulusModel.forall_mem_boundary AnnulusModel.isIdealTriangulation.1
      AnnulusModel.isIdealTriangulation.2 AnnulusModel.realisation (AnnulusModel.seed_B gens)
      (Cluster.TropicalSemifieldSanity.pi_isTropical (Fin 2)) TestLoops.runsAround_corePath 2
      one_le_two).trans ?_
    rw [Polynomial.dickson_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C, Fin.prod_univ_two]
    norm_num [x, u, y, TestLoops.corePath, AnnulusBand.band, labels, seed, mul_comm]
  · rintro ⟨m, hm⟩ (rfl : m = _)
    exact bangle_loop _ _ _ 2

section Collections

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)}
  (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
  (hTri : IsIdealTriangulation (Set.range T)) (R : Realisation o T) (hB : S₀.B = R.matrix)

/-- The empty collection has the element one. -/
theorem elements_of_empty (μ : CompatibleCollection (𝓡∂ 2) M) (hμ : μ.1 = 0) :
    bangleElement hS hbd hT hTri R hB μ = 1 := by
  obtain ⟨m, hm⟩ := μ
  obtain rfl : m = 0 := hμ
  rfl

/-- Putting two collections together multiplies their elements. -/
theorem bangle_add (μ ν ρ : CompatibleCollection (𝓡∂ 2) M) (h : μ.1 + ν.1 = ρ.1) :
    bangleElement hS hbd hT hTri R hB ρ =
      bangleElement hS hbd hT hTri R hB μ * bangleElement hS hbd hT hTri R hB ν := by
  unfold bangleElement CompatibleCollection.bangleProd
  rw [← h]
  exact Finsupp.prod_add_index' (fun c => pow_zero _) fun c k l => pow_add _ k l

/-- **A mixed collection**: an arc `γ` with multiplicity `a` and a loop `ℓ` with multiplicity `b`
have together `x_γ ^ a * x_ℓ ^ b`. -/
theorem elements_mixed (γ : Arc (𝓡∂ 2) M) (ℓ : EssentialLoop (𝓡∂ 2) M) (a b : ℕ)
    (μ : CompatibleCollection (𝓡∂ 2) M)
    (hμ : μ.1 = Finsupp.single (Sum.inl γ) a + Finsupp.single (Sum.inr ℓ) b) :
    bangleElement hS hbd hT hTri R hB μ = curveElement hS hbd hT hTri R hB (Sum.inl γ) ^ a *
      curveElement hS hbd hT hTri R hB (Sum.inr ℓ) ^ b :=
  (bangle_add hS hbd hT hTri R hB ⟨_, pairwise_single (Sum.inl γ) a⟩
    ⟨_, pairwise_single (Sum.inr ℓ) b⟩ μ hμ.symm).trans
    (congrArg₂ _ (elements_arc _ _ (fun _ => 1) γ a).1 (bangle_loop _ _ ℓ b))

/-- The source's formula for the element `z` of an arc `γ`: the crossing monomial times `z` is the
sum of `y(P) x(P)` over the perfect matchings `P` of the snake graph. -/
def IsArcSum (S₀ : SemifieldSeed P F (Fin n)) (γ : Arc (𝓡∂ 2) M) (z : F) : Prop :=
  ∃ (d : ℕ) (q : CrossingPath R.triangulation.side d) (Pmin : Finset q.SnakeEdge)
    (J : Finset q.SnakeEdge → Finset (Fin d)), q.IsCrossingSequence γ ∧
    q.IsMinimalMatching Pmin ∧ (∀ Q, q.IsPerfectMatching Q → q.IsHeightSet Pmin Q (J Q)) ∧
    (∏ j, S₀.x (q.label j)) * z = ∑ Q ∈ q.perfectMatchings,
      SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (q.label j)) * q.matchingWeight S₀.x Q

/-- The source's formula for the element `z` of an essential loop `ℓ`: the crossing monomial times
`z` is the sum of `y(P) x(P)` over the good matchings `P` of the band graph. -/
def IsLoopSum (S₀ : SemifieldSeed P F (Fin n)) (ℓ : EssentialLoop (𝓡∂ 2) M) (z : F) : Prop :=
  ∃ ζ, ℓ.IsParametrisation ζ ∧ ∃ (d : ℕ) (c : CrossingPath R.triangulation.side d)
    (Pmin : Finset c.SnakeEdge) (J : Finset c.SnakeEdge → Finset (Fin d))
    (hc : c.IsLoopCrossingSequence ζ), c.IsMinimalMatching Pmin ∧
    (∀ Q ∈ c.goodMatchings, c.IsHeightSet Pmin Q (J Q)) ∧
    (∏ j, S₀.x (c.label j)) * z = ∑ Q ∈ c.goodMatchings,
      SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (c.label j)) * c.goodWeight hc.isClosed S₀.x Q

/-- **For principal coefficients the element of an arc outside `T` is the source's.** -/
theorem curveElement_arc_principal (hy : IsTropicalSemifield S₀.y) {γ : Arc (𝓡∂ 2) M}
    (hγ : γ ∉ Set.range T) (z : F) :
    curveElement hS hbd hT hTri R hB (Sum.inl γ) = z ↔ IsArcSum R S₀ γ z := by
  classical
  have hone : ∀ {d : ℕ} (q : CrossingPath R.triangulation.side d) (Pmin : Finset q.SnakeEdge)
      (J : Finset q.SnakeEdge → Finset (Fin d)), q.IsCrossingSequence γ →
      q.IsMinimalMatching Pmin → (∀ Q, q.IsPerfectMatching Q → q.IsHeightSet Pmin Q (J Q)) →
      ∑ Q ∈ q.perfectMatchings, ((∏ j ∈ J Q, S₀.y (q.label j) : P) : WithZero P) = (1 : P) :=
    fun q Pmin J hq hP hJ => sum_coe_eq_one hy q.label
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hP.1⟩) (heightSet_minimal q hP (hJ _ hP.1))
  rw [← curveElement_eq hS hbd hT hTri R hB]
  constructor
  · rintro ⟨-, ⟨i, e, -⟩ | ⟨-, d, q, Pmin, J, s, hq, hP, hJ, hs, he⟩⟩
    · exact absurd ⟨i, e⟩ hγ
    rw [hone q Pmin J hq hP hJ, WithZero.coe_inj] at hs
    exact ⟨d, q, Pmin, J, hq, hP, hJ, by rwa [hs, map_one, one_mul] at he⟩
  · rintro ⟨d, q, Pmin, J, hq, hP, hJ, he⟩
    exact ⟨hbd, Or.inr ⟨hγ, d, q, Pmin, J, 1, hq, hP, hJ, (hone q Pmin J hq hP hJ).symm,
      by rwa [map_one, one_mul]⟩⟩

/-- **For principal coefficients the element of an essential loop is the source's.** -/
theorem curveElement_loop_principal (hy : IsTropicalSemifield S₀.y) (ℓ : EssentialLoop (𝓡∂ 2) M)
    (z : F) : curveElement hS hbd hT hTri R hB (Sum.inr ℓ) = z ↔ IsLoopSum R S₀ ℓ z := by
  classical
  rw [← curveElement_eq hS hbd hT hTri R hB]
  constructor
  · rintro ⟨-, ζ, hζ, h⟩
    obtain ⟨d, c, Pmin, J, hc, hP, hJ, he⟩ := LoopElementTest.formula_of_principal S₀ hy hζ h
    exact ⟨ζ, hζ, d, c, Pmin, J, hc, hP, hJ, he⟩
  · rintro ⟨ζ, hζ, d, c, Pmin, J, hc, hP, hJ, he⟩
    refine ⟨hbd, ζ, hζ, (hζ.isLoopElement_iff hbd z).2 ⟨d, c, Pmin, J, 1, hc, hP, hJ, ?_,
      by rwa [map_one, one_mul]⟩⟩
    have hgood := minimal_mem_goodMatchings c hc.isClosed hP
    exact (sum_coe_eq_one hy c.label hgood (heightSet_minimal c hP (hJ _ hgood))).symm

/-- **For principal coefficients the bangle is the source's product**: if `a` is `x i` at `T i`
and elsewhere, and `u` everywhere, the plain sum of `y(P) x(P)` over the crossing monomial, the
bangle is the product of their powers. -/
theorem bangle_principal (hy : IsTropicalSemifield S₀.y) (a : Arc (𝓡∂ 2) M → F)
    (u : EssentialLoop (𝓡∂ 2) M → F) (ha₀ : ∀ i, a (T i) = S₀.x i)
    (ha : ∀ γ, γ ∉ Set.range T → IsArcSum R S₀ γ (a γ)) (hu : ∀ ℓ, IsLoopSum R S₀ ℓ (u ℓ))
    (μ : CompatibleCollection (𝓡∂ 2) M) :
    bangleElement hS hbd hT hTri R hB μ = μ.1.prod fun c k => Sum.elim a u c ^ k := by
  unfold bangleElement CompatibleCollection.bangleProd
  refine Finsupp.prod_congr fun c _ => congrArg (· ^ μ.1 c) ?_
  rcases c with γ | ℓ
  · by_cases hγ : γ ∈ Set.range T
    · obtain ⟨i, rfl⟩ := hγ
      exact (curveElement_arc hS hbd hT hTri R hB i).trans (ha₀ i).symm
    · exact (curveElement_arc_principal hS hbd hT hTri R hB hy hγ _).2 (ha γ hγ)
  · exact (curveElement_loop_principal hS hbd hT hTri R hB hy ℓ _).2 (hu ℓ)

open scoped Classical in
/-- **The leading term of the element of an arc or loop**: for principal coefficients, times the
crossing monomial, it is one term free of coefficient variables plus terms whose coefficient is
not one. -/
theorem curveElement_leadingTerm (hy : IsTropicalSemifield S₀.y) :
    (∀ γ : Arc (𝓡∂ 2) M, γ ∉ Set.range T →
      ∃ (d : ℕ) (q : CrossingPath R.triangulation.side d) (Pmin : Finset q.SnakeEdge)
        (J : Finset q.SnakeEdge → Finset (Fin d)),
        q.IsCrossingSequence γ ∧ q.IsMinimalMatching Pmin ∧
        (∏ j, S₀.x (q.label j)) * curveElement hS hbd hT hTri R hB (Sum.inl γ) =
          q.matchingWeight S₀.x Pmin + ∑ Q ∈ q.perfectMatchings.erase Pmin,
            SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (q.label j)) * q.matchingWeight S₀.x Q ∧
        ∀ Q ∈ q.perfectMatchings.erase Pmin, ∏ j ∈ J Q, S₀.y (q.label j) ≠ 1) ∧
    ∀ ℓ : EssentialLoop (𝓡∂ 2) M, ∃ (ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})) (d : ℕ)
      (q : CrossingPath R.triangulation.side d) (Pmin : Finset q.SnakeEdge)
      (J : Finset q.SnakeEdge → Finset (Fin d)) (hq : q.IsLoopCrossingSequence ζ),
      ℓ.IsParametrisation ζ ∧ q.IsMinimalMatching Pmin ∧
      (∏ j, S₀.x (q.label j)) * curveElement hS hbd hT hTri R hB (Sum.inr ℓ) =
        q.goodWeight hq.isClosed S₀.x Pmin + ∑ Q ∈ q.goodMatchings.erase Pmin,
          SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (q.label j)) * q.goodWeight hq.isClosed S₀.x Q ∧
      ∀ Q ∈ q.goodMatchings.erase Pmin, ∏ j ∈ J Q, S₀.y (q.label j) ≠ 1 :=
  ⟨fun γ hγ => leadingTerm_arc hy hγ ((curveElement_eq hS hbd hT hTri R hB (Sum.inl γ) _).2 rfl),
    fun ℓ => leadingTerm_loop hy ((curveElement_eq hS hbd hT hTri R hB (Sum.inr ℓ) _).2 rfl)⟩

end Collections

section Separation

universe u v

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
  (hTri : IsIdealTriangulation (Set.range T)) (R : Realisation o T)

/-- The separation formula for an arc or essential loop `c`: there are a polynomial `Φ` with
constant term one, the `F`-polynomial, and exponents `g`, the `g`-vector, such that for any
coefficients `x_c` is `Φ(ŷ) * x ^ g` over the value of `Φ` at `y` in the semifield, where
`ŷ j = y j * ∏ x i ^ b i j`. -/
def HasSeparation (c : CurveClass (𝓡∂ 2) M) : Prop :=
  ∃ (Φ : MvPolynomial (Fin n) ℕ) (g : Fin n → ℤ), Φ.constantCoeff = 1 ∧
    ∀ {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
      (S₀ : SemifieldSeed P F (Fin n)) (hB : S₀.B = R.matrix), ∃ s : P,
      (s : WithZero P) =
          ∑ e ∈ Φ.support, Φ.coeff e • ((∏ i, S₀.y i ^ e i : P) : WithZero P) ∧
        curveElement hS hbd hT hTri R hB (c.map Sum.inl id) =
          Φ.aeval (fun j => SemifieldSeed.coeff (S₀.y j) * ∏ i, S₀.x i ^ S₀.B i j) /
            SemifieldSeed.coeff s * ∏ i, S₀.x i ^ g i

/-- **The separation formula** holds for every arc and every essential loop. -/
theorem curveElement_separation (c : CurveClass (𝓡∂ 2) M) :
    HasSeparation.{u, v} hS hbd hT hTri R c := by
  obtain ⟨Φ, g, h1, h⟩ := exists_isCurveElement_separation.{u, v} hbd R c
  refine ⟨Φ, g, h1, fun S₀ hB => ?_⟩
  obtain ⟨s, hs, hc⟩ := h S₀ hB
  exact ⟨s, hs, (curveElement_eq hS hbd hT hTri R hB _ _).1 hc⟩

end Separation

section LeadingTerms

/-- `z` has a *leading term*: it is a monomial `x ^ g` times a polynomial with constant term one in
`ŷ j = y j * ∏ x i ^ b i j`. For principal coefficients `x ^ g` is its one term free of coefficient
variables, and the others have the exponents `g` plus columns of the extended exchange matrix. -/
def HasLeadingTerm {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    {n : ℕ} (S₀ : SemifieldSeed P F (Fin n)) (z : F) : Prop :=
  ∃ (Φ : MvPolynomial (Fin n) ℕ) (g : Fin n → ℤ), Φ.constantCoeff = 1 ∧
    z = Φ.aeval (fun j => SemifieldSeed.coeff (S₀.y j) * ∏ i, S₀.x i ^ S₀.B i j) *
      ∏ i, S₀.x i ^ g i

/-- One has a leading term, and so have products and powers. -/
theorem hasLeadingTerm_mul {P F : Type*} [CoefficientSemifield P] [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] {n : ℕ} (S₀ : SemifieldSeed P F (Fin n)) :
    HasLeadingTerm S₀ 1 ∧
      (∀ z w, HasLeadingTerm S₀ z → HasLeadingTerm S₀ w → HasLeadingTerm S₀ (z * w)) ∧
      ∀ z, HasLeadingTerm S₀ z → ∀ k : ℕ, HasLeadingTerm S₀ (z ^ k) := by
  have hx := S₀.algebraicIndependent.ne_zero
  have h1 : HasLeadingTerm S₀ 1 := ⟨1, 0, map_one _, by simp⟩
  have hmul : ∀ z w, HasLeadingTerm S₀ z → HasLeadingTerm S₀ w → HasLeadingTerm S₀ (z * w) := by
    rintro _ _ ⟨Φ, g, h, rfl⟩ ⟨Ψ, g', h', rfl⟩
    refine ⟨Φ * Ψ, g + g', by rw [map_mul, h, h', one_mul], ?_⟩
    simp only [map_mul, Pi.add_apply, zpow_add₀ (hx _), Finset.prod_mul_distrib]
    ring
  refine ⟨h1, hmul, fun z hz k => ?_⟩
  induction k with
  | zero => simpa using h1
  | succ k ih => rw [pow_succ]; exact hmul _ _ ih hz

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)}
  (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
  (hTri : IsIdealTriangulation (Set.range T)) (R : Realisation o T) (hB : S₀.B = R.matrix)

/-- **The elements of the arcs are the cluster variables**: those of all seeds that mutations reach
from the given one, and different arcs have different ones. -/
theorem curveElement_clusterVariables :
    let x := fun γ : Arc (𝓡∂ 2) M => curveElement hS hbd hT hTri R hB (Sum.inl γ)
    Function.Injective x ∧ S₀.clusterVariables = Set.range x := by
  intro x
  obtain ⟨v, hinj, hrange, hx, -, h⟩ := FurtherTheory.MarkedSurface.exists_arcVariable hS hbd R hB
  obtain rfl : x = v := funext fun γ => by
    refine (curveElement_eq hS hbd hT hTri R hB _ _).1 ⟨hbd, ?_⟩
    by_cases hγ : γ ∈ Set.range T
    · obtain ⟨i, rfl⟩ := hγ
      exact Or.inl ⟨i, rfl, hx i⟩
    obtain ⟨d, q, hq⟩ := exists_isCrossingSequence (R := R) hγ
    obtain ⟨Pmin, hmin, -⟩ := q.existsUnique_isMinimalMatching (hq.one_le hγ)
    choose! J hJ using fun Q (hQ : q.IsPerfectMatching Q) =>
      (q.existsUnique_isHeightSet hmin hQ).exists
    obtain ⟨s, hs, he⟩ := h γ hγ d q hq Pmin J hmin hJ
    exact Or.inr ⟨hγ, d, q, Pmin, J, s, hq, hmin, hJ, hs, he⟩
  exact ⟨hinj, hrange⟩

/-- **The leading terms of arcs and loops**, also of loops that cross themselves: for principal
coefficients every arc, every essential loop and every closed loop that does not contract has one.
-/
theorem hasLeadingTerm_curveElement (hy : IsTropicalSemifield S₀.y) :
    (∀ c : CurveClass (𝓡∂ 2) M,
      HasLeadingTerm S₀ (curveElement hS hbd hT hTri R hB (c.map Sum.inl id))) ∧
    ∀ ζ : C(Circle, {x : S // x ∉ (↑M : Set S)}), ¬ ζ.Nullhomotopic →
      HasLeadingTerm S₀ (curveElement hS hbd hT hTri R hB (Sum.inl (Sum.inr (Sum.inr ζ, 0)))) := by
  refine ⟨fun c => ?_, fun ζ hζ => ?_⟩
  · obtain ⟨Φ, g, h1, h⟩ := exists_isCurveElement_separation hbd R c
    obtain ⟨s, hs, hc⟩ := h S₀ hB
    obtain rfl := FurtherNotions.eq_one_of_constantCoeff hy h1 hs
    exact ⟨Φ, g, h1, ((curveElement_eq hS hbd hT hTri R hB _ _).1 hc).trans (by simp)⟩
  · obtain ⟨Φ, g, h1, h⟩ := FurtherNotions.exists_isLoopElement_separation hbd R hζ
    obtain ⟨s, hs, hc⟩ := h S₀ hB
    obtain rfl := FurtherNotions.eq_one_of_constantCoeff hy h1 hs
    exact ⟨Φ, g, h1, ((curveElement_eq hS hbd hT hTri R hB _ _).1 ⟨hbd, hc⟩).trans (by simp)⟩

/-- **The leading terms of bracelets.** -/
theorem hasLeadingTerm_bracelet (hy : IsTropicalSemifield S₀.y) (ℓ : EssentialLoop (𝓡∂ 2) M)
    (k : ℕ) (hk : 1 ≤ k) : HasLeadingTerm S₀
      (curveElement hS hbd hT hTri R hB (Sum.inl (Sum.inr (Sum.inr (ℓ.bracelet k), 0)))) :=
  (hasLeadingTerm_curveElement hS hbd hT hTri R hB hy).2 _
    (not_nullhomotopic_pow R ℓ.exists_isParametrisation.choose_spec.not_nullhomotopic (by omega))

/-- **The leading terms of bangles**: for principal coefficients every collection has one. -/
theorem hasLeadingTerm_elements (hy : IsTropicalSemifield S₀.y)
    (μ : CompatibleCollection (𝓡∂ 2) M) :
    HasLeadingTerm S₀ (bangleElement hS hbd hT hTri R hB μ) := by
  obtain ⟨h1, hmul, hpow⟩ := hasLeadingTerm_mul S₀
  refine Finset.prod_induction _ _ hmul h1 fun c _ => hpow _ ?_ _
  have hc := (hasLeadingTerm_curveElement hS hbd hT hTri R hB hy).1
  rcases c with γ | ℓ
  exacts [hc (Sum.inl γ), hc (Sum.inr ℓ)]

end LeadingTerms

/-- In the square let the cut diagonal have the variable `x` and the coefficient `y`, with `y ⊕ 1`
not one. The other diagonal has `(y + 1) / ((y ⊕ 1) x)`. -/
theorem exists_square_coefficients : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (_ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2))
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 1 → Arc (𝓡∂ 2) M)
    (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) (R : Realisation o T)
    (hB : (RankOneCoeff.seed RankOneCoeff.gen⁻¹).B = R.matrix) (γ : Arc (𝓡∂ 2) M),
    let y := RankOneCoeff.gen⁻¹
    y + 1 ≠ 1 ∧ curveElement hS hbd hT hTri R hB (Sum.inl γ) =
      (SemifieldSeed.coeff y + 1) / (SemifieldSeed.coeff (y + 1) * (RankOneCoeff.seed y).x 0) := by
  obtain ⟨-, h⟩ := curveElement_clusterVariables (S₀ := RankOneCoeff.seed RankOneCoeff.gen⁻¹)
    CutSquare.isBordered CutSquare.forall_mem_boundary CutSquare.isIdealTriangulation.1
    CutSquare.isIdealTriangulation.2 CutSquare.realisation CutSquare.seed_B
  have hmem : ((RankOneCoeff.seed RankOneCoeff.gen⁻¹).mutate 0).x 0 ∈
      (RankOneCoeff.seed RankOneCoeff.gen⁻¹).clusterVariables :=
    Set.mem_biUnion (Relation.ReflTransGen.single ⟨0, rfl⟩) ⟨0, rfl⟩
  rw [h] at hmem
  obtain ⟨γ, hγ⟩ := hmem
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, _,
    CutSquare.arcs, CutSquare.isBordered, CutSquare.forall_mem_boundary,
    CutSquare.isIdealTriangulation.1, CutSquare.isIdealTriangulation.2, CutSquare.realisation,
    CutSquare.seed_B, γ, fun e => RankOneCoeff.one_add_inv_gen_ne_one ((add_comm _ _).trans e),
    hγ.trans ?_⟩
  simp [mutate, exchangeVariable, RankOneCoeff.seed]

open AnnulusBand in
/-- **Good matchings.** Let a loop run once round the annulus and have the element `u`, with
`x₀ x₁ u = x₀² + y₁ + y₀ y₁ x₁²` for principal coefficients. Twice round it has `u ^ 2 - 2 y₀ y₁`, a
sum of seven terms, for the good matchings of its band graph. Its snake graphs have eight perfect
matchings. -/
theorem exists_annulus_twice : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (_ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2))
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) (R : Realisation o T)
    (hB : (seed gens).B = R.matrix) (ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})),
    let x := (seed gens).x
    let twice := ζ.comp ⟨fun u => u ^ 2, continuous_pow 2⟩
    (∃ ℓ : EssentialLoop (𝓡∂ 2) M, ℓ.IsParametrisation ζ) ∧
      (x 0 * x 1) ^ 2 * curveElement hS hbd hT hTri R hB (Sum.inl (Sum.inr (Sum.inr twice, 0))) =
        (x 0 ^ 2 + (SemifieldSeed.coeff (gens 1) + SemifieldSeed.coeff (gens 0 * gens 1) * x 1 ^ 2))
          ^ 2 - 2 * SemifieldSeed.coeff (gens 0 * gens 1) * (x 0 * x 1) ^ 2 ∧
      ∀ (d : ℕ) (q : CrossingPath R.triangulation.side d), q.IsLoopCrossingSequence twice →
        q.perfectMatchings.card = 8 := by
  have hB := AnnulusModel.seed_B gens
  have hpar : TestLoops.core.IsParametrisation (turned 1) := by
    refine ⟨injective_turned_one, ?_⟩
    have hrange : Set.range (fun z => (turned 1 z).1) = Set.range coreMap := by
      refine subset_antisymm (Set.range_subset_iff.2 fun z => ⟨_, rfl⟩)
        (Set.range_subset_iff.2 fun z => ⟨z * (Circle.exp (Real.pi / 2))⁻¹, ?_⟩)
      simp [turned]
    exact hrange ▸ ⟨isEssentialLoopCurve_core, rfl⟩
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, _,
    AnnulusModel.arcs, AnnulusModel.isBordered, AnnulusModel.forall_mem_boundary,
    AnnulusModel.isIdealTriangulation.1, AnnulusModel.isIdealTriangulation.2,
    AnnulusModel.realisation, hB, turned 1, ⟨TestLoops.core, hpar⟩, ?_, fun d q hq => ?_⟩
  · rw [← curveElement_bracelet (S₀ := seed gens) _ _ _ _ _ hB hpar 2 one_le_two,
      curveElement_bracelet_principal (S₀ := seed gens) _ _ _ _ _ hB
        (Cluster.TropicalSemifieldSanity.pi_isTropical (Fin 2)) runsAround_corePath 2 one_le_two]
    have e := (LoopElementTest.isLoopElement_core_iff (seed gens) _).1
      ((curveElement_eq (S₀ := seed gens) AnnulusModel.isBordered AnnulusModel.forall_mem_boundary
        AnnulusModel.isIdealTriangulation.1 AnnulusModel.isIdealTriangulation.2
        AnnulusModel.realisation hB (Sum.inr TestLoops.core) _).2 rfl).2
    rw [show (seed gens).y = gens from rfl, gens_add.1, map_one, one_mul] at e
    have hy : ∏ j, (seed gens).y (corePath.label j) = gens 0 * gens 1 := by
      simp [Fin.prod_univ_two, corePath, AnnulusBand.band, labels, seed]
    rw [hy, ← e, Polynomial.dickson_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C]
    norm_num
    ring
  · obtain ⟨η, hη, hf⟩ := hq.1
    have htwice : (turned 1).comp ⟨fun u => u ^ 2, continuous_pow 2⟩ = turned 2 := by
      ext z
      simp [turned]
    obtain rfl : d = 4 := hf.length_eq followsLoop_twicePath (htwice ▸ hη).symm
    exact FurtherNotions.card_perfectMatchings_annulus q

end MarkedSurface.CurveElementTest

namespace Supplements.CurveElementTest

open scoped Manifold ContDiff
open ClusterAlgebra Cluster MarkedSurface MarkedSurface.CollectionTest
  MarkedSurface.CurveElementTest

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)}
  (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
  (hTri : IsIdealTriangulation (Set.range T)) (R : Realisation o T) (hB : S₀.B = R.matrix)

/-- **The elements lie in the cluster algebra** if at least two points are marked: those of arcs and
of essential loops, and those of curves that cross themselves, over any semifield. -/
theorem curveElement_mem_clusterAlgebra (hM : 2 ≤ M.card) (c) :
    curveElement hS hbd hT hTri R hB c ∈ S₀.clusterAlgebra :=
  mem_clusterAlgebra_of_isCurveElement hS hbd hM hT hTri R hB
    ((curveElement_eq hS hbd hT hTri R hB c _).2 rfl)

/-- **Bangles lie in the cluster algebra** if at least two points are marked. -/
theorem bangleElement_mem_clusterAlgebra (hM : 2 ≤ M.card) (μ : CompatibleCollection (𝓡∂ 2) M) :
    bangleElement hS hbd hT hTri R hB μ ∈ S₀.clusterAlgebra := by
  have key := curveElement_mem_clusterAlgebra hS hbd hT hTri R hB hM
  refine prod_mem fun c _ => pow_mem ?_ _
  rcases c with γ | ℓ
  exacts [key _, key _]

/-- **The elements are positive in every cluster**: the element of an arc, of an essential loop or
of a closed loop that does not contract is a Laurent polynomial with nonnegative coefficients in the
cluster of every seed that mutations reach. -/
theorem curveElement_mem_positiveLaurent {S₁ : SemifieldSeed P F (Fin n)}
    (h₁ : S₀.Reachable S₁) :
    (∀ c : CurveClass (𝓡∂ 2) M,
      curveElement hS hbd hT hTri R hB (c.map Sum.inl id) ∈ S₁.positiveLaurent) ∧
    ∀ ζ : C(Circle, {x : S // x ∉ (↑M : Set S)}), ¬ ζ.Nullhomotopic →
      curveElement hS hbd hT hTri R hB (Sum.inl (Sum.inr (Sum.inr ζ, 0))) ∈
        S₁.positiveLaurent := by
  obtain ⟨harc, hloop⟩ :=
    FurtherTheorems.LoopPositivity.mem_positiveLaurent_of_reachable hS hbd hT hTri R hB h₁
  have key := fun c => (curveElement_eq hS hbd hT hTri R hB c _).2 rfl
  refine ⟨?_, fun ζ hζ => hloop ζ _ hζ (key (Sum.inl (Sum.inr (Sum.inr ζ, 0)))).2⟩
  rintro (γ | ℓ)
  · exact harc ((curveElement_clusterVariables hS hbd hT hTri R hB).2 ▸ ⟨γ, rfl⟩)
  · obtain ⟨-, ζ, hζ, h⟩ := key (Sum.inr ℓ)
    exact hloop ζ _ hζ.not_nullhomotopic h

/-- **The clusters are the elements of triangulations**: the variables of every seed that mutations
reach are the elements of the arcs of an ideal triangulation. -/
theorem curveElement_clusters {S₁ : SemifieldSeed P F (Fin n)} (h₁ : S₀.Reachable S₁) :
    ∃ T₁ : Fin n → Arc (𝓡∂ 2) M, IsIdealTriangulation (Set.range T₁) ∧
      ∀ i, curveElement hS hbd hT hTri R hB (Sum.inl (T₁ i)) = S₁.x i := by
  obtain ⟨v, -, -, hx, hU, h⟩ := FurtherTheory.MarkedSurface.exists_arcVariable hS hbd R hB
  obtain ⟨T₁, hT₁, e⟩ := hU S₁ h₁
  refine ⟨T₁, hT₁, fun i => ?_⟩
  rw [e]
  refine (curveElement_eq hS hbd hT hTri R hB _ _).1 ⟨hbd, ?_⟩
  by_cases hγ : T₁ i ∈ Set.range T
  · obtain ⟨j, hj⟩ := hγ
    exact Or.inl ⟨j, hj, (congrArg v hj).symm.trans (hx j)⟩
  obtain ⟨d, q, hq⟩ := exists_isCrossingSequence (R := R) hγ
  obtain ⟨Pmin, hmin, -⟩ := q.existsUnique_isMinimalMatching (hq.one_le hγ)
  choose! J hJ using fun Q (hQ : q.IsPerfectMatching Q) =>
    (q.existsUnique_isHeightSet hmin hQ).exists
  obtain ⟨s, hs, he⟩ := h _ hγ d q hq Pmin J hmin hJ
  exact Or.inr ⟨hγ, d, q, Pmin, J, s, hq, hmin, hJ, hs, he⟩

/-- **The cluster monomials are elements of collections** of arcs: those of every seed that
mutations reach, with the arcs of an ideal triangulation and the exponents as multiplicities. -/
theorem bangleElement_clusterMonomial {S₁ : SemifieldSeed P F (Fin n)} (h₁ : S₀.Reachable S₁)
    (m : Fin n → ℕ) : ∃ (T₁ : Fin n → Arc (𝓡∂ 2) M) (μ : CompatibleCollection (𝓡∂ 2) M),
      IsIdealTriangulation (Set.range T₁) ∧
      μ.1 = ∑ i, Finsupp.single (Sum.inl (T₁ i)) (m i) ∧
      bangleElement hS hbd hT hTri R hB μ = ∏ i, S₁.x i ^ m i := by
  classical
  obtain ⟨T₁, hT₁, hx⟩ := curveElement_clusters hS hbd hT hTri R hB h₁
  let μ : CurveClass (𝓡∂ 2) M →₀ ℕ := ∑ i, Finsupp.single (Sum.inl (T₁ i)) (m i)
  have hsupp : ∀ c ∈ μ.support, ∃ i, c = Sum.inl (T₁ i) := fun c hc => by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hc)
    exact ⟨i, Finset.mem_singleton.1 (Finsupp.support_single_subset hi)⟩
  have hμ : (μ.support : Set (CurveClass (𝓡∂ 2) M)).Pairwise CurveClass.Noncrossing := by
    intro c hc c' hc' hne
    obtain ⟨i, rfl⟩ := hsupp c hc
    obtain ⟨j, rfl⟩ := hsupp c' hc'
    exact (noncrossing_inl_iff _ _).2
      (hT₁.1 ⟨i, rfl⟩ ⟨j, rfl⟩ fun e => hne (congrArg Sum.inl e))
  refine ⟨T₁, ⟨μ, hμ⟩, hT₁, rfl, ?_⟩
  unfold bangleElement CompatibleCollection.bangleProd
  rw [← Finsupp.prod_finsetSum_index (fun c => pow_zero _) fun c k l => pow_add _ k l]
  exact Finset.prod_congr rfl fun i _ => by simp [hx]

end Supplements.CurveElementTest

end
