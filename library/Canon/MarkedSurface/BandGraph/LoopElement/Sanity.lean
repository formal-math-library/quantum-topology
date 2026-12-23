/-
Tests of the element of a closed loop.
-/
import Canon.MarkedSurface.BandGraph.LoopElement
import Canon.Lemmas.MarkedSurface.BandGraph.AnnulusBandValue
import Canon.Lemmas.MarkedSurface.BandGraph.LoopElementCases
import Canon.Lemmas.MarkedSurface.BandGraph.LoopElementUnique
import Canon.Lemmas.Cluster.SemifieldSeed.RankOneExample
import Canon.Lemmas.Skein.AnnulusTopCharts
import Canon.Cluster.TropicalSemifield
import Canon.Lemmas.MarkedSurface.BandGraph.CrossingCount
import Canon.Lemmas.MarkedSurface.SnakeGraph.GoodMatchingsSum
import Canon.Lemmas.MarkedSurface.SnakeGraph.Matchings
import Canon.MarkedSurface.BandGraph.Witnesses.AnnulusLoop
import Canon.MarkedSurface.TaggedArc.Witnesses.Folded

/-!
# The loop element of the core of an annulus

For the annulus with one mark on each side, cut by two arcs crossed once each by the core, the
element of the core is `(x₀² + y₁ + y₀ y₁ x₁²) / (s x₀ x₁)` with `s = y₀ y₁ ⊕ y₁ ⊕ 1`: the value
`(x₀² + 1 + x₁²) / (x₀ x₁)` of the Kronecker quiver when all coefficients are one. For principal
coefficients `s = 1`, and the element is `x₀ (1 + ŷ₁ + ŷ₀ ŷ₁) / x₁` with `ŷ` read from the signed
adjacency matrix of the triangles. On any surface with principal coefficients the equation is the
formula without auxiliary sum, and in general the minimal matching and the height sets of a
crossing sequence are unique, so that the element is fixed once the sequence is. A contractible
loop has `-2`, a kink changes the sign, and with coefficients one the loop twice round, which
crosses itself, has the square of the value of the core, less two. On every surface without
punctures, for every seed, a closed loop that follows a closed path has exactly one element, the
same for its reverse and for homotopic loops. In a punctured disc no loop has one.
-/

noncomputable section

namespace MarkedSurface.LoopElementTest

open ClusterAlgebra Cluster AnnulusBand Cluster.Snake Cluster.Farey
open scoped Manifold Classical

/-- The marked points of the annulus lie on its boundary. -/
theorem marked_boundary :
    ∀ p ∈ AnnulusModel.marked, p ∈ (𝓡∂ 2).boundary Surface.CutExamples.Annulus := fun p hp => by
  rcases AnnulusModel.annulusHeight_of_mem_marked hp with h | h
  · obtain ⟨t, rfl⟩ := Surface.CutExamples.exists_eq_annulusPt h
    exact Surface.CutExamples.annulusPt_mem_boundary t
  · obtain ⟨t, rfl⟩ := Surface.CutExamples.exists_eq_annulusTopPt h
    exact Surface.CutExamples.annulusTopPt_mem_boundary t

/-- For any seed, the element of the core is the solution of one linear equation. -/
theorem isLoopElement_core_iff {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] (S₀ : SemifieldSeed P F (Fin 2)) (z : F) :
    (∃ ζ, TestLoops.core.IsParametrisation ζ ∧
        IsLoopElement AnnulusModel.realisation S₀ ζ 0 z) ↔
      SemifieldSeed.coeff (S₀.y 0 * S₀.y 1 + (S₀.y 1 + 1)) * (S₀.x 0 * S₀.x 1) * z =
        S₀.x 0 ^ 2 +
          (SemifieldSeed.coeff (S₀.y 1) + SemifieldSeed.coeff (S₀.y 0 * S₀.y 1) * S₀.x 1 ^ 2) := by
  have hside := TestLoops.sides_realisation
  have key : ∀ (c : CrossingPath AnnulusModel.realisation.triangulation.side 2) (hc : c.IsClosed),
      ∀ {Pmin : Finset c.SnakeEdge}, c.IsMinimalMatching Pmin →
      ∀ {J : Finset c.SnakeEdge → Finset (Fin 2)},
      (∀ Q ∈ c.goodMatchings, c.IsHeightSet Pmin Q (J Q)) →
        (∑ Q ∈ c.goodMatchings, ((∏ j ∈ J Q, S₀.y (c.label j) : P) : WithZero P)) =
            ((S₀.y 0 * S₀.y 1 + (S₀.y 1 + 1) : P) : WithZero P) ∧
          (∑ Q ∈ c.goodMatchings,
            SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (c.label j)) * c.goodWeight hc S₀.x Q) =
            S₀.x 0 ^ 2 +
              (SemifieldSeed.coeff (S₀.y 1) + SemifieldSeed.coeff (S₀.y 0 * S₀.y 1) * S₀.x 1 ^ 2) ∧
          ∏ j, S₀.x (c.label j) = S₀.x 0 * S₀.x 1 := by
    intro c hc Pmin hP J hJ
    refine ⟨?_, ?_, prod_label hside hc S₀.x⟩ <;> simp only [prod_image_label hside hc]
    · rw [sum_values hside hc hP hJ S₀.x
        fun K _ => ((∏ i ∈ K, S₀.y i : P) : WithZero P)]
      simp only [Finset.prod_empty, Finset.prod_singleton, Fin.prod_univ_two, ← WithZero.coe_add]
      rw [add_comm (1 : P), add_comm (S₀.y 1) (S₀.y 0 * S₀.y 1), add_assoc]
    · rw [sum_values hside hc hP hJ S₀.x fun K v => SemifieldSeed.coeff (∏ i ∈ K, S₀.y i) * v]
      simp [Fin.prod_univ_two]
  constructor
  · rintro ⟨ζ, hζ, h⟩
    obtain ⟨d, c, Pmin, J, s, hc, hP, hJ, hs, he⟩ := (hζ.isLoopElement_iff h.1 z).1 h
    obtain rfl : d = 2 :=
      CrossingPath.RunsAround.length_eq ⟨hc.isClosed, ζ, hζ, hc.1⟩ TestLoops.runsAround_corePath
    obtain ⟨h1, h2, h3⟩ := key c hc.isClosed hP hJ
    rw [h1, WithZero.coe_inj] at hs
    rw [hs, h2, h3] at he
    exact he
  · intro he
    obtain ⟨hc, -⟩ := TestLoops.runsAround_corePath
    obtain ⟨Pmin, J, hP, hJ⟩ := exists_heights hside hc
    obtain ⟨h1, h2, h3⟩ := key _ hc hP hJ
    obtain ⟨ζ, hζ, hseq⟩ := TestLoops.isLoopCrossingSequence_corePath
    exact ⟨ζ, hζ, (hζ.isLoopElement_iff marked_boundary z).2 ⟨2, TestLoops.corePath, Pmin, J, _, hseq, hP, hJ,
      h1.symm, by rw [h3, h2]; exact he⟩⟩

/-- The core has exactly one element, which is not zero. -/
theorem existsUnique_core (y : Fin 2 → AnnulusBand.P) :
    (∃! z, ∃ ζ, TestLoops.core.IsParametrisation ζ ∧
        IsLoopElement AnnulusModel.realisation (seed y) ζ 0 z) ∧
      ∀ ζ, TestLoops.core.IsParametrisation ζ →
        ¬ IsLoopElement AnnulusModel.realisation (seed y) ζ 0 0 := by
  have hne : SemifieldSeed.coeff (y 0 * y 1 + (y 1 + 1)) * ((seed y).x 0 * (seed y).x 1) ≠ 0 :=
    mul_ne_zero (((Group.isUnit _).map SemifieldSeed.coeff).ne_zero)
      (mul_ne_zero (x_ne_zero y 0) (x_ne_zero y 1))
  refine ⟨⟨_, (isLoopElement_core_iff (seed y) _).2 (mul_div_cancel₀ _ hne), fun z hz => ?_⟩,
    fun ζ hζ h => ?_⟩
  · exact eq_div_of_mul_eq hne ((mul_comm _ _).trans ((isLoopElement_core_iff (seed y) z).1 hz))
  · have e := (isLoopElement_core_iff (seed y) 0).1 ⟨ζ, hζ, h⟩
    rw [mul_zero] at e
    have k := constant_eq y
      (a := MvPolynomial.X 0 ^ 2 + (MvPolynomial.C (MonoidAlgebra.of ℤ _ (y 1)) +
        MvPolynomial.C (MonoidAlgebra.of ℤ _ (y 0 * y 1)) * MvPolynomial.X 1 ^ 2))
      (b := 0) (by simpa [SemifieldSeed.coeff, seed] using e.symm)
    simp at k

/-- With all coefficients one the element is `(x₀² + 1 + x₁²) / (x₀ x₁)`. -/
theorem isLoopElement_core_one :
    ∃ ζ, TestLoops.core.IsParametrisation ζ ∧ IsLoopElement AnnulusModel.realisation (seed 1) ζ 0
      (((seed 1).x 0 ^ 2 + 1 + (seed 1).x 1 ^ 2) / ((seed 1).x 0 * (seed 1).x 1)) := by
  have hs : (1 : AnnulusBand.P) + (1 + 1) = 1 := by
    funext i
    simp
  rw [isLoopElement_core_iff]
  simp only [seed, Pi.one_apply, mul_one, hs, map_one, one_mul]
  rw [mul_div_cancel₀ _ (mul_ne_zero _ _), add_assoc]
  exacts [x_ne_zero 1 0, x_ne_zero 1 1]

/-- The seed's matrix is that of the triangles. -/
theorem seed_B_eq (y : Fin 2 → AnnulusBand.P) : (seed y).B = AnnulusModel.realisation.matrix := by
  ext i j
  show (!![0, -2; 2, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j = -∑ e ∈ Surface.enclosingEdges AnnulusModel.side (Sum.inl i),
      ∑ e' ∈ Surface.enclosingEdges AnnulusModel.side (Sum.inl j),
        Surface.skewAdjacency AnnulusModel.side e e'
  fin_cases i <;> fin_cases j <;> decide

/-- For principal coefficients the auxiliary sum is one and the element is `x₀ x₁⁻¹ F(ŷ)`, the
monomial `yhat_j = y_j ∏ x_i ^ b_ij` being read from the columns of the matrix of the triangles. -/
theorem isLoopElement_core_principal (z : AnnulusBand.F) :
    (seed gens).B = AnnulusModel.realisation.matrix ∧ gens 0 * gens 1 + (gens 1 + 1) = 1 ∧
      ∀ yhat : Fin 2 → AnnulusBand.F,
        (∀ j, yhat j = SemifieldSeed.coeff (gens j) *
          ∏ i, (seed gens).x i ^ AnnulusModel.realisation.matrix i j) →
        ((∃ ζ, TestLoops.core.IsParametrisation ζ ∧
            IsLoopElement AnnulusModel.realisation (seed gens) ζ 0 z) ↔
          z = (seed gens).x 0 / (seed gens).x 1 * (1 + yhat 1 + yhat 0 * yhat 1)) := by
  have hB : AnnulusModel.realisation.matrix = !![0, -2; 2, 0] := (seed_B_eq gens).symm
  refine ⟨hB.symm, gens_add.1, fun yhat hy => ?_⟩
  rw [isLoopElement_core_iff, hy, hy, hB]
  simp only [show (seed gens).y = gens from rfl, gens_add.1, map_one, one_mul, Fin.prod_univ_two,
    map_mul]
  have h0 := x_ne_zero gens 0
  have h1 := x_ne_zero gens 1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, zpow_neg,
    zpow_ofNat]
  constructor
  · intro e
    field_simp
    linear_combination e
  · rintro rfl
    field_simp
    ring

/-- The loop element lies in the cluster algebra: it is a combination of two exchange products. -/
theorem core_in_terms_of_exchange (y : Fin 2 → AnnulusBand.P) (z : AnnulusBand.F)
    (hz : ∃ ζ, TestLoops.core.IsParametrisation ζ ∧
      IsLoopElement AnnulusModel.realisation (seed y) ζ 0 z) :
    SemifieldSeed.coeff (y 0 * y 1 + (y 1 + 1)) * z =
      SemifieldSeed.coeff ((y 0 + 1) * (y 1 + 1)) *
        ((seed y).exchangeVariable 0 * (seed y).exchangeVariable 1) -
        SemifieldSeed.coeff (y 0) * ((seed y).x 0 * (seed y).x 1) := by
  have h := (isLoopElement_core_iff (seed y) z).1 hz
  have h0 := x_ne_zero y 0
  have h1 := x_ne_zero y 1
  have a0 : (SemifieldSeed.coeff (y 0 + 1) : AnnulusBand.F) ≠ 0 :=
    ((Group.isUnit _).map SemifieldSeed.coeff).ne_zero
  have a1 : (SemifieldSeed.coeff (y 1 + 1) : AnnulusBand.F) ≠ 0 :=
    ((Group.isUnit _).map SemifieldSeed.coeff).ne_zero
  have hB : (seed y).B = !![0, -2; 2, 0] := rfl
  have hy : (seed y).y = y := rfl
  refine mul_right_cancel₀ (mul_ne_zero h0 h1) ?_
  have n0 : (0 : ℤ).toNat = 0 := rfl
  have n2 : (2 : ℤ).toNat = 2 := rfl
  have m2 : (-2 : ℤ).toNat = 0 := rfl
  simp only [SemifieldSeed.exchangeVariable, hB, hy, Fin.prod_univ_two, map_mul, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, neg_zero, neg_neg, n0, n2, m2, pow_zero, one_mul, mul_one] at h ⊢
  field_simp
  linear_combination h

/-- On any surface the choices made on one crossing sequence are forced: whatever the minimal
matching and the height sets, the equation has the same coefficients, so the sequence determines
the element. -/
theorem eq_of_same_sequence {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
    {T : ι → Arc (𝓡∂ 2) M} {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    {R : Realisation o T} (S₀ : SemifieldSeed P F ι) {d : ℕ}
    (c : CrossingPath R.triangulation.side d) (hc : c.IsClosed) {Pmin Pmin' : Finset c.SnakeEdge}
    {J J' : Finset c.SnakeEdge → Finset (Fin d)} {s s' : P} {z z' : F}
    (hP : c.IsMinimalMatching Pmin) (hP' : c.IsMinimalMatching Pmin')
    (hJ : ∀ Q ∈ c.goodMatchings, c.IsHeightSet Pmin Q (J Q))
    (hJ' : ∀ Q ∈ c.goodMatchings, c.IsHeightSet Pmin' Q (J' Q))
    (hs : (s : WithZero P) =
      ∑ Q ∈ c.goodMatchings, ((∏ j ∈ J Q, S₀.y (c.label j) : P) : WithZero P))
    (hs' : (s' : WithZero P) =
      ∑ Q ∈ c.goodMatchings, ((∏ j ∈ J' Q, S₀.y (c.label j) : P) : WithZero P))
    (hz : SemifieldSeed.coeff s * (∏ j, S₀.x (c.label j)) * z =
      ∑ Q ∈ c.goodMatchings,
        SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (c.label j)) * c.goodWeight hc S₀.x Q)
    (hz' : SemifieldSeed.coeff s' * (∏ j, S₀.x (c.label j)) * z' =
      ∑ Q ∈ c.goodMatchings,
        SemifieldSeed.coeff (∏ j ∈ J' Q, S₀.y (c.label j)) * c.goodWeight hc S₀.x Q) :
    z = z' := by
  obtain rfl := (c.existsUnique_isMinimalMatching hc.1).unique hP hP'
  have e : ∀ Q ∈ c.goodMatchings, J Q = J' Q := fun Q hQ =>
    (c.existsUnique_isHeightSet hP (show c.IsPerfectMatching Q by
      simpa [CrossingPath.perfectMatchings] using (Finset.mem_filter.1 hQ).1)).unique
      (hJ Q hQ) (hJ' Q hQ)
  obtain rfl : s = s' := WithZero.coe_inj.1 (hs.trans ((Finset.sum_congr rfl fun Q hQ => by
    rw [e Q hQ]).trans hs'.symm))
  refine mul_left_cancel₀ ?_ (hz.trans ((Finset.sum_congr rfl fun Q hQ => by
    rw [e Q hQ]).trans hz'.symm))
  exact mul_ne_zero (((Group.isUnit _).map SemifieldSeed.coeff).ne_zero)
    (Finset.prod_ne_zero_iff.2 fun j _ => S₀.algebraicIndependent.ne_zero _)

/-- `z` solves the equation of a crossing sequence, read with the minimal matching `Pmin` and the
height sets `J`. -/
def SolvesBy {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} {T : ι → Arc (𝓡∂ 2) M}
    {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    {R : Realisation o T} (S₀ : SemifieldSeed P F ι) {d : ℕ}
    {c : CrossingPath R.triangulation.side d} (hc : c.IsClosed) (Pmin : Finset c.SnakeEdge)
    (J : Finset c.SnakeEdge → Finset (Fin d)) (z : F) : Prop :=
  c.IsMinimalMatching Pmin ∧ (∀ Q ∈ c.goodMatchings, c.IsHeightSet Pmin Q (J Q)) ∧ ∃ s : P,
    (s : WithZero P) = ∑ Q ∈ c.goodMatchings, ((∏ j ∈ J Q, S₀.y (c.label j) : P) : WithZero P) ∧
      SemifieldSeed.coeff s * (∏ j, S₀.x (c.label j)) * z = ∑ Q ∈ c.goodMatchings,
        SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (c.label j)) * c.goodWeight hc S₀.x Q

/-- In short: one crossing sequence gives one element. -/
theorem eq_of_solvesBy {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} {T : ι → Arc (𝓡∂ 2) M}
    {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    {R : Realisation o T} (S₀ : SemifieldSeed P F ι) {d : ℕ}
    {c : CrossingPath R.triangulation.side d} (hc : c.IsClosed) {Pmin Pmin' : Finset c.SnakeEdge}
    {J J' : Finset c.SnakeEdge → Finset (Fin d)} {z z' : F} (h : SolvesBy S₀ hc Pmin J z)
    (h' : SolvesBy S₀ hc Pmin' J' z') : z = z' :=
  have ⟨hP, hJ, _, hs, hz⟩ := h
  have ⟨hP', hJ', _, hs', hz'⟩ := h'
  eq_of_same_sequence S₀ c hc hP hP' hJ hJ' hs hs' hz hz'

/-- For principal coefficients on any surface the defining equation is the formula of the good
matchings without an auxiliary sum: the product of the crossed variables and the element is the
sum of `y(Q) x(Q)`. -/
theorem formula_of_principal {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
    {T : ι → Arc (𝓡∂ 2) M} {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    {R : Realisation o T} (S₀ : SemifieldSeed P F ι) (hy : IsTropicalSemifield S₀.y)
    {ℓ : EssentialLoop (𝓡∂ 2) M} {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})}
    (hζ : ℓ.IsParametrisation ζ) {z : F} (h : IsLoopElement R S₀ ζ 0 z) :
    ∃ (d : ℕ) (c : CrossingPath R.triangulation.side d) (Pmin : Finset c.SnakeEdge)
      (J : Finset c.SnakeEdge → Finset (Fin d)),
      ∃ hc : c.IsLoopCrossingSequence ζ, c.IsMinimalMatching Pmin ∧ (∀ Q ∈ c.goodMatchings, c.IsHeightSet Pmin Q (J Q)) ∧
      (∏ j, S₀.x (c.label j)) * z = ∑ Q ∈ c.goodMatchings,
        SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (c.label j)) * c.goodWeight hc.isClosed S₀.x Q := by
  obtain ⟨d, c, Pmin, J, s, hc, hP, hJ, hs, he⟩ := (hζ.isLoopElement_iff h.1 z).1 h
  refine ⟨d, c, Pmin, J, hc, hP, hJ, ?_⟩
  have hd : 0 < d := hc.isClosed.1
  have hgood : Pmin ∈ c.goodMatchings := by
    refine (CrossingPath.mem_goodMatchings _).2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hP.1⟩, ?_⟩
    rw [hP.eq_zero]
    refine (c.good_iff hc.isClosed hd _).2 ?_
    cases c.closingTurn hd <;> simp
  have hmin : J Pmin = ∅ :=
    (c.existsUnique_isHeightSet hP hP.1).unique (hJ _ hgood)
      ⟨hP, hP.1, fun e => by simp⟩
  obtain ⟨e, hgen, hadd⟩ := hy
  have hnn : ∀ Q, 0 ≤ (e (∏ j ∈ J Q, S₀.y (c.label j))).toAdd := fun Q => by
    rw [map_prod, toAdd_prod]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [hgen, toAdd_ofAdd]
    exact Finsupp.single_nonneg.2 zero_le_one
  have key : ∀ A : Finset (Finset c.SnakeEdge),
      ∑ Q ∈ A, ((∏ j ∈ J Q, S₀.y (c.label j) : P) : WithZero P) = 0 ∨
        ∃ r : P, ∑ Q ∈ A, ((∏ j ∈ J Q, S₀.y (c.label j) : P) : WithZero P) = r ∧
          0 ≤ (e r).toAdd := fun A => by
    induction A using Finset.induction_on with
    | empty => exact Or.inl Finset.sum_empty
    | insert Q A hQ ih =>
      refine Or.inr ?_
      rw [Finset.sum_insert hQ]
      rcases ih with ih | ⟨r, ih, hr⟩
      · exact ⟨_, by rw [ih, add_zero], hnn Q⟩
      · exact ⟨_, by rw [ih, ← WithZero.coe_add], by rw [hadd]; exact le_inf (hnn Q) hr⟩
  have h1 : s = 1 := by
    rw [← Finset.add_sum_erase _ _ hgood, hmin, Finset.prod_empty] at hs
    rcases key (c.goodMatchings.erase Pmin) with hr | ⟨r, hr, hr0⟩
    · rw [hr, add_zero, WithZero.coe_inj] at hs
      exact hs
    · rw [hr, ← WithZero.coe_add, WithZero.coe_inj] at hs
      refine e.injective (Multiplicative.toAdd.injective ?_)
      rw [hs, hadd, map_one, toAdd_one]
      exact inf_eq_left.2 hr0
  rwa [h1, map_one, one_mul] at he

/-- There is a loop on such a surface with that element, for every coefficient tuple. -/
theorem exists_annulus : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (ℓ : EssentialLoop (𝓡∂ 2) M)
    (c : CrossingPath R.triangulation.side 2),
    (⟨_, _, R.triangulation.side⟩ : Σ n m : ℕ, Fin n → Fin 3 → Fin 2 ⊕ Fin m) = ⟨2, 2, sides⟩ ∧
      (∃ ζ, ℓ.IsParametrisation ζ ∧ c.IsLoopCrossingSequence ζ) ∧
      (∀ (ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})), ℓ.IsParametrisation ζ → ∀ (d : ℕ)
        (c' : CrossingPath R.triangulation.side d), c'.IsLoopCrossingSequence ζ → d = 2) ∧
      ∀ (y : Fin 2 → AnnulusBand.P) (z : AnnulusBand.F),
        (∃ ζ, ℓ.IsParametrisation ζ ∧ IsLoopElement R (seed y) ζ 0 z) ↔
          SemifieldSeed.coeff (y 0 * y 1 + (y 1 + 1)) * ((seed y).x 0 * (seed y).x 1) * z =
            (seed y).x 0 ^ 2 + (SemifieldSeed.coeff (y 1) +
              SemifieldSeed.coeff (y 0 * y 1) * (seed y).x 1 ^ 2) :=
  ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, _, _, _, AnnulusModel.realisation, TestLoops.core, TestLoops.corePath,
    TestLoops.sides_realisation, TestLoops.isLoopCrossingSequence_corePath,
    fun ζ hζ _ c hc => CrossingPath.RunsAround.length_eq ⟨hc.isClosed, ζ, hζ, hc.1⟩
      TestLoops.runsAround_corePath,
    fun y z => isLoopElement_core_iff (seed y) z⟩

/-! ### Contractible loops, kinks and a loop that crosses itself -/

/-- The seeds of the annulus tell two from minus two. -/
theorem two_ne_neg_two (y : Fin 2 → AnnulusBand.P) : (2 : AnnulusBand.F) ≠ -2 := fun h => by
  have k := constant_eq y (a := 2) (b := -2) (by simpa using h)
  have k' := congrArg (MonoidAlgebra.lift ℤ ℤ _ (1 : AnnulusBand.P →* ℤ)) k
  simp only [map_neg, map_ofNat] at k'
  norm_num at k'

/-- A contractible loop has the element `-2`; with one kink it has `2`, with two again `-2`. -/
theorem isLoopElement_contractible (y : Fin 2 → AnnulusBand.P)
    (x : {x : Surface.CutExamples.Annulus // x ∉ (↑AnnulusModel.marked : Set Surface.CutExamples.Annulus)})
    (z : AnnulusBand.F) :
    (IsLoopElement AnnulusModel.realisation (seed y) (ContinuousMap.const Circle x) 0 z ↔ z = -2) ∧
      (IsLoopElement AnnulusModel.realisation (seed y) (ContinuousMap.const Circle x) 1 z ↔ z = 2) ∧
      (IsLoopElement AnnulusModel.realisation (seed y) (ContinuousMap.const Circle x) 2 z ↔
        z = -2) := by
  have h : (ContinuousMap.const Circle x).Nullhomotopic := ⟨x, .refl _⟩
  refine ⟨?_, ?_, ?_⟩ <;> rw [isLoopElement_iff_of_nullhomotopic marked_boundary h] <;> simp

/-- A kink of the core changes the sign of its element. -/
theorem isLoopElement_core_kink {ζ} (hζ : TestLoops.core.IsParametrisation ζ)
    (y : Fin 2 → AnnulusBand.P) (z : AnnulusBand.F) :
    (IsLoopElement AnnulusModel.realisation (seed y) ζ 1 z ↔
        IsLoopElement AnnulusModel.realisation (seed y) ζ 0 (-z)) ∧
      (IsLoopElement AnnulusModel.realisation (seed y) ζ 1 z →
        SemifieldSeed.coeff (y 0 * y 1 + (y 1 + 1)) * ((seed y).x 0 * (seed y).x 1) * z =
          -((seed y).x 0 ^ 2 + (SemifieldSeed.coeff (y 1) +
            SemifieldSeed.coeff (y 0 * y 1) * (seed y).x 1 ^ 2))) := by
  refine ⟨isLoopElement_succ_iff 0 z, fun h => ?_⟩
  have e := (isLoopElement_core_iff (seed y) (-z)).1 ⟨ζ, hζ, (isLoopElement_succ_iff 0 z).1 h⟩
  rw [mul_neg] at e
  exact neg_eq_iff_eq_neg.1 e

/-- On such a surface there are a contractible loop and an essential one whose elements obey the
three cases: minus two, the sign of a kink, and exactly one element that is not zero. -/
theorem exists_cases : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 2 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (ℓ : EssentialLoop (𝓡∂ 2) M)
    (ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})) (x : {x : S // x ∉ (↑M : Set S)}),
    ℓ.IsParametrisation ζ ∧ ∀ (y : Fin 2 → AnnulusBand.P) (z : AnnulusBand.F),
      (IsLoopElement R (seed y) (ContinuousMap.const Circle x) 0 z ↔ z = -2) ∧
      (IsLoopElement R (seed y) (ContinuousMap.const Circle x) 1 z ↔ z = 2) ∧
      (IsLoopElement R (seed y) ζ 1 z ↔ IsLoopElement R (seed y) ζ 0 (-z)) ∧
      ¬ IsLoopElement R (seed y) ζ 0 0 ∧ ∃! v, IsLoopElement R (seed y) ζ 0 v := by
  obtain ⟨ζ, hζ, hseq⟩ := TestLoops.isLoopCrossingSequence_corePath
  refine ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, _, _, _,
    AnnulusModel.realisation, TestLoops.core, ζ, TestLoops.turned 0 1, hζ, fun y z =>
      ⟨(isLoopElement_contractible y _ z).1, (isLoopElement_contractible y _ z).2.1,
        (isLoopElement_core_kink hζ y z).1, (existsUnique_core y).2 ζ hζ, ?_⟩⟩
  obtain ⟨Pmin, hP, -⟩ := TestLoops.corePath.existsUnique_isMinimalMatching (by norm_num)
  choose! J hJ using fun Q (hQ : Q ∈ TestLoops.corePath.goodMatchings) =>
    (TestLoops.corePath.existsUnique_isHeightSet hP
      (Finset.mem_filter.1 (Finset.mem_filter.1 hQ).1).2).exists
  have hsum : ∀ A : Finset (Finset TestLoops.corePath.SnakeEdge), A.Nonempty →
      ∃ s : AnnulusBand.P, (s : WithZero AnnulusBand.P) =
        ∑ Q ∈ A, ((∏ j ∈ J Q, (seed y).y (TestLoops.corePath.label j) : AnnulusBand.P) :
          WithZero AnnulusBand.P) := by
    intro A hA
    induction hA using Finset.Nonempty.cons_induction with
    | singleton a => exact ⟨_, (Finset.sum_singleton _ _).symm⟩
    | cons a A ha hA ih =>
      obtain ⟨r, hr⟩ := ih
      exact ⟨_, by rw [Finset.sum_cons, ← hr, ← WithZero.coe_add]⟩
  have hgood : Pmin ∈ TestLoops.corePath.goodMatchings := by
    refine (CrossingPath.mem_goodMatchings _).2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hP.1⟩, ?_⟩
    rw [hP.eq_zero]
    refine (TestLoops.corePath.good_iff hseq.isClosed two_pos _).2 ?_
    cases TestLoops.corePath.closingTurn two_pos <;> simp
  obtain ⟨s, hs⟩ := hsum _ ⟨Pmin, hgood⟩
  refine existsUnique_of_exists_of_unique ⟨_, marked_boundary, Or.inr ⟨2, TestLoops.corePath, Pmin, J, s, hseq, hP,
    hJ, hs, mul_div_cancel₀ _ ?_⟩⟩ fun v w hv hw =>
      (existsUnique_core y).1.unique ⟨ζ, hζ, hv⟩ ⟨ζ, hζ, hw⟩
  exact mul_ne_zero (((Group.isUnit s).map SemifieldSeed.coeff).ne_zero)
    (Finset.prod_ne_zero_iff.2 fun j _ => x_ne_zero y _)

/-- With coefficients one, the loop twice round, which crosses itself, has the element
`(x₀⁴ + 2 x₀² + 1 + 2 x₁² + x₁⁴) / (x₀ x₁)²`, the square of that of the core less two. -/
theorem isLoopElement_twice_one :
    let x := (seed 1).x
    IsLoopElement AnnulusModel.realisation (seed 1) (TestLoops.turned 2) 0
      ((x 0 ^ 4 + 2 * x 0 ^ 2 + 1 + 2 * x 1 ^ 2 + x 1 ^ 4) / (x 0 * x 1) ^ 2) ∧
    (x 0 ^ 4 + 2 * x 0 ^ 2 + 1 + 2 * x 1 ^ 2 + x 1 ^ 4) / (x 0 * x 1) ^ 2 =
      ((x 0 ^ 2 + 1 + x 1 ^ 2) / (x 0 * x 1)) ^ 2 - 2 := by
  have h0 := x_ne_zero 1 0
  have h1 := x_ne_zero 1 1
  refine ⟨⟨marked_boundary, Or.inr ?_⟩, by field_simp; ring⟩
  have hf := TestLoops.followsLoop_twicePath
  obtain ⟨Pmin, hP, -⟩ := TestLoops.twicePath.existsUnique_isMinimalMatching (by norm_num)
  choose! J hJ using fun Q (hQ : Q ∈ TestLoops.twicePath.goodMatchings) =>
    (TestLoops.twicePath.existsUnique_isHeightSet hP
      (Finset.mem_filter.1 (Finset.mem_filter.1 hQ).1).2).exists
  have hd : 0 < 4 := hf.1.1
  have hgood : Pmin ∈ TestLoops.twicePath.goodMatchings := by
    refine (CrossingPath.mem_goodMatchings _).2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hP.1⟩, ?_⟩
    rw [hP.eq_zero]
    refine (TestLoops.twicePath.good_iff hf.1 hd _).2 ?_
    cases TestLoops.twicePath.closingTurn hd <;> simp
  have hone : ∀ A : Finset (Finset TestLoops.twicePath.SnakeEdge), A.Nonempty →
      ∑ _Q ∈ A, ((1 : AnnulusBand.P) : WithZero AnnulusBand.P) = (1 : AnnulusBand.P) := by
    intro A hA
    induction hA using Finset.Nonempty.cons_induction with
    | singleton a => exact Finset.sum_singleton _ _
    | cons a A ha hA ih =>
      rw [Finset.sum_cons, ih, ← WithZero.coe_add]
      refine congrArg _ (funext fun i => ?_)
      simp
  refine ⟨4, TestLoops.twicePath, Pmin, J, 1, ⟨⟨_, .refl _, hf⟩, fun _ _ ⟨_, hη, h⟩ => (hf.length_eq h hη).le⟩, hP, hJ,
    ((Finset.sum_congr rfl fun Q _ => by simp [seed]).trans (hone _ ⟨_, hgood⟩)).symm, ?_⟩
  have key := TestLoops.twicePath.sum_goodMatchings_eq_bandSum (seed 1).x
    (fun _ => (1 : AnnulusBand.F)) hf.1 hd
    (glue := fun d : Fin 2 × Fin 3 => ((![1, 0] : Fin 2 → Fin 2) d.1, 2))
    (fun j => by fin_cases j <;> rfl) hP J hJ
  have hb : TestLoops.twicePath.turnBits ++
      [TestLoops.twicePath.closingTurn (show 0 < 4 by norm_num)] =
      [false, true, false, true] := by decide
  simp only [Finset.prod_const_one, one_mul, hb] at key
  have hsum : ∑ Q ∈ TestLoops.twicePath.goodMatchings,
      SemifieldSeed.coeff (∏ j ∈ J Q, (seed 1).y (TestLoops.twicePath.label j)) *
        TestLoops.twicePath.goodWeight hf.1 (seed 1).x Q =
      (∑ Q ∈ TestLoops.twicePath.goodMatchings,
          TestLoops.twicePath.matchingWeight (seed 1).x Q) /
        Sum.elim (seed 1).x (fun _ => 1) (TestLoops.twicePath.cutLabel hf.1.1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [TestLoops.twicePath.goodWeight_eq_div hf.1 _ hQ (by
      cases TestLoops.twicePath.cutLabel hf.1.1 <;> simp [x_ne_zero])]
    simp [seed]
  rw [hsum, key, pow_zero, one_mul, map_one, one_mul]
  simp only [bandSum, stripState, stripStep, stripNext, CrossingPath.exitDart, TestLoops.twicePath,
    CrossingPath.cutLabel, Fin.prod_univ_four, cond_true, cond_false]
  simp [show AnnulusModel.realisation.triangulation.side = AnnulusModel.side from rfl,
    AnnulusModel.side, Sum.elim]
  field_simp
  ring

/-- In the disc with one puncture, which its one arc cuts into a self-folded triangle, no loop has
an element, not even a contractible one. -/
theorem not_isLoopElement_punctured :
    (∃ p ∈ FoldedModel.marked, p ∉ (𝓡∂ 2).boundary SquareModel.Disc) ∧
      ∀ ζ k (z : SemifieldSeed.RankOneExample.F),
        ¬ IsLoopElement FoldedModel.realisation SemifieldSeed.RankOneExample.seed ζ k z := by
  have hp : SquareModel.point 0 0 (by norm_num) ∉ (𝓡∂ 2).boundary SquareModel.Disc := fun h => by
    rw [SquareModel.mem_boundary_iff] at h
    simp [SquareModel.point] at h
  exact ⟨⟨_, by simp [FoldedModel.marked], hp⟩,
    fun _ _ _ h => hp (h.1 _ (by simp [FoldedModel.marked]))⟩

/-- There are a triangulated surface with a puncture and a contractible loop in it such that no loop
has an element. -/
theorem exists_not_isLoopElement_punctured : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) 1 S)
    (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S) (T : Fin 1 → Arc (𝓡∂ 2) M)
    (R : Realisation o T) (ζ₀ : C(Circle, {x : S // x ∉ (↑M : Set S)})),
    ζ₀.Nullhomotopic ∧ (∃ p ∈ M, p ∉ (𝓡∂ 2).boundary S) ∧
      ∀ ζ k (z : SemifieldSeed.RankOneExample.F),
        ¬ IsLoopElement R SemifieldSeed.RankOneExample.seed ζ k z := by
  have hx : SquareModel.point 1 0 (by norm_num) ∉
      (↑FoldedModel.marked : Set SquareModel.Disc) := by
    norm_num [FoldedModel.marked, SquareModel.west, SquareModel.point, Manifold.ClosedBall.ext_iff]
  exact ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, _, _, _, FoldedModel.realisation,
    ContinuousMap.const Circle ⟨_, hx⟩, ⟨_, .refl _⟩, not_isLoopElement_punctured⟩

/-! ### Independence of the choices -/

/-- On every surface, for every seed, a closed loop, crossing itself or not, has at most one
element, whatever crossing sequence, starting point, minimal matching and height sets are
taken; the reversed loop and homotopic loops have that element as well. -/
theorem unique {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
    {T : ι → Arc (𝓡∂ 2) M} {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] {R : Realisation o T} (S₀ : SemifieldSeed P F ι)
    {ζ ζ' : C(Circle, {x : S // x ∉ (↑M : Set S)})} {k : ℕ} {z z' : F}
    (h : IsLoopElement R S₀ ζ k z) (h' : IsLoopElement R S₀ ζ' k z')
    (hζ : ζ.Homotopic ζ' ∨ ∀ u, ζ' u = ζ u⁻¹) : z = z' := by
  rcases hζ with hom | hrev
  · exact (h.of_homotopic hom).unique h'
  · exact (h.unique_of_reverse (Or.inr hrev) h').symm

/-- On every surface without punctures a closed loop that runs around some closed path of
triangles has exactly one element, with any number of kinks, for any seed. -/
theorem existsUnique_of_followsLoop {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
    {T : ι → Arc (𝓡∂ 2) M} {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] {R : Realisation o T} (S₀ : SemifieldSeed P F ι)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) {d : ℕ} {c : CrossingPath R.triangulation.side d}
    {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})} (hc : c.FollowsLoop ζ) (k : ℕ) :
    ∃! z : F, IsLoopElement R S₀ ζ k z :=
  hc.existsUnique_isLoopElement hbd k

/-- The loop twice round, which crosses itself, has one element for every coefficient tuple. -/
theorem existsUnique_twice (y : Fin 2 → AnnulusBand.P) :
    ∃! z, IsLoopElement AnnulusModel.realisation (seed y) (TestLoops.turned 2) 0 z :=
  TestLoops.followsLoop_twicePath.existsUnique_isLoopElement marked_boundary 0

end MarkedSurface.LoopElementTest

end
