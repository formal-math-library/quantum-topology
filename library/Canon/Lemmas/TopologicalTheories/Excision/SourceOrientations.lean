/-
The orientations of a critical point by the operators with the complex end `∂̄ + ∂̄*`.
-/
import Canon.Lemmas.FurtherProofs.Excision.ChainOrientations
import Canon.Lemmas.FurtherProofs.Excision.RegularSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Official.DolbeaultOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowOrientations

/-!
# The orientations of a critical point

The operator which orients a critical connection on a bifold has as its complex linear end the
complex linear part of the linearised operator.  With the end `∂̄ + ∂̄*` the orientations are the
same.

## Main definition

* `FarTopology.Excision.splitOperator`: the operators between the two.

## Main results

* `FarTopology.Excision.dolbeaultHomotopy_zero`: the operators without the end `∂̄ + ∂̄*`.
* `FarTopology.Excision.TwistedFloerData.existsUnique_equiv_dolbeaultEndOperator`: **the
  orientations.**
* `FarTopology.Excision.TwistedFloerData.exists_matches`: each orientation comes from a framing of
  the operator with the end `∂̄ + ∂̄*`.
-/

open scoped ContDiff Manifold
open Set InstantonWeb
open GaugeAnalysis (isOneForm_sub)
open GaugeAnalysis.TwistedOrientation (pairI_add pairI_smul restrictToCharts_smul)
open Supplements.DeterminantLine (IsInducedBy Line exists_equiv_isInducedBy exists_isInducedBy)
open FurtherProofs.InstantonKnot (IsPathOperator switchTime)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.Excision

section Operators

/-- The operators of a homotopy between two sums. -/
private theorem smul_add_smul_homotopy {V : Type*} [AddCommGroup V] [Module ℝ V] {f : V → V}
    (h1 : ∀ x y, f (x + y) = f x + f y) (h2 : ∀ (c : ℝ) x, f (c • x) = c • f x) (r : ℝ)
    (x y z w : V) : (1 - r) • f (x + ((1 - 0 / 2 : ℝ) • y - (0 / 2 : ℝ) • z)) +
      r • ((1 - 0 : ℝ) • f (x + ((1 - 1 / 2 : ℝ) • y - (1 / 2 : ℝ) • z)) + (0 : ℝ) • w) =
        f (x + ((1 - r / 2) • y - (r / 2) • z)) := by
  have h3 (x y : V) : f (x - y) = f x - f y := by
    rw [sub_eq_add_neg, h1, ← neg_one_smul ℝ y, h2]
    module
  simp only [h1, h2, h3]
  module

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K w : Set Y} {A : BifoldAtlas 3 I Y K}
  {g : BifoldMetric A} (ξ : OrbifoldField g) (π : Perturbation A univ w) {P : BifoldBundle A}
  (L : SpinLift P (univ \ (K ∪ w)))

/-- Without the end `∂̄ + ∂̄*` the operators are those of `FarTopology.Excision.pathOperator`. -/
theorem dolbeaultHomotopy_zero (B : ℝ → FrameOneForm A) (s : ℝ → ℝ) :
    dolbeaultHomotopy ξ π L B s (fun _ => 0) = pathOperator ξ π L B s :=
  funext fun u => funext fun t => smul_add_smul_homotopy (V := FramePair A) (f := restrictToCharts)
    restrictToCharts_add restrictToCharts_smul (s t) (timeDerivative u t)
    (extendedHessian g π L (B t) (u t)) (ξ.pairI (extendedHessian g π L (B t) (ξ.pairI (u t)))) _

/-- The operators `(1 - s) D + s ((1 - χ) C + χ (∂̄_α + ∂̄_α*))` of a connection `α` with two
switches: `χ` falls from `1` to `0` between the times `-p - 1` and `-p`, and `s` between `-q - 1`
and `-q`.  Here `D` is the linearised operator and `C` its complex linear part. -/
def splitOperator (α : FrameOneForm A) (p q : EReal) : PairPaths A → PairPaths A :=
  dolbeaultHomotopy ξ π L (fun _ => α) (fun t => switchTime (t + q)) fun t => switchTime (t + p)

variable (α : FrameOneForm A)

/-- Without the first switch the operator is `FarTopology.Excision.endOperator`. -/
theorem splitOperator_top : splitOperator ξ π L α ⊤ 0 = endOperator ξ π L α := by
  have h : (fun t : ℝ => switchTime (t + ⊤)) = fun _ => 0 :=
    funext fun t => congrArg switchTime (EReal.coe_add_top t)
  rw [splitOperator, h, dolbeaultHomotopy_zero]
  exact congrArg (pathOperator ξ π L _) (funext fun t => congrArg switchTime (add_zero (t : EReal)))

/-- Without the second switch the operator is complex linear. -/
theorem splitOperator_bot : splitOperator ξ π L α 0 ⊥ = dolbeaultSwitch ξ π L α :=
  congrArg₂ (dolbeaultHomotopy ξ π L _)
    (funext fun t => congrArg switchTime (EReal.add_bot (t : EReal)))
    (funext fun t => congrArg switchTime (add_zero (t : EReal)))

theorem splitOperator_coe (p : ℝ) : splitOperator ξ π L α p (0 : ℝ) =
    dolbeaultHomotopy ξ π L (fun _ => α) (fun t => Real.smoothTransition (-t))
      fun t => Real.smoothTransition (-(t + p)) :=
  congrArg (dolbeaultHomotopy ξ π L _ · _)
    (funext fun t => congrArg switchTime (add_zero (t : EReal)))

/-- If the first switch is late the operator is `FarTopology.Excision.dolbeaultEndOperator`. -/
theorem splitOperator_neg_one :
    splitOperator ξ π L α (-1 : ℝ) (0 : ℝ) = dolbeaultEndOperator ξ π L α := by
  refine (splitOperator_coe ξ π L α (-1)).trans (funext fun u => funext fun t => ?_)
  have h {V : Type _} [AddCommGroup V] [Module ℝ V] (x y z : V) :
      x + (0 : ℝ) • y = x + (0 : ℝ) • z := by
    simp
  simp only [dolbeaultEndOperator, dolbeaultHomotopy]
  rcases le_total t 0 with ht | ht
  · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ -(t + -1) by linarith)]
  · rw [Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht)]
    exact h (V := FramePair A) _ _ _

end Operators

/-- The terms of the operators. -/
private theorem splitTerm_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {J H C H₀ : Module.End ℝ V}
    {r s : ℝ} : r • ((1 - s) • (complexHomotopy J H 1 - H₀) + s • (C - H₀)) +
      (1 - r) • (complexHomotopy J H 0 - H₀) =
        (1 - r) • H + r • ((1 - s) • complexHomotopy J H 1 + s • C) + -H₀ := by
  have h : complexHomotopy J H 0 = H := by simp [complexHomotopy]
  rw [h]
  module

section Slice

variable {N : BifoldSlice} (ξ : OrbifoldField N.metric) {w : Set N.Space}
  {π : Perturbation N.atlas univ w} {L : SpinLift N.bundle (univ \ (N.singular ∪ w))}
  {S : SliceTerm N.quaternions}
  (hS : IsTermOf N.metric N.isOriented N.convex_domain π L N.isConnection S)
  {α : FrameOneForm N.atlas} (hα : N.bundle.IsConnection α)
  (hc : S.IsCritical (BifoldSlice.read α))

include hS

/-- **The operators with two switches** on slow paths of smooth pairs. -/
theorem isPathOperator_splitOperator (p q : EReal) :
    IsPathOperator (-N.quaternions.hessian N.quaternions.isConnection_zero.1)
      (fun t => (BifoldSlice.isSmooth_unitForm ξ S).splitTerm ⟨BifoldSlice.read α, hc⟩
        (BifoldSlice.dolbeaultHessian ξ S hα) (t + p) (t + q))
      (BifoldSlice.slowOperators ξ hS).path (splitOperator ξ π L α p q) := by
  have h := BifoldSlice.isPathOperator_dolbeaultHomotopy ξ hS (fun _ => hα)
    (fun t => switchTime (t + q)) (fun t => switchTime (t + p))
    (-N.quaternions.hessian N.quaternions.isConnection_zero.1)
  simp only [← splitTerm_eq] at h
  exact h

include hα hc

private theorem isLinearMap_splitOperator (p q : EReal) :
    IsLinearMap ℝ fun u : orientingSubmodule N.bundle => splitOperator ξ π L α p q u :=
  (BifoldSlice.slowOperators ξ hS).isLinearMap_of_splitTerm ⟨_, hc⟩
    ((BifoldSlice.isSmooth_unitForm ξ S).isBoundedTerm_dolbeaultHessian _).1
      (isPathOperator_splitOperator ξ hS hα hc) p q

private theorem exists_isFraming_splitOperator (p q : EReal) :
    ∃ f : Border (PairPaths N.atlas) (PairPaths N.atlas), f.IsFraming (splitOperator ξ π L α p q)
      (orientingSections N.bundle) (orientingSections N.bundle) (pointEvaluations N.atlas) := by
  have h1 := (BifoldSlice.isSmooth_unitForm ξ S).isBoundedTerm_dolbeaultHessian
    (isSmooth_toForm N.metric N.isOriented N.convex_domain N.isConnection
      (isOneForm_sub hα N.isConnection))
  obtain ⟨k, K, h, -⟩ := (BifoldSlice.slowOperators ξ hS).exists_isFamily_splitTerm ⟨_, hc⟩ h1.1
    h1.2.choose_spec.2 (isPathOperator_splitOperator ξ hS hα hc)
  exact h.exists_isFraming p q

private theorem existsUnique_equiv_splitOperator (hr : S.IsRegular)
    {D₁ D₂ D₀ : PairPaths N.atlas → PairPaths N.atlas} (h₁ : splitOperator ξ π L α ⊤ 0 = D₁)
    (h₂ : splitOperator ξ π L α (-1 : ℝ) (0 : ℝ) = D₂) (h₀ : splitOperator ξ π L α 0 ⊥ = D₀)
    (L₁ : IsLinearMap ℝ fun u : orientingSubmodule N.bundle => D₁ u)
    (L₂ : IsLinearMap ℝ fun u : orientingSubmodule N.bundle => D₂ u)
    (h0 : (fun _ => 0) ∈ pointEvaluations N.atlas) :
    ∃! e : Module.Ray ℝ (Line L₁ (orientingSubmodule N.bundle)) ≃
        Module.Ray ℝ (Line L₂ (orientingSubmodule N.bundle)), ∀ {b f o},
      b.IsFraming D₁ (orientingSections N.bundle) (orientingSections N.bundle)
        (pointEvaluations N.atlas) → f.IsFraming D₂ (orientingSections N.bundle)
          (orientingSections N.bundle) (pointEvaluations N.atlas) → IsInducedBy b o →
            (IsInducedBy f (e o) ↔ ∃ c : Border (PairPaths N.atlas) (PairPaths N.atlas),
              c.IsComplexFraming D₀ (fun u t => ξ.pairI (u t)) (fun u t => ξ.pairI (u t))
                (orientingSections N.bundle) (orientingSections N.bundle)
                (pointEvaluations N.atlas) ∧
              SplitsWithSign (splitOperator ξ π L α) translate (orientingSections N.bundle)
                (pointEvaluations N.atlas) (-1) f c b 1) := by
  have : Nonempty (N.datum S).Slice := inferInstanceAs (Nonempty N.Space)
  have h1 := (BifoldSlice.isSmooth_unitForm ξ S).isBoundedTerm_dolbeaultHessian
    (isSmooth_toForm N.metric N.isOriented N.convex_domain N.isConnection
      (isOneForm_sub hα N.isConnection))
  subst h₁
  subst h₂
  subst h₀
  exact (BifoldSlice.slowOperators ξ hS).existsUnique_equiv_ray hr ⟨_, hc⟩ h1.1
    h1.2.choose_spec.2 ((BifoldSlice.isSmooth_unitForm ξ S).dolbeaultHessian_comm _)
    (isPathOperator_splitOperator ξ hS hα hc) L₁ L₂ h0
    ⟨fun _ _ => funext fun _ => pairI_add .., fun _ _ => funext fun _ => pairI_smul ..⟩

end Slice

private theorem existsUnique_equiv_of_isGood {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [Nonempty M] {K w : Set M} {A : BifoldAtlas 3 (𝓡 3) M K} {g : BifoldMetric A}
    (ξ : OrbifoldField g) {π : Perturbation A univ w} (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) {k : ℤ} (hg : IsGoodUpTo g π k)
    {c : MarkedConnection A univ w} (hc : c.form ∈ criticalForms g π c.spin)
    (L₁ : IsLinearMap ℝ fun u : orientingSubmodule c.bundle => endOperator ξ π c.spin c.form u)
    (L₂ : IsLinearMap ℝ fun u : orientingSubmodule c.bundle =>
      dolbeaultEndOperator ξ π c.spin c.form u)
    (h0 : (fun _ => 0) ∈ pointEvaluations A) :
    ∃! e : Module.Ray ℝ (Line L₁ (orientingSubmodule c.bundle)) ≃
        Module.Ray ℝ (Line L₂ (orientingSubmodule c.bundle)), ∀ {b f o},
      b.IsFraming (endOperator ξ π c.spin c.form) (orientingSections c.bundle)
        (orientingSections c.bundle) (pointEvaluations A) →
      f.IsFraming (dolbeaultEndOperator ξ π c.spin c.form) (orientingSections c.bundle)
        (orientingSections c.bundle) (pointEvaluations A) →
      IsInducedBy b o → (IsInducedBy f (e o) ↔ ∃ c' : Border (PairPaths A) (PairPaths A),
        c'.IsComplexFraming (dolbeaultSwitch ξ π c.spin c.form) (fun u t => ξ.pairI (u t))
          (fun u t => ξ.pairI (u t)) (orientingSections c.bundle) (orientingSections c.bundle)
          (pointEvaluations A) ∧
        SplitsWithSign (splitOperator ξ π c.spin c.form) translate (orientingSections c.bundle)
          (pointEvaluations A) (-1) f c' b 1) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have h := exists_isSmoothTerm (markedSlice g ho hA c).metric ho hA π c.spin c.isConnection
  have hr : h.choose.IsRegular := isRegular (c := c) h.choose_spec.2 hg
  exact existsUnique_equiv_splitOperator (N := markedSlice g ho hA c) ξ h.choose_spec.2
    c.isConnection ((isCritical_toForm_iff _ _ _ _ h.choose_spec.2 c.isConnection).2 hc) hr
    (splitOperator_top _ _ _ _) (splitOperator_neg_one _ _ _ _) (splitOperator_bot _ _ _ _) L₁ L₂ h0

namespace TwistedFloerData

variable {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)} {a : TwistedFloerData X φ}

/-- The operator with the end `∂̄ + ∂̄*` is linear on the orienting sections. -/
theorem isLinearMap_dolbeaultEndOperator [Nonempty X.Y] (c : a.CriticalPoint) :
    IsLinearMap ℝ fun u : orientingSubmodule c.1.bundle =>
      dolbeaultEndOperator a.field a.perturbation c.1.spin c.1.form u := by
  let N := a.bundleSlice a.isConvex c.1
  obtain ⟨S, -, hS⟩ := exists_isSmoothTerm N.metric N.isOriented N.convex_domain a.perturbation
    c.1.spin N.isConnection
  rw [← splitOperator_neg_one]
  exact isLinearMap_splitOperator (N := N) a.field hS c.1.isConnection
    ((isCritical_toForm_iff _ _ _ _ hS c.1.isConnection).2 c.2) _ _

/-- The operator with the end `∂̄ + ∂̄*` has framings. -/
private theorem exists_isFraming_dolbeaultEndOperator [Nonempty X.Y] (c : a.CriticalPoint) :
    ∃ f : Border (PairPaths a.atlas) (PairPaths a.atlas), f.IsFraming
      (dolbeaultEndOperator a.field a.perturbation c.1.spin c.1.form)
      (orientingSections c.1.bundle) (orientingSections c.1.bundle) (pointEvaluations a.atlas) := by
  let N := a.bundleSlice a.isConvex c.1
  obtain ⟨S, -, hS⟩ := exists_isSmoothTerm N.metric N.isOriented N.convex_domain a.perturbation
    c.1.spin N.isConnection
  rw [← splitOperator_neg_one]
  exact exists_isFraming_splitOperator (N := N) a.field hS c.1.isConnection
    ((isCritical_toForm_iff _ _ _ _ hS c.1.isConnection).2 c.2) _ _

/-- Framings match if transport of the first switch to early times relates them. -/
theorem matches_iff {p : a.OrientedPoint}
    {f : Border (PairPaths a.atlas) (PairPaths a.atlas)} (hf : f.IsFraming
      (dolbeaultEndOperator a.field a.perturbation p.connection.spin p.connection.form)
      (orientingSections p.connection.bundle) (orientingSections p.connection.bundle)
      (pointEvaluations a.atlas)) :
    Matches f p ↔ ∃ c : Border (PairPaths a.atlas) (PairPaths a.atlas), c.IsComplexFraming
        (dolbeaultSwitch a.field a.perturbation p.connection.spin p.connection.form)
        (fun u t => a.field.pairI (u t)) (fun u t => a.field.pairI (u t))
        (orientingSections p.connection.bundle) (orientingSections p.connection.bundle)
        (pointEvaluations a.atlas) ∧
      SplitsWithSign (splitOperator a.field a.perturbation p.connection.spin p.connection.form)
        translate (orientingSections p.connection.bundle) (pointEvaluations a.atlas) (-1) f c
        p.framing 1 := by
  have h (T r t : ℝ) : -(t + (-1 + r * (T - -1))) = 1 - t - r * (T + 1) := by ring
  simp only [Matches, SplitsWithSign, splitOperator_coe, h, hf, true_and]

/-- **The orientations of a critical point are those of the source**, whose operator has the end
`∂̄ + ∂̄*`.  There is exactly one bijection between the orientations of the determinant lines of the
two operators that relates framings which match. -/
theorem existsUnique_equiv_dolbeaultEndOperator [Nonempty X.Y] (c : a.CriticalPoint) :
    ∃! e : Module.Ray ℝ (Line (isLinearMap_endOperator c) (orientingSubmodule c.1.bundle)) ≃
        Module.Ray ℝ (Line (isLinearMap_dolbeaultEndOperator c) (orientingSubmodule c.1.bundle)),
      ∀ (p : a.OrientedPoint) f o, p.point = c → f.IsFraming
        (dolbeaultEndOperator a.field a.perturbation c.1.spin c.1.form)
        (orientingSections c.1.bundle) (orientingSections c.1.bundle) (pointEvaluations a.atlas) →
        IsInducedBy p.framing o → (IsInducedBy f (e o) ↔ Matches f p) := by
  have h := existsUnique_equiv_of_isGood a.field a.bifold.isOriented a.isConvex a.isGood c.2
    (isLinearMap_endOperator c) (isLinearMap_dolbeaultEndOperator c) zero_mem_pointEvaluations
  refine (existsUnique_congr fun e => ⟨fun h p f o hp hf ho => ?_, fun h b f o hb hf ho => ?_⟩).1 h
  · subst hp
    exact (h p.isFraming hf ho).trans (matches_iff hf).symm
  · exact (h ⟨c, b, hb⟩ f o rfl hf ho).trans (matches_iff (p := ⟨c, b, hb⟩) hf)

/-- **Each orientation of a critical point** comes from a framing of the operator with the end
`∂̄ + ∂̄*`. -/
theorem exists_matches [Nonempty X.Y] (p : a.OrientedPoint) :
    ∃ f : Border (PairPaths a.atlas) (PairPaths a.atlas), Matches f p := by
  obtain ⟨e, he, -⟩ := existsUnique_equiv_dolbeaultEndOperator p.point
  obtain ⟨o, ho⟩ := exists_isInducedBy (hD := isLinearMap_endOperator p.point)
    (T0 := orientingSubmodule p.connection.bundle) (f := p.framing)
      ⟨p.isFraming.1, fun _ => trivial, p.isFraming.2.2⟩
  obtain ⟨f₀, hf₀⟩ := exists_isFraming_dolbeaultEndOperator p.point
  obtain ⟨E, hE⟩ := exists_equiv_isInducedBy (isLinearMap_dolbeaultEndOperator p.point)
    (orientingSubmodule p.connection.bundle)
      (fun _ hq => GaugeAnalysis.TwistedOrientation.neg_mem_pointEvaluations hq)
        zero_mem_pointEvaluations hf₀
  obtain ⟨f, hf⟩ := (E.surjective.comp Quot.mk_surjective) (e o)
  exact ⟨f, (he p f o rfl f.2 ho).1 ((hE f _).2 hf)⟩

end TwistedFloerData

end FarTopology.Excision
