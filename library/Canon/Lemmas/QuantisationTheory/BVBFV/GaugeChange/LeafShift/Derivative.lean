/-
The derivative of the state along a change of representatives.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.SmoothPairForm
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.EdgeDerivative
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.FormOfDegree
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.Substitution
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.Velocity
import Canon.Lemmas.QuantisationTheory.BVBFV.StateNaturality.Substitution
import Canon.Lemmas.QuantisationTheory.BVBFV.StateScaling

/-!
# The state along a change of representatives

Along representatives `χ + s · dβ` and the propagator `η - s · μ`, `μ` the products of the `β` with
the dual representatives, the coefficients of the state have at `s = 0` a derivative that is a
value of the master operator.

## Main definitions

* `QuantisationTheory.BVBFV.leafMove`: the change of coordinates at parameter `s`.

## Main results

* `QuantisationTheory.BVBFV.hasDerivAt_state_leafShift`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
  (target : T → W.Res)
  (htarget : ∀ t, cond (inA t) (n + 1 - W.deg (target t)) (W.deg (target t)) = p t + 1)
  {ι : Type}

open Classical in
/-- A coordinate of `W` goes to itself plus `s` times those of the `dβ t` aimed at it. -/
def leafMove (s : ℝ) :
    GradedMap (W.gaugeData.variables ι) ((withTests W inA hp β).variables ι) 0 where
  components
    | Sum.inl (b, j, r) =>
        ⟨Sum.inl (b, j, Sum.inl r), show ℝ →ₗ[ℝ] ℝ from LinearMap.id⟩ ::
          ((Finset.univ.filter fun t => target t = r ∧ b = !inA t).toList).map fun t =>
            ⟨Sum.inl (b, j, Sum.inr (t, true)), show ℝ →ₗ[ℝ] ℝ from s • LinearMap.id⟩
    | Sum.inr c =>
        [⟨Sum.inr c, show sideForms n P.N (bif c.1 then P.aPart else P.aPartᶜ) c.2.2 →ₗ[ℝ]
          sideForms n P.N (bif c.1 then P.aPart else P.aPartᶜ) c.2.2 from LinearMap.id⟩]
  degree_eq := by
    rintro (⟨b, j, r⟩ | c) e he
    · rcases List.mem_cons.1 he with rfl | he
      · exact (add_zero _).symm
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
        obtain ⟨rfl, rfl⟩ := (Finset.mem_filter.1 (Finset.mem_toList.1 ht)).2
        have := htarget t
        have := hp t
        have := W.deg_le (target t)
        show (if (!inA t) = true then 1 - (probeDegree n p inA (t, true) : ℤ)
            else (probeDegree n p inA (t, true) : ℤ) - 2) =
          (if (!inA t) = true then 1 - (W.deg (target t) : ℤ) else (W.deg (target t) : ℤ) - 2) + 0
        cases hb : inA t <;> simp [probeDegree, hb] at * <;> omega
    · obtain rfl := List.mem_singleton.1 he
      exact (add_zero _).symm

open Classical in
/-- Its images are the coordinate and the scaled images under the field of the velocity. -/
theorem apply_leafMove (s : ℝ) (x : (W.gaugeData.variables ι).Point) :
    (leafMove W (β := β) (hp := hp) target htarget s).apply x =
      includeResidual W inA hp β x ::
        ((composeField (primitiveField W (β := β) (hp := hp) target htarget ι)
          (testsDifferential W inA hp β ι)).apply (includeResidual W inA hp β x)).map
          fun y => (⟨y.1, s • y.2⟩ : ((withTests W inA hp β).variables ι).Point) := by
  rcases x with ⟨⟨b, j, r⟩ | c, v⟩
  · refine Eq.trans ?_ (congrArg (fun ys => _ :: List.map _ ys)
      (apply_composeField_primitiveField W target htarget b j r v)).symm
    simp only [GradedMap.apply, leafMove, List.map_cons, List.map_map]
    rfl
  · refine Eq.trans ?_ (congrArg (fun ys => _ :: List.map _ ys) (apply_composeField ..)).symm
    rfl

variable {s : ℝ} {η : P.PairForm n}
  {chi' : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ}
  {chiDual' : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ}

variable (inA hp β) in
/-- The moved representatives beside those with test coordinates. -/
def movedData (η : P.PairForm n)
    (chi' : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ)
    (chiDual' : ∀ r,
      (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ) :
    GaugeData n P.M P.N where
  incl := P.incl
  aPart := P.aPart
  Res := W.Res ⊕ (withTests W inA hp β).Res
  deg
    | Sum.inl r => W.deg r
    | Sum.inr r => (withTests W inA hp β).deg r
  chi
    | Sum.inl r => chi' r
    | Sum.inr r => (withTests W inA hp β).chi r
  chiDual
    | Sum.inl r => chiDual' r
    | Sum.inr r => (withTests W inA hp β).chiDual r
  eta := η

/-- The moved coordinates. -/
def movedPoint : ((W.gaugeData.withForms η chi' chiDual').variables ι).Point →
    ((movedData W inA hp β η chi' chiDual').variables ι).Point
  | ⟨Sum.inl (b, i, r), v⟩ => ⟨Sum.inl (b, i, Sum.inl r), v⟩
  | ⟨Sum.inr a, α⟩ => ⟨Sum.inr a, α⟩

/-- The coordinates with tests. -/
def testPoint : (((withTests W inA hp β).withForms η (withTests W inA hp β).chi
      (withTests W inA hp β).chiDual).variables ι).Point →
    ((movedData W inA hp β η chi' chiDual').variables ι).Point
  | ⟨Sum.inl (b, i, r), v⟩ => ⟨Sum.inl (b, i, Sum.inr r), v⟩
  | ⟨Sum.inr a, α⟩ => ⟨Sum.inr a, α⟩

/-- The moved coordinates keep their forms. -/
theorem preservesForms_movedPoint :
    PreservesForms (ι := ι) (movedPoint W (inA := inA) (hp := hp) (β := β) (η := η)
      (chi' := chi') (chiDual' := chiDual')) where
  incl := rfl
  eta := rfl
  block := fun ⟨i, _⟩ => by rcases i with ⟨_, _, _⟩ | _ <;> rfl
  degree := fun ⟨i, _⟩ => by rcases i with ⟨_, _, _⟩ | _ <;> rfl
  leaf := fun ⟨i, _⟩ b' i' => by
    rcases i with ⟨b, i, r⟩ | a
    · constructor <;> rintro ⟨r', h⟩ <;> cases h <;> exact ⟨_, rfl⟩
    · simp [movedPoint]
  residual := fun ⟨i, v⟩ x => by
    rcases i with ⟨_ | _, _, _⟩ | _ <;> rfl
  boundary := fun ⟨i, v⟩ y => by
    rcases i with ⟨_ | _, _, _⟩ | _ <;> rfl

/-- The coordinates with tests keep their forms. -/
theorem preservesForms_testPoint :
    PreservesForms (ι := ι) (testPoint W (inA := inA) (hp := hp) (β := β) (η := η)
      (chi' := chi') (chiDual' := chiDual')) where
  incl := rfl
  eta := rfl
  block := fun ⟨i, _⟩ => by rcases i with ⟨_, _, _⟩ | _ <;> rfl
  degree := fun ⟨i, _⟩ => by rcases i with ⟨_, _, _⟩ | _ <;> rfl
  leaf := fun ⟨i, _⟩ b' i' => by
    rcases i with ⟨b, i, r⟩ | a
    · constructor <;> rintro ⟨r', h⟩ <;> cases h <;> exact ⟨_, rfl⟩
    · simp [testPoint]
  residual := fun ⟨i, v⟩ x => by
    rcases i with ⟨_ | _, _, _⟩ | _ <;> rfl
  boundary := fun ⟨i, v⟩ y => by
    rcases i with ⟨_ | _, _, _⟩ | _ <;> rfl

include htarget in
open Classical in
/-- **The state of moved representatives is that with test coordinates after the change.** -/
theorem comap_leafMove_feynmanState {V : Interaction n P.M ι}
    (hchi : ∀ r x (w : Fin (W.deg r) → EuclideanSpace ℝ (Fin (n + 1))),
      chi' r x w = (W.chi r).1 x w + s * ∑ t ∈ Finset.univ.filter
        (fun t => target t = r ∧ true = !inA t),
          wedgeValue [⟨_, (withTests W inA hp β).chi (Sum.inr (t, true)) x⟩] w)
    (hchiDual : ∀ r x (w : Fin (n + 1 - W.deg r) → EuclideanSpace ℝ (Fin (n + 1))),
      chiDual' r x w = (W.chiDual r).1 x w + s * ∑ t ∈ Finset.univ.filter
        (fun t => target t = r ∧ false = !inA t),
          wedgeValue [⟨_, (withTests W inA hp β).chiDual (Sum.inr (t, true)) x⟩] w)
    (hconv : FeynmanStateConverges V ((withTests W inA hp β).withForms η
      (withTests W inA hp β).chi (withTests W inA hp β).chiDual) P.orientation
      P.boundaryOrientation) :
    comap (leafMove W (β := β) (hp := hp) target htarget s)
        (feynmanState V ((withTests W inA hp β).withForms η (withTests W inA hp β).chi
          (withTests W inA hp β).chiDual) P.orientation P.boundaryOrientation) =
      feynmanState V (W.gaugeData.withForms η chi' chiDual') P.orientation
        P.boundaryOrientation := by
  let G := W.gaugeData.withForms η chi' chiDual'
  let G' := (withTests W inA hp β).withForms η (withTests W inA hp β).chi
    (withTests W inA hp β).chiDual
  refine (comap_feynmanState_of_formSums (G := G) (G'' := G') (preservesForms_movedPoint W)
    (preservesForms_testPoint W) (leafMove W (β := β) (hp := hp) target htarget s) ?_ hconv).2
  rintro ⟨⟨b, j, r⟩ | c, v⟩
  swap
  · exact Or.inl ⟨⟨Sum.inr c, v⟩, rfl, rfl⟩
  let Φ := movedData W inA hp β η chi' chiDual'
  let e₁ : (G.variables ι).Point → (Φ.variables ι).Point := movedPoint W
  let e₂ : (G'.variables ι).Point → (Φ.variables ι).Point := testPoint W
  set ys := (leafMove W (β := β) (hp := hp) target htarget s).apply
    (⟨Sum.inl (b, j, r), v⟩ : (G.variables ι).Point) with hys
  have hkind : ∀ y ∈ ys, IsSameKind (G := Φ)
      (e₂ y) (e₁ (⟨Sum.inl (b, j, r), v⟩ : (G.variables ι).Point)) := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨rfl, rfl, by cases b <;> rfl, fun _ _ =>
        ⟨fun ⟨_, h⟩ => by cases h; exact ⟨_, rfl⟩, fun ⟨_, h⟩ => by cases h; exact ⟨_, rfl⟩⟩⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
      have hdeg : W.deg r = probeDegree n p inA (t, true) := by
        obtain ⟨rfl, -⟩ := (Finset.mem_filter.1 (Finset.mem_toList.1 ht)).2
        have := htarget t
        have := hp t
        have := W.deg_le (target t)
        cases hb : inA t <;> simp [probeDegree, hb] at * <;> omega
      refine ⟨rfl, ?_, ?_, fun _ _ =>
        ⟨fun ⟨_, h⟩ => by cases h; exact ⟨_, rfl⟩, fun ⟨_, h⟩ => by cases h; exact ⟨_, rfl⟩⟩⟩
      · show (if b then 1 - (probeDegree n p inA (t, true) : ℤ)
            else (probeDegree n p inA (t, true) : ℤ) - 2) =
          if b then 1 - (W.deg r : ℤ) else (W.deg r : ℤ) - 2
        rw [hdeg]
      · cases b
        · exact (congrArg (n + 1 - ·) hdeg).symm
        · exact hdeg.symm
  refine Or.inr ⟨rfl, hkind, fun x => ?_⟩
  have hform : ∀ i : Fin ys.length, ∃ A : EuclideanSpace ℝ (Fin (n + 1))
      [⋀^Fin (variableFormDegree Φ (e₁ (⟨Sum.inl (b, j, r), v⟩ : (G.variables ι).Point)).1)]→L[ℝ] ℝ,
      residualForm (G := Φ) (l := [e₂ (ys.get i)]) 0 x =
        ⟨_, A⟩ ∧ ∀ w, A w = wedgeValue [residualForm (G := Φ)
          (l := [e₂ (ys.get i)]) 0 x] w := fun i => by
    have hk := hkind _ (List.get_mem ys i)
    exact exists_homForm_eq _ ((residualForm_degree (G := Φ) (l := [e₂ (ys.get i)]) (a := 0)
      hk.block x).trans hk.formDegree)
  choose A hA hAw using hform
  obtain ⟨B, hB, hBw⟩ := exists_homForm_eq (residualForm
    (G := Φ) (l := [e₁ (⟨Sum.inl (b, j, r), v⟩ : (G.variables ι).Point)]) 0 x)
    (residualForm_degree (G := Φ) (l := [e₁ (⟨Sum.inl (b, j, r), v⟩ : (G.variables ι).Point)])
      (a := 0) rfl x)
  refine ⟨_, A, hB.trans (congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun w => ?_)), hA⟩
  refine Eq.trans ?_ (ContinuousAlternatingMap.sum_apply ..).symm
  refine (hBw w).trans (Eq.trans ?_ (Finset.sum_congr rfl fun i _ => (hAw i w).symm))
  rw [← List.sum_ofFn]
  refine Eq.trans ?_ (congrArg List.sum ((congrArg (List.map fun y =>
    wedgeValue [residualForm (G := Φ) (l := [e₂ y]) 0 x] w) (List.ofFn_get ys)).symm.trans
      (List.map_ofFn ..)))
  simp only [hys, GradedMap.apply, leafMove, List.map_cons, List.map_map, List.sum_cons,
    Finset.sum_map_toList, Function.comp_def]
  cases b
  · change Fin (n + 1 - W.deg r) → EuclideanSpace ℝ (Fin (n + 1)) at w
    let a : ℝ := v
    have hw : ∀ (q : ℕ) (c : ℝ) (X : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ),
        wedgeValue [(⟨q, c • X⟩ : HomForm _)] w = c * wedgeValue [⟨q, X⟩] w :=
      fun q c X => wedgeValue_smul [] [] c X w
    have e : a * chiDual' r x w = a * (W.chiDual r).1 x w + ∑ t ∈ Finset.univ.filter
        (fun t => target t = r ∧ false = !inA t), s * a *
          wedgeValue [⟨_, (withTests W inA hp β).chiDual (Sum.inr (t, true)) x⟩] w := by
      rw [hchiDual r x w, mul_add, ← mul_assoc, mul_comm a s, Finset.mul_sum]
    refine ((hw _ a _).trans (congrArg (a * ·) (wedgeValue_singleton_apply _ w))).trans
      (e.trans (congrArg₂ (· + ·)
        ((hw _ a _).trans (congrArg (a * ·) (wedgeValue_singleton_apply _ w))).symm
        (Finset.sum_congr rfl fun t _ => (hw _ (s * a) _).symm)))
  · change Fin (W.deg r) → EuclideanSpace ℝ (Fin (n + 1)) at w
    let a : ℝ := v
    have hw : ∀ (q : ℕ) (c : ℝ) (X : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ),
        wedgeValue [(⟨q, c • X⟩ : HomForm _)] w = c * wedgeValue [⟨q, X⟩] w :=
      fun q c X => wedgeValue_smul [] [] c X w
    have e : a * chi' r x w = a * (W.chi r).1 x w + ∑ t ∈ Finset.univ.filter
        (fun t => target t = r ∧ true = !inA t), s * a *
          wedgeValue [⟨_, (withTests W inA hp β).chi (Sum.inr (t, true)) x⟩] w := by
      rw [hchi r x w, mul_add, ← mul_assoc, mul_comm a s, Finset.mul_sum]
    refine ((hw _ a _).trans (congrArg (a * ·) (wedgeValue_singleton_apply _ w))).trans
      (e.trans (congrArg₂ (· + ·)
        ((hw _ a _).trans (congrArg (a * ·) (wedgeValue_singleton_apply _ w))).symm
        (Finset.sum_congr rfl fun t _ => (hw _ (s * a) _).symm)))

include htarget in
open Classical in
/-- **The velocity along a change of representatives is a value of the master operator.** -/
theorem hasDerivAt_state_leafShift [Fintype ι] [DecidableEq ι] (hn : n ≠ 0)
    {V : Interaction n P.M ι} (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : HiddenFacesVanish V W.gaugeData)
    (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
    (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0)
    (hW : ∀ r r', W.differential r r' = 0) {μ : P.PairForm n}
    (hμs : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ)
    (hμ : ∀ q : P.M × P.M,
      ∀ u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        μ q u = ∑ t, (leafPairSign n p inA t : ℝ) *
          (-1) ^ ((withTests W inA hp β).deg (leafPairLeft W target t) + 1) *
            crossValue ((withTests W inA hp β).chi (leafPairLeft W target t) q.1)
              ((withTests W inA hp β).chiDual (leafPairRight W target t) q.2) u)
    {chiS : ℝ → ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ}
    {chiDualS : ℝ → ∀ r,
      (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ}
    (hchi : ∀ s r x (w : Fin (W.deg r) → EuclideanSpace ℝ (Fin (n + 1))),
      chiS s r x w = (W.chi r).1 x w + s * ∑ t ∈ Finset.univ.filter
        (fun t => target t = r ∧ true = !inA t),
          wedgeValue [⟨_, (withTests W inA hp β).chi (Sum.inr (t, true)) x⟩] w)
    (hchiDual : ∀ s r x (w : Fin (n + 1 - W.deg r) → EuclideanSpace ℝ (Fin (n + 1))),
      chiDualS s r x w = (W.chiDual r).1 x w + s * ∑ t ∈ Finset.univ.filter
        (fun t => target t = r ∧ false = !inA t),
          wedgeValue [⟨_, (withTests W inA hp β).chiDual (Sum.inr (t, true)) x⟩] w)
    (K : ℕ) (e : ℤ) (l : List (W.gaugeData.variables ι).Point) :
    HasDerivAt (fun s : ℝ => seriesCoefficient K e
        (feynmanState V (W.gaugeData.withForms (W.propagator + -s • μ) (chiS s) (chiDualS s))
          P.orientation P.boundaryOrientation l))
      (seriesCoefficient K e (masterOperator V W.gaugeData P.boundaryOrientation
        (constantCoefficient ((-1) ^ (n + 1) * Complex.I)⁻¹ (-1) •
          leafPrimitive W (β := β) (hp := hp) target htarget V) l)) 0 := by
  set G := withTests W inA hp β
  have hG : IsStokesGaugeData P G := isStokesGaugeData_withTests W hβ
  have hconv : ∀ s : ℝ, FeynmanStateConverges V (G.withForms (G.eta + -s • μ) G.chi G.chiDual)
      P.orientation P.boundaryOrientation := by
    intro s k τ m Pg hPg
    obtain ⟨L, ς, hL, heq⟩ := exists_graphIntegrand_eq
      (G := G.withForms (G.eta + -s • μ) G.chi G.chiDual) hG.smooth_chi hG.smooth_chiDual Pg hPg
    rw [funext fun x => funext fun y => funext fun w => heq x y w]
    refine isConfigurationIntegrable_regular rfl ?_ L hL ς
    have h := hG.smooth_eta.sub (isSmoothOnTwoPoints_of_isSmoothForm (hμs.const_smul (-s)).neg)
    rwa [sub_neg_eq_add] at h
  set ψ : ℝ → List (G.variables ι).Point → StateRing := fun s =>
    feynmanState V (G.withForms (G.eta + -s • μ) G.chi G.chiDual) P.orientation
      P.boundaryOrientation
  have hψ : ∀ s, ψ s ∈ formalFunctionals (G.variables ι) StateRing := fun s =>
    feynmanState_mem_formalFunctionals (G := G.withForms (G.eta + -s • μ) G.chi G.chiDual)
      hG.deg_le (hconv s)
  have hedge := fun m => (hasDerivAt_seriesCoefficient_feynmanState (V := V) (G := G) (μ := μ) rfl
    hG.smooth_eta hG.smooth_chi hG.smooth_chiDual (isSmoothOnTwoPoints_of_isSmoothForm hμs) K e
    m)
  have hd := hasDerivAt_comap_scaled (L := leafMove W (β := β) (hp := hp) target htarget)
    (apply_leafMove W target htarget) K e (f := ψ) (fun s => (hψ s).2.1)
    (f' := fun m => -_) (fun m => by
      have h := (hedge m).scomp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) neg_zero.symm
      exact h.congr_deriv (neg_one_smul ℝ _)) l
  refine (hd.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
  · exact congrArg (seriesCoefficient K e) (congrFun
      (comap_leafMove_feynmanState W target htarget (s := s) (η := G.eta + -s • μ)
        (chi' := chiS s) (chiDual' := chiDualS s) (hchi s) (hchiDual s) (hconv s)) l).symm
  have h := coeff_master_leafPrimitive_eq_variation W target htarget hn hcme hV hhidden hβ hβ0 hW
    hμ K l
  rw [StateScaling.masterOperator_smul, Pi.smul_apply, smul_eq_mul, seriesCoefficient,
    seriesCoefficient,
    coeff_constantCoefficient_mul, h, ← mul_assoc]
  have hc : ((-1 : ℂ) ^ (n + 1) * Complex.I) ≠ 0 := by simp
  rw [hbarMonomial_mul, inv_mul_cancel₀ hc, show (-1 : ℤ) + 1 = 0 from rfl,
    show hbarMonomial 1 0 = (1 : LaurentPolynomial ℂ) by simp [hbarMonomial], one_mul,
    AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply]
  have h0 : ψ 0 = feynmanState V G P.orientation P.boundaryOrientation := by
    have hη : G.eta + -(0 : ℝ) • μ = G.eta := by simp
    show feynmanState V (G.withForms (G.eta + -(0 : ℝ) • μ) G.chi G.chiDual) _ _ = _
    rw [hη]
  rw [h0, neg_add_eq_sub]

end QuantisationTheory.BVBFV
