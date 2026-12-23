/-
The state of moved forms on a complex.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.FormOfDegree
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.Field
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.ZeroDifferential
import Canon.Lemmas.QuantisationTheory.BVBFV.StateNaturality.Substitution

/-!
# The state of forms moved on a complex

The state of forms moved by multiples of the changes of test forms is the state of the forms with
test coordinates, composed with the change of coordinates along the field.  The comparison takes
place in gauge data with both kinds of coordinates.

## Main results

* `QuantisationTheory.BVBFV.comap_flowMove_feynmanState`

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
  {ι : Type} {s : ℝ} {η η' : P.PairForm n}
  {χ χ' : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ}
  {χd χd' : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ}

variable (inA hp β η' χ χd χ' χd') in
/-- The moved forms beside those with test coordinates. -/
def flowData : GaugeData n P.M P.N where
  incl := P.incl
  aPart := P.aPart
  Res := W.Res ⊕ (withTests W inA hp β).Res
  deg
    | Sum.inl r => W.deg r
    | Sum.inr r => (withTests W inA hp β).deg r
  chi
    | Sum.inl r => χ' r
    | Sum.inr r => complexChi W inA hp β χ r
  chiDual
    | Sum.inl r => χd' r
    | Sum.inr r => complexChiDual W inA hp β χd r
  eta := η'

/-- The moved coordinates. -/
def flowPoint : ((W.gaugeData.withForms η' χ' χd').variables ι).Point →
    ((flowData W inA hp β η' χ χ' χd χd').variables ι).Point
  | ⟨Sum.inl (b, i, r), v⟩ => ⟨Sum.inl (b, i, Sum.inl r), v⟩
  | ⟨Sum.inr a, α⟩ => ⟨Sum.inr a, α⟩

/-- The coordinates with tests. -/
def flowTestPoint : ((complexTests W inA hp β η' χ χd).variables ι).Point →
    ((flowData W inA hp β η' χ χ' χd χd').variables ι).Point
  | ⟨Sum.inl (b, i, r), v⟩ => ⟨Sum.inl (b, i, Sum.inr r), v⟩
  | ⟨Sum.inr a, α⟩ => ⟨Sum.inr a, α⟩

/-- The moved coordinates keep their forms. -/
theorem preservesForms_flowPoint :
    PreservesForms (ι := ι) (flowPoint W (inA := inA) (hp := hp) (β := β) (η' := η') (χ := χ)
      (χd := χd) (χ' := χ') (χd' := χd')) where
  incl := rfl
  eta := rfl
  block := fun ⟨i, _⟩ => by rcases i with ⟨_, _, _⟩ | _ <;> rfl
  degree := fun ⟨i, _⟩ => by rcases i with ⟨_, _, _⟩ | _ <;> rfl
  leaf := fun ⟨i, _⟩ b' i' => by
    rcases i with ⟨b, i, r⟩ | a
    · constructor <;> rintro ⟨r', h⟩ <;> cases h <;> exact ⟨_, rfl⟩
    · simp [flowPoint]
  residual := fun ⟨i, v⟩ x => by rcases i with ⟨_ | _, _, _⟩ | _ <;> rfl
  boundary := fun ⟨i, v⟩ y => by rcases i with ⟨_ | _, _, _⟩ | _ <;> rfl

/-- The coordinates with tests keep their forms. -/
theorem preservesForms_flowTestPoint :
    PreservesForms (ι := ι) (flowTestPoint W (inA := inA) (hp := hp) (β := β) (η' := η')
      (χ := χ) (χd := χd) (χ' := χ') (χd' := χd')) where
  incl := rfl
  eta := rfl
  block := fun ⟨i, _⟩ => by rcases i with ⟨_, _, _⟩ | _ <;> rfl
  degree := fun ⟨i, _⟩ => by rcases i with ⟨_, _, _⟩ | _ <;> rfl
  leaf := fun ⟨i, _⟩ b' i' => by
    rcases i with ⟨b, i, r⟩ | a
    · constructor <;> rintro ⟨r', h⟩ <;> cases h <;> exact ⟨_, rfl⟩
    · simp [flowTestPoint]
  residual := fun ⟨i, v⟩ x => by rcases i with ⟨_ | _, _, _⟩ | _ <;> rfl
  boundary := fun ⟨i, v⟩ y => by rcases i with ⟨_ | _, _, _⟩ | _ <;> rfl

open Classical in
/-- The field takes a coordinate of the space to test coordinates of its component and side. -/
theorem exists_test_of_mem_apply_flowField (b : Bool) (j : ι) (r : W.Res) (v : ℝ) :
    ∀ y ∈ (flowField W (β := β) (hp := hp) target htarget ι).apply
      ⟨Sum.inl (b, j, Sum.inl r), v⟩, ∃ te, y.1 = Sum.inl (b, j, Sum.inr te) := by
  intro y hy
  rw [apply_flowField, List.mem_append] at hy
  rcases hy with hy | hy
  · rw [apply_composeField_primitiveField] at hy
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hy
    exact ⟨_, rfl⟩
  · rw [apply_composeField, apply_testsDifferential_inl] at hy
    obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨⟨i, u⟩, hu, rfl⟩ := List.mem_map.1 hz
    obtain ⟨⟨q, hq⟩, -⟩ := shifted_of_mem_residualDifferential W hu
    obtain rfl : i = Sum.inl (b, j, q) := hq
    change ℝ at u
    have hy' := (apply_primitiveField_inl W (β := β) (hp := hp) target htarget b j q u).subst
      (motive := fun xs => y ∈ xs) hy
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hy'
    exact ⟨_, rfl⟩

include htarget in
open Classical in
/-- **The state of moved forms is that with test coordinates after the change.** -/
theorem comap_flowMove_feynmanState {V : Interaction n P.M ι}
    (hχ : ∀ r x (w : Fin (W.deg r) → EuclideanSpace ℝ (Fin (n + 1))),
      χ' r x w = χ r x w + s * flowFormA W (inA := inA) (hp := hp) (β := β) target r x w)
    (hχd : ∀ r x (w : Fin (n + 1 - W.deg r) → EuclideanSpace ℝ (Fin (n + 1))),
      χd' r x w = χd r x w + s * flowFormB W (inA := inA) (hp := hp) (β := β) target r x w)
    (hconv : FeynmanStateConverges V (complexTests W inA hp β η' χ χd) P.orientation
      P.boundaryOrientation) :
    comap (flowMove W (β := β) (hp := hp) target htarget s)
        (feynmanState V (complexTests W inA hp β η' χ χd) P.orientation P.boundaryOrientation) =
      feynmanState V (W.gaugeData.withForms η' χ' χd') P.orientation P.boundaryOrientation := by
  let G := W.gaugeData.withForms η' χ' χd'
  let G' := complexTests W inA hp β η' χ χd
  refine (comap_feynmanState_of_formSums (G := G) (G'' := G') (preservesForms_flowPoint W)
    (preservesForms_flowTestPoint W) (flowMove W (β := β) (hp := hp) target htarget s) ?_ hconv).2
  rintro ⟨⟨b, j, r⟩ | c, v⟩
  swap
  · exact Or.inl ⟨⟨Sum.inr c, v⟩, rfl, rfl⟩
  let Φ := flowData W inA hp β η' χ χ' χd χd'
  let e₁ : (G.variables ι).Point → (Φ.variables ι).Point := flowPoint W
  let e₂ : (G'.variables ι).Point → (Φ.variables ι).Point := flowTestPoint W
  let L := flowField W (β := β) (hp := hp) target htarget ι
  set ys := (flowMove W (β := β) (hp := hp) target htarget s).apply
    (⟨Sum.inl (b, j, r), v⟩ : (G.variables ι).Point) with hys
  have himage : ∀ y ∈ L.apply ⟨Sum.inl (b, j, Sum.inl r), v⟩,
      ∃ te, y.1 = Sum.inl (b, j, Sum.inr te) :=
    exists_test_of_mem_apply_flowField W target htarget b j r v
  have happ : ys = ⟨Sum.inl (b, j, Sum.inl r), v⟩ ::
      (L.apply ⟨Sum.inl (b, j, Sum.inl r), v⟩).map
        fun y => (⟨y.1, s • y.2⟩ : ((withTests W inA hp β).variables ι).Point) :=
    apply_flowMove W target htarget s (⟨Sum.inl (b, j, r), v⟩ : (W.gaugeData.variables ι).Point)
  have hkind : ∀ y ∈ ys, IsSameKind (G := Φ)
      (e₂ y) (e₁ (⟨Sum.inl (b, j, r), v⟩ : (G.variables ι).Point)) := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    have hdeg := (flowMove W (β := β) (hp := hp) target htarget s).degree_eq _ e he
    obtain ⟨i, f⟩ := e
    obtain ⟨te, hte⟩ : ∃ te, i = Sum.inl (b, j, te) := by
      rcases List.mem_cons.1 he with h | h
      · exact ⟨Sum.inl r, congrArg Sigma.fst h⟩
      · obtain ⟨e', he', h'⟩ := List.mem_map.1 h
        obtain ⟨te, hte⟩ := himage _ (List.mem_map_of_mem he')
        exact ⟨Sum.inr te, (congrArg Sigma.fst h').symm.trans hte⟩
    subst hte
    have hd : (withTests W inA hp β).deg te = W.deg r := by
      revert hdeg
      cases b
      · intro hdeg
        have h : ((withTests W inA hp β).deg te : ℤ) - 2 = (W.deg r : ℤ) - 2 + 0 := hdeg
        omega
      · intro hdeg
        have h : 1 - ((withTests W inA hp β).deg te : ℤ) = 1 - (W.deg r : ℤ) + 0 := hdeg
        omega
    refine ⟨rfl, ?_, ?_, fun _ _ =>
      ⟨fun ⟨_, h⟩ => by cases h; exact ⟨_, rfl⟩, fun ⟨_, h⟩ => by cases h; exact ⟨_, rfl⟩⟩⟩
    · show (if b then 1 - ((withTests W inA hp β).deg te : ℤ)
          else ((withTests W inA hp β).deg te : ℤ) - 2) =
        if b then 1 - (W.deg r : ℤ) else (W.deg r : ℤ) - 2
      rw [hd]
    · cases b
      · exact congrArg (n + 1 - ·) hd
      · exact hd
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
  have hscale : ∀ y ∈ L.apply ⟨Sum.inl (b, j, Sum.inl r), v⟩,
      wedgeValue [residualForm (G := Φ) (l := [e₂ ⟨y.1, s • y.2⟩]) 0 x] w =
        s * wedgeValue [residualForm (G := G') (l := [y]) 0 x] w := by
    intro y hy
    obtain ⟨te, hte⟩ := himage y hy
    obtain ⟨i, u⟩ := y
    obtain rfl : i = Sum.inl (b, j, Sum.inr te) := hte
    change ℝ at u
    cases b
    · exact (wedgeValue_smul [] [] (s * u) _ w).trans ((mul_assoc s u _).trans
        (congrArg (s * ·) (wedgeValue_smul [] [] u _ w).symm))
    · exact (wedgeValue_smul [] [] (s * u) _ w).trans ((mul_assoc s u _).trans
        (congrArg (s * ·) (wedgeValue_smul [] [] u _ w).symm))
  rw [happ, List.map_cons, List.sum_cons, List.map_map]
  refine Eq.trans ?_ (congrArg (_ + ·) ((congrArg List.sum (List.map_congr_left hscale)).trans
    (List.sum_map_mul_left _ _ _)).symm)
  cases b
  · change Fin (n + 1 - W.deg r) → EuclideanSpace ℝ (Fin (n + 1)) at w
    let a : ℝ := v
    have hw : ∀ (q : ℕ) (c : ℝ) (X : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ),
        wedgeValue [(⟨q, c • X⟩ : HomForm _)] w = c * wedgeValue [⟨q, X⟩] w :=
      fun q c X => wedgeValue_smul [] [] c X w
    refine ((hw _ a _).trans (congrArg (a * ·) ((wedgeValue_singleton_apply _ w).trans
      (hχd r x w)))).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· + ·) ((hw _ a _).trans
      (congrArg (a * ·) (wedgeValue_singleton_apply _ w))) (congrArg (s * ·)
        (sum_wedgeValue_flowField_false W target htarget η' χ χd j r a x w))).symm
    show a * (χd r x w + s * _) = a * χd r x w + s * (a * _)
    ring
  · change Fin (W.deg r) → EuclideanSpace ℝ (Fin (n + 1)) at w
    let a : ℝ := v
    have hw : ∀ (q : ℕ) (c : ℝ) (X : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ),
        wedgeValue [(⟨q, c • X⟩ : HomForm _)] w = c * wedgeValue [⟨q, X⟩] w :=
      fun q c X => wedgeValue_smul [] [] c X w
    refine ((hw _ a _).trans (congrArg (a * ·) ((wedgeValue_singleton_apply _ w).trans
      (hχ r x w)))).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· + ·) ((hw _ a _).trans
      (congrArg (a * ·) (wedgeValue_singleton_apply _ w))) (congrArg (s * ·)
        (sum_wedgeValue_flowField_true W target htarget η' χ χd j r a x w))).symm
    show a * (χ r x w + s * _) = a * χ r x w + s * (a * _)
    ring

end QuantisationTheory.BVBFV

end
