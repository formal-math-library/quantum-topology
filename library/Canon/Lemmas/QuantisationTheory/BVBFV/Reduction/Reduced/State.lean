/-
The Feynman series of a reduced space of residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.DerivationSquare
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.Segment
import Canon.Lemmas.QuantisationTheory.BVBFV.StateNaturality.Substitution

/-!
# The state of the reduced space

The Feynman series of the reduced space is that of the end of the segment of propagators read
through the reduction, hence the restriction of the exponential of the contraction with the tensor
of the kernel.

## Main definitions

* `QuantisationTheory.BVBFV.componentSubstitution`: the substitution, component by component.
* `QuantisationTheory.BVBFV.stackedData`: gauge data with the coordinates of both spaces.

## Main results

* `QuantisationTheory.BVBFV.comap_feynmanState_combined`
* `QuantisationTheory.BVBFV.comap_segmentState_one`
* `QuantisationTheory.BVBFV.eventually_coeff_state_reducedSpace`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Manifold
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P} {ι : Type}
  {M : Bool → W'.Res → W.Res → ℝ}

variable (W W' M ι) in
/-- The substitution that sends a coordinate to those of its component, kind and degree. -/
def componentSubstitution : GradedMap (W'.gaugeData.variables ι) (W.gaugeData.variables ι) 0 where
  components
    | Sum.inl (b, i, t) => (Finset.univ.filter fun r => W.deg r = W'.deg t).toList.map fun r =>
        ⟨Sum.inl (b, i, r), M b t r • LinearMap.id (R := ℝ) (M := ℝ)⟩
    | Sum.inr a => [⟨Sum.inr a, LinearMap.id (R := ℝ)
        (M := sideForms n P.N (bif a.1 then P.aPart else P.aPartᶜ) a.2.2)⟩]
  degree_eq
    | Sum.inl (b, i, t), _, h => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
      rw [Finset.mem_toList, Finset.mem_filter] at hr
      show coordinateDegree W.deg (b, i, r) = coordinateDegree W'.deg (b, i, t) + 0
      simp [coordinateDegree, hr.2]
    | Sum.inr a, _, h => by
      obtain rfl := List.mem_singleton.1 h
      exact (add_zero _).symm

/-- The image of a residual coordinate. -/
theorem componentSubstitution_apply (b : Bool) (i : ι) (t : W'.Res) (v : ℝ) :
    (componentSubstitution W W' ι M).apply ⟨Sum.inl (b, i, t), v⟩ =
      (Finset.univ.filter fun r => W.deg r = W'.deg t).toList.map fun r =>
        (⟨Sum.inl (b, i, r), (M b t r * v : ℝ)⟩ : (W.gaugeData.variables ι).Point) := by
  simp only [GradedMap.apply, componentSubstitution, List.map_map]
  rfl

variable [Fintype ι]

/-- **On formal functionals it is the substitution along the reduction.** -/
theorem comap_componentSubstitution (hM : IsResidualReduction W W' M)
    {F : List (W.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (l : List (W'.gaugeData.variables ι).Point) :
    comap (componentSubstitution W W' ι M) F l =
      comap (substitutionMap (componentMatrix ι M)) F l := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    set G : (W.gaugeData.variables ι).Point → StateRing :=
      fun y => comap (substitutionMap (componentMatrix ι M)) (insertion y F) l
    have hG : ∀ y, comap (componentSubstitution W W' ι M) (insertion y F) l = G y :=
      fun y => ih (insertion_mem hF y)
    have hzero : ∀ j, G ⟨j, 0⟩ = 0 := fun j => by
      show comap _ (insertion ⟨j, 0⟩ F) l = 0
      rw [show insertion ⟨j, 0⟩ F = (0 : List (W.gaugeData.variables ι).Point → StateRing) from
        funext fun k => apply_zero_cons hF j k]
      exact List.sum_eq_zero fun v hv => by obtain ⟨k, -, rfl⟩ := List.mem_map.1 hv; rfl
    rw [comap_cons, comap_cons]
    refine Eq.trans (congrArg List.sum (List.map_congr_left fun y _ => hG y)) ?_
    obtain ⟨⟨b, i, t⟩ | a, v⟩ := x
    · have hz : ∀ (y : Bool × ι × W.Res) (c : ℝ), c = 0 →
          G (⟨Sum.inl y, (c * (show ℝ from v) : ℝ)⟩ : (W.gaugeData.variables ι).Point) = 0 :=
        fun y c hc => (congrArg (fun d : ℝ => G ⟨Sum.inl y, d⟩) (by rw [hc]; exact zero_mul _)).trans
          (hzero _)
      rw [show (componentSubstitution W W' ι M).apply ⟨Sum.inl (b, i, t), v⟩ = _ from
        componentSubstitution_apply b i t v,
        show (substitutionMap (componentMatrix ι M)).apply ⟨Sum.inl (b, i, t), v⟩ =
          (Finset.univ.filter fun y : Bool × ι × W.Res => coordinateDegree W.deg y =
            coordinateDegree W'.deg (b, i, t)).toList.map fun y =>
          (⟨Sum.inl y, (componentMatrix ι M (b, i, t) y * (show ℝ from v) : ℝ)⟩ :
            (W.gaugeData.variables ι).Point) from
          List.map_map.trans (List.map_congr_left fun _ _ => rfl)]
      simp only [List.map_map, Function.comp_def, Finset.sum_map_toList]
      refine (Finset.sum_filter_of_ne (s := Finset.univ) fun r _ h => ?_).trans
        (Eq.trans ?_ (Finset.sum_filter_of_ne (s := Finset.univ) fun y _ h => ?_).symm)
      · by_contra hr
        exact h (hz (b, i, r) _ (hM.1 b t r hr))
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single b, Fintype.sum_prod_type,
          Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun r _ => ?_
          rw [show componentMatrix ι M (b, i, t) (b, i, r) = M b t r from if_pos ⟨rfl, rfl⟩]
        · exact fun j _ hj => Finset.sum_eq_zero fun r _ =>
            hz _ _ (if_neg fun e => hj e.2.symm)
        · exact fun h => absurd (Finset.mem_univ _) h
        · exact fun k _ hk => Finset.sum_eq_zero fun r _ =>
            hz _ _ (if_neg fun e => hk e.1.symm)
        · exact fun h => absurd (Finset.mem_univ _) h
      · by_contra hy
        exact h (hz y _ (reductionMatrix_eq_zero hM hy))
    · rfl

variable (W W') in
/-- Gauge data with the coordinates of the smaller space and of the larger one, for any forms. -/
@[reducible]
def stackedData
    (η : (p : P.M × P.M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
    (chi₀ : (r : W.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ)
    (chiDual₀ : (r : W.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ)
    (χ : (t : W'.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W'.deg t)]→L[ℝ] ℝ)
    (χ' : (t : W'.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W'.deg t)]→L[ℝ] ℝ) :
    GaugeData n P.M P.N where
  incl := P.incl
  aPart := P.aPart
  Res := W'.Res ⊕ W.Res
  deg := Sum.elim W'.deg W.deg
  chi
    | Sum.inl t => χ t
    | Sum.inr r => chi₀ r
  chiDual
    | Sum.inl t => χ' t
    | Sum.inr r => chiDual₀ r
  eta := η

variable (η : (p : P.M × P.M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
  (chi₀ : (r : W.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ)
  (chiDual₀ : (r : W.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ)
  (χ : (t : W'.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W'.deg t)]→L[ℝ] ℝ)
  (χ' : (t : W'.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W'.deg t)]→L[ℝ] ℝ)

/-- The coordinates of the smaller space among the joined ones. -/
def reducedPoint : ((W'.gaugeData.withForms η χ χ').variables ι).Point →
    ((stackedData W W' η chi₀ chiDual₀ χ χ').variables ι).Point
  | ⟨Sum.inl (b, i, r), v⟩ => ⟨Sum.inl (b, i, Sum.inl r), v⟩
  | ⟨Sum.inr a, α⟩ => ⟨Sum.inr a, α⟩

/-- The coordinates of the larger space among the joined ones. -/
def largerPoint : ((W.gaugeData.withForms η chi₀ chiDual₀).variables ι).Point →
    ((stackedData W W' η chi₀ chiDual₀ χ χ').variables ι).Point
  | ⟨Sum.inl (b, i, r), v⟩ => ⟨Sum.inl (b, i, Sum.inr r), v⟩
  | ⟨Sum.inr a, α⟩ => ⟨Sum.inr a, α⟩

omit [Fintype ι] in
theorem preservesForms_reducedPoint :
    PreservesForms (ι := ι) (reducedPoint η chi₀ chiDual₀ χ χ') where
  incl := rfl
  eta := rfl
  block := fun ⟨i, _⟩ => by rcases i with ⟨_, _, _⟩ | _ <;> rfl
  degree := fun ⟨i, _⟩ => by rcases i with ⟨_, _, _⟩ | _ <;> rfl
  leaf := fun ⟨i, _⟩ b' i' => by
    rcases i with ⟨b, i, r⟩ | a
    · constructor <;> rintro ⟨r', h⟩ <;> cases h <;> exact ⟨_, rfl⟩
    · simp [reducedPoint]
  residual := fun ⟨i, v⟩ x => by rcases i with ⟨_ | _, _, _⟩ | _ <;> rfl
  boundary := fun ⟨i, v⟩ y => by rcases i with ⟨_ | _, _, _⟩ | _ <;> rfl

omit [Fintype ι] in
theorem preservesForms_largerPoint :
    PreservesForms (ι := ι) (largerPoint η chi₀ chiDual₀ χ χ') where
  incl := rfl
  eta := rfl
  block := fun ⟨i, _⟩ => by rcases i with ⟨_, _, _⟩ | _ <;> rfl
  degree := fun ⟨i, _⟩ => by rcases i with ⟨_, _, _⟩ | _ <;> rfl
  leaf := fun ⟨i, _⟩ b' i' => by
    rcases i with ⟨b, i, r⟩ | a
    · constructor <;> rintro ⟨r', h⟩ <;> cases h <;> exact ⟨_, rfl⟩
    · simp [largerPoint]
  residual := fun ⟨i, v⟩ x => by rcases i with ⟨_ | _, _, _⟩ | _ <;> rfl
  boundary := fun ⟨i, v⟩ y => by rcases i with ⟨_ | _, _, _⟩ | _ <;> rfl

variable {η chi₀ chiDual₀ χ χ'}

omit [Fintype ι] in
/-- A coordinate of the smaller space and its images have forms adding up, if its representatives
are the combinations along the substitution. -/
theorem componentSubstitution_formSums
    (hχ : ∀ (t : W'.Res) (x : P.M) (v : Fin (W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χ t x v = ∑ r, if h : W.deg r = W'.deg t then
        M true t r * chi₀ r x (v ∘ Fin.cast h) else 0)
    (hχ' : ∀ (t : W'.Res) (x : P.M)
        (v : Fin (n + 1 - W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χ' t x v = ∑ r, if h : W.deg r = W'.deg t then
        M false t r * chiDual₀ r x (v ∘ Fin.cast (by rw [h])) else 0)
    (x : ((W'.gaugeData.withForms η χ χ').variables ι).Point) :
    (∃ y, (componentSubstitution W W' ι M).apply x = [y] ∧
        largerPoint η chi₀ chiDual₀ χ χ' y = reducedPoint η chi₀ chiDual₀ χ χ' x) ∨
      CompositeIndex.block? x.1 = none ∧
        (∀ y ∈ (componentSubstitution W W' ι M).apply x,
          IsSameKind (largerPoint η chi₀ chiDual₀ χ χ' y)
            (reducedPoint η chi₀ chiDual₀ χ χ' x)) ∧
        IsFormSum (reducedPoint η chi₀ chiDual₀ χ χ' x) fun j =>
          largerPoint η chi₀ chiDual₀ χ χ' (((componentSubstitution W W' ι M).apply x).get j) := by
  rcases x with ⟨⟨b, i, t⟩ | a, v⟩
  swap
  · exact Or.inl ⟨⟨Sum.inr a, v⟩, by simp [GradedMap.apply, componentSubstitution]; rfl, rfl⟩
  have happly := componentSubstitution_apply (W := W) (M := M) b i t v
  refine Or.inr ⟨rfl, fun y hy => ?_, fun z => ?_⟩
  · rw [show (componentSubstitution W W' ι M).apply ⟨Sum.inl (b, i, t), v⟩ = _ from happly] at hy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    rw [Finset.mem_toList, Finset.mem_filter] at hr
    refine ⟨rfl, ?_, ?_, fun b' i' => ?_⟩
    · show coordinateDegree W.deg (b, i, r) = coordinateDegree W'.deg (b, i, t)
      simp [coordinateDegree, hr.2]
    · show variableFormDegree (stackedData W W' η chi₀ chiDual₀ χ χ') (Sum.inl (b, i, Sum.inr r)) =
        variableFormDegree (stackedData W W' η chi₀ chiDual₀ χ χ') (Sum.inl (b, i, Sum.inl t))
      cases b <;> simp [variableFormDegree, hr.2]
    · constructor <;> rintro ⟨r', h⟩ <;> cases h <;> exact ⟨_, rfl⟩
  let s := (Finset.univ.filter fun r => W.deg r = W'.deg t).toList
  have hlen : ((componentSubstitution W W' ι M).apply ⟨Sum.inl (b, i, t), v⟩).length =
      s.length := by
    rw [show (componentSubstitution W W' ι M).apply ⟨Sum.inl (b, i, t), v⟩ = _ from happly]
    exact List.length_map _
  have hget : ∀ j, ((componentSubstitution W W' ι M).apply ⟨Sum.inl (b, i, t), v⟩).get j =
      ⟨Sum.inl (b, i, s.get (Fin.cast hlen j)),
        (M b t (s.get (Fin.cast hlen j)) * (show ℝ from v) : ℝ)⟩ :=
    fun j => (List.get_of_eq happly j).trans (by simp; rfl)
  have hdeg : ∀ j, W.deg (s.get (Fin.cast hlen j)) = W'.deg t := fun j =>
    (Finset.mem_filter.1 (Finset.mem_toList.1 (List.get_mem s _))).2
  have hread : ∀ {p q : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ) (h : p = q),
      (∀ u : ℝ, (⟨p, u • a⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) =
          ⟨q, u • (h ▸ a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ)⟩) ∧
        ∀ w, (h ▸ a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ) w =
          a (w ∘ Fin.cast h) := by
    rintro p q a rfl
    exact ⟨fun u => rfl, fun w => rfl⟩
  -- one sum over the coordinates of the degree, for forms `T` read in the degree of `t`
  suffices key : ∀ (q : ℕ) (T : W.Res → EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ),
      (∀ r, W.deg r ≠ W'.deg t → T r = 0) →
      (residualForm (G := stackedData W W' η chi₀ chiDual₀ χ χ')
        (l := [reducedPoint η chi₀ chiDual₀ χ χ' ⟨Sum.inl (b, i, t), v⟩]) 0 z =
          ⟨q, (show ℝ from v) • ∑ r, M b t r • T r⟩) →
      (∀ r, W.deg r = W'.deg t → residualForm (G := stackedData W W' η chi₀ chiDual₀ χ χ')
        (l := [largerPoint η chi₀ chiDual₀ χ χ' ⟨Sum.inl (b, i, r),
          (M b t r * (show ℝ from v) : ℝ)⟩]) 0 z =
          ⟨q, (M b t r * (show ℝ from v)) • T r⟩) →
      ∃ q : ℕ, ∃ A : Fin ((componentSubstitution W W' ι M).apply
          ⟨Sum.inl (b, i, t), v⟩).length → EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ,
        residualForm (G := stackedData W W' η chi₀ chiDual₀ χ χ')
            (l := [reducedPoint η chi₀ chiDual₀ χ χ' ⟨Sum.inl (b, i, t), v⟩]) 0 z =
          ⟨q, ∑ j, A j⟩ ∧
        ∀ j, residualForm (G := stackedData W W' η chi₀ chiDual₀ χ χ') (l := [largerPoint η chi₀
          chiDual₀ χ χ' (((componentSubstitution W W' ι M).apply ⟨Sum.inl (b, i, t), v⟩).get j)])
            0 z = ⟨q, A j⟩ by
    cases b
    · refine key (n + 1 - W'.deg t) (fun r => if h : W.deg r = W'.deg t then
        (congrArg (n + 1 - ·) h) ▸ (show EuclideanSpace ℝ (Fin (n + 1))
          [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ from chiDual₀ r z) else 0) (fun r h => dif_neg h) ?_ ?_
      · refine congrArg (Sigma.mk (n + 1 - W'.deg t))
          (congrArg ((show ℝ from v) • ·) (ContinuousAlternatingMap.ext fun w => ?_))
        refine (hχ' t z w).trans ?_
        erw [ContinuousAlternatingMap.sum_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h : W.deg r = W'.deg t
        · simp only [dif_pos h]
          refine congrArg (M false t r * ·) ?_
          exact ((hread _ (congrArg (n + 1 - ·) h)).2 w).symm
        · simp only [dif_neg h, smul_zero]
          rfl
      · intro r h
        simp only [dif_pos h]
        exact (hread _ (congrArg (n + 1 - ·) h)).1 _
    · refine key (W'.deg t) (fun r => if h : W.deg r = W'.deg t then
        h ▸ (show EuclideanSpace ℝ (Fin (n + 1))
          [⋀^Fin (W.deg r)]→L[ℝ] ℝ from chi₀ r z) else 0) (fun r h => dif_neg h) ?_ ?_
      · refine congrArg (Sigma.mk (W'.deg t))
          (congrArg ((show ℝ from v) • ·) (ContinuousAlternatingMap.ext fun w => ?_))
        refine (hχ t z w).trans ?_
        erw [ContinuousAlternatingMap.sum_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h : W.deg r = W'.deg t
        · simp only [dif_pos h]
          exact congrArg (M true t r * ·) ((hread _ h).2 w).symm
        · simp only [dif_neg h, smul_zero]
          rfl
      · intro r h
        simp only [dif_pos h]
        exact (hread _ h).1 _
  intro q T hT h₁ h₂
  refine ⟨q, fun j => (M b t (s.get (Fin.cast hlen j)) * (show ℝ from v)) •
    T (s.get (Fin.cast hlen j)), h₁.trans (congrArg (Sigma.mk q) ?_), fun j =>
      (congrArg (fun y => residualForm (G := stackedData W W' η chi₀ chiDual₀ χ χ')
        (l := [largerPoint η chi₀ chiDual₀ χ χ' y]) 0 z) (hget j)).trans (h₂ _ (hdeg j))⟩
  let f := fun r => (M b t r * (show ℝ from v)) • T r
  refine Eq.symm
    ((Fintype.sum_equiv (finCongr hlen) _ (fun j => f (s.get j)) fun _ => rfl).trans ?_)
  rw [show ∑ j, f (s.get j) = (s.map f).sum by
      rw [← List.sum_ofFn]
      exact congrArg List.sum
        (List.map_ofFn.symm.trans (congrArg (List.map f) (List.ofFn_get s))),
    Finset.sum_map_toList, Finset.sum_filter_of_ne fun r _ hne => by_contra fun hr => hne (by
      show (M b t r * _) • T r = 0
      rw [hT r hr, smul_zero]), Finset.smul_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [smul_smul, mul_comm]

/-- **The series of combined representatives is that of the larger space read through the
reduction**, for forms that need not be smooth. -/
theorem comap_feynmanState_combined (hM : IsResidualReduction W W' M)
    (hχ : ∀ (t : W'.Res) (x : P.M) (v : Fin (W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χ t x v = ∑ r, if h : W.deg r = W'.deg t then
        M true t r * chi₀ r x (v ∘ Fin.cast h) else 0)
    (hχ' : ∀ (t : W'.Res) (x : P.M)
        (v : Fin (n + 1 - W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χ' t x v = ∑ r, if h : W.deg r = W'.deg t then
        M false t r * chiDual₀ r x (v ∘ Fin.cast (by rw [h])) else 0)
    {V : Interaction n P.M ι} (hconv : FeynmanStateConverges V
      (W.gaugeData.withForms η chi₀ chiDual₀) P.orientation P.boundaryOrientation) :
    comap (substitutionMap (componentMatrix ι M))
        (feynmanState V (W.gaugeData.withForms η chi₀ chiDual₀) P.orientation
          P.boundaryOrientation) =
      feynmanState V (W'.gaugeData.withForms η χ χ') P.orientation P.boundaryOrientation := by
  refine Eq.trans (funext fun l => (comap_componentSubstitution hM
    (feynmanState_mem_formalFunctionals (G := W.gaugeData.withForms η chi₀ chiDual₀) W.deg_le
      hconv) l).symm) ?_
  exact (comap_feynmanState_of_formSums (preservesForms_reducedPoint η chi₀ chiDual₀ χ χ')
    (preservesForms_largerPoint η chi₀ chiDual₀ χ χ') (componentSubstitution W W' ι M)
    (componentSubstitution_formSums hχ hχ') hconv).2

variable {K : W.Res → W.Res → ℝ} (hM : IsResidualReduction W W' M)
  (hK : IsReducedKernel W W' M K)

/-- **The series of the reduced space is that of the end of the segment read through the
reduction.** -/
theorem comap_segmentState_one {V : Interaction n P.M ι} :
    comap (substitutionMap (componentMatrix ι M)) (segmentState W K V 1) =
      feynmanState V (reducedSpace hM hK).gaugeData P.orientation P.boundaryOrientation := by
  have hval : ∀ {p q : ℕ} (α : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ) (h : p = q)
      (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      wedgeValue [⟨p, α⟩] v = α (v ∘ Fin.cast h) := by
    rintro p q α rfl v
    exact wedgeValue_singleton_apply α v
  refine (comap_feynmanState_combined (W' := W') (χ := fun t => ((reducedSpace hM hK).chi t).1)
    (χ' := fun t => ((reducedSpace hM hK).chiDual t).1) hM (fun t x v => ?_) (fun t x v => ?_)
    (feynmanStateConverges_segmentData W K 1)).trans ?_
  · refine (formA_apply W (W'.deg t) (M true t) x v).trans (Finset.sum_congr rfl fun r _ => ?_)
    split_ifs with h
    · exact congrArg (M true t r * ·) (hval _ h v)
    · exact (congrArg (M true t r * ·) (wedgeValue_singleton_of_ne h _ v)).trans (mul_zero _)
  · refine (formB_apply W (n + 1 - W'.deg t) (M false t) x v).trans
      (Finset.sum_congr rfl fun r _ => ?_)
    split_ifs with h
    · exact congrArg (M false t r * ·) (hval _ (congrArg (n + 1 - ·) h) v)
    · exact (congrArg (M false t r * ·) (wedgeValue_singleton_of_ne
        (fun e => h (by have := W.deg_le r; have := W'.deg_le t; omega)) _ v)).trans (mul_zero _)
  · have e : W.propagator + (1 : ℝ) • kernelShift W K = W.propagator + kernelShift W K := by
      rw [one_smul]
    exact funext fun l => congrArg (fun η => feynmanState V (W'.gaugeData.withForms η
      (fun t => ((reducedSpace hM hK).chi t).1) fun t => ((reducedSpace hM hK).chiDual t).1)
        P.orientation P.boundaryOrientation l) e

omit [Fintype ι] in
/-- The residual action of the reduced space is that of the smaller one. -/
theorem residualAction_reducedSpace :
    ((reducedSpace hM hK).residualAction :
      List (W'.gaugeData.variables ι).Point → StateRing) = W'.residualAction := by
  funext l
  rcases l with _ | ⟨⟨⟨_ | _, _, _⟩ | _, _⟩, _ | ⟨⟨⟨_ | _, _, _⟩ | _, _⟩, _ | _⟩⟩ <;>
    simp only [ResidualSpace.residualAction, ResidualSpace.actionCoefficient]

/-- **The state of the reduced space is the restriction of the exponential of the contraction**
times that of the action, order by order. -/
theorem eventually_coeff_state_reducedSpace {V : Interaction n P.M ι} (hV : V.IsUnimodular)
    (l : List (W'.gaugeData.variables ι).Point) (k : ℕ) :
    ∀ᶠ N in Filter.atTop, PowerSeries.coeff k ((reducedSpace hM hK).state V l) =
      PowerSeries.coeff k (mul (exp W'.residualAction)
        (comap (substitutionMap (componentMatrix ι M))
          (contractionExp (kernelTensor ι W K) N
            (feynmanState V W.gaugeData P.orientation P.boundaryOrientation))) l) := by
  have hone : ∀ a : List (W.gaugeData.variables ι).Point, ∀ᶠ N in Filter.atTop,
      ∀ j ≤ k, PowerSeries.coeff j (segmentState W K V 1 a) =
        PowerSeries.coeff j (contractionExp (kernelTensor ι W K) N
          (feynmanState V W.gaugeData P.orientation P.boundaryOrientation) a) := fun a =>
    ((Set.finite_Iic k).eventually_all).2 fun j _ =>
      eventually_coeff_feynmanState_segment hV hK.deg_eq j a
  have hev : ∀ᶠ N in Filter.atTop, ∀ s ∈ splits StateRing l,
      ∀ a ∈ (substitutionMap (componentMatrix ι M)).choices s.2.1,
        ∀ j ≤ k, PowerSeries.coeff j (segmentState W K V 1 a) =
          PowerSeries.coeff j (contractionExp (kernelTensor ι W K) N
            (feynmanState V W.gaugeData P.orientation P.boundaryOrientation) a) :=
    (List.finite_toSet _).eventually_all.2 fun s _ =>
      (List.finite_toSet _).eventually_all.2 fun a _ => hone a
  refine hev.mono fun N hN => ?_
  rw [ResidualSpace.state, ← comap_segmentState_one hM hK, residualAction_reducedSpace hM hK]
  refine AgreeUpTo.list_sum (K := k) _ (fun s hs => AgreeUpTo.mul_left
    (AgreeUpTo.mul_left ?_ _) _) k le_rfl
  exact AgreeUpTo.list_sum _ fun a ha => hN s hs a ha

end QuantisationTheory.BVBFV
