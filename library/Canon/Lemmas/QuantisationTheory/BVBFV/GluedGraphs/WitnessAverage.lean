/-
The witnesses of a glued average as averages along a reduction of a space of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedAverage
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedPushforward
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamAction
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Frame
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Exact

/-!
# Witnesses of a glued average as averages along a reduction

Read in a space of residual fields of the glued manifold whose coordinates are those of the two
pieces and whose differential is that of the seam, the average of a witness of a fibre integral of
the exponential of the seam times a series is, after a change of the coordinates of the glued
manifold, the exponential of a homotopy contraction of the series restricted along a reduction.

## Main definitions

* `QuantisationTheory.BVBFV.pairCoordinates`: the coordinates of such a space as those of the pieces.

## Main results

* `QuantisationTheory.BVBFV.comap_substitutionMap_substitutionMap`: substitutions compose.
* `QuantisationTheory.BVBFV.exists_average_of_witness`: **the average of a witness.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Compose

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' W'' : ResidualSpace P}

/-- The images of a residual coordinate. -/
theorem substitutionMap_apply_inl (B : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ)
    (u : Bool × ι × W'.Res) (t : ℝ) :
    (substitutionMap B).apply (⟨Sum.inl u, t⟩ : (W'.gaugeData.variables ι).Point) =
      (Finset.univ.filter fun y => coordinateDegree W.deg y =
        coordinateDegree W'.deg u).toList.map fun y =>
          (⟨Sum.inl y, (B u y * t : ℝ)⟩ : (W.gaugeData.variables ι).Point) :=
  List.map_map.trans (List.map_congr_left fun _ _ => rfl)

/-- Substitutions of residual coordinates compose by the product of their matrices. -/
theorem comap_substitutionMap_substitutionMap {A : Bool × ι × W''.Res → Bool × ι × W'.Res → ℝ}
    {B : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ}
    (hA : ∀ x u, coordinateDegree W'.deg u ≠ coordinateDegree W''.deg x → A x u = 0)
    (hB : ∀ u y, coordinateDegree W.deg y ≠ coordinateDegree W'.deg u → B u y = 0)
    {F : List (W.gaugeData.variables ι).Point → StateRing}
    (hF : F ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (l : List (W''.gaugeData.variables ι).Point) :
    comap (substitutionMap A) (comap (substitutionMap B) F) l =
      comap (substitutionMap (W := W) (W' := W'') fun x y => ∑ u, A x u * B u y) F l := by
  induction l generalizing F with
  | nil => simp
  | cons x l ih =>
    rw [comap_cons, comap_cons]
    set AB := fun x y => ∑ u, A x u * B u y
    have hins : ∀ (z : (W'.gaugeData.variables ι).Point),
        comap (substitutionMap A) (insertion z (comap (substitutionMap B) F)) l =
          (((substitutionMap B).apply z).map fun y =>
            comap (substitutionMap (W := W) (W' := W'') AB) (insertion y F) l).sum := fun z => by
      rw [show insertion z (comap (substitutionMap B) F) = fun k =>
          (((substitutionMap B).apply z).map fun y =>
            comap (substitutionMap B) (insertion y F) k).sum from
        funext fun k => comap_cons _ _ _ _, Restriction.comap_list_sum]
      exact congrArg List.sum (List.map_congr_left fun y _ => ih (insertion_mem hF y))
    simp only [hins]
    obtain ⟨x | a, v⟩ := x
    · change ℝ at v
      set T := fun (y : Bool × ι × W.Res) (t : ℝ) =>
        comap (substitutionMap (W := W) (W' := W'') AB)
          (insertion (⟨Sum.inl y, t⟩ : (W.gaugeData.variables ι).Point) F) l
      have hT : ∀ y t, T y (t * v) = algebraMap ℝ StateRing t * T y v := fun y t => by
        simp only [T]
        rw [show insertion (⟨Sum.inl y, t * v⟩ : (W.gaugeData.variables ι).Point) F =
            algebraMap ℝ StateRing t •
              insertion (⟨Sum.inl y, v⟩ : (W.gaugeData.variables ι).Point) F from
          funext fun k => (hF.2.1 [] k (Sum.inl y) t v).trans (Algebra.smul_def _ _), comap_smul]
        rfl
      erw [substitutionMap_apply_inl A x v, substitutionMap_apply_inl AB x v]
      simp only [List.map_map, Function.comp_def]
      erw [Finset.sum_map_toList, Finset.sum_map_toList]
      have hu : ∀ u, (((substitutionMap B).apply
          (⟨Sum.inl u, (A x u * v : ℝ)⟩ : (W'.gaugeData.variables ι).Point)).map fun y =>
            comap (substitutionMap (W := W) (W' := W'') AB) (insertion y F) l).sum =
          ∑ y, algebraMap ℝ StateRing (A x u * B u y) * T y v := fun u => by
        rw [substitutionMap_apply_inl B u (A x u * v), List.map_map]
        refine (Finset.sum_map_toList _ _).trans (Eq.trans (Finset.sum_congr rfl fun y _ => ?_)
          (Finset.sum_filter_of_ne fun y _ hy => by_contra fun h => hy (by simp [hB u y h])))
        show T y (B u y * (A x u * v)) = _
        rw [← hT]
        exact congrArg (T y) (by ring)
      refine ((Finset.sum_congr rfl fun u _ => hu u).trans (Finset.sum_filter_of_ne
        fun u _ hne => by_contra fun h => hne (Finset.sum_eq_zero fun y _ => by
          rw [hA x u h, zero_mul, map_zero, zero_mul]))).trans ?_
      rw [Finset.sum_comm]
      refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_)
        (Finset.sum_filter_of_ne fun y _ hne => by_contra fun h => hne ?_).symm
      · show _ = T y (AB x y * v)
        rw [hT, map_sum, Finset.sum_mul]
      · show T y (AB x y * v) = 0
        rw [hT, show AB x y = 0 from Finset.sum_eq_zero fun u _ => by
          by_cases hu' : coordinateDegree W'.deg u = coordinateDegree W''.deg x
          · rw [hB u y (hu' ▸ h), mul_zero]
          · rw [hA x u hu', zero_mul], map_zero, zero_mul]
    · exact add_zero _

omit [Fintype ι] in
/-- A matrix component by component keeps the degrees when each component does. -/
theorem componentMatrix_eq_zero {A : Bool → W'.Res → W.Res → ℝ}
    (hA : ∀ k t r, W.deg r ≠ W'.deg t → A k t r = 0) {x : Bool × ι × W'.Res}
    {y : Bool × ι × W.Res} (h : coordinateDegree W.deg y ≠ coordinateDegree W'.deg x) :
    componentMatrix ι A x y = 0 := by
  obtain ⟨k, i, t⟩ := x
  obtain ⟨k', j, r⟩ := y
  refine ite_eq_right_iff.2 fun e => hA k t r fun hr => h ?_
  simp only [coordinateDegree, hr]
  rw [show k' = k from e.1.symm]

/-- The product of two matrices given component by component. -/
theorem sum_componentMatrix_mul (A : Bool → W''.Res → W'.Res → ℝ)
    (B : Bool → W'.Res → W.Res → ℝ) (x : Bool × ι × W''.Res) (y : Bool × ι × W.Res) :
    ∑ u, componentMatrix ι A x u * componentMatrix ι B u y =
      componentMatrix ι (fun k t r => ∑ u, A k t u * B k u r) x y := by
  obtain ⟨k, i, t⟩ := x
  rw [Fintype.sum_prod_type, Finset.sum_eq_single k, Fintype.sum_prod_type,
    Finset.sum_eq_single i]
  · simp only [componentMatrix, and_self, if_true]
    by_cases h : k = y.1 ∧ i = y.2.1 <;> simp [h]
  · exact fun j _ hj => Finset.sum_eq_zero fun u _ => by simp [componentMatrix, Ne.symm hj]
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun k' _ hk => Finset.sum_eq_zero fun u _ => by simp [componentMatrix, Ne.symm hk]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **At each weight the truncated exponentials of a contraction stabilise.** -/
theorem eventuallyAgree_contractionExp_succ {X : List (W.gaugeData.variables ι).Point → StateRing}
    (hvan : ∀ K C, ∃ m, VanishesBeyond K C m X)
    (C : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) :
    EventuallyAgree variableWeight (fun N => contractionExp C (N + 1) X)
      (fun N => contractionExp C N X) := by
  intro K w
  obtain ⟨m, hm⟩ := hvan K w
  refine Filter.eventually_atTop.2 ⟨m, fun N hN l hl j hj => ?_⟩
  have h := hm.iterate C N
  rw [show m - 2 * N = 0 by omega] at h
  simp only [contractionExp, Finset.sum_range_succ, Pi.add_apply, map_add, Pi.smul_apply,
    smul_eq_mul]
  rw [((h.eq_zero hl).mul_left _) j hj, mul_zero, map_zero, add_zero]

/-- The truncated exponentials keep the degree. -/
theorem hasDegree_contractionExp {C : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ}
    (hC : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0 → C y z = 0)
    {X : List (W.gaugeData.variables ι).Point → StateRing} {a : ℤ} (hX : HasDegree a X) (N : ℕ) :
    HasDegree a (contractionExp C N X) := by
  have hit : ∀ j, HasDegree a ((scaledContraction C)^[j] X) := by
    intro j
    induction j with
    | zero => exact hX
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      simpa [scaledContraction] using (hasDegree_secondOrder hC ih).smul _
  exact fun l hl => by
    simp only [contractionExp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun j _ => by rw [hit j l hl, mul_zero]

omit [Fintype ι] in
/-- Cohomological residual fields have no residual action. -/
theorem residualAction_ofBases_eq_zero {gf : GaugeFixing P} (c : ResidualBases gf)
    (l : List ((ResidualSpace.ofBases c).gaugeData.variables ι).Point) :
    (ResidualSpace.ofBases c).residualAction l = 0 := by
  by_cases h : l.length = 2
  swap; · exact residualAction_eq_zero _ l h
  obtain ⟨⟨i, v⟩, ⟨j, w⟩, rfl⟩ := List.length_eq_two.1 h
  rcases i with ⟨_ | _, a, r⟩ | i <;> rcases j with ⟨_ | _, b, s⟩ | j <;>
    simp [ResidualSpace.residualAction, ResidualSpace.actionCoefficient, ResidualSpace.ofBases,
      constantCoefficient, hbarMonomial]

end Compose

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (c : ResidualBases gf) {ι : Type} [Fintype ι]

section Coordinates

variable (U : ResidualSpace P) (σ : U.Res ≃ c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)

/-- The residual coordinates of a space with those of the two pieces, as those of the pieces. -/
def pairCoordinates (hσ : ∀ r, U.deg r = joinedDegree c₁ c₂ (σ r)) :
    GradedMap (U.gaugeData.variables ι) (gluedVariables c₁ c₂ G ι) 0 where
  components
    | Sum.inl y => [⟨Sum.inl (y.1, y.2.1, σ y.2.2), LinearMap.id (R := ℝ) (M := ℝ)⟩]
    | Sum.inr a => [⟨Sum.inr a, LinearMap.id (R := ℝ)
        (M := sideForms n P.N (bif a.1 then P.aPart else P.aPartᶜ) a.2.2)⟩]
  degree_eq
    | Sum.inl (b, i, r), _, h => by
      obtain rfl := List.mem_singleton.1 h
      show coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (b, i, σ r) =
        coordinateDegree U.deg (b, i, r) + 0
      simp only [coordinateDegree, hσ, add_zero]
    | Sum.inr a, _, h => by
      obtain rfl := List.mem_singleton.1 h
      exact (add_zero _).symm

variable {U σ} {hσ : ∀ r, U.deg r = joinedDegree c₁ c₂ (σ r)}

omit [Fintype ι] in
/-- The series read in the coordinates of the space, one entry more. -/
theorem insertion_comap_pairCoordinates (x : (U.gaugeData.variables ι).Point)
    (F : List (gluedVariables c₁ c₂ G ι).Point → StateRing) :
    insertion x (comap (pairCoordinates G c₁ c₂ U σ hσ) F) =
      comap (pairCoordinates G c₁ c₂ U σ hσ) (insertion (match x with
        | ⟨Sum.inl y, v⟩ => ⟨Sum.inl (y.1, y.2.1, σ y.2.2), v⟩
        | ⟨Sum.inr a, v⟩ => ⟨Sum.inr a, v⟩) F) := by
  funext l
  obtain ⟨y | a, v⟩ := x <;> exact (comap_cons _ _ _ _).trans (by
    simp only [GradedMap.apply, pairCoordinates, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rfl)

/-- **The restriction to the image is the substitution of the matrix read in the space.** -/
theorem comap_imageMap_eq
    (M : Bool × ι × c.gaugeData.Res → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)
    (F : List (gluedVariables c₁ c₂ G ι).Point → StateRing)
    (l : List (c.gaugeData.variables ι).Point) :
    comap (imageMap G c₁ c₂ c M) F l =
      comap (substitutionMap (W := U) (W' := ResidualSpace.ofBases c)
          fun x z => M x (z.1, z.2.1, σ z.2.2))
        (comap (pairCoordinates G c₁ c₂ U σ hσ) F) l := by
  induction l generalizing F with
  | nil => exact ((comap_nil _ _).trans (comap_nil _ _).symm).trans (comap_nil _ _).symm
  | cons x l ih =>
    rw [comap_cons]
    refine Eq.trans ?_ (comap_cons _ _ _ _).symm
    obtain ⟨x | a, v⟩ := x
    · change ℝ at v
      rw [show (imageMap G c₁ c₂ c M).apply (⟨Sum.inl x, v⟩ : (c.gaugeData.variables ι).Point) =
          (Finset.univ.filter fun y : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) =>
            coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y =
              coordinateDegree c.gaugeData.deg x).toList.map fun y =>
            (⟨Sum.inl y, (M x y * v : ℝ)⟩ : (gluedVariables c₁ c₂ G ι).Point) from
        List.map_map.trans (List.map_congr_left fun _ _ => rfl)]
      erw [substitutionMap_apply_inl (W := U) (W' := ResidualSpace.ofBases c) _ x v]
      simp only [List.map_map, Function.comp_def]
      erw [Finset.sum_map_toList, Finset.sum_map_toList, Finset.sum_filter, Finset.sum_filter]
      refine (Fintype.sum_equiv ((Equiv.refl Bool).prodCongr ((Equiv.refl ι).prodCongr σ))
        _ _ fun z => ?_).symm
      have hd : coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg)
          (z.1, z.2.1, σ z.2.2) = coordinateDegree U.deg z := by
        simp only [coordinateDegree, hσ]
      refine if_congr (by rw [← hd]; rfl) ?_ rfl
      rw [insertion_comap_pairCoordinates]
      exact (ih _).symm
    · refine congrArg (· + (0 : StateRing)) ?_
      show comap _ (insertion (⟨Sum.inr a, v⟩ : (gluedVariables c₁ c₂ G ι).Point) F) l =
        comap _ (insertion (⟨Sum.inr a, v⟩ : (U.gaugeData.variables ι).Point)
          (comap (pairCoordinates G c₁ c₂ U σ hσ) F)) l
      rw [insertion_comap_pairCoordinates]
      exact ih _

/-- **The second derivative read in the space.** -/
theorem comap_pairCoordinates_entryContraction
    (C : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) →
      Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ)
    (F : List (gluedVariables c₁ c₂ G ι).Point → StateRing) :
    comap (pairCoordinates G c₁ c₂ U σ hσ) (entryContraction G c₁ c₂ C F) =
      secondOrder (W := U) (Matrix.of fun y z => C (y.1, y.2.1, σ y.2.2) (z.1, z.2.1, σ z.2.2))
        (comap (pairCoordinates G c₁ c₂ U σ hσ) F) := by
  let e := (Equiv.refl Bool).prodCongr ((Equiv.refl ι).prodCongr σ)
  rw [entryContraction_eq_sum, secondOrder_eq_sum]
  simp only [insertion_comap_pairCoordinates, ← comap_smul, comap_finset_sum]
  refine (Fintype.sum_equiv e _ _ fun y => ?_).symm
  exact Fintype.sum_equiv e _ _ fun z => rfl

end Coordinates

omit [Fintype ι] in
/-- An identification does not mix the components. -/
theorem identificationMatrix_eq_componentMatrix {U : ResidualSpace P}
    (σ : U.Res ≃ c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)
    {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
    {Mw : Bool → (ResidualSpace.ofBases c).Res → U.Res → ℝ}
    (hMw : ∀ (k : Bool) (i : ι) t r,
      identificationMatrix c₁ c₂ c ι Φ (k, i, t) (k, i, σ r) = Mw k t r)
    (x : Bool × ι × c.gaugeData.Res) (z : Bool × ι × U.Res) :
    identificationMatrix c₁ c₂ c ι Φ x (z.1, z.2.1, σ z.2.2) = componentMatrix ι Mw x z := by
  obtain ⟨k, i, t⟩ := x
  obtain ⟨k', j, r⟩ := z
  by_cases h : k = k' ∧ i = j
  · obtain ⟨rfl, rfl⟩ := h
    exact (hMw k i t r).trans (if_pos (show k = k ∧ i = i from ⟨rfl, rfl⟩)).symm
  · refine Eq.trans ?_ (if_neg h).symm
    obtain ⟨p, a⟩ := t
    dsimp only
    generalize σ r = w
    obtain ⟨p', b⟩ | ⟨p', b⟩ := w <;> cases k <;> cases k' <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, not_false_iff]
        at h <;>
      first | rfl | exact dif_neg fun e => h e.1

variable {U : ResidualSpace P} {σ : U.Res ≃ c₁.gaugeData.Res ⊕ c₂.gaugeData.Res}
  (hσ : ∀ r, U.deg r = joinedDegree c₁ c₂ (σ r))

/-- **The average of a witness is, after a change of coordinates, the exponential of a homotopy
contraction along a reduction.** For an identification which is a change `Sh` of the coordinates of
the glued manifold times a reduction `M`. -/
theorem exists_average_of_witness
    (hD : ∀ r s, U.differential r s = chiDifferential G c₁ c₂ (σ r) (σ s))
    {R : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hR : R ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing)
    (hR₂ : ∀ y y', PowerSeries.coeff 0
      (R [residualEntry G c₁ c₂ y, residualEntry G c₁ c₂ y']) = 0)
    (hR₀ : PowerSeries.coeff 0 (R []) ≠ 0)
    (hvan : ∀ K C, ∃ m, VanishesBeyond K C m (comap (pairCoordinates G c₁ c₂ U σ hσ) R))
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}
    (hΨ : IsResidualPushforward G c₁ c₂ c (mul (exp (seamQuadratic G c₁ c₂)) R) Ψ₀) :
    ∃ b₁ b₂ b Φ, IsResidualPairing P₁ b₁ ∧ IsResidualPairing P₂ b₂ ∧ IsResidualPairing P b ∧
      IsCompatibleIdentification G b₁ b₂ b Φ ∧
      ∀ (M : Bool → (ResidualSpace.ofBases c).Res → U.Res → ℝ)
        (Sh Sh' : Bool → (ResidualSpace.ofBases c).Res → (ResidualSpace.ofBases c).Res → ℝ),
        IsResidualReduction U (ResidualSpace.ofBases c) M →
        (∀ k t u, (ResidualSpace.ofBases c).deg u ≠ (ResidualSpace.ofBases c).deg t →
          Sh k t u = 0) →
        (∀ k t v, ∑ u, Sh' k t u * Sh k u v = if t = v then 1 else 0) →
        (∀ (k : Bool) (i : ι) t r, identificationMatrix c₁ c₂ c ι Φ (k, i, t) (k, i, σ r) =
          ∑ u, Sh k t u * M k u r) →
        ∃ (C : Matrix (Bool × ι × U.Res) (Bool × ι × U.Res) ℝ)
          (Ψ : List ((ResidualSpace.ofBases c).gaugeData.variables ι).Point → StateRing),
          IsHomotopyTensor U (ResidualSpace.ofBases c) M C ∧
          Ψ ∈ formalFunctionals ((ResidualSpace.ofBases c).gaugeData.variables ι) StateRing ∧
          (HasDegree 0 (comap (pairCoordinates G c₁ c₂ U σ hσ) R) → HasDegree 0 Ψ) ∧
          (∀ l K, ∀ᶠ N in Filter.atTop, PowerSeries.coeff K (Ψ l) = PowerSeries.coeff K
            (mul (exp (ResidualSpace.ofBases c).residualAction)
              (comap (substitutionMap (componentMatrix ι M))
                (contractionExp C N (comap (pairCoordinates G c₁ c₂ U σ hσ) R))) l)) ∧
          Ψ₀ = comap (substitutionMap (componentMatrix ι Sh)) Ψ := by
  obtain ⟨b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, m, de, e, f, q, hdeg, horth, hdual, hspan, hq, hdet,
    hexp⟩ := exists_frame_of_isResidualPushforward_factor G c₁ c₂ c hR₂ hR₀ hΨ
  refine ⟨b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, fun M Sh Sh' hM hSh hinv hMw => ?_⟩
  let W' := ResidualSpace.ofBases c
  let E := (Equiv.refl Bool).prodCongr ((Equiv.refl ι).prodCongr σ)
  let eU : Fin m → Bool × ι × U.Res → ℝ := fun r y => e r (E y)
  let fU : Fin m → Bool × ι × U.Res → ℝ := fun r y => f r (E y)
  let Mw : Bool → W'.Res → U.Res → ℝ := fun k t r => ∑ u, Sh k t u * M k u r
  have hident := identificationMatrix_eq_componentMatrix c₁ c₂ c (Mw := Mw) σ hMw
  have hcd : ∀ y, coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (E y) =
      coordinateDegree U.deg y := fun y => by
    show coordinateDegree _ (y.1, y.2.1, σ y.2.2) = _
    simp only [coordinateDegree, hσ]
  have hpair : ∀ v w, coordinatePairing n U.deg (fun y => v (E y)) (fun y => w (E y)) =
      coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) v w := fun v w => by
    refine Finset.sum_congr rfl fun i _ => Fintype.sum_equiv σ _ _ fun r => ?_
    rw [hσ]
    rfl
  have hdegU : ∀ r y, (coordinateDegree U.deg y ≠ de r → eU r y = 0) ∧
      (coordinateDegree U.deg y ≠ -1 - de r → fU r y = 0) := fun r y => by
    rw [← hcd]
    exact hdeg r (E y)
  -- the rows of `M` are combinations of those of the identification
  have hrow : ∀ x, componentMatrix ι M x =
      ∑ v, componentMatrix ι Sh' x v • fun y => identificationMatrix c₁ c₂ c ι Φ v (E y) := by
    intro x
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun v _ => congrArg (_ * ·) (hident v y)).symm
    erw [sum_componentMatrix_mul]
    refine congrArg (fun A => componentMatrix ι A x y) (funext fun k => funext fun t => funext
      fun r => ?_)
    simp only [Mw, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, hinv, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  have horthU : ∀ r x, coordinatePairing n U.deg (eU r) (componentMatrix ι M x) = 0 ∧
      coordinatePairing n U.deg (fU r) (componentMatrix ι M x) = 0 := by
    intro r x
    constructor <;>
      · rw [hrow]
        show pairingForm U.deg n _ _ = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [map_smul]
        refine smul_eq_zero_of_right _ ((hpair _ _).trans ?_)
        first
        | exact (horth r v).1
        | exact (horth r v).2
  have hdualU : ∀ r s, coordinatePairing n U.deg (eU r) (eU s) = 0 ∧
      coordinatePairing n U.deg (eU r) (fU s) = if r = s then 1 else 0 := fun r s =>
    ⟨(hpair _ _).trans (hdual r s).1, (hpair _ _).trans (hdual r s).2⟩
  have hMdeg : ∀ x y, coordinateDegree U.deg y ≠ coordinateDegree W'.deg x →
      componentMatrix ι M x y = 0 := fun x y h => componentMatrix_eq_zero hM.1 h
  have hind : LinearIndependent ℝ (componentMatrix ι M) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    have hx := congrArg (pairingForm U.deg n (componentMatrix ι M (!x.1, x.2))) hg
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hx
    rw [Finset.sum_eq_single x] at hx
    · refine (mul_eq_zero.1 hx).resolve_right ?_
      show coordinatePairing n U.deg _ _ ≠ 0
      rw [coordinatePairing_image hM]
      simp [pairingMatrix, pairingSign, koszulSign]
    · intro y _ hy
      refine mul_eq_zero_of_right _ ((coordinatePairing_image hM _ _).trans ?_)
      simp only [pairingMatrix, Matrix.of_apply, Bool.not_not, Prod.mk.eta]
      exact if_neg hy
    · exact fun h => absurd (Finset.mem_univ _) h
  have hspanU : Submodule.span ℝ
      (Set.range (componentMatrix ι M) ∪ Set.range eU ∪ Set.range fU) = ⊤ := by
    let L : (Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ) →ₗ[ℝ]
        Bool × ι × U.Res → ℝ := LinearMap.funLeft ℝ ℝ E
    have hsurj : LinearMap.range L = ⊤ :=
      LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective _ _ _ E.injective)
    rw [eq_top_iff, ← hsurj, ← Submodule.map_top, ← hspan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨v, (⟨x, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩, rfl⟩
    · have hx : L (identificationMatrix c₁ c₂ c ι Φ x) =
          ∑ u, componentMatrix ι Sh x u • componentMatrix ι M u := funext fun y => by
        refine (hident x y).trans ?_
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact (sum_componentMatrix_mul Sh M x y).symm
      rw [SetLike.mem_coe, hx]
      exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inl (Or.inl ⟨u, rfl⟩)))
    · exact Submodule.subset_span (Or.inl (Or.inr ⟨r, rfl⟩))
    · exact Submodule.subset_span (Or.inr ⟨r, rfl⟩)
  obtain ⟨τ, -⟩ := GluedState.exists_matching_frame hind hMdeg hdegU horthU hdualU hspanU
  -- the tensor
  have hact : ∀ r s, actionValue U (eU r) (eU s) = q r s := fun r s => by
    rw [hq]
    refine Fintype.sum_equiv E _ _ fun y => Fintype.sum_equiv E _ _ fun z => ?_
    rw [actionCoefficient_eq_seamMatrix G c₁ c₂ U σ (fun r => (hσ r).symm) hD]
    rfl
  have hq₀ : ∀ r s, de r + de s ≠ 0 → q r s = 0 := fun r s h => by
    rw [hq]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun y' _ => ?_
    by_cases hy : coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y = de r
    swap; · simp [(hdeg r y).1 hy]
    by_cases hy' : coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y' = de s
    swap; · simp [(hdeg s y').1 hy']
    rw [GluedState.seamMatrix_eq_zero_of_degree G c₁ c₂ (by rw [hy, hy']; exact h), mul_zero]
  set C := contractionTensor eU q
  have hC : IsHomotopyTensor U W' M C :=
    isHomotopyTensor_contractionTensor hM τ hdegU horthU hdualU hdet hq₀ hact
  have hCeq : Matrix.of (fun y z => lineTensor c₁ c₂ e q (E y) (E z)) = C := by
    ext y z
    simp only [C, contractionTensor_apply, Matrix.of_apply, lineTensor, mul_assoc, eU]
  -- the limit
  set X := comap (pairCoordinates G c₁ c₂ U σ hσ) R
  have hX : X ∈ formalFunctionals (U.gaugeData.variables ι) StateRing := comap_mem _ hR
  set S := substitutionMap (componentMatrix ι M)
  set H := substitutionMap (W := W') (W' := W') (componentMatrix ι Sh)
  obtain ⟨Ψ, hlim, hmem, hdeg₀, -⟩ := exists_stable_limit (fun N => comap S (contractionExp C N X))
    ((eventuallyAgree_contractionExp_succ hvan C).comap S
      (variableWeight_le_of_mem_apply_substitutionMap _))
  have hexpmem : ∀ N, contractionExp C N X ∈ formalFunctionals (U.gaugeData.variables ι)
      StateRing := fun N =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (iterate_scaledContraction_mem hX j)
  have hzero : exp (W'.residualAction : List (W'.gaugeData.variables ι).Point → StateRing) =
      one := by
    have h0 : (W'.residualAction : List (W'.gaugeData.variables ι).Point → StateRing) = 0 :=
      funext fun l => residualAction_ofBases_eq_zero c l
    rw [h0, exp_zero']
  refine ⟨C, Ψ, hC, hmem fun N => comap_mem _ (hexpmem N),
    fun h0 => hdeg₀ _ fun N l hl => List.sum_eq_zero fun x hx => ?_, fun l K => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    exact hasDegree_contractionExp hC.homogeneous h0 N k
      (by rw [listDegree_of_mem_choices _ hk]; exact hl)
  · refine (hlim.apply l K).mono fun N hN => hN.trans ?_
    rw [hzero]
    exact congrArg _ (congrFun (one_mul' _).symm l)
  -- the average
  refine funext fun (l : List (W'.gaugeData.variables ι).Point) => ?_
  refine PowerSeries.ext fun K => ?_
  have hj : ∀ j, comap (imageMap G c₁ c₂ c (identificationMatrix c₁ c₂ c ι Φ))
      ((entryContraction G c₁ c₂ (lineTensor c₁ c₂ e q))^[j] R) l =
      comap (substitutionMap (componentMatrix ι Mw)) ((secondOrder C)^[j] X) l := by
    intro j
    refine (comap_imageMap_eq G c₁ c₂ c (hσ := hσ) _ _ l).trans ?_
    refine congrArg₂ (fun (A : Bool × ι × W'.Res → Bool × ι × U.Res → ℝ) Y =>
      comap (substitutionMap (W := U) (W' := W') A) Y l) (funext₂ hident) ?_
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [Function.iterate_succ_apply']
      rw [comap_pairCoordinates_entryContraction, ih]
      exact congrArg (secondOrder · _) hCeq
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, ∀ j ≥ N₀, PowerSeries.coeff K
      (comap (substitutionMap (componentMatrix ι Mw)) ((secondOrder C)^[j] X) l) = 0 := by
    obtain ⟨m', hm'⟩ := hvan K (l.map variableWeight).sum
    refine ⟨m', fun j hj' => ?_⟩
    have hit : ∀ j, VanishesBeyond K (l.map variableWeight).sum (m' - 2 * j)
        ((secondOrder C)^[j] X) := by
      intro j
      induction j with
      | zero => simpa using hm'
      | succ j ih =>
        rw [Function.iterate_succ_apply', show m' - 2 * (j + 1) = m' - 2 * j - 2 by omega]
        exact ih.secondOrder C
    simp only [comap, map_list_sum, List.map_map]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
    have h := (show m' - 2 * j = 0 by omega) ▸ hit j
    exact (h.eq_zero (sum_map_le_of_mem_choices _
      (variableWeight_le_of_mem_apply_substitutionMap _) hk) K le_rfl).trans (map_zero _)
  have hev : ∀ᶠ N in Filter.atTop, ∀ k ∈ {k | k ∈ H.choices l},
      PowerSeries.coeff K (Ψ k) = PowerSeries.coeff K (comap S (contractionExp C N X) k) :=
    (List.finite_toSet _).eventually_all.2 fun k _ => hlim.apply k K
  obtain ⟨N, hN, hNge⟩ := (hev.and (Filter.eventually_ge_atTop N₀)).exists
  rw [coeff_eq_finsum_entryContraction G c₁ c₂ c _ (fun r y => (hdeg r y).1) hR hexp l K]
  simp only [hj]
  rw [finsum_eq_finsetSum_of_support_subset _ (s := Finset.range N) fun j hj' => by
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hj' (mul_eq_zero_of_right _ (hN₀ j (by omega)))]
  have hrhs : PowerSeries.coeff K (comap H Ψ l) =
      PowerSeries.coeff K (comap H (comap S (contractionExp C N X)) l) := by
    simp only [comap, map_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun k hk => hN k hk)
  rw [hrhs, comap_substitutionMap_substitutionMap (fun x u => componentMatrix_eq_zero hSh)
    hMdeg (hexpmem N),
    show (fun x y => ∑ u, componentMatrix ι Sh x u * componentMatrix ι M u y) =
      componentMatrix ι Mw from funext₂ fun x y => sum_componentMatrix_mul Sh M x y]
  simp only [contractionExp, comap_finset_sum, comap_smul, Finset.sum_apply, map_sum,
    Pi.smul_apply, smul_eq_mul, iterate_scaledContraction_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← wickCoefficient_eq, wickCoefficient, constantCoefficient,
    PowerSeries.coeff_C_mul]

end QuantisationTheory.BVBFV
