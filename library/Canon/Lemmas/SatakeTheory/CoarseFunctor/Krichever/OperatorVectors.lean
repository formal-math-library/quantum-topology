import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.OperatorJets
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PointFibre
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.UniformizerCoordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.OperatorExtension

/-!
# The fibre of the differential operators at a point of a curve

Let `W` be an affine open around a rational point `x` of a smooth curve and `s` a function on `W`
that is a uniformiser at `x`.  The fibre at `x` of the D-module of operators on `W` has a basis, the
divided powers of the derivation with respect to `s`.  An operator `P` acts on it from the right by
the coefficients of the power series of the functions `P (s ^ b)`.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.seriesAt`: the power series of the functions on `W`.
* `SatakeTheory.CoarseFunctor.exists_fibreBasis`: the basis of the fibre.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands Opposite
open DerivedGeometry.SmoothCrystals (openOperatorsEquiv openOperatorsEquiv_mulOn)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open Point (point)

attribute [local instance] DerivedGeometry.sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {x : point k ⟶ X}
  {W U : X.left.Opens} {hx : ratPointImage x ∈ W} {s : Γ(X.left, W)}

section Series

/-- The constant term of the power series of a function is its value at the point. -/
theorem constantCoeff_expansion {t : X.left.presheaf.stalk (ratPointImage x)}
    (ht : IsUniformizerAt x t) (f) :
    PowerSeries.constantCoeff (ht.expansion f) = Scheme.stalkClosedPointTo x.left f := by
  let := (constantsToStalk X (ratPointImage x)).hom.toAlgebra
  refine (PowerSeries.coeff_zero_eq_constantCoeff_apply _).symm.trans ?_
  change PowerSeries.coeff 0 (AlgHom.expansionSeries _ t _ f) = _
  rw [AlgHom.expansionSeries, PowerSeries.coeff_mk]
  rfl

variable (hs : IsUniformizerAt x (X.left.presheaf.germ W _ hx s))

/-- The power series of the functions near a point. -/
def seriesAt : Γ(X.left, W) →+* PowerSeries k :=
  hs.expansion.comp (X.left.presheaf.germ W _ hx).hom

/-- The power series of the functions on a smaller open. -/
def smallSeries (hxU : ratPointImage x ∈ U) : Γ(X.left, W ⊓ U) →ₐ[k] PowerSeries k :=
  { hs.expansion.comp (X.left.presheaf.germ (W ⊓ U) _ ⟨hx, hxU⟩).hom with
    commutes' := fun a => (congrArg hs.expansion (germ_sectionsHom (U := W ⊓ U) ⟨hx, hxU⟩ a)).trans
      congr($(hs.constantsToStalk_comp_expansion) a) }

theorem smallSeries_restrictSections (hxU : ratPointImage x ∈ U) (a : Γ(X.left, W)) :
    smallSeries hs hxU (restrictSections X inf_le_left a) = seriesAt hs a :=
  congrArg hs.expansion (TopCat.Presheaf.germ_res_apply _ _ _ _ _)

theorem constantCoeff_smallSeries (hxU : ratPointImage x ∈ U) (a : Γ(X.left, U)) :
    PowerSeries.constantCoeff (smallSeries hs hxU (restrictSections X inf_le_right a)) =
      Scheme.stalkClosedPointTo x.left (X.left.presheaf.germ U _ hxU a) :=
  (constantCoeff_expansion hs _).trans (congrArg (Scheme.stalkClosedPointTo x.left)
    (TopCat.Presheaf.germ_res_apply _ _ _ _ _))

theorem smallSeries_restrictSections_self (hxU : ratPointImage x ∈ U) :
    smallSeries hs hxU (restrictSections X inf_le_left s) = PowerSeries.X :=
  (smallSeries_restrictSections hs hxU s).trans hs.expansion_self

end Series

variable [CharZero k] [Smooth X.hom] [X.left.IsSeparated] (hW : IsAffineOpen W)

/-- Functions act on the extension of the operators by multiplication from the left. -/
theorem functionSMul_extendOperators (a : Γ(X.left, U)) (Q : differentialOperatorsOn X (W ⊓ U)) :
    functionSMul (extendOperators hW).obj a (Q : OperatorsOn (W ⊓ U)) =
      mulOn X (W ⊓ U) (restrictSections X inf_le_right a) * Q :=
  congrArg (fun P : differentialOperatorsOn X (W ⊓ U) => P * Q)
    (restrictOperators_mulOn inf_le_right a)

/-- Multiplication by an operator from the right, on sections. -/
theorem timesOperator_app (P : differentialOperatorsOn X W)
    (Q : differentialOperatorsOn X (W ⊓ U)) :
    (timesOperator hW hW le_rfl P).hom.val.app (op U) (Q : OperatorsOn (W ⊓ U)) =
      Q * restrictOperators X inf_le_left P :=
  congrArg (fun R : differentialOperatorsOn X (W ⊓ U) => R * restrictOperators X inf_le_left P)
    (ringRes_self (R := differentialOperatorSheaf X) Q)

/-- The action of operators on a function, on sections. -/
theorem timesSectionHom_app (a : Γ(X.left, W)) (Q : differentialOperatorsOn X (W ⊓ U)) :
    (timesSectionHom hW hW le_rfl (M := DModule.structureSheaf X) a).hom.val.app (op U)
        (Q : OperatorsOn (W ⊓ U)) =
      (Q.1 ⟨W ⊓ U, le_rfl⟩ (restrictSections X inf_le_left a) : Γ(X.left, W ⊓ U)) :=
  congrArg (fun R : differentialOperatorsOn X (W ⊓ U) =>
      R.1 ⟨W ⊓ U, le_rfl⟩ (restrictSections X inf_le_left a))
    (ringRes_self (R := differentialOperatorSheaf X) Q)

variable (hxU : ratPointImage x ∈ U)

/-- The maps to the fibre of the operators on an affine open that are given by operators near the
point. -/
def operatorSection : differentialOperatorsOn X (W ⊓ U) →+
    (DModule.structureSheaf (point k) ⟶ (transferDModule x).obj (extendOperators hW)) :=
  fibreSection hxU (extendOperators hW)

/-- Functions near the point act through their values. -/
theorem operatorSection_mulOn_mul (a : Γ(X.left, U)) (Q : differentialOperatorsOn X (W ⊓ U)) :
    operatorSection hW hxU (mulOn X (W ⊓ U) (restrictSections X inf_le_right a) * Q) =
      Scheme.stalkClosedPointTo x.left (X.left.presheaf.germ U _ hxU a) •
        operatorSection hW hxU Q :=
  (congrArg (fibreSection hxU (extendOperators hW))
    (functionSMul_extendOperators hW a Q).symm).trans
      (fibreSection_functionSMul hxU (extendOperators hW) a Q)

/-- Operators act from the right. -/
theorem operatorSection_map (P : differentialOperatorsOn X W)
    (Q : differentialOperatorsOn X (W ⊓ U)) :
    operatorSection hW hxU Q ≫ (transferDModule x).map (timesOperator hW hW le_rfl P) =
      operatorSection hW hxU (Q * restrictOperators X inf_le_left P) :=
  (fibreSection_map hxU (timesOperator hW hW le_rfl P) Q).trans
    (congrArg (fibreSection hxU (extendOperators hW)) (timesOperator_app hW P Q))

/-- Operators act on functions. -/
theorem operatorSection_map_timesSectionHom (a : Γ(X.left, W))
    (Q : differentialOperatorsOn X (W ⊓ U)) :
    operatorSection hW hxU Q ≫ (transferDModule x).map (timesSectionHom hW hW le_rfl
        (M := DModule.structureSheaf X) a) =
      fibreSection hxU ((extendAffine hW).obj (DModule.structureSheaf X))
        (Q.1 ⟨W ⊓ U, le_rfl⟩ (restrictSections X inf_le_left a) : Γ(X.left, W ⊓ U)) :=
  (fibreSection_map hxU (timesSectionHom hW hW le_rfl (M := DModule.structureSheaf X) a) Q).trans
    (congrArg (fibreSection hxU ((extendAffine hW).obj (DModule.structureSheaf X)))
      (timesSectionHom_app hW a Q))

omit [Smooth X.hom] [X.left.IsSeparated] [CharZero k] in
theorem id_structureSheaf_point_ne_zero : 𝟙 (DModule.structureSheaf (point k)) ≠ 0 := fun h => by
  have h₁ : (1 : Γ((point k).left, ⊤)) = 0 := congrArg
    (fun φ : DModule.structureSheaf (point k) ⟶ _ => Point.sectionOfHom φ.hom) h
  exact one_ne_zero (Point.algebraMap_top_bijective.1 (by rw [map_one, map_zero, h₁]) : (1 : k) = 0)

/-- A function gives the zero map to the fibre of the functions if it vanishes at the point. -/
theorem fibreSection_eq_zero_iff (hU : IsAffineOpen U) (hUW : U ≤ W) (f : Γ(X.left, W ⊓ U)) :
    fibreSection hxU ((extendAffine hW).obj (DModule.structureSheaf X)) f = 0 ↔
      Scheme.stalkClosedPointTo x.left (X.left.presheaf.germ (W ⊓ U) _ ⟨hUW hxU, hxU⟩ f) = 0 := by
  let M := (extendAffine hW).obj (DModule.structureSheaf X)
  let ε : Γ(X.left, W ⊓ U) →+* k := (Scheme.stalkClosedPointTo x.left).hom.comp
    (X.left.presheaf.germ (W ⊓ U) _ ⟨hUW hxU, hxU⟩).hom
  let F : Γ(X.left, W ⊓ U) →+ (DModule.structureSheaf (point k) ⟶ (transferDModule x).obj M) :=
    fibreSection hxU M
  have hF (a : Γ(X.left, U)) (f : Γ(X.left, W ⊓ U)) :
      F (restrictSections X inf_le_right a * f) =
        Scheme.stalkClosedPointTo x.left (X.left.presheaf.germ U _ hxU a) • F f :=
    fibreSection_functionSMul hxU M a f
  have hε (a : Γ(X.left, U)) : ε (restrictSections X inf_le_right a) =
      Scheme.stalkClosedPointTo x.left (X.left.presheaf.germ U _ hxU a) :=
    congrArg (Scheme.stalkClosedPointTo x.left) (TopCat.Presheaf.germ_res_apply _ _ _ _ _)
  change F f = 0 ↔ ε f = 0
  constructor
  · intro h
    let w : Γ(X.left, W ⊓ U) →+
        (DModule.structureSheaf (point k) ⟶ DModule.structureSheaf (point k)) :=
      (LinearMap.toSpanSingleton k _ (𝟙 _)).toAddMonoidHom.comp ε.toAddMonoidHom
    have hw (a : Γ(X.left, U)) (f : Γ(X.left, W ⊓ U)) : w (restrictSections X inf_le_right a * f) =
        Scheme.stalkClosedPointTo x.left (X.left.presheaf.germ U _ hxU a) • w f := by
      rw [← hε]
      exact (congrArg (· • 𝟙 (DModule.structureSheaf (point k))) (map_mul ε _ _)).trans
        (mul_smul _ _ _)
    obtain ⟨g, hg, -⟩ := existsUnique_fibreSection_comp hxU hU M w hw
    have h' : ε f • 𝟙 (DModule.structureSheaf (point k)) = 0 :=
      (hg f).symm.trans ((congrArg (· ≫ g) h).trans zero_comp)
    exact (smul_eq_zero.1 h').resolve_right id_structureSheaf_point_ne_zero
  · intro h
    let a : Γ(X.left, U) := restrictSections X (le_inf hUW le_rfl) f
    have ha : restrictSections X inf_le_right a = f :=
      (restrictSections_restrictSections _ _ _ _).trans (restrictSections_self _ _ _)
    rw [← ha, ← mul_one (restrictSections X inf_le_right a), hF, ← hε, ha, h, zero_smul]

section Chart

variable (hs : IsUniformizerAt x (X.left.presheaf.germ W _ hx s)) (hU : IsAffineOpen U)
  (hUW : U ≤ W) (hV : IsAffineOpen (W ⊓ U)) (c : CoordinateSystem k Γ(X.left, W ⊓ U) (Fin 1))
  (hc : c.coord 0 = restrictSections X inf_le_left s)

/-- The maps to the fibre of the operators given by the divided powers. -/
def fibreVector (j : ℕ) :
    DModule.structureSheaf (point k) ⟶ (transferDModule x).obj (extendOperators hW) :=
  operatorSection hW hxU ((openOperatorsEquiv hV).symm (dividedPower c j))

omit [CharZero k] [Smooth X.hom] [X.left.IsSeparated] in
include hc in
theorem smallSeries_coord : smallSeries hs hxU (c.coord 0) = PowerSeries.X := by
  rw [hc, smallSeries_restrictSections_self]

include hUW in
/-- The divided powers span the fibre. -/
theorem operatorSection_eq_linearCombination (Q : differentialOperatorsOn X (W ⊓ U)) :
    operatorSection hW hxU Q = Finsupp.linearCombination k (fibreVector hW hxU hV c)
      (operatorJet c _ (smallSeries_coord hxU hs c hc) (openOperatorsEquiv hV Q)) := by
  let v : differentialOperators k Γ(X.left, W ⊓ U) →+ _ :=
    (operatorSection hW hxU).comp (openOperatorsEquiv hV).symm.toAddEquiv.toAddMonoidHom
  have hv' (Q) : v (openOperatorsEquiv hV Q) = operatorSection hW hxU Q :=
    congrArg (operatorSection hW hxU) ((openOperatorsEquiv hV).symm_apply_apply Q)
  have hv (a : Γ(X.left, W ⊓ U)) (Q) : v (mulOperator a * Q) =
      PowerSeries.constantCoeff (smallSeries hs hxU a) • v Q := by
    obtain ⟨a, rfl⟩ : ∃ a' : Γ(X.left, U), restrictSections X inf_le_right a' = a :=
      ⟨restrictSections X (le_inf hUW le_rfl) a, (restrictSections_restrictSections _ _ _ _).trans
        (restrictSections_self _ _ _)⟩
    obtain ⟨Q, rfl⟩ := (openOperatorsEquiv hV).surjective Q
    rw [← openOperatorsEquiv_mulOn hV, ← map_mul, hv', hv', operatorSection_mulOn_mul,
      constantCoeff_smallSeries]
  exact (hv' Q).symm.trans
    (eq_linearCombination_operatorJet c _ (smallSeries_coord hxU hs c hc) v hv _)

include hs hU hUW hc in
/-- The divided powers are a basis of the fibre. -/
theorem bijective_fibreVector_comp (Q : DModule (point k)) : Function.Bijective
    fun (g : (transferDModule x).obj (extendOperators hW) ⟶ Q) j =>
      fibreVector hW hxU hV c j ≫ g := by
  have hsum := operatorSection_eq_linearCombination hW hxU hs hUW hV c hc
  refine ⟨fun g g' h => fibre_hom_ext hxU hU _ fun m => ?_, fun φ => ?_⟩
  · have h' (m : differentialOperatorsOn X (W ⊓ U)) :
        operatorSection hW hxU m ≫ g = operatorSection hW hxU m ≫ g' := by
      rw [hsum]
      refine (Finsupp.apply_linearCombination k (Linear.rightComp k _ g) _ _).trans
        (Eq.trans ?_ (Finsupp.apply_linearCombination k (Linear.rightComp k _ g') _ _).symm)
      exact congrArg (fun f => Finsupp.linearCombination k f _) h
    exact h' m
  · let w : differentialOperatorsOn X (W ⊓ U) →+ (DModule.structureSheaf (point k) ⟶ Q) :=
      (Finsupp.linearCombination k φ).toAddMonoidHom.comp
        ((AddMonoidHom.mk' _ (operatorJet_add c _ (smallSeries_coord hxU hs c hc))).comp
          (openOperatorsEquiv hV).toAddEquiv.toAddMonoidHom)
    have hw (a : Γ(X.left, U)) (P : differentialOperatorsOn X (W ⊓ U)) :
        w (mulOn X (W ⊓ U) (restrictSections X inf_le_right a) * P) =
          Scheme.stalkClosedPointTo x.left (X.left.presheaf.germ U _ hxU a) • w P := by
      change Finsupp.linearCombination k φ (operatorJet c _ (smallSeries_coord hxU hs c hc)
        (openOperatorsEquiv hV _)) = _
      rw [map_mul, openOperatorsEquiv_mulOn, operatorJet_mulOperator_mul, map_smul,
        constantCoeff_smallSeries]
      rfl
    obtain ⟨g, hg, -⟩ := existsUnique_fibreSection_comp hxU hU (extendOperators hW) w fun a m =>
      (congrArg w (functionSMul_extendOperators hW a m)).trans (hw a m)
    refine ⟨g, funext fun j => (hg _).trans ?_⟩
    change Finsupp.linearCombination k φ (operatorJet c _ (smallSeries_coord hxU hs c hc)
      (openOperatorsEquiv hV ((openOperatorsEquiv hV).symm (dividedPower c j)))) = φ j
    rw [AlgEquiv.apply_symm_apply, operatorJet_dividedPower, Finsupp.linearCombination_single,
      one_smul]

include hUW hc in
/-- Operators act on the fibre from the right by the coefficients of the functions `P (s ^ b)`. -/
theorem fibreVector_map (P : differentialOperatorsOn X W) {j N : ℕ}
    (hN : ∀ b ≥ N, (seriesAt hs (P.1 ⟨W, le_rfl⟩ (s ^ b))).coeff j = 0) :
    fibreVector hW hxU hV c j ≫ (transferDModule x).map (timesOperator hW hW le_rfl P) =
      ∑ b ∈ Finset.range N,
        (seriesAt hs (P.1 ⟨W, le_rfl⟩ (s ^ b))).coeff j • fibreVector hW hxU hV c b := by
  have h (b : ℕ) : operatorJet c _ (smallSeries_coord hxU hs c hc) (openOperatorsEquiv hV
      ((openOperatorsEquiv hV).symm (dividedPower c j) * restrictOperators X inf_le_left P)) b =
        (seriesAt hs (P.1 ⟨W, le_rfl⟩ (s ^ b))).coeff j := by
    rw [map_mul, AlgEquiv.apply_symm_apply, operatorJet_dividedPower_mul,
      ← smallSeries_restrictSections hs hxU, hc, ← map_pow]
    exact congrArg (fun a => PowerSeries.coeff j (smallSeries hs hxU a))
      (P.2.1 ⟨W, le_rfl⟩ ⟨W ⊓ U, inf_le_left⟩ inf_le_left (s ^ b)).symm
  rw [fibreVector, operatorSection_map, operatorSection_eq_linearCombination hW hxU hs hUW hV c hc,
    Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (s := Finset.range N)]
  · exact Finset.sum_congr rfl fun b _ => congrArg (· • fibreVector hW hxU hV c b) (h b)
  · intro b hb
    by_contra h'
    exact Finsupp.mem_support_iff.1 hb ((h b).trans (hN b (not_lt.1 (Finset.mem_range.not.1 h'))))
  · exact fun _ _ => zero_smul _ _

include hs hU hUW hc in
/-- The operators of positive order vanish on constants. -/
theorem fibreVector_map_eq_zero_iff (j : ℕ) :
    fibreVector hW hxU hV c j ≫ (transferDModule x).map (timesSectionHom hW hW le_rfl
      (M := DModule.structureSheaf X) (1 : Γ(X.left, W))) = 0 ↔ j ≠ 0 := by
  have h (D : differentialOperatorsOn X (W ⊓ U)) :
      D.1 ⟨W ⊓ U, le_rfl⟩ 1 = (openOperatorsEquiv hV D : Module.End k _) 1 := rfl
  rw [fibreVector, operatorSection_map_timesSectionHom, fibreSection_eq_zero_iff hW hxU hU hUW,
    map_one, h, AlgEquiv.apply_symm_apply]
  refine (Eq.congr_left ((constantCoeff_expansion hs _).symm.trans
    (constantCoeff_dividedPower c _ (smallSeries_coord hxU hs c hc) j 1))).trans ?_
  rw [map_one, PowerSeries.coeff_one]
  simp

end Chart

/-- **The fibre of the operators at a point of a curve.** -/
theorem exists_fibreBasis [SmoothOfRelativeDimension 1 X.hom]
    (hs : IsUniformizerAt x (X.left.presheaf.germ W _ hx s)) :
    ∃ δ : ℕ → (DModule.structureSheaf (point k) ⟶ (transferDModule x).obj (extendOperators hW)),
      (∀ Q : DModule (point k), Function.Bijective
        fun (g : (transferDModule x).obj (extendOperators hW) ⟶ Q) j => δ j ≫ g) ∧
      (∀ (P : OperatorsOn W) (j N : ℕ),
        (∀ b ≥ N, (seriesAt hs (P.1 ⟨W, le_rfl⟩ (s ^ b))).coeff j = 0) →
        δ j ≫ (transferDModule x).map (timesOperator hW hW le_rfl P) =
          ∑ b ∈ Finset.range N, (seriesAt hs (P.1 ⟨W, le_rfl⟩ (s ^ b))).coeff j • δ b) ∧
      ∀ j, δ j ≫ (transferDModule x).map (timesSectionHom hW hW le_rfl
        (M := DModule.structureSheaf X) (1 : Γ(X.left, W))) = 0 ↔ j ≠ 0 := by
  obtain ⟨U, hUW, hxU, hU, hc⟩ := exists_coordinateSystem_of_isUniformizerAt hs
  have hVU : W ⊓ U = U := inf_eq_right.2 hUW
  have h (T : X.left.Opens) (hT : T = U) (hTW : T ≤ W) :
      ∃ c : CoordinateSystem k Γ(X.left, T) (Fin 1), c.coord 0 = restrictSections X hTW s := by
    subst hT
    exact hc
  obtain ⟨c, hc⟩ := h _ hVU inf_le_left
  have hV : IsAffineOpen (W ⊓ U) := by rwa [hVU]
  exact ⟨fibreVector hW hxU hV c, bijective_fibreVector_comp hW hxU hs hU hUW hV c hc,
    fun P _ _ hN => fibreVector_map hW hxU hs hUW hV c hc P hN,
    fibreVector_map_eq_zero_iff hW hxU hs hU hUW hV c hc⟩

end SatakeTheory.CoarseFunctor

end
