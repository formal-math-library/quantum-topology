import Canon.Lemmas.WFoam.Classify.Correspondence
import Canon.Lemmas.WFoam.Translate.Conjugate
import Canon.Lemmas.WFoam.Wen.Equations

/-!
# Expansions of w-tangled foams give even solutions

The series of the vertex and of the cap of a group-like, v-small homomorphic expansion of
w-tangled foams satisfy R4, unitarity and the cap equation, so the expansion corresponds to a
solution of the Kashiwara–Vergne problem with its Duflo function. A derivation has only one
Duflo function, so the series of the value on the cap is determined in the degrees `k ≥ 2`, and
the cap being its own wenjugate makes this function even. With the value of the wen given, the
solution determines the expansion. This is one direction of Theorem 4.8 of Bar-Natan and
Dancso, *Finite type invariants of w-knotted objects II*.

## Main results

* `WFoamB.IsHomomorphicExpansion.exists_corresponds_solution`.
* `WFoamB.IsHomomorphicExpansion.coeff_smul_eq_two_smul_component`.
* `WFoamB.Corresponds.right_unique_wTF`, `WFoamB.Corresponds.left_unique_wTF`.
-/

open GradedCompletion (component exp)
open KV KV.Ass

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace FoamValue

variable {K : Type*} [Field K]

namespace ArrowSpace

/-- Placing on the capped strand is placing on one capped parallel strand. -/
theorem capPlace_eq_strandsPlace (K : Type*) [Field K] (o : Bool) :
    capPlace K o = strandsPlace K o 1 true := by
  refine ArrowAlgebra.hom_ext fun D => ?_
  rw [capPlace_of, strandsPlace_of, CappedStrand.cappedWord_eq_place]
  exact congrArg (of K o) (congrArg₂ (StrandDiagram.place · · D) (by decide)
    (funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl))

/-- Two families with the same value on the wen agree there. -/
theorem eq_on_wen_of_isWenValue
    {Z Z' : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m} {W : Series K 1}
    (h : IsWenValue K Z W) (h' : IsWenValue K Z' W) :
    Z _ (wTF.gen (Sum.inr ())).2 = Z' _ (wTF.gen (Sum.inr ())).2 := by
  funext m
  obtain ⟨x, e, hy⟩ := h m
  obtain ⟨x', e', hy'⟩ := h' m
  refine Subtype.ext (hy.symm.trans (Eq.trans ?_ hy'))
  exact congrArg (placeMap K false WFoamB.wen ![End.tangle 0] (by decide) (by decide) (by decide))
    (e.trans e'.symm)

end ArrowSpace

variable [CharZero K]

namespace IsHomomorphicExpansion

variable {Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m}
  (hZ : IsHomomorphicExpansion K Z) (hg : ∀ α x, ArrowSpace.IsGroupLike K false (Z α x))

include hZ hg

omit hZ in
/-- The value on the cap is the exponential of wheels. -/
theorem exists_isPlacedOnStrands_capValue :
    ∃ g : Ass K (Fin 1), IsPlacedOnStrands K false true (Function.Embedding.refl (Fin 1))
      (exp (wheelsOfTr (tr.mk g))) (capValue K false Z) :=
  (hg (capGen false).1 (capGen false).2).exists_isPlacedOnStrands_exp_wheelSum_of_le fun m =>
    (part_cap_le_map_capPlace_wen K m).trans_eq
      (congrArg (Submodule.map · (degreePart K 1 m)) (capPlace_eq_strandsPlace K false))

/-- The vertex and cap series satisfy the equations R4, unitarity and the cap equation. -/
theorem series_equations (b : tr K (Fin 2)) (D : tder K 2) (g : Ass K (Fin 1))
    (hV : IsVertexValue K false Z (exp (wheelsOfTr b + upper D 0)))
    (hC : IsPlacedOnStrands K false true (Function.Embedding.refl (Fin 1))
      (exp (wheelsOfTr (tr.mk g))) (capValue K false Z)) :
    IsVertexSeries (exp (wheelsOfTr b + upper D 0)) ∧
      IsCapSeries (exp (wheelsOfTr b + upper D 0)) (exp (wheelsOfTr (tr.mk g))) :=
  ⟨hZ.isVertexSeries_of_isVertexValue (fun _ => hg _ _) hV,
    hZ.isCapSeries_of_isVertexValue hV hC⟩

/-- **The series of the cap is half the Duflo function**: every series whose wheels have the
value of the cap as their exponential has, from degree two on, half the coefficients of the
Duflo function of the derivation attached to the value on the vertex. -/
theorem coeff_smul_eq_two_smul_component (hv : IsVSmall K false Z) {V : Series K 2}
    (hV : IsVertexValue K false Z V) {p : tder K 2 × PowerSeries K}
    (hL : IsVertexTangentialAut V p.1) (hp : IsDufloFunction p.1 p.2) {g : Ass K (Fin 1)}
    (hgC : IsPlacedOnStrands K false true (Function.Embedding.refl (Fin 1))
      (exp (wheelsOfTr (tr.mk g))) (capValue K false Z)) {k : ℕ} (hk : 2 ≤ k) :
    PowerSeries.coeff k p.2 • FreeAlgebra.ι K (0 : Fin 1) ^ k =
      (2 : K) • component (FreeAlgebra.gradedPart K (Fin 1)) k g := by
  obtain ⟨b, D, hb⟩ := hv
  obtain rfl := ArrowSpace.eq_of_isVertexValue_wTF hb hV
  obtain ⟨hVs, hCs⟩ := hZ.series_equations hg b D g hb hgC
  obtain ⟨L, a, hD, -, ha, hka⟩ := exists_isSolution_of_isVertexSeries hVs hCs
  obtain ⟨b', e⟩ := StrandWords.exp_wheelSum_add_upper_eq b D
  obtain rfl : L = p.1 := StrandWords.isVertexTangentialAut_unique
    ⟨b', D, e, by rw [hD, tanExp_ins_swap_ins_swap]⟩ hL
  obtain rfl : a = p.2 := eq_of_isDufloFunction ha hp
  exact hka k hk

/-- **The Duflo function of an expansion of w-tangled foams is even**, as the cap is its own
wenjugate. -/
theorem evalNegHom_eq (hv : IsVSmall K false Z) {p : tder K 2 × PowerSeries K}
    (h : Corresponds K false Z p) (hp : IsDufloFunction p.1 p.2) :
    PowerSeries.evalNegHom p.2 = p.2 := by
  obtain ⟨V, c, hV, hL, hC, hc⟩ := h
  obtain rfl : c = evalSeries ((2 : K)⁻¹ • p.2) (Ass.gen (0 : Fin 1)) :=
    eq_of_two_smul_component_eq fun k => (hc k).symm.trans (by
      rw [component_evalSeries_gen, map_smul, smul_eq_mul, smul_smul, mul_inv_cancel_left₀
        (two_ne_zero' K)])
  have hC' := hZ.isPlacedOnStrands_tailSignSeries hC
  rw [tailSignSeries_capExp] at hC'
  ext k
  by_cases hk2 : 2 ≤ k
  · have := hZ.coeff_smul_eq_two_smul_component hg hv hV hL hp hC' hk2
    rw [component_evalSeries_gen, map_smul, smul_eq_mul, smul_smul, mul_inv_cancel_left₀
      (two_ne_zero' K)] at this
    simpa using (congrArg (fun f => (FreeAlgebra.lift K
      (fun _ : Fin 1 => (Polynomial.X : Polynomial K)) f).coeff k) this).symm
  · rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale,
      PowerSeries.X_pow_dvd_iff.1 hp.1 k (by omega), mul_zero]

/-- **From expansions to even solutions.** A group-like, v-small homomorphic expansion of
w-tangled foams corresponds to a solution with even Duflo function. -/
theorem exists_corresponds_solution (hv : IsVSmall K false Z) :
    ∃ p : tder K 2 × PowerSeries K, Corresponds K false Z p ∧ IsSolution p.1 ∧
      IsDufloFunction p.1 p.2 ∧ PowerSeries.constantCoeff p.2 = 0 ∧
        PowerSeries.evalNegHom p.2 = p.2 := by
  obtain ⟨p, hc, hs, hp⟩ := WFoamB.exists_corresponds_solution (o := false)
    (exists_isPlacedOnStrands_capValue hg) hv (hZ.series_equations hg)
  refine ⟨p, hc, hs, hp, ?_, hZ.evalNegHom_eq hg hv hc hp⟩
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact PowerSeries.X_pow_dvd_iff.1 hp.1 0 (by norm_num)

/-- The series of the vertex and of the cap, with the value of the wen, determine the
expansion. -/
theorem eq_of_isVertexValue_of_isPlacedOnStrands
    {Z' : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m}
    (hZ' : IsHomomorphicExpansion K Z') (hg' : ∀ α x, ArrowSpace.IsGroupLike K false (Z' α x))
    {W : Series K 1} (hW : IsWenValue K Z W) (hW' : IsWenValue K Z' W)
    {V : Series K 2} (hV : IsVertexValue K false Z V) (hV' : IsVertexValue K false Z' V)
    {C : Series K 1}
    (hC : IsPlacedOnStrands K false true (Function.Embedding.refl (Fin 1)) C
      (capValue K false Z))
    (hC' : IsPlacedOnStrands K false true (Function.Embedding.refl (Fin 1)) C
      (capValue K false Z')) :
    Z = Z' := by
  refine hZ.eq_of_gen hZ' fun g => ?_
  rcases g with (s | ⟨t, a, b, c⟩ | u) | u
  · funext m
    exact Subtype.ext ((congrFun (hZ.crossing_value (fun g => hg _ _) s) m).trans
      (congrFun (hZ'.crossing_value (fun g => hg' _ _) s) m).symm)
  · funext m
    refine Subtype.ext (congrFun (((hasValue_gen (Z := fun β x m => (Z β x m).1)
      (Sum.inl (Sum.inr (Sum.inl (t, a, b, c))))).unique
      (hZ.hasValue_vertexOf hV C t a b c)).trans
        ((hasValue_gen (Sum.inl (Sum.inr (Sum.inl (t, a, b, c))))).unique
          (hZ'.hasValue_vertexOf hV' C t a b c)).symm) m)
  · funext m
    exact Subtype.ext ((hC m).trans (hC' m).symm)
  · exact ArrowSpace.eq_on_wen_of_isWenValue hW hW'

end IsHomomorphicExpansion

variable {Z Z' : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m}
  {p p' : tder K 2 × PowerSeries K}

/-- An expansion of w-tangled foams corresponds to at most one solution with Duflo function. -/
theorem Corresponds.right_unique_wTF (h : Corresponds K false Z p) (h' : Corresponds K false Z p')
    (hp : IsDufloFunction p.1 p.2) (hp' : IsDufloFunction p'.1 p'.2) : p = p' := by
  obtain ⟨V, c, hV, hL, -⟩ := h
  obtain ⟨V', c', hV', hL', -⟩ := h'
  obtain rfl := ArrowSpace.eq_of_isVertexValue_wTF hV hV'
  have e := StrandWords.isVertexTangentialAut_unique hL hL'
  exact Prod.ext e (eq_of_isDufloFunction hp (e ▸ hp'))

/-- A solution corresponds to at most one of the group-like, v-small homomorphic expansions
with a given value on the wen. -/
theorem Corresponds.left_unique_wTF (h : Corresponds K false Z p)
    (h' : Corresponds K false Z' p)
    (hZ : IsHomomorphicExpansion K Z) (hZ' : IsHomomorphicExpansion K Z')
    (hg : ∀ α x, ArrowSpace.IsGroupLike K false (Z α x))
    (hg' : ∀ α x, ArrowSpace.IsGroupLike K false (Z' α x))
    (hv : IsVSmall K false Z) (hv' : IsVSmall K false Z') {W : Series K 1}
    (hW : IsWenValue K Z W) (hW' : IsWenValue K Z' W) : Z = Z' := by
  obtain ⟨b, D, hb⟩ := hv
  obtain ⟨b', D', hb'⟩ := hv'
  obtain ⟨V, c, hcV, hL, hC, ha⟩ := h
  obtain ⟨V', c', hcV', hL', hC', ha'⟩ := h'
  obtain rfl := ArrowSpace.eq_of_isVertexValue_wTF hb hcV
  obtain rfl := ArrowSpace.eq_of_isVertexValue_wTF hb' hcV'
  have e := (eq_ins_swap_of_isVertexTangentialAut hL).symm.trans
    (eq_ins_swap_of_isVertexTangentialAut hL')
  have eD : D = D' := by
    refine Subtype.ext (tanExp_injOn_tder D.2 D'.2 ?_)
    rw [← tanExp_ins_swap_ins_swap (D : Fin 2 → Ass K (Fin 2)), tanExp_ins_swap, e,
      ← tanExp_ins_swap, tanExp_ins_swap_ins_swap]
  subst eD
  rw [wheelSum_mk, eq_of_isVertexSeries (hZ'.series_equations hg' b' D c' hb' hC').1
    (hZ.series_equations hg b D c hb hC).1] at hb'
  obtain rfl := eq_of_two_smul_component_eq fun k => (ha k).symm.trans (ha' k)
  exact hZ.eq_of_isVertexValue_of_isPlacedOnStrands hg hZ' hg' hW hW' hb hb' hC hC'

end WFoamB
