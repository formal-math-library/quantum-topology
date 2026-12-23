import Canon.Lemmas.WFoam.Classify.Correspondence
import Canon.Lemmas.WFoam.Classify.Equations

/-!
# The bijection of expansions with solutions

The group-like, v-small expansions of the orientable w-tangled foams for the operations of
Bar-Natan–Dancso II, Theorem 4.23, have series of the vertex and the cap with the equations R4,
unitarity and the cap equation. Hence their correspondence with the solutions of the
Kashiwara–Vergne problem is a bijection, as soon as every solution has an expansion.

## Main results

* `WFoamB.IsHomomorphicExpansionOn.series_equations`.
* `WFoamB.exists_equiv_solutions`.
* `WFoamB.IsHomomorphicExpansionOn.evalNegHom_eq_of_negativeDisc`: commutation with disc unzips
  at negative vertices forces an even Duflo function.
* `WFoamB.Corresponds.isHomomorphicExpansionO_iff`: commutation with all the operations amounts to
  an even Duflo function.
-/

open GradedCompletion (component exp)
open KV KV.Ass

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace FoamValue

variable {K : Type*} [Field K] [CharZero K]

/-- The vertex and cap series of an expansion satisfy the equations R4, unitarity and the cap
equation. -/
theorem IsHomomorphicExpansionOn.series_equations
    {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z)
    (hg : ∀ α x, ArrowSpace.IsGroupLike K true (Z α x))
    (b : tr K (Fin 2)) (D : tder K 2) (g : Ass K (Fin 1))
    (hV : IsVertexValue K true Z (exp (wheelsOfTr b + upper D 0)))
    (hC : IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1))
      (exp (wheelsOfTr (tr.mk g))) (capValue K true Z)) :
    IsVertexSeries (exp (wheelsOfTr b + upper D 0)) ∧
      IsCapSeries (exp (wheelsOfTr b + upper D 0)) (exp (wheelsOfTr (tr.mk g))) :=
  ⟨hZ.isVertexSeries_of_isVertexValue hg hV, hZ.isCapSeries_of_isVertexValue hV hC⟩

/-- **The bijection**, if every solution has a corresponding expansion. -/
theorem exists_equiv_solutions
    (hex : ∀ {L : tder K 2}, IsSolution L → ∀ {a : PowerSeries K}, IsDufloFunction L a →
      ∃ Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
        IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z ∧
          (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧ ArrowSpace.IsVSmall K true Z ∧
          Corresponds K true Z (L, a)) :
    ∃ e : {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
            IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z ∧
              (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
              ArrowSpace.IsVSmall K true Z} ≃
          {p : tder K 2 × PowerSeries K // IsSolution p.1 ∧ IsDufloFunction p.1 p.2 ∧
            PowerSeries.coeff 0 p.2 = 0 ∧ PowerSeries.coeff 1 p.2 = 0},
      ∀ Z, Corresponds K true Z.1 (e Z).1 := by
  have hfwd := fun Z : {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
      IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z ∧
        (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧ ArrowSpace.IsVSmall K true Z} =>
    exists_corresponds_solution (IsGroupLike.exists_isPlacedOnStrands_exp_wheelSum
      isOnSkeleton_capGen (Z.2.2.1 (capGen true).1 (capGen true).2)) Z.2.2.2 (Z.2.1.series_equations Z.2.2.1)
  choose p hp hsol ha using hfwd
  refine ⟨Equiv.ofBijective (fun Z => ⟨p Z, hsol Z, ha Z,
    PowerSeries.X_pow_dvd_iff.1 (ha Z).1 0 (by norm_num),
    PowerSeries.X_pow_dvd_iff.1 (ha Z).1 1 (by norm_num)⟩) ⟨fun Z Z' h => Subtype.ext ?_,
    fun q => ?_⟩, hp⟩
  · obtain ⟨b, D, hb⟩ := Z.2.2.2
    obtain ⟨b', D', hb'⟩ := Z'.2.2.2
    obtain ⟨g, hgC⟩ := IsGroupLike.exists_isPlacedOnStrands_exp_wheelSum
      isOnSkeleton_capGen (Z.2.2.1 (capGen true).1 (capGen true).2)
    obtain ⟨g', hgC'⟩ := IsGroupLike.exists_isPlacedOnStrands_exp_wheelSum
      isOnSkeleton_capGen (Z'.2.2.1 (capGen true).1 (capGen true).2)
    have e : p Z = p Z' := congrArg Subtype.val h
    exact (hp Z).left_unique (e ▸ hp Z') Z.2.1 Z'.2.1 Z.2.2.1 Z'.2.2.1
      hb hb' (Z.2.1.series_equations Z.2.2.1 b D g hb hgC).1
      (Z'.2.1.series_equations Z'.2.2.1 b' D' g' hb' hgC').1
  · obtain ⟨Z, hZ, hg, hv, hc⟩ := hex q.2.1 q.2.2.1
    exact ⟨⟨Z, hZ, hg, hv⟩, Subtype.ext
      ((hp ⟨Z, hZ, hg, hv⟩).right_unique hc (ha _) q.2.2.1)⟩

/-- **A cap series and its conjugate for one vertex series give an even Duflo function**, as a
derivation has only one Duflo function. -/
theorem evalNegHom_eq_of_isCapSeries {b : tr K (Fin 2)} {D : tder K 2}
    {p : tder K 2 × PowerSeries K}
    (hL : IsVertexTangentialAut (exp (wheelsOfTr b + upper D 0)) p.1)
    (hp : IsDufloFunction p.1 p.2) (hVs : IsVertexSeries (exp (wheelsOfTr b + upper D 0)))
    (hCs : IsCapSeries (exp (wheelsOfTr b + upper D 0))
      (exp (wheelsOfTr (tr.mk (evalSeries ((2 : K)⁻¹ • PowerSeries.evalNegHom p.2)
        (Ass.gen (0 : Fin 1))))))) :
    PowerSeries.evalNegHom p.2 = p.2 := by
  obtain ⟨L, a, hD, -, ha, hk⟩ := exists_isSolution_of_isVertexSeries hVs hCs
  obtain ⟨b', e⟩ := StrandWords.exp_wheelSum_add_upper_eq b D
  obtain rfl : L = p.1 := StrandWords.isVertexTangentialAut_unique
    ⟨b', D, e, by rw [hD, tanExp_ins_swap_ins_swap]⟩ hL
  obtain rfl : a = p.2 := eq_of_isDufloFunction ha hp
  ext k
  by_cases hk2 : 2 ≤ k
  · have := hk k hk2
    rw [component_evalSeries_gen, map_smul, smul_eq_mul, smul_smul, mul_inv_cancel_left₀
      (two_ne_zero' K)] at this
    simpa using (congrArg (fun f => (FreeAlgebra.lift K
      (fun _ : Fin 1 => (Polynomial.X : Polynomial K)) f).coeff k) this).symm
  · rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale,
      PowerSeries.X_pow_dvd_iff.1 hp.1 k (by omega), mul_zero]

/-- **An expansion that also commutes with the disc unzips at negative vertices has an even Duflo
function**: the negative vertex has the wenjugate of the vertex series, so its cap equation says
that the conjugate of the cap series is a cap series of the vertex series too. -/
theorem IsHomomorphicExpansionOn.evalNegHom_eq_of_negativeDisc
    {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z)
    (hN : IsHomomorphicExpansionOn K
      {β | ∃ ε s, β = Sum.inr (Sum.inl (Sum.inr (Sum.inl ε)), s) ∧ IsNegativeDisc ε s} Z)
    (hg : ∀ α x, ArrowSpace.IsGroupLike K true (Z α x))
    (hv : IsVSmall K true Z) {p : tder K 2 × PowerSeries K} (h : Corresponds K true Z p)
    (hp : IsDufloFunction p.1 p.2) : PowerSeries.evalNegHom p.2 = p.2 := by
  obtain ⟨V, c, hV, hL, hC, hc⟩ := h
  obtain ⟨b, D, hb⟩ := hv
  obtain rfl := ArrowSpace.eq_of_isVertexValue hb hV
  obtain rfl : c = evalSeries ((2 : K)⁻¹ • p.2) (Ass.gen (0 : Fin 1)) :=
    eq_of_two_smul_component_eq fun k => (hc k).symm.trans (by
      rw [component_evalSeries_gen, map_smul, smul_eq_mul, smul_smul, mul_inv_cancel_left₀
        (two_ne_zero' K)])
  refine evalNegHom_eq_of_isCapSeries hL hp (hZ.series_equations hg b D _ hb hC).1
    ⟨GradedCompletion.component_zero_exp _, commute_crossingSeries_placeSeries_exp_wheelSum _,
      fun d => ?_⟩
  have e := hZ.capEquation_of_discUnzip hN false (fun s hs => ⟨_, s, rfl, Classify.cappedVertex false,
    0, 0, [], ?_, by decide, by decide, rfl, rfl, Or.inl (by decide)⟩) hb hC d
  · rw [vertexSeries_merge, if_neg Bool.false_ne_true] at e
    have e' := tailSign_mem_capKilled (fun _ => true) e
    rw [← component_tailSignSeries, map_sub, map_mul, map_mul,
      ← cableSeries_tailSignSeries (fun _ : Fin 2 => (0 : Fin 1)) (fun _ => true),
      tailSignSeries_tailSignSeries, tailSignSeries_placeSeries, tailSignSeries_placeSeries,
      show ((fun _ : Fin 2 => true) ∘ ![0]) = fun _ : Fin 1 => true from rfl,
      show ((fun _ : Fin 2 => true) ∘ ![1]) = fun _ : Fin 1 => true from rfl,
      tailSignSeries_capExp] at e'
    exact e'
  · rw [← (hs : Quot.mk _ _ = s.1), skeleton_unit_skeleton, mk_skeleton_eq_mk _ (by decide)]

/-- **An expansion that commutes with all the operations has an even Duflo function**: the cap
is its own wenjugate, so the conjugate of the cap series is a cap series of the same vertex
series, and a derivation has only one Duflo function. -/
theorem IsHomomorphicExpansionO.evalNegHom_eq
    {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ : IsHomomorphicExpansionO K Z) (hg : ∀ α x, ArrowSpace.IsGroupLike K true (Z α x))
    (hv : IsVSmall K true Z) {p : tder K 2 × PowerSeries K} (h : Corresponds K true Z p)
    (hp : IsDufloFunction p.1 p.2) : PowerSeries.evalNegHom p.2 = p.2 := by
  obtain ⟨V, c, hV, hL, hC, hc⟩ := h
  obtain ⟨b, D, hb⟩ := hv
  obtain rfl := ArrowSpace.eq_of_isVertexValue hb hV
  obtain rfl : c = evalSeries ((2 : K)⁻¹ • p.2) (Ass.gen (0 : Fin 1)) :=
    eq_of_two_smul_component_eq fun k => (hc k).symm.trans (by
      rw [component_evalSeries_gen, map_smul, smul_eq_mul, smul_smul, mul_inv_cancel_left₀
        (two_ne_zero' K)])
  set C := exp (wheelsOfTr (tr.mk (evalSeries ((2 : K)⁻¹ • p.2) (Ass.gen (0 : Fin 1)))))
  set V := exp (wheelsOfTr b + upper D 0)
  have hu : IsHomomorphicExpansionOn K Set.univ Z := ⟨hZ.1, fun β x _ => hZ.2 β x⟩
  have hcap : HasValueO Z WFoamB.cap
      (value K true (BoxValues.standard (fun _ => V) C) WFoamB.cap) :=
    ⟨(capGen true).1, (capGen true).2, rfl, funext fun m => by rw [value_cap]; exact hC m⟩
  have hd : (WFoamB.cap : Diagram Bool).Valid := by decide
  have hs : ofoamAux (Sum.inr ()) (WFoamB.cap : Diagram Bool) = WFoamB.cap := by decide
  have e1 := hu.hasValue_aux hcap hd (i := Sum.inr ()) fun s _ => Set.mem_univ _
  rw [hs] at e1
  have e2 := value_wenjugate K true (fun _ => V) (tailSignSeries K (fun _ => true) C) hd
  rw [tailSignSeries_tailSignSeries, show WFoamB.wenjugate (WFoamB.cap : Diagram Bool) =
    WFoamB.cap from by decide] at e2
  have hC' : IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1))
      (tailSignSeries K (fun _ => true) C) (capValue K true Z) := fun m => by
    have := congrFun ((hcap.unique e1).trans e2.symm) m
    rw [value_cap, value_cap] at this
    exact (hC m).trans this
  rw [tailSignSeries_capExp] at hC'
  have hOn : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z :=
    ⟨hZ.1, fun β x _ => hZ.2 β x⟩
  obtain ⟨hVs, hCs⟩ := hOn.series_equations hg b D _ hb hC'
  exact evalNegHom_eq_of_isCapSeries hL hp hVs hCs

/-- **The expansions that commute with all the operations are those with an even Duflo
function**, among the expansions of Theorem 4.23. -/
theorem Corresponds.isHomomorphicExpansionO_iff
    {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    {p : tder K 2 × PowerSeries K} (h : Corresponds K true Z p) (hL : IsSolution p.1)
    (ha : IsDufloFunction p.1 p.2)
    (hZ : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z)
    (hg : ∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) (hv : IsVSmall K true Z) :
    IsHomomorphicExpansionO K Z ↔ PowerSeries.evalNegHom p.2 = p.2 := by
  refine ⟨fun hO => hO.evalNegHom_eq hg hv h ha, fun heven => ?_⟩
  obtain ⟨Z', hO', hg', ⟨b', D', hb'⟩, hc'⟩ :=
    exists_isHomomorphicExpansionO_of_evalNegHom_eq hL ha heven
  have hZ' : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z' :=
    ⟨hO'.1, fun β x _ => hO'.2 β x⟩
  obtain ⟨b, D, hb⟩ := hv
  obtain ⟨g, hgC⟩ := IsGroupLike.exists_isPlacedOnStrands_exp_wheelSum
    isOnSkeleton_capGen (hg (capGen true).1 (capGen true).2)
  obtain ⟨g', hgC'⟩ := IsGroupLike.exists_isPlacedOnStrands_exp_wheelSum
    isOnSkeleton_capGen (hg' (capGen true).1 (capGen true).2)
  rw [h.left_unique hc' hZ hZ' hg hg' hb hb' (hZ.series_equations hg b D g hb hgC).1
    (hZ'.series_equations hg' b' D' g' hb' hgC').1]
  exact hO'

end WFoamB
