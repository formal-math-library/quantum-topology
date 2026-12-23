import Canon.Lemmas.FurtherTheory.ClopenFunction
import Canon.Lemmas.Supergeometry.Line.ConstantMap
import Canon.Lemmas.Supergeometry.Values

/-!
# Preimages of closed and open parts of a manifold

## Main definitions

* `Supermanifold.MapToManifold.preimage v P`: the points that a smooth map to a manifold sends to a
  closed and open set.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open FurtherTheory (clopenFunction clopenFunction_eq_one clopenFunction_mul_self)

variable {M N : Supermanifold.{u}}

/-- The points where an idempotent function has the value one. -/
def idempotentSupport (e : M.functions ⊤) (he : e * e = e) : Clopens M.space where
  carrier := {x | M.evalAt (U := ⊤) ⟨x, trivial⟩ e = 1}
  isClopen' := by
    let v (x : M.space) : ℝ := M.evalAt (U := ⊤) ⟨x, trivial⟩ e
    have hc : Continuous v := (continuous_evalAt e).comp (Continuous.subtype_mk continuous_id _)
    have h (x : M.space) : v x = 0 ∨ v x = 1 :=
      IsIdempotentElem.iff_eq_zero_or_one.1 ((map_mul (M.evalAt _) e e).symm.trans (congrArg _ he))
    refine ⟨isClosed_eq hc continuous_const, ?_⟩
    have e' : {x | v x = 1} = {x | v x ≠ 0} :=
      ext fun x => ⟨fun hx => (hx : v x = 1).trans_ne one_ne_zero, (h x).resolve_left⟩
    exact e' ▸ isOpen_ne_fun hc continuous_const

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]

/-- The points that a smooth map sends to the closed and open set `P`. -/
def MapToManifold.preimage (v : MapToManifold I X M) (P : Clopens X) : Clopens M.space :=
  idempotentSupport (v.pullback (clopenFunction I P)) <|
    (map_mul v.pullback _ _).symm.trans (congrArg _ (clopenFunction_mul_self P))

theorem MapToManifold.mem_preimage_comp {v : MapToManifold I X N} {f : Hom M N} {P : Clopens X}
    {x : M.space} : x ∈ (v.comp f).preimage P ↔ f x ∈ v.preimage P :=
  Eq.congr_left ((M.evalAt_restrict _ _ _).trans
    (evalAt_pullback f (v.pullback (clopenFunction I P)) ⟨x, trivial⟩))

theorem MapToManifold.mem_preimage_constant {P : Clopens X} {x : X} {y : M.space} :
    y ∈ (LineWitness.constant I M x).preimage P ↔ x ∈ P :=
  (Eq.congr_left ((M.evalAt (U := ⊤) ⟨y, trivial⟩).commutes (clopenFunction I P x))).trans
    (clopenFunction_eq_one (I := I))

theorem MapToManifold.notMem_preimage_bot {v : MapToManifold I X M} {x : M.space} :
    x ∉ v.preimage (⊥ : Clopens X) := fun h => by
  have h₀ : clopenFunction I (⊥ : Clopens X) = 0 :=
    ContMDiffMap.ext fun x => indicator_of_notMem id 1
  have h₁ : M.evalAt (U := ⊤) ⟨x, trivial⟩ (v.pullback (clopenFunction I ⊥)) = 1 := h
  rw [h₀, map_zero, map_zero] at h₁
  exact zero_ne_one h₁

/-- Germs over a manifold are compatible with preimages. -/
theorem Germ.IsOver.mem_preimage {A : Set M.space} {B : Set N.space} {φ : Germ A B}
    {v' : MapToManifold I X M} {v : MapToManifold I X N} (h : φ.IsOver v' v) {P : Clopens X}
    (x : A) : (φ.toFun x).1 ∈ v.preimage P ↔ x.1 ∈ v'.preimage P := by
  obtain ⟨ψ, rfl, h⟩ := h
  refine MapToManifold.mem_preimage_comp.symm.trans ?_
  rw [h]
  exact MapToManifold.mem_preimage_comp

end Supermanifold
