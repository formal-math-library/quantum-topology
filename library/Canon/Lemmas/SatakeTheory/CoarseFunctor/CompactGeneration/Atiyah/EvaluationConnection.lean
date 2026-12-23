/-
The connection of the Atiyah algebra on associated bundles over a divisor.
-/
import Canon.ClassicalLanglands.LieRinehartDeRham
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Evaluation

/-!
# The Atiyah algebra acts on associated bundles over a divisor

A derivation along a map of families acts from the sections over a closed subscheme of a chart of
the source to those of the target, linearly in the derivation and naturally in the families.  So
the Atiyah algebra acts by a flat connection.

* `SatakeTheory.CoarseFunctor.FamilyDerivation.eval₀`: the action of a derivation along a map of
  families.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands (IsFlatConnection)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  {f : R →ₐ[k] R'} {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}
  {h : TwoChartTorsor.Hom f T T'}

namespace FamilyDerivation

section First

variable {I : Ideal C.A₀}

/-- The action on the sections over a closed subscheme of the first chart. -/
def eval₀ (x : FamilyDerivation h) : EvalModule T.P₀ c I →+ EvalModule T'.P₀ c I :=
  EvalModule.derivation x.isDerivation₀

/-- The value of `eval₀` on a restricted section. -/
theorem eval₀_mk (x : FamilyDerivation h) (v : T.P₀.rows c) :
    x.eval₀ (EvalModule.mk T.P₀ c I v) = EvalModule.mk T'.P₀ c I (x.isDerivation₀.mapRows v) :=
  rfl

/-- The Leibniz rule. -/
theorem eval₀_smul (x : FamilyDerivation h) (r : R) (e : EvalModule T.P₀ c I) :
    x.eval₀ (r • e) = f r • x.eval₀ e + x.base r • EvalModule.map h.hom₀ e :=
  EvalModule.derivation_smul x.isDerivation₀ r e

/-- The action is additive in the derivation. -/
theorem add_eval₀ (x y : FamilyDerivation h) (e : EvalModule T.P₀ c I) :
    (x + y).eval₀ e = x.eval₀ e + y.eval₀ e := by
  obtain ⟨v, rfl⟩ := EvalModule.mk_surjective _ _ _ e
  rfl

/-- The action is linear over the parameters in the derivation. -/
theorem smul_eval₀ (r : R') (x : FamilyDerivation h) (e : EvalModule T.P₀ c I) :
    (r • x).eval₀ e = r • x.eval₀ e := by
  obtain ⟨v, rfl⟩ := EvalModule.mk_surjective _ _ _ e
  exact congrArg (EvalModule.mk T'.P₀ c I)
    (Subtype.ext (funext fun j ↦ (Algebra.smul_def (r ⊗ₜ[k] (1 : C.A₀)) _).symm))

/-- A derivation of the source followed by the map of families. -/
theorem ofSource_eval₀ (x : Atiyah T) (e : EvalModule T.P₀ c I) :
    (ofSource h x).eval₀ e = EvalModule.map h.hom₀ (x.eval₀ e) := by
  obtain ⟨v, rfl⟩ := EvalModule.mk_surjective _ _ _ e
  rfl

/-- A derivation of the target preceded by the map of families. -/
theorem ofTarget_eval₀ (x : Atiyah T') (e : EvalModule T.P₀ c I) :
    (ofTarget h x).eval₀ e = x.eval₀ (EvalModule.map h.hom₀ e) := by
  obtain ⟨v, rfl⟩ := EvalModule.mk_surjective _ _ _ e
  rfl

instance : LieRingModule (Atiyah T) (EvalModule T.P₀ c I) where
  bracket x e := x.eval₀ e
  add_lie := add_eval₀
  lie_add x := map_add x.eval₀
  leibniz_lie x y e := by
    obtain ⟨v, rfl⟩ := EvalModule.mk_surjective _ _ _ e
    show x.eval₀ (y.eval₀ _) = ⁅x, y⁆.eval₀ _ + y.eval₀ (x.eval₀ _)
    rw [eval₀_mk, eval₀_mk, eval₀_mk, eval₀_mk, eval₀_mk, ← map_add]
    exact congrArg (EvalModule.mk T.P₀ c I)
      (Subtype.ext (funext fun j ↦ (sub_add_cancel _ _).symm))

theorem lie_eval₀ (x : Atiyah T) (e : EvalModule T.P₀ c I) : ⁅x, e⁆ = x.eval₀ e :=
  rfl

instance : IsFlatConnection R (Atiyah T) (EvalModule T.P₀ c I) where
  smul_lie := smul_eval₀
  lie_smul x r e := by
    obtain ⟨v, rfl⟩ := EvalModule.mk_surjective _ _ _ e
    rw [lie_eval₀, eval₀_smul, add_comm]
    rfl

end First

end FamilyDerivation

end SatakeTheory.CoarseFunctor
