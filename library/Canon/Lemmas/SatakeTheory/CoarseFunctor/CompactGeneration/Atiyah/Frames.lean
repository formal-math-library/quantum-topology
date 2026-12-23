/-
Derivations of families of torsors on frames of sections.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.FrameTwist
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.CechAction

/-!
# Derivations on frames

* `SatakeTheory.CoarseFunctor.FamilyDerivation.mapPair_twistFrame`: derivations are linear over
  constant matrices.
* `SatakeTheory.CoarseFunctor.FamilyDerivation.lie_mapPair_frame`: the commutator of two derivations
  with constant matrices on a frame.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {f : R →ₐ[k] R'}
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {h : Hom f T T'} {n a : ℕ}
  {c : Fin n → Fin n → H}

attribute [local instance] AffineTorsor.rowsModule in
/-- Twisting is additive in the matrix. -/
theorem twistFrame_add (M N : Matrix (Fin a) (Fin a) R)
    (v : Fin a → T.P₀.rows c × T.P₁.rows c) :
    T.twistFrame c (M + N) v = T.twistFrame c M v + T.twistFrame c N v :=
  funext fun i ↦ (Fintype.linearCombination R v).map_add (M i) (N i)

attribute [local instance] AffineTorsor.rowsModule in
/-- Twisting is linear in the matrix. -/
theorem twistFrame_smul (r : R) (M : Matrix (Fin a) (Fin a) R)
    (v : Fin a → T.P₀.rows c × T.P₁.rows c) :
    T.twistFrame c (r • M) v = T.baseSMul c r ∘ T.twistFrame c M v :=
  funext fun i ↦ map_smul (Fintype.linearCombination R v) r (M i)

namespace FamilyDerivation

/-- Derivations kill constant parameters. -/
theorem base_algebraMap (x : FamilyDerivation h) (t : k) : x.base (algebraMap k R t) = 0 := by
  have h₁ : x.base 1 = 0 := by simpa using x.leibniz 1 1
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h₁, smul_zero]

/-- Derivations are linear over constant matrices. -/
theorem mapPair_twistFrame (x : FamilyDerivation h) (M : Matrix (Fin a) (Fin a) k)
    (v : Fin a → T.P₀.rows c × T.P₁.rows c) :
    x.mapPair ∘ T.twistFrame c (M.map (algebraMap k R)) v =
      T'.twistFrame c (M.map (algebraMap k R')) (x.mapPair ∘ v) := by
  have h₁ : ∀ {R : Type u} [CommRing R] [Algebra k R] (T : TwoChartTorsor H C R) (t : k) v,
      T.baseSMul c (algebraMap k R t) v = t • v := fun {R} _ _ T t v ↦
    Prod.ext (algebraMap_smul (R ⊗[k] C.A₀) t v.1) (algebraMap_smul (R ⊗[k] C.A₁) t v.2)
  funext j
  simp [twistFrame, h₁]

/-- The commutator of two derivations with constant matrices on a frame. -/
theorem lie_mapPair_frame {x y : Atiyah T} {M N : Matrix (Fin a) (Fin a) k}
    {v : Fin a → T.P₀.rows c × T.P₁.rows c}
    (hx : x.mapPair ∘ v = T.twistFrame c (M.map (algebraMap k R)) v)
    (hy : y.mapPair ∘ v = T.twistFrame c (N.map (algebraMap k R)) v) :
    ⁅x, y⁆.mapPair ∘ v = T.twistFrame c ((N * M - M * N).map (algebraMap k R)) v := by
  have h₁ : ⁅x, y⁆.mapPair ∘ v + y.mapPair ∘ x.mapPair ∘ v = x.mapPair ∘ y.mapPair ∘ v :=
    funext fun j ↦ (congrArg (· + _) (lie_mapPair x y (v j))).trans (sub_add_cancel _ _)
  rw [hx, hy, mapPair_twistFrame, mapPair_twistFrame, hx, hy, twistFrame_twistFrame,
    twistFrame_twistFrame, ← Matrix.map_mul, ← Matrix.map_mul] at h₁
  refine add_right_cancel (h₁.trans ?_)
  rw [← twistFrame_add, ← Matrix.map_add _ (map_add _), sub_add_cancel]

end FamilyDerivation

end SatakeTheory.CoarseFunctor
