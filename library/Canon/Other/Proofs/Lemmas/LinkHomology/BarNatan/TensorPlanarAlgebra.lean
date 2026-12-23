import Canon.Other.Proofs.Category.FiniteLengthComplex.Tensor
import Canon.Other.Proofs.Knot.Tangle.PlanarAlgebra
import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.Homotopy
import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.OneFactor
import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.Substitution

/-!
# Planar algebras of complexes

Multiadditive actions of arc codes on preadditive categories, under which radial codes act as
identities and composite codes as composites, make the complexes of finite length a planar algebra
through their tensor products, up to isomorphism and up to homotopy equivalence.
-/

namespace Canon

open CategoryTheory

universe v u

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)] [∀ n, Preadditive (C n)]
  (F : ∀ {d : ℕ} {k : Fin d → ℕ} {l : ℕ}, ArcCode k l → (∀ i, C (k i)) ⥤ C l)
  [∀ {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l), (F D).IsMultiadditive]
  (radialIso : ∀ n, F (ArcCode.radial n) ≅ Pi.eval (fun _ : Fin 1 => C n) 0)
  (compIso : ∀ {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
    (D : ArcCode k l) (E : ∀ i, ArcCode (k' i) (k i)),
    Functor.flattenFunctor (fun i j => C (k' i j)) ⋙ F (D.comp E) ≅
      Functor.pi (fun i => F (E i)) ⋙ F D)

omit [∀ n, Category.{v} (C n)] [∀ n, Preadditive (C n)] in
/-- A complex of finite length has finitely many summands. -/
local instance finiteSummands {D : Type u} [Category.{v} D] [Preadditive D]
    (K : FiniteLengthComplex D) : Finite (Σ s, (K.obj.X s).ι) :=
  K.property

include radialIso compIso

/-- The complexes are a planar algebra up to isomorphism. -/
theorem isPlanarAlgebra_tensor_isIsomorphic :
    IsPlanarAlgebra (P := fun n => FiniteLengthComplex (C n)) (fun _ => IsIsomorphic)
      (fun D K => FiniteLengthComplex.tensor (F D.toArcCode) K) where
  equivalence _ := (isIsomorphicSetoid _).iseqv
  congr D K L h :=
    ⟨ObjectProperty.isoMk _ ((F D.toArcCode).tensorMapIso fun i =>
      (ObjectProperty.ι _).mapIso (h i).some)⟩
  radial n D K h := by
    simp only [h]
    exact ⟨ObjectProperty.isoMk _ (Functor.tensorComplexIsoOfNatIso (radialIso n) ≪≫
      Functor.tensorComplexEvalIso fun _ : Fin 1 => K.obj)⟩
  comp C' D E K h := by
    simp only [h.1]
    exact ⟨ObjectProperty.isoMk _ (Functor.tensorComplexSubstitution (F := F D.toArcCode)
      (G := fun i => F (E i).toArcCode) (fun i j => (K i j).obj)
      (compIso D.toArcCode fun i => (E i).toArcCode))⟩

/-- The complexes are a planar algebra up to homotopy equivalence. -/
theorem isPlanarAlgebra_tensor_isHomotopyEquivalent :
    IsPlanarAlgebra (P := fun n => FiniteLengthComplex (C n))
      (fun _ => FiniteLengthComplex.IsHomotopyEquivalent)
      (fun D K => FiniteLengthComplex.tensor (F D.toArcCode) K) := by
  have h := isPlanarAlgebra_tensor_isIsomorphic F radialIso compIso
  have hiso : ∀ {n : ℕ} {K L : FiniteLengthComplex (C n)}, IsIsomorphic K L →
      K.IsHomotopyEquivalent L :=
    fun e => ⟨HomotopyEquiv.ofIso ((ObjectProperty.ι _).mapIso e.some)⟩
  exact
    { equivalence := fun _ =>
        ⟨fun _ => ⟨HomotopyEquiv.refl _⟩, fun e => ⟨e.some.symm⟩, fun e e' =>
            ⟨e.some.trans e'.some⟩⟩
      congr := fun D K L e =>
        ⟨(F D.toArcCode).tensorHomotopyEquiv fun i => (e i).some⟩
      radial := fun n D K e => hiso (h.radial n D K e)
      comp := fun C' D E K e => hiso (h.comp C' D E K e) }

end Canon
