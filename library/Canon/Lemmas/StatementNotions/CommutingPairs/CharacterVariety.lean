/-
Functions on the character variety of the torus.
-/
import Canon.Lemmas.SatakeTheory.Realisations.AveragedMatrix
import Canon.Lemmas.ShortProofs.GoodLocus.CharacterVariety
import Canon.Lemmas.StatementNotions.CommutingPairs.Joint

/-!
# The character variety of the torus

A function on the character variety of the surface of genus one comes from a function of two points
of the group.  The average of this function over the conjugations is invariant and gives the same
function on the character variety, so the theorem on functions on commuting pairs applies.

## Main results

* `StatementNotions.CommutingPairs.conjAverage_conj`: averages are invariant under conjugation.
* `StatementNotions.CommutingPairs.eq_zero_of_mem_coordinateRing`: a function on the character variety
  that vanishes at enough representations is zero.
-/

noncomputable section

open AffineGroup ChainFactorization.ClassicalCharacterVariety TensorProduct
open HopfAlgebra hiding Points

namespace StatementNotions.CommutingPairs

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {A B : Type} [CommRing A] [Algebra ℂ A]
  [CommRing B] [Algebra ℂ B]

/-- The conjugate of a point by the inverse of the variable point of the group. -/
def movedPoint (x : Points ℂ H A) : Points ℂ H (A ⊗[ℂ] H) :=
  (.of Algebra.TensorProduct.includeRight)⁻¹ *
    Points.map Algebra.TensorProduct.includeLeft x * .of Algebra.TensorProduct.includeRight

/-- Change of the algebra for a function of two points. -/
theorem apply_productMap (ψ : A →ₐ[ℂ] B) (x y : Points ℂ H A) (F : H ⊗[ℂ] H) :
    ψ (Algebra.TensorProduct.productMap x.hom y.hom F) =
      Algebra.TensorProduct.productMap (Points.map ψ x).hom (Points.map ψ y).hom F := by
  have h : ψ.comp (Algebra.TensorProduct.productMap x.hom y.hom) =
      Algebra.TensorProduct.productMap (Points.map ψ x).hom (Points.map ψ y).hom := by
    ext <;> simp
  exact DFunLike.congr_fun h F

/-- Change of the algebra for the moved point. -/
theorem map_movedPoint (ψ : A →ₐ[ℂ] B) (x : Points ℂ H A) :
    Points.map (Algebra.TensorProduct.map ψ (AlgHom.id ℂ H)) (movedPoint x) =
      movedPoint (Points.map ψ x) := by
  rw [movedPoint, map_mul, map_mul, map_inv, movedPoint]
  congr 2
  · exact congrArg _ (Points.ext fun a ↦ by simp)
  · exact Points.ext fun a ↦ by simp

/-- A translation of the variable point undoes a conjugation. -/
theorem translateBy_movedPoint (g x : Points ℂ H A) :
    Points.map (SatakeTheory.translateBy g.hom) (movedPoint (g * x * g⁻¹)) = movedPoint x := by
  have h1 (y : Points ℂ H A) : Points.map (SatakeTheory.translateBy g.hom)
      (Points.map Algebra.TensorProduct.includeLeft y) =
        Points.map Algebra.TensorProduct.includeLeft y :=
    Points.ext fun a ↦ by simp [SatakeTheory.translateBy]
  have h2 : Points.map (SatakeTheory.translateBy g.hom) (.of Algebra.TensorProduct.includeRight) =
      Points.map Algebra.TensorProduct.includeLeft g *
        .of Algebra.TensorProduct.includeRight := Points.ext fun a ↦ by
    rw [Points.map_hom, Points.mul_hom]
    simp only [SatakeTheory.translateBy, AlgHom.comp_apply, Points.hom_of,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.productMap_apply_tmul,
      map_one, one_mul]
    induction Bialgebra.comulAlgHom ℂ H a using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v => simp
  rw [movedPoint, map_mul, map_mul, map_inv, h1, h2, map_mul, map_mul, map_inv, movedPoint]
  group

/-- The average of a function of two points over the conjugations. -/
def conjAverage (μ : H →ₗ[ℂ] ℂ) (F : H ⊗[ℂ] H) (x y : Points ℂ H A) : A :=
  legContract μ (Algebra.TensorProduct.productMap (movedPoint x).hom (movedPoint y).hom F)

/-- Change of the algebra for the average. -/
theorem map_conjAverage (ψ : A →ₐ[ℂ] B) (μ : H →ₗ[ℂ] ℂ) (F : H ⊗[ℂ] H) (x y : Points ℂ H A) :
    ψ (conjAverage μ F x y) = conjAverage μ F (Points.map ψ x) (Points.map ψ y) := by
  have h (z : A ⊗[ℂ] H) : ψ (legContract μ z) =
      legContract μ (Algebra.TensorProduct.map ψ (AlgHom.id ℂ H) z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp
    | add u v hu hv => simp only [map_add, hu, hv]
  rw [conjAverage, h, apply_productMap, map_movedPoint, map_movedPoint, conjAverage]

/-- **The average is invariant under conjugation.** -/
theorem conjAverage_conj {μ : H →ₗ[ℂ] ℂ} (hμ : RightComodule.IsNormalizedIntegral μ)
    (F : H ⊗[ℂ] H) (g x y : Points ℂ H A) :
    conjAverage μ F (g * x * g⁻¹) (g * y * g⁻¹) = conjAverage μ F x y := by
  rw [conjAverage, ← SatakeTheory.legContract_translateBy hμ g.hom, apply_productMap,
    translateBy_movedPoint, translateBy_movedPoint, conjAverage]

/-- The points of the loops of a surface of genus one commute. -/
theorem commute_repPoint : Commute (repPoint H 1 (.inr 0)) (repPoint H 1 (.inl 0)) := by
  have h := commutatorProduct_repPoint (H := H) (g := 1)
  exact Commute.symm (by simpa [commutatorProduct, commutatorElement_eq_one_iff_commute] using h)

/-- Every function on the representations of the torus is a function of two points. -/
theorem exists_productMap_repPoint_eq (z : RepRing H 1) : ∃ F : H ⊗[ℂ] H,
    Algebra.TensorProduct.productMap (repPoint H 1 (.inr 0)).hom (repPoint H 1 (.inl 0)).hom F =
      z := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  let ψ : FramedRing H 1 →ₐ[ℂ] RepRing H 1 :=
    (Algebra.TensorProduct.productMap (repPoint H 1 (.inr 0)).hom (repPoint H 1 (.inl 0)).hom).comp
      (framedLift (Sum.elim (fun _ ↦ .of Algebra.TensorProduct.includeRight)
        fun _ ↦ .of Algebra.TensorProduct.includeLeft))
  have h0 (i : Loops 1) : Points.map ψ (universalPoint H 1 i) = repPoint H 1 i := by
    rw [Points.map_comp, map_framedLift_universalPoint]
    obtain i | i := i <;> obtain rfl := Subsingleton.elim 0 i <;>
      exact Points.ext fun c ↦ by simp
  have h1 : ψ = RepRing.mk H 1 := PiTensorProduct.algHom_ext fun i ↦ congrArg Points.hom (h0 i)
  exact ⟨_, DFunLike.congr_fun h1 w⟩

/-- **A function on the character variety of the torus** comes from an invariant function of two
points. -/
theorem exists_invariant_productMap_eq {μ : H →ₗ[ℂ] ℂ} (hμ : RightComodule.IsNormalizedIntegral μ)
    {z : RepRing H 1} (hz : z ∈ CoordinateRing H 1) : ∃ F : H ⊗[ℂ] H,
      (∀ (A : Type) [CommRing A] [Algebra ℂ A] (g x y : Points ℂ H A),
        Algebra.TensorProduct.productMap (g * x * g⁻¹).hom (g * y * g⁻¹).hom F =
          Algebra.TensorProduct.productMap x.hom y.hom F) ∧
      Algebra.TensorProduct.productMap (repPoint H 1 (.inr 0)).hom (repPoint H 1 (.inl 0)).hom F =
        z := by
  let u : Points ℂ H (H ⊗[ℂ] H) := .of Algebra.TensorProduct.includeLeft
  let v : Points ℂ H (H ⊗[ℂ] H) := .of Algebra.TensorProduct.includeRight
  obtain ⟨F', hF'⟩ := exists_productMap_repPoint_eq z
  have hF {A : Type} [CommRing A] [Algebra ℂ A] (x y : Points ℂ H A) :
      Algebra.TensorProduct.productMap x.hom y.hom (conjAverage μ F' u v) =
        conjAverage μ F' x y := by
    rw [map_conjAverage]
    congr 1 <;> exact Points.ext fun a ↦ by simp [u, v]
  refine ⟨conjAverage μ F' u v, fun A _ _ g x y ↦ by rw [hF, hF, conjAverage_conj hμ], ?_⟩
  have h1 (i : Loops 1) : Points.map (ShortProofs.GoodLocus.repCoact H 1) (repPoint H 1 i) =
      movedPoint (repPoint H 1 i) := ShortProofs.GoodLocus.map_repCoact (AlgHom.id _ _) i
  have h2 : ShortProofs.GoodLocus.repCoact H 1 z = z ⊗ₜ 1 :=
    RightComodule.mem_invariants.1 (ShortProofs.GoodLocus.mem_invariants_iff.2 hz)
  rw [← hF', apply_productMap, h1, h1, hF'] at h2
  rw [hF, conjAverage, h2, legContract_tmul, hμ.map_one, one_smul]

/-- The representation of the torus given by two commuting points. -/
def pairRepresentation {x y : Points ℂ H ℂ} (hxy : Commute x y) : Representation H 1 :=
  ⟨Sum.elim (fun _ ↦ y) fun _ ↦ x, by
    simpa [commutatorProduct, commutatorElement_eq_one_iff_commute] using hxy.symm⟩

theorem eval_pairRepresentation {x y : Points ℂ H ℂ} (hxy : Commute x y) (F : H ⊗[ℂ] H) :
    (pairRepresentation hxy).eval (Algebra.TensorProduct.productMap (repPoint H 1 (.inr 0)).hom
      (repPoint H 1 (.inl 0)).hom F) = Algebra.TensorProduct.productMap x.hom y.hom F := by
  have h (i : Loops 1) : Points.map (pairRepresentation hxy).eval (repPoint H 1 i) =
      (pairRepresentation hxy).1 i := map_framedLift_universalPoint _ i
  rw [apply_productMap, h, h]
  rfl

/-- **Functions on the character variety of the torus**: such a function is zero if it vanishes at
the representations whose first point lies in `P`, and `P` contains enough points of finite order
of a translate of every maximal torus fixed by two commuting semisimple points. -/
theorem eq_zero_of_mem_coordinateRing [Algebra.FiniteType ℂ H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive ℂ H) {ℓ : ℕ} (hℓ : 0 < ℓ) {P : Set (Points ℂ H ℂ)}
    (hP : ∀ s t : Points ℂ H ℂ, Commute s t →
      Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) s.hom) →
      Module.End.IsSemisimple (PointDerivation.adjoint (k := ℂ) t.hom) →
      ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
        (φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ X), IsFixedTorus s t φ →
      ∃ τ₀, ∀ τ : Points ℂ (AddMonoidAlgebra ℂ X) ℂ, (∃ m, 0 < m ∧ m.Coprime ℓ ∧ τ ^ m = 1) →
        t * torusPoints φ τ₀ * torusPoints φ τ ∈ P)
    {μ : H →ₗ[ℂ] ℂ} (hμ : RightComodule.IsNormalizedIntegral μ) {z : RepRing H 1}
    (hz : z ∈ CoordinateRing H 1)
    (h : ∀ ρ : Representation H 1, ρ.1 (.inl 0) ∈ P → ρ.eval z = 0) : z = 0 := by
  obtain ⟨F, hF, rfl⟩ := exists_invariant_productMap_eq hμ hz
  refine productMap_eq_zero hH hℓ hP hF (fun x y hxy hy ↦ ?_) commute_repPoint
  rw [← eval_pairRepresentation hxy]
  exact h _ hy

end StatementNotions.CommutingPairs

end
