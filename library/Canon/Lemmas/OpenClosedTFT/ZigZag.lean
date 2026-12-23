/-
The zig-zag identities of the circle and of the interval.
-/
import Canon.Lemmas.Frobenius.OpenClosed.Identities
import Canon.Lemmas.OpenClosedTFT.GeneratedData
import Canon.Lemmas.OpenClosedTFT.Relations.WordGenerators

/-!
# Zig-zag identities

In `2Cob^ext` the copairing, a disc followed by the co-pants, and the pairing, the pants followed by
a cap, cancel on either side, and likewise for the interval with the half discs and the strips
[Lauda–Pfeiffer, (3.47) and (3.49)].  Read on the states of a theory, every state is the
contraction of the copairing with the form against it.

## Main results

* `OpenClosedWord.zigzag_circle_left`, `OpenClosedWord.zigzag_circle_right`,
  `OpenClosedWord.zigzag_interval_left`, `OpenClosedWord.zigzag_interval_right`.
* `OpenClosedTQFT.closed_zigzag_left`, `OpenClosedTQFT.closed_zigzag_right`,
  `OpenClosedTQFT.open_zigzag_left`, `OpenClosedTQFT.open_zigzag_right`.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj
open scoped TensorProduct CategoryTheory.Obj

attribute [local instance] Functor.obj.instComonObj

universe u

noncomputable section

namespace OpenClosedWord

open OpenClosedTFT

/-- The copairing and the pairing of the circle cancel, the copairing on the left. -/
theorem zigzag_circle_left :
    (discHom ≫ copantsHom) ▷ circle ≫ (α_ circle circle circle).hom ≫
        circle ◁ (pantsHom ≫ capHom) =
      (λ_ circle).hom ≫ (ρ_ circle).inv := by
  letI := planarGenerators.frobeniusCircle
  have h := StateSum.zigzag_left circle
  simp [monoidalComp] at h ⊢
  exact h

/-- The copairing and the pairing of the circle cancel, the copairing on the right. -/
theorem zigzag_circle_right :
    circle ◁ (discHom ≫ copantsHom) ≫ (α_ circle circle circle).inv ≫
        (pantsHom ≫ capHom) ▷ circle =
      (ρ_ circle).hom ≫ (λ_ circle).inv := by
  letI := planarGenerators.frobeniusCircle
  have h := StateSum.zigzag_right circle
  simp [monoidalComp] at h ⊢
  exact h

/-- The copairing and the pairing of the interval cancel, the copairing on the left. -/
theorem zigzag_interval_left :
    (halfDiscHom ≫ splitHom) ▷ interval ≫ (α_ interval interval interval).hom ≫
        interval ◁ (mergeHom ≫ halfDiscCapHom) =
      (λ_ interval).hom ≫ (ρ_ interval).inv := by
  letI := planarGenerators.frobeniusInterval
  have h := StateSum.zigzag_left interval
  simp [monoidalComp] at h ⊢
  exact h

/-- The copairing and the pairing of the interval cancel, the copairing on the right. -/
theorem zigzag_interval_right :
    interval ◁ (halfDiscHom ≫ splitHom) ≫ (α_ interval interval interval).inv ≫
        (mergeHom ≫ halfDiscCapHom) ▷ interval =
      (ρ_ interval).hom ≫ (λ_ interval).inv := by
  letI := planarGenerators.frobeniusInterval
  have h := StateSum.zigzag_right interval
  simp [monoidalComp] at h ⊢
  exact h

end OpenClosedWord

namespace OpenClosedTQFT

open OpenClosedWord OpenClosedTFT

variable {k : Type u} [Field k]

section Frobenius

variable (X : ModuleCat.{u} k) [FrobeniusObj X]

/-- In vector spaces: contracting the right leg of the copairing against a vector gives it back. -/
theorem contract_right (x : X) :
    TensorProduct.rid k X (TensorProduct.map LinearMap.id
      (ε[X].hom ∘ₗ (TensorProduct.curry μ[X].hom).flip x) ((η[X] ≫ Δ[X]).hom (1 : k))) = x := by
  have h := congrArg (fun f => (ρ_ X).hom.hom (f.hom ((1 : k) ⊗ₜ[k] x)))
    (StateSum.zigzag_left X)
  simp [monoidalComp] at h
  refine Eq.trans ?_ h
  generalize Δ[X].hom (η[X].hom 1) = c
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]

/-- In vector spaces: contracting the left leg of the copairing against a vector gives it back. -/
theorem contract_left (x : X) :
    TensorProduct.lid k X (TensorProduct.map (ε[X].hom ∘ₗ TensorProduct.curry μ[X].hom x)
      LinearMap.id ((η[X] ≫ Δ[X]).hom (1 : k))) = x := by
  have h := congrArg (fun f => (λ_ X).hom.hom (f.hom (x ⊗ₜ[k] (1 : k))))
    (StateSum.zigzag_right X)
  simp [monoidalComp] at h
  refine Eq.trans ?_ h
  generalize Δ[X].hom (η[X].hom 1) = c
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]

end Frobenius

variable (Z : OpenClosedTQFT (ModuleCat.{u} k))

/-- The contraction of the right leg, for the image of a Frobenius object. -/
theorem contract_image_right (w : OpenClosedWord) [FrobeniusObj w] (x : Z.obj w) :
    TensorProduct.rid k (Z.obj w) (TensorProduct.map LinearMap.id
      ((Z.map ε[w] ≫ Functor.OplaxMonoidal.η Z.toFunctor).hom ∘ₗ
        (TensorProduct.curry (Functor.LaxMonoidal.μ Z.toFunctor w w ≫ Z.map μ[w]).hom).flip x)
      ((Functor.LaxMonoidal.ε Z.toFunctor ≫ Z.map (η[w] ≫ Δ[w]) ≫
        Functor.OplaxMonoidal.δ Z.toFunctor w w).hom (1 : k))) = x := by
  letI := FrobeniusObj.map Z.toFunctor w
  rw [Z.toFunctor.map_comp]
  exact contract_right (Z.obj w) x

/-- The contraction of the left leg, for the image of a Frobenius object. -/
theorem contract_image_left (w : OpenClosedWord) [FrobeniusObj w] (x : Z.obj w) :
    TensorProduct.lid k (Z.obj w) (TensorProduct.map
      ((Z.map ε[w] ≫ Functor.OplaxMonoidal.η Z.toFunctor).hom ∘ₗ
        TensorProduct.curry (Functor.LaxMonoidal.μ Z.toFunctor w w ≫ Z.map μ[w]).hom x)
      LinearMap.id
      ((Functor.LaxMonoidal.ε Z.toFunctor ≫ Z.map (η[w] ≫ Δ[w]) ≫
        Functor.OplaxMonoidal.δ Z.toFunctor w w).hom (1 : k))) = x := by
  letI := FrobeniusObj.map Z.toFunctor w
  rw [Z.toFunctor.map_comp]
  exact contract_left (Z.obj w) x

/-- Every closed state is the contraction of the right leg of the copairing against it. -/
theorem closed_zigzag_right (x : Z.obj circle) :
    TensorProduct.rid k (Z.obj circle) (TensorProduct.map LinearMap.id
      (Z.closedCounit ∘ₗ Z.closedMul.flip x)
      ((Functor.LaxMonoidal.ε Z.toFunctor ≫ Z.map (discHom ≫ copantsHom) ≫ Functor.OplaxMonoidal.δ Z.toFunctor circle circle).hom (1 : k))) =
      x := by
  exact @contract_image_right k _ Z circle planarGenerators.frobeniusCircle x

/-- Every closed state is the contraction of the left leg of the copairing against it. -/
theorem closed_zigzag_left (x : Z.obj circle) :
    TensorProduct.lid k (Z.obj circle) (TensorProduct.map (Z.closedCounit ∘ₗ Z.closedMul x)
      LinearMap.id
      ((Functor.LaxMonoidal.ε Z.toFunctor ≫ Z.map (discHom ≫ copantsHom) ≫ Functor.OplaxMonoidal.δ Z.toFunctor circle circle).hom (1 : k))) =
      x := by
  exact @contract_image_left k _ Z circle planarGenerators.frobeniusCircle x

/-- Every open state is the contraction of the right leg of the copairing against it. -/
theorem open_zigzag_right (a : Z.obj interval) :
    TensorProduct.rid k (Z.obj interval) (TensorProduct.map LinearMap.id
      (Z.openCounit ∘ₗ Z.openMul.flip a)
      ((Functor.LaxMonoidal.ε Z.toFunctor ≫ Z.map (halfDiscHom ≫ splitHom) ≫
        Functor.OplaxMonoidal.δ Z.toFunctor interval interval).hom (1 : k))) = a := by
  exact @contract_image_right k _ Z interval planarGenerators.frobeniusInterval a

/-- Every open state is the contraction of the left leg of the copairing against it. -/
theorem open_zigzag_left (a : Z.obj interval) :
    TensorProduct.lid k (Z.obj interval) (TensorProduct.map (Z.openCounit ∘ₗ Z.openMul a)
      LinearMap.id
      ((Functor.LaxMonoidal.ε Z.toFunctor ≫ Z.map (halfDiscHom ≫ splitHom) ≫
        Functor.OplaxMonoidal.δ Z.toFunctor interval interval).hom (1 : k))) = a := by
  exact @contract_image_left k _ Z interval planarGenerators.frobeniusInterval a

end OpenClosedTQFT

end
