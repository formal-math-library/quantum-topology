/-
The local system of the snake matrices along a homomorphism of rings and a change of frames.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.SnakeSystem

/-!
# Base change of the local system of the snake matrices

The snake matrices are natural in the ring of the roots of the coordinates, and so are the local
systems they give.  A change of trivialisation changes only the frames at the sides.

## Main results

* `Surface.IdealTriangulation.monodromy_map`: the monodromy along a homomorphism of rings.
* `Skein.SnakePaths.IsSnakeSystem.map`: the local system along a homomorphism of rings.
* `Skein.SnakePaths.IsSnakeSystem.gauge`: the local system after a change of trivialisation.
-/

open CategoryTheory Surface
open FockGoncharov (classTransport)
open scoped MatrixGroups

noncomputable section

variable {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ}

namespace Surface.IdealTriangulation

theorem edgeSnake_map (j : ℕ) (z : Aˣ) :
    (edgeSnake (n := n) j z).map f = edgeSnake j (Units.map f z) := by
  ext r c
  by_cases h : r = c <;> simp [edgeSnake, h, Matrix.diagonal, apply_ite f]

theorem leftSnake_map (j : ℕ) (z : Aˣ) :
    (leftSnake (n := n) j z).map f = leftSnake j (Units.map f z) := by
  ext r c
  simp [leftSnake, apply_ite f]

theorem rightSnake_map (j : ℕ) (z : Aˣ) :
    (rightSnake (n := n) j z).map f = rightSnake j (Units.map f z) := by
  ext r c
  simp [rightSnake, apply_ite f]

theorem uTurnMatrix_map : (uTurnMatrix n : Matrix _ _ A).map f = uTurnMatrix n := by
  ext r c
  simp [uTurnMatrix, apply_ite f]

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (lam : IdealTriangulation S F E)
  (x : lam.smallVertices n → Aˣ)

theorem coordinateAt_map (g : F) (c : Fin 3 → ℕ) :
    lam.coordinateAt (fun v => Units.map (f : A →* B) (x v)) g c =
      Units.map f (lam.coordinateAt x g c) := by
  unfold coordinateAt
  split_ifs <;> simp

theorem crossingMatrix_map (g : F) (a : Fin 3) :
    (lam.crossingMatrix x g a).map f =
      lam.crossingMatrix (fun v => Units.map (f : A →* B) (x v)) g a := by
  change f.mapMatrix _ = _
  simp only [crossingMatrix, map_list_prod, List.map_map, coordinateAt_map]
  exact congrArg List.prod (List.map_congr_left fun j _ => edgeSnake_map f _ _)

theorem turnMatrix_map (g : F) (a : Fin 3) (left : Bool) :
    (lam.turnMatrix x g a left).map f =
      lam.turnMatrix (fun v => Units.map (f : A →* B) (x v)) g a left := by
  change f.mapMatrix _ = _
  simp only [turnMatrix, map_list_prod, List.map_map, coordinateAt_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp_apply, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  cases left
  · exact rightSnake_map f _ _
  · exact leftSnake_map f _ _

/-- **The monodromy along a homomorphism of rings.** -/
theorem monodromy_map (l : List (F × Fin 3 × Option Bool × ℤ)) :
    (lam.monodromy n x l).map f =
      lam.monodromy n (fun v => Units.map (f : A →* B) (x v)) l := by
  change f.mapMatrix _ = _
  simp only [monodromy, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
  simp only [Function.comp_apply, map_mul]
  refine congrArg₂ (· * ·) (lam.crossingMatrix_map f x _ _) ?_
  have h : ∀ M : Matrix (Fin n) (Fin n) A, ∀ u : Aˣ,
      f.mapMatrix ((u : A) • M) = ((Units.map f u : Bˣ) : B) • M.map f := fun M u => by
    ext r c
    simp
  rw [passageMatrix, h, map_zpow, Units.map_neg_one]
  rcases s.2.2.1 with - | left
  · exact congrArg _ (uTurnMatrix_map f)
  · exact congrArg _ (lam.turnMatrix_map f x _ _ _)

end Surface.IdealTriangulation

namespace Skein.SnakePaths

/-- Matrices that are equal up to sign stay so along a homomorphism of rings. -/
theorem mk_map_eq {a b : SL(n, A)} (h : (a : SL(n, A) ⧸ signGroup n A) = b) :
    (Matrix.SpecialLinearGroup.map f a : SL(n, B) ⧸ signGroup n B) =
      Matrix.SpecialLinearGroup.map f b := by
  obtain ⟨ε, ho, hε⟩ := QuotientGroup.eq.1 h
  refine QuotientGroup.eq.2 ⟨ε, ho, ?_⟩
  rw [← map_inv, ← map_mul]
  change (a⁻¹ * b).1.map f = _
  rw [hε]
  ext r c
  simp [Matrix.one_apply, apply_ite f]

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {x : lam.smallVertices n → Aˣ} {ρ : FundamentalGroupoid S ⥤ SingleObj SL(n, A)}
  {N : F × Fin 3 → SL(n, A)}

/-- **The local system of the snake matrices along a homomorphism of rings** is that of the images
of the roots. -/
theorem IsSnakeSystem.map (h : IsSnakeSystem x ρ N) :
    IsSnakeSystem (fun v => Units.map (f : A →* B) (x v))
      (ρ ⋙ (Matrix.SpecialLinearGroup.map (n := Fin n) f).toFunctor)
      (fun q => Matrix.SpecialLinearGroup.map f (N q)) := by
  have h1 : ∀ q, crossingSL (fun v => Units.map (f : A →* B) (x v)) q =
      Matrix.SpecialLinearGroup.map f (crossingSL x q) := fun q =>
    Subtype.ext (lam.crossingMatrix_map f x _ _).symm
  have h2 : ∀ g a left, turnSL (fun v => Units.map (f : A →* B) (x v)) g a left =
      Matrix.SpecialLinearGroup.map f (turnSL x g a left) := fun g a left =>
    Subtype.ext (lam.turnMatrix_map f x _ _ _).symm
  have h3 : (uTurnSL : SL(n, B)) = Matrix.SpecialLinearGroup.map f uTurnSL :=
    Subtype.ext (IdealTriangulation.uTurnMatrix_map f).symm
  refine ⟨fun {g a left q} hq => ?_, fun {p q} hq => ?_⟩
  · rw [h1, h2, ← map_mul]
    refine (mk_map_eq f (h.turn hq)).trans ?_
    rw [map_mul, map_mul, map_inv, map_inv]
    rfl
  · rw [h1, h3, ← map_mul]
    refine (mk_map_eq f (h.uTurn hq)).trans ?_
    rw [map_mul, map_inv]

/-- **The local system of the snake matrices after a change of trivialisation** `κ`. -/
theorem IsSnakeSystem.gauge (h : IsSnakeSystem x ρ N)
    {ρ' : FundamentalGroupoid S ⥤ SingleObj SL(n, A)} {κ : S → SL(n, A)}
    (hκ : ∀ {a b : S} (φ : Path.Homotopic.Quotient a b),
      classTransport ρ' φ = κ b * classTransport ρ φ * (κ a)⁻¹) :
    IsSnakeSystem x ρ' fun q => N q * (κ (lam.sideMid q))⁻¹ := by
  refine ⟨fun {g a left q} hq => (h.turn hq).trans ?_, fun {p q} hq => (h.uTurn hq).trans ?_⟩
  · rw [hκ, ← lam.sideMid_eq hq.1 hq.2]
    congr 1
    group
  · rw [lam.sideMid_eq hq.1 hq.2]
    congr 1
    group

end Skein.SnakePaths
