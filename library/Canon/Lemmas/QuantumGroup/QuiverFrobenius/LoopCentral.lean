/-
The matrix `C` of the reflection algebra at the loops of a quiver.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.FrobeniusCentral
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionCentral

/-!
# The matrix `C` at the loops

At a loop the images of `C` commute with both matrices of the loop.  A block homomorphism of a
vertex conjugates the matrices of a loop there by blocks and fixes those of every other loop, so
it fixes the images of `C`.

* `QuantumGroup.QuiverFrobenius.IsGauged.apply_reflectionCoeff`: the invariance.
* `QuantumGroup.QuiverFrobenius.isLoopCentral_reflectionCoeff`: `C` has the properties asked of
  loops.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

open Matrix SourceTargetQuiver

namespace QuantumGroup.QuiverFrobenius

section Gauged

variable {k : Type*} [Field k] {q : kˣ} {A : Type*} [Ring A] [Algebra k A] {V : Type*}
  {d : V → ℕ} {n : Type*} [Fintype n] [DecidableEq n] {Λ : A →ₐ[k] Matrix n n A}
  {S S' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) (Matrix n n k)}

/-- A transformed matrix between equal vertices, its columns indexed like its rows. -/
theorem IsGauged.submatrix_cast {r c : V} {P : Matrix (Fin (d r)) (Fin (d c)) A}
    (h : IsGauged Λ (S r) (S' c) P) (hrc : r = c) :
    IsGauged Λ (S r) (S' r) (P.submatrix id (Fin.cast (congrArg d hrc))) := by
  subst hrc
  simpa using h

/-- A transformed matrix between equal vertices, its rows indexed like its columns. -/
theorem IsGauged.submatrix_cast' {r c : V} {P : Matrix (Fin (d c)) (Fin (d r)) A}
    (h : IsGauged Λ (S c) (S' r) P) (hrc : r = c) :
    IsGauged Λ (S r) (S' r) (P.submatrix (Fin.cast (congrArg d hrc)) id) := by
  subst hrc
  simpa using h

variable {ℓ : ℕ} [DecidableEq V] {v w : V} {Λ : A →ₐ[k] Matrix (Fin (d v)) (Fin (d v)) A}

/-- Block homomorphisms of a vertex fix `C` of a transformed reflection matrix. -/
theorem IsGauged.apply_reflectionCoeff (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    {σ : Bool} (f : ReflectionAlgebra q (d w) →ₐ[k] A)
    (h : IsGauged Λ (vertexFamily d v (glBlock q (d v) σ) w)
      (vertexFamily d v (glBlock q⁻¹ (d v) σ) w) ((reflGen q (d w)).map f))
    (i j : Fin (d w)) :
    Λ (f (reflectionCoeff q (d w) ℓ i j)) =
      Matrix.scalarAlgHom (Fin (d v)) k (f (reflectionCoeff q (d w) ℓ i j)) := by
  by_cases hwv : w = v
  · subst hwv
    rw [IsGauged, vertexFamily_self, vertexFamily_self, Matrix.map_map] at h
    exact map_reflectionCoeff_blocks hq hℓ hℓ1 f (Λ.comp f) (Or.inl rfl) h i j
  · rw [IsGauged, vertexFamily_ne d v _ hwv, vertexFamily_ne d v _ hwv, scalarBlocks,
      map_one_matrix, Matrix.one_mul, Matrix.mul_one] at h
    have e : Λ.comp f = (Matrix.scalarAlgHom (Fin (d v)) k).comp f :=
      reflectionAlgHom_ext fun a b => congrFun (congrFun h a) b
    exact DFunLike.congr_fun e _

end Gauged

variable {k : Type*} [Field k] {q : kˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

theorem map_reflGen_loopHomLeft (e : Q.I₁) (h : Q.s e = Q.t e) :
    (reflGen q (d (Q.s e))).map (loopHomLeft q Q d e h) = loopLeft q Q d e h :=
  Matrix.ext fun i j => reflectionLift_gen (isLoopPair_loop e h).aa (loopLeft_mul e h)
    (mul_loopLeft e h) i j

theorem map_reflGen_loopHomRight (e : Q.I₁) (h : Q.s e = Q.t e) :
    (reflGen q (d (Q.s e))).map (loopHomRight q Q d e h) = loopRight q Q d e h :=
  Matrix.ext fun i j => reflectionLift_gen (isLoopPair_loop e h).dd (loopRight_mul e h)
    (mul_loopRight e h) i j

variable {ℓ : ℕ}

/-- **The matrix `C` of the reflection algebra has the properties asked of loops.** -/
theorem isLoopCentral_reflectionCoeff (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ)
    (hℓ1 : 1 < ℓ) : IsLoopCentral q Q d fun N => reflectionCoeff q N ℓ where
  commute_left e h i j a b := by
    refine ⟨?_, (isLoopPair_loop e h).commute_reflectionCoeff_left hq hℓ hℓ1 _
      (map_reflGen_loopHomLeft e h) i j a b⟩
    rw [← map_reflGen_loopHomLeft e h]
    exact commute_reflectionCoeff_self hq hℓ hℓ1 _ i j a b
  commute_right e h i j a b := by
    refine ⟨(isLoopPair_loop e h).commute_reflectionCoeff_right hq hℓ hℓ1 _
      (map_reflGen_loopHomRight e h) i j a b, ?_⟩
    rw [← map_reflGen_loopHomRight e h]
    exact commute_reflectionCoeff_self hq hℓ hℓ1 _ i j a b
  lambda_left e h i j v σ := by
    refine IsGauged.apply_reflectionCoeff (w := Q.s e) hq hℓ hℓ1 (σ := σ) _ ?_ i j
    rw [map_reflGen_loopHomLeft]
    exact (isGauged_gaugeHom_gen (isExchangeFamily_glBlock d v σ) (.inl e)).submatrix_cast h
  lambda_right e h i j v σ := by
    refine IsGauged.apply_reflectionCoeff (w := Q.s e) hq hℓ hℓ1 (σ := σ) _ ?_ i j
    rw [map_reflGen_loopHomRight]
    exact (isGauged_gaugeHom_gen (isExchangeFamily_glBlock d v σ) (.inr e)).submatrix_cast' h

end QuantumGroup.QuiverFrobenius

end
