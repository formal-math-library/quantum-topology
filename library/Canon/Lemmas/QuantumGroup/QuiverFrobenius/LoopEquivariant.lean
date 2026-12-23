/-
Equivariance of the Frobenius embeddings on the coordinate functions.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Assembly
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeEquivariant
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionInvariance

/-!
# The Frobenius embeddings are equivariant

The homomorphism of a standard action into the convolution algebra sends a loop to `S A S'`, so
by invariance it sends `C (A)` to an `X` with `S'^(ℓ) X = C (A) S'^(ℓ)`, which determines the
action of the quantum group on `C (A)`.  Together with the powers of the arrows this makes both
embeddings equivariant through quantum Frobenius.

* `QuantumGroup.QuiverFrobenius.actsBySteps_reflectionCoeff`: the matrix `C` of a loop.
* `QuantumGroup.QuiverFrobenius.isRestrictedEquivariant_frobMatrix`: the embedding into
  `D_q(Mat(Q, d))°`.
* `QuantumGroup.QuiverFrobenius.isRestrictedEquivariant_quiverPowers`: that into `D_q(Mat(Q, d))`
  for quivers without loops.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver WithConv

namespace QuantumGroup.QuiverFrobenius

open ReductiveDatum

section General

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ} {q : ℂˣ} {A : Type*}
  [Ring A] [Algebra ℂ A] {ℓ : ℕ} {ρ : QuantumGlModuleAlgebra q d A}

theorem ActsBySteps.submatrix_cast {r c : Q.I₀} (h : r = c)
    {M : Matrix (Fin (d r)) (Fin (d r)) A} (hM : ActsBySteps ρ ℓ M) :
    ActsBySteps ρ ℓ (M.submatrix id (Fin.cast (congrArg d h.symm))) := by
  subst h
  simpa using hM

theorem ActsBySteps.submatrix_cast' {r c : Q.I₀} (h : r = c)
    {M : Matrix (Fin (d r)) (Fin (d r)) A} (hM : ActsBySteps ρ ℓ M) :
    ActsBySteps ρ ℓ (M.submatrix (Fin.cast (congrArg d h.symm)) id) := by
  subst h
  simpa using hM

/-- **The matrix `C` of a loop.** -/
theorem actsBySteps_reflectionCoeff (hℓ : Odd ℓ) (h1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    {r : Q.I₀} (f : ReflectionAlgebra q (d r) →ₐ[ℂ] A)
    (hf : ∀ w, ((reflGen q (d r)).map f).map (actionHom (ρ.atVertex w)) =
      rowCoeff A (vertexRep d q w r) * ((reflGen q (d r)).map f).map constHom *
        colCoeff A (dualVertexRep d q w r)) :
    ActsBySteps ρ ℓ ((reflectionCoeff q (d r) ℓ).map f) := fun w h u lft rgt S hS ν n => by
  have hE := (isExchangeFamily_coeff d q w A).exch_self r
  have e := gauge_reflectionCoeff (B := WithConv (VertexUq d q w →ₗ[ℂ] A)) hq hℓ h1
    ((constHom (k := ℂ) (H := VertexUq d q w)).comp f) ((actionHom (ρ.atVertex w)).comp f)
    hE hE hE (fun i j a b => commute_constHom_rowCoeff _ _ a b)
    (fun i j a b => commute_constHom_rowCoeff _ _ a b) (by
      simpa only [Matrix.map_map, AlgHom.coe_comp] using hf w)
  rw [← hS.family.eq_frobeniusStep_of_mul_eq hℓ.pos.ne' (hS.col r) (hS.sq_zero r)
    (M := (reflectionCoeff q (d r) ℓ).map f)
    (X := ((reflectionCoeff q (d r) ℓ).map f).map (actionHom (ρ.atVertex w))) ?_ ν n]
  · rfl
  · simpa only [Matrix.map_map, AlgHom.coe_comp] using e

end General

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}
  {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (h1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)

section Localized

variable {ρ : QuantumGlModuleAlgebra q d (LocalizedQuantumQuiverAlgebra q Q d)}
  (hρ : IsStandardAction (LocalizedQuantumQuiverAlgebra.gen q Q d) ρ)

include hρ in
theorem map_loopLeft_actionHom (e : Q.I₁) (h : Q.s e = Q.t e) (w : Q.I₀) :
    (loopLeft q Q d e h).map (actionHom (ρ.atVertex w)) =
      rowCoeff _ (vertexRep d q w (Q.s e)) * (loopLeft q Q d e h).map constHom *
        colCoeff _ (dualVertexRep d q w (Q.s e)) := by
  have := congrArg (fun M => M.submatrix id (Fin.cast (congrArg d h)))
    (actionHom_gen hρ w (.inl e))
  exact this.trans (gauge_submatrix (S := fun v => rowCoeff _ (vertexRep d q w v))
    (S' := fun v => colCoeff _ (dualVertexRep d q w v)) _ h)

include hρ in
theorem map_loopRight_actionHom (e : Q.I₁) (h : Q.s e = Q.t e) (w : Q.I₀) :
    (loopRight q Q d e h).map (actionHom (ρ.atVertex w)) =
      rowCoeff _ (vertexRep d q w (Q.s e)) * (loopRight q Q d e h).map constHom *
        colCoeff _ (dualVertexRep d q w (Q.s e)) := by
  have := congrArg (fun M => M.submatrix (Fin.cast (congrArg d h)) id)
    (actionHom_gen hρ w (.inr e))
  exact this.trans (gauge_submatrix' (S := fun v => rowCoeff _ (vertexRep d q w v))
    (S' := fun v => colCoeff _ (dualVertexRep d q w v)) _ h)

include hρ hℓ h1 hq in
/-- The quantum group acts by steps on the images of the coordinate functions. -/
theorem actsBySteps_frobMatrix (x : Q.I₁ ⊕ Q.I₁) :
    ActsBySteps ρ ℓ (frobMatrix q Q d ℓ (fun N => reflectionCoeff q N ℓ) x) := by
  have hG := (isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).toIsQuiverFamily
  rcases x with e | e <;> simp only [frobMatrix] <;> split_ifs with h
  · refine (actsBySteps_reflectionCoeff hℓ h1 hq _ fun w => ?_).submatrix_cast h
    rw [show (reflGen q _).map (loopHomLeft q Q d e h) = loopLeft q Q d e h from
      Matrix.ext fun i j => reflectionLift_gen _ _ _ i j]
    exact map_loopLeft_actionHom hρ e h w
  · exact (actsBySteps_pow hℓ hq hρ (.inl e) h (hG.edge e h).xx).smul _
  · refine (actsBySteps_reflectionCoeff hℓ h1 hq _ fun w => ?_).submatrix_cast' h
    rw [show (reflGen q _).map (loopHomRight q Q d e h) = loopRight q Q d e h from
      Matrix.ext fun i j => reflectionLift_gen _ _ _ i j]
    exact map_loopRight_actionHom hρ e h w
  · exact actsBySteps_pow hℓ hq hρ (.inr e) (Ne.symm h) (hG.edge e h).dd

include hρ hℓ h1 hq in
/-- **The embedding into `D_q(Mat(Q, d))°` is equivariant.** -/
theorem isRestrictedEquivariant_frobMatrix
    (hFr : ∀ w, (gl (d w)).IsQuantumFrobenius q ((gl (d w)).quantumFrobenius q))
    {σ : GlModuleAlgebra d (QuiverCoordinateRing ℂ Q d)}
    (hσ : IsNaturalAction (QuiverCoordinateRing.gen ℂ Q d) σ)
    (φ : QuiverCoordinateRing ℂ Q d →ₐ[ℂ] LocalizedQuantumQuiverAlgebra q Q d)
    (hφ : ∀ x i j, φ (QuiverCoordinateRing.gen ℂ Q d x i j) =
      frobMatrix q Q d ℓ (fun N => reflectionCoeff q N ℓ) x i j) :
    IsRestrictedEquivariant σ ρ φ := by
  refine isRestrictedEquivariant_of_actsBySteps hσ ρ φ hFr hℓ hq fun x => ?_
  rw [show (QuiverCoordinateRing.gen ℂ Q d x).map φ = _ from Matrix.ext (hφ x)]
  exact actsBySteps_frobMatrix hℓ h1 hq hρ x

end Localized

include hℓ hq in
/-- **The embedding into `D_q(Mat(Q, d))` of a quiver without loops is equivariant.** -/
theorem isRestrictedEquivariant_quiverPowers
    {ρ : QuantumGlModuleAlgebra q d (QuantumQuiverAlgebra q Q d)}
    (hρ : IsStandardAction (QuantumQuiverAlgebra.gen q Q d) ρ)
    (hFr : ∀ w, (gl (d w)).IsQuantumFrobenius q ((gl (d w)).quantumFrobenius q))
    (hne : ∀ e, Q.s e ≠ Q.t e)
    {σ : GlModuleAlgebra d (QuiverCoordinateRing ℂ Q d)}
    (hσ : IsNaturalAction (QuiverCoordinateRing.gen ℂ Q d) σ)
    (φ : QuiverCoordinateRing ℂ Q d →ₐ[ℂ] QuantumQuiverAlgebra q Q d)
    (hφ : ∀ x i j, φ (QuiverCoordinateRing.gen ℂ Q d x i j) = quiverPowers q ℓ Q d x i j) :
    IsRestrictedEquivariant σ ρ φ := by
  have hG := isQuiverFamily_gen (q := q) (Q := Q) (d := d)
  refine isRestrictedEquivariant_of_actsBySteps hσ ρ φ hFr hℓ hq fun x => ?_
  rw [show (QuiverCoordinateRing.gen ℂ Q d x).map φ = _ from Matrix.ext (hφ x)]
  rcases x with e | e
  · exact (actsBySteps_pow hℓ hq hρ (.inl e) (hne e) (hG.edge e (hne e)).xx).smul _
  · exact actsBySteps_pow hℓ hq hρ (.inr e) (Ne.symm (hne e)) (hG.edge e (hne e)).dd

end QuantumGroup.QuiverFrobenius

end
