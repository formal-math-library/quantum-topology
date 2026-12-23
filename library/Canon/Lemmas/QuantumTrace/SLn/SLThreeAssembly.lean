/-
The SL3 quantum trace of a punctured surface, from the existence of the SLn quantum trace and
its classical limit.
-/
import Canon.Lemmas.QuantumTrace.SLn.SnakeCorner
import Canon.Lemmas.QuantumTrace.SLn.Classical.GenericVertical
import Canon.Lemmas.QuantumTrace.SLn.Tighten.GenericRepresentative
import Canon.Lemmas.QuantumTrace.SLn.TorusDescent
import Canon.Lemmas.QuantumTrace.SLn.TraceBaseChange
import Canon.Lemmas.QuantumTrace.SLn.TraceSymmetry
import Canon.Lemmas.Skein.SLnCut.Descent
import Canon.Lemmas.Skein.SLnSkein.Coefficients
import Canon.Lemmas.Surface.PuncturedBorderedComponents
import Canon.Surface.PuncturedBordered
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homotopy.Contractible

/-!
# The `SL₃` quantum trace from the `SLₙ` quantum trace

Over `ℤ[t, t⁻¹]` a quantum trace at `t` gives, on closed webs of a surface without boundary, an
algebra homomorphism at `ω = t²` to the cube-root Fock–Goncharov torus, because its coefficients
there are even in `t`.  Substituting a complex number for `ω` in it gives an algebra homomorphism
again, and at `ω = 1` it is the complex quantum trace at `1`, whose values on knots are given by
the classical limit.

## Main results

* `Skein.exists_descendedTrace`: the trace at `ω = t²`.
* `Skein.exists_slThreeQuantumTrace_of_trace`: the `SL₃` quantum trace with its specialisations
  and its classical values.
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

universe u v t

namespace Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {F : Type v} {E : Type t} [Fintype F] {lam : Surface.IdealTriangulation S F E}

/-- **Descent of a quantum trace to `ω = t²`.**  A quantum trace at `t` over `ℤ[t, t⁻¹]` that on
disjoint triangles is invariant under `t ↦ -t` has on closed webs of a surface without boundary the
values, with `t²` put for `ω`, of an algebra homomorphism at `ω` to the torus of the exchange
form. -/
theorem exists_descendedTrace {q : (LaurentPolynomial ℤ)ˣ}
    (hq : (q : LaurentPolynomial ℤ) = LaurentPolynomial.T 1)
    (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein 3 o (LaurentPolynomial ℤ) (q ^ 3) →ₐ[LaurentPolynomial ℤ]
            FockGoncharovTorus (LaurentPolynomial ℤ) q lam 3))
    (hTr : IsSLnQuantumTrace 3 q Tr) (h : lam.IsSmooth (𝓡∂ 2) o) (hb : (𝓡∂ 2).boundary S = ∅)
    (hsplit : ∀ (S S₀ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S]
      [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀]
      (o : Manifold.Orientation (𝓡∂ 2) S) (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
      (a b : Set S₀) (pr : S₀ → S), IsPuncturedBordered o → IsEdgeGluing o₀ o a b pr →
      ∃ θ : StatedSLnSkein 3 o (LaurentPolynomial ℤ) (q ^ 3) →ₐ[LaurentPolynomial ℤ]
          StatedSLnSkein 3 o₀ (LaurentPolynomial ℤ) (q ^ 3),
        StatedSLnSkein.IsSplittingHom a b pr θ)
    (htri : ∀ (D : Type u) [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
      [IsManifold (𝓡∂ 2) ∞ D] (o : Manifold.Orientation (𝓡∂ 2) D)
      (F : Type v) (E : Type t) [Fintype F] (τ : Surface.IdealTriangulation D F E)
      (hτ : τ.IsSmooth (𝓡∂ 2) o),
      Function.Injective (fun p : F × Fin 3 => τ.side p.1 p.2) →
      ∀ Ψ : FockGoncharovTorus (LaurentPolynomial ℤ) q τ 3 →+*
          FockGoncharovTorus (LaurentPolynomial ℤ) q τ 3,
        (∀ r x, Ψ (r • x) = LaurentPolynomial.negVariable r • Ψ x) →
        (∀ a, Ψ (QuantumTorus.e q (τ.nForm 3) a) =
          ((-1 : LaurentPolynomial ℤ) ^ (τ.sideParity a).val) •
            QuantumTorus.e q (τ.nForm 3) a) →
        ∀ W, Ψ (Tr D o F E τ hτ (StatedSLnSkein.mk o _ _ W)) =
          ((-1 : LaurentPolynomial ℤ) ^ W.vertices.ncard) •
            Tr D o F E τ hτ (StatedSLnSkein.mk o _ _ W)) :
    ∃ T : SLnSkeinAlgebra 3 o (LaurentPolynomial ℤ) (q ^ 3) →ₐ[LaurentPolynomial ℤ]
        QuantumTorus (LaurentPolynomial ℤ) q (lam.exchangeForm 3),
      ∀ (W : {W : FramedWeb (𝓡∂ 2) S 3 // W.IsClosed})
        (k : (lam.smallVertices 3 → ℤ) →₀ LaurentPolynomial ℤ),
        T (SLnSkeinAlgebra.mk o _ _ W) =
            k.sum (fun a r => r • QuantumTorus.e q (lam.exchangeForm 3) a) →
        Tr S o F E lam h (StatedSLnSkein.mk o _ _ W.1) =
          k.sum (fun a r => LaurentPolynomial.squareVariable r •
            QuantumTorus.e q (lam.nForm 3) a) := by
  set d := LaurentPolynomial.squareVariable with hd
  have hd1 : d (q : LaurentPolynomial ℤ) =
      ((q ^ 2 : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) := by
    have hu : (LaurentPolynomial.isUnit_T (1 : ℤ)).unit = q := Units.ext hq.symm
    rw [hd, LaurentPolynomial.squareVariable, hq, LaurentPolynomial.eval₂_T, zpow_one, hu]
  have hp : Units.map (d : LaurentPolynomial ℤ →* LaurentPolynomial ℤ) (q ^ 3) = (q ^ 3) ^ 2 := by
    have hz2 : Units.map (d : LaurentPolynomial ℤ →* LaurentPolynomial ℤ) q = q ^ 2 :=
      Units.ext hd1
    rw [map_pow, hz2, ← pow_mul, ← pow_mul]
  obtain ⟨β, hβr, hβ⟩ := SLnSkeinAlgebra.exists_baseChange (o := o) (n := 3) d hp
  obtain ⟨i, hi⟩ := SLnSkeinAlgebra.exists_algHom_stated (o := o) (n := 3) (q ^ 3)
  obtain ⟨ιT, hinj, hιs, hιe, hιrange⟩ := QuantumTorus.exists_halvingEmbedding d
    LaurentPolynomial.squareVariable_injective hd1 (lam.nForm_eq_two_mul_exchangeForm hb)
  let g := ((Tr S o F E lam h).comp i).toRingHom.comp β
  have hgW : ∀ W, g (SLnSkeinAlgebra.mk o _ _ W) =
      Tr S o F E lam h (StatedSLnSkein.mk o _ _ W.1) := fun W => by
    change Tr S o F E lam h (i (β _)) = _
    rw [hβ, hi]
  have hgr : ∀ r, g (algebraMap _ _ r) = ιT (algebraMap _ _ r) := fun r => by
    change Tr S o F E lam h (i (β _)) = _
    rw [hβr, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, hιs, map_one]
  have hσ : LaurentPolynomial.negVariable (q : LaurentPolynomial ℤ) =
      -(q : LaurentPolynomial ℤ) := by
    rw [LaurentPolynomial.negVariable, hq, LaurentPolynomial.eval₂_T, zpow_one, Units.val_neg,
      IsUnit.unit_spec]
  have hrange : ∀ x, g x ∈ ιT.range := by
    intro x
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective (LaurentPolynomial ℤ)
      (slnSkeinRel 3 o (LaurentPolynomial ℤ) (q ^ 3)) x
    induction y with
    | grade0 r =>
      exact ⟨algebraMap _ _ r,
        (hgr r).symm.trans (congrArg g ((RingQuot.mkAlgHom _ _).commutes r).symm)⟩
    | grade1 W =>
      refine hιrange _ fun a => LaurentPolynomial.mem_range_squareVariable ?_
      change LaurentPolynomial.negVariable
        (QuantumTorus.coeff q (lam.nForm 3) (g (SLnSkeinAlgebra.mk o _ _ W)) a) =
          QuantumTorus.coeff q (lam.nForm 3) (g (SLnSkeinAlgebra.mk o _ _ W)) a
      rw [hgW]
      exact coeff_trace_fixed LaurentPolynomial.negVariable_negVariable hσ hsplit Tr hTr htri h hb
        W.2 a
    | mul a b ha hb => rw [map_mul, map_mul]; exact mul_mem ha hb
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
  choose y hy using hrange
  refine ⟨{ toFun := y
            map_one' := hinj (by rw [hy, map_one, map_one])
            map_mul' := fun a b => hinj (by rw [hy, map_mul, map_mul, hy, hy])
            map_zero' := hinj (by rw [hy, map_zero, map_zero])
            map_add' := fun a b => hinj (by rw [hy, map_add, map_add, hy, hy])
            commutes' := fun r => hinj (by rw [hy, hgr]) }, fun W k hk => ?_⟩
  have h1 := congrArg ιT hk
  rw [map_finsuppSum] at h1
  simp only [hιs, hιe] at h1
  exact ((hgW W).symm.trans (hy _).symm).trans h1

/-- **The `SL₃` quantum trace of a punctured surface**, from the existence and uniqueness of the
splitting homomorphisms, a quantum trace at `t` that on disjoint triangles is invariant under
`t ↦ -t`, and the classical limit for `n = 3`. -/
theorem exists_slThreeQuantumTrace_of_trace
    (hsplit : ∀ (R : Type) [CommRing R] [IsDomain R] (w : Rˣ)
      (S S₀ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S]
        [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
        [IsManifold (𝓡∂ 2) ∞ S₀]
        (o : Manifold.Orientation (𝓡∂ 2) S) (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
        (a b : Set S₀) (pr : S₀ → S), Surface.IsPuncturedBordered o →
        Surface.IsEdgeGluing o₀ o a b pr →
        ∃! θ : StatedSLnSkein 3 o R (w ^ 3) →ₐ[R] StatedSLnSkein 3 o₀ R (w ^ 3),
          StatedSLnSkein.IsSplittingHom a b pr θ)
    (htrace : ∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
          [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
          (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
          lam.IsSmooth (𝓡∂ 2) o →
            (StatedSLnSkein 3 o (LaurentPolynomial ℤ)
                ((LaurentPolynomial.isUnit_T (1 : ℤ)).unit ^ 3) →ₐ[LaurentPolynomial ℤ]
              FockGoncharovTorus (LaurentPolynomial ℤ) (LaurentPolynomial.isUnit_T (1 : ℤ)).unit
                lam 3),
      IsSLnQuantumTrace 3 _ Tr ∧
      ∀ (D : Type u) [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
        [IsManifold (𝓡∂ 2) ∞ D] (o : Manifold.Orientation (𝓡∂ 2) D)
        (F : Type v) (E : Type t) [Fintype F] (τ : Surface.IdealTriangulation D F E)
        (hτ : τ.IsSmooth (𝓡∂ 2) o),
        Function.Injective (fun p : F × Fin 3 => τ.side p.1 p.2) →
        ∀ Ψ : FockGoncharovTorus (LaurentPolynomial ℤ) (LaurentPolynomial.isUnit_T (1 : ℤ)).unit
              τ 3 →+*
            FockGoncharovTorus (LaurentPolynomial ℤ) (LaurentPolynomial.isUnit_T (1 : ℤ)).unit τ 3,
          (∀ r x, Ψ (r • x) = LaurentPolynomial.negVariable r • Ψ x) →
          (∀ a, Ψ (QuantumTorus.e _ (τ.nForm 3) a) =
            ((-1 : LaurentPolynomial ℤ) ^ (τ.sideParity a).val) •
              QuantumTorus.e _ (τ.nForm 3) a) →
          ∀ W, Ψ (Tr D o F E τ hτ (StatedSLnSkein.mk o _ _ W)) =
            ((-1 : LaurentPolynomial ℤ) ^ W.vertices.ncard) •
              Tr D o F E τ hτ (StatedSLnSkein.mk o _ _ W))
    (hclass : ∀ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein 3 o ℂ ((1 : ℂˣ) ^ 3) →ₐ[ℂ] FockGoncharovTorus ℂ (1 : ℂˣ) lam 3),
      IsSLnQuantumTrace 3 1 Tr →
      ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E)
        (h : lam.IsSmooth (𝓡∂ 2) o), Surface.IsPuncturedBordered o →
      ∀ α : C(AddCircle (1 : ℝ), S), Surface.IsGenericLoop (𝓡∂ 2) α →
        (α.Nullhomotopic ∨ ∃ β : C(AddCircle (1 : ℝ), S), α.Homotopic β ∧
          Surface.IsGenericLoop (𝓡∂ 2) β ∧ ∃ l, lam.IsTightLoop β l) ∧
        ∀ (W : FramedWeb (𝓡∂ 2) S 3) (x : lam.smallVertices 3 → ℂˣ), W.IsVerticalKnot α →
          (∀ (β : C(AddCircle (1 : ℝ), S)) (l : List (F × Fin 3 × Bool)),
            α.Homotopic β → Surface.IsGenericLoop (𝓡∂ 2) β → lam.IsTightLoop β l →
            FockGoncharovTorus.eval x
                (Tr S o F E lam h (StatedSLnSkein.mk o ℂ ((1 : ℂˣ) ^ 3) W)) =
              (-1) ^ ((3 - 1) * ({p | ∃ a b, a ≠ b ∧ α a = p ∧ α b = p}.ncard +
                  {p | ∃ a b, a ≠ b ∧ β a = p ∧ β b = p}.ncard)) *
                Matrix.trace (lam.monodromy 3 x (l.map fun s => (s.1, s.2.1, some s.2.2, 0)))) ∧
          (α.Nullhomotopic →
            FockGoncharovTorus.eval x
                (Tr S o F E lam h (StatedSLnSkein.mk o ℂ ((1 : ℂˣ) ^ 3) W)) =
              (-1) ^ ((3 - 1) * ({p | ∃ a b, a ≠ b ∧ α a = p ∧ α b = p}.ncard + 1)) * 3))
    (hS : Surface.IsPuncturedBordered o) (hb : (𝓡∂ 2).boundary S = ∅)
    (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ Tr : SLnSkeinAlgebra 3 o (LaurentPolynomial ℤ)
          ((LaurentPolynomial.isUnit_T (1 : ℤ)).unit ^ 3) →ₐ[LaurentPolynomial ℤ]
        QuantumTorus (LaurentPolynomial ℤ) (LaurentPolynomial.isUnit_T (1 : ℤ)).unit
          (lam.exchangeForm 3),
      (∀ c : ℂˣ, ∃ Tc : SLnSkeinAlgebra 3 o ℂ (c ^ 3) →ₐ[ℂ] QuantumTorus ℂ c (lam.exchangeForm 3),
        ∀ (W : {W : FramedWeb (𝓡∂ 2) S 3 // W.IsClosed})
          (k : (lam.smallVertices 3 → ℤ) →₀ LaurentPolynomial ℤ),
          Tr (SLnSkeinAlgebra.mk o _ _ W) =
              k.sum (fun a r => r • QuantumTorus.e _ (lam.exchangeForm 3) a) →
          Tc (SLnSkeinAlgebra.mk o ℂ (c ^ 3) W) =
              k.sum (fun a r => LaurentPolynomial.eval₂ (Int.castRingHom ℂ) c r •
                QuantumTorus.e c (lam.exchangeForm 3) a)) ∧
      ∀ (γ : C(AddCircle (1 : ℝ), S)) (W : {W : FramedWeb (𝓡∂ 2) S 3 // W.IsClosed}),
        W.1.IsVerticalKnot γ →
        (γ.Nullhomotopic ∨ ∃ β : C(AddCircle (1 : ℝ), S), γ.Homotopic β ∧
          ∃ l, lam.IsTightLoop β l) ∧
        ∀ (z : lam.smallVertices 3 → ℂˣ)
          (k : (lam.smallVertices 3 → ℤ) →₀ LaurentPolynomial ℤ),
          Tr (SLnSkeinAlgebra.mk o _ _ W) =
              k.sum (fun a r => r • QuantumTorus.e _ (lam.exchangeForm 3) a) →
          (∀ (β : C(AddCircle (1 : ℝ), S)) (l : List (F × Fin 3 × Bool)),
            γ.Homotopic β → lam.IsTightLoop β l →
            k.sum (fun a r => LaurentPolynomial.eval₂ (Int.castRingHom ℂ) 1 r *
                ∏ v, (z v : ℂ) ^ a v) = Matrix.trace (lam.monodromy 3 z
                  (l.map fun s => (s.1, s.2.1, some s.2.2, 0)))) ∧
          (γ.Nullhomotopic →
            k.sum (fun a r => LaurentPolynomial.eval₂ (Int.castRingHom ℂ) 1 r *
                ∏ v, (z v : ℂ) ^ a v) = 3) := by
  set q := (LaurentPolynomial.isUnit_T (1 : ℤ) : IsUnit (LaurentPolynomial.T 1 :
    LaurentPolynomial ℤ)).unit with hq
  obtain ⟨Tr, hTr, htri⟩ := htrace
  obtain ⟨T, hT⟩ := exists_descendedTrace (q := q) (IsUnit.unit_spec _) Tr hTr h hb
    (fun S S₀ _ _ _ _ _ _ o o₀ a b pr hS hg =>
      (hsplit (LaurentPolynomial ℤ) q S S₀ o o₀ a b pr hS hg).exists) htri
  have heval : ∀ c : ℂˣ, LaurentPolynomial.eval₂ (Int.castRingHom ℂ) c
      (q : LaurentPolynomial ℤ) = (c : ℂ) := fun c => by
    rw [hq, IsUnit.unit_spec, LaurentPolynomial.eval₂_T, zpow_one]
  refine ⟨T, fun c => ?_, ?_⟩
  · have hc : Units.map ((LaurentPolynomial.eval₂ (Int.castRingHom ℂ) c :
        LaurentPolynomial ℤ →+* ℂ) : LaurentPolynomial ℤ →* ℂ) (q ^ 3) = c ^ 3 := by
      rw [map_pow]
      exact congrArg (· ^ 3) (Units.ext (heval c))
    have hh := SLnSkeinAlgebra.exists_algHom_of_ringHom (o := o)
      (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) c) (q ^ 3) T
      (QuantumTorus.baseChange _ (heval c) :
        QuantumTorus (LaurentPolynomial ℤ) q (lam.exchangeForm 3) →+*
          QuantumTorus ℂ c (lam.exchangeForm 3)) fun r => by
        rw [Algebra.algebraMap_eq_smul_one, QuantumTorus.baseChange_smul, map_one,
          Algebra.algebraMap_eq_smul_one]
    rw [hc] at hh
    obtain ⟨Tc, hTc⟩ := hh
    refine ⟨Tc, fun W k hk => ?_⟩
    rw [hTc, hk, map_finsuppSum]
    exact Finsupp.sum_congr fun a _ => (QuantumTorus.baseChange_smul _ _ _ _).trans
      (congrArg _ (QuantumTorus.baseChange_e _ _ a))
  set f := (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) 1 : LaurentPolynomial ℤ →+* ℂ) with hf
  obtain ⟨Tr₁, hTr₁, hval⟩ := exists_traceBaseChange f (heval 1)
    (fun S S₀ _ _ _ _ _ _ o o₀ a b pr hS hg =>
      (hsplit (LaurentPolynomial ℤ) q S S₀ o o₀ a b pr hS hg).exists)
    (fun S S₀ _ _ _ _ _ _ o o₀ a b pr hS θ θ' hθ hθ' =>
      (hsplit ℂ 1 S S₀ o o₀ a b pr hS hθ.1).unique hθ hθ')
    Tr hTr
  have hfd : ∀ r, f (LaurentPolynomial.squareVariable r) = f r := fun r => by
    induction r using LaurentPolynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | C_mul_T m a =>
      rw [hf, LaurentPolynomial.squareVariable_C_mul_T, LaurentPolynomial.eval₂_C_mul_T,
        LaurentPolynomial.eval₂_C_mul_T, one_zpow, one_zpow]
  intro γ W hW
  have := hS.t2Space
  obtain ⟨W', γ', hW', hγ', hhom', hiso⟩ :=
    hW.exists_generic_isotopic finrank_euclideanSpace_fin o
  obtain ⟨hdich, hknot⟩ := hclass Tr₁ hTr₁ S o F E lam h hS γ' hγ'
  refine ⟨hdich.imp (fun ⟨y, hy⟩ => ⟨y, hhom'.trans hy⟩)
    fun ⟨β, hβ, _, hl⟩ => ⟨β, hhom'.trans hβ, hl⟩, fun z k hk => ?_⟩
  have hsum : FockGoncharovTorus.eval z
      (Tr₁ S o F E lam h (StatedSLnSkein.mk o ℂ ((1 : ℂˣ) ^ 3) W')) =
      k.sum fun a r => f r * ∏ v, (z v : ℂ) ^ a v := by
    rw [← StatedSLnSkein.mk_eq_of_isotopic hiso, hval, hT W k hk, map_finsuppSum]
    simp only [QuantumTorus.baseChange_smul, hfd]
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun a _ => ?_
    rw [map_smul, show QuantumTorus.baseChange f (heval 1) (QuantumTorus.e q (lam.nForm 3) a) =
      QuantumTorus.e (1 : ℂˣ) (lam.nForm 3) a from QuantumTorus.baseChange_e _ _ a,
      FockGoncharovTorus.eval_e, smul_eq_mul, Units.coe_prod]
    simp only [Units.val_zpow_eq_zpow_val]
  have hsign : ∀ m : ℕ, (-1 : ℂ) ^ ((3 - 1) * m) = 1 := fun m => by
    rw [pow_mul, show 3 - 1 = 2 from rfl, neg_one_sq, one_pow]
  refine ⟨fun β l hhom hl => ?_, fun hnull => ?_⟩
  · obtain ⟨β', hββ', hgen, hl'⟩ := h.exists_generic_isTightLoop hl
    have hv := (hknot W' z hW').1 β' l ((hhom'.symm.trans hhom).trans hββ') hgen hl'
    rw [hsum, hsign, one_mul] at hv
    exact hv
  · obtain ⟨y, hy⟩ := hnull
    have hv := (hknot W' z hW').2 ⟨y, hhom'.symm.trans hy⟩
    rw [hsum, hsign, one_mul] at hv
    exact hv

end Skein
