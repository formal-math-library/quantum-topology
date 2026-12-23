/-
Planar algebras give subfactors.
-/
import Canon.Lemmas.SharedLemmas.Switch.JonesTower.CapLeft
import Canon.Lemmas.SharedLemmas.Switch.JonesTower.CloseRight
import Canon.Lemmas.SharedLemmas.Switch.JonesTower.LoopOne
import Canon.Lemmas.PlanarAlgebra.RightTrace
import Canon.Lemmas.Subfactor.ConstantTower
import Canon.Lemmas.Subfactor.TowerExtremal
import Canon.Subfactor.Index
import Canon.Subfactor.JonesTower
import Canon.Subfactor.Witnesses.GroupVonNeumann

/-!
# Planar algebras give subfactors

A spherical C*-planar algebra with loop parameter `δ` is the standard invariant of a subfactor of
index `δ ^ 2`. For `δ > 1` the subfactor is built from the boxes of the planar algebra; for `δ = 1`
all levels are one-dimensional and the constant tower of a factor of type II₁ serves.

* `PlanarAlgebraB.exists_jonesTower_of_isCStar_switched`: the theorem
  `PlanarAlgebraB.exists_jonesTower_of_isCStar`, in which strings of tangles are closed by
  `TangleB.closeRight` alone.
-/

open scoped ENNReal
open Subfactor

universe u v

namespace PlanarAlgebraB

open SharedLemmas

/-- **Planar algebras give subfactors** (Jones, Planar algebras I, Theorem 4.3.1).

Route: the source obtains the pair `N ⊆ M` from Theorem 3.1 of Popa's axiomatization of the
lattices of higher relative commutants. Departure: the subfactor is constructed from the planar
algebra itself by the method of Guionnet, Jones and Shlyakhtenko. For `δ > 1` the representation of
the boxes is `PlanarAlgebraB.GJS.exists_isRep`, their levels are the tower
(`SharedLemmas.isJonesTower`, `SharedLemmas.jonesIndex_eq`) and `SharedLemmas.exists_isIdent` identifies
the relative commutants with the levels of the planar algebra; the clauses are
`SharedLemmas.IsIdent.map_incl`, `SharedLemmas.IsIdent.trace_eq`, `SharedLemmas.IsIdent.mem_straight_iff`,
`SharedLemmas.IsIdent.jones_eq`, `SharedLemmas.IsIdent.capLeft_eq` and `SharedLemmas.IsIdent.closeRight_eq`.
The loop parameter is at least `1` (`PlanarAlgebraB.GJS.one_le_delta`); for `δ = 1` every level
consists of the scalars (`SharedLemmas.exists_algebraMap_eq_of_loopParameter_eq_one`) and the tower is
constant (`Subfactor.exists_isJonesTower_const`). -/
theorem exists_jonesTower_of_isCStar_switched {L : ℕ → Type u} {P : ℕ → Type v}
    [∀ k, InvolutiveStar (L k)] [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra ℂ (P k)]
    [∀ k, StarModule ℂ (P k)] {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} (Φ : Presentation ℂ L P incl)
    (hs : Φ.IsSpherical) (hc : Φ.IsCStar) (δ : ℝ) (hδ : 0 < δ)
    (hloop : Φ.loopParameter false = (δ : ℂ)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (Ω : ∀ i, relativeCommutant (T 0) (T i) ≃ₐ[ℂ] P i),
      IsJonesTower N M T e tr ∧
      (∀ (i : ℕ) (x : relativeCommutant (T 0) (T i)) (x' : relativeCommutant (T 0) (T (i + 1))),
        (x' : B) = x → Ω (i + 1) x' = incl i (Ω i x)) ∧
      (∀ (i : ℕ) (x : relativeCommutant (T 0) (T i)), Φ.normalizedTrace i (Ω i x) = tr x) ∧
      (∀ i : ℕ, 1 ≤ i → ∀ x : relativeCommutant (T 0) (T i),
        (x : B) ∈ relativeCommutant (T 1) (T i) ↔ Ω i x ∈ Φ.straight 1 i) ∧
      (∀ i : ℕ, 1 ≤ i → ∃ x : relativeCommutant (T 0) (T (i + 1)), (x : B) = e i ∧
        Ω (i + 1) x =
          (δ : ℂ)⁻¹ • Φ.toFun (i + 1) (MonoidAlgebra.of ℂ _ (TangleB.jonesE (i + 1) i))) ∧
      VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (δ ^ 2) ∧
      (∀ i : ℕ,
        (∃ E : B → B, IsTraceExpectation tr (relativeCommutant (T 1) (T (i + 1)))
          (relativeCommutant (T 0) (T (i + 1))) E) ∧
        ∀ E : B → B, IsTraceExpectation tr (relativeCommutant (T 1) (T (i + 1)))
            (relativeCommutant (T 0) (T (i + 1))) E →
          ∀ (x : relativeCommutant (T 0) (T (i + 1)))
            (y : MonoidAlgebra ℂ (TangleB L false (i + 1) (i + 1))),
            Φ.toFun (i + 1) y = Ω (i + 1) x →
            ∃ x' : relativeCommutant (T 0) (T (i + 1)), (x' : B) = E x ∧
              Ω (i + 1) x' =
                (δ : ℂ)⁻¹ • Φ.toFun (i + 1) (MonoidAlgebra.mapDomain TangleB.capLeft y)) ∧
      ∀ i : ℕ,
        (∃ E : B → B, IsTraceExpectation tr (T i) (T (i + 1)) E) ∧
        ∀ E : B → B, IsTraceExpectation tr (T i) (T (i + 1)) E →
          ∀ (x : relativeCommutant (T 0) (T (i + 1)))
            (y : MonoidAlgebra ℂ (TangleB L false (i + 1) (i + 1))),
            Φ.toFun (i + 1) y = Ω (i + 1) x →
            ∃ x' : relativeCommutant (T 0) (T i), (x' : B) = E x ∧
              Ω i x' = (δ : ℂ)⁻¹ • Φ.toFun i (MonoidAlgebra.mapDomain TangleB.closeRight y) := by
  have h : GJS.Std Φ δ := ⟨hs, hc, hδ, hloop⟩
  rw [show Φ.normalizedTrace = Φ.trace from
    funext fun k => funext fun x => Presentation.normalizedTrace_eq_trace Φ k x]
  rcases (GJS.one_le_delta h).lt_or_eq with h1 | rfl
  · obtain ⟨K, _, _, _, vec, π, R⟩ := GJS.exists_isRep h
    obtain ⟨Ω, hΩ⟩ := exists_isIdent R h h1
    exact ⟨(R.data h).Space, inferInstance, inferInstance, inferInstance,
      (R.data h).subAlg (R.lev h 0), (R.data h).subAlg (R.lev h 1),
      (R.data h).Space →L[ℂ] (R.data h).Space, inferInstance, inferInstance, inferInstance,
      inferInstance, tow R h, (R.data h).jonesProj (R.jones h), (R.data h).vecTr, Ω,
      isJonesTower R h h1, hΩ.map_incl h1, hΩ.trace_eq h1, hΩ.mem_straight_iff h1,
      hΩ.jones_eq h1, jonesIndex_eq R h h1, hΩ.capLeft_eq h1, hΩ.closeRight_eq h1⟩
  · obtain ⟨H, _, _, _, M, hM⟩ : ∃ (H : Type) (_ : NormedAddCommGroup H)
        (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (M : VonNeumannAlgebra H),
        M.IsIIOneFactor :=
      ⟨_, _, _, _, _, GroupVonNeumann.isIIOneFactor_groupVN_perm_nat⟩
    obtain ⟨tr, hJ⟩ := exists_isJonesTower_const hM
    have hA := hJ.isAlgebraic
    have hid : ∀ S : StarSubalgebra ℂ (H →L[ℂ] H), S ≤ M.toStarSubalgebra →
        IsTraceExpectation tr S S id := fun S hS =>
      ⟨le_rfl, fun _ hx => ⟨hx, fun _ _ => rfl⟩,
        fun a ha b hb => hA.tr_mul_comm 0 a (hS ha) b (hS hb),
        fun y hy => hA.tr_star_mul_self_pos 0 y (hS hy)⟩
    have hle : relativeCommutant M.toStarSubalgebra M.toStarSubalgebra ≤ M.toStarSubalgebra :=
      inf_le_right
    -- the centre of `M` and the levels of the planar algebra consist of the scalars
    have hC : Function.Surjective
        (algebraMap ℂ (relativeCommutant M.toStarSubalgebra M.toStarSubalgebra)) := fun x => by
      obtain ⟨c, hx⟩ := Tower.exists_eq_smul_one_of_mem_relativeCommutant_one hJ x x.2
      exact ⟨c, Subtype.ext ((Algebra.algebraMap_eq_smul_one (A := H →L[ℂ] H) c).trans hx.symm)⟩
    have : Nontrivial (relativeCommutant M.toStarSubalgebra M.toStarSubalgebra) :=
      nontrivial_of_ne 1 0 fun h0 => one_ne_zero (α := ℂ) <| by
        rw [← hA.tr_one, ← map_zero tr]
        exact congrArg tr (congrArg Subtype.val h0)
    let Ω := fun i => (nonempty_algEquiv_of_loopParameter_eq_one h hC i).some
    refine ⟨H, inferInstance, inferInstance, inferInstance, M, M, H →L[ℂ] H, inferInstance,
      inferInstance, inferInstance, inferInstance, fun _ => M.toStarSubalgebra,
      fun k => if k = 0 then 0 else 1, tr, Ω, hJ, fun i x x' hx => ?_, fun i x => ?_,
      fun i _ x => ⟨fun _ => ?_, fun _ => x.2⟩, fun i hi => ⟨1, (if_neg ?_).symm, ?_⟩, ?_,
      fun i => ⟨⟨id, hid _ hle⟩, fun E hE x y hy => ⟨x, (hE.apply_eq_self x.2).symm, ?_⟩⟩,
      fun i => ⟨⟨id, hid _ le_rfl⟩,
        fun E hE x y hy => ⟨x, (hE.apply_eq_self (hle x.2)).symm, ?_⟩⟩⟩
    · obtain ⟨c, rfl⟩ := hC x
      rw [Subtype.ext hx, AlgEquiv.commutes, AlgEquiv.commutes, AlgHom.commutes]
    · obtain ⟨c, rfl⟩ := hC x
      rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, Presentation.IsPlanar.trace_smul hc.1,
        Presentation.IsSpherical.trace_one hs hc.1]
      show c * 1 = tr (algebraMap ℂ (H →L[ℂ] H) c)
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hA.tr_one, smul_eq_mul]
    · obtain ⟨c, rfl⟩ := hC x
      rw [AlgEquiv.commutes]
      exact Subalgebra.algebraMap_mem _ c
    · omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rw [map_one, toFun_jonesE_eq_one h, Complex.ofReal_one, inv_one, one_smul]
    · rw [jonesIndex_self hM.2.2, one_pow, ENNReal.ofReal_one]
    · rw [Complex.ofReal_one, inv_one, one_smul,
        toFun_mapDomain_capLeft_of_loopParameter_eq_one h, hy]
    · obtain ⟨c, rfl⟩ := hC x
      rw [AlgEquiv.commutes] at hy ⊢
      rw [toFun_eq_incl_toFun_closeRight (toFun_jonesE_eq_one h) i y,
        ← AlgHom.commutes (incl i) c] at hy
      rw [Complex.ofReal_one, inv_one, one_smul, Φ.incl_injective i hy]

end PlanarAlgebraB
