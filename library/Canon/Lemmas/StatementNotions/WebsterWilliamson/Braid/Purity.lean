import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.ConstantOperator
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Weights

/-!
# The weight pieces of a braid word are pure

The Frobenius map of the space of a braid word acts on the hypercohomology groups in degree `t` of
the graded pieces of the extension of the word by the `t`-th power of the square root of two.

## Main results

* `WebsterWilliamson.OpenBraid.weightSpace_eq_top`.
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson WebsterWilliamson.FrobeniusSheaf

noncomputable section

namespace WebsterWilliamson

theorem eq_smul_id_of_comp_eq {V W : ModuleCat.{0} ℂ} {T : V ⟶ V} {S : W ⟶ W} {μ : ℂ} (j : V ⟶ W)
    (hj : Epi j) (h : T ≫ j = j ≫ S) (hT : T = μ • 𝟙 V) : S = μ • 𝟙 W := by
  rw [← cancel_epi j, ← h, hT]
  simp

namespace OpenBraid

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard sheafLinear
  endGRing endGAlgebra

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {x : CohomologyClass ℂ (TopCat.of Line) 2}
  (hx : HasEulerClass (TopCat.ofHom UnitVector.line) x) {r : ℂ} (hr : r ^ 2 = 2)

include hx hr

theorem pullClass_frobenius_zpow (d : ℤ) (a : CohomologyClass ℂ (TopCat.of (OpenBraid w)) d) :
    pullClass (TopCat.ofHom frobenius) a = r ^ d • a := by
  obtain rfl | ⟨i, rfl, hi⟩ := eq_zero_or_pullClass_frobenius hx a
  · rw [pullClass_zero, smul_zero]
  · refine hi.trans ?_
    rw [zpow_mul, zpow_ofNat, hr, zpow_natCast]

instance : Nonempty (OpenBraid w) :=
  ⟨mk (fun _ ↦ ⟨(0, 1), by simp⟩, fun _ ↦ ⟨lp.single 2 0 1, fun h ↦ one_ne_zero (α := ℂ) (by
    simpa using congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z 0) h)⟩)⟩

variable {L : List (InvariantClosed (TopCat.ofHom (frobenius (w := w))) × Bool)}
  {ε : Fin w.length → Bool} (hL : L.map (fun Z ↦ (Z.1.1, Z.2)) = signedWalls ε)

include hL

/-- The operator on the hypercohomology of the graded pieces that come from the shifts of the
constant sheaf. -/
theorem hypercohomologyOperator_localComplex_constant (t s p : ℤ) :
    (hypercohomologyOperator (TopCat.ofHom (frobenius (w := w))) t).app
      (((FrobeniusSheaf.localComplex L).obj
        (((DerivedCategory.Plus.singleFunctor _ 0).obj (constant _))⟦s⟧)).X p) =
        r ^ (s - -t) • 𝟙 _ := by
  refine hypercohomologyOperator_localComplex L (hypercohomologyOperator_constant _
    (pullClass_frobenius_zpow hx hr) (exists_smul_oneClass hx) t s) ?_ p
  obtain ⟨c, -⟩ := exists_forgetPlus_constant_shift_iso (TopCat.ofHom (frobenius (w := w))) s
  rw [hL]
  exact (splits_signedWalls hx t s w ε).of_iso c.symm

/-- The inverse image under the Frobenius map acts on the hypercohomology of the graded pieces that
come from the shifts of the constant sheaf by powers of the square root of two. -/
theorem _root_.StatementNotions.WebsterWilliamson.isPure_wordFunctor {t : ℤ}
    (y : OperatorLift (TopCat.ofHom (frobenius (w := w)))
      (FrobeniusSheaf.localComplex L ⋙ (FrobeniusSheaf.hypercohomology _ t).mapHomologicalComplex _)
      (wordFunctor t w)) (s p : ℤ) :
    (y.trans.app ((constantPlus ℂ _)⟦s⟧)).f p ≫ (pieceGroup t (letters w) p).map
      (shiftBack (pullConstantIso (TopCat.ofHom frobenius)).hom s) = r ^ (s - -t) • 𝟙 _ := by
  obtain ⟨c, hc⟩ := exists_forgetPlus_constant_shift_iso (TopCat.ofHom (frobenius (w := w))) s
  have h := comp_map_eq_of_comp_eq
    (Functor.whiskerRight y.trans (HomologicalComplex.eval _ _ p)) (y.str_comp _ p) hc
  exact eq_smul_id_of_comp_eq _ (epi_comp' (((Functor.isoWhiskerRight y.iso
    (HomologicalComplex.eval _ _ p)).app _).isIso_hom.epi_of_iso)
      (((pieceGroup t (letters w) p).mapIso c).isIso_hom.epi_of_iso)) h
        (hypercohomologyOperator_localComplex_constant hx hr hL t s p)

theorem str_localComplex_constant (t p : ℤ) :
    ((FrobeniusSheaf.hypercohomology _ t).obj (((FrobeniusSheaf.localComplex L).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant _))).X p)).str = r ^ t • 𝟙 _ := by
  have h := app_eq_smul_of_mono (((FrobeniusSheaf.localComplex L).map
    ((shiftFunctorZero _ ℤ).inv.app ((DerivedCategory.Plus.singleFunctor _ 0).obj
      (constant (TopCat.ofHom (frobenius (w := w))))))).f p) inferInstance
        (hypercohomologyOperator_localComplex_constant hx hr hL t 0 p)
  exact h.trans (congrArg (· • 𝟙 _) (by rw [sub_neg_eq_add, zero_add]))

omit hx hr in
/-- **The weight pieces are pure.** -/
theorem weightSpace_eq_top (t p : ℤ) :
    weightSpace t ((FrobeniusSheaf.hypercohomology _ t).obj (((FrobeniusSheaf.localComplex L).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant _))).X p)) = ⊤ :=
  have hr : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt two_pos.le
  (exists_hasEulerClass_line (k := ℂ)).elim fun _ hx ↦
    weightSpace_eq_top_of_eq_smul (str_localComplex_constant hx hr hL t p) (norm_zpow_sq hr t)

end OpenBraid

end WebsterWilliamson
