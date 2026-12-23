import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Soergel.EulerPoincare
import Canon.Lemmas.Soergel.KoszulChain
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.ClosureTower
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.Homological
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.Purity
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.DirectConstant
import Canon.Lemmas.StatementNotions.WebsterWilliamson.WeightHomology

/-!
# The weight parts of the hypercohomology of a closed braid

The hypercohomology groups of the weight pieces of a closed braid form a complex. Its part of a
given weight computes triply graded homology in one Hochschild degree.

## Main results

* `WebsterWilliamson.ChainSpace.exists_conjugationTower`: the Koszul tower of the closed braid.
* `WebsterWilliamson.OpenBraid.nonempty_weight_homology_equiv`: the cohomology of the weight parts.
-/

open CategoryTheory Limits TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson WebsterWilliamson.FrobeniusSheaf

noncomputable section

namespace WebsterWilliamson

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard sheafLinear
  endGRing endGAlgebra

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {x : CohomologyClass ℂ (TopCat.of Line) 2}
  (hx : HasEulerClass (TopCat.ofHom UnitVector.line) x)

/-- The direct image of the constant sheaf of the closed braid is the first object of the Koszul
tower for the differences of the classes of the strands at the two ends. -/
theorem ChainSpace.exists_conjugationTower
    (h : TopCat.ofHom (ClosedBraid.frobenius (w := w)) ≫ TopCat.ofHom ClosedBraid.cut =
      TopCat.ofHom ClosedBraid.cut ≫ TopCat.ofHom OpenBraid.frobenius) :
    HasKoszulTower (pullConstantIso (TopCat.ofHom (OpenBraid.frobenius (w := w)))).hom
      (koszulD ((OpenBraid.classFamily hx w).xl - (OpenBraid.classFamily hx w).xr))
      ((inversePlus _).app ((directImage _ h).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant _)))) :=
  (exists_forgetPlus_directImage_constant_iso _ h).elim fun f hf ↦
    (ClosedBraid.hasKoszulTower hx w).of_iso f hf

namespace OpenBraid

variable {L : List (InvariantClosed (TopCat.ofHom (frobenius (w := w))) × Bool)}
  (hL : L.map (fun Z ↦ (Z.1.1, Z.2)) = letters w)

include hL

theorem exists_operatorLift (t : ℤ) : Nonempty (OperatorLift (TopCat.ofHom (frobenius (w := w)))
    (FrobeniusSheaf.localComplex L ⋙ (FrobeniusSheaf.hypercohomology _ t).mapHomologicalComplex _)
      (wordFunctor t w)) := by
  have h := nonempty_operatorLift (TopCat.ofHom (frobenius (w := w))) L t
  rwa [hL] at h

variable {E : DerivedCategory.Plus (FrobeniusSheaf (TopCat.ofHom (frobenius (w := w))))}
  (hE : HasKoszulTower (pullConstantIso (TopCat.ofHom (frobenius (w := w)))).hom
    (koszulD ((classFamily hx w).xl - (classFamily hx w).xr)) ((inversePlus _).app E))
  {r : ℂ} (hr : r ^ 2 = 2) {t i : ℤ} (c : ℤ)

include hE hr

/-- **The cohomology of the weight parts.** In degree `t`, the part of weight `t + j` computes the
triply graded homology of Hochschild degree `j`. -/
theorem nonempty_weight_homology_equiv (j : ℕ) (hi : j - -t = i) {q : ℤ}
    (hq : t - j + (-w.length + (w.length - 2 * w.countP (·.2))) = q) :
    Nonempty ((((FrobeniusSheaf.hypercohomology _ t ⋙ weightPart i).mapHomologicalComplex _).obj
      ((FrobeniusSheaf.localComplex L).obj E)).homology c ≃ₗ[ℂ]
        Soergel.tripleHomology ((Soergel.rouquierModel ℂ n (w.map fun l ↦ (l.1, !l.2))).shift
          (w.length - 2 * w.countP (·.2)) 0) j q c) :=
  hq ▸ hi ▸ (exists_operatorLift hL t).elim fun y ↦ (nonempty_model_wordOuter t hx w).elim fun M ↦
    have (c : ℤ) := isHomological_wordFunctor t w c
    let (c : ℤ) : (position (wordFunctor t w) c).ShiftSequence ℤ :=
      Functor.ShiftSequence.tautological _ _
    nonempty_weightPart_homology_equiv hr (fun s c ↦ isPure_wordFunctor hx hr hL y s c) hE
      (y.iso.app _) (y.str_comp _) (M.shift (a := w.length - 2 * w.countP (·.2)) rfl) j
        (s := t - j) (by ring) c

/-- The parts of the weights below the degree are zero. -/
theorem isZero_weight_homology (hi : i < - -t) :
    IsZero ((((FrobeniusSheaf.hypercohomology _ t ⋙ weightPart i).mapHomologicalComplex _).obj
      ((FrobeniusSheaf.localComplex L).obj E)).homology c) :=
  (exists_operatorLift hL t).elim fun y ↦
    have (c : ℤ) := isHomological_wordFunctor t w c
    let (c : ℤ) : (position (wordFunctor t w) c).ShiftSequence ℤ :=
      Functor.ShiftSequence.tautological _ _
    isZero_weightPart_homology hr (fun s c ↦ isPure_wordFunctor hx hr hL y s c) hE
      (y.iso.app _) (y.str_comp _) hi c

omit hx hL hE hr in
/-- A space is triply graded homology of the Rouquier complex if it is that of the model of this
complex. -/
theorem nonempty_equiv_rouquierEK {H : ModuleCat.{0} ℂ} {k q c : ℤ} (h : k < 0 → IsZero H)
    (h' : ∀ j : ℕ, j = k → Nonempty (H ≃ₗ[ℂ]
      Soergel.tripleHomology ((Soergel.rouquierModel ℂ n (w.map fun l ↦ (l.1, !l.2))).shift
        (w.length - 2 * w.countP (·.2)) 0) j q c)) :
    Nonempty (H ≃ₗ[ℂ] Soergel.tripleHomology (Soergel.rouquierEK ℂ n w) k q c) := by
  obtain hk | hk := lt_or_ge k 0
  · have := Soergel.subsingleton_hochschildHomology_of_degree (Soergel.rouquierEK ℂ n w) q c
      (.inl hk)
    have := Soergel.subsingleton_tripleHomology (Soergel.rouquierEK ℂ n w) k q c
    have := ModuleCat.subsingleton_of_isZero (h hk)
    exact ⟨0⟩
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    obtain ⟨e⟩ := Soergel.BimoduleComplex.tripleHomology_equiv_of_homotopyEquivalent
      (htpyEquiv_rouquierEK_shift_rouquierModel (k := ℂ) w).homotopyEquivalent j q c
    exact (h' j rfl).map (·.trans e.symm)

omit hE hr in
/-- **The cohomology of the weight parts** for the closed braid. -/
theorem nonempty_closure_homology_equiv (h : TopCat.ofHom (ClosedBraid.frobenius (w := w)) ≫
    TopCat.ofHom ClosedBraid.cut = TopCat.ofHom ClosedBraid.cut ≫ TopCat.ofHom OpenBraid.frobenius)
    {k q : ℤ} (hk : i - t = k) (hq : t - k - w.length - Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) = q) (c : ℤ) :
    Nonempty ((((FrobeniusSheaf.hypercohomology _ t ⋙ weightPart i).mapHomologicalComplex _).obj
      ((FrobeniusSheaf.localComplex L).obj ((directImage _ h).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant _))))).homology c ≃ₗ[ℂ]
          Soergel.tripleHomology (Soergel.rouquierEK ℂ n w) k q c) :=
  have hr : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt two_pos.le
  have hq' : t - k + (-w.length + (w.length - 2 * w.countP (·.2))) = q := by
    have h := w.length_eq_countP_add_countP (·.2)
    rw [← hq, Braid.BraidGroup.toAdd_exponentSum_mk]
    simp only [Bool.not_eq_true, Bool.decide_eq_true] at h ⊢
    omega
  (exists_hasEulerClass_line (k := ℂ)).elim fun _ hx ↦
    have hE := ChainSpace.exists_conjugationTower hx h
    nonempty_equiv_rouquierEK (fun hk' ↦ isZero_weight_homology hx hL hE hr c (by omega))
      fun j hj ↦ nonempty_weight_homology_equiv hx hL hE hr c j (by omega) (hj ▸ hq')

end OpenBraid

end WebsterWilliamson
