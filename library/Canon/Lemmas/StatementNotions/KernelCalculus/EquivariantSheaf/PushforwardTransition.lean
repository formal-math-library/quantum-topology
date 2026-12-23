/-
Pushforwards of line bundles glued on two charts.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PushforwardExtension

/-!
# Pushforwards of line bundles glued on two charts

Restrict a subquotient to a closed subscheme covered by two charts, trivialised on each and on
both, the vector of the first chart restricting to that of both.  With `l` the value on both of the
vector of the second, the difference of sections is `(p, q) ↦ q l - p` on functions: where this is
onto there is no cohomology in positive degrees, and where it is injective none in degree zero.

## Main results

* `GradedRingDiagram.Subquotient.IsTrivialisedBy.surjective_pairDifference_restrictTo`,
  `injective_pairDifference_restrictTo`
* `GradedRingDiagram.isZero_homology_cech_zero_of_injective`,
  `GradedRingDiagram.isZero_homology_pushforwardSnd_of_cech`
-/

open CategoryTheory Limits Matrix

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

open KernelCalculus

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}
  {J : ∀ U, Ideal ((X.prod Y).ring U)}
  {hJ : ∀ {U U' : {s : Finset ι // s.Nonempty} × Q} (h : U ≤ U'), ∀ x ∈ J U,
    (X.prod Y).res h x ∈ J U'}
  {f : Fin 2 → ι} {V : Q}

namespace Subquotient.IsTrivialisedBy

variable {κ : Type} [Fintype κ] {S : (X.prod Y).Subquotient κ}
  {g₀ φ₀ : κ → (X.prod Y).ring (twoOpen f V {0})} {η₀ : ℤ}
  {g₁ φ₁ : κ → (X.prod Y).ring (twoOpen f V {1})} {η₁ : ℤ}
  {g φ : κ → (X.prod Y).ring (twoOpen f V {0, 1})} {η : ℤ}
  (h₀ : S.IsTrivialisedBy (twoOpen f V {0}) g₀ φ₀ η₀)
  (h₁ : S.IsTrivialisedBy (twoOpen f V {1}) g₁ φ₁ η₁)
  (h : S.IsTrivialisedBy (twoOpen f V {0, 1}) g φ η)
  (hc : ∀ U, HasComponents (J U)) (hone : φ ⬝ᵥ ((X.prod Y).res (le_twoOpen_left f V) ∘ g₀) = 1)
  {l : (X.prod Y).ring (twoOpen f V {0, 1})}
  (hl : φ ⬝ᵥ ((X.prod Y).res (le_twoOpen_right f V) ∘ g₁) = l)

include h₀ h₁ h hc hone hl

/-- The difference of the restrictions of two sections, in values. -/
theorem totEquiv_sub_totRes {p : (X.prod Y).ring (twoOpen f V {0})}
    {q : (X.prod Y).ring (twoOpen f V {1})}
    (x₀ : Tot (S.restrictTo J hJ).toModule (twoOpen f V {0}))
    (x₁ : Tot (S.restrictTo J hJ).toModule (twoOpen f V {1}))
    (hp : (h₀.isCyclicBy_restrictTo J hJ (hc _)).totEquiv x₀ = Ideal.Quotient.mk _ p)
    (hq : (h₁.isCyclicBy_restrictTo J hJ (hc _)).totEquiv x₁ = Ideal.Quotient.mk _ q) :
    (h.isCyclicBy_restrictTo J hJ (hc _)).totEquiv
        (totRes (S.restrictTo J hJ).toModule (le_twoOpen_right f V) x₁ -
          totRes (S.restrictTo J hJ).toModule (le_twoOpen_left f V) x₀) =
      Ideal.Quotient.mk _ ((X.prod Y).res (le_twoOpen_right f V) q * l -
        (X.prod Y).res (le_twoOpen_left f V) p) := by
  rw [map_sub,
    (h₁.isCyclicBy_restrictTo J hJ (hc _)).totEquiv_totRes (h.isCyclicBy_restrictTo J hJ (hc _))
      (le_twoOpen_right f V) (hJ _) x₁ hq,
    (h₀.isCyclicBy_restrictTo J hJ (hc _)).totEquiv_totRes (h.isCyclicBy_restrictTo J hJ (hc _))
      (le_twoOpen_left f V) (hJ _) x₀ hp, hl, hone, mul_one, ← map_sub]

/-- **Every section on both charts is a difference** if every function is some `q l - p`. -/
theorem surjective_pairDifference_restrictTo
    (hsurj : ∀ y, ∃ p q, y - ((X.prod Y).res (le_twoOpen_right f V) q * l -
      (X.prod Y).res (le_twoOpen_left f V) p) ∈ J (twoOpen f V {0, 1})) :
    Function.Surjective (FinsetComplex.pairDifference
      ((twoSystem (X := X) (Y := Y) f V).obj (S.restrictTo J hJ).toModule) 0 1) := by
  refine surjective_pairDifference_of_tot _ fun y => ?_
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
    ((h.isCyclicBy_restrictTo J hJ (hc _)).totEquiv y)
  obtain ⟨p, q, hpq⟩ := hsurj r
  refine ⟨_, _, (h.isCyclicBy_restrictTo J hJ (hc _)).totEquiv.injective
    ((h₀.totEquiv_sub_totRes h₁ h hc hone hl _ _
      ((h₀.isCyclicBy_restrictTo J hJ (hc _)).totEquiv.apply_symm_apply (Ideal.Quotient.mk _ p))
      ((h₁.isCyclicBy_restrictTo J hJ (hc _)).totEquiv.apply_symm_apply
        (Ideal.Quotient.mk _ q))).trans ?_)⟩
  rw [← hr]
  exact (Ideal.Quotient.eq.2 hpq).symm

/-- **A difference of sections vanishes only if both do**, if this holds for `q l - p`. -/
theorem injective_pairDifference_restrictTo
    (hinj : ∀ p q, (X.prod Y).res (le_twoOpen_right f V) q * l -
        (X.prod Y).res (le_twoOpen_left f V) p ∈ J (twoOpen f V {0, 1}) →
      p ∈ J (twoOpen f V {0}) ∧ q ∈ J (twoOpen f V {1})) :
    Function.Injective (FinsetComplex.pairDifference
      ((twoSystem (X := X) (Y := Y) f V).obj (S.restrictTo J hJ).toModule) 0 1) := by
  refine injective_pairDifference_of_tot _ fun x₀ x₁ hx => ?_
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective
    ((h₀.isCyclicBy_restrictTo J hJ (hc _)).totEquiv x₀)
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective
    ((h₁.isCyclicBy_restrictTo J hJ (hc _)).totEquiv x₁)
  have e := h₀.totEquiv_sub_totRes h₁ h hc hone hl x₀ x₁ hp.symm hq.symm
  rw [hx, map_zero] at e
  obtain ⟨hp', hq'⟩ := hinj p q (Ideal.Quotient.eq_zero_iff_mem.1 e.symm)
  exact ⟨(h₀.isCyclicBy_restrictTo J hJ (hc _)).totEquiv.injective
      (by rw [map_zero, ← hp, Ideal.Quotient.eq_zero_iff_mem.2 hp']),
    (h₁.isCyclicBy_restrictTo J hJ (hc _)).totEquiv.injective
      (by rw [map_zero, ← hq, Ideal.Quotient.eq_zero_iff_mem.2 hq'])⟩

end Subquotient.IsTrivialisedBy

variable (f V) in
/-- **The Čech complex has no cohomology in degree zero** if the difference of sections on the two
charts is injective. -/
theorem isZero_homology_cech_zero_of_injective (hcov : IsTwoCover f V J) (M : (X.prod Y).Modules)
    (hM : IsCoherent M) (hkill : ∀ U, ∀ b ∈ J U, ∀ x : Tot M U, b • x = 0)
    (hinj : Function.Injective
      (FinsetComplex.pairDifference ((twoSystem (X := X) (Y := Y) f V).obj M) 0 1)) :
    IsZero (((AlternatingCech.totalOn
        (cechSystem (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) V)
        (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)).homology
            ((0 : ℕ) : ℤ)) := by
  obtain ⟨e⟩ := nonempty_homology_cech_iso_of_two f V hcov M hM hkill 0
  obtain ⟨j⟩ := (isSupportedOnPair_twoSystem V
    ((twoSystem (X := X) (Y := Y) f V).obj M)).nonempty_homology_zero_iso
  refine IsZero.of_iso ?_ (e ≪≫ j)
  rw [LinearMap.ker_eq_bot.2 hinj]
  exact ModuleCat.isZero_of_subsingleton _

/-- **The pushforward of a sheaf has no cohomology in a degree** where none of its Čech complexes
over the opens of the base has any. -/
theorem isZero_homology_pushforwardSnd_of_cech (M : (X.prod Y).Modules) {q : ℕ}
    (h : ∀ V, IsZero (((AlternatingCech.totalOn
        (cechSystem (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) V)
        (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)).homology (q : ℤ))) :
    IsZero ((DerivedCategory.homologyFunctor Y.Modules (q : ℤ)).obj
      ((derivedPushforwardSnd X Y).obj ((DerivedCategory.singleFunctor _ 0).obj M))) := by
  obtain ⟨i⟩ := nonempty_homology_pushforwardSnd_iso M q (S := pushforwardSystem M) rfl
  exact (isZero_homology_complex_of_cech M h).of_iso i

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
