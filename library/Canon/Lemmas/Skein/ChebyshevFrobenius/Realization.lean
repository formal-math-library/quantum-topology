/-
Realisation of classical shadows and puncture invariants from a Chebyshev-Frobenius homomorphism
over whose image the skein algebra is finite and the peripheral monomials are independent.
-/
import Canon.Lemmas.RepresentationTheory.CentralExtensionCharacter
import Canon.Lemmas.Skein.Chebyshev
import Canon.Lemmas.Skein.ChebyshevFrobenius.CharacterHom
import Canon.Lemmas.Skein.ChebyshevFrobenius.Curve
import Canon.Lemmas.Skein.ChebyshevFrobenius.PunctureCharacter
import Canon.Lemmas.Skein.ChebyshevFrobenius.PunctureClass
import Canon.Lemmas.Surface.PuncturedType
import Canon.Skein.ClassicalShadow

/-!
# Realisation of classical shadows and puncture invariants

Let `S` be a punctured surface, `Ch` a Chebyshev-Frobenius homomorphism of degree `N` from the
skein algebra of `S` at `-1` to the skein algebra at `A`, with central image, and `P v` the class
of a small loop around the puncture `v`.  Suppose that the skein algebra at `A` is a finitely
generated module over the image of `Ch`, and that the elements `Ch y * ∏ v, P v ^ a v` with all
`a v < N` are independent over the skein algebra at `-1`.  Then every character `r` of the
fundamental group and all numbers `p v` with `T_N (p v)` minus the trace of `r` around `v` are
the classical shadow and the puncture invariants of an irreducible representation of the skein
algebra at `A` on a finite-dimensional space.

The skein algebra at `-1` is commutative and `r` is one of its characters
(`Skein.KCF.exists_algHom_of_mem_characterSet`); the classes `P v` are central roots of the
polynomials `T_N (X) - Ch [γ_v]` over the image of `Ch`, so the representation is given by
`Representation.exists_irreducible_apply_eq_smul_one_of_injective_sum`.

## Main results

* `Skein.KCF.exists_irreducible_isClassicalShadow_of_injective_sum`: the representation.
-/

open scoped Manifold ContDiff
open CharacterVariety Polynomial

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

attribute [local instance high] ContMDiffAdd.toIsManifold in
/-- **Realisation of classical shadows and puncture invariants from finiteness and
independence.**  Let `S` be a punctured surface and `N ≠ 0` the order of `A ^ 2`.  Let `Ch` be a
Chebyshev-Frobenius homomorphism of degree `N` from the skein algebra at `-1` to the skein algebra
at `A`, with central image, over which the skein algebra at `A` is a finitely generated module;
let `P v` be the class of a smooth small loop around each puncture `v`, and suppose that the
elements `Ch y * ∏ v, P v ^ a v` with all `a v < N` are independent over the skein algebra at
`-1`.  Then for every `SL₂(ℂ)`-character `r` of the fundamental group and all numbers `p v` such
that `T_N (p v)` is minus the trace of `r` on a small loop around `v`, there is an irreducible
representation of the skein algebra at `A` on a finite-dimensional space with classical shadow
`r` and puncture invariants `p v`. -/
theorem exists_irreducible_isClassicalShadow_of_injective_sum (o : Manifold.Orientation I S)
    {Sbar : Type*} [TopologicalSpace Sbar] {g s : ℕ} (ι : S → Sbar)
    (hS : Surface.IsPuncturedSurface ι g s) (x₀ : S) (A : ℂˣ) {N : ℕ} (hN : N ≠ 0)
    (hord : orderOf ((A : ℂ) ^ 2) = N)
    (Ch : SkeinModule (thickenedOrientation o) ℂ (-1) →ₐ[ℂ]
      SkeinModule (thickenedOrientation o) ℂ A)
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap)
    (hcen : ∀ x, Ch x ∈ Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ A))
    [Module.Finite Ch.range (SkeinModule (thickenedOrientation o) ℂ A)]
    [Fintype ↥(Set.range ι)ᶜ]
    (P : ↥(Set.range ι)ᶜ → Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ A))
    (hP : ∀ k : ↥(Set.range ι)ᶜ, ∃ γ : C(Circle, S), Function.Injective γ ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
      (∀ z, I.IsInteriorPoint (γ z)) ∧
      Surface.IsPeripheralLoopAround (Set.range ι)ᶜ (k : Sbar) (ι '' Set.range γ) ∧
      (P k : SkeinModule (thickenedOrientation o) ℂ A) = curveClass o ℂ A (Set.range γ))
    (hinj : Function.Injective
      fun x : (↥(Set.range ι)ᶜ → Fin N) →₀ SkeinModule (thickenedOrientation o) ℂ (-1) =>
        x.sum fun a y => Ch y *
          ((∏ v, P v ^ (a v : ℕ) :
            Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ A)) :
            SkeinModule (thickenedOrientation o) ℂ A))
    (r : characterSet (FundamentalGroup S x₀)) (p : ↥(Set.range ι)ᶜ → ℂ)
    (hp : ∀ k : ↥(Set.range ι)ᶜ, ∃ γ : C(Circle, S), Function.Injective γ ∧
      Surface.IsPeripheralLoopAround (Set.range ι)ᶜ (k : Sbar) (ι '' Set.range γ) ∧
      ∃ h : FundamentalGroup S x₀, FundamentalGroup.RepresentsLoop h γ ∧
        (Chebyshev.C ℂ N).eval (p k) = -(r.1 h)) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V),
      Representation.IsIrreducible
          (ρ : SkeinModule (thickenedOrientation o) ℂ A →* Module.End ℂ V) ∧
        IsClassicalShadow o A ρ r ∧
        ∀ k : ↥(Set.range ι)ᶜ, IsPunctureInvariant o A ρ ι (k : Sbar) (p k) := by
  have hT : Surface.IsOfType S g 0 s := hS.isOfType
  have := hT.t2Space
  have := hT.connectedSpace
  have hpc : PathConnectedSpace S := ChartedSpace.pathConnectedSpace_of_modelWithCorners I S
  have hE : Module.finrank ℝ E = 2 := hT.finrank_eq_two I
  -- the skein algebra at `-1` as a commutative algebra, and the character `r` on it
  obtain ⟨e, -⟩ := exists_algEquiv_groupSkeinAlgebra hE o x₀
  obtain ⟨χr, hχr⟩ := exists_algHom_of_mem_characterSet hE o x₀ r
  choose γ₀ hinj₀ hsm₀ himm₀ hint₀ hper₀ hPγ using hP
  let c : GroupSkeinAlgebra ℂ (FundamentalGroup S x₀) →ₐ[ℂ]
      Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ A) :=
    (Ch.codRestrict _ hcen).comp e.symm.toAlgHom
  let χ : GroupSkeinAlgebra ℂ (FundamentalGroup S x₀) →ₐ[ℂ] ℂ := χr.comp e.symm.toAlgHom
  have hc : ∀ y, (c y : SkeinModule (thickenedOrientation o) ℂ A) = Ch (e.symm y) := fun y => rfl
  have hce : ∀ x, (c (e x) : SkeinModule (thickenedOrientation o) ℂ A) = Ch x := fun x => by
    rw [hc, e.symm_apply_apply]
  have hχe : ∀ x, χ (e x) = χr x := fun x => by
    change χr (e.symm (e x)) = _
    rw [e.symm_apply_apply]
  have hrange : ((Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ A)).val.comp
      c).range = Ch.range := by
    ext y
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨e.symm b, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e x, hce x⟩
  have hfin : Module.Finite
      ((Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ A)).val.comp c).range
      (SkeinModule (thickenedOrientation o) ℂ A) := by
    rw [hrange]
    infer_instance
  -- the relations between the classes of the small loops and the image of `Ch`
  have hb : ∀ k, aeval (P k) (Chebyshev.C ℂ N) =
      c (e (curveClass o ℂ (-1) (Set.range (γ₀ k)))) := fun k => by
    have e1 : Ch (curveClass o ℂ (-1) (Set.range (γ₀ k))) =
        aeval (curveClass o ℂ A (Set.range (γ₀ k))) (Chebyshev.C ℂ N) :=
      hCh.map_curveClass (γ₀ k) (hinj₀ k) (hsm₀ k) (himm₀ k) (hint₀ k)
    apply Subtype.ext
    rw [hce, e1, ← hPγ k]
    exact (Polynomial.aeval_algHom_apply
      (Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ A)).val (P k) _).symm
  have hinj' : Function.Injective
      fun x : (↥(Set.range ι)ᶜ → Fin N) →₀ GroupSkeinAlgebra ℂ (FundamentalGroup S x₀) =>
        x.sum fun a y => c y * ∏ v, P v ^ (a v : ℕ) := by
    have hcomp : ((Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ A)).val ∘
        fun x : (↥(Set.range ι)ᶜ → Fin N) →₀ GroupSkeinAlgebra ℂ (FundamentalGroup S x₀) =>
          x.sum fun a y => c y * ∏ v, P v ^ (a v : ℕ)) =
        (fun x : (↥(Set.range ι)ᶜ → Fin N) →₀ SkeinModule (thickenedOrientation o) ℂ (-1) =>
          x.sum fun a y => Ch y *
            ((∏ v, P v ^ (a v : ℕ) :
              Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ A)) :
              SkeinModule (thickenedOrientation o) ℂ A)) ∘
          Finsupp.mapRange e.symm (map_zero _) := by
      funext x
      simp only [Function.comp_apply]
      rw [map_finsuppSum, Finsupp.sum_mapRange_index fun a => by rw [map_zero, zero_mul]]
      rfl
    refine Function.Injective.of_comp (f := (Subalgebra.center ℂ
      (SkeinModule (thickenedOrientation o) ℂ A)).val) ?_
    rw [hcomp]
    exact hinj.comp (Finsupp.mapRange_injective _ (map_zero _) e.symm.injective)
  have hp' : ∀ k, (Chebyshev.C ℂ N).eval (p k) =
      χ (e (curveClass o ℂ (-1) (Set.range (γ₀ k)))) := fun k => by
    obtain ⟨γ, hinj, hper, h, hh, hT⟩ := hp k
    obtain ⟨h₀, hh₀⟩ := FundamentalGroup.exists_representsLoop x₀ (γ₀ k)
    rw [hχe, hχr (γ₀ k) (hinj₀ k) (hsm₀ k) (himm₀ k) (hint₀ k) h₀ hh₀, hT,
      character_eq_of_isPeripheralLoopAround ι hS γ (γ₀ k) hinj (hinj₀ k) hper (hper₀ k) hh hh₀
        r.2]
  obtain ⟨V, i1, i2, i3, ρ, hρ, hρc, hρP⟩ :=
    Representation.exists_irreducible_apply_eq_smul_one_of_injective_sum c P
      (Chebyshev.monic_C_natCast ℂ hN) (Chebyshev.natDegree_C_natCast ℂ N) hN
      (fun k => e (curveClass o ℂ (-1) (Set.range (γ₀ k)))) hb hinj' χ p hp'
  refine ⟨V, i1, i2, i3, ρ, hρ, ⟨hE, hpc, fun γ hinj hsm himm hint g hg => ?_⟩, fun k => ?_⟩
  · have e1 : Ch (curveClass o ℂ (-1) (Set.range γ)) =
        aeval (curveClass o ℂ A (Set.range γ)) (Chebyshev.C ℂ N) :=
      hCh.map_curveClass γ hinj hsm himm hint
    have e2 := hρc (e (curveClass o ℂ (-1) (Set.range γ)))
    rw [hce, hχe, hχr γ hinj hsm himm hint g hg] at e2
    rw [hord, Polynomial.aeval_algHom_apply, ← e1, e2]
  · refine ⟨⟨g, s, hS⟩, k.2, fun γ hinj hsm himm hint hper => ?_⟩
    rw [curveClass_eq_of_isPeripheralLoopAround o A ι hS k.2 γ (γ₀ k) hinj hsm himm hint hper
      (hinj₀ k) (hsm₀ k) (himm₀ k) (hint₀ k) (hper₀ k), ← hPγ k]
    exact hρP k

end Skein.KCF
