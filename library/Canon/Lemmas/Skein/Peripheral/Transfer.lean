/-
Independence of the peripheral classes over the Chebyshev-Frobenius image: change of model.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Curve
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurveTransfer
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.Surface.PuncturedType
import Canon.Surface.PeripheralAround

/-!
# Peripheral classes over the Chebyshev-Frobenius image, over any model

Let `S` be a punctured surface and `Ch` a Chebyshev-Frobenius homomorphism of degree `N` between
two of its skein algebras.  The classes `P v` of the small loops around the punctures `v` are
central, and the products `Ch y * ∏ v, P v ^ a v`, for `a v < N`, are independent over the source
of `Ch`: the map sending a finitely supported family `(y_a)` to the sum of the
`Ch y_a * ∏ v, P v ^ a v` is injective.

This file carries that statement from the surfaces charted over the half-plane on a type of the
lowest universe to the surfaces charted over any model with corners, on a type of any universe:
an orientation-preserving diffeomorphism onto a copy over the half-plane
(`Skein.exists_halfSpace_model`) induces isomorphisms of the skein algebras which carry classes
of curves to classes of curves, a Chebyshev-Frobenius homomorphism to a homomorphism with the
same values on curves, central elements to central elements, and loops around a puncture to
loops around the same puncture.

## Main results

* `Skein.KCF.injective_sum_mul_peripheral_of_forall_halfSpace`: the transfer.
-/

open scoped Manifold ContDiff
open Set Function Polynomial

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {Sbar : Type*} [TopologicalSpace Sbar] {g s : ℕ} {ι : S → Sbar}
  {R : Type*} [CommRing R] {ε ζ : Rˣ} {N : ℕ}

/-- **Independence of the peripheral classes: change of model.**  Suppose that for every oriented
punctured surface of genus `g` with `s` punctures charted over the half-plane on a type of the
lowest universe, not the sphere with at most two punctures if there is a puncture, for every
homomorphism `Ch₀` between two of its skein algebras which sends the class of each simple closed
curve to `T_N` of its class, and every family `P₀` of central elements which are classes of small
loops around the punctures, the map `(y_a) ↦ ∑ Ch₀ y_a * ∏ v, P₀ v ^ a v` on the families indexed
by the exponents `a v < N` is injective.  Then the same holds for every oriented punctured surface
`S` of genus `g` with `s` punctures charted over any model, of negative Euler characteristic if
there is a puncture, and every Chebyshev-Frobenius homomorphism `Ch` of degree `N`. -/
theorem injective_sum_mul_peripheral_of_forall_halfSpace
    (hcore : ∀ (F₀ : Type) [TopologicalSpace F₀] [ChartedSpace (EuclideanHalfSpace 2) F₀]
      [IsManifold (𝓡∂ 2) ∞ F₀] [T2Space F₀] (o₀ : Manifold.Orientation (𝓡∂ 2) F₀)
      (ι₀ : F₀ → Sbar),
      Surface.IsPuncturedSurface ι₀ g s → ((range ι₀)ᶜ.Nonempty → ¬ (g = 0 ∧ s ≤ 2)) →
      ∀ [Fintype ↥(range ι₀)ᶜ] (Ch₀ : SkeinAlgebra o₀ R ε →ₐ[R] SkeinAlgebra o₀ R ζ),
      (∀ γ : C(Circle, F₀), Injective γ →
        ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t : ℝ => γ (Circle.exp t)) →
        (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) →
        (∀ z, (𝓡∂ 2).IsInteriorPoint (γ z)) →
        Ch₀ (curveClass o₀ R ε (range γ)) =
          aeval (curveClass o₀ R ζ (range γ)) (Chebyshev.C R N)) →
      ∀ P₀ : ↥(range ι₀)ᶜ → Subalgebra.center R (SkeinAlgebra o₀ R ζ),
      (∀ v : ↥(range ι₀)ᶜ, ∃ γ : C(Circle, F₀), Injective γ ∧
        ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
        (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
        (∀ z, (𝓡∂ 2).IsInteriorPoint (γ z)) ∧
        Surface.IsPeripheralLoopAround (range ι₀)ᶜ (v : Sbar) (ι₀ '' range γ) ∧
        (P₀ v : SkeinAlgebra o₀ R ζ) = curveClass o₀ R ζ (range γ)) →
      Injective fun x : (↥(range ι₀)ᶜ → Fin N) →₀ SkeinAlgebra o₀ R ε =>
        x.sum fun a y => Ch₀ y *
          ((∏ v, P₀ v ^ (a v : ℕ) : Subalgebra.center R (SkeinAlgebra o₀ R ζ)) :
            SkeinAlgebra o₀ R ζ))
    (o : Manifold.Orientation I S) (hS : Surface.IsPuncturedSurface ι g s)
    (hχ : (range ι)ᶜ.Nonempty → AlgebraicTopology.eulerCharacteristic S < 0)
    [Fintype ↥(range ι)ᶜ] (Ch : SkeinAlgebra o R ε →ₐ[R] SkeinAlgebra o R ζ)
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap)
    (P : ↥(range ι)ᶜ → Subalgebra.center R (SkeinAlgebra o R ζ))
    (hP : ∀ v : ↥(range ι)ᶜ, ∃ γ : C(Circle, S), Injective γ ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
      (∀ z, I.IsInteriorPoint (γ z)) ∧
      Surface.IsPeripheralLoopAround (range ι)ᶜ (v : Sbar) (ι '' range γ) ∧
      (P v : SkeinAlgebra o R ζ) = curveClass o R ζ (range γ)) :
    Injective fun x : (↥(range ι)ᶜ → Fin N) →₀ SkeinAlgebra o R ε =>
      x.sum fun a y => Ch y *
        ((∏ v, P v ^ (a v : ℕ) : Subalgebra.center R (SkeinAlgebra o R ζ)) :
          SkeinAlgebra o R ζ) := by
  classical
  -- the surface over the half-plane on a type of the lowest universe
  obtain ⟨F₀, _, _, _, o₀, Φ, hF₀, hΦ⟩ := exists_halfSpace_model o hS.isOfType
  have := hF₀.t2Space
  have := hS.isOfType.boundarylessManifold I
  have := hF₀.boundarylessManifold (𝓡∂ 2)
  have hΦ' : o₀.Preserves o Φ.symm := hΦ.diffeomorph_symm
  let Ψε : SkeinAlgebra o R ε ≃ₐ[R] SkeinAlgebra o₀ R ε := SkeinAlgebra.mapAlgEquiv Φ hΦ
  let Ψζ : SkeinAlgebra o R ζ ≃ₐ[R] SkeinAlgebra o₀ R ζ := SkeinAlgebra.mapAlgEquiv Φ hΦ
  -- the presentation of the copy, with the same punctures
  let ι₀ : F₀ → Sbar := ι ∘ Φ.symm
  have hS₀ : Surface.IsPuncturedSurface ι₀ g s := hS.comp_homeomorph Φ.symm.toHomeomorph
  have hr : range ι₀ = range ι := Φ.symm.surjective.range_comp ι
  let e : ↥(range ι₀)ᶜ ≃ ↥(range ι)ᶜ := Equiv.setCongr (congrArg compl hr)
  have he : ∀ v, ((e v : ↥(range ι)ᶜ) : Sbar) = v := fun v => rfl
  let _ : Fintype ↥(range ι₀)ᶜ := Fintype.ofEquiv _ e.symm
  have hset : ∀ V V' : Set Sbar, V = V' → ∀ (x : Sbar) (C : Set Sbar),
      Surface.IsPeripheralLoopAround V' x C → Surface.IsPeripheralLoopAround V x C := by
    rintro V _ rfl x C h
    exact h
  have hgs : (range ι₀)ᶜ.Nonempty → ¬ (g = 0 ∧ s ≤ 2) := fun hne => by
    have := hS.isOfType.two_lt_of_eulerCharacteristic_neg (hχ (hr ▸ hne))
    omega
  -- the homomorphism of the copy
  let Ch₀ : SkeinAlgebra o₀ R ε →ₐ[R] SkeinAlgebra o₀ R ζ :=
    (Ψζ.toAlgHom.comp Ch).comp Ψε.symm.toAlgHom
  have hCh₀ : ∀ γ : C(Circle, F₀), Injective γ →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t : ℝ => γ (Circle.exp t)) →
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) →
      (∀ z, (𝓡∂ 2).IsInteriorPoint (γ z)) →
      Ch₀ (curveClass o₀ R ε (range γ)) =
        aeval (curveClass o₀ R ζ (range γ)) (Chebyshev.C R N) := by
    intro γ hinj hsm himm _
    let γ' : C(Circle, S) := (Φ.symm.toHomeomorph : C(F₀, S)).comp γ
    have hinj' : Injective γ' := Φ.symm.injective.comp hinj
    have hsm' : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ' (Circle.exp t) :=
      contMDiff_diffeomorph_comp_circle Φ.symm hsm
    have himm' : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ' (Circle.exp t)) t ≠ 0 :=
      mfderiv_diffeomorph_comp_circle_ne_zero Φ.symm hsm himm
    have hint' : ∀ z, I.IsInteriorPoint (γ' z) := fun z =>
      BoundarylessManifold.isInteriorPoint
    have hrange : (range fun z => Φ (γ' z)) = range γ := by
      congr 1
      ext z
      exact Φ.apply_symm_apply (γ z)
    have h1 : ∀ A : Rˣ, SkeinAlgebra.mapAlgEquiv (R := R) (A := A) Φ hΦ
        (curveClass o R A (range γ')) = curveClass o₀ R A (range γ) := fun A => by
      rw [mapAlgEquiv_curveClass_range Φ hΦ γ' hinj' hsm' himm' hint', hrange]
    change Ψζ (Ch (Ψε.symm (curveClass o₀ R ε (range γ)))) = _
    rw [← h1 ε]
    change Ψζ (Ch (Ψε.symm (Ψε (curveClass o R ε (range γ'))))) = _
    rw [AlgEquiv.symm_apply_apply]
    have h2 := hCh.map_curveClass γ' hinj' hsm' himm' hint'
    rw [AlgHom.toLinearMap_apply] at h2
    rw [h2, ← h1 ζ]
    exact (Polynomial.aeval_algHom_apply Ψζ.toAlgHom _ _).symm
  -- the central classes of the copy
  let cΨ : Subalgebra.center R (SkeinAlgebra o R ζ) →*
      Subalgebra.center R (SkeinAlgebra o₀ R ζ) :=
    { toFun := fun z => ⟨Ψζ z, MulEquivClass.apply_mem_center Ψζ z.2⟩
      map_one' := Subtype.ext (map_one Ψζ)
      map_mul' := fun a b => Subtype.ext (map_mul Ψζ _ _) }
  have hcΨ : ∀ z, ((cΨ z : Subalgebra.center R (SkeinAlgebra o₀ R ζ)) :
      SkeinAlgebra o₀ R ζ) = Ψζ z := fun z => rfl
  let P₀ : ↥(range ι₀)ᶜ → Subalgebra.center R (SkeinAlgebra o₀ R ζ) := fun v => cΨ (P (e v))
  have hP₀ : ∀ v : ↥(range ι₀)ᶜ, ∃ γ : C(Circle, F₀), Injective γ ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
      (∀ z, (𝓡∂ 2).IsInteriorPoint (γ z)) ∧
      Surface.IsPeripheralLoopAround (range ι₀)ᶜ (v : Sbar) (ι₀ '' range γ) ∧
      (P₀ v : SkeinAlgebra o₀ R ζ) = curveClass o₀ R ζ (range γ) := by
    intro v
    obtain ⟨γ, hinj, hsm, himm, hint, hper, hPv⟩ := hP (e v)
    refine ⟨(Φ.toHomeomorph : C(S, F₀)).comp γ, Φ.injective.comp hinj,
      contMDiff_diffeomorph_comp_circle Φ hsm,
      mfderiv_diffeomorph_comp_circle_ne_zero Φ hsm himm,
      fun z => BoundarylessManifold.isInteriorPoint, ?_, ?_⟩
    · have himage : ι₀ '' range ((Φ.toHomeomorph : C(S, F₀)).comp γ) = ι '' range γ := by
        ext y
        constructor
        · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
          exact ⟨γ z, mem_range_self z, (congrArg ι (Φ.symm_apply_apply (γ z))).symm⟩
        · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
          exact ⟨Φ (γ z), ⟨z, rfl⟩, congrArg ι (Φ.symm_apply_apply (γ z))⟩
      have hper' : Surface.IsPeripheralLoopAround (range ι)ᶜ (v : Sbar) (ι '' range γ) := hper
      rw [himage]
      exact hset _ _ (congrArg compl hr) _ _ hper'
    · change Ψζ (P (e v) : SkeinAlgebra o R ζ) = _
      rw [hPv]
      exact mapAlgEquiv_curveClass_range Φ hΦ γ hinj hsm himm hint
  have hinj₀ := hcore F₀ o₀ ι₀ hS₀ hgs Ch₀ hCh₀ P₀ hP₀
  -- the two maps correspond under the isomorphisms
  let f : (↥(range ι)ᶜ → Fin N) ≃ (↥(range ι₀)ᶜ → Fin N) :=
    Equiv.arrowCongr e.symm (Equiv.refl _)
  let T : ((↥(range ι)ᶜ → Fin N) →₀ SkeinAlgebra o R ε) →
      ((↥(range ι₀)ᶜ → Fin N) →₀ SkeinAlgebra o₀ R ε) := fun x =>
    Finsupp.equivMapDomain f (Finsupp.mapRange Ψε (map_zero Ψε) x)
  have hT : Injective T := fun x x' h => by
    have h1 : Finsupp.mapRange Ψε (map_zero Ψε) x = Finsupp.mapRange Ψε (map_zero Ψε) x' :=
      (Finsupp.equivCongrLeft f).injective h
    exact Finsupp.mapRange_injective Ψε (map_zero Ψε) Ψε.injective h1
  have hprod : ∀ a : ↥(range ι)ᶜ → Fin N,
      ((∏ v, P₀ v ^ ((f a v : Fin N) : ℕ) : Subalgebra.center R (SkeinAlgebra o₀ R ζ)) :
        SkeinAlgebra o₀ R ζ) =
      Ψζ ((∏ v, P v ^ (a v : ℕ) : Subalgebra.center R (SkeinAlgebra o R ζ)) :
        SkeinAlgebra o R ζ) := by
    intro a
    rw [← hcΨ, map_prod]
    congr 1
    rw [← Equiv.prod_comp e fun v => cΨ (P v ^ (a v : ℕ))]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_pow]
    have : f a v = a (e v) := rfl
    rw [this]
  have hcomm : ∀ x, (T x).sum (fun a y => Ch₀ y *
      ((∏ v, P₀ v ^ (a v : ℕ) : Subalgebra.center R (SkeinAlgebra o₀ R ζ)) :
        SkeinAlgebra o₀ R ζ)) =
      Ψζ (x.sum fun a y => Ch y *
        ((∏ v, P v ^ (a v : ℕ) : Subalgebra.center R (SkeinAlgebra o R ζ)) :
          SkeinAlgebra o R ζ)) := by
    intro x
    rw [Finsupp.sum_equivMapDomain, Finsupp.sum_mapRange_index (fun a => by simp),
      map_finsuppSum]
    refine Finsupp.sum_congr fun a _ => ?_
    rw [hprod a, map_mul]
    change Ψζ (Ch (Ψε.symm (Ψε (x a)))) * _ = _
    rw [AlgEquiv.symm_apply_apply]
  intro x x' hxx'
  exact hT (hinj₀ ((hcomm x).trans ((congrArg Ψζ hxx').trans (hcomm x').symm)))

end Skein.KCF
