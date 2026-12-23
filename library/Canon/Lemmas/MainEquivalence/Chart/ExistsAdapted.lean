import Canon.Lemmas.MainEquivalence.Chart.AdaptedChart
import Canon.Lemmas.MainEquivalence.Chart.AdaptedDerivations
import Canon.Lemmas.MainEquivalence.Chart.AdjointRoots
import Canon.Lemmas.MainEquivalence.Chart.ExistsChart

/-!
# Charts with adapted coordinates

At a bundle on a curve that is induced from a torus, with an action of the multiplicative group and
a linear form of weight two on its first order deformations, there is a chart along exponentials
with coordinates adapted to the infinitesimal automorphisms of positive weight. The derivations of
positive weight that change the gluing may be given.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isAdapted`
-/

noncomputable section

open TensorProduct Module
open HopfAlgebra (BorelTorus)
open CategoryTheory MonoidalCategory AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)
open DerivedGeometry LanglandsStatement
open LanglandsSpectral (FamilyAlong)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H Λ : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- **Charts with adapted coordinates** exist at bundles induced from a torus, for each basis `θ` of
the deformations of positive weight. -/
theorem exists_isAdapted (hG : HopfAlgebra.IsReductive k H) (P : BorelTorus k H Λ)
    (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))
    {T₀ : TwoChartTorsor H C.toTwoChartCurve k}
    {F : TwoChartTorsor (AddMonoidAlgebra k Λ) C.toTwoChartCurve k} (r : FamilyAlong P.torus T₀ F)
    {ν : Λ →+ ℤ} (hν : ∀ α ∈ P.roots, ν α ≠ 0 ∧ Even (ν α)) {e₀ : Module.End k T₀.P₀}
    {e₁ : Module.End k T₀.P₁} {e : Module.End k T₀.P} (he : IsFamilyGrading T₀ e₀ e₁ e)
    (her : ∀ a χ, F.P.coaction.coact (r.hom.toAlgHom a) = r.hom.toAlgHom a ⊗ₜ .single χ 1 →
      r.hom.toAlgHom (e a) = (ν χ : k) • r.hom.toAlgHom a)
    {f : Dual k (Module.End k T₀.P)}
    (hf : extensions T₀.ι₀ ⊔ extensions T₀.ι₁ ≤ LinearMap.ker f)
    (hf₂ : ∀ m ≠ 2, weightDerivations T₀.P e m ≤ LinearMap.ker f)
    (hreg : ∀ h ∈ extensions T₀.ι₀, h ∈ extensions T₀.ι₁ → h ∈ e.raising 1 →
      (∀ θ ∈ verticalDerivations T₀.P, f ⁅θ, h⁆ = 0) → h = 0)
    {q : ℕ} {θ : Fin q → Module.End k T₀.P} {c : Fin q → ℤ} (hc : ∀ i, 0 < c i)
    (hθ : ∀ i, θ i ∈ weightDerivations T₀.P e (2 * c i))
    (hθi : LinearIndependent k fun i ↦ (extensions T₀.ι₀ ⊔ extensions T₀.ι₁).mkQ (θ i))
    (hθs : ∀ m > 0, weightDerivations T₀.P e m ≤
      extensions T₀.ι₀ ⊔ extensions T₀.ι₁ ⊔ Submodule.span k (Set.range θ)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R) (_ : Algebra.Smooth k R)
      (d n : ℕ) (V : RootedChart L T₀ R d (q + n)) (s : ℕ) (t : Fin s → Atiyah T₀)
      (J : Fin s ↪ Fin (d + (q + n))), V.IsAdapted e f t J ∧
        (∀ i : Fin q, (V.pointDerivation (i.castAdd n)).1 = θ i ∧ V.weight (i.castAdd n) = c i) ∧
          ∀ i, V.weight (Fin.natAdd q i) < 0 := by
  classical
  have heven (m : ℤ) (hm : ¬ Even m) : weightDerivations T₀.P e m = ⊥ :=
    weightDerivations_eq_bot hG P r.hom he.isGrading.mem her (by rintro rfl; simp at hm)
      fun α hα h ↦ hm (by
        rw [eq_neg_of_add_eq_zero_left h]
        exact (hν α hα).2.neg)
  obtain ⟨s, n, h, a, η, w, σ, hh, hspan, hind, hη, hσ, hηspan, hηind, hση, hη₀, hηθ⟩ :=
    he.exists_adapted_derivations heven hf hf₂ hreg hc hθ hθi
  choose t ht htm using fun j ↦ exists_atiyah (hh j).2.1 (hh j).2.2.1
  let i : {j // a j = 0} ≃ Fin _ := Finite.equivFin _
  obtain ⟨R, _, _, _, _, d, V, J, hVw, hVe, hVη, hJ⟩ := exists_rootedChart hG P L r
    (fun α h ↦ (hν α h).1) he her (fun l ↦ (hη l).1) (fun l ↦ (hη l).2) hηspan
    (l := fun x ↦ commutatorForm f (h (i.symm x)))
    (fun x ↦ sup_le_ker_commutatorForm hf (hh _).2.1 (hh _).2.2.1)
    (fun x m hm ↦ weightDerivations_le_ker_commutatorForm hf₂ (hh _).2.2.2 (by
      have := (i.symm x).2
      omega)) (hind.comp (fun x ↦ (i.symm x).1) (Subtype.val_injective.comp i.symm.injective))
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  have hη' (l) : (V.pointDerivation l).1 = η l := V.pointDerivation_eq (hη l).2.1 (hVη l)
  have hVη' := V.isKodairaSpencer_natAdd (fun l ↦ (hη l).2.1) hVη
  have hst (j) : (t j).map = h j := htm j
  let J' (j : Fin s) : Fin (d + (q + n)) :=
    if hj : a j = 0 then (J (i ⟨j, hj⟩)).castAdd (q + n) else (σ ⟨j, hj⟩).natAdd d
  have hJ₀ (j) (hj : a j = 0) : J' j = (J (i ⟨j, hj⟩)).castAdd (q + n) := dif_pos hj
  have hJ₁ (j) (hj : a j ≠ 0) : J' j = (σ ⟨j, hj⟩).natAdd d := dif_neg hj
  have hne (l : Fin d) (l' : Fin (q + n)) : l.castAdd (q + n) ≠ l'.natAdd d := fun h ↦ by
    have := congrArg Fin.val h
    simp at this
    omega
  have hJ' : Function.Injective J' := fun j j' h ↦ by
    by_cases hj : a j = 0 <;> by_cases hj' : a j' = 0
    · rw [hJ₀ j hj, hJ₀ j' hj'] at h
      simpa using h
    · rw [hJ₀ j hj, hJ₁ j' hj'] at h
      exact absurd h (hne _ _)
    · rw [hJ₁ j hj, hJ₀ j' hj'] at h
      exact absurd h.symm (hne _ _)
    · rw [hJ₁ j hj, hJ₁ j' hj'] at h
      simpa using h
  refine ⟨R, _, ‹_›, _, ‹_›, d, n, V, s, t, ⟨J', hJ'⟩, ⟨hVe, ?_, ?_, fun j ↦ ?_, ht,
    fun j ↦ ?_, ?_, fun l κ hκ j ↦ ?_⟩,
      fun i ↦ ⟨(hη' _).trans (hηθ i).1, hVw ▸ (hηθ i).2⟩, fun i ↦ ?_⟩
  · simpa only [hη'] using hηspan
  · simpa only [hη'] using hηind
  · show V.weights (J' j) ≤ 0
    by_cases hj : a j = 0
    · rw [hJ₀ j hj, V.weights_castAdd]
    · rw [hJ₁ j hj, V.weights_natAdd, hVw, hσ]
      exact (hh j).1
  · rw [hst]
    exact Module.End.raising_anti (by have := (hh j).1; omega)
      (mem_raising_of_mem_weightDerivations (hh j).2.2.2)
  · simpa only [hst] using hspan
  · rw [hst]
    show commutatorForm f (h j) κ = if J' j = l then 1 else 0
    have hB := sup_le_ker_commutatorForm hf (hh j).2.1 (hh j).2.2.1
    have key {θ : Module.End k T₀.P} (hθ : IsKodairaSpencer V.toOrigin (V.coordinates.deriv l) θ) :
        commutatorForm f (h j) κ = commutatorForm f (h j) θ := by
      have h₁ := hκ.sub_zsmul hθ 1
      rw [one_smul, one_smul, sub_self] at h₁
      have h₂ := hB h₁.mem_sup
      rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at h₂
    induction l using Fin.addCases with
    | left l =>
      obtain ⟨θ, hθ⟩ := exists_isKodairaSpencer hμ V.toPoint (V.base.deriv l)
      rw [key (V.isKodairaSpencer_castAdd hθ)]
      by_cases hj : a j = 0
      · obtain ⟨-, ε₀, ε₁, hε, hr⟩ := isKodairaSpencer_iff.1 hθ
        have h₁ := hJ (i ⟨j, hj⟩) _ ε₀ ε₁ θ hε hr
        rw [i.symm_apply_apply] at h₁
        rw [hJ₀ j hj, ← h₁, CoordinateSystem.deriv_coord]
        simp [apply_ite V.point, eq_comm]
      · rw [hJ₁ j hj, if_neg (hne _ _).symm]
        exact V.apply_eq_zero_of_toPoint hVe he.isGrading hB (l := 2 * a j) (by omega) (fun m hm ↦
          weightDerivations_le_ker_commutatorForm hf₂ (hh j).2.2.2 (by omega)) hθ
    | right l =>
      rw [key (hVη' l)]
      by_cases hj : a j = 0
      · rw [hJ₀ j hj, if_neg (hne _ _)]
        exact hη₀ j l fun h ↦ absurd hj h
      · rw [hJ₁ j hj]
        obtain rfl | h₁ := eq_or_ne (σ ⟨j, hj⟩) l
        · rw [if_pos rfl]
          exact hση ⟨j, hj⟩
        · rw [if_neg (by simpa using h₁)]
          exact hη₀ j l fun _ ↦ h₁
  · rw [hVw]
    refine (hη _).1.lt_of_le (not_lt.1 fun hi ↦ ?_)
    refine Submodule.notMem_sup_span hηind (fun i ↦ (hηθ i).1) (fun j h ↦ ?_)
      (hθs _ (by omega) (hη (Fin.natAdd q i)).2)
    have := congrArg Fin.val h
    simp at this
    omega

end SatakeTheory.CoarseFunctor
