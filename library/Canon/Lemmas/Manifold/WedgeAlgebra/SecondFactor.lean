/-
Products with a form pulled back from the second factor.
-/
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.Fubini
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise

/-!
# Products with a form pulled back from the second factor

* `Manifold.WedgeAlgebra.wedgeAt_snd`: the value on vectors of the first factor followed by
  vectors of the second.
* `Manifold.WedgeAlgebra.integral_wedgeForms_pullback_snd`: the integral of such a product, the
  first factor integrated first.
-/

open Finset Equiv Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.WedgeAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p q : ℕ}

/-- The product of any form and a form pulled back from the second factor of `E × F`, on vectors of
`E` followed by vectors of `F` in number equal to the degrees, is the product of their values on
the vectors of `E` and of `F`. -/
theorem wedgeAt_snd (a : (E × F) [⋀^Fin p]→L[ℝ] ℝ) (b : F [⋀^Fin q]→L[ℝ] ℝ) (v : Fin p → E)
    (w : Fin q → F) :
    wedgeAt a (b.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E F))
      (Fin.append (fun i => (v i, (0 : F))) fun j => ((0 : E), w j)) =
        (a fun i => (v i, (0 : F))) * b w := by
  set u : Fin (p + q) → E × F := Fin.append (fun i => (v i, (0 : F))) fun j => ((0 : E), w j)
  set e : Perm (Fin p) × Perm (Fin q) → Perm (Fin (p + q)) := fun x =>
    finSumFinEquiv.permCongr (Perm.sumCongr x.1 x.2)
  have hinj : Function.Injective e := fun x y hxy =>
    Perm.sumCongrHom_injective (finSumFinEquiv.permCongr.injective hxy)
  rw [wedgeAt_apply, altSum, ← sum_subset (subset_univ (univ.image e)), sum_image hinj.injOn]
  · have hterm (x : Perm (Fin p) × Perm (Fin q)) :
        ((Perm.sign (e x) : ℤ) : ℝ) *
          (a ((u ∘ ⇑(e x)) ∘ Fin.castAdd q) *
            b.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E F)
              ((u ∘ ⇑(e x)) ∘ Fin.natAdd p)) = (a fun i => (v i, (0 : F))) * b w := by
      have h1 : (u ∘ ⇑(e x)) ∘ Fin.castAdd q = (fun i => (v i, (0 : F))) ∘ ⇑x.1 := by
        funext i; simp [e, u]
      have h2 : ⇑(ContinuousLinearMap.snd ℝ E F) ∘ ((u ∘ ⇑(e x)) ∘ Fin.natAdd p) = w ∘ ⇑x.2 := by
        funext i; simp [e, u]
      have ha : a ((fun i => (v i, (0 : F))) ∘ ⇑x.1) =
          ((Perm.sign x.1 : ℤ) : ℝ) * a fun i => (v i, (0 : F)) :=
        (a.toAlternatingMap.map_perm _ x.1).trans (by rw [Units.smul_def, zsmul_eq_mul]; rfl)
      have hb : b (w ∘ ⇑x.2) = ((Perm.sign x.2 : ℤ) : ℝ) * b w :=
        (b.toAlternatingMap.map_perm w x.2).trans (by rw [Units.smul_def, zsmul_eq_mul]; rfl)
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, h1, h2, ha, hb, e,
        Perm.sign_permCongr, Perm.sign_sumCongr, Units.val_mul, Int.cast_mul]
      rcases Int.units_eq_one_or (Perm.sign x.1) with h | h <;>
        rcases Int.units_eq_one_or (Perm.sign x.2) with h' | h' <;> simp [h, h']
    rw [sum_congr rfl fun x _ => hterm x, sum_const, card_univ, Fintype.card_prod,
      Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_mul, inv_mul_cancel₀, one_smul]
    positivity
  · intro σ _ hσ
    by_cases hmaps : ∀ j : Fin q, ∃ k : Fin q, σ (Fin.natAdd p j) = Fin.natAdd p k
    · exfalso
      apply hσ
      set τ := finSumFinEquiv.symm.permCongr σ
      have hr : Set.MapsTo τ (Set.range Sum.inr) (Set.range Sum.inr) := by
        rintro _ ⟨j, rfl⟩
        obtain ⟨k, hk⟩ := hmaps j
        exact ⟨k, by simp [τ, hk]⟩
      have hbij : Set.BijOn τ (Set.range Sum.inr) (Set.range Sum.inr) :=
        (Set.finite_range _).injOn_iff_bijOn_of_mapsTo hr |>.1 τ.injective.injOn
      obtain ⟨⟨π, ρ⟩, hπρ⟩ :=
        Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl (σ := τ) (by
          rintro _ ⟨i, rfl⟩
          rcases h : τ (Sum.inl i) with i' | j
          · exact ⟨i', rfl⟩
          · obtain ⟨s, ⟨k, rfl⟩, hs⟩ := hbij.surjOn ⟨j, rfl⟩
            exact absurd (τ.injective (h.trans hs.symm)) Sum.inl_ne_inr)
      refine mem_image.2 ⟨(π, ρ), mem_univ _, ?_⟩
      have : Perm.sumCongr π ρ = finSumFinEquiv.symm.permCongr σ := hπρ
      ext k
      simp [e, this]
    · push Not at hmaps
      obtain ⟨j, hj⟩ := hmaps
      obtain ⟨s, hs⟩ := (finSumFinEquiv (m := p) (n := q)).surjective (σ (Fin.natAdd p j))
      rcases s with i | i
      · rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
          b.map_coord_zero j ?_, mul_zero, mul_zero]
        simp [u, ← hs]
      · exact absurd (by simpa using hs.symm) (hj i)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  [CompactSpace N] {k l : ℕ}

/-- The integral over `M × N` of a form of the degree of `M` times a form of top degree pulled back
from `N` is a multiple of the integral of the latter, when the integrals of the former over the
copies of `M` are constant where the latter does not vanish. -/
theorem integral_wedgeForms_pullback_snd (oM : Orientation I M) (oN : Orientation J N)
    (hk : k = finrank ℝ E) (hl : l = finrank ℝ F)
    {r : (z : M × N) → TangentSpace (I.prod J) z [⋀^Fin k]→L[ℝ] ℝ} (hr : IsSmoothForm (I.prod J) r)
    {ζ : (y : N) → TangentSpace J y [⋀^Fin l]→L[ℝ] ℝ} (hζ : IsSmoothForm J ζ) {c : ℝ}
    (hg : ∀ y, ζ y = 0 ∨
      integral I oM (pullback I (I.prod J) (fun x => (x, y)) r) = c) :
    integral (I.prod J) (oM.prod oN) (wedgeForms r (pullback (I.prod J) J Prod.snd ζ)) =
      c * integral J oN ζ := by
  subst hk hl
  have hmul : c * integral J oN ζ = integral J oN (c • ζ) := by
    rw [integral, integral, dif_pos rfl, dif_pos rfl, ← smul_eq_mul]
    exact (chartSum_smul J oN c ζ rfl (finBasis ℝ F) (finBasis ℝ F).addHaar
      (fun c => ⇑((chartPartition J N).1 c)) id).symm
  rw [hmul]
  refine integral_prod_eq_integral_integral_swap oM oN rfl rfl finrank_prod.symm
    ((isSmoothForm_wedgeForms hr (hζ.pullback contMDiff_snd)).continuousInCharts (I.prod J))
    (β := fun y w => ζ y w • pullback I (I.prod J) (fun x => (x, y)) r)
    (fun x y v w => ?_) fun y w => ?_
  · have hsnd : (show (E × F) [⋀^Fin (finrank ℝ F)]→L[ℝ] ℝ from
        pullback (I.prod J) J Prod.snd ζ (x, y)) =
        (show F [⋀^Fin (finrank ℝ F)]→L[ℝ] ℝ from ζ y).compContinuousLinearMap
          (ContinuousLinearMap.snd ℝ E F) := by
      ext u
      refine (pullback_apply (I := I.prod J) (I' := J) Prod.snd ζ (x, y) u).trans ?_
      rw [mfderiv_snd]
      rfl
    have e := wedgeAt_snd (E := E) (F := F)
      (show (E × F) [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ from r (x, y))
      (show F [⋀^Fin (finrank ℝ F)]→L[ℝ] ℝ from ζ y) v w
    rw [← hsnd] at e
    refine Eq.trans ?_ (e.trans ?_)
    · congr 1
      funext i
      induction i using Fin.addCases with
      | left a =>
        refine Eq.trans ?_ (Fin.append_left (α := E × F) _ _ a).symm
        show Sum.elim _ _ ((_root_.Orientation.finSumFinrankEquiv ℝ E F).symm _) = _
        rw [show (_root_.Orientation.finSumFinrankEquiv ℝ E F).symm
          (Fin.cast finrank_prod.symm (Fin.castAdd (finrank ℝ F) a)) = Sum.inl a from by
            rw [Equiv.symm_apply_eq]; rfl]
        rfl
      | right a =>
        refine Eq.trans ?_ (Fin.append_right (α := E × F) _ _ a).symm
        show Sum.elim _ _ ((_root_.Orientation.finSumFinrankEquiv ℝ E F).symm _) = _
        rw [show (_root_.Orientation.finSumFinrankEquiv ℝ E F).symm
          (Fin.cast finrank_prod.symm (Fin.natAdd (finrank ℝ E) a)) = Sum.inr a from by
            rw [Equiv.symm_apply_eq]; rfl]
        rfl
    · show _ = ζ y w * pullback I (I.prod J) (fun x => (x, y)) r x v
      rw [mul_comm, pullback_apply]
      congr 2
      funext i
      rw [mfderiv_prod_left]
      rfl
  · have hsm : ∀ (t : ℝ) (α : (x : M) → TangentSpace I x [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ),
        integral I oM (t • α) = t * integral I oM α := fun t α => by
      rw [integral, integral, dif_pos rfl, dif_pos rfl, ← smul_eq_mul]
      exact chartSum_smul I oM t α rfl (finBasis ℝ E) (finBasis ℝ E).addHaar
        (fun c => ⇑((chartPartition I M).1 c)) id
    rw [hsm]
    rcases hg y with h0 | h1
    · show c * ζ y w = ζ y w * _
      simp [h0]
    · show c * ζ y w = ζ y w * _
      rw [h1, mul_comm]

end Manifold.WedgeAlgebra
