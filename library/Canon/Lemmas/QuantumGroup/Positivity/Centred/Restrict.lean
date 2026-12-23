/-
Centred families on retracts.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Comap
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Weights
import Mathlib.Data.Fintype.Option

/-!
# Centred families on retracts

A centred family over `Option W` gives one over `W` on the retract cut out by the members with
an index in `W`, with the same linking.

## Main results

* `QuantumGroup.PositivityRoute.IsCentredFamily.exists_restrict`
-/

open Finset Module

namespace QuantumGroup.PositivityRoute

variable {K V Q S : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Q] [Module K Q]
  {T : S → End K V} {G : ℤ → Submodule K V} {T' : S → End K Q} {G' : ℤ → Submodule K Q}
  {W : Type} [Fintype W] [DecidableEq W] {κ : Type} [Fintype κ] {g : κ → End K V} {z : κ → ℤ}

/-- A centred family with symmetric centres restricts to a retract that the idempotents over `W`
cut out. -/
theorem IsCentredFamily.exists_restrict (h : IsCentredFamily (degreeMaps T G) g z)
    (hc : CompleteOrthogonalIdempotents g) (hne : ∀ k, g k ≠ 0) (pk : κ → Option W)
    (hsym : HasSymmetricCentres (degreeMaps T G) g z pk) (i : Q →ₗ[K] V) (r : V →ₗ[K] Q)
    (hri : ∀ x, r (i x) = x) (hiT : ∀ s x, i (T' s x) = T s (i x))
    (hrT : ∀ s v, r (T s v) = T' s (r v)) (hiG : ∀ y, ∀ x ∈ G' y, i x ∈ G y)
    (hrG : ∀ y, ∀ v ∈ G y, r v ∈ G' y)
    (hcut : i ∘ₗ r = ∑ w, ∑ k with pk k = some w, g k) :
    ∃ (κ' : Type) (_ : Fintype κ') (pk' : κ' → W) (z' : κ' → ℤ) (g' : κ' → commutant T'),
      IsCentredFamily (commutantDegree T' G') g' z' ∧ CompleteOrthogonalIdempotents g' ∧
        (∀ k, g' k ≠ 0) ∧
        (∀ w v, i (((∑ k with pk' k = w, g' k : commutant T') : End K Q) (r v)) =
          (∑ k with pk k = some w, g k) v) ∧
        HasSymmetricCentres (commutantDegree T' G') g' z' pk' := by
  classical
  let κ' := {k : κ // (pk k).isSome}
  let pk' : κ' → W := fun k => (pk k.1).get k.2
  have hpk' : ∀ k : κ', pk k.1 = some (pk' k) := fun k => (Option.some_get k.2).symm
  let Ω : End K V := i ∘ₗ r
  have hfib : ∀ (w : W) (F : κ → End K V),
      ∑ k : κ' with pk' k = w, F k.1 = ∑ k with pk k = some w, F k := fun w F =>
    sum_bij (fun k _ => k.1) (fun k hk => by simp_all [hpk' k])
      (fun k _ l _ hkl => Subtype.ext hkl)
      (fun b hb => ⟨⟨b, by simp [(mem_filter.1 hb).2]⟩,
        mem_filter.2 ⟨mem_univ _, Option.get_of_eq_some _ (mem_filter.1 hb).2⟩, rfl⟩) fun k _ => rfl
  have hΩ : Ω = ∑ k : κ', g k.1 := by
    rw [show Ω = _ from hcut, ← sum_fiberwise univ pk' fun k => g k.1]
    exact sum_congr rfl fun w _ => (hfib w g).symm
  have hl : ∀ k : κ', Ω * g k.1 = g k.1 := fun k => by
    rw [hΩ, sum_mul, sum_eq_single k (fun b _ hb => hc.ortho fun e => hb (Subtype.ext e))
      (fun hk => absurd (mem_univ k) hk), (hc.idem k.1).eq]
  have hr : ∀ k : κ', g k.1 * Ω = g k.1 := fun k => by
    rw [hΩ, mul_sum, sum_eq_single k (fun b _ hb => hc.ortho fun e => hb (Subtype.ext e.symm))
      (fun hk => absurd (mem_univ k) hk), (hc.idem k.1).eq]
  let a : commutant T' →ₗ[K] End K V :=
    (LinearMap.llcomp K V Q V i) ∘ₗ (LinearMap.lcomp K Q r) ∘ₗ (commutant T').val.toLinearMap
  have happ : ∀ x v, a x v = i ((x : End K Q) (r v)) := fun _ _ => rfl
  have hmul : ∀ x y, a (x * y) = a x * a y := fun x y => LinearMap.ext fun v => by
    simp [happ, hri]
  have hinj : Function.Injective a := fun x y hxy => Subtype.ext <| LinearMap.ext fun q => by
    have := congrArg r (LinearMap.congr_fun hxy (i q))
    simpa [happ, hri] using this
  have hmem : ∀ δ, ∀ x ∈ commutantDegree T' G' δ, a x ∈ degreeMaps T G δ := fun δ x hx =>
    ⟨fun q v => by rw [happ, happ, hrT, commutant_apply, hiT],
      fun y v hv => by rw [happ]; exact hiG _ _ (hx.2 y _ (hrG y v hv))⟩
  have hsurj : ∀ δ, ∀ x ∈ degreeMaps T G δ, Ω * x * Ω = x →
      ∃ x' ∈ commutantDegree T' G' δ, a x' = x := by
    intro δ x hx hfx
    have hmem' : r ∘ₗ x ∘ₗ i ∈ degreeMaps T' G' δ :=
      ⟨fun q v => by simp [hiT, hx.1, hrT],
        fun y v hv => hrG _ _ (hx.2 y _ (hiG y v hv))⟩
    exact ⟨⟨_, mem_commutant_of_mem_degreeMaps hmem'⟩, hmem', LinearMap.ext fun v => by
      conv_rhs => rw [← hfx]
      rfl⟩
  choose g' hg'mem hg' using fun k : κ' => hsurj 0 (g k.1) (h.mem_zero k.1) (by rw [hl, hr])
  have hcentred := (h.comp (Subtype.val : κ' → κ)).comap a Ω g' hmul hinj hmem hsurj hl hr hg'
  refine ⟨κ', inferInstance, pk', z ∘ Subtype.val, g', hcentred,
    ⟨⟨hcentred.idem, fun k l hkl => hinj ?_⟩, hinj ?_⟩,
    fun k h0 => hne k.1 (by rw [← hg' k, h0, map_zero]), fun w v => ?_, fun w k s => ?_⟩
  · simp only [hmul, hg', map_zero]
    exact hc.ortho fun e => hkl (Subtype.ext e)
  · rw [map_sum, show a 1 = Ω from rfl, hΩ]
    exact sum_congr rfl fun k _ => hg' k
  · rw [← happ, map_sum, ← hfib w g]
    exact congrArg (· v) (sum_congr rfl fun k _ => hg' k)
  · have hlink := IsCentredFamily.linked_comap_iff (z := z ∘ Subtype.val) a Ω g' hmul hinj hmem
      hsurj hl hr hg'
    have hcard : ∀ s, Nat.card {b : κ' // pk' b = w ∧ z b.1 = s ∧
        Linked (commutantDegree T' G') g' (z ∘ Subtype.val) b k} =
          Nat.card {b : κ // pk b = some w ∧ z b = s ∧ Linked (degreeMaps T G) g z b k.1} :=
      fun s => Nat.card_congr
        { toFun := fun b => ⟨b.1.1, by rw [hpk', b.2.1], b.2.2.1, (hlink _ _).1 b.2.2.2⟩
          invFun := fun b => ⟨⟨b.1, by simp [b.2.1]⟩, by simp [pk', b.2.1], b.2.2.1,
            (hlink _ k).2 b.2.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    simp only [Function.comp_apply]
    rw [hcard, hcard]
    exact hsym (some w) k.1 s

end QuantumGroup.PositivityRoute
