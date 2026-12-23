/-
The highest class of the levels `i ≤ 0`, read in the level zero.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.TopLevels
import Canon.Lemmas.FloerAnalysis.Flavours.HatLevel
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Maps
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.GradedTops

/-!
# Graded tops from the levels `i ≤ 0`

A cycle with the highest class in the levels `i ≤ 0`, no multiple of which is a boundary, has a
graded top as its part of level zero.

## Main results

* `RefinedNotions.SignedNaturality.isGradedTop_of_levels`: the part of level zero.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- A coordinate of a shifted chain, at a level that comes from a level of the source. -/
private theorem levelShift_apply_of_mem {R G : Type*} [CommRing R] {L L' : Set ℤ} (e : ℤ)
    (v : G × L →₀ R) (x : G) (k : L') (hk : (k : ℤ) - e ∈ L) :
    FurtherTheory.FloerNaturality.levelShift R G e L L' v (x, k) = v (x, ⟨(k : ℤ) - e, hk⟩) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
  | single p r =>
    obtain ⟨u, i⟩ := p
    have hs : FurtherTheory.FloerNaturality.levelShift R G e L L' (Finsupp.single (u, i) r) =
        r • (if h : (i : ℤ) + e ∈ L' then
          Finsupp.single (u, (⟨(i : ℤ) + e, h⟩ : L')) (1 : R) else 0) :=
      Finsupp.linearCombination_single R r (u, i)
    by_cases he : (i : ℤ) + e = k
    · have hi : (i : ℤ) + e ∈ L' := he ▸ k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [hs, dif_pos hi, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hR : Finsupp.single (u, i) r (x, (⟨(k : ℤ) - e, hk⟩ : L)) = 0 := by
        rw [Finsupp.single_apply, if_neg]
        intro h
        have h' : (i : ℤ) = (k : ℤ) - e := congrArg (fun p : G × L => (p.2 : ℤ)) h
        omega
      rw [hs, hR]
      split_ifs with hi
      · rw [Finsupp.smul_apply, Finsupp.single_apply, if_neg, smul_zero]
        intro h
        exact he (congrArg (fun p : G × L' => (p.2 : ℤ)) h)
      · rw [smul_zero, Finsupp.zero_apply]

variable {R G : Type*} [CommRing R] [Finite G] {c : G → G → ℤ → R} {M : G → ℤ} {e : ℤ}

/-- **The part of level zero** of a cycle with the highest class is a graded top. -/
theorem isGradedTop_of_levels (H : GradedTower.IsGradedBy c M)
    (hsq : ∀ v, levelDifferential c (Iic 0) (levelDifferential c (Iic 0) v) = 0)
    {θ : G × Iic (0 : ℤ) →₀ R} (h : IsTopCycle c M (Iic 0) e θ)
    (hfree : ∀ r : R, r • θ ∈ LinearMap.range (levelDifferential c (Iic 0)) → r = 0) {t : G →₀ R}
    (ht : ∀ x, t x = θ (x, ⟨0, mem_Iic.2 le_rfl⟩)) :
    IsGradedTop (matrixMap fun x y => c x y 0) M e t := by
  let E := hatLevelEquiv R (Equiv.refl G)
  have hE : E t = FurtherTheory.FloerNaturality.levelShift R G 0 (Iic 0) Flavour.hat.levels θ :=
    Finsupp.ext fun ⟨x, i, hi⟩ => by
      have h0 : i = 0 := hi
      subst h0
      exact (ht x).trans (levelShift_apply_of_mem (L' := Flavour.hat.levels) 0 θ x
        ⟨0, hi⟩ (mem_Iic.2 (sub_zero (0 : ℤ)).le)).symm
  have hd : ∀ v, levelDifferential c Flavour.hat.levels (E v) =
      E (matrixMap (fun x y => c x y 0) v) :=
    levelMap_hatLevelEquiv H.eq_zero_of_neg (Equiv.refl G) (Equiv.refl G) fun x y => by
      rw [Equiv.refl_apply, matrixMap_single_apply, one_mul, Equiv.refl_apply]
  have hr : ∀ v, E v ∈ LinearMap.range (levelDifferential c Flavour.hat.levels) ↔
      v ∈ LinearMap.range (matrixMap fun x y => c x y 0) := fun v =>
    ⟨fun ⟨w, hw⟩ => ⟨E.symm w, E.injective (by rw [← hd, E.apply_symm_apply, hw])⟩,
      fun ⟨w, hw⟩ => ⟨E w, by rw [hd, hw]⟩⟩
  have hdeg : ∀ k v, E v ∈ degreeChains R Flavour.hat.levels M k ↔ v ∈ chainsOfDegree R M k :=
    fun k v => by
      have hv : ∀ x i, E v (x, i) = v x := fun _ _ => rfl
      have hM : ∀ (x : G) (i : Flavour.hat.levels), levelDegree M (x, i) = M x := fun x i => by
        rw [levelDegree, show (i : ℤ) = 0 from i.2, mul_zero, add_zero]
      rw [degreeChains, Finsupp.mem_supported', Finsupp.mem_supported']
      exact ⟨fun h x hx => h (x, ⟨0, rfl⟩) fun e => hx ((hM _ _).symm.trans e),
        fun h ⟨x, i⟩ hx => h x fun e => hx ((hM _ _).trans e)⟩
  have hh := (isTopCycle_hat_iff H hsq h.mem_degreeChains h.differential_eq_zero).2 h
  rw [← hE] at hh
  refine ⟨⟨(hdeg _ _).1 hh.mem_degreeChains, E.injective ?_, fun r hrt => hfree r ?_,
    fun s hs hs0 => ?_⟩, fun {k} hk s hs hs0 => (hr s).1 ?_⟩
  · rw [← hd, hh.differential_eq_zero, map_zero]
  · refine mem_range_of_hat H hsq (h.mem_range_of_lt _ (by omega))
      (Submodule.smul_mem _ r h.mem_degreeChains)
      (by rw [map_smul, h.differential_eq_zero, smul_zero]) ?_
    rw [map_smul, ← hE, ← map_smul]
    exact (hr _).2 hrt
  · obtain ⟨r, hr'⟩ := hh.exists_sub_mem_range (E s) ((hdeg _ _).2 hs) (by rw [hd, hs0, map_zero])
    exact ⟨r, (hr _).1 (by rwa [map_sub, map_smul])⟩
  · exact hh.mem_range_of_lt k hk (E s) ((hdeg _ _).2 hs) (by rw [hd, hs0, map_zero])

end RefinedNotions.SignedNaturality
