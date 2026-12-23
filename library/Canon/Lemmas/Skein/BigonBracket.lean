/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonGermValue
import Canon.Lemmas.Skein.BigonLeftWord
import Canon.Lemmas.Skein.Wall.Chain
import Canon.Lemmas.Skein.Wall.FramingHomotopy
import Canon.Lemmas.Skein.Wall.JoinBands

/-!
# The bracket of the stated tangles of the strip

The value of a germ of a tangle of the strip (`Skein.Bigon.IsGermValue`) descends to the stated
tangles of the strip: there is a function `kb` on stated tangles, constant on isotopy classes,
whose value on the stated tangle of the thin bands of a germ is the value of the germ for the
words of the states on the two edges (`Skein.Bigon.exists_isBracket`).

The value of a stated tangle is the value of the germ of any of its parametrisations, with the
transversal variable of the bands with ends clamped.  It does not depend on the parametrisation:
two parametrisations of one tangle are joined by a family of germs, up to a change of the
parameters (`Skein.KRel.exists_isTangleGermFamily_isReparam`).  An isotopy of stated tangles is a
family of germs.  A germ and the clamped germ of its thin bands are framings of the same cores
in the same class (`Skein.KRel.IsTangleGerm.framingHomotopic_thinBand_clampArc`).

## Main definitions and statements

* `Skein.KRel.IsReparam.clampArc`: a change of the parameters to a parametrisation is one to its
  clamped germ.
* `Skein.KRel.IsTangleGerm.framingHomotopic_thinBand_clampArc`: a germ and the clamped germ of
  its thin bands.
* `Skein.Bigon.IsBracket w b kb`, `Skein.Bigon.exists_isBracket`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-! ### The differential of a map of the plane after a map of the plane -/

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The differential within a set of a map of the plane into a manifold after a map of the
plane. -/
theorem mfderivWithin_comp_hasFDerivAt_apply {f : ℝ × ℝ → M} {g : ℝ × ℝ → ℝ × ℝ}
    {g' : ℝ × ℝ →L[ℝ] ℝ × ℝ} {s s' : Set (ℝ × ℝ)} {p q : ℝ × ℝ} (hq : g p = q)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I f s' q) (hg : HasFDerivAt g g' p)
    (hmaps : MapsTo g s s') (hs : UniqueDiffWithinAt ℝ s p) (v : ℝ × ℝ) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun x => f (g x)) s p v =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f s' q (g' v) := by
  subst hq
  have h1 := mfderivWithin_comp p hf
    hg.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt hmaps
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hs)
  have h2 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g s p = g' := by
    rw [mfderivWithin_eq_fderivWithin, hg.hasFDerivWithinAt.fderivWithin hs]
  change mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (f ∘ g) s p v = _
  rw [h1]
  change mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f s' (g p)
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g s p v) = _
  rw [h2]
  rfl

end Manifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S} {n m n' m' : ℕ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {c' : Fin n' → ℝ × ℝ → S × ℝ}
  {a' : Fin m' → ℝ × ℝ → S × ℝ}

/-! ### Changes of the parameters and clamped germs -/

/-- The differential within the rectangle of a clamped band at a point of the core is the
differential of the band. -/
theorem mfderivWithin_clampArc (a : Fin m → ℝ × ℝ → S × ℝ) (j : Fin m) (t : ℝ) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (clampArc a j) bandRect (t, 0) =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect (t, 0) := by
  have hN : (univ : Set ℝ) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2) ∈ 𝓝 ((t, 0) : ℝ × ℝ) :=
    prod_mem_nhds Filter.univ_mem (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hcongr : ∀ p ∈ bandRect ∩ ((univ : Set ℝ) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)),
      clampArc a j p = a j p := by
    rintro ⟨t', s⟩ ⟨-, hp2⟩
    exact clampArc_of_abs_le a j t' (abs_le.2 ⟨hp2.2.1.le, hp2.2.2.le⟩)
  rw [← mfderivWithin_inter hN, mfderivWithin_congr hcongr (clampArc_zero a j t),
    mfderivWithin_inter hN]

/-- A germ which is a parametrisation with other parameters is the clamped germ of the
parametrisation with other parameters. -/
theorem IsReparam.clampArc (h : IsReparam I c a c' a') : IsReparam I c a c' (clampArc a') := by
  obtain ⟨σ, τ, ρ, κ, hρ, hκ⟩ := h
  refine ⟨σ, τ, ρ, κ, hρ, fun j => ⟨(hκ j).1, (hκ j).2.1, (hκ j).2.2.1, fun t ht => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (hκ j).2.2.2 t ht
  refine ⟨by rw [clampArc_zero]; exact h1, ?_⟩
  rw [mfderivWithin_clampArc]
  exact h2

/-! ### A germ and its thin bands -/

variable {c₁ : Fin n → ℝ × ℝ → S × ℝ} {a₁ : Fin m → ℝ × ℝ → S × ℝ}

/-- **A germ and the clamped germ of its thin bands** are framings of the same cores in the
same class. -/
theorem IsTangleGerm.framingHomotopic_thinBand_clampArc [IsManifold I ∞ S]
    (hg : IsTangleGerm I X c₁ a₁) {w : ℝ} (hw : 0 < w)
    (h : IsTangleParam I X (thinBand w c₁) (thinBand w a₁)) :
    FramingHomotopic I X c₁ (thinBand w c₁) a₁ (clampArc (thinBand w a₁)) := by
  -- the linear algebra: a positive multiple of the transversal derivative
  have key : ∀ (D : ℝ × ℝ →L[ℝ] E × ℝ), Function.Injective D → ∀ α β : ℝ,
      D (0, w) = α • D (1, 0) + β • D (0, 1) → 0 < β := by
    intro D hD α β e
    have hz : D ((α, β - w) : ℝ × ℝ) = 0 := by
      have h1 : ((α, β - w) : ℝ × ℝ) = α • ((1 : ℝ), (0 : ℝ)) + β • ((0 : ℝ), (1 : ℝ)) -
          ((0 : ℝ), w) := by
        ext <;> simp
      rw [h1, map_sub, map_add, map_smul, map_smul, e, sub_self]
    have h2 : ((α, β - w) : ℝ × ℝ) = 0 := hD (hz.trans (map_zero D).symm)
    have h3 : β - w = 0 := congrArg Prod.snd h2
    linarith
  refine framingHomotopic_of_not_opposite hg h.isTangleGerm_clampArc ?_ ?_ ?_
  · rintro (i | j) s -
    · simp [core, thinBand_apply]
    · simp [core, clampArc_zero, thinBand_apply]
  · intro i s α β e
    have hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c₁ i) univ (s, 0) :=
      ((hg.closed.1 i).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    have h1 := mfderivWithin_comp_hasFDerivAt_apply (g := widthAffine 0 w) (p := (s, 0))
      (q := (s, 0)) (by simp) hf (hasFDerivAt_widthAffine 0 w (s, 0)) (mapsTo_univ _ _)
      uniqueDiffWithinAt_univ (0, 1)
    have h3 : ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ))
        ((0 : ℝ), (1 : ℝ)) = ((0 : ℝ), w) := by simp
    rw [h3, mfderivWithin_univ, mfderivWithin_univ] at h1
    exact key (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (c₁ i) (s, 0)) (hg.closed.2.2.1 i s) α β
      (h1.symm.trans e)
  · intro j t ht α β e
    have hp : ((t, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ _⟩
    have hev : (fun p : ℝ × ℝ => widthAffine 0 w (p.1, bandClamp p.2)) =ᶠ[𝓝 (t, 0)]
        widthAffine 0 w := by
      have hN : (univ : Set ℝ) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2) ∈ 𝓝 ((t, 0) : ℝ × ℝ) :=
        prod_mem_nhds Filter.univ_mem (Ioo_mem_nhds (by norm_num) (by norm_num))
      filter_upwards [hN] with p hp
      rw [bandClamp_of_abs_le (abs_le.2 ⟨hp.2.1.le, hp.2.2.le⟩)]
    have hgd : HasFDerivAt (fun p : ℝ × ℝ => widthAffine 0 w (p.1, bandClamp p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ)) (t, 0) :=
      (hasFDerivAt_widthAffine 0 w (t, 0)).congr_of_eventuallyEq hev
    have hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a₁ j)
        (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) :=
      (hg.contMDiffOn j (t, 0) hp).mdifferentiableWithinAt (by simp)
    have h1 := mfderivWithin_comp_hasFDerivAt_apply (s := Icc (0 : ℝ) 1 ×ˢ univ)
      (s' := Icc (0 : ℝ) 1 ×ˢ univ) (p := (t, 0)) (q := (t, 0)) (by simp [bandClamp_zero]) hf hgd
      (fun p hp => ⟨hp.1, mem_univ _⟩)
      (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) (t, 0) hp) (0, 1)
    have h3 : ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ))
        ((0 : ℝ), (1 : ℝ)) = ((0 : ℝ), w) := by simp
    rw [h3] at h1
    exact key (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a₁ j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0))
      (hg.injective_mfderivWithin j t ht) α β (h1.symm.trans e)

end KRel

namespace Bigon

open KRel

variable {n m n' m' : ℕ}

/-! ### The words of the states of clamped bands and of thin bands -/

/-- The words of the states of the clamped bands. -/
theorem leftWord_clampArc (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (σ : Fin m → Bool → ℤˣ) :
    leftWord (clampArc a) σ = leftWord a σ ∧ rightWord (clampArc a) σ = rightWord a σ := by
  unfold leftWord rightWord
  rw [leftEnds_congr (a := a) fun j b => clampArc_zero a j (endParam b),
    rightEnds_congr (a := a) fun j b => clampArc_zero a j (endParam b)]
  exact ⟨rfl, rfl⟩

/-- The words of the states of the thin bands. -/
theorem leftWord_thinBand (w : ℝ) (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (σ : Fin m → Bool → ℤˣ) :
    leftWord (thinBand w a) σ = leftWord a σ ∧ rightWord (thinBand w a) σ = rightWord a σ := by
  have h : ∀ j b, thinBand w a j (endParam b, 0) = a j (endParam b, 0) := fun j b => by
    rw [thinBand_apply, mul_zero]
  unfold leftWord rightWord
  rw [leftEnds_congr h, rightEnds_congr h]
  exact ⟨rfl, rfl⟩

/-! ### The value of a stated tangle -/

variable {R : Type*} [CommRing R] {w : Rˣ} {b : Bool}
  {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c' : Fin n' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {s t : List ℤˣ} {v : R}

/-- Framings of the same cores in the same class have the same values. -/
theorem IsGermValue.of_framingHomotopic {c₁ : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a₁ : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : FramingHomotopic ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c c₁ a a₁)
    (hv : IsGermValue w b c a s t v) : IsGermValue w b c₁ a₁ s t v := by
  obtain ⟨C, A, hG, rfl, rfl, rfl, rfl, -⟩ := h
  exact hv.of_isTangleGermFamily hG

/-- **The clamped germs of two parametrisations of one tangle have the same values.** -/
theorem IsGermValue.of_bandSystemSet_eq
    (hp : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hp' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    (hset : bandSystemSet c a = bandSystemSet c' a')
    (hv : IsGermValue w b c (clampArc a) s t v) : IsGermValue w b c' (clampArc a') s t v := by
  obtain ⟨C, A, hG, hC0, hA0, hre⟩ := exists_isTangleGermFamily_isReparam hp hp' hset
  have h1 : IsGermValue w b (C 1) (A 1) s t v :=
    IsGermValue.of_isTangleGermFamily hG (by rw [hC0, hA0]; exact hv)
  exact IsGermValue.of_isReparam (hG.isTangleGerm ⟨zero_le_one, le_rfl⟩)
    hp'.isTangleGerm_clampArc hre.clampArc h1

/-- **The value of a stated tangle of the strip**: one element of `R` is the value of the
clamped germ of every parametrisation of the tangle, for the words of its states on the two
edges. -/
theorem exists_forall_isGermValue (w : Rˣ) (b : Bool)
    (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) :
    ∃ v : R, ∀ (n m : ℕ) (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (σ : Fin m → Bool → ℤˣ),
      IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a →
      T.1 = (bandSystemSet c a, bandEnds a σ) →
      IsGermValue w b c (clampArc a) (leftWord a σ) (rightWord a σ) v := by
  obtain ⟨n₀, m₀, c₀, a₀, σ₀, hp₀, hB₀, he₀⟩ := T.2
  obtain ⟨v, hv, -⟩ := existsUnique_isGermValue w b hp₀.isTangleGerm_clampArc
    (leftWord a₀ σ₀) (rightWord a₀ σ₀)
  refine ⟨v, fun n m c a σ hp hT => ?_⟩
  have hset : bandSystemSet c₀ a₀ = bandSystemSet c a := hB₀.symm.trans (congrArg Prod.fst hT)
  have hends : bandEnds a₀ σ₀ = bandEnds a σ := he₀.symm.trans (congrArg Prod.snd hT)
  rw [← leftWord_eq_of_bandEnds_eq hp₀ hp hends, rightWord_eq_of_bandEnds_eq hp₀ hp hends]
  exact hv.of_bandSystemSet_eq hp₀ hp hset

/-! ### The bracket -/

/-- `kb` is a *bracket* of the stated tangles of the strip: it is constant on isotopy classes,
and on the stated tangle of the thin bands of a germ it is the value of the germ for the words
of the states on the two edges. -/
def IsBracket (w : Rˣ) (b : Bool)
    (kb : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) → R) : Prop :=
  (∀ T T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
    T.IsotopicB T' → kb T = kb T') ∧
  ∀ (n m : ℕ) (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (σ : Fin m → Bool → ℤˣ) (w' : ℝ)
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (thinBand w' c) (thinBand w' a)),
    IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a → 0 < w' →
    IsGermValue w b c a (leftWord a σ) (rightWord a σ) (kb (StatedTangle.ofParam h σ))

/-- **There is a bracket**: the value of the germs of a stated tangle of the strip is a function
of the tangle, constant on isotopy classes. -/
theorem exists_isBracket (w : Rˣ) (b : Bool) :
    ∃ kb : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) → R,
      IsBracket w b kb := by
  choose kb hkb using exists_forall_isGermValue (R := R) w b
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨kb, fun T T' hiso => ?_, fun n m c a σ w' h hg hw' => ?_⟩
  · obtain ⟨n, m, c, a, σ, hdef, hpar, h0, h1⟩ := hiso
    have hG := isTangleGermFamily_clampArc hdef hpar
    have hv0 := hkb T n m (c 0) (a 0) σ (hpar 0 hz) h0
    have hv1 := hkb T' n m (c 1) (a 1) σ (hpar 1 ho) h1
    have hv01 := IsGermValue.of_isTangleGermFamily hG hv0
    have hwords := leftWord_eq_of_isTangleGermFamily hG σ
    rw [(leftWord_clampArc (a 0) σ).1, (leftWord_clampArc (a 1) σ).1,
      (leftWord_clampArc (a 0) σ).2, (leftWord_clampArc (a 1) σ).2] at hwords
    rw [hwords.1, hwords.2] at hv01
    exact (existsUnique_isGermValue w b (hpar 1 ho).isTangleGerm_clampArc _ _).unique hv01 hv1
  · have hv := hkb (StatedTangle.ofParam h σ) n m (thinBand w' c) (thinBand w' a) σ h rfl
    rw [(leftWord_thinBand w' a σ).1, (leftWord_thinBand w' a σ).2] at hv
    exact hv.of_framingHomotopic (hg.framingHomotopic_thinBand_clampArc hw' h).symm

end Bigon

end Skein
