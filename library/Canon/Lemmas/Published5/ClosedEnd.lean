/-
Framed functions on bordisms with an empty end.
-/
import Canon.Lemmas.Bordism.Higher.GaussStructure
import Canon.Lemmas.Published5.ExtremalPoint

/-!
# Bordisms with an empty end

A nonempty bordism from or to the empty manifold is not the identity of a morphism of lower
dimension: every framed function on it has a minimum or a maximum.

## Main results

* `Published5.BordFramedFunction.nonneg_of_isTypical`: a bordism from the empty manifold has only
  `c`-typical functions with `c ≥ 0`.
* `Published5.BordFramedFunction.le_of_isTypical`: an `m`-dimensional bordism to the empty manifold
  has only `c`-typical functions with `c ≥ m`.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published5

open HigherBord HigherTangle

variable {r m l : ℕ} {k : Fin (0 + 1) → ℕ} {σ : PBordSimplex r m (0 + 1) k l} {s : ExtSimplex l}
  {t₀ t₁ : ℝ}

/-- The part of a bordism between two levels is compact. -/
theorem isCompact_setOf_height_mem (h₀ : (σ.I 0).a 0 s < t₀)
    (h₁ : t₁ < (σ.I 0).b (Fin.last (k 0)) s) :
    IsCompact {b : fibre σ.M s | height b.1 ∈ Icc t₀ t₁} := by
  have h2 : IsCompact ((fun t : ℝ => ((fun _ => t, s) : (Fin (0 + 1) → ℝ) × ExtSimplex l)) ''
      Icc t₀ t₁) := isCompact_Icc.image (by fun_prop)
  have h3 := σ.proper _ (by
    rintro _ ⟨t, ht, rfl⟩ i
    obtain rfl : i = 0 := Fin.eq_zero i
    exact ⟨h₀.trans_le ht.1, ht.2.trans_lt h₁⟩) h2
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  convert h3.image (f := fun x : Total r (0 + 1) l => euclid r (0 + 1) (x.1, x.2.1))
    ((euclid r (0 + 1)).continuous.comp (by fun_prop)) using 1
  ext v
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨_, ⟨b.2, _, hb, Prod.ext (funext fun i => ?_) rfl⟩, ?_⟩
    · obtain rfl : i = 0 := Fin.eq_zero i
      rfl
    · ext i
      rcases i with i | i <;> rfl
  · rintro ⟨x, ⟨hx, t, ht, hx'⟩, rfl⟩
    have h4 : x.2.2 = s := (congrArg Prod.snd hx').symm
    have h5 : t = x.2.1 0 := congrFun (congrArg Prod.fst hx') 0
    subst h4 h5
    exact ⟨⟨euclid r (0 + 1) (x.1, x.2.1), hx⟩, ht, rfl⟩

/-- The part strictly between two levels is open. -/
theorem setOf_height_mem_mem_nhds {p : fibre σ.M s} (hp : height p.1 ∈ Ioo t₀ t₁) :
    {b : fibre σ.M s | height b.1 ∈ Ioo t₀ t₁} ∈ 𝓝 p :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Fin.last 0) : Fin r ⊕ Fin (0 + 1))).continuous.comp
    continuous_subtype_val).continuousAt (x := p)).preimage_mem_nhds (Ioo_mem_nhds hp.1 hp.2)

namespace BordFramedFunction

variable {F : BordFramedFunction σ s} {c : ℤ} (hF : F.IsTypical c) (h₀ : (σ.I 0).a 0 s < t₀)
  (h₁ : t₁ < (σ.I 0).b (Fin.last (k 0)) s) {b : fibre σ.M s} (hb : height b.1 ∈ Ioo t₀ t₁)

include hF h₀ h₁ hb

/-- If the slice of the bordism at the level `t₀` is empty and the part above it is not, then every
framed function has a minimum, which has the index `0`. -/
theorem nonneg_of_isTypical (h : ∀ b : fibre σ.M s, height b.1 ≠ t₀)
    (ht : t₁ = upperEnd σ s 0) : 0 ≤ c := by
  obtain ⟨p, hp, hp'⟩ := (isCompact_setOf_height_mem h₀ h₁).exists_isMinOn
    ⟨b, hb.1.le, hb.2.le⟩ F.continuous.continuousOn
  have h1 : height p.1 < t₁ := (F.lt_iff_lt p t₁ (.inr ht)).1.1
    ((hp' ⟨hb.1.le, hb.2.le⟩).trans_lt ((F.lt_iff_lt b t₁ (.inr ht)).1.2 hb.2))
  refine F.toFramedFunctionOn.nonneg_of_isLocalMin hF (b := p) ?_
  filter_upwards [setOf_height_mem_mem_nhds ⟨hp.1.lt_of_ne (h p).symm, h1⟩] with u hu
  exact hp' ⟨hu.1.le, hu.2.le⟩

/-- If the slice of the bordism at the level `t₁` is empty and the part below it is not, then every
framed function has a maximum, which has the index `m`. -/
theorem le_of_isTypical (h : ∀ b : fibre σ.M s, height b.1 ≠ t₁)
    (ht : t₀ = lowerEnd σ s 0) : (m : ℤ) ≤ c := by
  obtain ⟨p, hp, hp'⟩ := (isCompact_setOf_height_mem h₀ h₁).exists_isMaxOn
    ⟨b, hb.1.le, hb.2.le⟩ F.continuous.continuousOn
  have h1 : t₀ < height p.1 := (F.lt_iff_lt p t₀ (.inl ht)).2.1
    (((F.lt_iff_lt b t₀ (.inl ht)).2.2 hb.1).trans_le (hp' ⟨hb.1.le, hb.2.le⟩))
  refine F.toFramedFunctionOn.le_of_isLocalMax hF (b := p) ?_
  filter_upwards [setOf_height_mem_mem_nhds ⟨h1, hp.2.lt_of_ne (h p)⟩] with u hu
  exact hp' ⟨hu.1.le, hu.2.le⟩

end BordFramedFunction

end Published5
