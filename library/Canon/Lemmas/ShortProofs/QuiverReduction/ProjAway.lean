/-
The projective spectrum of a graded ring in which an element of degree zero is inverted.
-/
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-!
# `Proj` of a graded ring with an element of degree zero inverted

If a map of graded rings `𝒜 → ℬ` inverts an element `δ` of degree zero and nothing else, then
`Proj ℬ → Proj 𝒜` is an affine open immersion onto the open set where `δ` does not vanish.

* `ShortProofs.QuiverReduction.InvertsZero f δ`: the hypothesis.
* `ShortProofs.QuiverReduction.InvertsZero.isOpenImmersion`,
  `ShortProofs.QuiverReduction.InvertsZero.isAffineHom`,
  `ShortProofs.QuiverReduction.InvertsZero.opensRange`: the conclusions.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory HomogeneousLocalization HomogeneousIdeal Graded

namespace ShortProofs.QuiverReduction

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ}
  [GradedRing 𝒜] [GradedRing ℬ] {f : 𝒜 →+*ᵍ ℬ} {δ : A}

/-- A map of graded rings **inverts `δ`**, an element of degree zero, and nothing else. -/
structure InvertsZero (f : 𝒜 →+*ᵍ ℬ) (δ : A) : Prop where
  /-- `δ` has degree zero. -/
  mem : δ ∈ 𝒜 0
  /-- Its image has an inverse of degree zero. -/
  unit : ∃ u ∈ ℬ 0, f δ * u = 1
  /-- Every homogeneous element is a fraction. -/
  surj : ∀ m, ∀ b ∈ ℬ m, ∃ n : ℕ, ∃ a ∈ 𝒜 m, f δ ^ n * b = f a
  /-- What goes to zero is killed by a power. -/
  ker : ∀ m, ∀ a ∈ 𝒜 m, f a = 0 → ∃ n : ℕ, δ ^ n * a = 0

namespace InvertsZero

variable (h : InvertsZero f δ)

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
include h in
/-- The image of `δ` is a unit. -/
theorem isUnit : IsUnit (f δ) :=
  let ⟨_, _, hu⟩ := h.unit
  IsUnit.of_mul_eq_one _ hu

include h in
/-- The elements of positive degree generate those of positive degree. -/
theorem irrelevant_le : ℬ₊ ≤ 𝒜₊.map f := by
  refine toIdeal_le_toIdeal_iff.mp ((toIdeal_irrelevant_le _).mpr fun m hm b hb => ?_)
  obtain ⟨n, a, ha, e⟩ := h.surj m b hb
  have h1 : f δ ^ n * b ∈ (𝒜₊.map f).toIdeal := by
    rw [e]
    exact Ideal.mem_map_of_mem f ((toIdeal_irrelevant_le _).mp le_rfl m hm ha)
  exact (Ideal.unit_mul_mem_iff_mem _ (h.isUnit.pow n)).mp h1

/-- `δ` as a fraction in the chart of `s`. -/
abbrev fraction {m : ℕ} {s : A} (hs : s ∈ 𝒜 m) : Away 𝒜 s :=
  Away.mk 𝒜 hs 0 δ (by rw [zero_smul]; exact h.mem)

/-- On the chart of `s` the map inverts the fraction `δ`. -/
theorem isLocalization_away {m : ℕ} {s : A} (hs : s ∈ 𝒜 m) :
    letI := (Away.map f s).toAlgebra
    IsLocalization.Away (h.fraction hs) (Away ℬ (f s)) := by
  let := (Away.map f s).toAlgebra
  constructor; constructor
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    obtain ⟨u, hu, e⟩ := h.unit
    refine IsUnit.pow n (IsUnit.of_mul_eq_one
      (Away.mk ℬ (map_mem f hs) 0 u (by rw [zero_smul]; exact hu)) ?_)
    rw [RingHom.algebraMap_toAlgebra, Away.map_mk]
    ext
    simp only [val_mul, val_one, Away.val_mk, Localization.mk_mul, e]
    rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  · intro z
    obtain ⟨k, b, hb, rfl⟩ := Away.mk_surjective ℬ (map_mem f hs) z
    obtain ⟨n, a, ha, e⟩ := h.surj _ b hb
    refine ⟨⟨Away.mk 𝒜 hs k a ha, ⟨_, n, rfl⟩⟩, ?_⟩
    simp only [RingHom.algebraMap_toAlgebra, map_pow, Away.map_mk]
    ext
    simp only [val_mul, val_pow, Away.val_mk, Localization.mk_pow, Localization.mk_mul, ← e]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp; ring⟩
  · intro a b e
    obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hs a
    obtain ⟨l, b, hb, rfl⟩ := Away.mk_surjective 𝒜 hs b
    replace e := congrArg val e
    simp only [RingHom.algebraMap_toAlgebra, Away.map_mk, Away.val_mk,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists] at e
    obtain ⟨⟨_, j, rfl⟩, hc⟩ := e
    have hmem : s ^ j * (s ^ l * a - s ^ k * b) ∈ 𝒜 (j • m + (k + l) • m) := by
      refine SetLike.mul_mem_graded (SetLike.pow_mem_graded j hs) (sub_mem ?_ ?_)
      · rw [add_comm k l, add_smul]
        exact SetLike.mul_mem_graded (SetLike.pow_mem_graded l hs) ha
      · rw [add_smul]
        exact SetLike.mul_mem_graded (SetLike.pow_mem_graded k hs) hb
    obtain ⟨n, hn⟩ := h.ker _ _ hmem (by
      simp only [map_mul, map_sub, map_pow]
      rw [mul_sub, sub_eq_zero]
      exact hc)
    refine ⟨⟨_, n, rfl⟩, ?_⟩
    ext
    simp only [val_mul, val_pow, Away.val_mk, Localization.mk_pow,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists, Localization.mk_mul]
    refine ⟨⟨_, j, rfl⟩, ?_⟩
    simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, pow_zero, one_pow, one_mul]
    linear_combination hn

include h in
/-- On the chart of `s` the map is an open immersion. -/
theorem isOpenImmersion_spec {m : ℕ} {s : A} (hs : s ∈ 𝒜 m) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (Away.map f s : Away 𝒜 s →+* Away ℬ (f s)))) := by
  let := (Away.map f s).toAlgebra
  have := h.isLocalization_away hs
  exact IsOpenImmersion.of_isLocalization (h.fraction hs)

/-- The morphism `Proj ℬ ⟶ Proj 𝒜`. -/
abbrev proj : Proj ℬ ⟶ Proj 𝒜 := Proj.map f h.irrelevant_le

/-- It is injective. -/
theorem proj_injective : Function.Injective h.proj := by
  have key : ∀ p q : Proj ℬ, h.proj p = h.proj q →
      p.asHomogeneousIdeal ≤ q.asHomogeneousIdeal := by
    intro p q e b hb
    have hm : ∀ m, ∀ b ∈ ℬ m, b ∈ p.asHomogeneousIdeal → b ∈ q.asHomogeneousIdeal := by
      intro m b hb hbp
      obtain ⟨n, a, -, ea⟩ := h.surj m b hb
      have h1 : f a ∈ p.asHomogeneousIdeal.toIdeal := ea ▸ Ideal.mul_mem_left _ _ hbp
      have h2 : a ∈ (h.proj p).asHomogeneousIdeal := h1
      rw [e] at h2
      have h3 : f a ∈ q.asHomogeneousIdeal.toIdeal := h2
      rw [← ea] at h3
      exact (Ideal.unit_mul_mem_iff_mem _ (h.isUnit.pow n)).mp h3
    classical
    rw [← DirectSum.sum_support_decompose ℬ b]
    exact sum_mem fun i _ => hm i _ (SetLike.coe_mem _) (p.asHomogeneousIdeal.2 i hb)
  exact fun p q e => ProjectiveSpectrum.ext (le_antisymm (key p q e) (key q p e.symm))

/-- It is an open immersion on the chart of `s`. -/
theorem isOpenImmersion_chart {m : ℕ} {s : A} (hs : s ∈ 𝒜 m) (hm : 0 < m) :
    IsOpenImmersion (Proj.awayι ℬ (f s) (map_mem f hs) hm ≫ h.proj) := by
  have := h.isOpenImmersion_spec hs
  rw [Proj.awayι_comp_map f h.irrelevant_le hm _ hs]
  infer_instance

/-- **It is an open immersion.** -/
theorem isOpenImmersion : IsOpenImmersion h.proj :=
  IsOpenImmersion.of_openCover_source _ (Proj.mapAffineOpenCover f h.irrelevant_le).openCover
    h.proj_injective fun (s : (i : ℕ+) × 𝒜 i) => h.isOpenImmersion_chart s.2.2 s.1.2

/-- **It is affine.** -/
theorem isAffineHom : IsAffineHom h.proj := by
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun x => ?_
  obtain ⟨s, y, rfl⟩ := (Proj.affineOpenCover 𝒜).openCover.exists_eq x
  refine ⟨Proj.basicOpen 𝒜 s.2, ?_, Proj.isAffineOpen_basicOpen 𝒜 _ s.2.2 s.1.2,
    Proj.isAffineOpen_basicOpen ℬ _ (map_mem f s.2.2) s.1.2⟩
  rw [← Proj.opensRange_awayι 𝒜 _ s.2.2 s.1.2]
  exact ⟨y, rfl⟩

/-- Its range in the chart of `s`. -/
theorem mem_range_proj {m : ℕ} {s : A} (hs : s ∈ 𝒜 m) (hm : 0 < m)
    (y : PrimeSpectrum (Away 𝒜 s)) (hy : Proj.awayι 𝒜 s hs hm y ∈ Proj.basicOpen 𝒜 δ) :
    Proj.awayι 𝒜 s hs hm y ∈ Set.range h.proj := by
  have hg : δ * s ∈ 𝒜 m := by
    simpa using SetLike.mul_mem_graded h.mem hs
  have h1 : y ∈ Proj.awayι 𝒜 s hs hm ⁻¹ᵁ Proj.basicOpen 𝒜 (δ * s) := by
    rw [Proj.basicOpen_mul]
    refine ⟨hy, ?_⟩
    rw [← Proj.opensRange_awayι 𝒜 _ hs hm]
    exact ⟨y, rfl⟩
  rw [Proj.awayι_preimage_basicOpen 𝒜 hs hm hg hm] at h1
  have h2 : y ∈ (PrimeSpectrum.basicOpen (h.fraction hs) : Set (PrimeSpectrum (Away 𝒜 s))) := by
    intro hmem
    refine h1 ?_
    have e : Away.isLocalizationElem hs hg = h.fraction hs ^ m := by
      ext
      simp only [val_pow, Away.val_mk, Localization.mk_pow]
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp; ring⟩
    exact e ▸ Ideal.pow_mem_of_mem _ hmem m hm
  let := (Away.map f s).toAlgebra
  have := h.isLocalization_away hs
  rw [← PrimeSpectrum.localization_away_comap_range (Away ℬ (f s))] at h2
  obtain ⟨z, rfl⟩ := h2
  exact ⟨Proj.awayι ℬ (f s) (map_mem f hs) hm z,
    congrArg (fun g => g z) (Proj.awayι_comp_map f h.irrelevant_le hm _ hs)⟩

/-- **Its range is the open set where `δ` does not vanish.** -/
theorem range_proj : Set.range h.proj = Proj.basicOpen 𝒜 δ := by
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨p, rfl⟩
    exact fun hp => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hp h.isUnit)
  · obtain ⟨(s : (i : ℕ+) × 𝒜 i), y, rfl⟩ := (Proj.affineOpenCover 𝒜).openCover.exists_eq x
    exact h.mem_range_proj s.2.2 s.1.2 y hx

end InvertsZero

end ShortProofs.QuiverReduction

end
