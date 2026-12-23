/-
A system of discs of the core of another and that one as one system.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscAppend

/-!
# Two systems of discs as one

A system of discs of the core of another, pushed off the ends of the other and narrowed, makes with
it one system; its core is the core of the second and has the same colours.

## Main results

* `LowDimensionalTopology.DiscSystem.exists_append`.
-/

open Set Metric Topology Function
open Canon (manifoldBoundary IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology

open CylinderPush (Disc)

namespace DiscSystem

variable {X : Type} [TopologicalSpace X] (D : DiscSystem X)

/-- An increasing change of levels carries the bands of height one onto those of its value. -/
theorem image_reparam {h : ℝ → ℝ} (hh : IsOpenEmbedding h) (hm : StrictMono h) {δ : ℝ}
    (h1 : h 1 = δ) (h2 : h (-1) = -δ) :
    (D.reparam h hh).band '' {p | |p.2.2| < 1} = D.band '' {p | |p.2.2| < δ} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ((abs_lt_iff_of_strictMono hm h1 h2 _).1.2 hp :), rfl⟩
  · rintro ⟨⟨i, z, t⟩, ht, rfl⟩
    obtain ⟨s, -, rfl⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      hh.continuous.continuousOn (show t ∈ Icc (h (-1)) (h 1) by
        rw [h1, h2]
        exact abs_le.1 (le_of_lt ht))
    exact ⟨(i, z, s), (abs_lt_iff_of_strictMono hm h1 h2 _).1.1 ht, rfl⟩

/-- **A system of the core of a system and that system make one system**, with the core of the
first and its colours. -/
theorem exists_append [CompactSpace X] (hX : IsTopologicalManifoldWithBoundary 3 X)
    (E : DiscSystem D.core) :
    ∃ (F : DiscSystem X) (h : E.core ≃ₜ F.core),
      ∀ (ι : Type) (_ : Finite ι) (col : ι → Set X), IsBoundaryColouring col →
        ∀ j x, h x ∈ F.coreColour col j ↔ x ∈ E.coreColour (D.coreColour col) j := by
  classical
  have := hX.t2Space
  obtain ⟨δ, hδ0, hδ1, φ, hφcol, hφK⟩ := D.exists_pushed_off_ends hX E
  obtain ⟨g, hgfix, hgm, hg1, hg2⟩ := exists_levelShrink hδ0 hδ1
  obtain ⟨Ψ, hΨ, hΨoff⟩ := E.exists_homeomorph_levels g hgfix
  let K : Set X := D.band '' {p | |p.2.2| ≤ 3 / 2}
  have hKc : IsCompact K := by
    have h : {p : Fin D.num × Disc × ℝ | |p.2.2| ≤ 3 / 2} = {p | p.2.2 ∈ Icc (-(3 / 2)) (3 / 2)} :=
      by ext p; exact abs_le (a := p.2.2) (b := 3 / 2)
    simp only [K, h]
    exact D.isCompact_band_image isCompact_Icc
  -- the pushed and scaled band
  let b : Fin E.num × Disc × ℝ → X := fun q => (φ (E.band (q.1, q.2.1, δ * q.2.2)) : X)
  have hbc : Continuous b := continuous_subtype_val.comp
    (φ.continuous.comp (E.isOpenEmbedding.continuous.comp (by fun_prop)))
  have hbK : ∀ q, |q.2.2| ≤ 1 → b q ∉ K := fun q hq => hφK _ (by
    show |δ * q.2.2| ≤ δ
    rw [abs_mul, abs_of_pos hδ0]
    exact mul_le_of_le_one_right hδ0.le hq)
  obtain ⟨r, hr1, hrK⟩ : ∃ r > 1, ∀ q, |q.2.2| < r → b q ∉ K := by
    have hs : IsCompact ({q : Fin E.num × Disc × ℝ | |q.2.2| ≤ 2} ∩ b ⁻¹' K) := by
      refine IsCompact.inter_right ?_ (hKc.isClosed.preimage hbc)
      have h : {q : Fin E.num × Disc × ℝ | |q.2.2| ≤ 2} = univ ×ˢ (univ ×ˢ Icc (-2) 2) := by
        ext q; simp [abs_le]
      exact h ▸ isCompact_univ.prod (isCompact_univ.prod isCompact_Icc)
    obtain ⟨a, ha, haK⟩ := hs.exists_forall_le' (f := fun q => |q.2.2|) (a := 1)
      (by fun_prop) fun q hq => lt_of_not_ge fun h => hbK q h hq.2
    refine ⟨min a 2, lt_min ha one_lt_two, fun q hq hK => ?_⟩
    exact (hq.trans_le (min_le_left _ _)).not_ge
      (haK q ⟨(hq.trans_le (min_le_right _ _)).le, hK⟩)
  obtain ⟨hD, hDo, hDm, hDr, hD1, hD2, hD0⟩ := exists_levelRange (r := 3 / 2) (by norm_num)
  obtain ⟨hE, hEo, hEm, hEr, hE1, hE2, hE0⟩ := exists_levelRange hr1
  have hsc : IsOpenEmbedding fun t : ℝ => δ * t := (Homeomorph.mulLeft₀ δ hδ0.ne').isOpenEmbedding
  let E₃ : DiscSystem D.core := ((E.reparam _ hsc).map φ).reparam hE hEo
  let D₃ : DiscSystem X := D.reparam hD hDo
  have hE₃K : ∀ q, ((E₃.band q : D.core) : X) ∉ K := fun q => hrK (q.1, q.2.1, hE q.2.2) (hEr _)
  have hD₃K : ∀ p, D₃.band p ∈ K := fun p => ⟨_, (hDr _).le, rfl⟩
  have hle : ∀ t : ℝ, |t| ≤ 1 → |t| ≤ 3 / 2 := fun t ht => ht.trans (by norm_num)
  have hsubK : ∀ x, x ∉ K → x ∈ D.core := fun x hx ⟨p, hp, e⟩ =>
    hx ⟨p, hle _ (le_of_lt hp), e⟩
  have hendK : ∀ x, x ∈ D.ends → x ∈ K := fun x ⟨p, hp, e⟩ => ⟨p, hle _ (le_of_eq hp), e⟩
  -- the joint system
  have hEopen : IsOpenEmbedding fun q => ((E₃.band q : D.core) : X) := by
    refine ⟨IsEmbedding.subtypeVal.comp E₃.isOpenEmbedding.isEmbedding, ?_⟩
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 E₃.isOpenEmbedding.isOpen_range
    have : range (fun q => ((E₃.band q : D.core) : X)) = O ∩ Kᶜ := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨(Set.ext_iff.1 hOe _).2 ⟨q, rfl⟩, hE₃K q⟩
      · rintro ⟨hxO, hxK⟩
        obtain ⟨q, hq⟩ := (Set.ext_iff.1 hOe ⟨x, hsubK x hxK⟩).1 hxO
        exact ⟨q, congrArg Subtype.val hq⟩
    rw [this]
    exact hO.inter hKc.isClosed.isOpen_compl
  let σ : Fin (D₃.num + E₃.num) × Disc × ℝ ≃ₜ
      (Fin D₃.num × Disc × ℝ) ⊕ (Fin E₃.num × Disc × ℝ) :=
    (finSumFinEquiv.toHomeomorphOfDiscrete.symm.prodCongr (Homeomorph.refl _)).trans
      Homeomorph.sumProdDistrib
  let bF : (Fin D₃.num × Disc × ℝ) ⊕ (Fin E₃.num × Disc × ℝ) → X :=
    Sum.elim D₃.band fun q => ((E₃.band q : D.core) : X)
  have hbF : IsOpenEmbedding bF := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_sum_dom.2 ⟨D₃.isOpenEmbedding.continuous, hEopen.continuous⟩) ?_
      (isOpenMap_sum.2 ⟨D₃.isOpenEmbedding.isOpenMap, hEopen.isOpenMap⟩)
    exact D₃.isOpenEmbedding.injective.sumElim hEopen.injective fun p q e =>
      hE₃K q (e ▸ hD₃K p)
  let F : DiscSystem X :=
    { num := D₃.num + E₃.num
      band := bF ∘ σ
      isOpenEmbedding := hbF.comp σ.isOpenEmbedding
      band_mem_boundary := fun p => by
        obtain ⟨(⟨i, z, t⟩ | ⟨i, z, t⟩), rfl⟩ := σ.symm.surjective p
        · rw [comp_apply, σ.apply_symm_apply]
          exact D₃.band_mem_boundary _
        · rw [comp_apply, σ.apply_symm_apply]
          refine Iff.trans ?_ (E₃.band_mem_boundary (i, z, t))
          rw [D.mem_manifoldBoundary_core_iff hX]
          exact (or_iff_left fun h => hE₃K (i, z, t) (hendK _ h)).symm }
  -- the band of either part
  have hFband : ∀ s, F.band (σ.symm s) = bF s := fun s => congrArg bF (σ.apply_symm_apply s)
  have hFlevel : ∀ s, (σ.symm s).2.2 = Sum.elim (fun p => p.2.2) (fun q => q.2.2) s := by
    rintro (p | q) <;> rfl
  have hFbase : ∀ s, F.base (σ.symm s).1 = Sum.elim (fun p => D₃.base p.1)
      (fun q => ((E₃.base q.1 : D.core) : X)) s := by
    rintro (⟨i, z, t⟩ | ⟨i, z, t⟩)
    · exact hFband (Sum.inl (i, rimPoint, 0))
    · exact hFband (Sum.inr (i, rimPoint, 0))
  let Φ : D.core ≃ₜ D.core := Ψ.trans φ
  have hΦcol : ∀ (ι : Type) (_ : Finite ι) (col : ι → Set X), IsBoundaryColouring col →
      ∀ j x, Φ x ∈ D.coreColour col j ↔ x ∈ D.coreColour col j := fun ι hι col hc j x =>
    (hφcol ι hι col hc j _).trans
      (E.mem_iff_of_levels (D.isBoundaryColouring_coreColour hX hc) hΨ hΨoff j x)
  -- the core of the pushed system
  have hcore : Φ '' E.core = E₃.core := by
    have h1 : Ψ '' E.core = (E.band '' {p | |p.2.2| < δ})ᶜ := by
      show Ψ '' (E.band '' {p | |p.2.2| < 1})ᶜ = _
      rw [image_compl_eq Ψ.bijective, ← image_comp,
        ← E.image_reparam g.isOpenEmbedding hgm hg1 hg2]
      exact congrArg compl (image_congr fun p _ => hΨ p)
    show _ = (E₃.band '' {p | |p.2.2| < 1})ᶜ
    rw [show (Φ : D.core → D.core) = φ ∘ Ψ from rfl, image_comp, h1, image_compl_eq φ.bijective,
      DiscSystem.image_reparam _ hEo hEm hE1 hE2,
      ← E.image_reparam hsc (fun x y h => mul_lt_mul_of_pos_left h hδ0) (mul_one δ)
        (mul_neg_one δ), ← image_comp]
    rfl
  have hFcore : Subtype.val '' E₃.core = F.core := by
    have hD₃ : D₃.band '' {p | |p.2.2| < 1} = D.band '' {p | |p.2.2| < 1} :=
      D.image_reparam hDo hDm hD1 hD2
    ext x
    simp only [core, mem_compl_iff, mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩ ⟨p, hp, e⟩
      obtain ⟨s, rfl⟩ := σ.symm.surjective p
      rw [hFband] at e
      rw [mem_ofPred_eq, hFlevel] at hp
      rcases s with s | s
      · exact y.2 (hD₃.le ⟨s, hp, e⟩)
      · exact hy ⟨s, hp, Subtype.ext e⟩
    · intro hx
      have hxD : x ∈ D.core := fun h => by
        obtain ⟨p, hp, e⟩ := hD₃.ge h
        exact hx ⟨σ.symm (Sum.inl p), by rw [mem_ofPred_eq, hFlevel]; exact hp,
          (hFband _).trans e⟩
      refine ⟨⟨x, hxD⟩, ?_, rfl⟩
      rintro ⟨q, hq, e⟩
      exact hx ⟨σ.symm (Sum.inr q), by rw [mem_ofPred_eq, hFlevel]; exact hq,
        (hFband _).trans (congrArg Subtype.val e)⟩
  let h : E.core ≃ₜ F.core := ((Φ.image E.core).trans (Homeomorph.setCongr hcore)).trans
    ((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr hFcore))
  refine ⟨F, h, fun ι hι col hc j x => ?_⟩
  have hval : (h x : X) = (Φ x.1 : X) := rfl
  have hend : ∀ q : Fin E.num × Disc × ℝ, |q.2.2| = 1 → Φ (E.band q) = E₃.band q := fun q hq => by
    show φ (Ψ (E.band q)) = φ (E.band (q.1, q.2.1, δ * hE q.2.2))
    rw [hΨ]
    rcases (abs_eq zero_le_one).1 hq with h | h <;> rw [h]
    · rw [hg1, hE1, mul_one]
    · rw [hg2, hE2, mul_neg_one]
  have hbase : ∀ i, E₃.base i ∈ D.coreColour col j ↔ E.base i ∈ D.coreColour col j := fun i => by
    have : E₃.base i = φ (E.base i) := by
      show φ (E.band (i, rimPoint, δ * hE 0)) = _
      rw [hE0, mul_zero]
      rfl
    rw [this]
    exact hφcol ι hι col hc j _
  have hout : ∀ q, (E₃.band q ∈ D.coreColour col j ↔ ((E₃.band q : D.core) : X) ∈ col j) :=
    fun q => or_iff_left fun ⟨p, hp, _, e⟩ => hE₃K q (e ▸ hendK _ ⟨p, hp, rfl⟩)
  have hDend : ∀ p : Fin D.num × Disc × ℝ, |p.2.2| = 1 → D₃.band p = D.band p := fun p hp => by
    show D.band (p.1, p.2.1, hD p.2.2) = _
    rcases (abs_eq zero_le_one).1 hp with h | h <;> rw [h]
    · rw [hD1, ← h]
    · rw [hD2, ← h]
  have hDbase : ∀ i, D₃.base i = D.base i := fun i => by
    show D.band (i, rimPoint, hD 0) = _
    rw [hD0]
    rfl
  constructor
  · rintro (hx | ⟨p, hp, hb, e⟩)
    · exact Or.inl ((hΦcol ι hι col hc j x.1).1 (Or.inl (hval ▸ hx)))
    obtain ⟨s, rfl⟩ := σ.symm.surjective p
    rw [hFbase] at hb
    rw [hFlevel] at hp
    rw [hFband, hval] at e
    rcases s with p | q
    · refine Or.inl ((hΦcol ι hι col hc j x.1).1 (Or.inr ⟨p, hp, ?_, ?_⟩))
      · exact hDbase p.1 ▸ hb
      · exact (hDend p hp).symm.trans e
    · refine Or.inr ⟨q, hp, (hbase _).1 ((hout _).2 hb), Φ.injective ?_⟩
      rw [hend q hp]
      exact Subtype.ext e
  · rintro (hx | ⟨q, hp, hb, e⟩)
    · rcases (hΦcol ι hι col hc j x.1).2 hx with hx | ⟨p, hp, hb, e⟩
      · exact Or.inl (hval ▸ hx)
      · refine Or.inr ⟨σ.symm (Sum.inl p), (hFlevel _).symm ▸ hp, ?_, ?_⟩
        · rw [hFbase]
          show D₃.base p.1 ∈ col j
          rw [hDbase p.1]
          exact hb
        · rw [hFband, hval, ← e]
          exact hDend p hp
    · refine Or.inr ⟨σ.symm (Sum.inr q), (hFlevel _).symm ▸ hp, ?_, ?_⟩
      · rw [hFbase]
        exact (hout _).1 ((hbase _).2 hb)
      · rw [hFband, hval, ← e, hend q hp]
        rfl

end DiscSystem

end LowDimensionalTopology

end
