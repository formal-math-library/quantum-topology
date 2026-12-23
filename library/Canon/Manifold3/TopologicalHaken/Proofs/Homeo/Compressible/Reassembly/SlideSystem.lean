/-
A system of discs with all bands but one pulled back by a homeomorphism of the core of that one.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscMerge
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.SingleBand

/-!
# Pulling back the other bands

A homeomorphism of the core of one band pulls back the other bands to a system of discs with a
homeomorphic core, if the pulled back bands of height two avoid the ends of that band.

## Main results

* `LowDimensionalTopology.DiscSystem.exists_pullbackSystem`.
-/

open Set Metric Topology Function
open Canon (manifoldBoundary IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology

open CylinderPush (Disc)

namespace DiscSystem

variable {X : Type} [TopologicalSpace X] (D : DiscSystem X)

/-- What is off a closed band is in the core of that band. -/
theorem mem_single_core_of_notMem {i : Fin D.num} {x : X}
    (hx : x ∉ D.band '' {p | p.1 ∈ ({i} : Set (Fin D.num)) ∧ |p.2.2| ≤ 1}) :
    x ∈ (D.single i).core := fun ⟨p, hp, e⟩ =>
  hx ⟨(i, p.2), ⟨rfl, (show |p.2.2| < 1 from hp).le⟩, e⟩

/-- **The other bands pulled back by a homeomorphism of the core of one band.** -/
theorem exists_pullbackSystem [CompactSpace X] (hX : IsTopologicalManifoldWithBoundary 3 X)
    (i₀ : Fin D.num) (ψ : (D.single i₀).core ≃ₜ (D.single i₀).core)
    (hoff : ∀ (k : Fin D.num) (hk : k ≠ i₀) (z : Disc) (t : ℝ), |t| ≤ 2 →
      (ψ.symm ⟨D.band (k, z, t), D.band_mem_single_core hk z t⟩ : X) ∉ (D.single i₀).ends) :
    ∃ (E : DiscSystem X) (π : Fin E.num ≃ Fin D.num) (χ : E.core ≃ₜ D.core),
      (∀ x : E.core, ∃ h : (x : X) ∈ (D.single i₀).core, (χ x : X) = ψ ⟨x, h⟩) ∧
      (∀ i (z : Disc) (t : ℝ), |t| = 1 → π i = i₀ → E.band (i, z, t) = D.band (π i, z, t)) ∧
      (∀ i (z : Disc) (t : ℝ) (x : E.core), |t| = 1 → π i ≠ i₀ → (x : X) = E.band (i, z, t) →
        (χ x : X) = D.band (π i, z, t)) ∧
      ∀ (ι : Type) (col : ι → Set X) (j : ι) (x : E.core) (h : (x : X) ∈ (D.single i₀).core),
        ⟨x, h⟩ ∈ (D.single i₀).coreColour col j → x ∈ E.coreColour col j := by
  classical
  have := hX.t2Space
  have : CompactSpace (D.single i₀).core :=
    isCompact_iff_compactSpace.1 (D.single i₀).isClosed_core.isCompact
  set C₁ : Set X := D.band '' {p | p.1 ∈ ({i₀} : Set (Fin D.num)) ∧ |p.2.2| ≤ 1} with hC₁
  have hC₁c : IsClosed C₁ := D.isClosed_band_image _ _
  -- what the other bands are pulled back to
  let K : Set X := (fun y => (ψ.symm y : X)) '' (Subtype.val ⁻¹'
    (D.band '' {p | p.1 ∈ ({i₀} : Set (Fin D.num))ᶜ ∧ |p.2.2| ≤ 2}))
  have hKc : IsCompact K := ((D.isClosed_band_image _ _).preimage
    continuous_subtype_val).isCompact.image (continuous_subtype_val.comp ψ.symm.continuous)
  have hKC : ∀ x ∈ K, x ∉ C₁ := by
    rintro _ ⟨y, ⟨⟨k, z, t⟩, ⟨hk, ht⟩, e⟩, rfl⟩ ⟨⟨m, w, s⟩, ⟨hm, hs⟩, e'⟩
    obtain rfl : i₀ = m := (show m = i₀ from hm).symm
    have hy : y = ⟨D.band (k, z, t), D.band_mem_single_core hk z t⟩ := Subtype.ext e.symm
    refine hoff k hk z t ht ⟨((0 : Fin 1), w, s), ?_, hy ▸ e'⟩
    exact le_antisymm hs (((D.single i₀).band_mem_core_iff (p := ((0 : Fin 1), w, s))).1
      (show D.band (i₀, w, s) ∈ (D.single i₀).core from e'.symm ▸ (ψ.symm y).2))
  obtain ⟨r, hr1, hrK⟩ : ∃ r > 1, ∀ (z : Disc) (t : ℝ), |t| < r → D.band (i₀, z, t) ∉ K := by
    let b : Disc × ℝ → X := fun q => D.band (i₀, q)
    have hbc : Continuous b := D.isOpenEmbedding.continuous.comp (by fun_prop)
    have hs : IsCompact ((univ : Set Disc) ×ˢ Icc (-2 : ℝ) 2 ∩ b ⁻¹' K) :=
      (isCompact_univ.prod isCompact_Icc).inter_right (hKc.isClosed.preimage hbc)
    obtain ⟨a, ha, haK⟩ := hs.exists_forall_le' (f := fun q => |q.2|) (a := 1) (by fun_prop)
      fun q hq => lt_of_not_ge fun h => hKC _ hq.2 ⟨(i₀, q), ⟨rfl, h⟩, rfl⟩
    refine ⟨min a 2, lt_min ha one_lt_two, fun z t ht hK => ?_⟩
    exact (ht.trans_le (min_le_left _ _)).not_ge (haK (z, t)
      ⟨⟨trivial, abs_le.1 (ht.trans_le (min_le_right _ _)).le⟩, hK⟩)
  obtain ⟨hA, hAo, hAm, hAr, hA1, hA2, hA0⟩ := exists_levelRange hr1
  obtain ⟨hB, hBo, hBm, hBr, hB1, hB2, -⟩ := exists_levelRange (r := 2) one_lt_two
  have hA' := abs_lt_iff_of_strictMono hAm hA1 hA2
  have hB' := abs_lt_iff_of_strictMono hBm hB1 hB2
  let b : Fin D.num × Disc × ℝ → X := fun p => if h : p.1 = i₀ then D.band (i₀, p.2.1, hA p.2.2)
    else (ψ.symm ⟨D.band (p.1, p.2.1, hB p.2.2), D.band_mem_single_core h _ _⟩ : X)
  have hb₀ : ∀ z t, b (i₀, z, t) = D.band (i₀, z, hA t) := fun z t => dif_pos rfl
  have hb₁ : ∀ {k} (hk : k ≠ i₀) (z : Disc) (t : ℝ), b (k, z, t) =
      (ψ.symm ⟨D.band (k, z, hB t), D.band_mem_single_core hk z _⟩ : X) :=
    fun hk z t => dif_neg hk
  have hbK : ∀ {k} (_ : k ≠ i₀) (z : Disc) (t : ℝ), b (k, z, t) ∈ K := fun {k} hk z t =>
    ⟨_, ⟨(k, z, hB t), ⟨hk, (hBr t).le⟩, rfl⟩, (hb₁ hk z t).symm⟩
  have hbK₀ : ∀ z t, b (i₀, z, t) ∉ K := fun z t => hb₀ z t ▸ hrK z _ (hAr t)
  have hslice : ∀ k, IsOpenEmbedding fun q : Disc × ℝ => b (k, q) := by
    intro k
    have hin : ∀ k : Fin D.num, IsOpenEmbedding fun q : Disc × ℝ => (k, q) := fun k =>
      .of_continuous_injective_isOpenMap (by fun_prop) (fun _ _ h => (Prod.ext_iff.1 h).2)
        fun U hU => by
          rw [← singleton_prod]
          exact (isOpen_discrete _).prod hU
    have hband : ∀ {h : ℝ → ℝ}, IsOpenEmbedding h →
        IsOpenEmbedding fun q : Disc × ℝ => D.band (k, q.1, h q.2) := fun {h} hh =>
      (D.isOpenEmbedding.comp (hin k)).comp (IsOpenEmbedding.id.prodMap hh)
    by_cases hk : k = i₀
    · subst hk
      rw [funext fun q : Disc × ℝ => hb₀ q.1 q.2]
      exact hband hAo
    rw [funext fun q : Disc × ℝ => hb₁ hk q.1 q.2]
    let f : Disc × ℝ → (D.single i₀).core :=
      fun q => ⟨D.band (k, q.1, hB q.2), D.band_mem_single_core hk _ _⟩
    have hfr : range f = Subtype.val ⁻¹' range fun q : Disc × ℝ => D.band (k, q.1, hB q.2) := by
      ext y
      exact ⟨fun ⟨q, e⟩ => ⟨q, congrArg Subtype.val e⟩, fun ⟨q, e⟩ => ⟨q, Subtype.ext e⟩⟩
    have hf : IsOpenEmbedding (ψ.symm ∘ f) := ψ.symm.isOpenEmbedding.comp
      ⟨(hband hBo).isEmbedding.codRestrict _ _,
        hfr ▸ (hband hBo).isOpen_range.preimage continuous_subtype_val⟩
    refine ⟨IsEmbedding.subtypeVal.comp hf.isEmbedding, ?_⟩
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 hf.isOpen_range
    have : range (fun q => (ψ.symm (f q) : X)) = O ∩ C₁ᶜ := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨(Set.ext_iff.1 hOe _).2 ⟨q, rfl⟩,
          hKC _ ⟨f q, ⟨(k, q.1, hB q.2), ⟨hk, (hBr _).le⟩, rfl⟩, rfl⟩⟩
      · rintro ⟨hxO, hxC⟩
        obtain ⟨q, hq⟩ := (Set.ext_iff.1 hOe ⟨x, D.mem_single_core_of_notMem hxC⟩).1 hxO
        exact ⟨q, congrArg Subtype.val hq⟩
    rw [this]
    exact hO.inter hC₁c.isOpen_compl
  have hinj : Injective b := by
    rintro ⟨k, z, t⟩ ⟨l, w, s⟩ h
    by_cases hk : k = i₀ <;> by_cases hl : l = i₀
    · subst hk hl
      exact congrArg _ ((hslice l).injective (a₁ := (z, t)) (a₂ := (w, s)) h)
    · subst hk
      exact absurd (h.symm ▸ hbK hl w s) (hbK₀ z t)
    · subst hl
      exact absurd (h ▸ hbK hk z t) (hbK₀ w s)
    · have h' : b (k, z, t) = b (l, w, s) := h
      rw [hb₁ hk, hb₁ hl] at h'
      have h'' := D.isOpenEmbedding.injective
        (congrArg Subtype.val (ψ.symm.injective (Subtype.ext h')))
      obtain ⟨rfl, rfl, h3⟩ := show k = l ∧ z = w ∧ hB t = hB s by simpa using h''
      rw [hBo.injective h3]
  have hopen : IsOpenEmbedding b := by
    refine .of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_left.2 fun k => (hslice k).continuous) hinj fun U hU => ?_
    have h : b '' U = ⋃ k, (fun q : Disc × ℝ => b (k, q)) '' (Prod.mk k ⁻¹' U) := by
      ext x
      simp only [mem_image, mem_iUnion, mem_preimage]
      exact ⟨fun ⟨p, hp, e⟩ => ⟨p.1, p.2, hp, e⟩, fun ⟨k, q, hq, e⟩ => ⟨(k, q), hq, e⟩⟩
    rw [h]
    exact isOpen_iUnion fun k => (hslice k).isOpenMap _ (hU.preimage (by fun_prop))
  have hW : ∀ {y : (D.single i₀).core}, ((y : X) ∉ (D.single i₀).ends) →
      (y ∈ manifoldBoundary 3 (D.single i₀).core ↔ (y : X) ∈ manifoldBoundary 3 X) := fun hy =>
    ((D.single i₀).mem_manifoldBoundary_core_iff hX).trans (or_iff_left hy)
  have hbd : ∀ p, b p ∈ manifoldBoundary 3 X ↔ ‖(p.2.1 : ℂ)‖ = 1 := by
    rintro ⟨k, z, t⟩
    by_cases hk : k = i₀
    · subst hk
      rw [hb₀]
      exact D.band_mem_boundary _
    rw [hb₁ hk, ← hW (hoff k hk z _ (hBr t).le), ← ψ.injective.mem_set_image,
      Canon.image_manifoldBoundary, ψ.apply_symm_apply, hW, D.band_mem_boundary]
    rintro ⟨q, -, e⟩
    exact hk (congrArg Prod.fst (D.isOpenEmbedding.injective e)).symm
  let E : DiscSystem X := ⟨D.num, b, hopen, hbd⟩
  have hEW : E.core ⊆ (D.single i₀).core := fun x hx h => by
    obtain ⟨⟨j, z, t⟩, ht, rfl⟩ := ((D.single i₀).image_reparam hAo hAm hA1 hA2).ge h
    exact hx ⟨(i₀, z, t), ht, hb₀ z t⟩
  have hto : ∀ x : E.core, (ψ ⟨x, hEW x.2⟩ : X) ∈ D.core := fun x h => by
    obtain ⟨⟨k, z, t⟩, ht, e⟩ := (D.image_reparam hBo hBm hB1 hB2).ge h
    have hk : k ≠ i₀ := fun hk => by
      subst hk
      exact (ψ ⟨x, hEW x.2⟩).2 ⟨((0 : Fin 1), z, hB t), (hB' t).1.2 ht, e⟩
    refine x.2 ⟨(k, z, t), ht, ?_⟩
    show b (k, z, t) = x
    rw [hb₁ hk, show (⟨D.band (k, z, hB t), _⟩ : (D.single i₀).core) = ψ ⟨x, hEW x.2⟩ from
      Subtype.ext e, ψ.symm_apply_apply]
  have hfrom : ∀ y : D.core, (ψ.symm ⟨y, D.core_subset_single_core i₀ y.2⟩ : X) ∈ E.core :=
    fun y => by
      rintro ⟨⟨k, z, t⟩, ht, e⟩
      change b (k, z, t) = _ at e
      by_cases hk : k = i₀
      · rw [hk, hb₀] at e
        exact (ψ.symm _).2 ⟨((0 : Fin 1), z, hA t), (hA' t).1.2 ht, e⟩
      · rw [hb₁ hk] at e
        have e' := congrArg Subtype.val (ψ.symm.injective (Subtype.ext e))
        exact not_le.2 ((hB' t).1.2 ht) (D.band_mem_core_iff.1 (e' ▸ y.2 :))
  let χ : E.core ≃ₜ D.core :=
    { toFun := fun x => ⟨ψ ⟨x, hEW x.2⟩, hto x⟩
      invFun := fun y => ⟨ψ.symm ⟨y, D.core_subset_single_core i₀ y.2⟩, hfrom y⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      continuous_toFun := (continuous_subtype_val.comp (ψ.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (ψ.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  refine ⟨E, Equiv.refl _, χ, fun x => ⟨hEW x.2, rfl⟩, fun i z t ht hi => ?_,
    fun i z t x ht hi hx => ?_, fun ι col j x h hx => ?_⟩
  · change i = i₀ at hi
    show b (i, z, t) = D.band (i, z, t)
    rw [hi, hb₀]
    rcases (abs_eq zero_le_one).1 ht with rfl | rfl
    exacts [by rw [hA1], by rw [hA2]]
  · have hk : i ≠ i₀ := hi
    show (ψ ⟨x, hEW x.2⟩ : X) = D.band (i, z, t)
    have hx' : (⟨x, hEW x.2⟩ : (D.single i₀).core) =
        ψ.symm ⟨D.band (i, z, hB t), D.band_mem_single_core hk z _⟩ :=
      Subtype.ext (hx.trans (hb₁ hk z t))
    rw [hx', ψ.apply_symm_apply]
    rcases (abs_eq zero_le_one).1 ht with rfl | rfl
    exacts [by rw [hB1], by rw [hB2]]
  · rcases hx with hx | ⟨⟨m, z, t⟩, ht, hbase, e⟩
    · exact Or.inl hx
    refine Or.inr ⟨(i₀, z, t), ht, ?_, ?_⟩
    · show b (i₀, rimPoint, 0) ∈ col j
      rw [hb₀, hA0]
      exact hbase
    · show b (i₀, z, t) = x
      rw [hb₀]
      rcases (abs_eq zero_le_one).1 ht with rfl | rfl
      exacts [by rw [hA1]; exact e, by rw [hA2]; exact e]

end DiscSystem

end LowDimensionalTopology

end
