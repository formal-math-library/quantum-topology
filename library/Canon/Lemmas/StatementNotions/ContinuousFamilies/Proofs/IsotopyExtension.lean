import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.CollarEmbedding
import Canon.Lemmas.StatementNotions.PLBlobs.Coarsening
import Canon.Lemmas.StatementNotions.PLFields.Isotopy

/-!
# Inverses and extensions of isotopies

The isotopies of a manifold `M` that fix the boundary are homeomorphisms of `M × [0, 1]`.  An
isotopy of a part of a manifold that fixes the boundary of the part extends to the manifold by the
identity outside of the part.

## Main results

* `PLBlob.IsIsotopicToId.symm`: inverses of homeomorphisms that are isotopic to the identity.
* `PLBlob.isIsotopicToId_iff_exists_levels`: isotopies as homeomorphisms of `M × [0, 1]`.
* `PLBlob.IsPart.exists_extension`: extensions from parts.
-/

open Set Topology

noncomputable section

namespace PLBlob

variable {k : ℕ}

theorem isPL_stdSimplexHomeomorphUnitInterval : IsPL stdSimplexHomeomorphUnitInterval :=
  isPL_of_affine stdSimplexHomeomorphUnitInterval.continuous
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).toAffineMap fun _ ↦ rfl

/-- The inverses of an isotopy form an isotopy. -/
theorem isPL_symm_family {M : Manifold k} {H : Icc (0 : ℝ) 1 → M.Homeo M}
    (hH : IsPL fun p : (M.carrier ×ˢ Icc (0 : ℝ) 1 : Set _) ↦
      (H ⟨p.1.2, p.2.2⟩ ⟨p.1.1, p.2.1⟩ : M.carrier)) :
    IsPL fun p : (M.carrier ×ˢ Icc (0 : ℝ) 1 : Set _) ↦
      ((H ⟨p.1.2, p.2.2⟩).symm ⟨p.1.1, p.2.1⟩ : M.carrier) := by
  have hτ := isPL_stdSimplexHomeomorphUnitInterval
  set τ := stdSimplexHomeomorphUnitInterval
  have h1 : IsPL fun z : (stdSimplex ℝ (Fin 2) ×ˢ M.carrier : Set _) ↦
      (⟨(z.1.2, τ ⟨z.1.1, z.2.1⟩), z.2.2, Subtype.prop _⟩ : (M.carrier ×ˢ Icc (0 : ℝ) 1 : Set _)) :=
    isPL_prod_snd.prodMk (hτ.comp isPL_prod_fst)
  refine isPL_of_comp (n := 1) M.isCompact M.isLocallyCube
    ((hH.comp h1).prodMk (hτ.comp isPL_prod_fst)) (fun p ↦ ?_)
      ((isPL_iff_val fun z ↦ ?_).2 isPL_prod_snd)
  · obtain ⟨s, hs⟩ := τ.surjective ⟨p.1.2, p.2.2⟩
    have h2 : H (τ s) ((H ⟨p.1.2, p.2.2⟩).symm ⟨p.1.1, p.2.1⟩) = ⟨p.1.1, p.2.1⟩ := by
      rw [hs, PLHomeo.apply_symm_apply]
    exact ⟨⟨(s, (H ⟨p.1.2, p.2.2⟩).symm ⟨p.1.1, p.2.1⟩), s.2, Subtype.prop _⟩,
      Subtype.ext (Prod.ext (congrArg Subtype.val h2) (congrArg Subtype.val hs))⟩
  · simp

theorem IsIsotopicToId.symm {M : Manifold k} {e : M.Homeo M} (h : IsIsotopicToId e) :
    IsIsotopicToId (e.symm : M.Homeo M) := by
  obtain ⟨H, hH, h0, h1, hb⟩ := h
  refine ⟨fun t ↦ (H t).symm, isPL_symm_family hH, fun x ↦ (H 0).symm_apply_eq.2 (h0 x).symm,
    fun x ↦ (H 1).symm_apply_eq.2 ?_, fun t x hx ↦ (H t).symm_apply_eq.2 (hb t x hx).symm⟩
  exact ((h1 _).trans (e.apply_symm_apply x)).symm

/-- **Isotopies preserve the levels.**  A homeomorphism `e` of `M` is isotopic to the identity
exactly when there is a piecewise-linear homeomorphism of `M × [0, 1]` that preserves the levels, is
the identity at time `0` and over the boundary of `M`, and is `e` at time `1`. -/
theorem isIsotopicToId_iff_exists_levels {M : Manifold k} {e : M.Homeo M} :
    IsIsotopicToId e ↔
      ∃ Φ : PLHomeo (M.carrier ×ˢ Icc (0 : ℝ) 1) (M.carrier ×ˢ Icc (0 : ℝ) 1),
        (∀ p, (Φ p).1.2 = p.1.2) ∧ (∀ p, p.1.2 = 0 → Φ p = p) ∧
          (∀ p, p.1.2 = 1 → (Φ p).1.1 = e ⟨p.1.1, p.2.1⟩) ∧
            ∀ p, ⟨p.1.1, p.2.1⟩ ∈ M.rim → Φ p = p := by
  constructor
  · rintro ⟨H, hH, h0, h1, hb⟩
    have hH' := hH.prodMk isPL_prod_snd
    have hH'' := (isPL_symm_family hH).prodMk isPL_prod_snd
    refine ⟨⟨⟨⟨_, _, fun p => ?_, fun p => ?_⟩, hH'.continuous, hH''.continuous⟩, hH', hH''⟩,
      fun p => rfl, ?_, ?_, ?_⟩
    · simp
    · simp
    · rintro ⟨⟨x, t⟩, hx, ht⟩ (rfl : t = 0)
      exact Subtype.ext (Prod.ext (congrArg Subtype.val (h0 ⟨x, hx⟩)) rfl)
    · rintro ⟨⟨x, t⟩, hx, ht⟩ (rfl : t = 1)
      exact congrArg Subtype.val (h1 ⟨x, hx⟩)
    · rintro ⟨⟨x, t⟩, hx, ht⟩ h
      exact Subtype.ext (Prod.ext (congrArg Subtype.val (hb ⟨t, ht⟩ ⟨x, hx⟩ h)) rfl)
  · rintro ⟨Φ, hΦ, h0, h1, hb⟩
    let i (t : Icc (0 : ℝ) 1) : PLHomeo M.carrier (M.carrier ×ˢ {t.1}) :=
      .ofAffine ((AffineMap.id ℝ _).prod (.const ℝ _ t.1)) AffineMap.fst
        (continuous_id.prodMk continuous_const) continuous_fst (fun x hx => ⟨hx, rfl⟩)
        (fun p hp => hp.1) (fun x hx => rfl) fun p hp => Prod.ext rfl hp.2.symm
    have hi (t : Icc (0 : ℝ) 1) : M.carrier ×ˢ {t.1} ⊆ M.carrier ×ˢ Icc (0 : ℝ) 1 :=
      prod_mono_right (singleton_subset_iff.2 t.2)
    refine ⟨fun t => (i t).trans ((Φ.restrict (hi t) (hi t) fun p => ?_).trans (i t).symm),
      isPL_prod_fst.comp Φ.isPL, fun x => ?_, fun x => ?_, fun t x hx => ?_⟩
    · exact and_congr (iff_of_true p.2.1 (Φ p).2.1) (by simp only [mem_singleton_iff, hΦ])
    · exact Subtype.ext (congrArg (fun p => p.1.1) (h0 ⟨(x, 0), x.2, by simp⟩ rfl))
    · exact Subtype.ext (h1 ⟨(x, 1), x.2, by simp⟩ rfl)
    · exact Subtype.ext (congrArg (fun p => p.1.1) (hb ⟨(x, t), x.2, t.2⟩ hx))

namespace IsPart

variable {P M : Manifold k} {p : P → M} (hp : IsPart p)
include hp

/-- A family of maps of a part that fix the boundary of the part extends by the identity. -/
theorem exists_extension_family {H : Icc (0 : ℝ) 1 → P → P}
    (hH : IsPL fun z : (P.carrier ×ˢ Icc (0 : ℝ) 1 : Set _) ↦ H ⟨z.1.2, z.2.2⟩ ⟨z.1.1, z.2.1⟩)
    (hb : ∀ t, ∀ y ∈ P.rim, H t y = y) : ∃ G : Icc (0 : ℝ) 1 → M → M,
      (IsPL fun z : (M.carrier ×ˢ Icc (0 : ℝ) 1 : Set _) ↦ G ⟨z.1.2, z.2.2⟩ ⟨z.1.1, z.2.1⟩) ∧
        (∀ t y, G t (p y) = p (H t y)) ∧ ∀ t, ∀ w ∉ range p, G t w = w := by
  classical
  let G (t : Icc (0 : ℝ) 1) (w : M) : M := if h : ∃ y, p y = w then p (H t h.choose) else w
  have h1 (t y) : G t (p y) = p (H t y) := by
    have h : ∃ y', p y' = p y := ⟨y, rfl⟩
    simp only [G, dif_pos h]
    have key (y') (h' : y' = y) : p (H t y') = p (H t y) := by rw [h']
    by_cases hy : y ∈ P.rim
    · by_cases hy' : h.choose ∈ P.rim
      · rw [hb t _ hy', hb t y hy, h.choose_spec]
      · exact key _ (hp.eq_of_map_eq hy' h.choose_spec)
    · exact key _ (hp.eq_of_map_eq hy h.choose_spec.symm).symm
  have h2 (t) (w) (hw : w ∉ range p) : G t w = w := dif_neg hw
  refine ⟨G, ?_, h1, h2⟩
  have hA : IsCompact (Subtype.val '' range p) :=
    (isCompact_range hp.isPL.continuous).image continuous_subtype_val
  have hB : IsCompact (Subtype.val '' closure (range p)ᶜ : Set (Fin M.ambientDim → ℝ)) :=
    isClosed_closure.isCompact.image continuous_subtype_val
  refine PLTopology.isPL_of_isClosed_union (hA.prod isCompact_Icc).isClosed
    (hB.prod isCompact_Icc).isClosed (prod_mono_left (Subtype.coe_image_subset _ _))
      (prod_mono_left (Subtype.coe_image_subset _ _)) ?_ ?_ ?_
  · rintro ⟨w, t⟩ ⟨hw, ht⟩
    by_cases h : (⟨w, hw⟩ : M) ∈ range p
    · exact .inl ⟨⟨_, h, rfl⟩, ht⟩
    · exact .inr ⟨⟨_, subset_closure h, rfl⟩, ht⟩
  · have hτ := isPL_stdSimplexHomeomorphUnitInterval
    set τ := stdSimplexHomeomorphUnitInterval
    have h3 : IsPL fun z : (stdSimplex ℝ (Fin 2) ×ˢ P.carrier : Set _) ↦
        (⟨(z.1.2, τ ⟨z.1.1, z.2.1⟩), z.2.2, Subtype.prop _⟩ :
          (P.carrier ×ˢ Icc (0 : ℝ) 1 : Set _)) :=
      isPL_prod_snd.prodMk (hτ.comp isPL_prod_fst)
    have h4 : IsPL fun y : P ↦ (⟨p y, ⟨_, ⟨y, rfl⟩, rfl⟩⟩ : Subtype.val '' range p) :=
      (isPL_iff_val fun _ ↦ rfl).1 hp.isPL
    refine isPL_of_comp (n := 1) P.isCompact P.isLocallyCube
      ((h4.comp isPL_prod_snd).prodMk (hτ.comp isPL_prod_fst)) ?_
        ((isPL_iff_val fun z ↦ ?_).2 (hp.isPL.comp (hH.comp h3)))
    · intro v
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := v.2.1
      obtain ⟨s, hs⟩ := τ.surjective ⟨v.1.2, v.2.2⟩
      exact ⟨⟨(s, y), s.2, y.2⟩, Subtype.ext (Prod.ext hy (congrArg Subtype.val hs))⟩
    · exact congrArg Subtype.val (h1 _ _)
  · refine (isPL_iff_val fun z ↦ ?_).1 (isPL_prod_fst (P := Subtype.val '' closure (range p)ᶜ))
    have key {w : M} (hw : w ∈ closure (range p)ᶜ) (t) : G t w = w := by
      by_cases h : w ∈ range p
      · obtain ⟨y, rfl⟩ := h
        rw [h1, hb _ y (by_contra fun hy ↦ hp.notMem_closure hy hw)]
      · exact h2 t w h
    have hz : (⟨z.1.1, Subtype.coe_image_subset _ _ z.2.1⟩ : M) ∈ closure (range p)ᶜ := by
      obtain ⟨w, hw, h⟩ := z.2.1
      exact (Subtype.ext h : w = ⟨z.1.1, Subtype.coe_image_subset _ _ z.2.1⟩) ▸ hw
    exact (congrArg Subtype.val (key hz ⟨z.1.2, z.2.2⟩)).symm

/-- **Extension by the identity.**  A homeomorphism of a part of `M` that is isotopic to the
identity extends to `M`. -/
theorem exists_extension {e : P.Homeo P} (he : IsIsotopicToId e) : ∃ E : M.Homeo M,
    IsIsotopicToId E ∧ (∀ y, E (p y) = p (e y)) ∧ ∀ w ∉ range p, E w = w := by
  obtain ⟨H, hH, h0, h1, hb⟩ := he
  obtain ⟨G, hG, hGp, hG0⟩ := hp.exists_extension_family (H := fun t ↦ H t) hH hb
  obtain ⟨G', -, hGp', hG0'⟩ := hp.exists_extension_family (H := fun t ↦ (H t).symm)
    (isPL_symm_family hH) fun t y hy ↦ (H t).symm_apply_eq.2 (hb t y hy).symm
  have hc (t : Icc (0 : ℝ) 1) : IsPL (G t) := by
    have ht : IsPL fun _ : M ↦ t := isPL_of_affine continuous_const (.const ℝ _ t.1) fun _ ↦ rfl
    exact hG.comp (isPL_id.prodMk ht)
  have hbij (t) : Function.Bijective (G t) := by
    refine Function.bijective_iff_has_inverse.2 ⟨G' t, fun w ↦ ?_, fun w ↦ ?_⟩
    all_goals
      by_cases hw : w ∈ range p
      · obtain ⟨y, rfl⟩ := hw
        simp [hGp, hGp']
      · simp [hG0 t w hw, hG0' t w hw]
  choose K hK using fun t ↦ PLTopology.exists_homeo_of_bijective (hc t) (hbij t)
  refine ⟨K 1, ⟨K, ?_, fun w ↦ ?_, fun _ ↦ rfl, fun t w hw ↦ ?_⟩, fun y ↦ ?_, fun w hw ↦ ?_⟩
  · simpa only [hK] using hG
  · rw [hK]
    by_cases hw : w ∈ range p
    · obtain ⟨y, rfl⟩ := hw
      rw [hGp, h0]
    · exact hG0 0 w hw
  · rw [hK]
    by_cases hw' : w ∈ range p
    · obtain ⟨y, rfl⟩ := hw'
      rw [hGp, hb t y (hp.mem_rim hw)]
    · exact hG0 t w hw'
  · rw [hK, hGp, h1]
  · rw [hK, hG0 1 w hw]

end IsPart

end PLBlob

end
