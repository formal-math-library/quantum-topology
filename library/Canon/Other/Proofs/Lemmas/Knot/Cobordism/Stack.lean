import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Collar
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Isotopy

/-!
# Stacking collared cobordisms

Two collared cobordisms with a common link between them give, compressed into the two halves of
the slab, a collared cobordism between the outer links. Near the middle time it is the cylinder
on the common link.

## Main definitions

* `LinkCobordism.rescale`: the affine map of space-time that stretches a half of the slab to all
  of it;
* `LinkCobordism.stack`: the cobordism made of two collared ones.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon.LinkCobordism

open Product (form form_apply)

/-! ### Stretching a half of the slab -/

/-- The map `(x, t) ↦ (x, 2 t - a)`, which stretches the lower half of the slab to the whole for
`a = 0` and the upper half for `a = 1`. -/
def rescale (a : ℝ) : SpaceTime ≃ SpaceTime where
  toFun p := (p.1, 2 * p.2 - a)
  invFun p := (p.1, (p.2 + a) / 2)
  left_inv p := by simp
  right_inv p := by ext <;> simp; ring

/-- The differential of `rescale a`: it doubles the rise in time. -/
def stretch : SpaceTime →L[ℝ] SpaceTime :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).prod
    ((2 : ℝ) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)

theorem stretch_apply (u : SpaceTime) : stretch u = (u.1, 2 * u.2) := by
  ext <;> simp [stretch]

theorem contDiff_rescale (a : ℝ) : ContDiff ℝ ∞ (rescale a) :=
  contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).sub contDiff_const)

theorem contDiff_rescale_symm (a : ℝ) : ContDiff ℝ ∞ (rescale a).symm :=
  contDiff_fst.prodMk ((contDiff_snd.add contDiff_const).div_const 2)

theorem hasFDerivAt_rescale (a : ℝ) (p : SpaceTime) : HasFDerivAt (rescale a) stretch p :=
  hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul 2).sub_const a)

theorem fderiv_rescale (a : ℝ) (p : SpaceTime) : fderiv ℝ (rescale a) p = stretch :=
  (hasFDerivAt_rescale a p).fderiv

theorem rescale_apply (a : ℝ) (p : SpaceTime) : rescale a p = (p.1, 2 * p.2 - a) := rfl

theorem linearIndependent_stretch {u v : SpaceTime} (h : LinearIndependent ℝ ![u, v]) :
    LinearIndependent ℝ ![stretch u, stretch v] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro a b hab
  refine h a b ?_
  simp only [stretch_apply, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at hab ⊢
  exact ⟨hab.1, by linarith [hab.2]⟩

theorem form_stretch (L : Link) (p q u v : SpaceTime) (hpq : q.1 = p.1) :
    form L q (stretch u) (stretch v) = 2 * form L p u v := by
  simp only [form_apply, stretch_apply, hpq]
  ring

variable {L₀ L₁ L₂ : Link} (S : LinkCobordism L₀ L₁) (T : LinkCobordism L₁ L₂)

/-- The points of the two cobordisms, each compressed into its half of the slab. -/
def stackCarrier : Set SpaceTime :=
  (rescale 0).symm '' S.carrier ∪ (rescale 1).symm '' T.carrier

/-- The orientation of the stacked surface: that of either cobordism in its half. -/
def stackPositive (p u v : SpaceTime) : Prop :=
  S.IsPositiveFrame (rescale 0 p) (stretch u) (stretch v) ∨
    T.IsPositiveFrame (rescale 1 p) (stretch u) (stretch v)

variable {S T}

theorem mem_stackCarrier {p : SpaceTime} :
    p ∈ stackCarrier S T ↔ rescale 0 p ∈ S.carrier ∨ rescale 1 p ∈ T.carrier := by
  simp only [stackCarrier, mem_union, mem_image_equiv, Equiv.symm_symm]

theorem time_lower {p : SpaceTime} (h : rescale 0 p ∈ S.carrier) : 0 ≤ p.2 ∧ p.2 ≤ 1 / 2 := by
  obtain ⟨h0, h1⟩ := S.mem_slab _ h
  simp only [rescale_apply] at h0 h1
  constructor <;> linarith

theorem time_upper {p : SpaceTime} (h : rescale 1 p ∈ T.carrier) : 1 / 2 ≤ p.2 ∧ p.2 ≤ 1 := by
  obtain ⟨h0, h1⟩ := T.mem_slab _ h
  simp only [rescale_apply] at h0 h1
  constructor <;> linarith

/-- Near the middle time the stacked surface is the cylinder on the common link. -/
theorem exists_seam (hS : S.IsCollared) (hT : T.IsCollared) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      (∀ p : SpaceTime, p.2 ∈ Icc (1 / 2 - η) (1 / 2 + η) →
        (p ∈ stackCarrier S T ↔ p.1 ∈ L₁.image)) ∧
      (∀ t ∈ Icc (1 - 2 * η) 1, S.IsProductAt L₁ t) ∧
      ∀ t ∈ Icc 0 (2 * η), T.IsProductAt L₁ t := by
  obtain ⟨a, ha, ha', -, hS'⟩ := hS.exists_isProductAt
  obtain ⟨b, hb, hb', hT', -⟩ := hT.exists_isProductAt
  obtain ⟨η, hη, hηa, hηb⟩ : ∃ η : ℝ, 0 < η ∧ 2 * η ≤ a ∧ 2 * η ≤ b :=
    ⟨min a b / 2, half_pos (lt_min ha hb), by linarith [min_le_left a b],
      by linarith [min_le_right a b]⟩
  refine ⟨η, hη, by linarith, fun p hp => ?_,
    fun t ht => hS' t ⟨by linarith [ht.1], ht.2⟩, fun t ht => hT' t ⟨ht.1, by linarith [ht.2]⟩⟩
  have hl := hp.1
  have hu := hp.2
  rw [mem_stackCarrier, rescale_apply, rescale_apply]
  rcases lt_trichotomy p.2 (1 / 2) with h | h | h
  · rw [(hS' (2 * p.2 - 0) ⟨by linarith, by linarith⟩).mem_iff, or_iff_left_iff_imp]
    intro hmem
    linarith [(T.mem_slab _ hmem).1]
  · rw [(hS' (2 * p.2 - 0) ⟨by linarith, by linarith⟩).mem_iff,
      (hT' (2 * p.2 - 1) ⟨by linarith, by linarith⟩).mem_iff, or_self]
  · rw [(hT' (2 * p.2 - 1) ⟨by linarith, by linarith⟩).mem_iff, or_iff_right_iff_imp]
    intro hmem
    linarith [(S.mem_slab _ hmem).2]

/-- At the middle time the tangent vectors of the stacked surface are those of the cylinder. -/
theorem mem_tangentSpan_seam (hS : S.IsCollared) (hT : T.IsCollared) {p u : SpaceTime}
    (hp : p ∈ stackCarrier S T) (ht : p.2 = 1 / 2) :
    u ∈ tangentSpan (stackCarrier S T) p ↔ ∃ a : ℝ, u.1 = a • L₁.velocityAt p.1 := by
  obtain ⟨η, hη, hη', hmem, -, -⟩ := exists_seam hS hT
  rw [tangentSpan_congr_open (A := stackCarrier S T) (B := L₁.image ×ˢ Icc (0 : ℝ) 1)
    (U := univ ×ˢ Ioo (1 / 2 - η) (1 / 2 + η)) (isOpen_univ.prod isOpen_Ioo)
    ⟨trivial, by linarith, by linarith⟩ ?_]
  · exact mem_tangentSpan_product_iff
      ⟨(hmem p ⟨by linarith, by linarith⟩).1 hp, by linarith, by linarith⟩
  · ext q
    simp only [mem_inter_iff, mem_prod, mem_univ, true_and]
    exact ⟨fun h => ⟨⟨(hmem q (Ioo_subset_Icc_self h.2)).1 h.1, by linarith [h.2.1],
        by linarith [h.2.2]⟩, h.2⟩,
      fun h => ⟨(hmem q (Ioo_subset_Icc_self h.2)).2 h.1.1, h.2⟩⟩

/-- Off the middle time the tangent span in the lower half is that of the lower cobordism. -/
theorem mem_tangentSpan_lower (hS : S.IsCollared) (hT : T.IsCollared) {p u : SpaceTime}
    (hp : rescale 0 p ∈ S.carrier) :
    u ∈ tangentSpan (stackCarrier S T) p ↔ stretch u ∈ tangentSpan S.carrier (rescale 0 p) := by
  rcases (time_lower hp).2.lt_or_eq with ht | ht
  · rw [tangentSpan_congr_open (A := stackCarrier S T) (B := (rescale 0).symm '' S.carrier)
      (U := univ ×ˢ Iio (1 / 2)) (isOpen_univ.prod isOpen_Iio) ⟨trivial, ht⟩ ?_,
      mem_tangentSpan_image_iff ((contDiff_rescale_symm 0).differentiable (by simp))
        (by rw [Equiv.symm_symm]; exact (contDiff_rescale 0).differentiable (by simp)),
      Equiv.symm_symm, fderiv_rescale]
    ext q
    simp only [mem_inter_iff, mem_prod, mem_univ, true_and, mem_Iio, mem_stackCarrier,
      mem_image_equiv, Equiv.symm_symm]
    refine ⟨fun h => ⟨h.1.resolve_right fun h' => ?_, h.2⟩, fun h => ⟨Or.inl h.1, h.2⟩⟩
    linarith [(time_upper h').1, h.2]
  · rw [mem_tangentSpan_seam hS hT (mem_stackCarrier.2 (Or.inl hp)) ht]
    obtain ⟨η, hη, -, -, hS', -⟩ := exists_seam hS hT
    have h := hS' 1 ⟨by linarith, le_rfl⟩
    have e : rescale 0 p = (p.1, 1) := by
      rw [rescale_apply, ht]
      norm_num
    rw [e] at hp ⊢
    rw [h.mem_span_iff _ ((h.mem_iff _).1 hp), stretch_apply]

/-- Off the middle time the tangent span in the upper half is that of the upper cobordism. -/
theorem mem_tangentSpan_upper (hS : S.IsCollared) (hT : T.IsCollared) {p u : SpaceTime}
    (hp : rescale 1 p ∈ T.carrier) :
    u ∈ tangentSpan (stackCarrier S T) p ↔ stretch u ∈ tangentSpan T.carrier (rescale 1 p) := by
  rcases (time_upper hp).1.lt_or_eq with ht | ht
  · rw [tangentSpan_congr_open (A := stackCarrier S T) (B := (rescale 1).symm '' T.carrier)
      (U := univ ×ˢ Ioi (1 / 2)) (isOpen_univ.prod isOpen_Ioi) ⟨trivial, ht⟩ ?_,
      mem_tangentSpan_image_iff ((contDiff_rescale_symm 1).differentiable (by simp))
        (by rw [Equiv.symm_symm]; exact (contDiff_rescale 1).differentiable (by simp)),
      Equiv.symm_symm, fderiv_rescale]
    ext q
    simp only [mem_inter_iff, mem_prod, mem_univ, true_and, mem_Ioi, mem_stackCarrier,
      mem_image_equiv, Equiv.symm_symm]
    refine ⟨fun h => ⟨h.1.resolve_left fun h' => ?_, h.2⟩, fun h => ⟨Or.inr h.1, h.2⟩⟩
    linarith [(time_lower h').2, h.2]
  · rw [mem_tangentSpan_seam hS hT (mem_stackCarrier.2 (Or.inr hp)) ht.symm]
    obtain ⟨η, hη, -, -, -, hT'⟩ := exists_seam hS hT
    have h := hT' 0 ⟨le_rfl, by linarith⟩
    have e : rescale 1 p = (p.1, 0) := by
      rw [rescale_apply, ← ht]
      norm_num
    rw [e] at hp ⊢
    rw [h.mem_span_iff _ ((h.mem_iff _).1 hp), stretch_apply]

/-- The two orientations agree on the common link. -/
theorem isPositiveFrame_seam (hS : S.IsCollared) (hT : T.IsCollared) {p : SpaceTime}
    (ht : p.2 = 1 / 2) (u v : SpaceTime) :
    S.IsPositiveFrame (rescale 0 p) u v ↔ T.IsPositiveFrame (rescale 1 p) u v := by
  obtain ⟨η, hη, -, -, hS', hT'⟩ := exists_seam hS hT
  have h1 := hS' 1 ⟨by linarith, le_rfl⟩
  have h0 := hT' 0 ⟨le_rfl, by linarith⟩
  have e1 : rescale 0 p = (p.1, 1) := by rw [rescale_apply, ht]; norm_num
  have e0 : rescale 1 p = (p.1, 0) := by rw [rescale_apply, ht]; norm_num
  rw [e1, e0, h1.pos_iff, h0.pos_iff]
  refine and_congr_right fun hx => ?_
  rw [h1.mem_span_iff _ hx, h0.mem_span_iff _ hx, h1.mem_span_iff _ hx, h0.mem_span_iff _ hx]
  simp only [form_apply]

/-- In the lower half the orientation is that of the lower cobordism. -/
theorem stackPositive_lower (hS : S.IsCollared) (hT : T.IsCollared) {p : SpaceTime}
    (hp : rescale 0 p ∈ S.carrier) (u v : SpaceTime) :
    stackPositive S T p u v ↔ S.IsPositiveFrame (rescale 0 p) (stretch u) (stretch v) :=
  ⟨fun h => h.elim id fun h' => (isPositiveFrame_seam hS hT (le_antisymm (time_lower hp).2
    (time_upper (mem_carrier_of_isPositiveFrame T h')).1) _ _).2 h', Or.inl⟩

/-- In the upper half the orientation is that of the upper cobordism. -/
theorem stackPositive_upper (hS : S.IsCollared) (hT : T.IsCollared) {p : SpaceTime}
    (hp : rescale 1 p ∈ T.carrier) (u v : SpaceTime) :
    stackPositive S T p u v ↔ T.IsPositiveFrame (rescale 1 p) (stretch u) (stretch v) :=
  ⟨fun h => h.elim (fun h' => (isPositiveFrame_seam hS hT (le_antisymm
    (time_lower (mem_carrier_of_isPositiveFrame S h')).2 (time_upper hp).1) _ _).1 h') id, Or.inr⟩

/-- Coordinates at a point of the stacked surface. -/
theorem exists_stackChart (hS : S.IsCollared) (hT : T.IsCollared) {p : SpaceTime}
    (hp : p ∈ stackCarrier S T) :
    ∃ φ : OpenPartialHomeomorph SpaceTime (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ x ∈ φ.source, x.2 ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ φ x 0) ∧
      ∀ x ∈ φ.source, x ∈ stackCarrier S T ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0 := by
  let h : ∀ _ : ℝ, SpaceTime ≃ₜ SpaceTime := fun a =>
    ⟨rescale a, (contDiff_rescale a).continuous, (contDiff_rescale_symm a).continuous⟩
  rcases lt_trichotomy p.2 (1 / 2) with ht | ht | ht
  · have hp' : rescale 0 p ∈ S.carrier := (mem_stackCarrier.1 hp).resolve_right fun h' => by
      linarith [(time_upper h').1]
    obtain ⟨φ, hpφ, hs, hs', hsl, hm⟩ := S.exists_chart _ hp'
    let ψ := ((h 0).toOpenPartialHomeomorph.trans φ).restrOpen (univ ×ˢ Iio (1 / 2))
      (isOpen_univ.prod isOpen_Iio)
    refine ⟨ψ, ⟨⟨mem_univ _, hpφ⟩, trivial, ht⟩,
      hs.comp (contDiff_rescale 0).contDiffOn fun x hx => hx.1.2,
      (contDiff_rescale_symm 0).comp_contDiffOn (hs'.mono fun y hy => hy.1.1),
      fun x hx => ?_, fun x hx => ?_⟩
    · have hlt : x.2 < 1 / 2 := hx.2.2
      rw [show ψ x 0 = φ (rescale 0 x) 0 from rfl, ← hsl (rescale 0 x) hx.1.2, rescale_apply]
      simp only [mem_Icc]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    · have hlt : x.2 < 1 / 2 := hx.2.2
      rw [mem_stackCarrier, or_iff_left fun h' => by linarith [(time_upper h').1]]
      exact hm _ hx.1.2
  · obtain ⟨η, hη, hη', hmem, -, -⟩ := exists_seam hS hT
    obtain ⟨φ, hpφ, hs, hs', hsl, hm⟩ :=
      Product.exists_productChart L₁ (p := p) ⟨(hmem p ⟨by linarith, by linarith⟩).1 hp,
        by linarith, by linarith⟩
    refine ⟨φ.restrOpen (univ ×ˢ Ioo (1 / 2 - η) (1 / 2 + η)) (isOpen_univ.prod isOpen_Ioo),
      ⟨hpφ, trivial, by linarith, by linarith⟩, hs.mono fun x hx => hx.1,
      hs'.mono fun y hy => hy.1, fun x hx => hsl x hx.1, fun x hx => ?_⟩
    refine Iff.trans ?_ (hm x hx.1)
    rw [hmem x (Ioo_subset_Icc_self hx.2.2), mem_prod]
    exact ⟨fun h' => ⟨h', by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩, And.left⟩
  · have hp' : rescale 1 p ∈ T.carrier := (mem_stackCarrier.1 hp).resolve_left fun h' => by
      linarith [(time_lower h').2]
    obtain ⟨φ, hpφ, hs, hs', hsl, hm⟩ := T.exists_chart _ hp'
    let ψ := ((h 1).toOpenPartialHomeomorph.trans φ).restrOpen (univ ×ˢ Ioi (1 / 2))
      (isOpen_univ.prod isOpen_Ioi)
    refine ⟨ψ, ⟨⟨mem_univ _, hpφ⟩, trivial, ht⟩,
      hs.comp (contDiff_rescale 1).contDiffOn fun x hx => hx.1.2,
      (contDiff_rescale_symm 1).comp_contDiffOn (hs'.mono fun y hy => hy.1.1),
      fun x hx => ?_, fun x hx => ?_⟩
    · have hlt : (1 / 2 : ℝ) < x.2 := hx.2.2
      rw [show ψ x 0 = φ (rescale 1 x) 0 from rfl, ← hsl (rescale 1 x) hx.1.2, rescale_apply]
      simp only [mem_Icc]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    · have hlt : (1 / 2 : ℝ) < x.2 := hx.2.2
      rw [mem_stackCarrier, or_iff_right fun h' => by linarith [(time_lower h').2]]
      exact hm _ hx.1.2

/-- An orienting form of the stacked surface. -/
theorem exists_stackForm (hS : S.IsCollared) (hT : T.IsCollared) :
    ∃ form : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ,
      ContinuousOn form (stackCarrier S T) ∧
      (∀ p ∈ stackCarrier S T, ∀ u, form p u u = 0) ∧
      (∀ p ∈ stackCarrier S T, ∀ u ∈ tangentSpan (stackCarrier S T) p,
        ∀ v ∈ tangentSpan (stackCarrier S T) p, LinearIndependent ℝ ![u, v] → form p u v ≠ 0) ∧
      ∀ p u v, stackPositive S T p u v ↔ p ∈ stackCarrier S T ∧
        u ∈ tangentSpan (stackCarrier S T) p ∧ v ∈ tangentSpan (stackCarrier S T) p ∧
          0 < form p u v := by
  classical
  obtain ⟨a, f, ha, -, hfc, hfalt, hfnd, hfiff, -, hf1⟩ := hS.exists_collar_form
  obtain ⟨b, g, hb, -, hgc, hgalt, hgnd, hgiff, hg0, -⟩ := hT.exists_collar_form
  let G : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ := fun p =>
    if p.2 ≤ 1 / 2 then (f (rescale 0 p)).bilinearComp stretch stretch
    else (g (rescale 1 p)).bilinearComp stretch stretch
  have hlow : ∀ p, rescale 0 p ∈ S.carrier → ∀ u v,
      G p u v = f (rescale 0 p) (stretch u) (stretch v) := fun p hp u v => by
    simp only [G, if_pos (time_lower hp).2, ContinuousLinearMap.bilinearComp_apply]
  have hup : ∀ p, rescale 1 p ∈ T.carrier → ∀ u v,
      G p u v = g (rescale 1 p) (stretch u) (stretch v) := fun p hp u v => by
    rcases (time_upper hp).1.lt_or_eq with ht | ht
    · simp only [G, if_neg ht.not_ge, ContinuousLinearMap.bilinearComp_apply]
    have hx : p ∈ stackCarrier S T := mem_stackCarrier.2 (Or.inr hp)
    obtain ⟨η, hη, -, hmem, hS', -⟩ := exists_seam hS hT
    have hpS : rescale 0 p ∈ S.carrier := by
      have e : rescale 0 p = (p.1, 1) := by rw [rescale_apply, ← ht]; norm_num
      rw [e, (hS' 1 ⟨by linarith, le_rfl⟩).mem_iff]
      exact (hmem p ⟨by linarith, by linarith⟩).1 hx
    rw [hlow p hpS, hf1 _ hpS (by rw [rescale_apply]; linarith),
      hg0 _ hp (by rw [rescale_apply]; linarith), form_stretch L₁ p (rescale 0 p) u v rfl,
      form_stretch L₁ p (rescale 1 p) u v rfl]
  refine ⟨G, ?_, fun p hp u => ?_, fun p hp u hu v hv hli => ?_, fun p u v => ⟨?_, ?_⟩⟩
  · refine continuousOn_clm_apply.2 fun u => continuousOn_clm_apply.2 fun v => ?_
    have hS0 : IsClosed ((rescale 0).symm '' S.carrier) :=
      (S.isCompact.image (contDiff_rescale_symm 0).continuous).isClosed
    have hT0 : IsClosed ((rescale 1).symm '' T.carrier) :=
      (T.isCompact.image (contDiff_rescale_symm 1).continuous).isClosed
    refine ContinuousOn.union_of_isClosed (ContinuousOn.congr
      (f := fun p => f (rescale 0 p) (stretch u) (stretch v))
      ((((hfc.comp (contDiff_rescale 0).continuous.continuousOn ?_).clm_apply
        continuousOn_const).clm_apply continuousOn_const)) fun p hp => ?_) (ContinuousOn.congr
      (f := fun p => g (rescale 1 p) (stretch u) (stretch v))
      ((((hgc.comp (contDiff_rescale 1).continuous.continuousOn ?_).clm_apply
        continuousOn_const).clm_apply continuousOn_const)) fun p hp => ?_) hS0 hT0
    · rintro _ ⟨y, hy, rfl⟩; simpa using hy
    · exact hlow p (by obtain ⟨y, hy, rfl⟩ := hp; simpa using hy) u v
    · rintro _ ⟨y, hy, rfl⟩; simpa using hy
    · exact hup p (by obtain ⟨y, hy, rfl⟩ := hp; simpa using hy) u v
  · rcases mem_stackCarrier.1 hp with h | h
    · rw [hlow p h]; exact hfalt _ h _
    · rw [hup p h]; exact hgalt _ h _
  · rcases mem_stackCarrier.1 hp with h | h
    · rw [hlow p h]
      exact hfnd _ h _ ((mem_tangentSpan_lower hS hT h).1 hu) _
        ((mem_tangentSpan_lower hS hT h).1 hv) (linearIndependent_stretch hli)
    · rw [hup p h]
      exact hgnd _ h _ ((mem_tangentSpan_upper hS hT h).1 hu) _
        ((mem_tangentSpan_upper hS hT h).1 hv) (linearIndependent_stretch hli)
  · rintro (h | h)
    · obtain ⟨hp, hu, hv, hpos⟩ := (hfiff _ _ _).1 h
      exact ⟨mem_stackCarrier.2 (Or.inl hp), (mem_tangentSpan_lower hS hT hp).2 hu,
        (mem_tangentSpan_lower hS hT hp).2 hv, by rwa [hlow p hp]⟩
    · obtain ⟨hp, hu, hv, hpos⟩ := (hgiff _ _ _).1 h
      exact ⟨mem_stackCarrier.2 (Or.inr hp), (mem_tangentSpan_upper hS hT hp).2 hu,
        (mem_tangentSpan_upper hS hT hp).2 hv, by rwa [hup p hp]⟩
  · rintro ⟨hp, hu, hv, hpos⟩
    rcases mem_stackCarrier.1 hp with h | h
    · rw [hlow p h] at hpos
      exact Or.inl ((hfiff _ _ _).2 ⟨h, (mem_tangentSpan_lower hS hT h).1 hu,
        (mem_tangentSpan_lower hS hT h).1 hv, hpos⟩)
    · rw [hup p h] at hpos
      exact Or.inr ((hgiff _ _ _).2 ⟨h, (mem_tangentSpan_upper hS hT h).1 hu,
        (mem_tangentSpan_upper hS hT h).1 hv, hpos⟩)

/-- Two collared cobordisms stacked, the first compressed into the lower half of the slab. -/
def stack (S : LinkCobordism L₀ L₁) (T : LinkCobordism L₁ L₂) (hS : S.IsCollared)
    (hT : T.IsCollared) : LinkCobordism L₀ L₂ where
  carrier := stackCarrier S T
  IsPositiveFrame := stackPositive S T
  isCompact := (S.isCompact.image (contDiff_rescale_symm 0).continuous).union
    (T.isCompact.image (contDiff_rescale_symm 1).continuous)
  exists_chart := fun _ hp => exists_stackChart hS hT hp
  exists_form := exists_stackForm hS hT
  slice_zero := by
    refine ⟨?_, fun i s => ?_⟩
    · ext x
      rw [mem_ofPred_eq, mem_stackCarrier, or_iff_left fun h => ?_, rescale_apply, ← S.slice_zero.1]
      · norm_num
      · have h' := (time_upper h).1
        norm_num at h'
    · obtain ⟨w, hw, hpos⟩ := S.slice_zero.2 i s
      refine ⟨(w.1, w.2 / 2), by simpa using hw, Or.inl ?_⟩
      rw [rescale_apply, stretch_apply, stretch_apply]
      simpa [mul_div_cancel₀] using hpos
  slice_one := by
    refine ⟨?_, fun i s => ?_⟩
    · ext x
      rw [mem_ofPred_eq, mem_stackCarrier, or_iff_right fun h => ?_, rescale_apply, ← T.slice_one.1]
      · norm_num
      · have h' := (time_lower h).2
        norm_num at h'
    · obtain ⟨w, hw, hpos⟩ := T.slice_one.2 i s
      refine ⟨(w.1, w.2 / 2), by simpa using hw, Or.inr ?_⟩
      rw [rescale_apply, stretch_apply, stretch_apply]
      norm_num
      simpa [mul_div_cancel₀] using hpos

/-- The stack of collared cobordisms is collared. -/
theorem isCollared_stack (hS : S.IsCollared) (hT : T.IsCollared) :
    (stack S T hS hT).IsCollared := by
  obtain ⟨a, ha, hS'⟩ := hS
  obtain ⟨b, hb, hT'⟩ := hT
  refine ⟨min (min a b / 2) (1 / 4), lt_min (half_pos (lt_min ha hb)) (by norm_num), fun x t =>
    ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · show (x, t) ∈ stackCarrier S T ↔ _
    have h1 := ht.2.trans (min_le_left _ _)
    have h2 := ht.2.trans (min_le_right _ _)
    rw [mem_stackCarrier, or_iff_left fun h => by
      have := (time_upper h).1; dsimp at this; linarith]
    rw [rescale_apply]
    exact (hS' x _).1 ⟨by linarith [ht.1], by linarith [min_le_left a b]⟩
  · show (x, t) ∈ stackCarrier S T ↔ _
    have h1 := min_le_left (min a b / 2) (1 / 4)
    have h2 := min_le_right (min a b / 2) (1 / 4)
    rw [mem_stackCarrier, or_iff_right fun h => by
      have := (time_lower h).2; dsimp at this; linarith [ht.1]]
    rw [rescale_apply]
    exact (hT' x _).2 ⟨by linarith [ht.1, min_le_right a b], by linarith [ht.2]⟩

/-- At the middle time the stack is cut in the common link. -/
theorem isSliceAt_stack (hS : S.IsCollared) (hT : T.IsCollared) :
    (stack S T hS hT).IsSliceAt (1 / 2) L₁ := by
  obtain ⟨η, hη, -, hmem, -, -⟩ := exists_seam hS hT
  refine ⟨?_, fun i s => ?_⟩
  · ext x
    exact hmem (x, 1 / 2) ⟨by linarith, by linarith⟩
  · obtain ⟨w, hw, hpos⟩ := S.slice_one.2 i s
    refine ⟨(w.1, w.2 / 2), by simpa using hw, Or.inl ?_⟩
    rw [rescale_apply, stretch_apply, stretch_apply]
    norm_num
    simpa [mul_div_cancel₀] using hpos

end Canon.LinkCobordism
