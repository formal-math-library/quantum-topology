/-
Isotopies of Kirby tangles side by side.
-/
import Canon.Lemmas.StatementNotions.KirbyIsotopy

/-!
# Isotopies of Kirby tangles side by side

Two Kirby tangles that stand side by side can be moved independently of each other, by isotopies
with free ends.  The wall between their boxes moves in the course of time.

## Main definitions

* `StatementNotions.KirbyTangle.AreBeside`: a Kirby tangle that consists of two others, side by side.

## Main results

* `StatementNotions.KirbyTangle.AreBeside.freeEndIsotopic`: Kirby tangles side by side are isotopic
  with free ends if their two parts are.
-/

open Function Set TangleB
open scoped ContDiff

noncomputable section

namespace StatementNotions.KirbyTangle

variable {a c m a₁ c₁ m₁ a₂ c₂ m₂ : ℕ}

/-! ### Stretched boxes -/

/-- The Kirby tangle `K` in its box stretched by the factors `r` and `t`. -/
def scaleBox (K : KirbyTangle a c m) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) : KirbyTangle a c m :=
  K.rescale (FramedTangleB.isIncrDiffeo_const_mul hr) (FramedTangleB.isIncrDiffeo_const_mul ht)
    (mul_zero r) (mul_zero t)

theorem IsRescaling.freeEndIsotopic {K K' : KirbyTangle a c m} (h : K.IsRescaling K') :
    K.FreeEndIsotopic K' :=
  ⟨K', fun _ => K', h, ⟨FramedTangleB.isSmoothFamily_const _,
    fun i => (K'.areSpanningDisks.1 i).comp contDiff_snd⟩, .refl _, .refl _⟩

theorem freeEndIsotopic_scaleBox (K : KirbyTangle a c m) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    K.FreeEndIsotopic (K.scaleBox hr ht) :=
  (K.isRescaling_rescale _ _ _ _).freeEndIsotopic

theorem isReparam_scaleBox_scaleBox (K : KirbyTangle a c m) {r t r' t' r'' t'' : ℝ} (hr : 0 < r)
    (ht : 0 < t) (hr' : 0 < r') (ht' : 0 < t') (hr'' : 0 < r'') (ht'' : 0 < t'')
    (e : r' * r = r'') (e' : t' * t = t'') :
    ((K.scaleBox hr ht).scaleBox hr' ht').IsReparam (K.scaleBox hr'' ht'') := by
  subst e e'
  exact isReparam_iff.2 ⟨isReparam_of_eqOn (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm
    (fun _ _ _ => Prod.ext (mul_assoc _ _ _) (Prod.ext rfl (mul_assoc _ _ _)))
    fun _ _ => Prod.ext (mul_assoc _ _ _) (Prod.ext rfl (mul_assoc _ _ _)),
    congrArg range (funext₂ fun _ _ =>
      Prod.ext (mul_assoc _ _ _).symm (Prod.ext rfl (mul_assoc _ _ _).symm))⟩

/-- The Kirby tangle `K` in the box of width and height one. -/
def unitBox (K : KirbyTangle a c m) : KirbyTangle a c m :=
  K.scaleBox (inv_pos.2 K.width_pos) (inv_pos.2 K.height_pos)

/-! ### Two Kirby tangles side by side -/

/-- The Kirby tangle `K` consists of `K₁` and of `K₂` on its right. -/
def AreBeside (K₁ : KirbyTangle a₁ c₁ m₁) (K₂ : KirbyTangle a₂ c₂ m₂) (K : KirbyTangle a c m) :
    Prop :=
  K₁.toTangleB.IsTensor K₂.toTangleB K.toTangleB ∧
    range K.disk = range K₁.disk ∪ (fun Δ w => Δ w + (K₁.width, 0, 0)) '' range K₂.disk

variable {K₁ P₁ : KirbyTangle a₁ c₁ m₁} {K₂ P₂ : KirbyTangle a₂ c₂ m₂} {K P : KirbyTangle a c m}

theorem areBeside_juxtapose (K₁ : KirbyTangle a₁ c₁ m₁) (K₂ : KirbyTangle a₂ c₂ m₂)
    (h : K₁.height = K₂.height) :
    AreBeside K₁ K₂ (juxtapose (FramedTangleB.isTensor_tensor K₁.toFramedTangleB
      K₂.toFramedTangleB h)) :=
  ⟨(FramedTangleB.isTensor_tensor _ _ h).1, range_disk_juxtapose _⟩

theorem AreBeside.isReparam (h : AreBeside K₁ K₂ K) (h' : AreBeside P₁ P₂ P)
    (h₁ : K₁.IsReparam P₁) (h₂ : K₂.IsReparam P₂) : K.IsReparam P :=
  isReparam_iff.2 ⟨h.1.isReparam h'.1 h₁.1.toTangleB h₂.1.toTangleB, by
    rw [h.2, h'.2, h₁.2, h₂.2, h₁.1.toTangleB.width_eq]⟩

theorem AreBeside.scaleBox (h : AreBeside K₁ K₂ K) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    AreBeside (K₁.scaleBox hr ht) (K₂.scaleBox hr ht) (K.scaleBox hr ht) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, hd⟩ := h
  have hw : (K₁.scaleBox hr ht).width = r * K₁.width := rfl
  refine ⟨⟨congrArg (t * ·) h1, congrArg (t * ·) h2, (congrArg (r * ·) h3).trans (mul_add _ _ _),
    ?_⟩, ?_⟩
  · have e : ∀ {a c m : ℕ} (K : KirbyTangle a c m), (K.scaleBox hr ht).orientedCarrier =
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => ((r * q.1.1, q.1.2.1, t * q.1.2.2),
          (r * q.2.1, q.2.2.1, t * q.2.2.2))) '' K.orientedCarrier := fun K => by
      refine (K.toTangleB.orientedCarrier_rescale (FramedTangleB.isIncrDiffeo_const_mul hr)
        (FramedTangleB.isIncrDiffeo_const_mul ht) (mul_zero r) (mul_zero t)).trans
        (image_congr fun q _ => ?_)
      simp
    rw [e, e, e, h4, image_union, image_image, image_image, hw]
    exact congrArg _ (image_congr fun q _ => by simp [mul_add])
  · have e : ∀ {a c m : ℕ} (K : KirbyTangle a c m), range (K.scaleBox hr ht).disk =
        (fun Δ w => (r * (Δ w).1, (Δ w).2.1, t * (Δ w).2.2)) '' range K.disk :=
      fun K => range_comp (fun (Δ : ℂ → ℝ × ℝ × ℝ) w => (r * (Δ w).1, (Δ w).2.1, t * (Δ w).2.2)) _
    rw [e, e, e, hd, image_union, image_image, image_image, hw]
    exact congrArg _ (image_congr fun q _ => by simp [mul_add])

/-- The numbers of components of Kirby tangles side by side. -/
theorem AreBeside.eq_add (h : AreBeside K₁ K₂ K) : a = a₁ + a₂ ∧ c = c₁ + c₂ ∧ m = m₁ + m₂ := by
  have h' := areBeside_juxtapose K₁ K₂ h.1.height_eq
  obtain ⟨hw, hh, hc⟩ := h.1.unique h'.1
  have hi : ∀ {a c m : ℕ} (K : KirbyTangle a c m), Injective K.disk := fun K i j e =>
    (K.areSpanningDisks.2.1 i j 0 (by simp) 0 (by simp) (congrFun e 0)).1
  obtain ⟨ha, hc⟩ := eq_and_eq_of_carrier_eq hw hh (by
    rw [← image_fst_orientedCarrier, ← image_fst_orientedCarrier, hc])
  exact ⟨ha, hc, Fin.equiv_iff_eq.1 ⟨(Equiv.ofInjective _ (hi K)).trans
    ((Equiv.setCongr (h.2.trans h'.2.symm)).trans (Equiv.ofInjective _ (hi _)).symm)⟩⟩

/-! ### Isotopies -/

/-- Smooth families of Kirby tangles in the unit box, side by side, with a moving wall. -/
theorem exists_isSmoothFamily_beside {T₁ : ℝ → KirbyTangle a₁ c₁ m₁} {T₂ : ℝ → KirbyTangle a₂ c₂ m₂}
    (hT₁ : IsSmoothFamily T₁) (hT₂ : IsSmoothFamily T₂) (hw₁ : ∀ s, (T₁ s).width = 1)
    (hw₂ : ∀ s, (T₂ s).width = 1) (hh : ∀ s, (T₁ s).height = (T₂ s).height) {u v : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hu' : ∀ s, 0 < u s) (hv' : ∀ s, 0 < v s)
    (huv : ∀ s, u s + v s = 1) :
    ∃ T : ℝ → KirbyTangle (a₁ + a₂) (c₁ + c₂) (m₁ + m₂), IsSmoothFamily T ∧ ∀ s,
      AreBeside ((T₁ s).scaleBox (hu' s) one_pos) ((T₂ s).scaleBox (hv' s) one_pos) (T s) := by
  let S := fun s => juxtapose (FramedTangleB.isTensor_tensor
    ((T₁ s).scaleBox (hu' s) one_pos).toFramedTangleB
    ((T₂ s).scaleBox (hv' s) one_pos).toFramedTangleB (congrArg (1 * ·) (hh s)))
  have hW : ContDiff ℝ ∞ fun s => (T₁ s).width := by
    simpa only [hw₁] using contDiff_const
  have h : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n₁ n₂ : ℕ}
      (F₁ : ℝ → Fin n₁ → E → ℝ × ℝ × ℝ) (F₂ : ℝ → Fin n₂ → E → ℝ × ℝ × ℝ),
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × E => F₁ p.1 i p.2) →
        (∀ i, ContDiff ℝ ∞ fun p : ℝ × E => F₂ p.1 i p.2) → ∀ i, ContDiff ℝ ∞ fun p : ℝ × E =>
          Fin.append (fun i x => (u p.1 * (F₁ p.1 i x).1, (F₁ p.1 i x).2.1, 1 * (F₁ p.1 i x).2.2))
            (fun i x => (v p.1 * (F₂ p.1 i x).1, (F₂ p.1 i x).2.1, 1 * (F₂ p.1 i x).2.2) +
              (u p.1 * (T₁ p.1).width, 0, 0)) i p.2 := fun {E} _ _ n₁ n₂ F₁ F₂ h₁ h₂ i => by
    have hs : ∀ {ρ : ℝ → ℝ} {γ : ℝ × E → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ γ →
        ContDiff ℝ ∞ fun p : ℝ × E => (ρ p.1 * (γ p).1, (γ p).2.1, 1 * (γ p).2.2) :=
      fun hρ hγ => ((hρ.comp contDiff_fst).mul hγ.fst).prodMk
        (hγ.snd.fst.prodMk (contDiff_const.mul hγ.snd.snd))
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hs hu (h₁ i)
    | right i =>
      simp only [Fin.append_right]
      exact (hs hv (h₂ i)).add (((hu.mul hW).comp contDiff_fst).prodMk contDiff_const)
  refine ⟨fun s => ofTangle (S s).toTangleB (S s).disk ⟨S s, 1, .refl _, fun _ => rfl⟩,
    isSmoothFamily_ofTangle _ (.of_forall (fun s => ?_) (fun s => ?_)
      (h (fun s => (T₁ s).arc) (fun s => (T₂ s).arc) hT₁.1.1.contDiff_arc hT₂.1.1.contDiff_arc)
      (h (fun s => (T₁ s).circle) (fun s => (T₂ s).circle) hT₁.1.1.contDiff_circle
        hT₂.1.1.contDiff_circle))
      (h (fun s => (T₁ s).disk) (fun s => (T₂ s).disk) hT₁.2 hT₂.2),
    fun s => areBeside_juxtapose _ _ (congrArg (1 * ·) (hh s))⟩
  · have e : ∀ s, (S s).width = 1 := fun s =>
      (congrArg₂ (u s * · + v s * ·) (hw₁ s) (hw₂ s)).trans (by simp [huv])
    exact (e s).trans (e 0).symm
  · exact congrArg (1 * ·) (hT₁.1.1.height_eq s 0)

theorem AreBeside.isReparam_unitBox (h : AreBeside K₁ K₂ K) (h₁ : K₁.unitBox.IsReparam P₁)
    (h₂ : K₂.unitBox.IsReparam P₂) {u v : ℝ} {hu : 0 < u} {hv : 0 < v}
    (hP : AreBeside (P₁.scaleBox hu one_pos) (P₂.scaleBox hv one_pos) P)
    (eu : u * K.width = K₁.width) (ev : v * K.width = K₂.width) : K.unitBox.IsReparam P := by
  have e : ∀ {a c m : ℕ} {L Q : KirbyTangle a c m} {r : ℝ} {hr : 0 < r}, L.unitBox.IsReparam Q →
      r * K.width = L.width → L.height = K.height →
        (L.scaleBox (inv_pos.2 K.width_pos) (inv_pos.2 K.height_pos)).IsReparam
          (Q.scaleBox hr one_pos) := fun {a c m L Q r hr} h er eh =>
    (isReparam_scaleBox_scaleBox L _ _ hr one_pos _ _
      (by rw [← er, mul_inv, mul_inv_cancel_left₀ hr.ne']) (by rw [one_mul, eh])).symm.trans
        (h.rescale _ _ _ _)
  exact (h.scaleBox _ _).isReparam hP (e h₁ eu h.1.height_left.symm)
    (e h₂ ev (h.1.height_eq.symm.trans h.1.height_left.symm))

/-- **Kirby tangles side by side** are isotopic with free ends if their two parts are. -/
theorem AreBeside.freeEndIsotopic (h : AreBeside K₁ K₂ K) (hP : AreBeside P₁ P₂ P)
    (h₁ : K₁.FreeEndIsotopic P₁) (h₂ : K₂.FreeEndIsotopic P₂) : K.FreeEndIsotopic P := by
  obtain ⟨rfl, rfl, rfl⟩ := h.eq_add
  -- the two isotopies in the unit box
  have key : ∀ {a c m : ℕ} {K P : KirbyTangle a c m}, K.FreeEndIsotopic P →
      ∃ T : ℝ → KirbyTangle a c m, IsSmoothFamily T ∧ K.unitBox.IsReparam (T 0) ∧
        (T 1).IsReparam P.unitBox ∧ (∀ s, (T s).width = 1) ∧ ∀ s, (T s).height = 1 :=
    fun {a c m K P} h => by
      have hw : ∀ K : KirbyTangle a c m, K.unitBox.width = 1 :=
        fun K => inv_mul_cancel₀ K.width_pos.ne'
      have hh : ∀ K : KirbyTangle a c m, K.unitBox.height = 1 :=
        fun K => inv_mul_cancel₀ K.height_pos.ne'
      obtain ⟨T, hT, h0, h1⟩ := (((K.freeEndIsotopic_scaleBox _ _).symm.trans h).trans
        (P.freeEndIsotopic_scaleBox _ _)).exists_isSmoothFamily ((hw K).trans (hw P).symm)
          ((hh K).trans (hh P).symm)
      exact ⟨T, hT, h0, h1,
        fun s => (hT.1.1.width_eq s 0).trans (h0.1.toTangleB.width_eq.symm.trans (hw K)),
        fun s => (hT.1.1.height_eq s 0).trans (h0.1.toTangleB.height_eq.symm.trans (hh K))⟩
  obtain ⟨T₁, i₁, s₁, e₁, w₁, l₁⟩ := key h₁
  obtain ⟨T₂, i₂, s₂, e₂, w₂, l₂⟩ := key h₂
  -- the wall between them
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ → ℝ → ℝ, ρ = fun x y s =>
    (1 - s.smoothTransition) * x + s.smoothTransition * y := ⟨_, rfl⟩
  have hρ' : ∀ x y, ContDiff ℝ ∞ (ρ x y) := fun x y => by
    rw [hρ]
    exact ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
      (Real.smoothTransition.contDiff.mul contDiff_const)
  have hpos : ∀ {x y}, 0 < x → 0 < y → ∀ s, 0 < ρ x y s := fun {x y} hx hy s => by
    rw [hρ]
    exact convex_Ioi (0 : ℝ) hx hy (sub_nonneg.2 (Real.smoothTransition.le_one s))
      (Real.smoothTransition.nonneg s) (sub_add_cancel _ _)
  have hK := K.width_pos
  have hP' := P.width_pos
  obtain ⟨T, hT, hb⟩ := exists_isSmoothFamily_beside i₁ i₂ w₁ w₂
    (fun s => (l₁ s).trans (l₂ s).symm) (hρ' (K₁.width / K.width) (P₁.width / P.width))
    (hρ' (K₂.width / K.width) (P₂.width / P.width))
    (hpos (div_pos K₁.width_pos hK) (div_pos P₁.width_pos hP'))
    (hpos (div_pos K₂.width_pos hK) (div_pos P₂.width_pos hP')) fun s => by
      have h1 : K₁.width / K.width + K₂.width / K.width = 1 := by
        rw [← add_div, ← h.1.width_eq, div_self hK.ne']
      have h2 : P₁.width / P.width + P₂.width / P.width = 1 := by
        rw [← add_div, ← hP.1.width_eq, div_self hP'.ne']
      rw [hρ]
      linear_combination (1 - s.smoothTransition) * h1 + s.smoothTransition * h2
  exact (K.freeEndIsotopic_scaleBox _ _).trans (.trans ⟨_, T, KirbyDrawing.isRescaling_refl _, hT,
    h.isReparam_unitBox s₁ s₂ (hb 0) (by simp [hρ, hK.ne']) (by simp [hρ, hK.ne']),
    (hP.isReparam_unitBox e₁.symm e₂.symm (hb 1) (by simp [hρ, hP'.ne'])
      (by simp [hρ, hP'.ne'])).symm⟩ (P.freeEndIsotopic_scaleBox _ _).symm)

end StatementNotions.KirbyTangle

end
