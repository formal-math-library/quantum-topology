import Canon.Other.Proofs.Lemmas.Knot.PlaneMove.ArcSlots
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Stack
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Outside
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.ProductFrames
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Transplanting supported cobordisms

A cobordism supported over a disc, with two links that agree with its ends over the disc and with
each other outside, gives one cobordism between these links: the same over the disc and the
product outside. It is collared if the first is, and products go to products.

## Main results

* `LinkCobordism.IsSupportedOver.existsUnique_transplant`;
* `CollaredCobordism.exists_transplant`;
* `LinkCobordism.AgreesOver.isCollared`;
* `LinkCobordism.AgreesOver.eq_product`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

namespace LinkCobordism

open Product (form form_apply)

variable {L₀ L₁ X Y : Link} {S : LinkCobordism X Y} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r : ℝ}

/-- A positive multiple of the second vector keeps a frame positive. -/
theorem isPositiveFrame_smul_right {p u v : SpaceTime} (h : T.IsPositiveFrame p u v) {k : ℝ}
    (hk : 0 < k) : T.IsPositiveFrame p u (k • v) := by
  obtain ⟨f, -, -, -, hiff⟩ := T.exists_form
  obtain ⟨hp, hu, hv, hpos⟩ := (hiff p u v).1 h
  exact (hiff _ _ _).2 ⟨hp, hu, Submodule.smul_mem _ _ hv, by simpa using mul_pos hk hpos⟩

/-- A cobordism supported over a disc is transplanted into any two links that agree with its ends
over the disc and with each other outside, in one way; at the rim only points count. -/
theorem IsSupportedOver.existsUnique_transplant (hT : T.IsSupportedOver c r)
    (hX : L₀.AgreesOn X (openRoundDisc c r)) (hY : L₁.AgreesOn Y (openRoundDisc c r))
    (hmem : ∀ x : EuclideanSpace ℝ (Fin 3), (x 0, x 1) ∈ roundDisc c r →
      (x ∈ X.image ↔ x ∈ L₀.image))
    (hXY : X.AgreesOn Y (openRoundDisc c r)ᶜ) :
    ∃! S : LinkCobordism X Y, S.IsSupportedOver c r ∧ S.AgreesOver T c r := by
  obtain ⟨a, ⟨ha, har⟩, hout⟩ := hT.exists_agreeOff
  set O : Set SpaceTime := shadowPoint ⁻¹' openRoundDisc c r with hOdef
  set P : Set SpaceTime := X.image ×ˢ Icc (0 : ℝ) 1 with hPdef
  set W : Set SpaceTime := shadowPoint ⁻¹' (roundDisc c a)ᶜ with hWdef
  have hO : IsOpen O := isOpen_shadowPoint_preimage (isOpen_openRoundDisc c r)
  have hW : IsOpen W :=
    isOpen_shadowPoint_preimage (isCompact_roundDisc c a).isClosed.isOpen_compl
  have hWa : ∀ p, p ∈ W → shadowPoint p ∉ openRoundDisc c a :=
    fun p hp h => hp (le_of_lt (α := ℝ) h)
  have hcase : ∀ p, p ∈ O ∨ p ∈ W := fun p => by
    by_cases h : shadowPoint p ∈ roundDisc c a
    · exact Or.inl (roundDisc_subset_openRoundDisc_of_lt c ha.le har h)
    · exact Or.inr h
  have hframe : ∀ p u v, p ∈ O → shadowPoint p ∉ openRoundDisc c a →
      (T.IsPositiveFrame p u v ↔ Product.IsPositive X p u v) := fun p u v hp hpa =>
    (hout p u v trivial hpa).trans (hX.isPositive_iff (isOpen_openRoundDisc c r) hp u v).symm
  have hcarT : ∀ p, p ∈ O → shadowPoint p ∉ openRoundDisc c a → (p ∈ T.carrier ↔ p ∈ P) :=
    fun p hp hpa => mem_carrier_iff_of_frames (S := T) (T := product X)
      fun u v => hframe p u v hp hpa
  let C : Set SpaceTime := T.carrier ∩ O ∪ P ∩ Oᶜ
  let pos : SpaceTime → SpaceTime → SpaceTime → Prop := fun p u v =>
    p ∈ O ∧ T.IsPositiveFrame p u v ∨ p ∉ O ∧ Product.IsPositive X p u v
  have hposO : ∀ p u v, p ∈ O → (pos p u v ↔ T.IsPositiveFrame p u v) := fun p u v hp => by
    simp [pos, hp]
  have hposW : ∀ p u v, shadowPoint p ∉ openRoundDisc c a →
      (pos p u v ↔ Product.IsPositive X p u v) := fun p u v hp => by
    by_cases hpO : p ∈ O
    · exact (hposO p u v hpO).trans (hframe p u v hpO hp)
    · simp [pos, hpO]
  have hCa : ∀ p, shadowPoint p ∉ openRoundDisc c a → (p ∈ C ↔ p ∈ P) := fun p hp => by
    by_cases hpO : p ∈ O
    · simpa [C, hpO] using hcarT p hpO hp
    · simp [C, hpO]
  have hCO : C ∩ O = T.carrier ∩ O := by
    ext p
    simp +contextual [C]
  have hCW : C ∩ W = P ∩ W := Set.ext fun p => and_congr_left fun hp => hCa p (hWa p hp)
  have hspanO : ∀ p, p ∈ O → tangentSpan C p = tangentSpan T.carrier p :=
    fun p hp => tangentSpan_congr_open hO hp hCO
  have hspanW : ∀ p, p ∈ W → tangentSpan C p = tangentSpan P p :=
    fun p hp => tangentSpan_congr_open hW hp hCW
  have hOa : ∀ p, shadowPoint p ∈ roundDisc c a → p ∈ O := fun p hp =>
    roundDisc_subset_openRoundDisc_of_lt c ha.le har hp
  have hshadow : Continuous shadowPoint := by
    unfold shadowPoint
    fun_prop
  have hclT : ∀ ρ, IsClosed (shadowPoint ⁻¹' roundDisc c ρ) := fun ρ =>
    (isCompact_roundDisc c ρ).isClosed.preimage hshadow
  have hclP : ∀ ρ, IsClosed (shadowPoint ⁻¹' openRoundDisc c ρ)ᶜ := fun ρ =>
    (isOpen_shadowPoint_preimage (isOpen_openRoundDisc c ρ)).isClosed_compl
  have hC : IsCompact C := by
    have hPc : IsCompact P := X.isCompact_image.prod isCompact_Icc
    have e : C = T.carrier ∩ shadowPoint ⁻¹' roundDisc c a ∪
        P ∩ (shadowPoint ⁻¹' openRoundDisc c a)ᶜ := by
      ext p
      by_cases hp : shadowPoint p ∈ openRoundDisc c a
      · have hr : shadowPoint p ∈ roundDisc c a := le_of_lt (α := ℝ) hp
        have := hOa p hr
        simp [C, hp, hr, this]
      · rw [hCa p hp]
        refine ⟨fun h => Or.inr ⟨h, hp⟩, ?_⟩
        rintro (⟨h, hr⟩ | ⟨h, -⟩)
        exacts [(hcarT p (hOa p hr) hp).1 h, h]
    rw [e]
    exact (T.isCompact.inter_right (hclT a)).union (hPc.inter_right (hclP a))
  have hchart : ∀ p ∈ C, ∃ φ : OpenPartialHomeomorph SpaceTime (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ x ∈ φ.source, x.2 ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ φ x 0) ∧
      ∀ x ∈ φ.source, x ∈ C ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0 := by
    intro p hp
    obtain ⟨V, D, hV, hpV, hCV, φ, hpφ, h₁, h₂, h₃, h₄⟩ : ∃ V D : Set SpaceTime, IsOpen V ∧
        p ∈ V ∧ C ∩ V = D ∩ V ∧ ∃ φ : OpenPartialHomeomorph SpaceTime (EuclideanSpace ℝ (Fin 4)),
        p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
        (∀ x ∈ φ.source, x.2 ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ φ x 0) ∧
        ∀ x ∈ φ.source, x ∈ D ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0 := by
      rcases hcase p with hpO | hpW
      · exact ⟨O, _, hO, hpO, hCO, T.exists_chart p (hCO.subset ⟨hp, hpO⟩).1⟩
      · exact ⟨W, _, hW, hpW, hCW, Product.exists_productChart X (hCW.subset ⟨hp, hpW⟩).1⟩
    refine ⟨φ.restrOpen V hV, ⟨hpφ, hpV⟩, h₁.mono inter_subset_left, h₂.mono inter_subset_left,
      fun x hx => h₃ x hx.1, fun x hx => ?_⟩
    have hx' : x ∈ C ↔ x ∈ D := by
      have := Set.ext_iff.1 hCV x
      simpa [hx.2] using this
    exact hx'.trans (h₄ x hx.1)
  obtain ⟨f, hc, halt, hnd, hiff⟩ := T.exists_form
  obtain ⟨a₁, haa₁, ha₁r⟩ := exists_between har
  let β : SpaceTime → ℝ := fun p => Real.smoothTransition
    ((((shadowPoint p).1 - c.1) ^ 2 + ((shadowPoint p).2 - c.2) ^ 2 - a ^ 2) / (a₁ ^ 2 - a ^ 2))
  have hden : 0 < a₁ ^ 2 - a ^ 2 := sub_pos.2 (pow_lt_pow_left₀ haa₁ ha.le two_ne_zero)
  have hβc : Continuous β := by
    have := Real.smoothTransition.continuous
    simp only [β, shadowPoint]
    fun_prop
  have hβ₀ : ∀ p, shadowPoint p ∈ roundDisc c a → β p = 0 := fun p hp =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 hp) hden.le)
  have hβ₁ : ∀ p, shadowPoint p ∉ openRoundDisc c a₁ → β p = 1 := fun p hp =>
    Real.smoothTransition.one_of_one_le ((one_le_div hden).2 (by
      have : a₁ ^ 2 ≤ _ := not_lt.1 hp
      linarith))
  let g : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ := fun p =>
    (1 - β p) • f p + β p • form X p
  have hext : ∀ {G G' : SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ},
      (∀ u v, G u v = G' u v) → G = G' := fun h =>
    ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext (h u)
  have hg₀ : ∀ p, shadowPoint p ∈ roundDisc c a → g p = f p := fun p hp =>
    hext fun u v => by simp [g, hβ₀ p hp]
  have hg₁ : ∀ p, shadowPoint p ∉ openRoundDisc c a₁ → g p = form X p := fun p hp =>
    hext fun u v => by simp [g, hβ₁ p hp]
  have hgc : ContinuousOn g C := by
    refine continuousOn_clm_apply.2 fun u => continuousOn_clm_apply.2 fun v => ?_
    let A : Set SpaceTime := C ∩ shadowPoint ⁻¹' roundDisc c a
    let B : Set SpaceTime :=
      C ∩ ((shadowPoint ⁻¹' openRoundDisc c a)ᶜ ∩ shadowPoint ⁻¹' roundDisc c a₁)
    let D : Set SpaceTime := C ∩ (shadowPoint ⁻¹' openRoundDisc c a₁)ᶜ
    have hf : ContinuousOn (fun p => f p u v) T.carrier :=
      (hc.clm_apply continuousOn_const).clm_apply continuousOn_const
    have hF : ContinuousOn (fun p => form X p u v) P :=
      ((Product.continuousOn_form X).clm_apply continuousOn_const).clm_apply continuousOn_const
    have hA : ContinuousOn (fun p => g p u v) A :=
      (hf.mono fun p hp => (hCO.subset ⟨hp.1, hOa p hp.2⟩).1).congr fun p hp => by
        simp [hg₀ p hp.2]
    have hD : ContinuousOn (fun p => g p u v) D :=
      (hF.mono fun p hp => (hCa p fun h =>
        hp.2 (openRoundDisc_mono c ha.le haa₁.le h)).1 hp.1).congr fun p hp => by
          simp [hg₁ p hp.2]
    have hB : ContinuousOn (fun p => g p u v) B :=
      ((((continuous_const (y := (1 : ℝ))).sub hβc).continuousOn.mul (hf.mono fun p hp =>
        (hCO.subset ⟨hp.1, roundDisc_subset_openRoundDisc_of_lt c (ha.trans haa₁).le ha₁r
          hp.2.2⟩).1)).add (hβc.continuousOn.mul (hF.mono
            fun p hp => (hCa p hp.2.1).1 hp.1))).congr fun p hp => by simp [g]
    have hcl := hC.isClosed
    have hclA : IsClosed A := hcl.inter (hclT a)
    have hclB : IsClosed B := hcl.inter ((hclP a).inter (hclT a₁))
    refine ((hA.union_of_isClosed hB hclA hclB).union_of_isClosed hD (hclA.union hclB)
      (hcl.inter (hclP a₁))).mono fun p hp => ?_
    by_cases h₁ : shadowPoint p ∈ openRoundDisc c a₁
    · by_cases h₀ : shadowPoint p ∈ openRoundDisc c a
      · exact Or.inl (Or.inl ⟨hp, show shadowPoint p ∈ roundDisc c a from le_of_lt (α := ℝ) h₀⟩)
      · exact Or.inl (Or.inr ⟨hp, h₀,
          show shadowPoint p ∈ roundDisc c a₁ from le_of_lt (α := ℝ) h₁⟩)
    · exact Or.inr ⟨hp, h₁⟩
  have hgalt : ∀ p ∈ C, ∀ u, g p u u = 0 := fun p hp u => by
    by_cases hpO : p ∈ O
    · simp [g, halt p (hCO.subset ⟨hp, hpO⟩).1 u, form_apply]
    · simp [hg₁ p (fun h => hpO (openRoundDisc_mono c (ha.trans haa₁).le ha₁r.le h)),
        form_apply]
  have hkey : ∀ p ∈ C, ∀ u ∈ tangentSpan C p, ∀ v ∈ tangentSpan C p,
      (pos p u v ↔ 0 < g p u v) ∧ (LinearIndependent ℝ ![u, v] → g p u v ≠ 0) := by
    intro p hp u hu v hv
    by_cases hpa : shadowPoint p ∈ roundDisc c a
    · have hpO := hOa p hpa
      have hpT := (hCO.subset ⟨hp, hpO⟩).1
      rw [hspanO p hpO] at hu hv
      rw [hposO p u v hpO, hiff, hg₀ p hpa]
      exact ⟨⟨fun h => h.2.2.2, fun h => ⟨hpT, hu, hv, h⟩⟩, hnd p hpT u hu v hv⟩
    have hpW : p ∈ W := hpa
    have hpP := (hCW.subset ⟨hp, hpW⟩).1
    by_cases hpO : p ∈ O
    · have hpT := (hCO.subset ⟨hp, hpO⟩).1
      have hu' := hu; have hv' := hv
      rw [hspanO p hpO] at hu' hv'
      rw [hspanW p hpW] at hu hv
      have hsame : ∀ u' ∈ tangentSpan P p, ∀ v' ∈ tangentSpan P p,
          u' ∈ tangentSpan T.carrier p → v' ∈ tangentSpan T.carrier p →
          (0 < f p u' v' ↔ 0 < form X p u' v') := fun u' hu₁ v' hv₁ hu₂ hv₂ => by
        have h := hframe p u' v' hpO (hWa p hpW)
        rw [hiff] at h
        exact ⟨fun h' => (h.1 ⟨hpT, hu₂, hv₂, h'⟩).2.2.2,
          fun h' => (h.2 ⟨hpP, hu₁, hv₁, h'⟩).2.2.2⟩
      have h₁ := hsame u hu v hv hu' hv'
      have h₂ := hsame v hv u hu hv' hu'
      have hneg : f p v u = -f p u v := by
        have h3 := halt p hpT (u + v)
        simp [halt p hpT u, halt p hpT v] at h3
        linarith
      have hneg' : form X p v u = -form X p u v := by
        rw [form_apply, form_apply]
        ring
      rw [hneg, hneg', neg_pos, neg_pos] at h₂
      have hb₀ : 0 ≤ β p := Real.smoothTransition.nonneg _
      have hb₁ : β p ≤ 1 := Real.smoothTransition.le_one _
      have hg : g p u v = (1 - β p) * f p u v + β p * form X p u v := by simp [g]
      rw [hposO p u v hpO, hiff, hg]
      rcases lt_trichotomy (f p u v) 0 with hf | hf | hf
      · have hF := h₂.1 hf
        have : (1 - β p) * f p u v + β p * form X p u v < 0 := by
          rcases hb₀.lt_or_eq with hb | hb
          · nlinarith [mul_neg_of_pos_of_neg hb hF, mul_nonpos_of_nonneg_of_nonpos
              (sub_nonneg.2 hb₁) hf.le]
          · rw [← hb]; linarith
        exact ⟨⟨fun h => absurd h.2.2.2 hf.not_gt, fun h => absurd h this.not_gt⟩,
          fun _ => this.ne⟩
      · have hF : form X p u v = 0 := le_antisymm
          (le_of_not_gt fun h => (h₁.2 h).ne' hf) (le_of_not_gt fun h => (h₂.2 h).ne hf)
        exact ⟨by simp [hf, hF], fun hli => absurd hf (hnd p hpT u hu' v hv' hli)⟩
      · have hF := h₁.1 hf
        have : 0 < (1 - β p) * f p u v + β p * form X p u v := by
          rcases hb₀.lt_or_eq with hb | hb
          · nlinarith [mul_pos hb hF, mul_nonneg (sub_nonneg.2 hb₁) hf.le]
          · rw [← hb]; linarith
        exact ⟨⟨fun _ => this, fun _ => ⟨hpT, hu', hv', hf⟩⟩, fun _ => this.ne'⟩
    · rw [hspanW p hpW] at hu hv
      rw [hposW p u v (hWa p hpW),
        hg₁ p fun h => hpO (openRoundDisc_mono c (ha.trans haa₁).le ha₁r.le h)]
      exact ⟨⟨fun h => h.2.2.2, fun h => ⟨hpP, hu, hv, h⟩⟩, Product.form_ne_zero X hpP hu hv⟩
  have hposmem : ∀ p u v, pos p u v → p ∈ C ∧ u ∈ tangentSpan C p ∧ v ∈ tangentSpan C p := by
    intro p u v h
    rcases hcase p with hpO | hpW
    · have h' := (hposO p u v hpO).1 h
      obtain ⟨hu, hv⟩ := T.mem_tangentSpan_of_isPositiveFrame h'
      rw [hspanO p hpO]
      exact ⟨(hCO.symm.subset ⟨T.mem_carrier_of_isPositiveFrame h', hpO⟩).1, hu, hv⟩
    · obtain ⟨hpP, hu, hv, -⟩ := (hposW p u v (hWa p hpW)).1 h
      rw [hspanW p hpW]
      exact ⟨(hCW.symm.subset ⟨hpP, hpW⟩).1, hu, hv⟩
  have hside : ∀ (t : ℝ) (Z : Link) (M : Link), t ∈ Icc (0 : ℝ) 1 → T.IsSliceAt t M →
      M.AgreesOn Z (openRoundDisc c r) → X.AgreesOn Z (openRoundDisc c r)ᶜ →
      IsOrientedSlice C pos t Z := by
    intro t Z M ht hM hin hout'
    refine ⟨Set.ext fun x => ?_, fun i s => ?_⟩
    · by_cases hx : (x, t) ∈ O
      · exact (by simp [C, hx] : (x, t) ∈ C ↔ (x, t) ∈ T.carrier).trans
          ((Set.ext_iff.1 hM.1 x).trans (hin.mem_iff x hx).symm)
      · exact (by simp [C, hx, P, ht.1, ht.2] : (x, t) ∈ C ↔ x ∈ X.image).trans
          (hout'.mem_iff x hx).symm
    by_cases hx : (Z.curve i s, t) ∈ O
    · obtain ⟨j, u, he⟩ := M.exists_eq_curve ((hin.mem_iff _ hx).1 (Z.mem_image_curve i s))
      obtain ⟨k, hk, hd⟩ := hin.exists_pos_smul j u
        (show ((M.curve j u 0, M.curve j u 1) : ℝ × ℝ) ∈ _ by rw [he]; exact hx) i s he.symm
      obtain ⟨w, hw, hpos⟩ := hM.2 j u
      refine ⟨w, hw, (hposO _ _ _ hx).2 ?_⟩
      have := T.isPositiveFrame_smul_right hpos (inv_pos.2 hk)
      rwa [he, hd, show k⁻¹ • ((k • deriv (Z.curve i) s, (0 : ℝ)) : SpaceTime) =
        (deriv (Z.curve i) s, 0) by simp [inv_smul_smul₀ hk.ne']] at this
    · obtain ⟨j, u, he⟩ := X.exists_eq_curve ((hout'.mem_iff _ hx).1 (Z.mem_image_curve i s))
      obtain ⟨k, hk, hd⟩ := hout'.exists_pos_smul j u
        (show ((X.curve j u 0, X.curve j u 1) : ℝ × ℝ) ∈ _ by rw [he]; exact hx) i s he.symm
      obtain ⟨w, hw, hpos⟩ := (isSliceAt_product X ht).2 j u
      refine ⟨w, hw, Or.inr ⟨hx, ?_⟩⟩
      have := (product X).isPositiveFrame_smul_right hpos (inv_pos.2 hk)
      rwa [he, hd, show k⁻¹ • ((k • deriv (Z.curve i) s, (0 : ℝ)) : SpaceTime) =
        (deriv (Z.curve i) s, 0) by simp [inv_smul_smul₀ hk.ne']] at this
  have hXX : X.AgreesOn X (openRoundDisc c r)ᶜ :=
    agreesOn_of_frames (S := product X) (T := product X) (fun _ _ _ _ _ => Iff.rfl)
      (isSliceAt_product X (left_mem_Icc.2 zero_le_one))
      (isSliceAt_product X (left_mem_Icc.2 zero_le_one))
  let S₀ : LinkCobordism X Y :=
    { carrier := C
      IsPositiveFrame := pos
      isCompact := hC
      exists_chart := hchart
      exists_form := ⟨g, hgc, hgalt, fun p hp u hu v hv h => (hkey p hp u hu v hv).2 h,
        fun p u v => ⟨fun h =>
          let ⟨hp, hu, hv⟩ := hposmem p u v h
          ⟨hp, hu, hv, (hkey p hp u hu v hv).1.1 h⟩,
          fun ⟨hp, hu, hv, h⟩ => (hkey p hp u hu v hv).1.2 h⟩⟩
      slice_zero := hside 0 X L₀ (left_mem_Icc.2 zero_le_one) T.slice_zero hX hXX
      slice_one := hside 1 Y L₁ (right_mem_Icc.2 zero_le_one) T.slice_one hY hXY }
  have hS₀ : S₀.IsSupportedOver c r :=
    ⟨a, ⟨ha, har⟩, fun p hp => (hCa p hp).trans and_comm⟩
  have hS₁ : S₀.AgreesOver T c r := by
    refine ⟨fun p hp => ?_, fun p u v hp => hposO p u v hp⟩
    by_cases hpO : p ∈ O
    · exact Iff.trans (by simp [S₀, C, hpO]) Iff.rfl
    · have hpa : shadowPoint p ∉ openRoundDisc c a :=
        fun h => hpO (openRoundDisc_mono c ha.le har.le h)
      refine (hCa p hpa).trans (Iff.trans ?_
        (mem_carrier_iff_of_frames (S := T) (T := product L₀)
          fun u v => hout p u v trivial hpa).symm)
      exact and_congr_left fun _ => hmem p.1 hp
  exact ⟨S₀, ⟨hS₀, hS₁⟩,
    fun S hS => hS.1.eq_of_agreesOver hS₀ (hS.2.trans hS₁.symm)⟩

/-- A cobordism that agrees over the disc with a collared one, both supported, is collared. -/
theorem AgreesOver.isCollared (h : S.AgreesOver T c r) (hS : S.IsSupportedOver c r)
    (hTc : T.IsCollared) : S.IsCollared := by
  obtain ⟨ε, hε, hT⟩ := hTc
  obtain ⟨a, ⟨ha, har⟩, hcar⟩ := hS
  refine ⟨min ε 1, lt_min hε one_pos, fun x t => ?_⟩
  by_cases hx : shadowPoint (x, t) ∈ openRoundDisc c r
  · have hend : ∀ τ : ℝ, shadowPoint (x, τ) ∈ openRoundDisc c r := fun _ => hx
    have h₀ : x ∈ X.image ↔ x ∈ L₀.image := (Set.ext_iff.1 S.slice_zero.1 x).symm.trans
      ((h.mem_iff (x, 0) (le_of_lt (α := ℝ) (hend 0))).trans (Set.ext_iff.1 T.slice_zero.1 x))
    have h₁ : x ∈ Y.image ↔ x ∈ L₁.image := (Set.ext_iff.1 S.slice_one.1 x).symm.trans
      ((h.mem_iff (x, 1) (le_of_lt (α := ℝ) (hend 1))).trans (Set.ext_iff.1 T.slice_one.1 x))
    rw [h.mem_iff (x, t) (le_of_lt (α := ℝ) hx), h₀, h₁]
    exact ⟨fun ht => (hT x t).1 ⟨ht.1, ht.2.trans (min_le_left _ _)⟩,
      fun ht => (hT x t).2 ⟨by linarith [ht.1, min_le_left ε 1], ht.2⟩⟩
  · have hxa : ∀ τ : ℝ, shadowPoint (x, τ) ∉ openRoundDisc c a := fun _ hmem =>
      hx (openRoundDisc_mono c ha.le har.le hmem)
    have h₁ : x ∈ Y.image ↔ x ∈ X.image := by
      rw [← S.slice_one.1, mem_ofPred_eq, hcar (x, 1) (hxa 1)]
      simp
    rw [hcar (x, t) (hxa t), h₁]
    exact ⟨fun ht => and_iff_right ⟨ht.1, by linarith [ht.2, min_le_right ε 1]⟩,
      fun ht => and_iff_right ⟨by linarith [ht.1, min_le_right ε 1], ht.2⟩⟩

/-- The product is supported over every disc. -/
theorem isSupportedOver_product (L : Link) (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    (product L).IsSupportedOver c r :=
  ⟨r / 2, ⟨half_pos hr, half_lt_self hr⟩, fun _ _ => and_comm⟩

/-- A supported cobordism from a link to itself that agrees over the disc with a product is the
product. -/
theorem AgreesOver.eq_product {S : LinkCobordism X X} (h : S.AgreesOver (product L₀) c r)
    (hS : S.IsSupportedOver c r) : S = product X := by
  have hr : 0 < r := by
    obtain ⟨a, ha, -⟩ := hS
    linarith [ha.1, ha.2]
  have hag : X.AgreesOn L₀ (openRoundDisc c r) :=
    h.agreesOn_slice S.slice_zero (isSliceAt_product L₀ (left_mem_Icc.2 zero_le_one))
  refine hS.eq_of_agreesOver (isSupportedOver_product X c hr) ⟨fun p hp => ?_, fun p u v hp => ?_⟩
  · refine (h.mem_iff p hp).trans (and_congr_left fun _ => ?_)
    have hzero := h.mem_iff (p.1, 0) hp
    rw [show (p.1, (0 : ℝ)) ∈ S.carrier ↔ p.1 ∈ X.image from Set.ext_iff.1 S.slice_zero.1 p.1]
      at hzero
    exact Iff.trans (by simp [product]) hzero.symm
  · exact (h.isPositiveFrame_iff p u v hp).trans
      (hag.isPositive_iff (isOpen_openRoundDisc c r) hp u v)

end LinkCobordism

/-- A collared cobordism supported over a disc is transplanted into any two links that agree with
its ends over the disc and with each other outside. -/
theorem CollaredCobordism.exists_transplant {L₀ L₁ M₀ M₁ : Link} {c : ℝ × ℝ} {r : ℝ}
    (T : CollaredCobordism M₀ M₁) (hT : T.IsSupportedOver c r)
    (h₀ : M₀.AgreesOn L₀ (roundDisc c r)) (h₁ : M₁.AgreesOn L₁ (roundDisc c r))
    (hout : L₀.AgreesOn L₁ (openRoundDisc c r)ᶜ) :
    ∃ S : CollaredCobordism L₀ L₁, S.IsSupportedOver c r ∧
      S.toLinkCobordism.AgreesOver T.toLinkCobordism c r :=
  let ⟨S, hS, _⟩ := hT.existsUnique_transplant (h₀.mono fun _ hx => le_of_lt (α := ℝ) hx)
    (h₁.mono fun _ hx => le_of_lt (α := ℝ) hx) h₀.mem_iff hout
  ⟨⟨S, hS.2.isCollared hS.1 T.isCollared⟩, hS⟩

end Canon

end
