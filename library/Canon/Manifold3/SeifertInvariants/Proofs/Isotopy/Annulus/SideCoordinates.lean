/-
Coordinates on the boundaries of the two sides of an annulus over a fibred boundary torus.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Annulus.CirclePoints
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Parallel.Product

/-!
# Coordinates from a fibred boundary torus

The boundary torus of the solid torus is given coordinates whose circles `{u} × S¹` contain the
ends of an annulus. After a change of the first coordinate the ends are on the levels `± 1` and
a side of the annulus is the upper half, and the boundary torus of the other side gets coordinates
whose circles are those of the old coordinates and the circles of the annulus.

## Main results

* `Manifold3.SeifertIsotopy.IsAnnulusSide.exists_levels_of_slices`
* `Manifold3.SeifertIsotopy.IsAnnulusSide.exists_oppositeParam`
-/

noncomputable section

open Set Function Topology Metric Real
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

open Canon Canon.CompanionTorus

namespace IsAnnulusSide

variable {c : C((Circle × I) × ℝ, SolidTorus)} {W : Set SolidTorus} {w : ℤ}

/-- **Levels from slices.** Coordinates in which the ends of the annulus lie in circles `{u} × S¹`
give levels: the second coordinate is a homeomorphic function of the old first one. -/
theorem exists_levels_of_slices (h : IsAnnulusSide c W w) (Φ : Torus ≃ₜ Torus) (u : Bool → Circle)
    (hu : ∀ b z, (Φ (h.endPoint b z 0)).1 = u b) :
    ∃ (Ψ : Torus ≃ₜ Torus) (μ : Bool → Circle ≃ₜ Circle) (ρ : Circle ≃ₜ Circle),
      (∀ b z, Ψ (h.endPoint b z 0) = (μ b z, if b then Circle.exp π else 1)) ∧
      (∀ x, SolidTorus.boundaryMap x ∈ W ↔ 0 ≤ ((Ψ x).2 : ℂ).im) ∧
      ∀ x, Ψ x = ((Φ x).2, ρ (Φ x).1) := by
  have hend := h.isOpenEmbedding_endPoint
  let μ₀ : Bool → Circle → Circle := fun b z => (Φ (h.endPoint b z 0)).2
  have hμc : ∀ b, Continuous (μ₀ b) := fun b => continuous_snd.comp (Φ.continuous.comp
    (hend.continuous.comp (by fun_prop : Continuous fun z : Circle => ((b, z), (0 : ℝ)))))
  have hμi : ∀ b, Injective (μ₀ b) := fun b z z' he => congrArg (fun p => p.1.2) (hend.injective
    (a₁ := ((b, z), 0)) (a₂ := ((b, z'), 0))
    (Φ.injective (Prod.ext ((hu b z).trans (hu b z').symm) he)))
  let μ : Bool → Circle ≃ₜ Circle := fun b => (hμc b).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨hμi b, surjective_of_injective_circle (hμc b) (hμi b)⟩)
  have hne : u false ≠ u true := fun heq => by
    obtain ⟨z, hz⟩ := (μ true).surjective (μ false 1)
    have := hend.injective (a₁ := ((true, z), 0)) (a₂ := ((false, 1), 0))
      (Φ.injective (Prod.ext ((hu true z).trans (heq.symm.trans (hu false 1).symm)) hz))
    simp at this
  obtain ⟨ρ, hρ0, hρ1⟩ := exists_homeomorph_circle_apply hne
  have hlev : ∀ ρ' : Circle ≃ₜ Circle, ρ' (u false) = 1 → ρ' (u true) = Circle.exp π → ∀ b z,
      (Φ.trans ((Homeomorph.prodComm _ _).trans ((Homeomorph.refl Circle).prodCongr ρ')))
        (h.endPoint b z 0) = (μ b z, if b then Circle.exp π else 1) := fun ρ' h0 h1 b z => by
    refine Prod.ext rfl ?_
    show ρ' (Φ (h.endPoint b z 0)).1 = _
    rw [hu]
    cases b
    exacts [h0, h1]
  rcases h.mem_iff_im _ μ (hlev ρ hρ0 hρ1) with hW | hW
  · exact ⟨_, μ, ρ, hlev ρ hρ0 hρ1, hW, fun _ => rfl⟩
  have hpi : (Circle.exp π)⁻¹ = Circle.exp π := inv_eq_of_mul_eq_one_right (by
    rw [← Circle.exp_add, show π + π = 2 * π by ring, Circle.exp_two_pi])
  let ρ' : Circle ≃ₜ Circle := ρ.trans (Homeomorph.inv Circle)
  refine ⟨_, μ, ρ', hlev ρ' (by simp [ρ', hρ0]) (by simp [ρ', hρ1, hpi]), fun x => ?_,
    fun _ => rfl⟩
  rw [hW]
  simp [ρ']

/-- **The boundary torus of the other side**, with the levels in it and the circles of the
annulus as the circles `S¹ × {v}`. -/
theorem exists_oppositeParam (h : IsAnnulusSide c W w) (Ψ : Torus ≃ₜ Torus)
    (μ : Bool → Circle ≃ₜ Circle)
    (hΨμ : ∀ b z, Ψ (h.endPoint b z 0) = (μ b z, if b then Circle.exp π else 1))
    (hΨW : ∀ x, SolidTorus.boundaryMap x ∈ W ↔ 0 ≤ ((Ψ x).2 : ℂ).im) :
    ∃ B : C(Torus, SolidTorus), Injective B ∧
      range B = {x | x ∈ (W \ range fun a => c (a, 0))ᶜ ∧
        ((∃ a, x = c (a, 0)) ∨ ‖(x.2 : ℂ)‖ = 1)} ∧
      (∀ v : Circle, 0 ≤ (v : ℂ).im → ∃ s : I, ∀ z, B (z, v) = c ((z, s), 0)) ∧
      ∀ v : Circle, (v : ℂ).im ≤ 0 → ∀ z, ∃ y, B (z, v) = SolidTorus.boundaryMap y ∧
        (Ψ y).2 = v := by
  classical
  obtain ⟨-, -, -, -, K, -, -, -, hKc, hKb, hK0, hK1⟩ := h.exists_levelFamily Ψ μ hΨμ
  have hπ := Real.pi_pos
  let sp : Circle → I := fun v => ⟨Real.arccos (v : ℂ).re / π,
    div_nonneg (Real.arccos_nonneg _) hπ.le, div_le_one_of_le₀ (Real.arccos_le_pi _) hπ.le⟩
  have hspc : Continuous sp := by fun_prop
  have hre : ∀ v : Circle, (v : ℂ).re * (v : ℂ).re + (v : ℂ).im * (v : ℂ).im = 1 := fun v => by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  have hrange : ∀ v : Circle, -1 ≤ (v : ℂ).re ∧ (v : ℂ).re ≤ 1 := fun v => by
    constructor <;> nlinarith [hre v, mul_self_nonneg (v : ℂ).im]
  have hspre : ∀ v, Real.cos (π * sp v) = (v : ℂ).re := fun v => by
    show Real.cos (π * (Real.arccos _ / π)) = _
    rw [mul_div_cancel₀ _ hπ.ne', Real.cos_arccos (hrange v).1 (hrange v).2]
  -- the ends of the half circles
  have hends : ∀ v : Circle, (v : ℂ).im = 0 →
      (sp v = 0 ∧ v = 1) ∨ (sp v = 1 ∧ v = Circle.exp π) := fun v hv => by
    have hr := hre v
    rw [hv, mul_zero, add_zero] at hr
    rcases mul_self_eq_one_iff.1 hr with e | e
    · exact Or.inl ⟨Subtype.ext (by simp [sp, e]),
        Circle.ext (Complex.ext (by simp [e]) (by simp [hv]))⟩
    · exact Or.inr ⟨Subtype.ext (by simp [sp, e, hπ.ne']),
        Circle.ext (Complex.ext (by simp [e]) (by simp [hv]))⟩
  let low : Torus → Torus := fun x => Ψ.symm (K (sp x.2) x.1, x.2)
  have hlowc : Continuous low := Ψ.symm.continuous.comp
    ((hKc.comp (((continuous_subtype_val.comp hspc).comp continuous_snd).prodMk
      continuous_fst)).prodMk continuous_snd)
  have hbd : Continuous SolidTorus.boundaryMap := by unfold SolidTorus.boundaryMap; fun_prop
  let pt : Torus → SolidTorus := fun x =>
    if 0 ≤ (x.2 : ℂ).im then c ((x.1, sp x.2), 0) else SolidTorus.boundaryMap (low x)
  have hagree : ∀ x : Torus, (x.2 : ℂ).im = 0 →
      SolidTorus.boundaryMap (low x) = c ((x.1, sp x.2), 0) := fun x hx => by
    rcases hends x.2 hx with ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [e]
      refine Eq.trans (congrArg SolidTorus.boundaryMap (?_ : low x = h.endPoint false x.1 0))
        (h.boundaryMap_endPoint false x.1 0)
      refine Ψ.symm_apply_eq.2 ?_
      rw [hΨμ, e, e', Icc.coe_zero, hK0]
      rfl
    · rw [e]
      refine Eq.trans (congrArg SolidTorus.boundaryMap (?_ : low x = h.endPoint true x.1 0))
        (h.boundaryMap_endPoint true x.1 0)
      refine Ψ.symm_apply_eq.2 ?_
      rw [hΨμ, e, e', Icc.coe_one, hK1]
      rfl
  have hlow : ∀ x : Torus, (x.2 : ℂ).im ≤ 0 → pt x = SolidTorus.boundaryMap (low x) :=
    fun x hx => by
    simp only [pt]
    split_ifs with h0
    exacts [(hagree x (le_antisymm hx h0)).symm, rfl]
  have hptc : Continuous pt := by
    have him : Continuous fun x : Torus => (x.2 : ℂ).im := by fun_prop
    rw [← continuousOn_univ, show (univ : Set Torus) = {x | 0 ≤ (x.2 : ℂ).im} ∪
      {x | (x.2 : ℂ).im ≤ 0} from (eq_univ_of_forall fun x : Torus => le_total 0 (x.2 : ℂ).im).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le continuous_const him)
      (isClosed_le him continuous_const)
    · exact (by fun_prop : Continuous fun x : Torus =>
        c ((x.1, sp x.2), (0 : ℝ))).continuousOn.congr fun x hx => if_pos hx
    · exact (hbd.comp hlowc).continuousOn.congr fun x hx => hlow x hx
  have hΨlow : ∀ x, Ψ (low x) = (K (sp x.2) x.1, x.2) := fun x => Ψ.apply_symm_apply _
  have hband : ∀ a, ‖((c (a, 0)).2 : ℂ)‖ = 1 → ∃ b : Bool, a.2 = if b then 1 else 0 := fun a ha =>
    by
    rcases (h.norm_band_eq_one_iff a.1 a.2 0).1 ha with e | e
    exacts [⟨false, e⟩, ⟨true, e⟩]
  have hmix : ∀ x y : Torus, 0 ≤ (x.2 : ℂ).im → (y.2 : ℂ).im < 0 → pt x ≠ pt y :=
    fun x y hx hy he => by
    rw [hlow y hy.le] at he
    simp only [pt, hx, if_true] at he
    obtain ⟨b, hb⟩ := hband (x.1, sp x.2) (by rw [he]; exact Circle.norm_coe _)
    have h2 := congrArg Prod.snd (hΨlow y)
    have hy' : low y = h.endPoint b x.1 0 := by
      rw [show (x.1, sp x.2) = (x.1, if b then 1 else 0) from Prod.ext rfl hb,
        ← h.boundaryMap_endPoint] at he
      exact Prod.ext (congrArg Prod.fst he :).symm
        (Subtype.ext (congrArg (fun p => (p.2 : ℂ)) he :).symm)
    rw [hy', hΨμ] at h2
    rw [← show _ = y.2 from h2] at hy
    cases b <;> simp at hy
  have hpti : Injective pt := fun x y he => by
    rcases le_or_gt 0 (x.2 : ℂ).im with hx | hx <;> rcases le_or_gt 0 (y.2 : ℂ).im with hy | hy
    · simp only [pt, hx, hy, if_true] at he
      have e : (x.1, sp x.2) = (y.1, sp y.2) := congrArg Prod.fst (h.isOpenEmbedding.injective he)
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine Prod.ext e1 (Circle.ext (Complex.ext ?_ ?_))
      · rw [← hspre x.2, e2, hspre]
      · have hr : (x.2 : ℂ).re = (y.2 : ℂ).re := by rw [← hspre x.2, e2, hspre]
        have h1 := hre x.2
        rw [hr, ← hre y.2] at h1
        exact (mul_self_inj hx hy).1 (add_left_cancel h1)
    · exact absurd he (hmix x y hx hy)
    · exact absurd he.symm (hmix y x hy hx)
    · rw [hlow x hx.le, hlow y hy.le] at he
      have he' := congrArg Ψ (show low x = low y from Prod.ext (congrArg Prod.fst he :)
        (Subtype.ext (congrArg (fun p => (p.2 : ℂ)) he :)))
      rw [hΨlow, hΨlow] at he'
      obtain ⟨e1, e2⟩ := Prod.mk.inj he'
      rw [e2] at e1
      exact Prod.ext ((hKb _ (sp y.2).2).1 e1) e2
  refine ⟨⟨pt, hptc⟩, hpti, Set.ext fun y => ⟨?_, fun hy => ?_⟩, fun v hv => ⟨sp v, fun z => ?_⟩,
    fun v hv z => ⟨low (z, v), hlow (z, v) hv, congrArg Prod.snd (hΨlow _)⟩⟩
  · rintro ⟨x, rfl⟩
    rcases le_or_gt 0 (x.2 : ℂ).im with hx | hx
    · have : pt x = c ((x.1, sp x.2), 0) := if_pos hx
      show pt x ∈ _
      rw [this]
      exact ⟨fun h' => h'.2 ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩⟩
    · show pt x ∈ _
      rw [hlow x hx.le]
      refine ⟨fun h' => ?_, Or.inr (Circle.norm_coe _)⟩
      have := (hΨW _).1 h'.1
      rw [hΨlow] at this
      linarith
  · rcases hy.2 with ⟨⟨z, r⟩, rfl⟩ | hn
    · refine ⟨(z, Circle.exp (π * r)), ?_⟩
      have him : 0 ≤ (Circle.exp (π * r) : ℂ).im := by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hπ.le r.2.1)
          (mul_le_of_le_one_right hπ.le r.2.2)
      show pt _ = _
      simp only [pt, him, if_true]
      congr 3
      refine Subtype.ext ?_
      show Real.arccos (Circle.exp (π * r) : ℂ).re / π = r
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.arccos_cos (mul_nonneg hπ.le r.2.1)
        (mul_le_of_le_one_right hπ.le r.2.2), mul_div_cancel_left₀ _ hπ.ne']
    · let u : Torus := (y.1, ⟨y.2, mem_sphere_zero_iff_norm.2 hn⟩)
      have hu : SolidTorus.boundaryMap u = y := Prod.ext rfl (Subtype.ext rfl)
      have him : ((Ψ u).2 : ℂ).im ≤ 0 := by
        by_contra hpos
        have hW : y ∈ W := hu ▸ (hΨW u).2 (le_of_not_ge hpos)
        obtain ⟨⟨z, r⟩, hr⟩ := not_not.1 fun ha => hy.1 ⟨hW, ha⟩
        subst hr
        obtain ⟨b, hb⟩ := hband (z, r) hn
        have hu' : u = h.endPoint b z 0 := by
          simp only [show r = if b then 1 else 0 from hb, ← h.boundaryMap_endPoint b z 0] at hu
          exact Prod.ext (congrArg Prod.fst hu :) (Subtype.ext (congrArg (fun p => (p.2 : ℂ)) hu :))
        rw [hu', hΨμ] at hpos
        cases b <;> simp at hpos
      obtain ⟨z, hz⟩ := (hKb _ (sp (Ψ u).2).2).2 (Ψ u).1
      refine ⟨(z, (Ψ u).2), ?_⟩
      show pt _ = _
      rw [hlow (z, (Ψ u).2) him, ← hu]
      exact congrArg _ (Ψ.symm_apply_eq.2 (Prod.ext hz rfl))
  · exact if_pos hv

end IsAnnulusSide

end Manifold3.SeifertIsotopy

end
