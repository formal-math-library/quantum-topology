import Canon.Models.TangleStacking.LevelCircleAnnulus
import Canon.Models.TangleStacking.AnnulusBoundary
import Canon.Models.TangleStacking.BandSide
import Canon.Models.TangleStacking.Reparam

open Set Topology RibbonTangle
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

variable {Lab : Type w}

/-- The level circle `s = 0` goes by a homeomorphism of the annulus wholly into `s = 0` or wholly
into `s = 1`. -/
theorem side_zero_or_one (ρ : Circle × I ≃ₜ Circle × I) :
    (∀ z, (ρ (z, 0)).2 = 0) ∨ ∀ z, (ρ (z, 0)).2 = 1 := by
  have hb : ∀ z, (ρ (z, 0)).2 = 0 ∨ (ρ (z, 0)).2 = 1 := fun z =>
    (side_boundary_apply_iff ρ (z, 0)).2 (Or.inl rfl)
  by_contra hne
  push Not at hne
  obtain ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ := hne
  have h1 : (ρ (z₁, 0)).2 = 1 := (hb z₁).resolve_left hz₁
  have h2 : (ρ (z₂, 0)).2 = 0 := (hb z₂).resolve_right hz₂
  obtain ⟨θ₁, rfl⟩ := Circle.exp_surjective z₁
  obtain ⟨θ₂, rfl⟩ := Circle.exp_surjective z₂
  set G : ℝ → ℝ := fun θ => ((ρ (Circle.exp θ, 0)).2 : ℝ) with hGdef
  have hG : Continuous G := continuous_subtype_val.comp (continuous_snd.comp
    (ρ.continuous.comp ((Circle.exp.continuous).prodMk continuous_const)))
  have hmem : (1 / 2 : ℝ) ∈ uIcc (G θ₁) (G θ₂) := by
    simp only [hGdef, h1, h2, Set.Icc.coe_one, Set.Icc.coe_zero, mem_uIcc]
    right
    constructor <;> norm_num
  obtain ⟨θ, -, hθ⟩ := intermediate_value_uIcc hG.continuousOn hmem
  rcases hb (Circle.exp θ) with h | h
  · have : G θ = 0 := by simp only [hGdef, h, Set.Icc.coe_zero]
    rw [this] at hθ
    norm_num at hθ
  · have : G θ = 1 := by simp only [hGdef, h, Set.Icc.coe_one]
    rw [this] at hθ
    norm_num at hθ

/-- An end point of a band lies on one of the two planes and in the front plane `y = 0`. -/
theorem end_height_snd (T : RibbonTangle Lab) (b : Fin T.bands) (e : Bool) (s : I) :
    ((T.toFun (.inl (b, if e then 1 else 0, s))).2.2 = 0 ∨
      (T.toFun (.inl (b, if e then 1 else 0, s))).2.2 = 1) ∧
      (T.toFun (.inl (b, if e then 1 else 0, s))).2.1 = 0 := by
  rcases hk : T.slot (b, e) with k | k
  · rw [(end_source hk).2 s]
    exact ⟨Or.inl rfl, rfl⟩
  · rw [(end_target hk).2 s]
    exact ⟨Or.inr rfl, rfl⟩

/-- A band point strictly between the two planes is off the two end edges. -/
theorem ne_end_of_height (T : RibbonTangle Lab) {b : Fin T.bands} {t s : I}
    (h : (T.toFun (.inl (b, t, s))).2.2 ∈ Ioo 0 1) : (t : ℝ) ≠ 0 ∧ (t : ℝ) ≠ 1 := by
  constructor
  · intro ht
    have : t = (if false then 1 else 0 : I) := Subtype.ext ht
    rw [this] at h
    rcases (end_height_snd T b false s).1 with e | e <;> rw [e] at h <;> simp at h
  · intro ht
    have : t = (if true then 1 else 0 : I) := Subtype.ext ht
    rw [this] at h
    rcases (end_height_snd T b true s).1 with e | e <;> rw [e] at h <;> simp at h

/-- A point of a tangle on one of the planes `h = 0, 1` lies in the front plane `y = 0`. -/
theorem snd_eq_zero_of_height (T : RibbonTangle Lab) {x}
    (h : (T.toFun x).2.2 = 0 ∨ (T.toFun x).2.2 = 1) : (T.toFun x).2.1 = 0 := by
  obtain ⟨b, e, s, rfl⟩ := exists_end_of_height h
  exact (end_height_snd T b e s).2

/-- **One factor.** A point of a factor `A₁` strictly between the planes, carried by `S` onto the
level circle `s = 0` of an annulus of `A`, is never carried onto the level circle `s = 1` of an
annulus of `B`, when `B₁` is `A₁` reparametrised and its flags (carried by `S`) are flags of
`B`. -/
theorem factor_side_contra {A A₁ B B₁ : RibbonTangle Lab} {FA FB : Set ((I → ℝ × ℝ × ℝ) × Lab)}
    (hA : A.IsAssembledFrom FA) (hB : B.IsAssembledFrom FB) {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hSc : Continuous S) (hSi : Function.Injective S)
    (hFA : flagMap S '' ⋃ c, A₁.flagsOf c ⊆ FA) (hFB : flagMap S '' ⋃ c, B₁.flagsOf c ⊆ FB)
    (hR : IsReparam A₁ B₁) {x₁ : (Fin A₁.bands × I × I) ⊕ (Fin A₁.annuli × Circle × I)}
    (hx₁ : (A₁.toFun x₁).2.2 ∈ Ioo 0 1) {j : Fin A.annuli} {z : Circle}
    (hA0 : S (A₁.toFun x₁) = A.toFun (.inr (j, z, 0))) {j' : Fin B.annuli} {z' : Circle}
    (hB1 : S (A₁.toFun x₁) = B.toFun (.inr (j', z', 1))) : False := by
  obtain ⟨hs, ht, eb, ea, ρb, ρa, hl, hb, ha, hann⟩ := hR
  rcases x₁ with ⟨b, t, s⟩ | ⟨j₁, w, s⟩
  · have hne := ne_end_of_height A₁ hx₁
    have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm hne.1)
    have hs0 : (s : ℝ) = 0 := by
      by_contra hs0
      exact not_level_zero hA hSc hSi hFA ht0 (lt_of_le_of_ne s.2.1 (Ne.symm hs0)) hA0
    have hs0' : s = 0 := Subtype.ext hs0
    subst hs0'
    have hsides := reparam_band_sides hs ht one_pos (F := id) (fun p _ => rfl) eb
      (fun b => hl (.inl b)) ρb (fun b p => hb b p) b
    set q := ρb b (t, 0)
    have hq2 : q.2 = 0 := (hsides.2.2 t).1
    have hpt : A₁.toFun (.inl (b, t, 0)) = B₁.toFun (.inl (eb b, q.1, 0)) := by
      rw [hb b (t, 0)]
      exact congrArg (fun p => B₁.toFun (.inl (eb b, p))) (Prod.ext rfl hq2)
    rw [hpt] at hx₁ hB1
    have hne' := ne_end_of_height B₁ hx₁
    have hq1 : (q.1 : ℝ) < 1 := lt_of_le_of_ne q.1.2.2 hne'.2
    exact not_level_one hB hSc hSi hFB hq1 (by simp) hB1
  · have hs0 : (s : ℝ) = 0 := by
      by_contra hs0
      exact not_level_zero_annulus hA hSc hSi hFA (lt_of_le_of_ne s.2.1 (Ne.symm hs0)) hA0
    have hs0' : s = 0 := Subtype.ext hs0
    subst hs0'
    set q := ρa j₁ (w, 0)
    have hq2 : q.2 = 0 := (hann j₁).1 w
    have hpt : A₁.toFun (.inr (j₁, w, 0)) = B₁.toFun (.inr (ea j₁, q.1, 0)) := by
      rw [ha j₁ (w, 0)]
      exact congrArg (fun p => B₁.toFun (.inr (ea j₁, p))) (Prod.ext rfl hq2)
    rw [hpt] at hB1
    exact not_level_one_annulus hB hSc hSi hFB (by simp) hB1

/-- The lower squeeze is injective. -/
theorem lowSq_injective : Function.Injective lowSq :=
  Function.LeftInverse.injective (g := lowUnsq) lowUnsq_lowSq

/-- The upper squeeze is injective. -/
theorem upSq_injective : Function.Injective upSq :=
  Function.LeftInverse.injective (g := upUnsq) upUnsq_upSq

/-- A point of a stacking at the seam height `½` lies in the front plane `y = 0`. -/
theorem snd_eq_zero_of_seam {T₁ T₂ T : RibbonTangle Lab} (h : T₁.IsStacking T₂ T)
    (x : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I))
    (hx : (T.toFun x).2.2 = 1 / 2) : (T.toFun x).2.1 = 0 := by
  have hm : (T.toFun x, T.label (compOf x)) ∈ labelledPoints T := ⟨x, rfl⟩
  rcases (mem_labelledPoints_of_isStacking h _ _).1 hm with ⟨z, ⟨x₁, hx₁⟩, hz⟩ |
    ⟨z, ⟨x₂, hx₂⟩, hz⟩
  · simp only [Prod.mk.injEq] at hx₁
    rw [← hz, ← hx₁.1] at hx ⊢
    simp only [lowSq] at hx ⊢
    exact snd_eq_zero_of_height T₁ (Or.inr (by linarith))
  · simp only [Prod.mk.injEq] at hx₂
    rw [← hz, ← hx₂.1] at hx ⊢
    simp only [upSq] at hx ⊢
    exact snd_eq_zero_of_height T₂ (Or.inl (by linarith))

/-- **The side clause.** Between two annuli with the same image, of two stackings of
reparametrised factors, the reparametrisation keeps the side `s = 0`. -/
theorem stack_side_zero {A₁ A₂ A B₁ B₂ B : RibbonTangle Lab} (h₁ : IsReparam A₁ B₁)
    (h₂ : IsReparam A₂ B₂) (h : A₁.IsStacking A₂ A) (h' : B₁.IsStacking B₂ B)
    {j : Fin A.annuli} {j' : Fin B.annuli} {ρ : Circle × I ≃ₜ Circle × I}
    (hρ : ∀ q, A.toFun (.inr (j, q)) = B.toFun (.inr (j', ρ q))) (z : Circle) :
    (ρ (z, 0)).2 = 0 := by
  rcases side_zero_or_one ρ with H | H
  · exact H z
  exfalso
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, (A.toFun (.inr (j, z₀, 0))).2.2 ≠ 1 / 2 := by
    by_contra hall
    push Not at hall
    refine not_injective_circle_real (g := fun z => (A.toFun (.inr (j, z, 0))).1)
      (continuous_fst.comp (A.toFun.continuous.comp (continuous_inr.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))))) ?_
    intro u v huv
    have e : A.toFun (.inr (j, u, 0)) = A.toFun (.inr (j, v, 0)) := by
      refine Prod.ext huv (Prod.ext ?_ ?_)
      · rw [snd_eq_zero_of_seam h _ (hall u), snd_eq_zero_of_seam h _ (hall v)]
      · rw [hall u, hall v]
    have := A.isEmbedding.injective e
    simp only [Sum.inr.injEq, Prod.mk.injEq, true_and, and_true] at this
    exact this
  have hy : (A.toFun (.inr (j, z₀, 0))).2.2 ∈ Ioo 0 1 := by
    rcases A.mem_Ioo (.inr (j, z₀, 0)) with hh | ⟨b, e, s, hh⟩
    · exact hh
    · cases hh
  have hB : A.toFun (.inr (j, z₀, 0)) = B.toFun (.inr (j', (ρ (z₀, 0)).1, 1)) := by
    rw [hρ]
    exact congrArg (fun p => B.toFun (.inr (j', p))) (Prod.ext rfl (H z₀))
  rw [isStacking_iff] at h h'
  have hm : (A.toFun (.inr (j, z₀, 0)), A.label (.inr j)) ∈ labelledPoints A :=
    ⟨.inr (j, z₀, 0), rfl⟩
  rw [isStacking_iff.symm] at h
  rcases (mem_labelledPoints_of_isStacking h _ _).1 hm with ⟨y₁, ⟨x₁, hx₁⟩, hz⟩ |
    ⟨y₂, ⟨x₂, hx₂⟩, hz⟩
  · simp only [Prod.mk.injEq] at hx₁
    rw [← hx₁.1] at hz
    have hh := A₁.mem_Icc x₁
    have hx : (A₁.toFun x₁).2.2 ∈ Ioo 0 1 := by
      rw [← hz] at hy hz₀
      simp only [lowSq] at hy hz₀
      refine ⟨by linarith [hy.1], lt_of_le_of_ne hh.2 fun e => hz₀ ?_⟩
      rw [e]
    rw [isStacking_iff] at h
    exact factor_side_contra h h' contDiff_lowSq.continuous lowSq_injective
      subset_union_left subset_union_left h₁ hx hz (hz.trans hB)
  · simp only [Prod.mk.injEq] at hx₂
    rw [← hx₂.1] at hz
    have hh := A₂.mem_Icc x₂
    have hx : (A₂.toFun x₂).2.2 ∈ Ioo 0 1 := by
      rw [← hz] at hy hz₀
      simp only [upSq] at hy hz₀
      refine ⟨lt_of_le_of_ne hh.1 fun e => hz₀ ?_, by linarith [hy.2]⟩
      rw [← e]
      norm_num
    rw [isStacking_iff] at h
    exact factor_side_contra h h' contDiff_upSq.continuous upSq_injective
      subset_union_right subset_union_right h₂ hx hz (hz.trans hB)

end TangleStacking
