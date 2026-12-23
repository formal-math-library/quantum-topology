import Canon.Models.TangleStacking.JuxtapositionAssoc
import Canon.Models.TangleStacking.JuxtapositionVertical
import Canon.Models.TangleStacking.CompactSupportUnit

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- **Juxtaposition is unique up to isotopy with compact support**: two juxtapositions of `T₁`
and `T₂` (ends `++`) are isotopic through an isotopy with compact support. -/
theorem IsJuxtaposition.isotopicCS {T₁ T₂ T T' : RibbonTangle Lab}
    (hs : T.source = T₁.source ++ T₂.source) (ht : T.target = T₁.target ++ T₂.target)
    (hs' : T'.source = T₁.source ++ T₂.source) (ht' : T'.target = T₁.target ++ T₂.target)
    (h : T₁.IsJuxtaposition T₂ T) (h' : T₁.IsJuxtaposition T₂ T') : IsotopicCS T T' := by
  obtain ⟨f₁, f₂, g, hf₁, hf₂, hp₁, hp₂, hg₁, hg₂, hA⟩ := h
  obtain ⟨f₁', f₂', g', hf₁', hf₂', hp₁', hp₂', hg₁', hg₂', hA'⟩ := h'
  obtain ⟨φ, hφ, hφp, e₁, e₂⟩ :=
    exists_glue hf₁ hf₂ hf₁' hf₂' hp₁ hp₂ hp₁' hp₂' hg₁ hg₂ hg₁' hg₂'
  refine isotopicCS_of_isAssembledFrom_image hφ hφp hA ?_ (hs'.trans hs.symm)
    (ht'.trans ht.symm)
  rw [Set.image_union, image_flagMap_comp e₁, image_flagMap_comp e₂]
  exact hA'

/-- `id ⊗ id = id` up to isotopy with compact support: a juxtaposition of the vertical tangles on
`x` and on `y` is isotopic to the vertical tangle on `x ++ y` through an isotopy with compact
support. -/
theorem IsJuxtaposition.isotopic_verticalOnCS {x y : List (Lab × Bool)} {T : RibbonTangle Lab}
    (hs : T.source = x ++ y) (ht : T.target = x ++ y)
    (h : (verticalOn x).IsJuxtaposition (verticalOn y) T) :
    IsotopicCS T (verticalOn (x ++ y)) :=
  IsJuxtaposition.isotopicCS hs ht rfl rfl h (isJuxtaposition_verticalOn x y)

/-- The empty tangle is a unit for juxtaposition on the left, with compact support: `E ⊗ T` is
isotopic to `T` through an isotopy with compact support. -/
theorem IsJuxtaposition.isotopic_empty_leftCS {E T S : RibbonTangle Lab} (hEb : E.bands = 0)
    (hEa : E.annuli = 0) (_hEs : E.source = []) (_hEt : E.target = []) (hs : S.source = T.source)
    (ht : S.target = T.target) (h : E.IsJuxtaposition T S) : IsotopicCS S T :=
  IsJuxtaposition.isotopicCS_empty_left hEb hEa hs ht h

/-- The empty tangle is a unit for juxtaposition on the right, with compact support: `T ⊗ E` is
isotopic to `T` through an isotopy with compact support. -/
theorem IsJuxtaposition.isotopic_empty_rightCS {E T S : RibbonTangle Lab} (hEb : E.bands = 0)
    (hEa : E.annuli = 0) (_hEs : E.source = []) (_hEt : E.target = []) (hs : S.source = T.source)
    (ht : S.target = T.target) (h : T.IsJuxtaposition E S) : IsotopicCS S T :=
  IsJuxtaposition.isotopicCS_empty_right hEb hEa hs ht h

/-- **Juxtaposition is associative up to isotopy with compact support**: `(T₁ ⊗ T₂) ⊗ T₃` and
`T₁ ⊗ (T₂ ⊗ T₃)` are isotopic through an isotopy with compact support. -/
theorem IsJuxtaposition.assocCS {T₁ T₂ T₃ T₁₂ T₂₃ L R : RibbonTangle Lab}
    (_h₁₂s : T₁₂.source = T₁.source ++ T₂.source)
    (_h₁₂t : T₁₂.target = T₁.target ++ T₂.target)
    (_h₂₃s : T₂₃.source = T₂.source ++ T₃.source)
    (_h₂₃t : T₂₃.target = T₂.target ++ T₃.target)
    (hLs : L.source = T₁.source ++ T₂.source ++ T₃.source)
    (hLt : L.target = T₁.target ++ T₂.target ++ T₃.target)
    (hRs : R.source = T₁.source ++ T₂.source ++ T₃.source)
    (hRt : R.target = T₁.target ++ T₂.target ++ T₃.target)
    (h₁₂ : T₁.IsJuxtaposition T₂ T₁₂) (hL : T₁₂.IsJuxtaposition T₃ L)
    (h₂₃ : T₂.IsJuxtaposition T₃ T₂₃) (hR : T₁.IsJuxtaposition T₂₃ R) : IsotopicCS L R := by
  obtain ⟨f₁, f₂, g₁₂, hf₁, hf₂, hp₁, hp₂, hs₁, hs₂, hA₁₂⟩ := h₁₂
  obtain ⟨F₁₂, F₃, gL, hF₁₂, hF₃, hP₁₂, hP₃, hsL₁, hsL₂, hAL⟩ := hL
  obtain ⟨k₂, k₃, g₂₃, hk₂, hk₃, hq₂, hq₃, hs₂₃, hs₃₂, hA₂₃⟩ := h₂₃
  obtain ⟨G₁, G₂₃, gR, hG₁, hG₂₃, hQ₁, hQ₂₃, hsR₁, hsR₂, hAR⟩ := hR
  set a₁ : ℝ × ℝ → ℝ := fun p => F₁₂ (f₁ p, p.2) with ha₁
  set a₂ : ℝ × ℝ → ℝ := fun p => F₁₂ (f₂ p, p.2) with ha₂
  set b₂ : ℝ × ℝ → ℝ := fun p => G₂₃ (k₂ p, p.2) with hb₂
  set b₃ : ℝ × ℝ → ℝ := fun p => G₂₃ (k₃ p, p.2) with hb₃
  have ha₁c := contDiff_levelComp hF₁₂ hf₁
  have ha₂c := contDiff_levelComp hF₁₂ hf₂
  have hb₂c := contDiff_levelComp hG₂₃ hk₂
  have hb₃c := contDiff_levelComp hG₂₃ hk₃
  have ha₁p := fderiv_levelComp_pos hF₁₂ hf₁ hP₁₂ hp₁
  have ha₂p := fderiv_levelComp_pos hF₁₂ hf₂ hP₁₂ hp₂
  have hb₂p := fderiv_levelComp_pos hG₂₃ hk₂ hQ₂₃ hq₂
  have hb₃p := fderiv_levelComp_pos hG₂₃ hk₃ hQ₂₃ hq₃
  have hLG : L.IsAssembledFrom (((flagMap (fun p => (a₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, T₁.flagsOf c) ∪ (flagMap (fun p => (a₂ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, T₂.flagsOf c)) ∪ (flagMap (fun p => (F₃ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, T₃.flagsOf c)) := by
    have := IsAssembledFrom.trans_union hA₁₂ hAL
    rwa [image_union, image_flagMap_place (F := F₁₂) (f := f₁) (c := a₁) (fun _ => rfl),
      image_flagMap_place (F := F₁₂) (f := f₂) (c := a₂) (fun _ => rfl)] at this
  have hRG : R.IsAssembledFrom (((flagMap (fun p => (b₂ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, T₂.flagsOf c) ∪ (flagMap (fun p => (b₃ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, T₃.flagsOf c)) ∪ (flagMap (fun p => (G₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, T₁.flagsOf c)) := by
    rw [union_comm] at hAR
    have := IsAssembledFrom.trans_union hA₂₃ hAR
    rwa [image_union, image_flagMap_place (F := G₂₃) (f := k₂) (c := b₂) (fun _ => rfl),
      image_flagMap_place (F := G₂₃) (f := k₃) (c := b₃) (fun _ => rfl)] at this
  have pt₁₂ : ∀ x, ∃ z, T₁₂.toFun z = (f₁ ((T₁.toFun x).1, (T₁.toFun x).2.2),
      (T₁.toFun x).2.1, (T₁.toFun x).2.2) :=
    exists_point_of_placed fun q hq => hA₁₂.1 (Or.inl hq)
  have pt₂₁₂ : ∀ x, ∃ z, T₁₂.toFun z = (f₂ ((T₂.toFun x).1, (T₂.toFun x).2.2),
      (T₂.toFun x).2.1, (T₂.toFun x).2.2) :=
    exists_point_of_placed fun q hq => hA₁₂.1 (Or.inr hq)
  have pt₂₂₃ : ∀ x, ∃ z, T₂₃.toFun z = (k₂ ((T₂.toFun x).1, (T₂.toFun x).2.2),
      (T₂.toFun x).2.1, (T₂.toFun x).2.2) :=
    exists_point_of_placed fun q hq => hA₂₃.1 (Or.inl hq)
  have pt₃₂₃ : ∀ x, ∃ z, T₂₃.toFun z = (k₃ ((T₃.toFun x).1, (T₃.toFun x).2.2),
      (T₃.toFun x).2.1, (T₃.toFun x).2.2) :=
    exists_point_of_placed fun q hq => hA₂₃.1 (Or.inr hq)
  obtain ⟨A₁, hA₁, hA₁p, hA₁e⟩ := exists_valueMap T₁ hG₁ ha₁c hQ₁ ha₁p
  obtain ⟨A₂, hA₂, hA₂p, hA₂e⟩ := exists_valueMap T₂ hb₂c ha₂c hb₂p ha₂p
  obtain ⟨A₃, hA₃, hA₃p, hA₃e⟩ := exists_valueMap T₃ hb₃c hF₃ hb₃p hP₃
  set γ : C(ℝ, ℝ) := ⟨fun h => G₂₃ (g₂₃ h, h),
    hG₂₃.continuous.comp (g₂₃.continuous.prodMk continuous_id)⟩ with hγdef
  obtain ⟨B, hB, hBp, hB₂, hB₃⟩ := exists_glue_families (g := γ) (g' := gL)
    (continuous_placed T₂ hb₂c.continuous) (continuous_placed T₃ hb₃c.continuous)
    (fun x => T₂.mem_Icc x) (fun x => T₃.mem_Icc x) hA₂ hA₃ hA₂p hA₃p
    (fun x => (strictMono_level hG₂₃ hQ₂₃ _) (hs₂₃ x))
    (fun x => (strictMono_level hG₂₃ hQ₂₃ _) (hs₃₂ x))
    (fun x => by
      obtain ⟨z, hz⟩ := pt₂₁₂ x
      have := hsL₁ z
      rw [hz] at this
      show A₂ (b₂ ((T₂.toFun x).1, (T₂.toFun x).2.2), (T₂.toFun x).2.2) < gL (T₂.toFun x).2.2
      rw [hA₂e x]
      exact this)
    (fun x => by
      show gL (T₃.toFun x).2.2 < A₃ (b₃ ((T₃.toFun x).1, (T₃.toFun x).2.2), (T₃.toFun x).2.2)
      rw [hA₃e x]
      exact hsL₂ x)
  set g' : C(ℝ, ℝ) := ⟨fun h => min (F₁₂ (g₁₂ h, h)) (gL h),
    (hF₁₂.continuous.comp (g₁₂.continuous.prodMk continuous_id)).min gL.continuous⟩ with hg'def
  obtain ⟨φ, hφ, hφp, e₁, e₂₃⟩ := exists_glue_families (g := gR) (g' := g')
    (Y := ((Fin T₂.bands × I × I) ⊕ (Fin T₂.annuli × Circle × I)) ⊕
      ((Fin T₃.bands × I × I) ⊕ (Fin T₃.annuli × Circle × I)))
    (q := Sum.elim (fun x => (b₂ ((T₂.toFun x).1, (T₂.toFun x).2.2), (T₂.toFun x).2.2))
      (fun x => (b₃ ((T₃.toFun x).1, (T₃.toFun x).2.2), (T₃.toFun x).2.2)))
    (continuous_placed T₁ hG₁.continuous)
    (continuous_sumElim.2 ⟨continuous_placed T₂ hb₂c.continuous,
      continuous_placed T₃ hb₃c.continuous⟩)
    (fun x => T₁.mem_Icc x) (fun y => by rcases y with x | x; exacts [T₂.mem_Icc x, T₃.mem_Icc x])
    hA₁ hB hA₁p hBp hsR₁
    (fun y => by
      rcases y with x | x
      · obtain ⟨z, hz⟩ := pt₂₂₃ x
        have := hsR₂ z
        rw [hz] at this
        exact this
      · obtain ⟨z, hz⟩ := pt₃₂₃ x
        have := hsR₂ z
        rw [hz] at this
        exact this)
    (fun x => by
      show A₁ (G₁ ((T₁.toFun x).1, (T₁.toFun x).2.2), (T₁.toFun x).2.2) <
        min (F₁₂ (g₁₂ (T₁.toFun x).2.2, (T₁.toFun x).2.2)) (gL (T₁.toFun x).2.2)
      rw [hA₁e x]
      obtain ⟨z, hz⟩ := pt₁₂ x
      have h2 := hsL₁ z
      rw [hz] at h2
      exact lt_min ((strictMono_level hF₁₂ hP₁₂ _) (hs₁ x)) h2)
    (fun y => by
      rcases y with x | x
      · show min (F₁₂ (g₁₂ (T₂.toFun x).2.2, (T₂.toFun x).2.2)) (gL (T₂.toFun x).2.2) <
          B (b₂ ((T₂.toFun x).1, (T₂.toFun x).2.2), (T₂.toFun x).2.2)
        rw [hB₂ x]
        show _ < A₂ (b₂ ((T₂.toFun x).1, (T₂.toFun x).2.2), (T₂.toFun x).2.2)
        rw [hA₂e x]
        exact (min_le_left _ _).trans_lt ((strictMono_level hF₁₂ hP₁₂ _) (hs₂ x))
      · show min (F₁₂ (g₁₂ (T₃.toFun x).2.2, (T₃.toFun x).2.2)) (gL (T₃.toFun x).2.2) <
          B (b₃ ((T₃.toFun x).1, (T₃.toFun x).2.2), (T₃.toFun x).2.2)
        rw [hB₃ x]
        show _ < A₃ (b₃ ((T₃.toFun x).1, (T₃.toFun x).2.2), (T₃.toFun x).2.2)
        rw [hA₃e x]
        exact (min_le_right _ _).trans_lt (hsL₂ x))
  have e₁' : ∀ x, φ (G₁ ((T₁.toFun x).1, (T₁.toFun x).2.2), (T₁.toFun x).2.2) =
      a₁ ((T₁.toFun x).1, (T₁.toFun x).2.2) := fun x => (e₁ x).trans (hA₁e x)
  have e₂' : ∀ x, φ (b₂ ((T₂.toFun x).1, (T₂.toFun x).2.2), (T₂.toFun x).2.2) =
      a₂ ((T₂.toFun x).1, (T₂.toFun x).2.2) := fun x =>
    ((e₂₃ (.inl x)).trans (hB₂ x)).trans (hA₂e x)
  have e₃' : ∀ x, φ (b₃ ((T₃.toFun x).1, (T₃.toFun x).2.2), (T₃.toFun x).2.2) =
      F₃ ((T₃.toFun x).1, (T₃.toFun x).2.2) := fun x =>
    ((e₂₃ (.inr x)).trans (hB₃ x)).trans (hA₃e x)
  refine (isotopicCS_of_isAssembledFrom_image hφ hφp hRG ?_
    (hLs.trans hRs.symm) (hLt.trans hRt.symm)).symm
  rw [image_union, image_union, image_flagMap_comp e₁', image_flagMap_comp e₂',
    image_flagMap_comp e₃']
  have hset : ∀ S₁ S₂ S₃ : Set ((I → ℝ × ℝ × ℝ) × Lab), (S₂ ∪ S₃) ∪ S₁ = (S₁ ∪ S₂) ∪ S₃ :=
    fun S₁ S₂ S₃ => by
      ext z
      simp only [mem_union]
      tauto
  rw [hset]
  exact hLG

end TangleStacking
