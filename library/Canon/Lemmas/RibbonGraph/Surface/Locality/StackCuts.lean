/-
Cuts of stacks of diagrams, for the locality of skein categories in Cooke, Excision of skein
categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.Common

/-!
# Cuts of stacks

The cuts of the two halves of a stack, squeezed, and its middle are cuts of the stack. Lists of
cuts of the halves form one of the stack, whose value is the composite of their values. A diagram
over a member is cut into one slab.

## Main statements

* `RibbonGraphB.SurfaceDiagram.IsStack.isCutList_append`
* `RibbonGraphB.SkeinSystem.cutValue_stack`
* `RibbonGraphB.SurfaceDiagram.isCutList_inclusion`
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u v' u'

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {P : Opens M → Prop}
  {A B D A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The heights of a list of slabs in the half `top` of a stack. -/
def squeezeList (top : Bool) (l : List (Opens M × ℝ)) : List (Opens M × ℝ) :=
  l.map (Prod.map id fun t => (level top + t) / 2)

namespace SurfaceDiagram

variable {F : SurfaceDiagram U A B} {G : SurfaceDiagram U B D} {H : SurfaceDiagram U A D}
  {T : SurfaceDiagram U A' B'} {top : Bool} {a b c : ℝ}

/-- A height is a cut of a stack when near it both halves consist of the same segments. -/
theorem IsStack.isCut_of_halves (hH : F.IsStack G H) (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ (t : Bool) (z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C), z.1.2 ∈ Icc (0 : ℝ) 1 →
      |(level t + z.1.2) / 2 - c| ≤ δ →
        (z ∈ (if t then G.figure else F.figure).1 ↔ z ∈ (X.segments (Icc 0 1)).1))
    (hp : ∀ t : Bool, ∀ w ∈ (if t then G.figure else F.figure).2, ∀ q,
      δ < |(level t + (w.1 q).2) / 2 - c|) :
    H.IsCut c ∧ (c ∈ Icc (0 : ℝ) 1 → X.IsSection H.figure c) := by
  have himg : ∀ t : Bool, (X.segments (Icc 0 1)).mapSpace (surfaceSqueeze t) =
      X.segments ((fun s : ℝ => (level t + s) / 2) '' Icc 0 1) := fun t =>
    X.segments_across_height (φ := fun s : ℝ => (level t + s) / 2) (by fun_prop)
      fun s _ => by simp [div_eq_mul_inv]
  have hrange : ∀ t : Bool, ∀ z ∈ (if t then G.figure else F.figure).1,
      z.1.2 ∈ Icc (0 : ℝ) 1 := by
    intro t z hz
    cases t
    · exact F.snd_mem_Icc_of_mem_support (F.fst_mem_support_of_mem_figure hz)
    · exact G.snd_mem_Icc_of_mem_support (G.fst_mem_support_of_mem_figure hz)
  have hH1 : ∀ z, z ∈ H.figure.1 ↔
      ∃ t : Bool, z ∈ ((if t then G.figure else F.figure).mapSpace (surfaceSqueeze t)).1 := by
    intro z
    rw [hH.1]
    exact ⟨fun hz => hz.elim (fun hz => ⟨false, hz⟩) fun hz => ⟨true, hz⟩,
      fun ⟨t, hz⟩ => by cases t; exacts [Or.inl hz, Or.inr hz]⟩
  have hsub : ∀ t : Bool, (fun s : ℝ => (level t + s) / 2) '' Icc 0 1 ⊆ Icc (0 : ℝ) 1 := by
    rintro t _ ⟨s, hs, rfl⟩
    have := level_mem_Icc t
    exact ⟨by linarith [this.1, hs.1], by linarith [this.2, hs.2]⟩
  have key : ∀ z, |z.1.2 - c| ≤ δ → (z ∈ H.figure.1 ↔ z ∈ (X.segments (Icc 0 1)).1) := by
    intro z hz
    rw [hH1]
    constructor
    · rintro ⟨t, w, hw, rfl⟩
      have hmem : _ ∈ ((X.segments (Icc 0 1)).mapSpace (surfaceSqueeze t)).1 :=
        ⟨w, (h t w (hrange t w hw) hz).1 hw, rfl⟩
      rw [himg t] at hmem
      exact ((X.mem_segments_iff (hsub t)).1 hmem).1
    · intro hX
      have hzI := ((X.mem_segments_iff subset_rfl).1 hX).2
      obtain ⟨t, ht⟩ : ∃ t : Bool, 2 * z.1.2 - level t ∈ Icc (0 : ℝ) 1 := by
        rcases le_total z.1.2 (1 / 2) with h' | h'
        · exact ⟨false, by simp [level]; constructor <;> linarith [hzI.1]⟩
        · exact ⟨true, by simp [level]; constructor <;> linarith [hzI.2]⟩
      have hseg : z ∈ ((X.segments (Icc 0 1)).mapSpace (surfaceSqueeze t)).1 := by
        rw [himg t]
        exact (X.mem_segments_iff (hsub t)).2 ⟨hX, _, ht, by ring⟩
      obtain ⟨w, hw, rfl⟩ := hseg
      exact ⟨t, w, (h t w ((X.mem_segments_iff subset_rfl).1 hw).2 hz).2 hw, rfl⟩
  refine ⟨⟨X, δ, hδ, key, fun w hw q => ?_⟩, fun hc => ?_⟩
  · rw [hH.2] at hw
    rcases hw with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact hp false w hw q
    · exact hp true w hw q
  · ext z
    rw [mem_ofPred_eq, SurfaceBoundary.mem_segments_iff _ (singleton_subset_iff.2 hc),
      mem_singleton_iff]
    exact and_congr_left fun hz => key z (by rw [hz, sub_self, abs_zero]; exact hδ.le)

/-- The middle is a cut of a stack, with the common boundary as section. -/
theorem IsStack.isCut_half (hH : F.IsStack G H) :
    H.IsCut (1 / 2) ∧ B.IsSection H.figure (1 / 2) := by
  obtain ⟨d₀, hd₀, -, hcol₀, hpl₀⟩ := F.exists_end_collar
  obtain ⟨d₁, hd₁, -, hcol₁, hpl₁⟩ := G.exists_end_collar
  have hpos : 0 < min d₀ d₁ / 2 := half_pos (lt_min hd₀ hd₁)
  have hmin₀ := min_le_left d₀ d₁
  have hmin₁ := min_le_right d₀ d₁
  refine (hH.isCut_of_halves B hpos (fun t z _ hz => ?_) fun t w hw q => ?_).imp_right
    fun h => h ⟨by norm_num, by norm_num⟩
  · rw [abs_le] at hz
    cases t
    · simp only [level, Bool.false_eq_true, if_false] at hz
      exact hcol₀ true z (by rw [abs_le]; simp only [level, if_true]; constructor <;> linarith)
    · simp only [level, if_true] at hz
      exact hcol₁ false z (by
        rw [abs_le]; simp only [level, Bool.false_eq_true, if_false]; constructor <;> linarith)
  · rw [lt_abs]
    cases t
    · have := (hpl₀ w hw q).2
      simp only [level, Bool.false_eq_true, if_false]
      right
      linarith
    · have := (hpl₁ w hw q).1
      simp only [level, if_true]
      left
      linarith

variable (hH : F.IsStack G H) (hT : T.figure = if top then G.figure else F.figure)

include hH hT in
/-- The cuts of a half are cuts of the stack. -/
theorem IsStack.isCut_squeeze (hc : T.IsCut c) (hc01 : c ∈ Icc (0 : ℝ) 1) :
    H.IsCut ((level top + c) / 2) := by
  by_cases hend : c = 0 ∨ c = 1
  · have : (level top + c) / 2 = 0 ∨ (level top + c) / 2 = 1 / 2 ∨ (level top + c) / 2 = 1 := by
      rcases hend with rfl | rfl <;> cases top <;> simp [level]
    rcases this with e | e | e <;> rw [e]
    exacts [H.isCut_level false, hH.isCut_half.1, H.isCut_level true]
  push Not at hend
  have h0 : 0 < c := lt_of_le_of_ne hc01.1 (Ne.symm hend.1)
  have h1 : c < 1 := lt_of_le_of_ne hc01.2 hend.2
  obtain ⟨X, δ, hδ, hseg, hpl⟩ := hc
  obtain ⟨ε, hε, hεδ, hε0, hε1⟩ : ∃ ε > (0 : ℝ), 2 * ε ≤ δ ∧ 2 * ε < c ∧ 2 * ε < 1 - c :=
    ⟨min δ (min c (1 - c)) / 3, by have := lt_min hδ (lt_min h0 (sub_pos.2 h1)); linarith,
      by have := min_le_left δ (min c (1 - c)); linarith,
      by have := (min_le_right δ (min c (1 - c))).trans (min_le_left _ _); linarith,
      by have := (min_le_right δ (min c (1 - c))).trans (min_le_right _ _); linarith⟩
  -- near the height there is only the half
  have hnear : ∀ (t : Bool) (x : ℝ), x ∈ Icc (0 : ℝ) 1 →
      |(level t + x) / 2 - (level top + c) / 2| ≤ ε → t = top ∧ |x - c| ≤ δ := by
    intro t x hx h
    rw [abs_le] at h
    have hlev : t = top := by
      by_contra hne
      cases t <;> cases top <;> simp [level] at hne h <;> linarith [hx.1, hx.2, h.1, h.2]
    subst hlev
    exact ⟨rfl, abs_le.2 ⟨by linarith, by linarith⟩⟩
  refine (hH.isCut_of_halves X hε (fun t z hz hzc => ?_) fun t w hw q => ?_).1
  · obtain ⟨rfl, hzδ⟩ := hnear t z.1.2 hz hzc
    rw [← hT]
    exact hseg z hzδ
  · by_contra hle
    have hq : (w.1 q).2 ∈ Icc (0 : ℝ) 1 := by
      cases t <;> obtain ⟨k, rfl⟩ := hw
      · exact Ioo_subset_Icc_self (F.plaque_mem k q q.2).2
      · exact Ioo_subset_Icc_self (G.plaque_mem k q q.2).2
    obtain ⟨rfl, hwδ⟩ := hnear t _ hq (not_lt.1 hle)
    rw [← hT] at hw
    exact absurd (hpl w hw q) (not_lt.2 hwδ)

include hH hT in
/-- The points of a stack in a slab of a half come from the slab of the half. -/
theorem IsStack.mem_of_squeeze_slab {O : Opens M} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hO : ∀ x ∈ T.support, x.2 ∈ Icc a b → x.1 ∈ O) {x : M × ℝ} (hx : x ∈ H.support)
    (hxh : x.2 ∈ Icc ((level top + a) / 2) ((level top + b) / 2)) : x.1 ∈ O := by
  have hTs : T.support = if top then G.support else F.support := by
    rw [T.support_eq_figure, hT]
    cases top
    · exact F.support_eq_figure.symm
    · exact G.support_eq_figure.symm
  rw [hH.support_eq] at hx
  obtain ⟨t, w, hw, rfl⟩ : ∃ t : Bool, ∃ w ∈ (if t then G.support else F.support),
      surfaceSqueeze t w = x := by
    rcases hx with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    exacts [⟨false, w, hw, by simp [surfaceSqueeze, level]⟩,
      ⟨true, w, hw, by simp [surfaceSqueeze, level]⟩]
  simp only [surfaceSqueeze, mem_Icc] at hxh ⊢
  have hw01 : w.2 ∈ Icc (0 : ℝ) 1 := by
    cases t
    · exact F.snd_mem_Icc_of_mem_support hw
    · exact G.snd_mem_Icc_of_mem_support hw
  rcases eq_or_ne t top with rfl | hne
  · exact hO w (hTs ▸ hw) ⟨by linarith, by linarith⟩
  -- the point is on the middle, where it is a point of the common boundary
  suffices h : ∃ p ∈ B.pts, w.1 = p.1.proj ∧ (if top then a = 0 else b = 1) by
    obtain ⟨p, hp, hwp, hend⟩ := h
    rw [hwp]
    cases top
    · have hmem : ((p.1.proj, level true) : M × ℝ) ∈ T.support :=
        hTs ▸ F.boundary_mem_support true p hp
      exact hO _ hmem ⟨by simp [level]; linarith, by simp [level] at hend ⊢; linarith⟩
    · have hmem : ((p.1.proj, level false) : M × ℝ) ∈ T.support :=
        hTs ▸ G.boundary_mem_support false p hp
      exact hO _ hmem ⟨by simp [level] at hend ⊢; linarith, by simp [level]; linarith⟩
  cases t <;> cases top
  · exact absurd rfl hne
  · simp only [level, Bool.false_eq_true, if_false, if_true] at hxh
    rcases F.mem_inside_or_mem_face hw with hin | ⟨e, p, hp, rfl⟩
    · linarith [hin.2.2]
    · cases e
      · simp [level] at hxh
        linarith
      · exact ⟨p, hp, rfl, show a = 0 by simp [level] at hxh; linarith⟩
  · simp only [level, Bool.false_eq_true, if_false, if_true] at hxh
    rcases G.mem_inside_or_mem_face hw with hin | ⟨e, p, hp, rfl⟩
    · linarith [hin.2.1]
    · cases e
      · exact ⟨p, hp, rfl, show b = 1 by simp [level] at hxh; linarith⟩
      · simp [level] at hxh
        linarith
  · exact absurd rfl hne

include hH hT in
/-- A list of cuts of a half gives one of the stack. -/
theorem IsStack.isCutList_squeeze : ∀ {l : List (Opens M × ℝ)} {a b : ℝ},
    T.IsCutList P a l b → H.IsCutList P ((level top + a) / 2) (squeezeList top l)
      ((level top + b) / 2)
  | [], _, _, h => by
    obtain rfl : _ = _ := h
    rfl
  | (W, c) :: _, a, _, ⟨hW, ha, hac, hc, hca, hcc, hover, h⟩ => by
    have hl := level_mem_Icc top
    exact ⟨hW, by linarith [hl.1], by linarith, by linarith [hl.2],
      hH.isCut_squeeze hT hca ⟨ha, hac.le.trans hc⟩,
      hH.isCut_squeeze hT hcc ⟨ha.trans hac.le, hc⟩,
      fun x hx hxh => hH.mem_of_squeeze_slab hT hac ha hc hover hx hxh,
      IsStack.isCutList_squeeze h⟩

include hH hT in
/-- A slicing of a half along a list is a slicing of the stack along the squeezed list. -/
theorem IsStack.isSlicing_squeeze : ∀ {l : List (Opens M × ℝ)} {a : ℝ}
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {L : SurfaceChain P X Y},
    T.IsCutList P a l b → L.IsSlicing T a l →
      L.IsSlicing H ((level top + a) / 2) (squeezeList top l)
  | [], _, _, _, .nil _, _, _ => trivial
  | (W, c) :: _, a, _, _, .cons _ _ _ _ T' L, ⟨_, ha, _, hc, _, _, _, h⟩, hL => by
    obtain ⟨hW', hT', hL⟩ := hL
    refine ⟨hW', ?_, IsStack.isSlicing_squeeze h hL⟩
    rw [hT', hT]
    cases top
    · exact (hH.slabPart_eq false ha hc).symm
    · exact (hH.slabPart_eq true ha hc).symm
  | [], _, _, _, .cons _ _ _ _ _ _, _, h => h.elim
  | _ :: _, _, _, _, .nil _, _, h => h.elim

/-- The end of a slicing is a section at the end of its list. -/
theorem isSection_of_isSlicing {S : SurfaceDiagram U A B} : ∀ {l : List (Opens M × ℝ)} {a : ℝ}
    {X Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {L : SurfaceChain P X Z},
    S.IsCutList P a l b → X.IsSection S.figure a → L.IsSlicing S a l → Z.IsSection S.figure b
  | [], a, _, _, .nil _, h, hX, _ => by
    obtain rfl : a = _ := h
    exact hX
  | (_, _) :: _, _, _, _, .cons _ _ _ _ T _, ⟨_, _, hac, _, _, _, _, h⟩, _, hL => by
    obtain ⟨-, hT, hL⟩ := hL
    exact isSection_of_isSlicing h (T.isSection_of_figure_eq_slabPart hac hT).2 hL
  | [], _, _, _, .cons _ _ _ _ _ _, _, _, h => h.elim
  | _ :: _, _, _, _, .nil _, _, _, h => h.elim

/-- Lists of cuts of the halves form a list of cuts of the stack. -/
theorem IsStack.isCutList_append {l₁ l₂ : List (Opens M × ℝ)} (hH : F.IsStack G H)
    (h₁ : F.IsCutList P 0 l₁ 1) (h₂ : G.IsCutList P 0 l₂ 1) :
    H.IsCutList P 0 (squeezeList false l₁ ++ squeezeList true l₂) 1 := by
  have g₁ := hH.isCutList_squeeze (top := false) rfl h₁
  have g₂ := hH.isCutList_squeeze (top := true) rfl h₂
  simp only [level, Bool.false_eq_true, if_false, if_true, add_zero, zero_div, zero_add] at g₁ g₂
  norm_num at g₂
  exact g₁.append g₂

/-- A diagram over a member of the family is cut into one slab. -/
theorem isCutList_inclusion {W : Opens M} (hW : P W) (hWU : W ≤ U)
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C} (T : SurfaceDiagram W X Y) :
    (T.inclusion hWU).IsCutList P 0 [(W, 1)] 1 ∧
      (SurfaceChain.cons (X := X.inclusion hWU) (Y := Y.inclusion hWU) W hW X.mem_surface
        Y.mem_surface T (.nil _)).IsSlicing (T.inclusion hWU) 0 [(W, 1)] := by
  have h0 := (T.inclusion hWU).isCut_level false
  have h1 := (T.inclusion hWU).isCut_level true
  simp only [level, Bool.false_eq_true, if_false, if_true] at h0 h1
  exact ⟨⟨hW, le_rfl, zero_lt_one, le_rfl, h0, h1, fun x hx _ => T.fst_mem_of_mem_support hx,
    rfl⟩, rfl, (T.inclusion hWU).slabPart_figure.symm, trivial⟩

end SurfaceDiagram

variable [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} [T2Space M]
  {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]
  {F : SurfaceDiagram U A B} {G : SurfaceDiagram U B D} {H : SurfaceDiagram U A D}

namespace SkeinSystem

variable (Ψ : SkeinSystem k θ E P) (hP : IsFineBasisOn U P)

/-- The value of a squeezed list of cuts in a stack is its value in the half. -/
theorem cutValue_squeeze (hH : F.IsStack G H) {top : Bool} {T : SurfaceDiagram U A' B'}
    (hT : T.figure = if top then G.figure else F.figure) {l : List (Opens M × ℝ)} {a b a' b' : ℝ}
    {X Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (hX : X.IsSection T.figure a)
    (hZ : Z.IsSection T.figure b) (h : T.IsCutList P a l b) (hX' : X.IsSection H.figure a')
    (hZ' : Z.IsSection H.figure b') (h' : H.IsCutList P a' (squeezeList top l) b')
    (ha' : a' = (level top + a) / 2) :
    Ψ.cutValue hP hX' hZ' h' = Ψ.cutValue hP hX hZ h := by
  obtain ⟨Z₀, L, hL, hZ₀⟩ := SkeinSystem.exists_isSlicing h hX
  have hL' : L.IsSlicing H a' (squeezeList top l) :=
    ha' ▸ hH.isSlicing_squeeze hT h hL
  have hZ₀' := SurfaceDiagram.isSection_of_isSlicing h' hX' hL'
  have k₁ := Ψ.link_comp_cutValue hP hX hZ₀ hX hZ h
  have k₂ := Ψ.link_comp_cutValue hP hX' hZ₀' hX' hZ' h'
  rw [Ψ.link_self hP, Category.id_comp] at k₁ k₂
  rw [k₁, k₂, ← Ψ.chainValue_eq_cutValue hP hX hZ₀ h hL,
    ← Ψ.chainValue_eq_cutValue hP hX' hZ₀' h' hL']

/-- **The value of a stack.** The value of the joined lists of cuts is the composite of the values
of the lists. -/
theorem cutValue_stack (hH : F.IsStack G H) {l₁ l₂ : List (Opens M × ℝ)}
    (h₁ : F.IsCutList P 0 l₁ 1) (h₂ : G.IsCutList P 0 l₂ 1)
    (hA : A.IsSection F.figure 0) (hB : B.IsSection F.figure 1)
    (hB' : B.IsSection G.figure 0) (hD : D.IsSection G.figure 1)
    (hA' : A.IsSection H.figure 0) (hD' : D.IsSection H.figure 1) :
    Ψ.cutValue hP hA' hD' (hH.isCutList_append h₁ h₂) =
      Ψ.cutValue hP hA hB h₁ ≫ Ψ.cutValue hP hB' hD h₂ := by
  have g₁ := hH.isCutList_squeeze (top := false) rfl h₁
  have g₂ := hH.isCutList_squeeze (top := true) rfl h₂
  simp only [level, Bool.false_eq_true, if_false, if_true, add_zero, zero_div, zero_add] at g₁ g₂
  norm_num at g₂
  rw [Ψ.cutValue_append hP hA' hD' hH.isCut_half.2 g₁ g₂,
    Ψ.cutValue_squeeze hP hH (top := false) rfl hA hB h₁ hA' hH.isCut_half.2 g₁ (by simp [level]),
    Ψ.cutValue_squeeze hP hH (top := true) rfl hB' hD h₂ hH.isCut_half.2 hD' g₂ (by simp [level])]

end SkeinSystem

end RibbonGraphB

end
