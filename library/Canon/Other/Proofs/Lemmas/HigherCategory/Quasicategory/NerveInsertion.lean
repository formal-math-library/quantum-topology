import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveChains
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PairingCore
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Rank
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat

/-!
# Inner anodyne subcomplexes of nerves

Some objects of a category are marked as bottom ones, nothing leading out of them to the others,
and for every bottom object `w` a class of objects just before it, into which all earlier
objects reflect. A subcomplex of the nerve missing only chains with a vertex before that class
is inner anodyne: the missing chains pair by inserting or omitting the reflection of their last
such vertex.
-/

open CategoryTheory Simplicial Opposite

universe w

namespace Canon.NerveInsertion

open NerveChain

variable {C : Type w} [Category.{w} C] {Bot : C → Prop} {T : C → C → Prop} {k : ℕ}

/-- An arrow reflects its source among the objects just before `w` and `w` itself. -/
def IsReflection (T : C → C → Prop) (w : C) {y L : C} (η : y ⟶ L) : Prop :=
  T w L ∧ ∀ z, T w z ∨ z = w → Function.Bijective fun g : L ⟶ z ↦ η ≫ g

open Classical in
/-- The chosen reflection of an object. -/
noncomputable def reflArrow (T : C → C → Prop) (w y : C) : Arrow C :=
  if h : ∃ (L : C) (η : y ⟶ L), IsReflection T w η then Arrow.mk h.choose_spec.choose
  else Arrow.mk (𝟙 y)

theorem exists_reflArrow_eq {w y : C} (h : ∃ (L : C) (η : y ⟶ L), IsReflection T w η) :
    ∃ (L : C) (η : y ⟶ L), IsReflection T w η ∧ reflArrow T w y = Arrow.mk η :=
  ⟨_, _, h.choose_spec.choose_spec, dif_pos h⟩

/-- The first bottom vertex of a chain and, before it, the last one outside its class. -/
structure IsPivot (Bot : C → Prop) (T : C → C → Prop) (x : ComposableArrows C k) (p : Fin k)
    (b : Fin (k + 1)) : Prop where
  lt : (p : ℕ) < b
  bot : Bot (x.obj b)
  not_bot : ∀ l : Fin (k + 1), l < b → ¬ Bot (x.obj l)
  not_mem : ¬ T (x.obj b) (x.obj p.castSucc)
  mem : ∀ l : Fin (k + 1), (p : ℕ) < l → l < b → T (x.obj b) (x.obj l)

theorem IsPivot.unique {x : ComposableArrows C k} {p p' : Fin k} {b b' : Fin (k + 1)}
    (h : IsPivot Bot T x p b) (h' : IsPivot Bot T x p' b') : p = p' ∧ b = b' := by
  obtain rfl : b = b' := by
    rcases lt_trichotomy b b' with hb | hb | hb
    exacts [(h'.not_bot _ hb h.bot).elim, hb, (h.not_bot _ hb h'.bot).elim]
  refine ⟨?_, rfl⟩
  rcases lt_trichotomy (p : ℕ) p' with hp | hp | hp
  · exact (h'.not_mem (h.mem p'.castSucc hp h'.lt)).elim
  · exact Fin.ext hp
  · exact (h.not_mem (h'.mem p.castSucc hp h.lt)).elim

theorem exists_pivot {x : ComposableArrows C k} {b : Fin (k + 1)} (hb : Bot (x.obj b))
    (hb' : ∀ l < b, ¬ Bot (x.obj l)) (h : ∃ l < b, ¬ T (x.obj b) (x.obj l)) :
    ∃ p, IsPivot Bot T x p b := by
  classical
  let s : Finset (Fin (k + 1)) := Finset.univ.filter fun l ↦ l < b ∧ ¬ T (x.obj b) (x.obj l)
  have hs : s.Nonempty := h.imp fun l hl ↦ by simp [s, hl]
  obtain ⟨hmb, hm⟩ : s.max' hs < b ∧ ¬ T (x.obj b) (x.obj (s.max' hs)) := by
    simpa [s] using s.max'_mem hs
  refine ⟨⟨s.max' hs, by have := b.isLt; omega⟩, hmb, hb, hb', hm, fun l hl hl' ↦ ?_⟩
  by_contra hT
  exact absurd (s.le_max' l (by simp [s, hl', hT])) (not_le.2 hl)

/-- The vertex after the pivot is the bottom one or just before it. -/
theorem IsPivot.mem_succ {x : ComposableArrows C k} {p : Fin k} {b : Fin (k + 1)}
    (h : IsPivot Bot T x p b) : T (x.obj b) (x.obj p.succ) ∨ x.obj p.succ = x.obj b := by
  rcases lt_or_eq_of_le (show (p : ℕ) + 1 ≤ b from h.lt) with hl | hl
  · exact Or.inl (h.mem _ (by simp) hl)
  · exact Or.inr (congrArg x.obj (Fin.ext hl))

theorem IsReflection.of_arrow_eq {w y L y' L' : C} {η : y ⟶ L} {η' : y' ⟶ L'}
    (h : IsReflection T w η) (e : Arrow.mk η' = Arrow.mk η) : IsReflection T w η' := by
  obtain rfl : y' = y := congrArg (·.left) e
  obtain rfl : L' = L := congrArg (·.right) e
  obtain rfl : η' = η := Arrow.mk_injective _ _ e
  exact h

/-- The conditions on the marked objects and on the subcomplex. -/
structure Data (Bot : C → Prop) (T : C → C → Prop) (S : (nerve C).Subcomplex) : Prop where
  bot_of_hom : ∀ {y z : C}, (y ⟶ z) → Bot y → Bot z
  not_bot : ∀ {w z : C}, T w z → ¬ Bot z
  exists_reflection : ∀ {y w : C}, Bot w → ¬ Bot y → ¬ T w y → (y ⟶ w) →
    ∃ (L : C) (η : y ⟶ L), IsReflection T w η
  exists_vertex : ∀ (k : ℕ) (x : (nerve C) _⦋k⦌), x ∉ S.obj _ → ∃ b : Fin (k + 1),
    Bot (x.obj b) ∧ (∀ l < b, ¬ Bot (x.obj l)) ∧ ∃ l < b, ¬ T (x.obj b) (x.obj l)
  omit_notMem : ∀ (k : ℕ) (x : (nerve C) _⦋k + 1⦌) (p : Fin k) (b : Fin (k + 1)),
    x ∉ S.obj _ → IsPivot Bot T x p.castSucc b.succ → T (x.obj b.succ) (x.obj p.castSucc.succ) →
    IsReflection T (x.obj b.succ) (x.map (homOfLE (Fin.castSucc_le_succ p.castSucc))) →
      (nerve C).δ p.castSucc.succ x ∉ S.obj _

/-- The face omitting the vertex after `p`. -/
abbrev face (y : ComposableArrows C (k + 1)) (p : Fin k) : ComposableArrows C k :=
  (nerve C).δ p.castSucc.succ y

theorem face_obj_le (y : ComposableArrows C (k + 1)) {p : Fin k} {l : Fin (k + 1)}
    (h : (l : ℕ) ≤ p) : (face y p).obj l = y.obj l.castSucc :=
  congrArg y.obj (Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simp; omega)))

theorem face_obj_gt (y : ComposableArrows C (k + 1)) {p : Fin k} {l : Fin (k + 1)}
    (h : (p : ℕ) < l) : (face y p).obj l = y.obj l.succ :=
  congrArg y.obj (Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega))

/-- A chain whose vertex after the pivot is the reflection of the pivot. -/
structure IsInserted (Bot : C → Prop) (T : C → C → Prop) (y : ComposableArrows C (k + 1))
    (p : Fin k) (b : Fin (k + 1)) : Prop where
  pivot : IsPivot Bot T y p.castSucc b.succ
  mem : T (y.obj b.succ) (y.obj p.castSucc.succ)
  step : step y p.castSucc = reflArrow T (y.obj b.succ) (y.obj p.castSucc.castSucc)

variable {S : (nerve C).Subcomplex} (hD : Data Bot T S)

include hD in
theorem isPivot_face {y : ComposableArrows C (k + 1)} {p : Fin k} {b : Fin (k + 1)}
    (hT : T (y.obj b.succ) (y.obj p.castSucc.succ)) :
    IsPivot Bot T (face y p) p b ↔ IsPivot Bot T y p.castSucc b.succ := by
  have hsucc : ∀ l : Fin (k + 2), (l : ℕ) = p + 1 → y.obj l = y.obj p.castSucc.succ :=
    fun l hl ↦ congrArg y.obj (Fin.ext (by simpa using hl))
  constructor
  · rintro ⟨hlt, hbot, hnb, hnm, hm⟩
    rw [face_obj_gt y hlt] at hbot hnm hm
    rw [face_obj_le y (l := p.castSucc) (by simp)] at hnm
    refine ⟨by simp; omega, hbot, fun l hl ↦ ?_, hnm, fun l hl hl' ↦ ?_⟩
    · rw [Fin.lt_def] at hl
      simp only [Fin.val_succ] at hl
      rcases lt_trichotomy (l : ℕ) (p + 1) with h | h | h
      · have := hnb ⟨l, by omega⟩ (Fin.lt_def.2 (by simp; omega))
        rwa [face_obj_le y (l := ⟨l, by omega⟩) (by simp; omega)] at this
      · exact hsucc l h ▸ hD.not_bot hT
      · have := hnb ⟨(l : ℕ) - 1, by omega⟩ (Fin.lt_def.2 (by simp; omega))
        rwa [face_obj_gt y (l := ⟨(l : ℕ) - 1, by omega⟩) (by simp; omega),
          show (⟨(l : ℕ) - 1, _⟩ : Fin (k + 1)).succ = l from Fin.ext (by simp; omega)] at this
    · rw [Fin.lt_def] at hl'
      simp only [Fin.val_succ, Fin.val_castSucc] at hl hl'
      by_cases h : (l : ℕ) = p + 1
      · exact hsucc l h ▸ hT
      · have := hm ⟨(l : ℕ) - 1, by omega⟩ (by simp; omega) (Fin.lt_def.2 (by simp; omega))
        rwa [face_obj_gt y (l := ⟨(l : ℕ) - 1, by omega⟩) (by simp; omega),
          show (⟨(l : ℕ) - 1, _⟩ : Fin (k + 1)).succ = l from Fin.ext (by simp; omega)] at this
  · rintro ⟨hlt, hbot, hnb, hnm, hm⟩
    have hlt' : (p : ℕ) < b := by
      by_contra h
      simp only [Fin.val_castSucc, Fin.val_succ] at hlt
      exact hD.not_bot hT (hsucc b.succ (by simp; omega) ▸ hbot)
    have hb := face_obj_gt y hlt'
    refine ⟨hlt', hb ▸ hbot, fun l hl ↦ ?_, ?_, fun l hl hl' ↦ ?_⟩
    · rw [Fin.lt_def] at hl
      by_cases h : (l : ℕ) ≤ p
      · exact face_obj_le y h ▸ hnb _ (Fin.lt_def.2 (by simp; omega))
      · exact face_obj_gt y (not_le.1 h) ▸ hnb _ (Fin.lt_def.2 (by simp; omega))
    · rw [hb, face_obj_le y (l := p.castSucc) (by simp)]
      exact hnm
    · rw [hb, face_obj_gt y hl]
      exact hm _ (by simp; omega) (Fin.lt_def.2 (by simpa using hl'))

include hD in
theorem IsInserted.face {y : ComposableArrows C (k + 1)} {p : Fin k} {b : Fin (k + 1)}
    (h : IsInserted Bot T y p b) : IsPivot Bot T (NerveInsertion.face y p) p b :=
  (isPivot_face hD h.mem).2 h.pivot

theorem IsInserted.reflArrow_face {y : ComposableArrows C (k + 1)} {p : Fin k} {b : Fin (k + 1)}
    (h : IsInserted Bot T y p b) (hp : (p : ℕ) < b) :
    reflArrow T ((NerveInsertion.face y p).obj b) ((NerveInsertion.face y p).obj p.castSucc) =
      NerveChain.step y p.castSucc := by
  rw [h.step, face_obj_gt y hp, face_obj_le y (l := p.castSucc) (by simp)]

/-- Arrows out of a reflection are known by their composites with it. -/
theorem eq_of_comp_eq {w y₀ L : C} {η : y₀ ⟶ L} (hη : IsReflection T w η) {a b c a' b' c' : C}
    {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'} (hf : Arrow.mk f = Arrow.mk η)
    (hf' : Arrow.mk f' = Arrow.mk η) (h : Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g'))
    (hc : T w c ∨ c = w) : Arrow.mk g = Arrow.mk g' := by
  obtain rfl : a = y₀ := congrArg (·.left) hf
  obtain rfl : b = L := congrArg (·.right) hf
  obtain rfl : a' = a := congrArg (·.left) hf'
  obtain rfl : b' = b := congrArg (·.right) hf'
  obtain rfl : f = η := by simpa using Arrow.mk_injective _ _ hf
  obtain rfl : f' = f := by simpa using Arrow.mk_injective _ _ hf'
  obtain rfl : c' = c := (congrArg (·.right) h).symm
  rw [(hη.2 c' hc).1 (Arrow.mk_injective _ _ h)]

theorem mk_comp_of_eq_id {a b c d : C} (f : a ⟶ b) {g : b ⟶ c}
    (h : Arrow.mk g = Arrow.mk (𝟙 d)) : Arrow.mk (f ≫ g) = Arrow.mk f := by
  obtain rfl : b = d := congrArg (·.left) h
  obtain rfl : c = b := congrArg (·.right) h
  rw [show g = 𝟙 c from Arrow.mk_injective _ _ h, Category.comp_id]

/-- The steps around the vertex after `p` compose to that of the face. -/
theorem step_face (y : ComposableArrows C (k + 1)) (p : Fin k) :
    NerveChain.step (face y p) p = Arrow.mk (y.map (homOfLE (Fin.castSucc_le_succ p.castSucc)) ≫
      y.map (homOfLE (show p.castSucc.succ ≤ p.succ.succ by simp [Fin.le_def]))) :=
  step_δ_eq y p

theorem step_succ (y : ComposableArrows C (k + 1)) (p : Fin k) :
    NerveChain.step y p.succ =
      Arrow.mk (y.map (homOfLE (show p.castSucc.succ ≤ p.succ.succ by simp [Fin.le_def]))) :=
  map_arrow y rfl rfl _ _

include hD in
theorem IsInserted.exists_reflection {y : ComposableArrows C (k + 1)} {p : Fin k}
    {b : Fin (k + 1)} (h : IsInserted Bot T y p b) : ∃ (L : C) (η : y.obj p.castSucc.castSucc ⟶ L),
      IsReflection T (y.obj b.succ) η ∧
        Arrow.mk (y.map (homOfLE (Fin.castSucc_le_succ p.castSucc))) = Arrow.mk η := by
  obtain ⟨L, η, hη, e⟩ := exists_reflArrow_eq (hD.exists_reflection h.pivot.bot
    (h.pivot.not_bot _ h.pivot.lt) h.pivot.not_mem
    (y.map (homOfLE (Fin.le_def.2 h.pivot.lt.le))))
  exact ⟨L, η, hη, h.step.trans e⟩

include hD in
/-- The inserted chain is determined by its face. -/
theorem IsInserted.unique {y y' : ComposableArrows C (k + 1)} {p : Fin k} {b : Fin (k + 1)}
    (h : IsInserted Bot T y p b) (h' : IsInserted Bot T y' p b)
    (e : NerveInsertion.face y p = NerveInsertion.face y' p) : y = y' := by
  have hp := (h.face hD).lt
  have h₁ : NerveChain.step y p.castSucc = NerveChain.step y' p.castSucc := by
    rw [← h.reflArrow_face hp, ← h'.reflArrow_face hp, e]
  refine ext_insert e h₁ ?_
  obtain ⟨L, η, hη, hL⟩ := h.exists_reflection hD
  rw [step_succ, step_succ]
  refine eq_of_comp_eq hη hL (h₁.symm.trans hL) ?_ ?_
  · rw [← step_face, ← step_face, e]
  · have := (h.face hD).mem_succ
    rwa [face_obj_gt y hp, face_obj_gt y (l := p.succ) (by simp)] at this

include hD in
/-- The step of the face is the reflection only if the following step is an identity. -/
theorem IsInserted.step_succ_eq_id {y : ComposableArrows C (k + 1)} {p : Fin k}
    {b : Fin (k + 1)} (h : IsInserted Bot T y p b)
    (e : NerveChain.step (NerveInsertion.face y p) p = reflArrow T
      ((NerveInsertion.face y p).obj b) ((NerveInsertion.face y p).obj p.castSucc)) :
    NerveChain.step y p.succ = Arrow.mk (𝟙 (y.obj p.succ.castSucc)) := by
  have hp := (h.face hD).lt
  rw [h.reflArrow_face hp] at e
  obtain ⟨L, η, hη, hL⟩ := h.exists_reflection hD
  rw [step_succ]
  refine (eq_of_comp_eq hη hL hL (g' := 𝟙 (y.obj p.castSucc.succ)) ?_ ?_).trans ?_
  · rw [← step_face, e]
    simp
  · have := (h.face hD).mem_succ
    rwa [face_obj_gt y hp, face_obj_gt y (l := p.succ) (by simp)] at this
  · rw [Fin.succ_castSucc]

omit hD in
theorem IsInserted.step_ne_id {y : ComposableArrows C (k + 1)} {p : Fin k} {b : Fin (k + 1)}
    (h : IsInserted Bot T y p b) :
    NerveChain.step y p.castSucc ≠ Arrow.mk (𝟙 (y.obj p.castSucc.castSucc)) := fun e ↦ by
  have e' : y.obj p.castSucc.succ = y.obj p.castSucc.castSucc := congrArg (·.right) e
  exact h.pivot.not_mem (e' ▸ h.mem)

include hD in
theorem exists_inserted {x : ComposableArrows C k} {p : Fin k} {b : Fin (k + 1)}
    (h : IsPivot Bot T x p b) :
    ∃ y : ComposableArrows C (k + 1), face y p = x ∧ IsInserted Bot T y p b := by
  obtain ⟨L, η, hη, e⟩ := exists_reflArrow_eq (hD.exists_reflection h.bot
    (h.not_bot p.castSucc h.lt) h.not_mem (x.map (homOfLE (Fin.le_def.2 h.lt.le))))
  obtain ⟨g, hg⟩ := (hη.2 _ h.mem_succ).2 (x.map (homOfLE (Fin.castSucc_le_succ p)))
  obtain ⟨y, rfl, h₁, h₂⟩ := exists_insert x p η g hg
  have hT : T (y.obj b.succ) (y.obj p.castSucc.succ) := by
    have hL : y.obj p.castSucc.succ = L := congrArg (·.right) h₁
    rw [hL, ← face_obj_gt y h.lt]
    exact hη.1
  refine ⟨y, rfl, (isPivot_face hD hT).1 h, hT, ?_⟩
  rw [h₁, ← e, ← face_obj_gt y h.lt, ← face_obj_le y (p := p) (l := p.castSucc) (by simp)]

include hD in
theorem IsInserted.face_mem_nonDegenerate {y : ComposableArrows C (k + 1)} {p : Fin k}
    {b : Fin (k + 1)} (h : IsInserted Bot T y p b)
    (hy : (y : (nerve C) _⦋k + 1⦌) ∈ (nerve C).nonDegenerate (k + 1)) :
    (NerveInsertion.face y p : (nerve C) _⦋k⦌) ∈ (nerve C).nonDegenerate k := by
  rw [mem_nonDegenerate_iff] at hy ⊢
  intro i
  rcases lt_trichotomy (i : ℕ) p with hi | hi | hi
  · rw [NerveInsertion.face, step_δ_lt y (by simp; omega)]
    exact fun e ↦
      hy _ (e.trans (congrArg (fun c ↦ Arrow.mk (𝟙 c)) (face_obj_le y (by simp; omega))))
  · obtain rfl := Fin.ext hi
    intro e
    have h' := h.face hD
    have he : (NerveInsertion.face y i).obj i.succ = (NerveInsertion.face y i).obj i.castSucc :=
      congrArg (·.right) e
    rcases h'.mem_succ with hm | hm
    · exact h'.not_mem (he ▸ hm)
    · exact h'.not_bot _ h'.lt ((hm.symm.trans he) ▸ h'.bot)
  · rw [NerveInsertion.face, step_δ_ge y (by simp; omega)]
    exact fun e ↦ hy _ (e.trans (congrArg (fun c ↦ Arrow.mk (𝟙 c))
      ((face_obj_gt y (by simp; omega)).trans (congrArg y.obj (Fin.succ_castSucc i)))))

include hD in
theorem IsInserted.mem_nonDegenerate {y : ComposableArrows C (k + 1)} {p : Fin k}
    {b : Fin (k + 1)} (h : IsInserted Bot T y p b)
    (hy : (NerveInsertion.face y p : (nerve C) _⦋k⦌) ∈ (nerve C).nonDegenerate k)
    (hne : NerveChain.step (NerveInsertion.face y p) p ≠ reflArrow T
      ((NerveInsertion.face y p).obj b) ((NerveInsertion.face y p).obj p.castSucc)) :
    (y : (nerve C) _⦋k + 1⦌) ∈ (nerve C).nonDegenerate (k + 1) := by
  rw [mem_nonDegenerate_iff] at hy ⊢
  intro i
  rcases lt_trichotomy (i : ℕ) p with hi | hi | hi
  · obtain ⟨j, rfl⟩ : ∃ j : Fin k, i = j.castSucc := ⟨⟨i, by omega⟩, rfl⟩
    rw [← step_δ_lt y (p := p.castSucc.succ) (by simp at hi ⊢; omega)]
    exact fun e ↦ hy j (e.trans (congrArg (fun c ↦ Arrow.mk (𝟙 c))
      (face_obj_le y (by simp at hi ⊢; omega)).symm))
  · obtain rfl : i = p.castSucc := Fin.ext hi
    exact h.step_ne_id
  · by_cases hi' : (i : ℕ) = p + 1
    · obtain rfl : i = p.succ := Fin.ext hi'
      intro e
      refine hne ?_
      rw [h.reflArrow_face (h.face hD).lt, step_face]
      exact mk_comp_of_eq_id _ ((step_succ y p).symm.trans e)
    · obtain ⟨j, rfl⟩ : ∃ j : Fin k, i = j.succ := ⟨⟨i - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      rw [← step_δ_ge y (p := p.castSucc.succ) (by simp at hi hi' ⊢; omega)]
      exact fun e ↦ hy j (e.trans (congrArg (fun c ↦ Arrow.mk (𝟙 c))
        ((congrArg y.obj (Fin.succ_castSucc j).symm).trans
          (face_obj_gt y (by simp at hi hi' ⊢; omega)).symm)))

/-- The order of insertion among chains of one dimension. -/
def order (k : ℕ) (p : Fin k) (b : Fin (k + 1)) : ℕ :=
  (k - b) * (k + 1) + p

include hD in
/-- The other faces of an inserted chain waiting for insertions come earlier. -/
theorem IsInserted.order_lt {y : ComposableArrows C (k + 1)} {p q : Fin k} {b c : Fin (k + 1)}
    (h : IsInserted Bot T y p b) {i : Fin (k + 2)} (hi : i ≠ p.castSucc.succ)
    {z : ComposableArrows C k} (hz : (nerve C).δ i y = z) (hq : IsPivot Bot T z q c)
    (hne : NerveChain.step z q ≠ reflArrow T (z.obj c) (z.obj q.castSucc)) :
    order k q c < order k p b := by
  have hpb := (h.face hD).lt
  have hlo : ∀ l : Fin (k + 1), (l : ℕ) < i → z.obj l = y.obj l.castSucc := fun l hl ↦ hz ▸
    congrArg y.obj (Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by simpa using hl)))
  have hhi : ∀ l : Fin (k + 1), (i : ℕ) ≤ l → z.obj l = y.obj l.succ := fun l hl ↦ hz ▸
    congrArg y.obj (Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by simpa using hl)))
  have hnb := h.pivot.not_bot
  by_cases hib : (b : ℕ) + 1 ≤ i
  · have hc : (b : ℕ) < c := by
      by_contra hc
      exact hnb c.castSucc (Fin.lt_def.2 (by simp; omega)) (hlo c (by omega) ▸ hq.bot)
    have h₁ : k - (c : ℕ) + 1 ≤ k - b := by omega
    have h₂ := Nat.mul_le_mul_right (k + 1) h₁
    unfold order
    rw [Nat.add_mul, one_mul] at h₂
    omega
  · obtain rfl : b = c := by
      rcases lt_trichotomy b c with hbc | hbc | hbc
      · exact (hq.not_bot b hbc (hhi b (by omega) ▸ h.pivot.bot)).elim
      · exact hbc
      · rw [Fin.lt_def] at hbc
        refine absurd hq.bot ?_
        by_cases hci : (c : ℕ) < i
        · exact hlo c hci ▸ hnb _ (Fin.lt_def.2 (by simp; omega))
        · exact hhi c (not_lt.1 hci) ▸ hnb _ (Fin.lt_def.2 (by simp; omega))
    have hzb : z.obj b = y.obj b.succ := hhi b (by omega)
    have hi' : (i : ℕ) ≠ p + 1 := fun e ↦ hi (Fin.ext (by simpa using e))
    by_cases hip : (i : ℕ) ≤ p
    · have hqp : (q : ℕ) < p := by
        by_contra hqp
        refine hq.not_mem ?_
        rw [hzb, hhi q.castSucc (by simp; omega)]
        exact h.pivot.mem _ (by simp; omega) (Fin.lt_def.2 (by simpa using hq.lt))
      unfold order
      omega
    · have hzp : z.obj p.castSucc = y.obj p.castSucc.castSucc := hlo _ (by simp; omega)
      have hp : IsPivot Bot T z p b := by
        refine ⟨hpb, hq.bot, hq.not_bot, ?_, fun l hl hl' ↦ ?_⟩
        · rw [hzb, hzp]
          exact h.pivot.not_mem
        · rw [hzb]
          rw [Fin.lt_def] at hl'
          by_cases hli : (l : ℕ) < i
          · exact hlo l hli ▸ h.pivot.mem _ (by simp; omega) (Fin.lt_def.2 (by simp; omega))
          · exact hhi l (not_lt.1 hli) ▸ h.pivot.mem _ (by simp; omega)
              (Fin.lt_def.2 (by simpa using hl'))
      obtain ⟨rfl, -⟩ := hq.unique hp
      refine absurd ?_ hne
      rw [hzb, hzp, ← h.step, ← hz]
      exact step_δ_lt y (by omega)

/-- A nondegenerate chain outside the subcomplex which waits for an insertion. -/
structure Cell (Bot : C → Prop) (T : C → C → Prop) (S : (nerve C).Subcomplex) where
  /-- The dimension. -/
  dim : ℕ
  /-- The chain. -/
  chain : (nerve C) _⦋dim⦌
  /-- The pivot. -/
  p : Fin dim
  /-- The first bottom vertex. -/
  b : Fin (dim + 1)
  pivot : IsPivot Bot T chain p b
  nonDegenerate : chain ∈ (nerve C).nonDegenerate dim
  notMem : chain ∉ S.obj _
  step_ne : NerveChain.step chain p ≠ reflArrow T (chain.obj b) (chain.obj p.castSucc)

include hD in
/-- A missing nondegenerate chain is a waiting one or an inserted one over one. -/
theorem exists_cell {k : ℕ} (x : (nerve C) _⦋k⦌) (hx : x ∈ (nerve C).nonDegenerate k)
    (hx' : x ∉ S.obj _) : ∃ s : Cell Bot T S, SSet.S.mk x = SSet.S.mk s.chain ∨
      ∃ y : (nerve C) _⦋s.dim + 1⦌, SSet.S.mk x = SSet.S.mk y ∧
        IsInserted Bot T y s.p s.b ∧ face y s.p = s.chain := by
  obtain ⟨b, hb, hb', hl⟩ := hD.exists_vertex k x hx'
  obtain ⟨p, hp⟩ := exists_pivot (x := x) hb hb' hl
  by_cases he : step x p = reflArrow T (x.obj b) (x.obj p.castSucc)
  · obtain ⟨L, η, hη, e⟩ := exists_reflArrow_eq (hD.exists_reflection hp.bot
      (hp.not_bot p.castSucc hp.lt) hp.not_mem (x.map (homOfLE (Fin.le_def.2 hp.lt.le))))
    have hT : T (x.obj b) (x.obj p.succ) :=
      (congrArg (·.right) (he.trans e) : x.obj p.succ = L) ▸ hη.1
    have hpb : (p : ℕ) + 1 < b := lt_of_le_of_ne hp.lt fun e' ↦
      hD.not_bot hT ((congrArg x.obj (Fin.ext e') : x.obj p.succ = x.obj b) ▸ hp.bot)
    obtain _ | k := k
    · exact p.elim0
    obtain ⟨q, rfl⟩ : ∃ q : Fin k, p = q.castSucc := ⟨⟨p, by omega⟩, rfl⟩
    obtain ⟨c, rfl⟩ : ∃ c : Fin (k + 1), b = c.succ :=
      ⟨⟨b - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    have hI : IsInserted Bot T x q c := ⟨hp, hT, he⟩
    exact ⟨⟨k, face x q, q, c, hI.face hD, hI.face_mem_nonDegenerate hD hx,
      hD.omit_notMem k x q c hx' hp hT (hη.of_arrow_eq (he.trans e)), fun e' ↦
        (mem_nonDegenerate_iff.1 hx) _ (hI.step_succ_eq_id hD e')⟩, Or.inr ⟨x, rfl, hI, rfl⟩⟩
  · exact ⟨⟨k, x, p, b, hp, hx, hx', he⟩, Or.inl rfl⟩

/-- The inserted chain over a waiting one. -/
noncomputable def Cell.inserted (s : Cell Bot T S) : (nerve C) _⦋s.dim + 1⦌ :=
  (exists_inserted hD s.pivot).choose

theorem Cell.face_inserted (s : Cell Bot T S) : face (s.inserted hD) s.p = s.chain :=
  (exists_inserted hD s.pivot).choose_spec.1

theorem Cell.isInserted (s : Cell Bot T S) : IsInserted Bot T (s.inserted hD) s.p s.b :=
  (exists_inserted hD s.pivot).choose_spec.2

omit hD in
theorem Cell.eq_of_chain {s t : Cell Bot T S} (h : SSet.S.mk s.chain = SSet.S.mk t.chain) :
    s = t := by
  obtain ⟨d, x, p, b, hp, h₁, h₂, h₃⟩ := s
  obtain ⟨d', x', p', b', hp', h₁', h₂', h₃'⟩ := t
  obtain rfl : d = d' := congrArg SSet.S.dim h
  obtain rfl : x = x' := ((SSet.S.ext_iff _ _).1 h :)
  obtain ⟨rfl, rfl⟩ := hp.unique hp'
  rfl

include hD in
theorem Cell.eq_of_inserted {s t : Cell Bot T S}
    (h : SSet.S.mk (s.inserted hD) = SSet.S.mk (t.inserted hD)) : s = t := by
  obtain ⟨d, x, p, b, hp, h₁, h₂, h₃⟩ := s
  obtain ⟨d', x', p', b', hp', h₁', h₂', h₃'⟩ := t
  obtain rfl : d = d' := Nat.succ.inj (congrArg SSet.S.dim h)
  have hy := (SSet.S.ext_iff _ _).1 h
  have hI := Cell.isInserted hD ⟨d, x, p, b, hp, h₁, h₂, h₃⟩
  have hI' := Cell.isInserted hD ⟨d, x', p', b', hp', h₁', h₂', h₃'⟩
  rw [← hy] at hI'
  obtain ⟨e₁, e₂⟩ := hI.pivot.unique hI'.pivot
  obtain rfl := Fin.castSucc_injective _ e₁
  obtain rfl := Fin.succ_injective _ e₂
  obtain rfl : x = x' := (Cell.face_inserted hD ⟨d, x, p, b, hp, h₁, h₂, h₃⟩).symm.trans
    ((congrArg (face · p) hy).trans (Cell.face_inserted hD ⟨d, x', p, b, hp', h₁', h₂', h₃'⟩))
  rfl

include hD in
/-- The pairing of waiting chains with the inserted ones. -/
noncomputable def pairingCore : S.PairingCore where
  ι := Cell Bot T S
  dim s := s.dim
  simplex s := s.inserted hD
  index s := s.p.castSucc.succ
  nonDegenerate₁ s := (s.isInserted hD).mem_nonDegenerate hD
    ((s.face_inserted hD).symm ▸ s.nonDegenerate) ((s.face_inserted hD).symm ▸ s.step_ne)
  nonDegenerate₂ s := Eq.mpr (congrArg (· ∈ _) (s.face_inserted hD)) s.nonDegenerate
  notMem₁ s h := s.notMem (s.face_inserted hD ▸ S.map _ h)
  notMem₂ s := Eq.mpr (congrArg (· ∉ _) (s.face_inserted hD)) s.notMem
  injective_type₁' := Cell.eq_of_inserted hD
  injective_type₂' {s t} h := by
    refine Cell.eq_of_chain ?_
    rwa [← s.face_inserted hD, ← t.face_inserted hD]
  type₁_ne_type₂' s t h := by
    obtain ⟨d, x, p, b, hp, h₁, h₂, h₃⟩ := t
    obtain rfl : s.dim + 1 = d := congrArg SSet.S.dim h
    have hy : s.inserted hD = x := ((SSet.S.ext_iff _ _).1 h).trans (Cell.face_inserted hD _)
    subst hy
    obtain ⟨rfl, rfl⟩ := hp.unique (s.isInserted hD).pivot
    exact h₃ (s.isInserted hD).step
  surjective' x := by
    obtain ⟨k, x, hx, hx', rfl⟩ := x.mk_surjective
    obtain ⟨s, h | ⟨y, h, hI, hf⟩⟩ := exists_cell hD x hx hx'
    · exact ⟨s, Or.inr (h.trans (congrArg SSet.S.mk (s.face_inserted hD).symm))⟩
    · refine ⟨s, Or.inl (h.trans (congrArg SSet.S.mk ?_))⟩
      exact hI.unique hD (s.isInserted hD) (hf.trans (s.face_inserted hD).symm)

theorem pairingCore_isProper : (pairingCore hD).IsProper where
  isUniquelyCodimOneFace s := by
    refine (SSet.S.IsUniquelyCodimOneFace.iff _ _).2 ⟨s.p.castSucc.succ, rfl, fun i hi ↦ ?_⟩
    by_contra hne
    exact lt_irrefl _ ((s.isInserted hD).order_lt hD hne
      (hi.trans (s.face_inserted hD)) s.pivot s.step_ne)

theorem pairingCore_isRegular : (pairingCore hD).IsRegular := by
  have := pairingCore_isProper hD
  refine SSet.Subcomplex.PairingCore.WeakRankFunction.isRegular (α := ℕ)
    { rank := fun s : Cell Bot T S ↦ order s.dim s.p s.b
      lt := fun {s t} hst hd ↦ ?_ }
  obtain ⟨hne, hlt⟩ := hst
  obtain ⟨f, hf, hfs⟩ := SSet.N.le_iff_exists_mono.1 hlt.le
  obtain ⟨d, x, p, b, hp, h₁, h₂, h₃⟩ := s
  obtain rfl : d = t.dim := hd
  change (⦋t.dim⦌ ⟶ ⦋t.dim + 1⦌) at f
  have : Mono (show ⦋t.dim⦌ ⟶ ⦋t.dim + 1⦌ from f) := hf
  obtain ⟨i, rfl⟩ := SimplexCategory.eq_δ_of_mono f
  have hx : (nerve C).δ i (t.inserted hD) = x := hfs.trans (Cell.face_inserted hD _)
  refine (t.isInserted hD).order_lt hD ?_ hx hp h₃
  rintro rfl
  exact hne (Cell.eq_of_chain (congrArg SSet.S.mk (hx.symm.trans (t.face_inserted hD))))

include hD in
/-- A subcomplex missing only chains which pair by insertion is inner anodyne. -/
theorem innerAnodyneExtensions_ι : SSet.innerAnodyneExtensions S.ι := by
  have := pairingCore_isRegular hD
  have : (pairingCore hD).IsInner :=
    { ne_zero := fun s ↦ Fin.succ_ne_zero s.p.castSucc
      ne_last := fun (s : Cell Bot T S) (h : (s.p.castSucc.succ : Fin (s.dim + 2)) = Fin.last _) ↦
        s.p.isLt.ne (Nat.succ.inj (congrArg Fin.val h)) }
  exact (pairingCore hD).pairing.innerAnodyneExtensions

end Canon.NerveInsertion
