import Canon.Lemmas.Supplements.CobordismAction.FlatSnake
import Canon.Lemmas.Supplements.CobordismAction.Proofs.TensorPlane

/-!
# A framed strip that turns twice is a configuration

Fix the numbers of intervals of the framed bordisms of dimension three in all directions but the
first, and let the number of their labels vary.  In this bisimplicial space a strip that turns twice
is a configuration of two slabs: between the turns it has three strands, the first turn joins two of
them and the second turn the middle one and the third, and the whole strip can be straightened.

## Main definitions

* `Supplements.bordPlane κ`: the bisimplicial space of the framed bordisms.
* `Supplements.cutSnake`: the parts of the strip.

## Main results

* `Supplements.FlatTuple.IsIdle.isIdle`: flat bordisms that are idle.
* `Supplements.isConfiguration_cutSnake`: the configuration.
-/

open scoped ContDiff Topology
open CategoryTheory Simplicial Opposite HigherBord HigherFusion HigherCat
open HigherCat.Bridge CobordismLow CobordismSingularities

noncomputable section

namespace Supplements

variable {κ : Fin 3 → SimplexCategory} {n m m' a a' : ℕ}

variable (κ) in
/-- The framed bordisms of dimension three with the number of labels and of intervals in the first
direction as indices, and the other numbers of intervals fixed. -/
abbrev bordPlane : SimplicialObject (SimplicialObject SSet.{0}) :=
  (tensorPlane κ).obj (PBordFrGamma 3 3)

section Idle

/-- A path of framed bordisms joins its ends. -/
theorem π₀_mk_eq_of_path {P : (Fin 3 → SimplexCategory)ᵒᵖ}
    (p : FramedTuple m (fun i => (P.unop i).len) 1) :
    SSet.π₀.mk (X := ((PBordFrGamma 3 3).obj (m : ℕ)).obj P)
        (p.spatial (OrderHom.const (Fin 1) (0 : Fin 2))) =
      SSet.π₀.mk (X := ((PBordFrGamma 3 3).obj (m : ℕ)).obj P)
        (p.spatial (OrderHom.const (Fin 1) (1 : Fin 2))) :=
  SSet.π₀.sound (SSet.Edge.mk p
    (congrArg (fun f : Fin 1 → Fin 2 => p.spatial f) (funext fun i => by fin_cases i; rfl))
    (congrArg (fun f : Fin 1 → Fin 2 => p.spatial f) (funext fun i => by fin_cases i; rfl)))

/-- Flat bordisms whose times are independent everywhere are idle in the first direction. -/
theorem FlatTuple.IsIdle.isIdle {J : Cell} {r : ℕ}
    {X : FlatTuple J m (fun i => ((sliceFunctor 0 κ).obj ⦋1⦌ i).len) 0 r} (hX : X.IsIdle 0) :
    CobordismSingularities.IsIdle (bordPlane κ _⦋m⦌) X.framed := by
  let t : ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
  obtain ⟨p, hp₀, hp₁⟩ := X.exists_edge (fun i => ((sliceFunctor 0 κ).map t i).toOrderHom)
    fun i => match i with
      | 0 => .inr hX
      | 1 => .inl rfl
      | 2 => .inl rfl
  refine ⟨((bordPlane κ _⦋m⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (.op ⦋0⦌) X.framed, ?_⟩
  have h := π₀_mk_eq_of_path (P := .op ((sliceFunctor 0 κ).obj ⦋1⦌)) p
  rw [hp₀, hp₁] at h
  refine h.trans (congrArg SSet.π₀.mk ?_)
  exact congrArg (fun f => f.app (.op ⦋0⦌) X.framed) ((bordPlane κ _⦋m⦌).map_comp
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (SimplexCategory.σ (0 : Fin 1)).op)

end Idle

section Snake

variable {δ : ℝ} {g₁ : κ 1 ⟶ ⦋2⦌} {g₂ : κ 2 ⟶ ⦋n⦌} {φ : ⦋a⦌ ⟶ ⦋2⦌}

/-- The selection of intervals given by a varying map in the first direction. -/
def planeSelection (φ : ⦋a⦌ ⟶ ⦋2⦌) (g₁ : κ 1 ⟶ ⦋2⦌) (g₂ : κ 2 ⟶ ⦋n⦌) :
    ∀ i, Fin (((sliceFunctor 0 κ).obj ⦋a⦌ i).len + 1) →o Fin (snakeLength n i + 1) := fun i =>
  match i with
  | 0 => φ.toOrderHom
  | 1 => g₁.toOrderHom
  | 2 => g₂.toOrderHom

/-- Selections of selected intervals. -/
theorem planeSelection_comp (φ : ⦋a⦌ ⟶ ⦋2⦌) (ψ : ⦋a'⦌ ⟶ ⦋a⦌) :
    (fun i => (planeSelection φ g₁ g₂ i).comp ((sliceFunctor 0 κ).map ψ i).toOrderHom) =
      planeSelection (ψ ≫ φ) g₁ g₂ := by
  funext i
  match i with
  | 0 => rfl
  | 1 => exact OrderHom.comp_id _
  | 2 => exact OrderHom.comp_id _

/-- Planes without points over the selected intervals. -/
structure IsCutting (δ : ℝ) (g₁ : κ 1 ⟶ ⦋2⦌) (g₂ : κ 2 ⟶ ⦋n⦌) (φ : ⦋a⦌ ⟶ ⦋2⦌)
    (b : Fin (m + 1) → EReal) : Prop where
  /-- The planes are in order. -/
  monotone : Monotone b
  /-- The planes have no points. -/
  misses : MissesPlanes (fun i => (snakeIntervals n 0 i).reindex (planeSelection φ g₁ g₂ i))
    (snakeTime δ fun _ => 1) b

/-- Planes without points over some intervals have none over fewer. -/
theorem IsCutting.map {b : Fin (m + 1) → EReal} (h : IsCutting δ g₁ g₂ φ b) (ψ : ⦋a'⦌ ⟶ ⦋a⦌) :
    IsCutting δ g₁ g₂ (ψ ≫ φ) b :=
  ⟨h.monotone, planeSelection_comp (g₁ := g₁) (g₂ := g₂) φ ψ ▸ h.misses.reindex
    fun i => ((sliceFunctor 0 κ).map ψ i).toOrderHom⟩

/-- Some of the planes. -/
theorem IsCutting.comp {b : Fin (m + 1) → EReal} (h : IsCutting δ g₁ g₂ φ b) (θ : ⦋m'⦌ ⟶ ⦋m⦌) :
    IsCutting δ g₁ g₂ φ (b ∘ θ.toOrderHom) :=
  ⟨h.monotone.comp θ.toOrderHom.monotone, h.misses.comp _⟩

variable (hδ : |δ| = 1) (hg : g₁.toOrderHom 0 ≠ 0)

include hδ hg in
/-- The times over the selected intervals are independent at the cuts. -/
theorem isTimeMap_planeSelection :
    IsTimeMap (fun i => (snakeIntervals n 0 i).reindex (planeSelection φ g₁ g₂ i))
      (snakeTime δ fun _ => 1) Set.univ :=
  (isSnakeSelection_const (g := planeSelection φ g₁ g₂) (by simp) hg fun _ => .inr rfl).isTimeMap hδ

/-- The parts of the strip between planes. -/
def cutSnake {b : Fin (m + 1) → EReal} (h : IsCutting δ g₁ g₂ φ b) :
    ((bordPlane κ _⦋m⦌) _⦋a⦌) _⦋0⦌ :=
  (slabTuple (isTimeMap_planeSelection hδ hg) h.monotone h.misses).framed

variable {b : Fin (m + 1) → EReal}

/-- The parts over fewer intervals of the first direction. -/
theorem cutSnake_map (h : IsCutting δ g₁ g₂ φ b) {φ' : ⦋a'⦌ ⟶ ⦋2⦌} (ψ : ⦋a'⦌ ⟶ ⦋a⦌)
    (h' : IsCutting δ g₁ g₂ φ' b) (hφ : ψ ≫ φ = φ') :
    ((bordPlane κ _⦋m⦌).map ψ.op).app (op ⦋0⦌) (cutSnake hδ hg h) = cutSnake hδ hg h' := by
  subst hφ
  exact (framed_slabTuple_reindex (isTimeMap_planeSelection hδ hg) h.monotone h.misses _).trans
    (framed_slabTuple_congr (congrArg (fun g i => (snakeIntervals n 0 i).reindex (g i))
      (planeSelection_comp φ ψ)) _ _ _ _ _)

/-- The parts between some of the planes. -/
theorem cutSnake_labels (h : IsCutting δ g₁ g₂ φ b) {b' : Fin (m' + 1) → EReal} (θ : ⦋m'⦌ ⟶ ⦋m⦌)
    (h' : IsCutting δ g₁ g₂ φ b') (hb : b ∘ θ.toOrderHom = b') :
    (((bordPlane κ).map θ.op).app (op ⦋a⦌)).app (op ⦋0⦌) (cutSnake hδ hg h) =
      cutSnake hδ hg h' := by
  subst hb
  exact framed_slabTuple_gamma (isTimeMap_planeSelection hδ hg) h.monotone h.misses θ.toOrderHom

include hg in
/-- Planes between the strands have no points over the intervals where the strands are apart. -/
theorem isCutting_of (hb : Monotone b) (h : ∀ j, b j = ⊥ ∨ b j = ⊤ ∨
    (∃ t : ℝ, b j = t ∧ δ * t = 3 ∧ φ.toOrderHom (Fin.last a) ≤ 1) ∨
      b j = (0 : ℝ) ∧ 1 ≤ φ.toOrderHom 0) : IsCutting δ g₁ g₂ φ b where
  monotone := hb
  misses q hq j hj := by
    rcases h j with h | h | ⟨t, h, ht, hφ⟩ | ⟨h, hφ⟩ <;> rw [h] at hj
    · exact EReal.coe_ne_bot _ hj
    · exact EReal.coe_ne_top _ hj
    · have h₁ : δ * q.1 1 = -3 := by
        rw [← ht, ← EReal.coe_injective hj]
        ring
      rcases snake_lt_or_gt (g := planeSelection φ g₁ g₂) hg rfl hφ hq with h₂ | h₂ <;> linarith
    · refine snake_ne_zero (g := planeSelection φ g₁ g₂) hg rfl hφ hq ?_
      rw [neg_eq_zero.1 (EReal.coe_injective hj), mul_zero]

/-- The outer strands are idle. -/
theorem isIdle_cutSnake {φ : ⦋1⦌ ⟶ ⦋2⦌} {b : Fin 2 → EReal} (h : IsCutting δ g₁ g₂ φ b)
    (hs : ∀ t : ℝ, (t : EReal) ∈ Set.Ioo (b 0) (b 1) → 3 < δ * t ∨ δ * t < 0) :
    CobordismSingularities.IsIdle (bordPlane κ _⦋1⦌) (cutSnake hδ hg h) := by
  refine FlatTuple.IsIdle.isIdle fun q hq w => exists_fderiv_snakeTime_eq contDiff_const
    (abs_pos.1 (hδ ▸ one_pos)) (fun _ => ?_) w
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hq.1
  obtain rfl := Subsingleton.elim β 0
  rcases hs _ hβ with h₁ | h₁
  · rw [snakeSlope, (hasDerivAt_snakeHeight_of_lt (by linarith)).deriv]
    exact one_ne_zero
  · rw [snakeSlope, (hasDerivAt_snakeHeight_of_gt (by linarith)).deriv]
    linarith

/-- Parts without points are idle. -/
theorem isIdle_cutSnake_empty {φ : ⦋0⦌ ⟶ ⦋2⦌} {b : Fin 2 → EReal} (h : IsCutting δ g₁ g₂ φ b)
    (hs : ∀ t : ℝ, (t : EReal) ∈ Set.Ioo (b 0) (b 1) →
      φ.toOrderHom 0 = 0 ∧ δ * t ≤ 3 ∨ φ.toOrderHom 0 = 2 ∧ 0 ≤ δ * t) :
    CobordismSingularities.IsIdle (bordPlane κ ⋙ (evaluation _ _).obj (op ⦋0⦌))
      (cutSnake hδ hg h) := by
  have h₀ : ∀ {m : ℕ}, IsCutting δ g₁ g₂ φ fun _ : Fin (m + 1) => ⊤ := fun {m} =>
    isCutting_of hg monotone_const fun _ => .inr (.inl rfl)
  refine ⟨cutSnake hδ hg (h₀ (m := 0)), congrArg SSet.π₀.mk ?_⟩
  refine Eq.trans ?_ (cutSnake_labels hδ hg (h₀ (m := 0)) (SimplexCategory.σ 0) (h₀ (m := 1))
    rfl).symm
  refine FlatTuple.framed_congr rfl (fun β => Set.ext fun q => and_congr_left fun hq => ?_)
    fun _ _ => .of_forall fun _ => ⟨rfl, rfl⟩
  obtain rfl := Subsingleton.elim β 0
  refine iff_of_false (fun hβ => ?_) fun hβ => lt_irrefl _ (hβ.1.trans hβ.2)
  rcases hs _ hβ with ⟨hφ, h₁⟩ | ⟨hφ, h₁⟩
  · linarith [snake_lt_neg_three (g := planeSelection φ g₁ g₂) (c := fun _ => 1) hg (by simp) hφ.le
      hq]
  · linarith [snake_pos (g := planeSelection φ g₁ g₂) (c := fun _ => 1) hg (by simp) hφ.ge hq]

/-- The whole strip, between intervals before and after the turns, is idle. -/
theorem isIdle_cutSnake_long (h : IsCutting δ g₁ g₂ (SimplexCategory.δ (1 : Fin 3)) ![⊥, ⊤]) :
    CobordismSingularities.IsIdle (bordPlane κ _⦋1⦌) (cutSnake hδ hg h) := by
  let g := planeSelection (κ := κ) (SimplexCategory.δ (1 : Fin 3)) g₁ g₂
  have h₀ : ∀ j, g 0 j ≠ (1 : Fin 3) := fun j => Fin.succAbove_ne 1 j
  have h₁ := spatial_straightForm (g := g) hδ hg h₀ (c := 1) (j := 0) (by simp)
    (by simp [straightForm])
  have h₂ := spatial_straightForm (g := g) hδ hg h₀ (c := 0) (j := 1) (by simp)
    (by simp [straightForm])
  have hp := π₀_mk_eq_of_path (P := op ((sliceFunctor 0 κ).obj ⦋1⦌))
    (slabTuple ((isSnakeSelection_straightForm hg h₀).isTimeMap hδ) monotone_bot_top
      missesPlanes_bot_top).framed
  rw [h₁, h₂] at hp
  obtain ⟨x, hx⟩ := FlatTuple.IsIdle.isIdle (κ := κ) (X := slabTuple
    ((isSnakeSelection_const (l := 0) (g := g) (c := 0) (by simp) hg fun j =>
      .inl (h₀ j)).isTimeMap hδ) monotone_bot_top missesPlanes_bot_top) fun q _ w =>
        exists_fderiv_snakeTime_eq contDiff_const (abs_pos.1 (hδ ▸ one_pos)) (fun _ => by
          have h : (fun w : ℝ => snakeHeight (0, w)) = fun w => w + 7 := by
            funext w
            simp [snakeHeight]
          rw [snakeSlope, h, deriv_add_const, deriv_id'']
          exact one_ne_zero) w
  exact ⟨x, hp.trans hx⟩

include hg in
/-- The plane between the first strand and the others, up to the second interval. -/
theorem isCutting_lower {t : ℝ} (ht : δ * t = 3) (hφ : φ.toOrderHom (Fin.last a) ≤ 1) :
    IsCutting δ g₁ g₂ φ ![⊥, (t : EReal), ⊤] := by
  refine isCutting_of hg (Fin.monotone_iff_le_succ.2 fun i => ?_) fun j => ?_
  · fin_cases i
    exacts [bot_le, le_top]
  · fin_cases j
    exacts [.inl rfl, .inr (.inr (.inl ⟨t, rfl, ht, hφ⟩)), .inr (.inl rfl)]

include hg in
/-- The plane between the last strand and the others, from the second interval on. -/
theorem isCutting_upper (hφ : 1 ≤ φ.toOrderHom 0) :
    IsCutting δ g₁ g₂ φ ![⊥, ((0 : ℝ) : EReal), ⊤] := by
  refine isCutting_of hg monotone_bot_zero_top fun j => ?_
  fin_cases j
  exacts [.inl rfl, .inr (.inr (.inr ⟨rfl, hφ⟩)), .inr (.inl rfl)]

/-- No planes. -/
theorem isCutting_bot_top : IsCutting δ g₁ g₂ φ ![⊥, ⊤] :=
  ⟨monotone_bot_top, missesPlanes_bot_top⟩

/-- The planes of a triangle. -/
theorem comp_mkOfLeComp_eq (b : Fin 4 → EReal) (p : Fin 4) :
    b ∘ (SimplexCategory.mkOfLeComp 0 (max 0 p) (max (max 0 p) 3) (le_max_left _ _)
      (le_max_left _ _)).toOrderHom = ![b 0, b p, b 3] := by
  have h₁ : max 0 p = p := max_eq_right (Fin.zero_le p)
  have h₂ : max p 3 = 3 := max_eq_right (Fin.le_last p)
  funext x
  fin_cases x
  exacts [rfl, congrArg b h₁, congrArg b ((congrArg (max · 3) h₁).trans h₂)]

/-- **A strip that turns twice is a configuration** of two slabs over its three strands between the
turns, when the planes are in the right order. -/
theorem isConfiguration_cutSnake {p q : Fin 4} {i j : Fin 3} {b : Fin 4 → EReal} {t : ℝ}
    (ht : δ * t = 3) (hz : IsCutting δ g₁ g₂ (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) b)
    (hp : ![b 0, b p, b 3] = ![⊥, (t : EReal), ⊤])
    (hq : ![b 0, b q, b 3] = ![⊥, ((0 : ℝ) : EReal), ⊤])
    (hi : ∀ s : ℝ, (s : EReal) ∈ Set.Ioo (![⊥, (t : EReal), ⊤] (i.succAbove 0))
      (![⊥, (t : EReal), ⊤] (i.succAbove 1)) → 3 < δ * s)
    (hi' : ∀ s : ℝ, (s : EReal) ∈ Set.Ioo (![⊥, ((0 : ℝ) : EReal), ⊤] (i.succAbove 0))
      (![⊥, ((0 : ℝ) : EReal), ⊤] (i.succAbove 1)) → 0 ≤ δ * s)
    (hj : ∀ s : ℝ, (s : EReal) ∈ Set.Ioo (![⊥, ((0 : ℝ) : EReal), ⊤] (j.succAbove 0))
      (![⊥, ((0 : ℝ) : EReal), ⊤] (j.succAbove 1)) → δ * s < 0)
    (hj' : ∀ s : ℝ, (s : EReal) ∈ Set.Ioo (![⊥, (t : EReal), ⊤] (j.succAbove 0))
      (![⊥, (t : EReal), ⊤] (j.succAbove 1)) → δ * s ≤ 3) :
    IsConfiguration p q i j (X := bordPlane κ) (cutSnake hδ hg hz)
      (cutSnake hδ hg (isCutting_lower (g₂ := g₂) (φ := SimplexCategory.δ (2 : Fin 3)) hg ht
        le_rfl))
      (cutSnake hδ hg (isCutting_upper (g₂ := g₂) (φ := SimplexCategory.δ (0 : Fin 3)) hg le_rfl))
      (cutSnake hδ hg (isCutting_bot_top (g₂ := g₂) (φ := 𝟙 ⦋2⦌))) :=
  have hU := isCutting_lower (g₂ := g₂) (φ := SimplexCategory.δ (2 : Fin 3)) hg ht le_rfl
  have hV := isCutting_upper (g₂ := g₂) (δ := δ) (φ := SimplexCategory.δ (0 : Fin 3)) hg le_rfl
  have hs := isCutting_bot_top (g₁ := g₁) (g₂ := g₂) (δ := δ) (φ := 𝟙 ⦋2⦌)
  { lower := by
      have hφ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.δ (2 : Fin 3) =
        SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 := by decide
      have h := hφ ▸ hU.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
      exact (cutSnake_map hδ hg hU _ h hφ).trans
        (cutSnake_labels hδ hg hz _ h (comp_mkOfLeComp_eq b p ▸ hp)).symm
    upper := by
      have hφ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.δ (0 : Fin 3) =
        SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 := by decide
      have h := hφ ▸ hV.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      exact (cutSnake_map hδ hg hV _ h hφ).trans
        (cutSnake_labels hδ hg hz _ h (comp_mkOfLeComp_eq b q ▸ hq)).symm
    first := (cutSnake_map hδ hg hs _ (hs.map (SimplexCategory.δ 2)) rfl).trans
      (cutSnake_labels hδ hg hU (SimplexCategory.δ 1) _ (by
        funext x
        fin_cases x <;> rfl)).symm
    second := (cutSnake_map hδ hg hs _ (hs.map (SimplexCategory.δ 0)) rfl).trans
      (cutSnake_labels hδ hg hV (SimplexCategory.δ 1) _ (by
        funext x
        fin_cases x <;> rfl)).symm
    long := (congrArg (CobordismSingularities.IsIdle _) (cutSnake_map hδ hg hs
      (SimplexCategory.δ 1) isCutting_bot_top (Category.comp_id _))).mpr
        (isIdle_cutSnake_long hδ hg _)
    lowerBox := (congrArg (CobordismSingularities.IsIdle _) (cutSnake_labels hδ hg hU _
      (hU.comp (SimplexCategory.δ i)) rfl)).mpr (isIdle_cutSnake hδ hg _ fun s h => .inl (hi s h))
    upperBox := (congrArg (CobordismSingularities.IsIdle _) (cutSnake_labels hδ hg hV _
      (hV.comp (SimplexCategory.δ j)) rfl)).mpr (isIdle_cutSnake hδ hg _ fun s h => .inr (hj s h))
    bottom :=
      have h := hU.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
      (congrArg (CobordismSingularities.IsIdle _) ((congrArg (levelMap _)
        (cutSnake_map hδ hg hU _ h rfl)).trans (cutSnake_labels hδ hg h _
          (h.comp (SimplexCategory.δ j)) rfl))).mpr
            (isIdle_cutSnake_empty hδ hg _ fun s h => .inl ⟨rfl, hj' s h⟩)
    top :=
      have h := hV.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
      (congrArg (CobordismSingularities.IsIdle _) ((congrArg (levelMap _)
        (cutSnake_map hδ hg hV _ h rfl)).trans (cutSnake_labels hδ hg h _
          (h.comp (SimplexCategory.δ i)) rfl))).mpr
            (isIdle_cutSnake_empty hδ hg _ fun s h => .inr ⟨rfl, hi' s h⟩) }

end Snake

end Supplements
