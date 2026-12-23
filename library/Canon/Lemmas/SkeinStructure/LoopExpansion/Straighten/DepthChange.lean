/-
A drawn diagram and a change of the depths of its tangle.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.DrawnWrithe
import Canon.Lemmas.SkeinStructure.LoopExpansion.Straighten.CrossingKinds
import Canon.Lemmas.Tangle.DepthIsotopy

/-!
# Diagrams of tangles with one projection

A closed tangle with the same projection to the vertical plane as a drawn tangle, parameter by
parameter, is drawn by the same diagram with other kinds of crossings.

## Main results

* `SkeinStructure.LoopExpansion.exists_draws_withPos`.
-/

open Set TangleB Autonomous.WordCat Kontsevich.CutWalk

namespace SkeinStructure.LoopExpansion

section Depth

open TangleB

variable {k : ℕ} {T T' : TangleB 0 k}

/-- Closed tangles with one projection have their points at one parameter at one place in the
plane, with one projected velocity, and identify the same parameters. -/
theorem exists_jetMap (hp : ∀ c σ, proj (T'.circle c σ) = proj (T.circle c σ)) :
    ∃ Φ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      (∀ c σ, Φ (T.circle c σ, deriv (T.circle c) σ) = (T'.circle c σ, deriv (T'.circle c) σ)) ∧
      (∀ j ∈ T.jets, Φ j ∈ T'.jets ∧ proj (Φ j).1 = proj j.1 ∧ proj (Φ j).2 = proj j.2) ∧
      (∀ j' ∈ T'.jets, ∃ j ∈ T.jets, Φ j = j') ∧
      ∀ j ∈ T.jets, ∀ j₂ ∈ T.jets, (Φ j).1 = (Φ j₂).1 → j = j₂ := by
  classical
  have transfer : ∀ {S S' : TangleB 0 k} {c c' σ σ'}, S.circle c σ = S.circle c' σ' →
      (S'.circle c σ, deriv (S'.circle c) σ) = (S'.circle c' σ', deriv (S'.circle c') σ') := by
    intro S S' c c' σ σ' h
    refine S'.jets_ext (Or.inr ⟨c, σ, rfl⟩) (Or.inr ⟨c', σ', rfl⟩) ?_
    obtain ⟨rfl, n, hn⟩ := S.circle_eq_imp h
    have h1 := (S'.circle_periodic c).sub_int_mul_eq (x := σ) n
    rw [mul_one, ← hn, sub_sub_cancel] at h1
    exact h1.symm
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      ∀ j, Φ j = if h : ∃ c σ, T.circle c σ = j.1 then
        (T'.circle h.choose h.choose_spec.choose,
          deriv (T'.circle h.choose) h.choose_spec.choose) else j := ⟨_, fun _ => rfl⟩
  have hΦ : ∀ c σ, Φ (T.circle c σ, deriv (T.circle c) σ) =
      (T'.circle c σ, deriv (T'.circle c) σ) := by
    intro c σ
    have h : ∃ c' σ', T.circle c' σ' = T.circle c σ := ⟨c, σ, rfl⟩
    rw [hΦdef, dif_pos h]
    exact transfer h.choose_spec.choose_spec
  refine ⟨Φ, ?_⟩
  refine ⟨hΦ, fun j hj => ?_, fun j' hj' => ?_, fun j hj j₂ hj₂ h => ?_⟩
  · obtain ⟨c, σ, rfl⟩ := exists_circle_of_mem_jets hj
    rw [hΦ]
    exact ⟨Or.inr ⟨c, σ, rfl⟩, hp c σ, proj_deriv_circle_eq_of_proj_eq (hp c) σ⟩
  · obtain ⟨c, σ, rfl⟩ := exists_circle_of_mem_jets hj'
    exact ⟨_, Or.inr ⟨c, σ, rfl⟩, hΦ c σ⟩
  · obtain ⟨c, σ, rfl⟩ := exists_circle_of_mem_jets hj
    obtain ⟨c', σ', rfl⟩ := exists_circle_of_mem_jets hj₂
    rw [hΦ, hΦ] at h
    exact transfer h

variable {x₀ x₁ z : ℝ}

/-- A sign word is one of every closed tangle with the same projection. -/
theorem isStrandWord_of_proj_eq (hp : ∀ c σ, proj (T'.circle c σ) = proj (T.circle c σ))
    {l : List Bool} (h : T.IsStrandWord x₀ x₁ z l) : T'.IsStrandWord x₀ x₁ z l := by
  obtain ⟨Φ, -, hΦ, hsurj, -⟩ := exists_jetMap hp
  obtain ⟨js, hm, hpw, hne, rfl⟩ := h
  have hx : ∀ j ∈ T.jets, (Φ j).1.1 = j.1.1 ∧ (Φ j).1.2.2 = j.1.2.2 ∧
      (Φ j).2.2.2 = j.2.2.2 := fun j hj =>
    ⟨fst_eq_of_proj_eq (hΦ j hj).2.1, snd_snd_eq_of_proj_eq (hΦ j hj).2.1,
      snd_snd_eq_of_proj_eq (hΦ j hj).2.2⟩
  have hT : ∀ j ∈ js, j ∈ T.jets := fun j hj => ((hm j).1 hj).1
  refine ⟨js.map Φ, fun j' => ⟨fun hj' => ?_, fun hj' => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
    obtain ⟨h1, h2, h3, h4⟩ := (hm j).1 hj
    exact ⟨(hΦ j h1).1, by rw [(hx j h1).2.1, h2], by rw [(hx j h1).1]; exact h3,
      by rw [(hx j h1).1]; exact h4⟩
  · obtain ⟨j, hj, rfl⟩ := hsurj j' hj'.1
    obtain ⟨-, h2, h3, h4⟩ := hj'
    rw [(hx j hj).2.1] at h2
    rw [(hx j hj).1] at h3 h4
    exact List.mem_map_of_mem ((hm j).2 ⟨hj, h2, h3, h4⟩)
  · rw [List.pairwise_map]
    refine hpw.imp_of_mem fun {j j'} hj hj' hlt => ?_
    rw [(hx j (hT j hj)).1, (hx j' (hT j' hj')).1]
    exact hlt
  · intro j' hj'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
    rw [(hx j (hT j hj)).2.2]
    exact hne j hj
  · unfold jetSigns
    rw [List.map_map]
    exact List.map_congr_left fun j hj => by simp [(hx j (hT j hj)).2.2]

/-- A level without points over the ends of a window is one for every closed tangle with the
same projection. -/
theorem isClearLevel_of_proj_eq (hp : ∀ c σ, proj (T'.circle c σ) = proj (T.circle c σ))
    (h : T.IsClearLevel x₀ x₁ z) : T'.IsClearLevel x₀ x₁ z := by
  intro j' hj' hz
  obtain ⟨c, σ, rfl⟩ := exists_circle_of_mem_jets hj'
  have e := h (T.circle c σ, deriv (T.circle c) σ) (Or.inr ⟨c, σ, rfl⟩)
    ((snd_snd_eq_of_proj_eq (hp c σ)).symm.trans hz)
  simpa only [fst_eq_of_proj_eq (hp c σ)] using e

/-- A regular level is one for every closed tangle with the same projection. -/
theorem isLevelWord_of_proj_eq (hp : ∀ c σ, proj (T'.circle c σ) = proj (T.circle c σ))
    {l : List Bool} (h : T.IsLevelWord x₀ x₁ z l) : T'.IsLevelWord x₀ x₁ z l :=
  ⟨isClearLevel_of_proj_eq hp h.1, isStrandWord_of_proj_eq hp h.2⟩

/-- A turning point is one for every closed tangle with the same projection. -/
theorem isTurn_of_proj_eq (hp : ∀ c σ, proj (T'.circle c σ) = proj (T.circle c σ))
    {q : ℝ × ℝ} {top s : Bool} (h : T.IsTurn q top s) : T'.IsTurn q top s := by
  obtain ⟨Φ, hΦc, hΦ, hsurj, -⟩ := exists_jetMap hp
  obtain ⟨(i | c), t, ht, hq, hd, hdd, hx, hs, hall⟩ := h
  · exact i.elim0
  · have hv := proj_deriv_circle_eq_of_proj_eq (hp c) t
    have hf : (fun τ => (T'.circle c τ).2.2) = fun τ => (T.circle c τ).2.2 :=
      funext fun τ => snd_snd_eq_of_proj_eq (hp c τ)
    refine ⟨Sum.inr c, t, ht, (hp c t).trans hq, (snd_snd_eq_of_proj_eq hv).trans hd, ?_, ?_, ?_,
      fun j' hj' hq' => ?_⟩
    · show if top then iteratedDeriv 2 (fun τ => (T'.circle c τ).2.2) t < 0
        else 0 < iteratedDeriv 2 (fun τ => (T'.circle c τ).2.2) t
      rw [hf]
      exact hdd
    · show (deriv (T'.circle c) t).1 ≠ 0
      rw [fst_eq_of_proj_eq hv]
      exact hx
    · show s = true ↔ 0 < (deriv (T'.circle c) t).1
      rw [fst_eq_of_proj_eq hv]
      exact hs
    · obtain ⟨j, hj, rfl⟩ := hsurj j' hj'
      have e : j = (T.circle c t, deriv (T.circle c) t) :=
        T.jets_ext hj (Or.inr ⟨c, t, rfl⟩) (hall j hj ((hΦ j hj).2.1.symm.trans hq'))
      rw [e, hΦc]
      rfl

/-- A crossing is a crossing, possibly of the other kind, of every closed tangle with the same
projection. -/
theorem exists_isCross_of_proj_eq (hp : ∀ c σ, proj (T'.circle c σ) = proj (T.circle c σ))
    {q : ℝ × ℝ} {p s t : Bool} (h : T.IsCross q p s t) : ∃ p', T'.IsCross q p' s t := by
  obtain ⟨Φ, -, hΦ, hsurj, hinj⟩ := exists_jetMap hp
  obtain ⟨j, hj, j', hj', hq, hq', hy, hall, hw, hw', hsl, -, hs, ht⟩ := h
  obtain ⟨m1, e1, v1⟩ := hΦ j hj
  obtain ⟨m2, e2, v2⟩ := hΦ j' hj'
  refine ⟨decide ((Φ j).1.2.1 < (Φ j').1.2.1), Φ j, m1, Φ j', m2, e1.trans hq, e2.trans hq',
    fun e => hy ?_, fun i hi hiq => ?_, ?_, ?_, ?_, decide_eq_true_iff, ?_, ?_⟩
  · rw [hinj j hj j' hj'
      (eq_of_proj_eq_of_depth_eq ((e1.trans hq).trans (e2.trans hq').symm) e)]
  · obtain ⟨i₀, hi₀, rfl⟩ := hsurj i hi
    rcases hall i₀ hi₀ ((hΦ i₀ hi₀).2.1.symm.trans hiq) with e | e
    · exact Or.inl (by rw [T.jets_ext hi₀ hj e])
    · exact Or.inr (by rw [T.jets_ext hi₀ hj' e])
  · rw [snd_snd_eq_of_proj_eq v1]; exact hw
  · rw [snd_snd_eq_of_proj_eq v2]; exact hw'
  · rw [fst_eq_of_proj_eq v1, fst_eq_of_proj_eq v2, snd_snd_eq_of_proj_eq v1,
      snd_snd_eq_of_proj_eq v2]
    exact hsl
  · rw [snd_snd_eq_of_proj_eq v1]; exact hs
  · rw [snd_snd_eq_of_proj_eq v2]; exact ht

/-- The window of one crossing is one of every closed tangle with the same projection, up to the
kind of the crossing. -/
theorem exists_isLayerAt_of_proj_eq (hp : ∀ c σ, proj (T'.circle c σ) = proj (T.circle c σ))
    {L R : List Bool} {g : Bool × Bool × Bool}
    (h : T.IsLayerAt x₀ x₁ z (⟨L, .box g, R⟩ : Slab RibbonCat.sig)) :
    ∃ p', T'.IsLayerAt x₀ x₁ z (⟨L, .box (p', g.2), R⟩ : Slab RibbonCat.sig) := by
  obtain ⟨hc, x, h0, h1, hn, hL, hR⟩ := h
  obtain ⟨p', hn'⟩ := exists_isCross_of_proj_eq hp hn
  exact ⟨p', isClearLevel_of_proj_eq hp hc, x, h0, h1, hn', isStrandWord_of_proj_eq hp hL,
    isStrandWord_of_proj_eq hp hR⟩

/-- The window of one turning point is one of every closed tangle with the same projection. -/
theorem isLayerAt_of_proj_eq (hp : ∀ c σ, proj (T'.circle c σ) = proj (T.circle c σ))
    {s : Slab RibbonCat.sig} (hg : ∀ g, s.gen ≠ .box g) (h : T.IsLayerAt x₀ x₁ z s) :
    T'.IsLayerAt x₀ x₁ z s := by
  obtain ⟨hc, x, h0, h1, hn, hL, hR⟩ := h
  refine ⟨isClearLevel_of_proj_eq hp hc, x, h0, h1, ?_, isStrandWord_of_proj_eq hp hL,
    isStrandWord_of_proj_eq hp hR⟩
  cases he : s.gen with
  | box g => exact absurd he (hg g)
  | cup b => rw [he] at hn; exact isTurn_of_proj_eq hp hn
  | cap b => rw [he] at hn; exact isTurn_of_proj_eq hp hn

/-- A window with one level with a node reads as that node. -/
theorem isWordIn_singleton {a' b' ζ : ℝ} {s : Slab RibbonCat.sig} (h1 : a' < ζ) (h2 : ζ < b')
    (h : T.IsLayerAt x₀ x₁ ζ s)
    (ho : ∀ z ∈ Icc a' b', z ≠ ζ → ∃ l, T.IsLevelWord x₀ x₁ z l) :
    T.IsWordIn x₀ x₁ a' b' [] [s] :=
  ⟨[ζ], [[s]], List.pairwise_singleton _ _, fun z hz => by
      rw [List.mem_singleton.1 hz]; exact ⟨h1, h2⟩,
    .cons (Or.inl ⟨fun m hm => absurd hm List.not_mem_nil, s, h, rfl⟩) .nil, rfl,
    fun z hz hne => ⟨ho z hz fun e => hne (List.mem_singleton.2 e),
      fun m hm => absurd hm List.not_mem_nil⟩⟩

end Depth

section Diagram

open Kontsevich Kontsevich.ParenthesizedDiagram

variable {k : ℕ} {D : ParenthesizedDiagram k} {T T' : TangleB 0 k}

/-- **One projection, one diagram up to the kinds of crossings.** A closed tangle of the same
width with the projection of a drawn tangle is drawn by the diagram with some kinds of
crossings. -/
theorem exists_draws_withPos (hT : D.Draws T) (hw : T'.width = T.width)
    (hp : ∀ c σ, proj (T'.circle c σ) = proj (T.circle c σ)) :
    ∃ b, (withPos D b).Draws T' := by
  obtain ⟨z, hz, hout, hlev⟩ := hT
  have hcar : ∀ {S : TangleB 0 k} {p}, p ∈ S.carrier ↔ ∃ c σ, S.circle c σ = p := by
    intro S p
    simp [carrier]
  -- the window of a level, with the kind of its crossing left open
  have hwin : ∀ j : Fin D.levels.length, ∃ p, T'.IsWordIn 0 T.width (z ((j : ℕ) + 1)) (z j) []
      (D.slab j (shapeWithPos p D.levels[j])).toList := by
    intro j
    have h := (hlev j).2.1
    cases hl : D.levels[j] with
    | move rev t i A B C =>
      simp only [hl, slab, Option.toList_none] at h
      refine ⟨true, [], [], List.Pairwise.nil, by simp, .nil, rfl, fun u hu _ => ?_⟩
      obtain ⟨l, hlu⟩ := h.forall_isLevelWord_of_nil u hu
      exact ⟨⟨l, isLevelWord_of_proj_eq hp hlu⟩, fun m hm => absurd hm List.not_mem_nil⟩
    | cap t i | cup t i =>
      simp only [hl, slab, Option.toList_some] at h
      obtain ⟨ζ, h1, h2, hlay, ho⟩ := h.exists_layer_of_singleton
      exact ⟨true, isWordIn_singleton h1 h2
        (isLayerAt_of_proj_eq hp (fun g hg => by simp at hg) hlay)
        fun u hu hne => (ho u hu hne).imp fun l hlu => isLevelWord_of_proj_eq hp hlu⟩
    | crossing pos t i =>
      simp only [hl, slab, Option.toList_some] at h
      obtain ⟨ζ, h1, h2, hlay, ho⟩ := h.exists_layer_of_singleton
      obtain ⟨p', hlay'⟩ := exists_isLayerAt_of_proj_eq hp hlay
      exact ⟨p', isWordIn_singleton h1 h2 hlay'
        fun u hu hne => (ho u hu hne).imp fun l hlu => isLevelWord_of_proj_eq hp hlu⟩
  choose b hb using hwin
  let b' : ℕ → Bool := fun j => if hj : j < D.levels.length then b ⟨j, hj⟩ else true
  refine ⟨b', z, ?_, fun p hp' => ?_, fun j => ?_⟩
  · rw [levels_withPos, List.length_mapIdx]
    exact hz
  · obtain ⟨c, σ, rfl⟩ := hcar.1 hp'
    rw [levels_withPos, List.length_mapIdx, snd_snd_eq_of_proj_eq (hp c σ)]
    exact hout _ (hcar.2 ⟨c, σ, rfl⟩)
  · have hj : (j : ℕ) < D.levels.length :=
      lt_of_lt_of_eq j.2 (by rw [levels_withPos, List.length_mapIdx])
    obtain ⟨h1, -, h3⟩ := hlev ⟨j, hj⟩
    refine ⟨?_, ?_, fun c i hc => ?_⟩
    · rw [signs_withPos, hw]
      exact isLevelWord_of_proj_eq hp h1
    · have e : (withPos D b').levels[j] = shapeWithPos (b ⟨j, hj⟩) (D.levels[(j : ℕ)]) := by
        simp [levels_withPos, b', hj]
      have es : ∀ l, (withPos D b').slab j l = D.slab j l := by
        intro l
        cases l <;> simp [slab]
      rw [hw, e, es]
      exact hb ⟨j, hj⟩
    · obtain ⟨p, ⟨σ, rfl⟩, hpz, hn⟩ := h3 c i hc
      refine ⟨T'.circle c σ, ⟨σ, rfl⟩, (snd_snd_eq_of_proj_eq (hp c σ)).trans hpz, ?_⟩
      have hset : ∀ {S : TangleB 0 k} {x : ℝ}, {q ∈ S.carrier | q.2.2 = z j ∧ q.1 < x} =
          Prod.fst '' {J ∈ S.jets | J.1.2.2 = z j ∧ J.1.1 < x} := by
        intro S x
        ext q
        rw [carrier_eq_image_jets]
        constructor
        · rintro ⟨⟨J, hJ, rfl⟩, h⟩
          exact ⟨J, ⟨hJ, h⟩, rfl⟩
        · rintro ⟨J, ⟨hJ, h⟩, rfl⟩
          exact ⟨⟨J, hJ, rfl⟩, h⟩
      obtain ⟨Φ, -, hΦ, hsurj, hinj⟩ := exists_jetMap hp
      rw [← hn, hset, hset, fst_eq_of_proj_eq (hp c σ),
        InjOn.ncard_image fun J hJ J' hJ' e => T'.jets_ext hJ.1 hJ'.1 e,
        InjOn.ncard_image fun J hJ J' hJ' e => T.jets_ext hJ.1 hJ'.1 e]
      refine (ncard_congr (fun J _ => Φ J) (fun J hJ => ?_) (fun J J' hJ hJ' e => ?_)
        fun J' hJ' => ?_).symm
      · exact ⟨(hΦ J hJ.1).1, by rw [snd_snd_eq_of_proj_eq (hΦ J hJ.1).2.1]; exact hJ.2.1,
          by rw [fst_eq_of_proj_eq (hΦ J hJ.1).2.1]; exact hJ.2.2⟩
      · exact hinj J hJ.1 J' hJ'.1 (congrArg Prod.fst e)
      · obtain ⟨J, hJ, rfl⟩ := hsurj J' hJ'.1
        refine ⟨J, ⟨hJ, ?_, ?_⟩, rfl⟩
        · rw [← snd_snd_eq_of_proj_eq (hΦ J hJ).2.1]; exact hJ'.2.1
        · rw [← fst_eq_of_proj_eq (hΦ J hJ).2.1]; exact hJ'.2.2

end Diagram

end SkeinStructure.LoopExpansion
