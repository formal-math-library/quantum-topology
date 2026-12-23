/-
Nested arcs turning back at a wall in negative order.
-/
import Canon.Lemmas.Skein.SLnCut.UBand
import Canon.Lemmas.Skein.SLnCut.VertexPictures
import Canon.Lemmas.Skein.SLnCut.AvoidBox
import Canon.Lemmas.Skein.SLnCut.CapRemoval

/-!
# Nested turns at a wall

Nested arcs turning back whose ends are all in negative order are removed one after the other from
the outside: each is the factor of a trivial arc.

## Main definitions

* `Skein.WallTangle.nestArc`: the `a`-th of the homothetic nested arcs.

## Main results

* `Skein.WallTangle.IsBase.mk_plug_nest`: their value.
-/

open scoped Manifold ContDiff Topology
open Set Real

universe u

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

/-- The nested arc `a`, smaller by the factor `8` than the one before it. -/
def nestArc (a : ℕ) : ℝ → ModelVec :=
  uArc 1 ((1 / 8) ^ a) fun t => (1 / 8) ^ a * turnH (-1) 1 t

/-- The height of the turn from `-1` to `1` has these ends. -/
theorem turnH_ends : turnH (-1) 1 (-3 / 2) = -1 ∧ turnH (-1) 1 (3 / 2) = 1 :=
  ⟨congrArg Prod.snd (turnPoint_start (-1) 1 (-1) 1),
    congrArg Prod.snd (turnPoint_end (-1) 1 (-1) 1)⟩

/-- The outermost nested arc is the full turn. -/
theorem nestArc_zero (u : ℝ) : nestArc 0 u = turnPoint (-1) 1 (-1) 1 (3 * u - 3 / 2) := by
  rw [nestArc, uArc, show uTime (-3 / 2) u = 3 * u - 3 / 2 by rw [uTime]; ring]
  simp [uMap, turnPoint, uX, uY]

/-- The box of the arcs inside the outermost one. -/
def innerBox : SubBox where
  lam := 1 / 8
  mu := 1 / 8
  nu := 1 / 8
  y₀ := 0
  h₀ := 0
  lam_pos := by norm_num
  mu_pos := by norm_num
  nu_pos := by norm_num
  lam_lt := by norm_num
  mu_le := by norm_num
  nu_le := by norm_num

/-- The inner box carries each nested arc to the next. -/
theorem innerBox_nestArc (a : ℕ) (u : ℝ) :
    innerBox.toModel (nestArc a u) = nestArc (a + 1) u := by
  refine Prod.ext ?_ ?_
  · ext l
    fin_cases l <;> simp [innerBox, SubBox.toModel, nestArc, uArc, uMap, uX, pow_succ] <;> ring
  · simp [innerBox, SubBox.toModel, nestArc, uArc, uMap, pow_succ]
    ring

/-- In the middle of a turn the distance from the wall is at least one half. -/
theorem half_le_turnX {t : ℝ} (h : |t| ≤ 1) : 1 / 2 ≤ turnX t := by
  rw [turnX_eq]
  have h1 := uY_mem t
  have : |t * uY t| ≤ 1 * 1 := by
    rw [abs_mul]
    exact mul_le_mul h (abs_le.2 h1) (abs_nonneg _) zero_le_one
  linarith [(abs_le.1 this).2]

/-- The outermost arc does not meet the inner box. -/
theorem nestArc_zero_ne (u : ℝ) {x : ModelVec} (hx : x ∈ box) :
    nestArc 0 u ≠ innerBox.toModel x := by
  intro he
  rw [nestArc_zero] at he
  have h0 : turnX (3 * u - 3 / 2) = 1 / 8 * x.1 0 := congrArg (fun z => z.1 0) he
  have h1 : uY (3 * u - 3 / 2) = 0 + 1 / 8 * x.1 1 := congrArg (fun z => z.1 1) he
  obtain ⟨x0, x0'⟩ := abs_le.1 (hx.2.1 0)
  obtain ⟨x1, x1'⟩ := abs_le.1 (hx.2.1 1)
  rcases le_total |3 * u - 3 / 2| 1 with h | h
  · linarith [half_le_turnX h]
  · rcases le_abs.1 h with h | h
    · linarith [uY_of_ge h]
    · linarith [uY_of_le (show 3 * u - 3 / 2 ≤ -1 by linarith)]

variable {n : ℕ}

/-- Nested arcs form a band. -/
theorem isArcs_nest (m : ℕ) :
    IsArcs (fun a : Fin m => nestArc a) (fun a : Fin m => deriv (nestArc a)) := by
  have hp : ∀ a : ℕ, (1 / 8 : ℝ) ^ a ∈ Ioc (0 : ℝ) 1 := fun a =>
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hinj : Function.Injective fun a : Fin m => (1 / 8 : ℝ) ^ (a : ℕ) := fun a b h =>
    Fin.ext ((pow_right_strictAnti₀ (by norm_num) (by norm_num)).injective h)
  refine isArcs_uMap ⟨zero_le_one, le_rfl⟩ (fun a => ⟨(hp a).1, (hp a).2.trans (by norm_num)⟩)
    hinj (fun a => contDiff_const.mul (contDiff_turnH _ _)) (fun a t _ => ?_) ?_
  · rw [abs_mul, abs_of_pos (hp a).1]
    calc (1 / 8 : ℝ) ^ (a : ℕ) * |turnH (-1) 1 t| ≤ 1 * 1 :=
          mul_le_mul (hp a).2 (abs_turnH_le (by norm_num) (by norm_num)) (abs_nonneg _) zero_le_one
      _ ≤ 3 := by norm_num
  · simp only [turnH_ends, mul_neg, mul_one]
    exact (neg_injective.comp hinj).sumElim hinj fun a b =>
      ((neg_lt_zero.2 (hp a).1).trans (hp b).1).ne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {nC nE : ℕ}
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc : Fin 0 → Fin nE × Bool} {δ : Fin 0 → ℝ} {line : Fin 0 → ℝ}
  {R : Type*} [CommRing R] {v : Rˣ}

/-- The outermost nested arc is a trivial arc. -/
theorem IsBase.mk_plug_nest_one (hB : IsBase o ψ f n c e loc δ line) (s : Fin nE → Bool → Fin n)
    (b : Bool) (sA sB : Fin 1 → Fin n) {T₀ : Data n 0 0}
    (hT : IsTangle (fun i => (loc i).2) line (bandTangle b (fun a : Fin 1 => nestArc a) sA sB))
    (h₀ : IsTangle (fun i => (loc i).2) line T₀) :
    StatedSLnSkein.mk o R v (hB.plug s hT) =
      capWeight v (sA 0) (sB 0) • StatedSLnSkein.mk o R v (hB.plug s h₀) := by
  set sd : Fin 0 → Bool := fun i => (loc i).2
  obtain ⟨a, a', sL, sH, hab, hw, he⟩ : ∃ a a' : ℝ, ∃ sL sH : Fin n,
      ((a = -1 ∧ a' = 1) ∨ (a = 1 ∧ a' = -1)) ∧
      (if a < a' then capWeight v sL sH else capWeight v sH sL) =
        (capWeight v (sA 0) (sB 0) : R) ∧
      bandTangle b (fun a : Fin 1 => nestArc a) sA sB =
        turnTangle sd line Fin.elim0 a a' a a' Fin.elim0 sL sH := by
    cases b
    · refine ⟨-1, 1, sA 0, sB 0, .inl ⟨rfl, rfl⟩, by norm_num, ?_⟩
      unfold bandTangle turnTangle arcTangle
      congr 1 <;> funext x τ <;> rcases x with i | q
      · exact i.elim0
      · fin_cases q
        exact nestArc_zero τ
      · exact i.elim0
      · fin_cases q
        cases τ <;> rfl
    · refine ⟨1, -1, sB 0, sA 0, .inr ⟨rfl, rfl⟩, by norm_num, ?_⟩
      unfold bandTangle turnTangle arcTangle
      congr 1 <;> funext x τ <;> rcases x with i | q
      · exact i.elim0
      · fin_cases q
        show nestArc 0 (1 - τ) = _
        rw [nestArc_zero, show 3 * (1 - τ) - 3 / 2 = -(3 * τ - 3 / 2) by ring, turnPoint_neg]
        rfl
      · exact i.elim0
      · fin_cases q
        cases τ <;> rfl
  have hL : IsTangle sd line
      (levelTangle sd line line Fin.elim0 (Fin.elim0 : Fin 0 → Fin n)) := by
    rwa [Data.eq_of_empty (levelTangle sd line line Fin.elim0 (Fin.elim0 : Fin 0 → Fin n)) T₀]
  have e₀ : hB.plug s hL = hB.plug s h₀ := by
    congr 1
    exact Data.eq_of_empty _ _
  have e₁ : hB.plug s hT = hB.plug s (he ▸ hT) := by
    congr 1
  rw [e₁, hB.mk_plug_turn_neg (R := R) (v := v) s (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) ?_ ?_ ?_ ?_ ?_ ?_ Iff.rfl (fun i => i.elim0)
    (fun i => i.elim0) (he ▸ hT) hL, hw, e₀]
  all_goals rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- **Nested arcs in negative order are the product of the factors of trivial arcs.** -/
theorem IsBase.mk_plug_nest {m : ℕ} : ∀ {nE : ℕ}
    {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {ψ : EuclideanHalfSpace 2 → S}
    {f : ℝ → ℝ} {loc : Fin 0 → Fin nE × Bool} {δ : Fin 0 → ℝ} {line : Fin 0 → ℝ}
    (hB : IsBase o ψ f n c e loc δ line) (s : Fin nE → Bool → Fin n) (b : Bool)
    (sA sB : Fin m → Fin n) {T₀ : Data n 0 0}
    (hT : IsTangle (fun i => (loc i).2) line (bandTangle b (fun a : Fin m => nestArc a) sA sB))
    (h₀ : IsTangle (fun i => (loc i).2) line T₀),
    StatedSLnSkein.mk o R v (hB.plug s hT) =
      (∏ a, capWeight v (sA a) (sB a)) • StatedSLnSkein.mk o R v (hB.plug s h₀) := by
  induction m with
  | zero =>
    intro nE e ψ f loc δ line hB s b sA sB T₀ hT h₀
    rw [Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    congr 2
    exact Data.eq_of_empty _ _
  | succ m ih =>
    intro nE e ψ f loc δ line hB s b sA sB T₀ hT h₀
    set sd : Fin 0 → Bool := fun i => (loc i).2
    let O := bandTangle b (fun a : Fin 1 => nestArc a) (fun _ => sA 0) (fun _ => sB 0)
    have hO : IsTangle sd line O := (isArcs_nest 1).isTangle
    have hOpos : ∀ a τ, O.pos a τ = nestArc 0 (depth b τ) := by
      rintro (i | q) τ
      · exact i.elim0
      · fin_cases q
        rfl
    let loc' : Fin 0 → Fin (nE + 1) × Bool := Fin.elim0
    have hav : ∀ a, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ box, O.pos a τ ≠ innerBox.toModel x :=
      fun a τ _ x hx => by rw [hOpos]; exact nestArc_zero_ne _ hx
    have hwall : ∀ z, InnerEnd sd z → (O.endPos z).1 0 = 0 →
        (O.endPos z).2 ∉ innerBox.toHeight '' Icc (-3) 3 := by
      rintro ⟨i | q, ε⟩ - -
      · exact i.elim0
      · rintro ⟨u, ⟨hu1, hu2⟩, hu⟩
        rw [endPos_band] at hu
        fin_cases q
        rw [show ((⟨0, Nat.one_pos⟩ : Fin 1) : ℕ) = 0 from rfl] at hu
        revert hu
        cases ε == b <;> simp only [cond_true, cond_false, nestArc_zero] <;> intro hu <;>
          simp only [SubBox.toHeight, innerBox] at hu
        · rw [show (3 : ℝ) * 1 - 3 / 2 = 3 / 2 by norm_num, turnPoint_end] at hu
          linarith
        · rw [show (3 : ℝ) * 0 - 3 / 2 = -3 / 2 by norm_num, turnPoint_start] at hu
          linarith
    have hB' := hB.isBase_avoid (T := O) hO innerBox hav hwall loc' Fin.elim0 Fin.elim0
    let sd' : Fin 0 → Bool := fun i => (loc' i).2
    have hI : IsTangle sd' Fin.elim0
        (bandTangle b (fun a : Fin m => nestArc a) (fun a => sA a.succ) fun a => sB a.succ) :=
      (isArcs_nest m).isTangle
    have hI₀ : IsTangle sd' Fin.elim0
        (bandTangle b (fun a : Fin 0 => nestArc a) Fin.elim0 Fin.elim0 : Data n 0 0) :=
      (isArcs_nest 0).isTangle
    -- frames, vertices and states of the band split off the outer arc
    have hfr : ∀ (p : ℕ) (xA xB : Fin p → Fin n),
        frames (bandTangle b (fun a : Fin p => nestArc a) xA xB) =
          ⋃ a : Fin p, ⋃ u ∈ Icc (0 : ℝ) 1,
            upPairs (nestArc a u) (bandSign b • deriv (nestArc a) u) := fun p xA xB =>
      frames_band (isArcs_nest p).deriv fun a u hu => ((isArcs_nest p).mem_box a u hu).1
    have himg : ∀ (p : ℕ) (xA xB : Fin p → Fin n),
        tangentPairMap innerBox.map '' frames (bandTangle b (fun a : Fin p => nestArc a) xA xB) =
          ⋃ a : Fin p, ⋃ u ∈ Icc (0 : ℝ) 1,
            upPairs (nestArc (a + 1) u) (bandSign b • deriv (nestArc (a + 1)) u) := by
      intro p xA xB
      rw [hfr, image_iUnion]
      refine iUnion_congr fun a => ?_
      rw [image_iUnion₂]
      refine iUnion₂_congr fun u hu => ?_
      have hd : deriv (nestArc (a + 1)) u = innerBox.linear (deriv (nestArc a) u) := by
        rw [show nestArc (a + 1) = fun u => innerBox.toModel (nestArc a u) from
          funext fun u => (innerBox_nestArc a u).symm]
        exact (innerBox.hasDerivAt_toModel ((isArcs_nest p).deriv a u)).deriv
      rw [innerBox.image_upPairs ((isArcs_nest p).mem_box a u hu).1, innerBox_nestArc,
        innerBox.linear_smul, hd]
    have hmp : ∀ (p : ℕ) (a : Fin p) u, u ∈ Icc (0 : ℝ) 1 →
        innerBox.map (modelPoint (nestArc a u)) = modelPoint (nestArc (a + 1) u) :=
      fun p a u hu => by
        rw [innerBox.map_modelPoint ((isArcs_nest p).mem_box a u hu).1, innerBox_nestArc]
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hfull : hB'.plug (plugState s loc O) hI = hB.plug s hT := by
      refine hB.plug_avoid s hO hB' hI hT ?_ ?_ fun l => ?_
      · rw [himg, hfr, hfr]
        ext x
        simp only [mem_iUnion, mem_union, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
        rfl
      · rw [(isArcs_nest _).vertices_band, (isArcs_nest _).vertices_band,
          (isArcs_nest _).vertices_band, image_empty, union_empty]
      · rw [(isArcs_nest _).states_band, (isArcs_nest _).states_band,
          (isArcs_nest _).states_band]
        ext x
        simp only [mem_union, mem_image, mem_ofPred_eq, Fin.exists_fin_succ, Fin.exists_fin_zero,
          or_false, Fin.val_succ, Fin.val_zero]
        refine or_congr Iff.rfl ⟨?_, ?_⟩
        · rintro ⟨a, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
          exacts [⟨_, ⟨a, .inl ⟨h, rfl⟩⟩, hmp m a 0 h01.1⟩,
            ⟨_, ⟨a, .inr ⟨h, rfl⟩⟩, hmp m a 1 h01.2⟩]
        · rintro ⟨p, ⟨a, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩, rfl⟩
          exacts [⟨a, .inl ⟨h, hmp m a 0 h01.1⟩⟩, ⟨a, .inr ⟨h, hmp m a 1 h01.2⟩⟩]
    have hout : hB'.plug (plugState s loc O) hI₀ = hB.plug s hO := by
      refine hB.plug_avoid s hO hB' hI₀ hO ?_ ?_ fun l => ?_
      · rw [himg]
        simp
      · rw [(isArcs_nest _).vertices_band, (isArcs_nest _).vertices_band]
        simp
      · rw [(isArcs_nest 0).states_band]
        simp
    rw [← hfull, ih hB' _ b _ _ hI hI₀, hout, hB.mk_plug_nest_one s b _ _ hO h₀, smul_smul,
      Fin.prod_univ_succ (fun a => capWeight v (sA a) (sB a)), mul_comm]

end WallTangle

end Skein
