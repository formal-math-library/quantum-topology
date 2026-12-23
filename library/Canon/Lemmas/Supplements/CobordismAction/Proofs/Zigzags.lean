import Canon.Lemmas.Supplements.CobordismAction.Proofs.AttachedUnits
import Canon.Lemmas.Supplements.CobordismAction.Proofs.GatheredCuts
import Canon.Lemmas.Supplements.CobordismAction.ZigzagCuts

/-!
# Two zigzags with a strand at rest

The bordisms of revolution of an odd cubic function with a strand at rest form a configuration of a
cancelling pair, and those of the opposite function a mirrored one.

## Main definitions

* `Supplements.zigzag κ`: the cuts of both configurations.

## Main results

* `Supplements.isBirthMember_zigzag`: the configuration of a cancelling pair.
* `Supplements.isMirroredMember_zigzag`: the mirrored configuration.
-/

open CategoryTheory Opposite HigherCat CobordismLow
open CobordismGeneral.Generation (cubePairIndex cubeFaces)
open CobordismGeneral.Values CobordismSingularities
open CobordismLow.DimensionTwo.DualPart
open scoped Simplicial

noncomputable section

namespace Supplements

variable {len : Fin 3 → ℕ} {κ : ℝ}

/-- A face of a box in the last two directions, with the whole first direction. -/
def lastTwoFace {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) :
    Local.Index.mk 1 (cubePairIndex 1) ⟶ (lastTwo 1).obj (Local.Index.mk 1 (cellIndex a b)) :=
  (𝟙 _, Quiver.Hom.op (Fin.cases (𝟙 (⦋1⦌ : SimplexCategory)) fun i => (pairFace α β).2.unop i))

/-- The cuts of a zigzag, as a grid. -/
def zigzag (κ : ℝ) : BallCuts (fun i => (cubePairIndex 1 i).len) 0 :=
  .point (fun i j => zigzagCut i j) (fun i _ _ h => monotone_zigzagCut i h) κ 1

/-- Levels which contain neither the lower two nor the outer two lie on one side of the lower
interval. -/
theorem eq_zero_or_one_le {B : Finset (Fin 3)} (h₁ : ¬ ({0, 1} : Finset (Fin 3)) ⊆ B)
    (h₂ : ¬ ({0, 2} : Finset (Fin 3)) ⊆ B) : (∀ y ∈ B, (y : ℕ) = 0) ∨ ∀ y ∈ B, 1 ≤ (y : ℕ) := by
  revert B
  decide

/-- Levels which contain neither the upper two nor the outer two lie on one side of the upper
interval. -/
theorem le_one_or_eq_two {B : Finset (Fin 3)} (h₁ : ¬ ({1, 2} : Finset (Fin 3)) ⊆ B)
    (h₂ : ¬ ({0, 2} : Finset (Fin 3)) ⊆ B) : (∀ y ∈ B, (y : ℕ) ≤ 1) ∨ ∀ y ∈ B, (y : ℕ) = 2 := by
  revert B
  decide

/-- The cuts of a zigzag are good for the faces that do not cross a critical point, where `p` is the
cut through the minimum and `q` that through the saddle. -/
theorem isGoodOn_zigzag {p q : Fin 4} (h : κ = -1 ∧ p = 2 ∧ q = 1 ∨ κ = 1 ∧ p = 1 ∧ q = 2) :
    (zigzag κ).IsGoodOn (cubeFaces 1
      (Local.avoiding (k := Local.pairIndex) ({p} : Finset (Fin 4)) ({0, 1} : Finset (Fin 3)) ⊓
        Local.avoiding (k := Local.pairIndex) ({p} : Finset (Fin 4)) ({0, 2} : Finset (Fin 3)) ⊓
        Local.avoiding (k := Local.pairIndex) ({q} : Finset (Fin 4)) ({1, 2} : Finset (Fin 3)) ⊓
        Local.avoiding (k := Local.pairIndex) ({q} : Finset (Fin 4))
          ({0, 2} : Finset (Fin 3)))) ∅ := by
  intro d g hg hl _
  have hl' : (0 : Fin 1) ∈ (Local.face g).2 := Local.mem_labels.2 hl
  have hmem : ∀ i j, Local.vertexMap g i j ∈ (Local.face g).1 i := fun i j =>
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hg
  have hκ : κ = 1 ∨ κ = -1 := h.elim (fun h => .inr h.1) fun h => .inl h.1
  have hcut : ∀ (n : Fin 4) (x : ℝ), κ * zigzagCut 1 n = x →
      (x = -1 → n = p) ∧ (x = 1 → n = q) := by
    rintro n _ rfl
    rw [zigzagCut_one]
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> fin_cases n <;> norm_num <;> rfl
  refine hasGoodCuts_zigzagCut hκ
    (fun i => (⟨Fin.val, fun _ _ h => h⟩ : Fin _ →o ℕ).comp (Local.vertexMap g i))
    (fun j => Nat.lt_succ_iff.1 (Local.vertexMap g 0 j).2)
    (fun j => Nat.lt_succ_iff.1 (Local.vertexMap g 1 j).2)
    (fun j => Nat.lt_succ_iff.1 (Local.vertexMap g 2 j).2) (fun j hj => ?_) fun j hj => ?_
  · have hp : Local.vertexMap g 1 j = p := (hcut _ _ rfl).1 hj
    have hp' : ({p} : Finset (Fin 4)) ⊆ (Local.face g).1 1 :=
      Finset.singleton_subset_iff.2 (hp ▸ hmem 1 j)
    exact (eq_zero_or_one_le (fun h => h₁ ⟨hl', hp', h⟩) fun h => h₂ ⟨hl', hp', h⟩).imp
      (fun h y => h _ (hmem 2 y)) fun h y => h _ (hmem 2 y)
  · have hq : Local.vertexMap g 1 j = q := (hcut _ _ rfl).2 hj
    have hq' : ({q} : Finset (Fin 4)) ⊆ (Local.face g).1 1 :=
      Finset.singleton_subset_iff.2 (hq ▸ hmem 1 j)
    exact (le_one_or_eq_two (fun h => h₃ ⟨hl', hq', h⟩) fun h => h₄ ⟨hl', hq', h⟩).imp
      (fun h y => h _ (hmem 2 y)) fun h y => h _ (hmem 2 y)

section Gathered

variable (S : AxisStrand len ∅) {t : LowerSet (Local.Face 1 Local.pairIndex)}
  (hX : (zigzag κ).IsGoodOn (cubeFaces 1 t) ∅)

/-- A box of a zigzag is regular when its cuts in the last direction can be gathered. -/
theorem exists_regular_zigzag {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} (h) {a : ℝ}
    (hpath : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasGoodCuts (fun i j => if i = 2 then
      between (zigzagCut i (Local.vertexMap (lastTwoFace α β) i j)) 0 t else
        zigzagCut i (Local.vertexMap (lastTwoFace α β) i j)) κ (between 1 a t) ∅) :
    ∃ z, SSet.π₀.mk (((toLastTwo 1 (cubeAll t 1 ≫ (BallCuts.restElements S hX).toHom)).app
        (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) ⟨pairFace α β, h⟩) =
      SSet.π₀.mk (((Functor.whiskerLeft (lastTwo 1)
        (degenerateLast (withoutBeads len).toDiagram)).app
          (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z) := by
  obtain ⟨z, hz⟩ := BallCuts.exists_degenerateLast S
    (X := (zigzag κ).reindex (Local.vertexMap (lastTwoFace α β)))
    (hX (lastTwoFace α β) h (one_ne_zero : (1 : Fin 2) ≠ 0)) hpath
  exact ⟨z, (congrArg SSet.π₀.mk
    ((BallCuts.restElements S hX).toHom_app (lastTwoFace α β) h)).trans hz⟩

/-- An edge of a zigzag is idle when its cuts can be gathered. -/
theorem hasIdleEdge_zigzag {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋0⦌ ⟶ ⦋2⦌} (h) {p : ℝ}
    (hpath : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasGoodCuts (fun i j => if i = 1 then
      between (zigzagCut i (Local.vertexMap (lastTwoFace α β) i j)) p t else
        zigzagCut i (Local.vertexMap (lastTwoFace α β) i j)) κ (between 1 1 t) ∅) :
    HasIdleEdge (toLastTwo 1 (cubeAll t 1 ≫ (BallCuts.restElements S hX).toHom)) α β h := by
  let X := (zigzag κ).reindex (Local.vertexMap (lastTwoFace α β))
  have h₁ : (X.gather 1 p 1).IsGood ∅ := BallCuts.isGood_gather hpath
  obtain ⟨z, hz⟩ := BallCuts.exists_map_eq_restTuple S
    (u := (lastTwo 1).map (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
        ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
          ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌))))) rfl
    (θ := fun i => match i with
      | 0 => 𝟙 (⦋1⦌ : SimplexCategory)
      | 1 => SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
      | 2 => 𝟙 (⦋0⦌ : SimplexCategory)) (fun i j => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl) h₁
  refine ⟨z, Eq.trans ?_ (congrArg SSet.π₀.mk hz.symm)⟩
  refine Eq.trans (congrArg SSet.π₀.mk
    ((BallCuts.restElements S hX).toHom_app (lastTwoFace α β) h)) ?_
  exact BallCuts.π₀_mk_restTuple_eq S (BallCuts.isGood_path_gather hpath)
    (hX (lastTwoFace α β) h) fun _ => h₁

end Gathered

section Boxes

variable (hκ : κ = 1 ∨ κ = -1) {ρ : Fin 4 → Fin 4}
  (hρ : ∀ n : Fin 4, κ * zigzagCut 1 n = 3 - 2 * (ρ n : ℕ)) (S : AxisStrand len ∅)
  {t : LowerSet (Local.Face 1 Local.pairIndex)} (hX : (zigzag κ).IsGoodOn (cubeFaces 1 t) ∅)
  {α : ⦋1⦌ ⟶ ⦋3⦌}

include hκ hρ

/-- The boxes before the maximum and below the middle are regular. -/
theorem exists_regular_lower {β : ⦋1⦌ ⟶ ⦋2⦌} (h) (hα : ∀ j, ρ (α.toOrderHom j) ≤ 1)
    (hβ : ∀ j, β.toOrderHom j ≤ 1) :
    ∃ z, SSet.π₀.mk (((toLastTwo 1 (cubeAll t 1 ≫ (BallCuts.restElements S hX).toHom)).app
        (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) ⟨pairFace α β, h⟩) =
      SSet.π₀.mk (((Functor.whiskerLeft (lastTwo 1)
        (degenerateLast (withoutBeads len).toDiagram)).app
          (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z) := by
  refine exists_regular_zigzag S hX h (a := 1) fun x hx => ?_
  rw [between_self]
  refine hasGoodCuts_lower hκ le_abs_zigzagCut (fun j => ?_) fun j => ?_
  · refine (?_ : κ * zigzagCut 1 (α.toOrderHom j) = 3 ∨ κ * zigzagCut 1 (α.toOrderHom j) = 1)
    rw [hρ]
    have := hα j
    generalize ρ (α.toOrderHom j) = n at this ⊢
    fin_cases n <;> simp at this ⊢
    norm_num
  · refine between_mem_Icc hx (?_ : zigzagCut 2 (β.toOrderHom j) ∈ _) (by norm_num)
    rw [zigzagCut_two]
    have := hβ j
    generalize β.toOrderHom j = n at this ⊢
    fin_cases n <;> simp at this ⊢ <;> norm_num

/-- The boxes behind the minimum and above the middle are regular. -/
theorem exists_regular_upper {β : ⦋1⦌ ⟶ ⦋2⦌} (h) (hα : ∀ j, 2 ≤ ρ (α.toOrderHom j))
    (hβ : ∀ j, 1 ≤ β.toOrderHom j) :
    ∃ z, SSet.π₀.mk (((toLastTwo 1 (cubeAll t 1 ≫ (BallCuts.restElements S hX).toHom)).app
        (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) ⟨pairFace α β, h⟩) =
      SSet.π₀.mk (((Functor.whiskerLeft (lastTwo 1)
        (degenerateLast (withoutBeads len).toDiagram)).app
          (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z) := by
  refine exists_regular_zigzag S hX h (a := 1) fun x hx => ?_
  rw [between_self]
  refine hasGoodCuts_upper hκ le_abs_zigzagCut (fun j => ?_) fun j => ?_
  · refine (?_ : κ * zigzagCut 1 (α.toOrderHom j) = -1 ∨ κ * zigzagCut 1 (α.toOrderHom j) = -3)
    rw [hρ]
    have := hα j
    generalize ρ (α.toOrderHom j) = n at this ⊢
    fin_cases n <;> simp at this ⊢ <;> norm_num
  · refine between_mem_Icc hx (?_ : zigzagCut 2 (β.toOrderHom j) ∈ _) (by norm_num)
    rw [zigzagCut_two]
    have := hβ j
    generalize β.toOrderHom j = n at this ⊢
    fin_cases n <;> simp at this ⊢
    norm_num

/-- The long box is regular. -/
theorem exists_regular_long {β : ⦋1⦌ ⟶ ⦋2⦌} (h)
    (hα : ∀ j, ρ (α.toOrderHom j) = 0 ∨ ρ (α.toOrderHom j) = 3) (hβ : ∀ j, β.toOrderHom j ≠ 1) :
    ∃ z, SSet.π₀.mk (((toLastTwo 1 (cubeAll t 1 ≫ (BallCuts.restElements S hX).toHom)).app
        (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) ⟨pairFace α β, h⟩) =
      SSet.π₀.mk (((Functor.whiskerLeft (lastTwo 1)
        (degenerateLast (withoutBeads len).toDiagram)).app
          (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z) := by
  refine exists_regular_zigzag S hX h (a := -1) fun x hx => ?_
  have hβ' : ∀ j, abs (between (zigzagCut 2 (β.toOrderHom j)) 0 x) = 7 / 2 * (1 - x) := fun j => by
    have e : between (zigzagCut 2 (β.toOrderHom j)) 0 x =
        zigzagCut 2 (β.toOrderHom j) * (1 - x) := by
      rw [between]
      ring
    rw [e, abs_mul, abs_of_nonneg (sub_nonneg.2 hx.2), zigzagCut_two]
    congr 1
    have := hβ j
    generalize β.toOrderHom j = n at this ⊢
    fin_cases n <;> simp at this ⊢ <;> norm_num [abs_of_pos]
  have ha : between 1 (-1) x = 1 - 2 * x := by
    rw [between]
    ring
  rw [ha]
  refine hasGoodCuts_long hκ le_abs_zigzagCut (abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (fun j => ?_) (fun j => (hβ' j).trans_le (by linarith [hx.1])) fun j => ?_
  · refine (?_ : κ * zigzagCut 1 (α.toOrderHom j) = 3 ∨ κ * zigzagCut 1 (α.toOrderHom j) = -3)
    rw [hρ]
    rcases hα j with h | h <;> rw [h] <;> norm_num
  · exact (lt_or_ge (1 - 2 * x) 0).imp id fun h =>
      (by linarith [hx.1] : _ < 7 / 2 * (1 - x)).trans_eq (hβ' j).symm

/-- The lowest edge behind the maximum is idle. -/
theorem hasIdleEdge_bottom {β : ⦋0⦌ ⟶ ⦋2⦌} (h) (hα : ∀ j, 1 ≤ ρ (α.toOrderHom j))
    (hβ : ∀ j, β.toOrderHom j = 0) :
    HasIdleEdge (toLastTwo 1 (cubeAll t 1 ≫ (BallCuts.restElements S hX).toHom)) α β h := by
  refine hasIdleEdge_zigzag S hX h (p := 0) fun x hx => ?_
  rw [between_self]
  refine hasGoodCuts_bottom hκ le_abs_zigzagCut (fun j => ?_) fun j => ?_
  · refine (?_ : κ * between (zigzagCut 1 (α.toOrderHom j)) 0 x ∈ Set.Icc (-3) 1)
    have e : κ * between (zigzagCut 1 (α.toOrderHom j)) 0 x =
        between (κ * zigzagCut 1 (α.toOrderHom j)) 0 x := by
      rw [between, between]
      ring
    rw [e]
    refine between_mem_Icc hx ?_ (by norm_num)
    rw [hρ]
    have := hα j
    generalize ρ (α.toOrderHom j) = n at this ⊢
    fin_cases n <;> simp at this ⊢ <;> norm_num
  · refine (congrArg (fun n : Fin 3 => zigzagCut 2 n) (hβ j)).trans ((zigzagCut_two _).trans ?_)
    norm_num

/-- The highest edge before the minimum is idle. -/
theorem hasIdleEdge_top {β : ⦋0⦌ ⟶ ⦋2⦌} (h) (hα : ∀ j, ρ (α.toOrderHom j) ≤ 2)
    (hβ : ∀ j, β.toOrderHom j = 2) :
    HasIdleEdge (toLastTwo 1 (cubeAll t 1 ≫ (BallCuts.restElements S hX).toHom)) α β h := by
  refine hasIdleEdge_zigzag S hX h (p := 0) fun x hx => ?_
  rw [between_self]
  refine hasGoodCuts_top hκ le_abs_zigzagCut (fun j => ?_) fun j => ?_
  · refine (?_ : κ * between (zigzagCut 1 (α.toOrderHom j)) 0 x ∈ Set.Icc (-1) 3)
    have e : κ * between (zigzagCut 1 (α.toOrderHom j)) 0 x =
        between (κ * zigzagCut 1 (α.toOrderHom j)) 0 x := by
      rw [between, between]
      ring
    rw [e]
    refine between_mem_Icc hx ?_ (by norm_num)
    rw [hρ]
    have := hα j
    generalize ρ (α.toOrderHom j) = n at this ⊢
    fin_cases n <;> simp at this ⊢ <;> norm_num
  · refine (congrArg (fun n : Fin 3 => zigzagCut 2 n) (hβ j)).trans ((zigzagCut_two _).trans ?_)
    norm_num

end Boxes

/-- The cuts of the first zigzag are good for the faces of a configuration of a cancelling pair. -/
theorem isGoodOn_pairRegion : (zigzag (-1)).IsGoodOn (cubeFaces 1 Local.pairRegion) ∅ :=
  isGoodOn_zigzag (.inl ⟨rfl, rfl, rfl⟩)

/-- The cuts of the second zigzag are good for the faces of a mirrored configuration. -/
theorem isGoodOn_mirrorRegion : (zigzag 1).IsGoodOn (cubeFaces 1 mirrorRegion) ∅ :=
  isGoodOn_zigzag (.inr ⟨rfl, rfl, rfl⟩)

/-- **The first zigzag** is a configuration of a cancelling pair. -/
theorem isBirthMember_zigzag (S : AxisStrand len ∅) :
    IsBirthMember (toLastTwo 1 (cubeAll Local.pairRegion 1 ≫
        (BallCuts.restElements S isGoodOn_pairRegion).toHom))
      (Functor.whiskerLeft (lastTwo 1) (degenerateLast (withoutBeads len).toDiagram)) := by
  have hρ : ∀ n : Fin 4, -1 * zigzagCut 1 n = 3 - 2 * ((id n : Fin 4) : ℕ) := fun n => by
    rw [zigzagCut_one, id]
    ring
  exact ⟨exists_regular_lower (.inr rfl) hρ S isGoodOn_pairRegion _ (by decide) (by decide),
    exists_regular_upper (.inr rfl) hρ S isGoodOn_pairRegion _ (by decide) (by decide),
    exists_regular_long (.inr rfl) hρ S isGoodOn_pairRegion _ (by decide) (by decide),
    hasIdleEdge_bottom (.inr rfl) hρ S isGoodOn_pairRegion _ (by decide) (by decide),
    hasIdleEdge_top (.inr rfl) hρ S isGoodOn_pairRegion _ (by decide) (by decide)⟩

/-- **The second zigzag** is a mirrored configuration. -/
theorem isMirroredMember_zigzag (S : AxisStrand len ∅) :
    IsMirroredMember (toLastTwo 1 (cubeAll mirrorRegion 1 ≫
        (BallCuts.restElements S isGoodOn_mirrorRegion).toHom))
      (Functor.whiskerLeft (lastTwo 1) (degenerateLast (withoutBeads len).toDiagram)) := by
  have hρ : ∀ n : Fin 4, 1 * zigzagCut 1 n = 3 - 2 * ((n.rev : Fin 4) : ℕ) := fun n => by
    rw [zigzagCut_one]
    fin_cases n <;> norm_num [Fin.rev]
  exact ⟨exists_regular_lower (.inl rfl) hρ S isGoodOn_mirrorRegion _ (by decide) (by decide),
    exists_regular_upper (.inl rfl) hρ S isGoodOn_mirrorRegion _ (by decide) (by decide),
    exists_regular_long (.inl rfl) hρ S isGoodOn_mirrorRegion _ (by decide) (by decide),
    hasIdleEdge_bottom (.inl rfl) hρ S isGoodOn_mirrorRegion _ (by decide) (by decide),
    hasIdleEdge_top (.inl rfl) hρ S isGoodOn_mirrorRegion _ (by decide) (by decide)⟩

end Supplements
