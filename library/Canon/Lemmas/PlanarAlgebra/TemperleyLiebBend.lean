/-
The Temperley–Lieb algebras as algebras of boxes.
-/
import Canon.Lemmas.PlanarAlgebra.TemperleyLiebCalculus
import Canon.Lemmas.TemperleyLieb.Count
import Canon.Lemmas.TemperleyLieb.GeneratorAlgebra
import Canon.Lemmas.TemperleyLieb.Rainbow
import Canon.Lemmas.PlanarAlgebra.Embedding.Act

/-!
# Bending all bottom points

Turning all `n` bottom points of a diagram from `n` to `n` points up to the right gives a box
with `n + n` points, and every box arises once.  Composition of diagrams becomes the action of
boxes, the identity nested cups, one more strand a cup in the middle, and the last generator two
cups side by side.

* `TemperleyLiebB.bendBox`: the linear map from the algebra to the boxes;
* `TemperleyLiebB.bendBox_injective`, `TemperleyLiebB.range_bendBox`: it is a bijection onto the
  boxes with `n + n` points;
* `TemperleyLiebB.bendBox_mul`, `bendBox_one`, `bendBox_addStrand`, `bendBox_gen`: the
  operations.
-/

noncomputable section

namespace TemperleyLiebB

open PlanarEmbedding

variable {n : ℕ}

/-- The box of a diagram: all bottom points are turned up to the right. -/
def Diagram.bendAll (D : Diagram n n) : Diagram 0 (n + n) :=
  (Diagram.rainbowCup n).comp (D.tensor (Diagram.id n))

/-- The colourings compatible with a bent diagram. -/
theorem isRel_bendAll (D : Diagram n n) :
    IsRel (Finsupp.single D.bendAll (1 : ℂ)) fun _ Y =>
      Compat D.1 (Sum.elim (colRestr n fun t => Y (n + n - 1 - t)) (colRestr n Y)) := by
  have hD := (isRel_single (k := ℂ) D).tensor (isRel_id (k := ℂ) n)
  rw [tensorLin_single_single, mul_one] at hD
  have h := IsRel.comp (1 : ℂ) (isRel_rainbowCup (k := ℂ) n) hD
    (fun _ Z t => if t < n then Z (n + n - 1 - t) else Z t) (by
      rintro X Y Z h1 ⟨-, h2⟩ t ht
      split_ifs with g
      · rw [h1 t (n + n - 1 - t) (by omega), ← show n + (n - 1 - t) = n + n - 1 - t by omega]
        exact h2 (n - 1 - t) (by omega)
      · rw [← show n + (t - n) = t by omega]
        exact h2 (t - n) (by omega))
  rw [compose_single_single, one_pow, one_mul, one_mul] at h
  refine h.congr fun X Z => ?_
  dsimp only
  have e : colRestr n (fun t => if t < n then Z (n + n - 1 - t) else Z t) =
      colRestr n fun t => Z (n + n - 1 - t) := colRestr_congr fun t ht => if_pos ht
  rw [e]
  refine ⟨fun hc => hc.2.1, fun hc => ⟨fun i j hij => ?_, hc, fun t ht => ?_⟩⟩
  · split_ifs <;> exact congrArg Z (by omega)
  · rw [if_neg (by omega)]

/-- Turning all points up loses nothing. -/
theorem Diagram.bendAll_injective :
    Function.Injective (Diagram.bendAll : Diagram n n → Diagram 0 (n + n)) := by
  intro D D' e
  refine Finsupp.single_left_injective (one_ne_zero (α := ℂ))
    ((isRel_single D).ext (isRel_single D') fun X Y => ?_)
  obtain ⟨E, hE, hR⟩ := isRel_bendAll D
  obtain rfl : D.bendAll = E := Finsupp.single_left_injective one_ne_zero hE
  obtain ⟨E', hE', hR'⟩ := isRel_bendAll D'
  obtain rfl : D'.bendAll = E' := Finsupp.single_left_injective one_ne_zero hE'
  let V : ℕ → Bool := fun t => if t < n then Y t else X (n + n - 1 - t)
  have h1 : colRestr n (fun t => V (n + n - 1 - t)) = colRestr n X :=
    colRestr_congr fun t ht => by
      show (if _ then _ else _) = _
      rw [if_neg (by omega)]
      exact congrArg X (by omega)
  have h2 : colRestr n V = colRestr n Y := colRestr_congr fun t ht => if_pos ht
  have key := hR X V
  have key' := hR' X V
  dsimp only at key key'
  rw [h1, h2] at key key'
  rw [e] at key
  exact key.symm.trans key'

/-- Every box with `n + n` points is a bent diagram. -/
theorem Diagram.bendAll_bijective :
    Function.Bijective (Diagram.bendAll : Diagram n n → Diagram 0 (n + n)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨Diagram.bendAll_injective, ?_⟩
  rw [card_diagram_self, card_diagram, Nat.zero_add, if_pos ⟨n, rfl⟩, ← two_mul,
    Nat.mul_div_cancel_left n two_pos]

/-- The box of a combination of diagrams on `n` strands. -/
def bendBox (n : ℕ) : (Diagram n n →₀ ℂ) →ₗ[ℂ] Boxes :=
  boxEmb (n + n) ∘ₗ Finsupp.lmapDomain ℂ ℂ Diagram.bendAll

/-- The box of one diagram. -/
theorem bendBox_single (D : Diagram n n) (r : ℂ) :
    bendBox n (Finsupp.single D r) = boxEmb (n + n) (Finsupp.single D.bendAll r) := by
  rw [bendBox, LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

variable (δ : ℂ)

/-- The box is the composite of nested cups and the combination beside straight strands. -/
theorem bendBox_eq_compose (x : Diagram n n →₀ ℂ) :
    bendBox n x = boxEmb (n + n) (compose δ (Finsupp.single (Diagram.rainbowCup n) 1)
      (tensorLin x (Finsupp.single (Diagram.id n) 1))) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single D r =>
    rw [bendBox_single, tensorLin_single_single, mul_one,
      ← Finsupp.smul_single_one D.bendAll, ← Finsupp.smul_single_one (D.tensor _) r]
    simp only [map_smul]
    refine congrArg (r • ·) (congrArg _ ?_)
    have hD := (isRel_single (k := ℂ) D).tensor (isRel_id (k := ℂ) n)
    rw [tensorLin_single_single, mul_one] at hD
    have h := IsRel.comp δ (isRel_rainbowCup (k := ℂ) n) hD
      (fun _ Z t => if t < n then Z (n + n - 1 - t) else Z t) (by
        rintro X Y Z h1 ⟨-, h2⟩ t ht
        split_ifs with g
        · rw [h1 t (n + n - 1 - t) (by omega), ← show n + (n - 1 - t) = n + n - 1 - t by omega]
          exact h2 (n - 1 - t) (by omega)
        · rw [← show n + (t - n) = t by omega]
          exact h2 (t - n) (by omega))
    refine (isRel_bendAll D).ext h fun X Z => ?_
    have e : colRestr n (fun t => if t < n then Z (n + n - 1 - t) else Z t) =
        colRestr n fun t => Z (n + n - 1 - t) := colRestr_congr fun t ht => if_pos ht
    dsimp only
    rw [e]
    refine ⟨fun hc => ⟨fun i j hij => ?_, hc, fun t ht => ?_⟩, fun hc => hc.2.1⟩
    · split_ifs <;> exact congrArg Z (by omega)
    · rw [if_neg (by omega)]

/-- Bending is injective. -/
theorem bendBox_injective : Function.Injective (bendBox n) :=
  (boxEmb_injective _).comp (Finsupp.mapDomain_injective Diagram.bendAll_injective)

/-- Bending reaches every box with `n + n` points. -/
theorem range_bendBox : LinearMap.range (bendBox n) = LinearMap.range (boxEmb (n + n)) := by
  refine LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 ?_)
  exact Finsupp.mapDomain_surjective Diagram.bendAll_bijective.2

/-- The identity bends to nested cups. -/
theorem bendBox_one (s : Bool) :
    bendBox n (Finsupp.single (Diagram.id n) 1) =
      nestWith (W := fun _ => Boxes) (fun {_} q => boxCup δ q) (fun _ => boxUnit) s n := by
  rw [boxNest_eq δ, bendBox_eq_compose δ]
  rw [tensorLin_id_id, compose_id_right]

/-- A bent diagram acts as the diagram on the first points. -/
theorem act_bendBox (s : Bool) (x : Diagram n n →₀ ℂ) (z : Diagram 0 (n + n) →₀ ℂ) :
    contractWith (W := fun _ => Boxes) (fun {_} q => boxCap δ q) (s := s) n n
        (boxIns δ 0 (bendBox n x) (boxEmb (n + n) z)) =
      boxEmb (n + n) (compose δ z
        (tensorLin x (Finsupp.single (Diagram.id n) 1))) := by
  induction x using Finsupp.induction_linear with
  | zero =>
    simp
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]
  | single D r =>
    obtain ⟨C, hC, hCe⟩ := boxContract_emb (m := n + n) δ s n n (Nat.le_add_right n n)
    rw [bendBox_single, tensorLin_single_single, mul_one,
      ← Finsupp.smul_single_one D.bendAll, ← Finsupp.smul_single_one (D.tensor _) r]
    simp only [map_smul, LinearMap.smul_apply]
    refine congrArg (r • ·) ?_
    rw [boxIns_emb δ (Nat.zero_le _), insBoxLin_single]
    have e₁ : n + n + (n + n) = n + n + 2 * n := by omega
    have hCe' : ∀ w : Diagram 0 (n + n + (n + n)) →₀ ℂ,
        contractWith (W := fun _ => Boxes) (fun {_} q => boxCap δ q) (s := s) n n
            (boxEmb (n + n + (n + n)) w) =
          boxEmb (n + n) (compose δ w (Finsupp.single (C.cast e₁.symm rfl) 1)) := by
      suffices key : ∀ (a : ℕ) (h : a = n + n + 2 * n) (w : Diagram 0 a →₀ ℂ),
          contractWith (W := fun _ => Boxes) (fun {_} q => boxCap δ q) (s := s) n n
              (boxEmb a w) =
            boxEmb (n + n) (compose δ w (Finsupp.single (C.cast h.symm rfl) 1)) from key _ e₁
      rintro a rfl w
      exact hCe w
    rw [hCe', compose_assoc]
    refine congrArg (fun w => boxEmb (n + n) (compose δ z w)) ?_
    have hD := (isRel_single (k := ℂ) D).tensor (isRel_id (k := ℂ) n)
    rw [tensorLin_single_single, mul_one] at hD
    have h := IsRel.comp δ (isRel_insBox (k := ℂ) 0 (n + n) (Nat.zero_le _) D.bendAll)
      (isRel_single_cast e₁.symm rfl hC)
      (fun X Z t => if t < n then Z t else if t < n + n then X (n + n - 1 - t)
        else X (t - (n + n))) (by
        rintro X Y Z ⟨-, -, h3⟩ ⟨c1, c2, -⟩ t ht
        have hup : ∀ u, u < n + n → Y (u + (n + n)) = X u := fun u hu =>
          (h3 u (Nat.zero_le u) hu).symm
        split_ifs with g g'
        · exact c1 t g
        · have := c2 (t - n) (by omega)
          rw [show n + (t - n) = t by omega] at this
          rw [this, ← hup (n + n - 1 - t) (by omega)]
          exact congrArg Y (by omega)
        · rw [← hup (t - (n + n)) (by omega)]
          exact congrArg Y (by omega))
    refine h.ext hD fun X Z => ?_
    obtain ⟨E, hE, hR⟩ := isRel_bendAll D
    obtain rfl : D.bendAll = E := Finsupp.single_left_injective one_ne_zero hE
    unfold Diagram.BoxCompat
    rw [hR]
    have e1 : colRestr n (fun t => if 0 + (n + n - 1 - t) < n then Z (0 + (n + n - 1 - t))
        else if 0 + (n + n - 1 - t) < n + n then X (n + n - 1 - (0 + (n + n - 1 - t)))
        else X (0 + (n + n - 1 - t) - (n + n))) = colRestr n X := colRestr_congr fun t ht => by
      rw [if_neg (by omega), if_pos (by omega)]
      exact congrArg X (by omega)
    have e2 : colRestr n (fun t => if 0 + t < n then Z (0 + t)
        else if 0 + t < n + n then X (n + n - 1 - (0 + t))
        else X (0 + t - (n + n))) = colRestr n Z := colRestr_congr fun t ht => by
      rw [if_pos (by omega), Nat.zero_add]
    dsimp only
    rw [e1, e2]
    constructor
    · rintro ⟨⟨-, hc, -⟩, -, -, c3⟩
      refine ⟨hc, fun t ht => ?_⟩
      have := c3 (n + t) (Nat.le_add_right n t) (by omega)
      rw [if_neg (by omega), if_neg (by omega)] at this
      exact ((congrArg X (by omega)).trans this)
    · rintro ⟨hc, hid⟩
      refine ⟨⟨fun t ht => absurd ht (Nat.not_lt_zero t), hc, fun t _ ht => ?_⟩,
        fun t ht => if_pos ht, fun u hu => ?_, fun t ht htm => ?_⟩
      · rw [if_neg (by omega), if_neg (by omega)]
        exact congrArg X (by omega)
      · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        exact congrArg X (by omega)
      · rw [if_neg (by omega), if_neg (by omega)]
        have := hid (t - n) (by omega)
        rw [show n + (t - n) = t by omega] at this
        exact (congrArg X (by omega)).trans this

/-- Bending turns composition into the action of boxes. -/
theorem bendBox_mul (s : Bool) (x y : Diagram n n →₀ ℂ) :
    bendBox n (compose δ y x) =
      contractWith (W := fun _ => Boxes) (fun {_} q => boxCap δ q) (s := s) n n
        (boxIns δ 0 (bendBox n x) (bendBox n y)) := by
  rw [bendBox_eq_compose δ y, act_bendBox, compose_assoc, compose_tensorLin, compose_id_left,
    bendBox_eq_compose δ]

/-- One more strand is a cup in the middle. -/
theorem bendBox_addStrand (x : Diagram n n →₀ ℂ) :
    bendBox (n + 1) (tensorLin x (Finsupp.single (Diagram.id 1) 1)) =
      boxCup δ n (bendBox n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single D r =>
    rw [← Finsupp.smul_single_one D r]
    simp only [map_smul, LinearMap.smul_apply]
    refine congrArg (r • ·) ?_
    rw [tensorLin_single_single, mul_one, bendBox_single, bendBox_single,
      boxCup_emb δ (show n ≤ n + n by omega)]
    have h := IsRel.comp δ (isRel_bendAll D) (isRel_cupAt n (n + n) (by omega))
      (fun _ Z t => if t < n then Z t else Z (t + 2)) (by
        rintro X Y Z - ⟨-, h1, h3⟩ t ht
        split_ifs with g
        · exact (h1 t g).symm
        · exact (h3 t (Nat.not_lt.1 g) ht).symm)
    refine boxEmb_congr (by omega) (isRel_bendAll (D.tensor (Diagram.id 1))) h fun X Z => ?_
    have hT := (isRel_single (k := ℂ) D).tensor (isRel_id (k := ℂ) 1)
    rw [tensorLin_single_single, mul_one] at hT
    obtain ⟨T, hT', hRT⟩ := hT
    obtain rfl : D.tensor (Diagram.id 1) = T := Finsupp.single_left_injective one_ne_zero hT'
    rw [hRT]
    dsimp only
    have e1 : colRestr n (fun t => Z (n + 1 + (n + 1) - 1 - t)) =
        colRestr n (fun t => if n + n - 1 - t < n then Z (n + n - 1 - t)
          else Z (n + n - 1 - t + 2)) := colRestr_congr fun t ht => by
      rw [if_neg (by omega)]
      exact congrArg Z (by omega)
    have e2 : colRestr n Z = colRestr n (fun t => if t < n then Z t else Z (t + 2)) :=
      colRestr_congr fun t ht => (if_pos ht).symm
    rw [e1, e2]
    constructor
    · rintro ⟨hc, h0⟩
      refine ⟨hc, ?_, fun t ht => ?_, fun t ht htm => ?_⟩
      · have := h0 0 Nat.one_pos
        exact ((congrArg Z (Nat.add_zero n)).symm.trans this.symm).trans (congrArg Z (by omega))
      · rw [if_pos ht]
      · rw [if_neg (by omega)]
    · rintro ⟨hc, h0, -, -⟩
      refine ⟨hc, fun t ht => ?_⟩
      obtain rfl : t = 0 := by omega
      exact ((congrArg Z (by omega)).trans h0.symm).trans (congrArg Z (Nat.add_zero n).symm)

/-- The last generator is two cups side by side. -/
theorem bendBox_gen (s : Bool) (m : ℕ) :
    bendBox (m + 2) (Finsupp.single (Diagram.cupCap m (Nat.lt_succ_self (m + 1))) 1) =
      boxCup δ (m + 2) (boxCup δ m
        (nestWith (W := fun _ => Boxes) (fun {_} q => boxCup δ q) (fun _ => boxUnit) s m)) := by
  rw [boxNest_eq, boxCup_emb δ (show m ≤ m + m by omega), boxCup_emb δ (by omega),
    bendBox_single, compose_assoc]
  have h2 := IsRel.comp δ (isRel_cupAt (k := ℂ) m (m + m) (by omega))
    (isRel_cupAt (k := ℂ) (m + 2) (m + m + 2) (by omega))
    (fun _ Z t => if t < m + 2 then Z t else Z (t + 2)) (by
      rintro X Y Z - ⟨-, h1, h3⟩ t ht
      split_ifs with g
      · exact (h1 t g).symm
      · exact (h3 t (Nat.not_lt.1 g) ht).symm)
  have h := IsRel.comp δ (isRel_rainbowCup (k := ℂ) m) h2
    (fun _ Z t => if t < m then Z t else Z (t + 4)) (by
      rintro X Y Z - ⟨⟨-, h1, h3⟩, -, -, -⟩ t ht
      split_ifs with g
      · rw [← h1 t g, if_pos (by omega)]
      · rw [← h3 t (Nat.not_lt.1 g) ht, if_neg (by omega)])
  refine boxEmb_congr (by omega) (isRel_bendAll _) h fun X Z => ?_
  have hlt : m + 1 < m + 2 := Nat.lt_succ_self _
  have hcc := IsRel.comp (1 : ℂ) (isRel_capAt (k := ℂ) m m le_rfl)
    (isRel_cupAt (k := ℂ) m m le_rfl) (fun X _ t => X t) (by
      rintro X Y Z ⟨-, h1, -⟩ - t ht
      exact (h1 t ht).symm)
  rw [compose_single_single, one_pow, one_mul, one_mul,
    (Diagram.capAt_comp_cupAt m le_rfl).1] at hcc
  obtain ⟨G, hG, hRG⟩ := hcc
  obtain rfl : Diagram.cupCap m hlt = G := Finsupp.single_left_injective one_ne_zero hG
  rw [hRG]
  constructor
  · rintro ⟨⟨a0, -, -⟩, b0, b1, -⟩
    refine ⟨fun i j hij => ?_, ⟨?_, fun t ht => ?_, fun t ht htm => ?_⟩, ?_, fun t ht => ?_,
      fun t ht htm => ?_⟩
    · rcases lt_or_ge i m with g | g
      · rw [if_pos g, if_neg (by omega)]
        exact (b1 i g).trans (congrArg Z (by omega))
      · rw [if_neg (by omega), if_pos (by omega)]
        exact ((b1 j (by omega)).trans (congrArg Z (by omega))).symm
    · rw [if_pos (by omega), if_pos (by omega)]
      exact b0
    · rw [if_pos ht, if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
    · exact (congrArg Z (by omega)).trans (a0.symm.trans (congrArg Z (by omega)))
    · rw [if_pos ht]
    · rw [if_neg (by omega)]
  · rintro ⟨a, ⟨b0, -, -⟩, c0, -, -⟩
    rw [if_pos (by omega), if_pos (by omega)] at b0
    refine ⟨⟨?_, fun t ht => rfl, fun t ht htm => absurd htm (by omega)⟩, b0, fun t ht => ?_,
      fun t ht htm => absurd htm (by omega)⟩
    · exact (congrArg Z (by omega)).trans (c0.symm.trans (congrArg Z (by omega)))
    · have := a t (m + m - 1 - t) (by omega)
      rw [if_pos ht, if_neg (by omega)] at this
      exact this.trans (congrArg Z (by omega))

end TemperleyLiebB

end
