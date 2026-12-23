/-
The calculus of cups, caps and insertions on Temperley–Lieb diagrams without bottom points.
-/
import Canon.Lemmas.TemperleyLieb.BoxOperations
import Canon.Lemmas.TemperleyLieb.GramPositive
import Canon.Lemmas.PlanarAlgebra.Embedding.Calculus

/-!
# The Temperley–Lieb calculus

A box with `m` points on its top edge is a combination of diagrams without bottom points and
with `m` top points.  Cups, caps and insertions are composition with the corresponding diagrams,
a closed loop counts `δ`, and the reflection is the left-right mirror with conjugate
coefficients.  These operations satisfy the relations of `PlanarEmbedding.StarCalculus`, and for
a real `δ ≥ 2` those of `PlanarEmbedding.SubfactorCalculus`, the positivity being that of the
Gram form.

* `TemperleyLiebB.Boxes`: the combinations of boxes with any numbers of points;
* `TemperleyLiebB.starCalculus`, `TemperleyLiebB.subfactorCalculus`: the calculi.
-/

noncomputable section

namespace TemperleyLiebB

open PlanarEmbedding
open scoped ComplexConjugate

/-- The combinations of diagrams without bottom points, with any number of top points. -/
abbrev Boxes : Type := (Σ m, Diagram 0 m) →₀ ℂ

/-- The boxes with `m` points among all boxes. -/
def boxEmb (m : ℕ) : (Diagram 0 m →₀ ℂ) →ₗ[ℂ] Boxes :=
  Finsupp.lmapDomain ℂ ℂ (Sigma.mk m)

/-- One box with a coefficient among all boxes. -/
theorem boxEmb_single {m : ℕ} (D : Diagram 0 m) (r : ℂ) :
    boxEmb m (Finsupp.single D r) = Finsupp.single ⟨m, D⟩ r := by
  simp [boxEmb, Finsupp.lmapDomain_apply]

/-- The boxes with `m` points embed. -/
theorem boxEmb_injective (m : ℕ) : Function.Injective (boxEmb m) :=
  Finsupp.mapDomain_injective sigma_mk_injective

/-- Boxes made by composing with loop-free diagrams of equal relations are equal. -/
theorem boxEmb_compose_congr (δ : ℂ) {m a b : ℕ} (h : a = b) {f : Diagram m a →₀ ℂ}
    {g : Diagram m b →₀ ℂ} {R R' : (ℕ → Bool) → (ℕ → Bool) → Prop} (hf : IsRel f R)
    (hg : IsRel g R') (hR : ∀ X Y, R X Y ↔ R' X Y) (y : Diagram 0 m →₀ ℂ) :
    boxEmb a (compose δ y f) = boxEmb b (compose δ y g) := by
  subst h
  rw [hf.ext hg hR]

/-- Two single boxes of equal relations are equal. -/
theorem boxEmb_congr {a b : ℕ} (h : a = b) {f : Diagram 0 a →₀ ℂ}
    {g : Diagram 0 b →₀ ℂ} {R R' : (ℕ → Bool) → (ℕ → Bool) → Prop} (hf : IsRel f R)
    (hg : IsRel g R') (hR : ∀ X Y, R X Y ↔ R' X Y) : boxEmb a f = boxEmb b g := by
  subst h
  rw [hf.ext hg hR]

/-- The cap at the places `p`, `p + 1`, on all boxes; zero on boxes that have no such places. -/
def boxCap (δ : ℂ) (p : ℕ) : Boxes →ₗ[ℂ] Boxes :=
  Finsupp.lift Boxes ℂ _ fun e =>
    match e with
    | ⟨n + 2, D⟩ =>
      if h : p ≤ n then
        boxEmb n (compose δ (Finsupp.single D 1) (Finsupp.single (Diagram.capAt p h) 1))
      else 0
    | _ => 0

/-- The insertion of a box after the first `p` points; zero on boxes with fewer points. -/
def boxIns (δ : ℂ) (p : ℕ) : Boxes →ₗ[ℂ] Boxes →ₗ[ℂ] Boxes :=
  Finsupp.lift (Boxes →ₗ[ℂ] Boxes) ℂ _ fun f => Finsupp.lift Boxes ℂ _ fun e =>
    if h : p ≤ e.1 then
      boxEmb (e.1 + f.1)
        (compose δ (Finsupp.single e.2 1) (Finsupp.single (f.2.insBox p e.1 h) 1))
    else 0

/-- The empty box. -/
def boxUnit : Boxes := boxEmb 0 (Finsupp.single (Diagram.id 0) 1)

/-- The cup at the places `p`, `p + 1`: the insertion of the box with one arc. -/
def boxCup (δ : ℂ) (p : ℕ) : Boxes →ₗ[ℂ] Boxes :=
  boxIns δ p (boxEmb 2 (Finsupp.single Diagram.cup 1))

/-- The reflection of all boxes in a vertical line, with conjugate coefficients. -/
def boxAdj : Boxes →ₗ⋆[ℂ] Boxes where
  toFun x := (x.mapRange conj (map_zero _)).mapDomain fun e => ⟨e.1, e.2.mirrorCast rfl rfl⟩
  map_add' x y := by
    rw [Finsupp.mapRange_add (map_add _), Finsupp.mapDomain_add]
  map_smul' r x := by
    rw [Finsupp.mapRange_smul' r (conj r) x (fun c => map_mul (starRingEnd ℂ) r c),
      Finsupp.mapDomain_smul]

variable (δ : ℂ)

/-- The cap on boxes with enough points is composition with the diagram of the cap. -/
theorem boxCap_emb {p n : ℕ} (h : p ≤ n) (x : Diagram 0 (n + 2) →₀ ℂ) :
    boxCap δ p (boxEmb (n + 2) x) =
      boxEmb n (compose δ x (Finsupp.single (Diagram.capAt p h) 1)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single D r =>
    rw [boxEmb_single, ← Finsupp.smul_single_one, map_smul]
    conv_rhs => rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, map_smul]
    simp [boxCap, h]

/-- The insertion into boxes with enough points is composition with the diagram of insertion. -/
theorem boxIns_emb {p m j : ℕ} (h : p ≤ m) (x : Diagram 0 j →₀ ℂ) (y : Diagram 0 m →₀ ℂ) :
    boxIns δ p (boxEmb j x) (boxEmb m y) = boxEmb (m + j) (compose δ y (insBoxLin p m h x)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single E s =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | single D r =>
      rw [boxEmb_single, boxEmb_single, insBoxLin_single, ← Finsupp.smul_single_one _ s,
        ← Finsupp.smul_single_one _ r]
      conv_rhs => rw [← Finsupp.smul_single_one _ s, ← Finsupp.smul_single_one _ r]
      simp only [map_smul, LinearMap.smul_apply]
      simp [boxIns, h, smul_comm r s]

/-- The cup is composition with the diagram of the cup. -/
theorem boxCup_emb {p m : ℕ} (h : p ≤ m) (y : Diagram 0 m →₀ ℂ) :
    boxCup δ p (boxEmb m y) =
      boxEmb (m + 2) (compose δ y (Finsupp.single (Diagram.cupAt p h) 1)) := by
  rw [boxCup, boxIns_emb δ h, insBoxLin_single, insBox_cup_eq_cupAt]

/-- Two linear expressions in a box agree when they agree on the diagrams. -/
theorem forall_boxEmb {M : Type*} [AddCommGroup M] [Module ℂ M] {m : ℕ} (f g : Boxes →ₗ[ℂ] M)
    (h : ∀ E : Diagram 0 m, f (boxEmb m (Finsupp.single E 1)) = g (boxEmb m (Finsupp.single E 1)))
    {x : Boxes} (hx : x ∈ LinearMap.range (boxEmb m)) : f x = g x := by
  obtain ⟨x, rfl⟩ := hx
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single E r =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, h]

/-- Membership of a box in its degree. -/
theorem boxEmb_mem {m : ℕ} (x : Diagram 0 m →₀ ℂ) : boxEmb m x ∈ LinearMap.range (boxEmb m) :=
  ⟨x, rfl⟩

variable {p q m j i : ℕ}

/-- Inserting the empty box changes nothing. -/
theorem boxUnit_ins (h : p ≤ m) (y : Diagram 0 m →₀ ℂ) :
    boxIns δ p boxUnit (boxEmb m y) = boxEmb m y := by
  rw [boxUnit, boxIns_emb δ h, insBoxLin_single]
  refine (boxEmb_compose_congr δ (Nat.add_zero m) (isRel_insBox p m h _) (isRel_id m)
    (fun X Y => ?_) y).trans (by rw [compose_id_right])
  constructor
  · rintro ⟨h1, -, h3⟩ t ht
    rcases lt_or_ge t p with g | g
    · exact h1 t g
    · exact h3 t g ht
  · exact fun h' => ⟨fun t ht => h' t (by omega), boxCompat_id_zero _, fun t _ ht => h' t ht⟩

/-- Inserting a box into the empty box gives it back. -/
theorem boxIns_unit (x : Diagram 0 j →₀ ℂ) : boxIns δ 0 (boxEmb j x) boxUnit = boxEmb j x := by
  rw [boxUnit, boxIns_emb δ (Nat.zero_le 0), compose_id_left]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single E r =>
    rw [insBoxLin_single, ← Finsupp.smul_single_one, map_smul,
      ← Finsupp.smul_single_one _ r, map_smul]
    refine congrArg (r • ·) (boxEmb_congr (Nat.zero_add j) (isRel_insBox 0 0 le_rfl E)
      (isRel_box E) fun X Y => ?_)
    simp only [Nat.zero_add, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, true_and,
      and_true]

/-- The reflection of one box with a coefficient. -/
theorem boxAdj_single (D : Diagram 0 m) (r : ℂ) :
    boxAdj (boxEmb m (Finsupp.single D r)) =
      boxEmb m (Finsupp.single (D.mirrorCast rfl rfl) (conj r)) := by
  simp [boxAdj, boxEmb_single]

/-- The reflection of boxes with `m` points is the mirror with conjugate coefficients. -/
theorem boxAdj_emb (x : Diagram 0 m →₀ ℂ) :
    boxAdj (boxEmb m x) = boxEmb m (mirrorLin rfl rfl (conjLin x)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [conjLin]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, ← map_add, ← map_add]
    exact congrArg _ (congrArg _ (Finsupp.mapRange_add (hf := star_zero ℂ) star_add x y).symm)
  | single D r =>
    rw [boxAdj_single]
    simp [conjLin, mirrorLin_single]

/-- The insertion after an insertion is the insertion into the inserted box. -/
theorem boxIns_boxIns {x y z : Boxes} (hx : x ∈ LinearMap.range (boxEmb j))
    (hz : z ∈ LinearMap.range (boxEmb i)) (hy : y ∈ LinearMap.range (boxEmb m))
    (hp : p ≤ m) (hq : q ≤ j) :
    boxIns δ p (boxIns δ q z x) y = boxIns δ (p + q) z (boxIns δ p x y) := by
  obtain ⟨d, rfl⟩ := hy
  refine forall_boxEmb (((boxIns δ p).flip (boxEmb m d)).comp (boxIns δ q z))
    ((boxIns δ (p + q) z).comp ((boxIns δ p).flip (boxEmb m d))) (fun E => ?_) hx
  refine forall_boxEmb
    (((boxIns δ p).flip (boxEmb m d)).comp ((boxIns δ q).flip (boxEmb j (Finsupp.single E 1))))
    ((boxIns δ (p + q)).flip (boxIns δ p (boxEmb j (Finsupp.single E 1)) (boxEmb m d)))
    (fun G => ?_) hz
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  have hin := IsRel.comp δ (isRel_box (k := ℂ) E) (isRel_insBox q j hq G)
    (fun _ Z t => if t < q then Z t else Z (t + i)) (by
      rintro X Y Z - ⟨h1, -, h3⟩ t ht
      split_ifs with g
      · exact h1 t g
      · exact h3 t (Nat.not_lt.1 g) ht)
  have h2 := IsRel.comp δ (isRel_insBox (k := ℂ) p m hp E)
    (isRel_insBox (p + q) (m + j) (by omega) G)
    (fun _ Z t => if t < p + q then Z t else Z (t + i)) (by
      rintro X Y Z - ⟨h1, -, h3⟩ t ht
      split_ifs with g
      · exact h1 t g
      · exact h3 t (Nat.not_lt.1 g) ht)
  obtain ⟨E', hE', hRE'⟩ := hin
  rw [boxIns_emb δ hq, insBoxLin_single, hE', boxIns_emb δ hp, insBoxLin_single,
    boxIns_emb δ hp, insBoxLin_single, boxIns_emb δ (show p + q ≤ m + j by omega),
    insBoxLin_single, compose_assoc]
  refine boxEmb_compose_congr δ (by omega) (isRel_insBox p m hp E') h2 (fun X Z => ?_) d
  rw [Diagram.BoxCompat, hRE']
  constructor
  · rintro ⟨h1, ⟨hE, h4, hG, h6⟩, h3⟩
    refine ⟨⟨fun t ht => ?_, ?_, fun t ht htm => ?_⟩, fun t ht => ?_, ?_, fun t ht htm => ?_⟩
    · rw [if_pos (by omega)]
      exact h1 t ht
    · refine (Diagram.BoxCompat.congr E fun t ht => ?_).1 hE
      rcases lt_or_ge t q with g | g
      · rw [if_pos g, if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega), Nat.add_assoc]
    · rw [if_neg (by omega), h3 t ht htm]
      exact congrArg Z (by omega)
    · rw [if_pos ht]
    · refine (Diagram.BoxCompat.congr G fun t _ => ?_).1 hG
      rw [Nat.add_assoc]
    · rw [if_neg (by omega)]
  · rintro ⟨⟨h1, hE, h3⟩, h4, hG, h6⟩
    refine ⟨fun t ht => ?_, ⟨?_, fun t ht => ?_, ?_, fun t ht htj => ?_⟩, fun t ht htm => ?_⟩
    · rw [h1 t ht, if_pos (by omega)]
    · refine (Diagram.BoxCompat.congr E fun t ht => ?_).1 hE
      rcases lt_or_ge t q with g | g
      · rw [if_pos g, if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega), Nat.add_assoc]
    · rw [if_pos ht]
    · refine (Diagram.BoxCompat.congr G fun t _ => ?_).1 hG
      rw [Nat.add_assoc]
    · rw [if_neg (by omega)]
    · rw [h3 t ht htm, if_neg (by omega)]
      exact congrArg Z (by omega)

/-- Insertions side by side commute. -/
theorem boxIns_comm {x y z : Boxes} (hx : x ∈ LinearMap.range (boxEmb j))
    (hz : z ∈ LinearMap.range (boxEmb i)) (hy : y ∈ LinearMap.range (boxEmb m))
    (hpq : p ≤ q) (hq : q ≤ m) :
    boxIns δ p x (boxIns δ q z y) = boxIns δ (q + j) z (boxIns δ p x y) := by
  obtain ⟨d, rfl⟩ := hy
  refine forall_boxEmb ((boxIns δ p).flip (boxIns δ q z (boxEmb m d)))
    ((boxIns δ (q + j) z).comp ((boxIns δ p).flip (boxEmb m d))) (fun E => ?_) hx
  refine forall_boxEmb
    ((boxIns δ p (boxEmb j (Finsupp.single E 1))).comp ((boxIns δ q).flip (boxEmb m d)))
    ((boxIns δ (q + j)).flip (boxIns δ p (boxEmb j (Finsupp.single E 1)) (boxEmb m d)))
    (fun G => ?_) hz
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  have h1 := IsRel.comp δ (isRel_insBox (k := ℂ) q m hq G)
    (isRel_insBox p (m + i) (by omega) E)
    (fun _ Z t => if t < p then Z t else Z (t + j)) (by
      rintro X Y Z - ⟨h1, -, h3⟩ t ht
      split_ifs with g
      · exact h1 t g
      · exact h3 t (Nat.not_lt.1 g) ht)
  have h2 := IsRel.comp δ (isRel_insBox (k := ℂ) p m (hpq.trans hq) E)
    (isRel_insBox (q + j) (m + j) (by omega) G)
    (fun _ Z t => if t < q + j then Z t else Z (t + i)) (by
      rintro X Y Z - ⟨h1, -, h3⟩ t ht
      split_ifs with g
      · exact h1 t g
      · exact h3 t (Nat.not_lt.1 g) ht)
  rw [boxIns_emb δ hq, insBoxLin_single, boxIns_emb δ (hpq.trans hq), insBoxLin_single,
    boxIns_emb δ (show p ≤ m + i by omega), insBoxLin_single,
    boxIns_emb δ (show q + j ≤ m + j by omega), insBoxLin_single, compose_assoc, compose_assoc]
  refine boxEmb_compose_congr δ (by omega) h1 h2 (fun X Z => ?_) d
  constructor
  · rintro ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩
    refine ⟨⟨fun t ht => ?_, ?_, fun t ht htm => ?_⟩, fun t ht => if_pos ht, ?_,
      fun t ht _ => if_neg (by omega)⟩
    · rw [if_pos (by omega), a1 t (by omega), if_pos ht]
    · refine (Diagram.BoxCompat.congr E fun t ht => ?_).1 b2
      rw [if_pos (by omega)]
    · rcases lt_or_ge t q with g | g
      · rw [if_pos (by omega), a1 t g, if_neg (by omega)]
      · rw [if_neg (by omega), a3 t g htm, if_neg (by omega)]
        exact congrArg Z (by omega)
    · refine (Diagram.BoxCompat.congr G fun t _ => ?_).1 a2
      rw [if_neg (by omega)]
      exact congrArg Z (by omega)
  · rintro ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩
    refine ⟨⟨fun t ht => ?_, ?_, fun t ht htm => ?_⟩, fun t ht => if_pos ht, ?_,
      fun t ht _ => if_neg (by omega)⟩
    · rcases lt_or_ge t p with g | g
      · rw [if_pos g, a1 t g, if_pos (by omega)]
      · rw [if_neg (by omega), a3 t g (by omega), if_pos (by omega)]
    · refine (Diagram.BoxCompat.congr G fun t _ => ?_).1 b2
      rw [if_neg (by omega)]
      exact congrArg Z (by omega)
    · rw [if_neg (by omega), a3 t (by omega) htm, if_neg (by omega)]
      exact congrArg Z (by omega)
    · refine (Diagram.BoxCompat.congr E fun t ht => ?_).1 a2
      rw [if_pos (by omega)]

/-- A cap in an inserted box is a cap on the row. -/
theorem boxIns_boxCap {x y : Boxes} (hx : x ∈ LinearMap.range (boxEmb (j + 2)))
    (hy : y ∈ LinearMap.range (boxEmb m)) (hp : p ≤ m) (hq : q ≤ j) :
    boxIns δ p (boxCap δ q x) y = boxCap δ (p + q) (boxIns δ p x y) := by
  obtain ⟨d, rfl⟩ := hy
  obtain ⟨e, rfl⟩ := hx
  rw [boxCap_emb δ hq, boxIns_emb δ hp, boxIns_emb δ hp]
  refine Eq.trans ?_ (boxCap_emb δ (n := m + j) (show p + q ≤ m + j by omega) _).symm
  rw [compose_assoc]
  exact congrArg (fun w => boxEmb (m + j) (compose δ d w))
    (compose_insBoxLin_capAt δ hp hq e).symm

/-- Caps side by side commute. -/
theorem boxCap_boxCap {y : Boxes} (hy : y ∈ LinearMap.range (boxEmb (m + 4)))
    (hpq : p ≤ q) (hq : q ≤ m) :
    boxCap δ p (boxCap δ (q + 2) y) = boxCap δ q (boxCap δ p y) := by
  obtain ⟨d, rfl⟩ := hy
  rw [boxCap_emb δ (n := m + 2) (show q + 2 ≤ m + 2 by omega),
    boxCap_emb δ (n := m) (hpq.trans hq), boxCap_emb δ (n := m + 2) (show p ≤ m + 2 by omega),
    boxCap_emb δ (n := m) hq, compose_assoc, compose_assoc]
  have h1 := IsRel.comp δ (isRel_capAt (k := ℂ) (q + 2) (m + 2) (by omega))
    (isRel_capAt p m (hpq.trans hq))
    (fun X _ t => if t < q + 2 then X t else X (t + 2)) (by
      rintro X Y Z ⟨-, h1, h3⟩ - t ht
      split_ifs with g
      · exact (h1 t g).symm
      · exact (h3 t (Nat.not_lt.1 g) ht).symm)
  have h2 := IsRel.comp δ (isRel_capAt (k := ℂ) p (m + 2) (by omega)) (isRel_capAt q m hq)
    (fun X _ t => if t < p then X t else X (t + 2)) (by
      rintro X Y Z ⟨-, h1, h3⟩ - t ht
      split_ifs with g
      · exact (h1 t g).symm
      · exact (h3 t (Nat.not_lt.1 g) ht).symm)
  refine boxEmb_compose_congr δ rfl h1 h2 (fun X Z => ?_) d
  constructor
  · rintro ⟨⟨a0, -, -⟩, b0, b1, b3⟩
    rw [if_pos (show p < q + 2 by omega), if_pos (show p + 1 < q + 2 by omega)] at b0
    refine ⟨⟨b0, fun t ht => (if_pos ht).symm, fun t ht _ => (if_neg (by omega)).symm⟩,
      ?_, fun t ht => ?_, fun t ht htm => ?_⟩
    · rw [if_neg (by omega), if_neg (by omega)]
      exact a0
    · rcases lt_or_ge t p with g | g
      · rw [if_pos g, ← b1 t g, if_pos (by omega)]
      · rw [if_neg (by omega), ← b3 t g (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), ← b3 t (by omega) htm, if_neg (by omega)]
  · rintro ⟨⟨a0, -, -⟩, b0, b1, b3⟩
    rw [if_neg (show ¬ q < p by omega), if_neg (show ¬ q + 1 < p by omega)] at b0
    refine ⟨⟨b0, fun t ht => (if_pos ht).symm, fun t ht _ => (if_neg (by omega)).symm⟩,
      ?_, fun t ht => ?_, fun t ht htm => ?_⟩
    · rw [if_pos (by omega), if_pos (by omega)]
      exact a0
    · rw [if_pos (by omega), ← b1 t (by omega), if_pos ht]
    · rcases lt_or_ge t q with g | g
      · rw [if_pos (by omega), ← b1 t g, if_neg (by omega)]
      · rw [if_neg (by omega), ← b3 t g htm, if_neg (by omega)]

/-- A cap to the left of an inserted box. -/
theorem boxCap_boxIns_left {x y : Boxes} (hx : x ∈ LinearMap.range (boxEmb j))
    (hy : y ∈ LinearMap.range (boxEmb (m + 2))) (hpq : p ≤ q) (hq : q ≤ m) :
    boxCap δ p (boxIns δ (q + 2) x y) = boxIns δ q x (boxCap δ p y) := by
  obtain ⟨d, rfl⟩ := hy
  refine forall_boxEmb ((boxCap δ p).comp ((boxIns δ (q + 2)).flip (boxEmb (m + 2) d)))
    ((boxIns δ q).flip (boxCap δ p (boxEmb (m + 2) d))) (fun E => ?_) hx
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  have hins := isRel_insBox (k := ℂ) (q + 2) (m + 2) (by omega) E
  have h2 := IsRel.comp δ (isRel_capAt (k := ℂ) p m (hpq.trans hq)) (isRel_insBox q m hq E)
    (fun X _ t => if t < p then X t else X (t + 2)) (by
      rintro X Y Z ⟨-, h1, h3⟩ - t ht
      split_ifs with g
      · exact (h1 t g).symm
      · exact (h3 t (Nat.not_lt.1 g) ht).symm)
  have e : m + 2 + j = m + j + 2 := by omega
  rw [boxIns_emb δ (show q + 2 ≤ m + 2 by omega), insBoxLin_single,
    boxEmb_compose_congr δ e hins
      (isRel_single_cast rfl e hins) (fun _ _ => Iff.rfl) d,
    boxCap_emb δ (n := m + j) (show p ≤ m + j by omega), boxCap_emb δ (n := m) (hpq.trans hq),
    boxIns_emb δ hq, insBoxLin_single, compose_assoc, compose_assoc]
  have h1 := IsRel.comp δ (isRel_single_cast rfl e hins)
    (isRel_capAt p (m + j) (by omega))
    (fun X Z t => if t < p then Z t else if t < p + 2 then X t else Z (t - 2)) (by
      rintro X Y Z ⟨a1, -, -⟩ ⟨-, b1, b3⟩ t ht
      split_ifs with g g'
      · exact b1 t g
      · exact (a1 t (by omega)).symm
      · rw [← b3 (t - 2) (by omega) (by omega)]
        exact congrArg Y (by omega))
  refine boxEmb_compose_congr δ rfl h1 h2 (fun X Z => ?_) d
  constructor
  · rintro ⟨⟨a1, a2, a3⟩, b0, -, -⟩
    refine ⟨⟨?_, fun t ht => (if_pos ht).symm, fun t ht _ => (if_neg (by omega)).symm⟩,
      fun t ht => ?_, ?_, fun t ht htm => ?_⟩
    · rwa [if_neg (show ¬ p < p by omega), if_pos (show p < p + 2 by omega),
        if_neg (show ¬ p + 1 < p by omega), if_pos (show p + 1 < p + 2 by omega)] at b0
    · rcases lt_or_ge t p with g | g
      · rw [if_pos g, a1 t (by omega), if_pos g]
      · rw [if_neg (by omega), a1 (t + 2) (by omega), if_neg (by omega), if_neg (by omega)]
        exact congrArg Z (by omega)
    · refine (Diagram.BoxCompat.congr E fun t _ => ?_).1 a2
      rw [if_neg (by omega), if_neg (by omega)]
      exact congrArg Z (by omega)
    · rw [if_neg (by omega), a3 (t + 2) (by omega) (by omega), if_neg (by omega),
        if_neg (by omega)]
      exact congrArg Z (by omega)
  · rintro ⟨⟨a0, -, -⟩, b1, b2, b3⟩
    refine ⟨⟨fun t ht => ?_, ?_, fun t ht htm => ?_⟩, ?_, fun t ht => if_pos ht,
      fun t ht htm => ?_⟩
    · rcases lt_or_ge t p with g | g
      · rw [if_pos g, ← b1 t (by omega), if_pos g]
      · rcases lt_or_ge t (p + 2) with g' | g'
        · rw [if_neg (by omega), if_pos g']
        · rw [if_neg (by omega), if_neg (by omega), ← b1 (t - 2) (by omega), if_neg (by omega)]
          exact congrArg X (by omega)
    · refine (Diagram.BoxCompat.congr E fun t _ => ?_).1 b2
      rw [if_neg (by omega), if_neg (by omega)]
      exact congrArg Z (by omega)
    · rw [if_neg (by omega), if_neg (by omega), show t + j - 2 = t - 2 + j by omega,
        ← b3 (t - 2) (by omega) (by omega), if_neg (by omega)]
      exact congrArg X (by omega)
    · rwa [if_neg (show ¬ p < p by omega), if_pos (show p < p + 2 by omega),
        if_neg (show ¬ p + 1 < p by omega), if_pos (show p + 1 < p + 2 by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
      exact congrArg Z (by omega)

/-- A cap to the right of an inserted box. -/
theorem boxCap_boxIns_right {x y : Boxes} (hx : x ∈ LinearMap.range (boxEmb j))
    (hy : y ∈ LinearMap.range (boxEmb (m + 2))) (hpq : p ≤ q) (hq : q ≤ m) :
    boxCap δ (q + j) (boxIns δ p x y) = boxIns δ p x (boxCap δ q y) := by
  obtain ⟨d, rfl⟩ := hy
  refine forall_boxEmb ((boxCap δ (q + j)).comp ((boxIns δ p).flip (boxEmb (m + 2) d)))
    ((boxIns δ p).flip (boxCap δ q (boxEmb (m + 2) d))) (fun E => ?_) hx
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  have hins := isRel_insBox (k := ℂ) p (m + 2) (by omega) E
  have h2 := IsRel.comp δ (isRel_capAt (k := ℂ) q m hq) (isRel_insBox p m (hpq.trans hq) E)
    (fun X _ t => if t < q then X t else X (t + 2)) (by
      rintro X Y Z ⟨-, h1, h3⟩ - t ht
      split_ifs with g
      · exact (h1 t g).symm
      · exact (h3 t (Nat.not_lt.1 g) ht).symm)
  have e : m + 2 + j = m + j + 2 := by omega
  rw [boxIns_emb δ (show p ≤ m + 2 by omega), insBoxLin_single,
    boxEmb_compose_congr δ e hins
      (isRel_single_cast rfl e hins) (fun _ _ => Iff.rfl) d,
    boxCap_emb δ (n := m + j) (show q + j ≤ m + j by omega), boxCap_emb δ (n := m) hq,
    boxIns_emb δ (hpq.trans hq), insBoxLin_single, compose_assoc, compose_assoc]
  have h1 := IsRel.comp δ (isRel_single_cast rfl e hins)
    (isRel_capAt (q + j) (m + j) (by omega))
    (fun X Z t => if t < q + j then Z t else if t < q + j + 2 then X (t - j) else Z (t - 2)) (by
      rintro X Y Z ⟨-, -, a3⟩ ⟨-, b1, b3⟩ t ht
      split_ifs with g g'
      · exact b1 t g
      · rw [a3 (t - j) (by omega) (by omega)]
        exact congrArg Y (by omega)
      · rw [← b3 (t - 2) (by omega) (by omega)]
        exact congrArg Y (by omega))
  refine boxEmb_compose_congr δ rfl h1 h2 (fun X Z => ?_) d
  constructor
  · rintro ⟨⟨a1, a2, a3⟩, b0, -, -⟩
    refine ⟨⟨?_, fun t ht => (if_pos ht).symm, fun t ht _ => (if_neg (by omega)).symm⟩,
      fun t ht => ?_, ?_, fun t ht htm => ?_⟩
    · rwa [if_neg (show ¬ q + j < q + j by omega), if_pos (show q + j < q + j + 2 by omega),
        if_neg (show ¬ q + j + 1 < q + j by omega),
        if_pos (show q + j + 1 < q + j + 2 by omega), Nat.add_sub_cancel,
        show q + j + 1 - j = q + 1 by omega] at b0
    · rw [if_pos (by omega), a1 t ht, if_pos (by omega)]
    · refine (Diagram.BoxCompat.congr E fun t ht => ?_).1 a2
      rw [if_pos (by omega)]
    · rcases lt_or_ge t q with g | g
      · rw [if_pos g, a3 t ht (by omega), if_pos (by omega)]
      · rw [if_neg (by omega), a3 (t + 2) (by omega) (by omega), if_neg (by omega),
          if_neg (by omega)]
        exact congrArg Z (by omega)
  · rintro ⟨⟨a0, -, -⟩, b1, b2, b3⟩
    refine ⟨⟨fun t ht => ?_, ?_, fun t ht htm => ?_⟩, ?_, fun t ht => if_pos ht,
      fun t ht htm => ?_⟩
    · rw [if_pos (by omega), ← b1 t ht, if_pos (by omega)]
    · refine (Diagram.BoxCompat.congr E fun t ht => ?_).1 b2
      rw [if_pos (by omega)]
    · rcases lt_or_ge t q with g | g
      · rw [if_pos (by omega), ← b3 t ht (by omega), if_pos g]
      · rcases lt_or_ge t (q + 2) with g' | g'
        · rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]
        · rw [if_neg (by omega), if_neg (by omega), show t + j - 2 = t - 2 + j by omega,
            ← b3 (t - 2) (by omega) (by omega), if_neg (by omega)]
          exact congrArg X (by omega)
    · rwa [if_neg (show ¬ q + j < q + j by omega), if_pos (show q + j < q + j + 2 by omega),
        if_neg (show ¬ q + j + 1 < q + j by omega),
        if_pos (show q + j + 1 < q + j + 2 by omega), Nat.add_sub_cancel,
        show q + j + 1 - j = q + 1 by omega]
    · rw [if_neg (by omega), if_neg (by omega)]
      exact congrArg Z (by omega)

/-- The zigzag with the cap on the right is straight. -/
theorem boxCap_succ_boxCup {y : Boxes} (hy : y ∈ LinearMap.range (boxEmb m)) (hp : p + 1 ≤ m) :
    boxCap δ (p + 1) (boxCup δ p y) = y := by
  obtain ⟨d, rfl⟩ := hy
  rw [boxCup_emb δ (show p ≤ m by omega), boxCap_emb δ hp, compose_assoc]
  have h := IsRel.comp δ (isRel_cupAt (k := ℂ) p m (by omega)) (isRel_capAt (p + 1) m hp)
    (fun X _ t => if t < p then X t else if t < p + 3 then X p else X (t - 2)) (by
      rintro X Y Z ⟨a0, a1, a3⟩ ⟨b0, -, -⟩ t ht
      split_ifs with g g'
      · exact a1 t g
      · have hy2 : Y (p + 2) = X p := a3 p le_rfl (by omega)
        rcases (show t = p ∨ t = p + 1 ∨ t = p + 2 by omega) with rfl | rfl | rfl
        · rw [a0, b0, hy2]
        · rw [b0, hy2]
        · exact hy2
      · rw [← a3 (t - 2) (by omega) (by omega)]
        exact congrArg Y (by omega))
  refine (boxEmb_compose_congr δ rfl h (isRel_id m) (fun X Z => ?_) d).trans
    (by rw [compose_id_right])
  constructor
  · rintro ⟨-, -, b1, b3⟩ t ht
    rcases lt_or_ge t (p + 1) with g | g
    · rw [← b1 t g]
      split_ifs with g' g''
      · rfl
      · rw [show t = p by omega]
      · omega
    · rw [← b3 t g ht, if_neg (by omega), if_neg (by omega)]
      exact congrArg X (by omega)
  · intro h'
    refine ⟨⟨?_, fun t ht => if_pos ht, fun t ht _ => ?_⟩, ?_, fun t ht => ?_, fun t ht htm => ?_⟩
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (by omega)]
      split_ifs with g
      · rw [show t = p by omega]
      · exact congrArg X (by omega)
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    · rw [← h' t (by omega)]
      split_ifs with g g'
      · rfl
      · rw [show t = p by omega]
      · omega
    · rw [if_neg (by omega), if_neg (by omega), ← h' t htm]
      exact congrArg X (by omega)

/-- The zigzag with the cap on the left is straight. -/
theorem boxCap_boxCup_succ {y : Boxes} (hy : y ∈ LinearMap.range (boxEmb m)) (hp : p + 1 ≤ m) :
    boxCap δ p (boxCup δ (p + 1) y) = y := by
  obtain ⟨d, rfl⟩ := hy
  rw [boxCup_emb δ hp, boxCap_emb δ (show p ≤ m by omega), compose_assoc]
  have h := IsRel.comp δ (isRel_cupAt (k := ℂ) (p + 1) m hp) (isRel_capAt p m (by omega))
    (fun X _ t => if t < p then X t else if t < p + 3 then X p else X (t - 2)) (by
      rintro X Y Z ⟨a0, a1, a3⟩ ⟨b0, -, -⟩ t ht
      split_ifs with g g'
      · exact a1 t (by omega)
      · have hy0 : Y p = X p := a1 p (by omega)
        rcases (show t = p ∨ t = p + 1 ∨ t = p + 2 by omega) with rfl | rfl | rfl
        · exact hy0
        · rw [← b0, hy0]
        · rw [← a0, ← b0, hy0]
      · rw [← a3 (t - 2) (by omega) (by omega)]
        exact congrArg Y (by omega))
  refine (boxEmb_compose_congr δ rfl h (isRel_id m) (fun X Z => ?_) d).trans
    (by rw [compose_id_right])
  constructor
  · rintro ⟨-, -, b1, b3⟩ t ht
    rcases lt_or_ge t p with g | g
    · rw [← b1 t g, if_pos g]
    · rw [← b3 t g ht, if_neg (by omega)]
      split_ifs with g'
      · rw [show t = p by omega]
      · exact congrArg X (by omega)
  · intro h'
    refine ⟨⟨?_, fun t ht => ?_, fun t ht _ => ?_⟩, ?_, fun t ht => ?_, fun t ht htm => ?_⟩
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    · split_ifs with g g'
      · rfl
      · rw [show t = p by omega]
      · omega
    · rw [if_neg (by omega), if_neg (by omega)]
      exact congrArg X (by omega)
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    · rw [if_pos ht]
      exact h' t (by omega)
    · rw [if_neg (by omega), ← h' t htm]
      split_ifs with g
      · rw [show t = p by omega]
      · exact congrArg X (by omega)

/-- A loop is a factor `δ`. -/
theorem boxCap_boxCup_self {y : Boxes} (hy : y ∈ LinearMap.range (boxEmb m)) (hp : p ≤ m) :
    boxCap δ p (boxCup δ p y) = δ • y := by
  obtain ⟨d, rfl⟩ := hy
  rw [boxCup_emb δ hp, boxCap_emb δ hp, compose_assoc, compose_cupAt_capAt δ p hp,
    ← Finsupp.smul_single_one, map_smul, map_smul, compose_id_right]

/-- The shading of the region plays no part: the nested cups are the rainbow. -/
theorem boxNest_eq (s : Bool) : ∀ n,
    nestWith (W := fun _ => Boxes) (fun {_} q => boxCup δ q) (fun _ => boxUnit) s n =
      boxEmb (n + n) (Finsupp.single (Diagram.rainbowCup n) 1) := by
  intro n
  induction n with
  | zero =>
    show boxUnit = _
    have hsub : Diagram.rainbowCup 0 = Diagram.id 0 :=
      Subtype.ext (funext fun x => by rcases x with x | x <;> exact x.elim0)
    rw [hsub]
    rfl
  | succ n ih =>
    show boxCup δ n (nestWith (W := fun _ => Boxes) (fun {_} q => boxCup δ q)
      (fun _ => boxUnit) s n) = _
    rw [ih, boxCup_emb δ (show n ≤ n + n by omega)]
    have h := IsRel.comp δ (isRel_rainbowCup (k := ℂ) n) (isRel_cupAt n (n + n) (by omega))
      (fun _ Z t => if t < n then Z t else Z (t + 2)) (by
        rintro X Y Z - ⟨-, h1, h3⟩ t ht
        split_ifs with g
        · exact (h1 t g).symm
        · exact (h3 t (Nat.not_lt.1 g) ht).symm)
    refine boxEmb_congr (by omega) h (isRel_rainbowCup (n + 1)) fun X Z => ?_
    constructor
    · rintro ⟨h1, h0, -, -⟩ u v huv
      rcases lt_trichotomy u n with g | rfl | g
      · have := h1 u (n + n - 1 - u) (by omega)
        rw [if_pos g, if_neg (by omega)] at this
        exact this.trans (congrArg Z (by omega))
      · rw [show v = u + 1 by omega]
        exact h0
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt g) with g' | g'
        · rw [← g', show v = n by omega]
          exact h0.symm
        · have := h1 v (u - 2) (by omega)
          rw [if_pos (by omega), if_neg (by omega), show u - 2 + 2 = u by omega] at this
          exact this.symm
    · intro h'
      refine ⟨fun u v huv => ?_, h' n (n + 1) (by omega), fun t ht => (if_pos ht).symm,
        fun t ht _ => (if_neg (by omega)).symm⟩
      split_ifs <;> exact h' _ _ (by omega)

/-- Nested caps on boxes are composition with a diagram of nested caps. -/
theorem boxContract_emb (s : Bool) : ∀ (c b : ℕ), c ≤ m →
    ∃ C : Diagram (m + 2 * b) m, IsRel (Finsupp.single C (1 : ℂ))
      (fun X Y => (∀ t < c, X t = Y t) ∧ (∀ u < b, X (c + u) = X (c + (2 * b - 1 - u))) ∧
        ∀ t, c ≤ t → t < m → X (t + 2 * b) = Y t) ∧
      ∀ x : Diagram 0 (m + 2 * b) →₀ ℂ,
        contractWith (W := fun _ => Boxes) (fun {_} q => boxCap δ q) (s := s) c b
            (boxEmb (m + 2 * b) x) = boxEmb m (compose δ x (Finsupp.single C 1)) := by
  intro c b
  induction b generalizing c m with
  | zero =>
    intro hc
    obtain ⟨C, hC⟩ := exists_nestedCaps (k := ℂ) c 0 m hc
    refine ⟨C, hC, fun x => ?_⟩
    show boxEmb m x = _
    refine ((congrArg (boxEmb m) (compose_id_right δ x)).symm.trans
      (boxEmb_compose_congr δ rfl (isRel_id m) hC (fun X Y => ⟨fun h => ⟨fun t ht => h t (by omega),
        fun u hu => absurd hu (Nat.not_lt_zero u), fun t _ ht => h t ht⟩, fun h t ht => ?_⟩) x))
    rcases lt_or_ge t c with g | g
    · exact h.1 t g
    · exact h.2.2 t g ht
  | succ b ih =>
    intro hc
    obtain ⟨C, hC⟩ := exists_nestedCaps (k := ℂ) c (b + 1) m hc
    obtain ⟨C', hC', hx'⟩ := ih (m := m + 2) (c + 1) (by omega)
    have hF := IsRel.comp δ hC' (isRel_capAt c m hc)
      (fun X _ t => if t < c + 1 then X t else X (t + 2 * b)) (by
        rintro X Y Z ⟨a1, -, a3⟩ - t ht
        split_ifs with g
        · exact (a1 t g).symm
        · exact (a3 t (Nat.not_lt.1 g) ht).symm)
    refine ⟨C, hC, fun x => ?_⟩
    show boxCap δ c (contractWith (W := fun _ => Boxes) (fun {_} q => boxCap δ q) (s := s)
      (c + 1) b (boxEmb (m + 2 * (b + 1)) x)) = _
    suffices key : ∀ (a : ℕ) (_ : a = m + 2 + 2 * b) (D : Diagram a m)
        (_ : IsRel (Finsupp.single D (1 : ℂ)) (fun X Y => (∀ t < c, X t = Y t) ∧
          (∀ u < b + 1, X (c + u) = X (c + (2 * (b + 1) - 1 - u))) ∧
          ∀ t, c ≤ t → t < m → X (t + 2 * (b + 1)) = Y t)) (z : Diagram 0 a →₀ ℂ),
        boxCap δ c (contractWith (W := fun _ => Boxes) (fun {_} q => boxCap δ q) (s := s)
          (c + 1) b (boxEmb a z)) = boxEmb m (compose δ z (Finsupp.single D 1)) from
      key _ (by omega) C hC x
    rintro a rfl D hD z
    rw [hx', boxCap_emb δ hc, compose_assoc]
    refine boxEmb_compose_congr δ rfl hF hD (fun X Z => ?_) z
    rw [if_pos (show c < c + 1 by omega), if_neg (show ¬ c + 1 < c + 1 by omega)]
    constructor
    · rintro ⟨⟨-, a2, -⟩, b0, b1, b3⟩
      refine ⟨fun t ht => ?_, fun u hu => ?_, fun t ht htm => ?_⟩
      · rw [← b1 t ht, if_pos (by omega)]
      · rcases u with _ | u
        · rw [show c + (2 * (b + 1) - 1 - 0) = c + 1 + 2 * b by omega]
          exact b0
        · rw [show c + (u + 1) = c + 1 + u by omega,
            show c + (2 * (b + 1) - 1 - (u + 1)) = c + 1 + (2 * b - 1 - u) by omega]
          exact a2 u (by omega)
      · rw [← b3 t ht htm, if_neg (by omega)]
        exact congrArg X (by omega)
    · rintro ⟨c1, c2, c3⟩
      refine ⟨⟨fun t ht => (if_pos ht).symm, fun u hu => ?_,
        fun t ht _ => (if_neg (by omega)).symm⟩, ?_, fun t ht => ?_, fun t ht htm => ?_⟩
      · have := c2 (u + 1) (by omega)
        rwa [show c + (u + 1) = c + 1 + u by omega,
          show c + (2 * (b + 1) - 1 - (u + 1)) = c + 1 + (2 * b - 1 - u) by omega] at this
      · have := c2 0 (by omega)
        rwa [show c + (2 * (b + 1) - 1 - 0) = c + 1 + 2 * b by omega] at this
      · rw [if_pos (by omega)]
        exact c1 t ht
      · rw [if_neg (by omega), ← c3 t ht htm]
        exact congrArg X (by omega)

/-- A box turned once around is itself. -/
theorem boxTurn (s : Bool) {x : Boxes} (hx : x ∈ LinearMap.range (boxEmb m)) :
    contractWith (W := fun _ => Boxes) (fun {_} q => boxCap δ q) (s := s) m m
      (boxIns δ m x (nestWith (W := fun _ => Boxes) (fun {_} q => boxCup δ q)
        (fun _ => boxUnit) s m)) = x := by
  rw [boxNest_eq]
  refine forall_boxEmb
    ((contractWith (W := fun _ => Boxes) (fun {_} q => boxCap δ q) (s := s) m m).comp
      ((boxIns δ m).flip (boxEmb (m + m) (Finsupp.single (Diagram.rainbowCup m) 1))))
    LinearMap.id (fun E => ?_) hx
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.id_apply]
  obtain ⟨C, hC, hx'⟩ := boxContract_emb (m := m) δ s m m le_rfl
  have h := IsRel.comp δ (isRel_rainbowCup (k := ℂ) m) (isRel_insBox m (m + m) (by omega) E)
    (fun _ Z t => if t < m then Z t else Z (t + m)) (by
      rintro X Y Z - ⟨h1, -, h3⟩ t ht
      split_ifs with g
      · exact h1 t g
      · exact h3 t (Nat.not_lt.1 g) ht)
  obtain ⟨D, hD, hR⟩ := h
  have hf := IsRel.congr (isRel_single D (k := ℂ)) hR
  have e : m + m + m = m + 2 * m := by omega
  have hcast := isRel_single_cast rfl e hf
  rw [boxIns_emb δ (show m ≤ m + m by omega), insBoxLin_single, hD,
    boxEmb_congr e hf hcast (fun _ _ => Iff.rfl), hx']
  have hF := IsRel.comp δ hcast hC
    (fun _ Z t => if t < m then Z t else if t < m + m then Z (t - m) else Z (m + 2 * m - 1 - t)) (by
      rintro X Y Z ⟨a1, -⟩ ⟨b1, b2, -⟩ t ht
      split_ifs with g g'
      · exact b1 t g
      · have h1 := a1 (t - m) (m + m - 1 - (t - m)) (by omega)
        rw [if_pos (by omega), if_neg (by omega)] at h1
        have h2 := b2 (t - m) (by omega)
        rw [show m + (t - m) = t by omega] at h2
        rw [h2, ← b1 (t - m) (by omega), h1]
        exact congrArg Y (by omega)
      · have h1 := a1 (m + 2 * m - 1 - t) (t - m) (by omega)
        rw [if_pos (by omega), if_neg (by omega)] at h1
        rw [← b1 _ (by omega), h1]
        exact congrArg Y (by omega))
  refine boxEmb_congr rfl hF (isRel_box E) fun X Z => ?_
  constructor
  · rintro ⟨⟨-, -, hE, -⟩, -⟩
    refine (Diagram.BoxCompat.congr E fun t ht => ?_).1 hE
    rw [if_neg (by omega), if_pos (by omega)]
    exact congrArg Z (by omega)
  · intro hE
    refine ⟨⟨fun u v huv => ?_, fun t ht => ?_, ?_, fun t ht _ => ?_⟩,
      fun t ht => if_pos ht, fun u hu => ?_, fun t ht htm => absurd htm (by omega)⟩
    · rcases lt_or_ge u m with g | g
      · rw [if_pos g, if_pos g, if_neg (show ¬ v < m by omega), if_neg (by omega),
          if_neg (by omega)]
        exact congrArg Z (by omega)
      · rw [if_neg (show ¬ u < m by omega), if_pos (show v < m by omega),
          if_neg (by omega), if_neg (by omega), if_pos (show v < m by omega)]
        exact congrArg Z (by omega)
    · rw [if_pos ht]
    · refine (Diagram.BoxCompat.congr E fun t ht => ?_).1 hE
      rw [if_neg (by omega), if_pos (by omega)]
      exact congrArg Z (by omega)
    · rw [if_neg (by omega)]
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
      exact congrArg Z (by omega)

/-- Reflecting twice gives a box back. -/
theorem boxAdj_boxAdj (x : Boxes) : boxAdj (boxAdj x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single e r =>
    obtain ⟨n, D⟩ := e
    rw [← boxEmb_single, boxAdj_single, boxAdj_single, Diagram.mirrorCast_mirrorCast,
      Complex.conj_conj]

/-- The reflection keeps the number of points. -/
theorem boxAdj_mem {x : Boxes} (hx : x ∈ LinearMap.range (boxEmb m)) :
    boxAdj x ∈ LinearMap.range (boxEmb m) := by
  obtain ⟨d, rfl⟩ := hx
  rw [boxAdj_emb]
  exact boxEmb_mem _

/-- The empty box is its own reflection. -/
theorem boxAdj_unit : boxAdj boxUnit = boxUnit := by
  rw [boxUnit, boxAdj_single, Diagram.mirrorCast_id, map_one]

/-- The reflection of a composite with a loop-free diagram, for a real loop value. -/
theorem boxAdj_compose (hδ : conj δ = δ) {a : ℕ} (y : Diagram 0 m →₀ ℂ) (F : Diagram m a) :
    boxAdj (boxEmb a (compose δ y (Finsupp.single F 1))) =
      boxEmb a (compose δ (mirrorLin rfl rfl (conjLin y))
        (Finsupp.single (F.mirrorCast rfl rfl) 1)) := by
  induction y using Finsupp.induction_linear with
  | zero => simp [conjLin]
  | add x y hx hy =>
    have e : conjLin (x + y) = conjLin x + conjLin y :=
      Finsupp.mapRange_add (hf := star_zero ℂ) star_add x y
    simp only [map_add, LinearMap.add_apply, hx, hy, e]
  | single D r =>
    rw [compose_single_single, boxAdj_single]
    simp only [conjLin, Finsupp.mapRange_single, mirrorLin_single, compose_single_single,
      Diagram.mirrorCast_comp, Diagram.mirrorCast_loops, map_mul, map_pow, hδ, map_one,
      Complex.star_def]

/-- The reflection of a cap. -/
theorem boxAdj_boxCap (hδ : conj δ = δ) {y : Boxes}
    (hy : y ∈ LinearMap.range (boxEmb (m + 2))) (hp : p ≤ m) :
    boxAdj (boxCap δ p y) = boxCap δ (m - p) (boxAdj y) := by
  obtain ⟨d, rfl⟩ := hy
  rw [boxCap_emb δ hp, boxAdj_compose δ hδ, boxAdj_emb,
    boxCap_emb δ (show m - p ≤ m by omega)]
  refine boxEmb_compose_congr δ rfl (isRel_mirror _) (isRel_capAt _ _ _) (fun X Y => ?_) _
  have hc := compat_capAtPartner_iff hp
    (colRestr (m + 2) fun t => X (m + 2 - 1 - t)) (colRestr m fun t => Y (m - 1 - t))
  refine hc.trans ?_
  simp only [colRestr, skipTwo_val]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨(congrArg X (by omega)).trans (h0.symm.trans (congrArg X (by omega))),
      fun t ht => ?_, fun t ht htm => ?_⟩
    · have := h1 ⟨m - 1 - t, by omega⟩
      dsimp only at this
      rw [if_neg (show ¬ m - 1 - t < p by omega)] at this
      exact ((congrArg X (by omega)).trans this).trans (congrArg Y (by omega))
    · have := h1 ⟨m - 1 - t, by omega⟩
      dsimp only at this
      rw [if_pos (show m - 1 - t < p by omega)] at this
      exact ((congrArg X (by omega)).trans this).trans (congrArg Y (by omega))
  · rintro ⟨h0, h1, h2⟩
    refine ⟨(congrArg X (by omega)).trans (h0.symm.trans (congrArg X (by omega))), fun i => ?_⟩
    have hi := i.isLt
    split_ifs with g
    · exact (congrArg X (by omega)).trans (h2 (m - 1 - i) (by omega) (by omega))
    · exact (congrArg X (by omega)).trans (h1 (m - 1 - i) (by omega))

/-- The reflection of an insertion. -/
theorem boxAdj_boxIns (hδ : conj δ = δ) {x y : Boxes} (hx : x ∈ LinearMap.range (boxEmb j))
    (hy : y ∈ LinearMap.range (boxEmb m)) (hp : p ≤ m) :
    boxAdj (boxIns δ p x y) = boxIns δ (m - p) (boxAdj x) (boxAdj y) := by
  obtain ⟨d, rfl⟩ := hy
  obtain ⟨e, rfl⟩ := hx
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add e e' he he' => simp only [map_add, LinearMap.add_apply, he, he']
  | single E r =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, map_smul, LinearMap.smul_apply]
    refine congrArg (conj r • ·) ?_
    rw [boxIns_emb δ hp, insBoxLin_single, boxAdj_compose δ hδ, boxAdj_single, map_one,
      boxAdj_emb, boxIns_emb δ (show m - p ≤ m by omega), insBoxLin_single]
    refine boxEmb_compose_congr δ rfl (isRel_mirror _)
      (isRel_insBox _ _ _ (E.mirrorCast rfl rfl)) (fun X Y => ?_) _
    obtain ⟨D', hD', hR⟩ := isRel_insBox (k := ℂ) p m hp E
    obtain rfl : E.insBox p m hp = D' := Finsupp.single_left_injective one_ne_zero hD'
    rw [hR]
    obtain ⟨D'', hD'', hR'⟩ := isRel_mirror (k := ℂ) E
    obtain rfl : E.mirrorCast rfl rfl = D'' := Finsupp.single_left_injective one_ne_zero hD''
    unfold Diagram.BoxCompat
    rw [hR']
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun t ht => ?_, ?_, fun t ht htm => ?_⟩
      · have := h3 (m - 1 - t) (by omega) (by omega)
        exact ((congrArg X (by omega)).trans this).trans (congrArg Y (by omega))
      · convert h2 using 2
        exact (colRestr_congr fun t ht => congrArg Y (by omega))
      · have := h1 (m - 1 - t) (by omega)
        exact ((congrArg X (by omega)).trans this).trans (congrArg Y (by omega))
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun t ht => ?_, ?_, fun t ht htm => ?_⟩
      · have := h3 (m - 1 - t) (by omega) (by omega)
        exact this.trans (congrArg Y (by omega))
      · convert h2 using 2
        exact (colRestr_congr fun t ht => congrArg Y (by omega))
      · have := h1 (m - 1 - t) (by omega)
        exact this.trans (congrArg Y (by omega))

/-- The reflection of a cup. -/
theorem boxAdj_boxCup (hδ : conj δ = δ) {y : Boxes} (hy : y ∈ LinearMap.range (boxEmb m))
    (hp : p ≤ m) : boxAdj (boxCup δ p y) = boxCup δ (m - p) (boxAdj y) := by
  have e : boxAdj (boxEmb 2 (Finsupp.single Diagram.cup 1)) =
      boxEmb 2 (Finsupp.single Diagram.cup 1) := by
    rw [boxAdj_single, map_one]
    refine boxEmb_congr rfl (isRel_mirror Diagram.cup) (isRel_box Diagram.cup) fun X Y => ?_
    rw [boxCompat_cup]
    exact (compat_cupPartner_iff _ _).trans eq_comm
  rw [boxCup, boxAdj_boxIns δ hδ (boxEmb_mem _) hy hp, e, boxCup]

/-- The Temperley–Lieb boxes with a real loop value form a calculus of cups, caps and insertions
with a reflection. -/
def starCalculus (δ : ℝ) : StarCalculus (fun _ : Bool => Boxes) where
  gr _ m := LinearMap.range (boxEmb m)
  unit _ := boxUnit
  cup p := boxCup δ p
  cap p := boxCap δ p
  ins p := boxIns δ p
  δ := δ
  unit_mem _ := boxEmb_mem _
  cup_mem := by
    rintro _ p m y ⟨d, rfl⟩ h
    rw [boxCup_emb _ h]
    exact boxEmb_mem _
  cap_mem := by
    rintro _ p m y ⟨d, rfl⟩ h
    rw [boxCap_emb _ h]
    exact boxEmb_mem _
  ins_mem := by
    rintro _ _ p m j x y - ⟨e, rfl⟩ ⟨d, rfl⟩ h
    rw [boxIns_emb _ h]
    exact boxEmb_mem _
  ins_unit := by
    rintro _ j x ⟨e, rfl⟩
    exact boxIns_unit _ e
  unit_ins := by
    rintro _ _ p m y - ⟨d, rfl⟩ h
    exact boxUnit_ins _ h d
  ins_cup := fun _ hx hy hp hq => boxIns_boxIns _ hx (boxEmb_mem _) hy hp hq
  ins_cap := fun _ hx hy hp hq => boxIns_boxCap _ hx hy hp hq
  ins_ins := fun _ _ hx hz hy hp hq => boxIns_boxIns _ hx hz hy hp hq
  ins_comm := fun _ _ _ hx hz hy hp hq => boxIns_comm _ hx hz hy hp hq
  cap_cap := fun hy hp hq => boxCap_boxCap _ hy hp hq
  cap_ins_left := fun _ hx hy hp hq => boxCap_boxIns_left _ hx hy hp hq
  cap_ins_right := fun _ hx hy hp hq => boxCap_boxIns_right _ hx hy hp hq
  cap_succ_cup := fun hy hp => boxCap_succ_boxCup _ hy hp
  cap_cup_succ := fun hy hp => boxCap_boxCup_succ _ hy hp
  cap_cup_self := fun hy hp => boxCap_boxCup_self _ hy hp
  turn := fun _ hx => boxTurn _ _ hx
  adj := boxAdj
  adj_adj := boxAdj_boxAdj
  adj_mem := boxAdj_mem
  adj_unit _ := boxAdj_unit
  adj_cup := fun hy hp => boxAdj_boxCup _ (Complex.conj_ofReal δ) hy hp
  adj_cap := fun hy hp => boxAdj_boxCap _ (Complex.conj_ofReal δ) hy hp
  adj_ins := fun _ hx hy hp => boxAdj_boxIns _ (Complex.conj_ofReal δ) hx hy hp

/-- The coefficient of the empty box. -/
def boxCoeff : Boxes →ₗ[ℂ] ℂ := Finsupp.lapply ⟨0, Diagram.id 0⟩

/-- The coefficient of the empty box in a box without points. -/
theorem boxCoeff_emb (w : Diagram 0 0 →₀ ℂ) : boxCoeff (boxEmb 0 w) = w (Diagram.id 0) :=
  Finsupp.mapDomain_apply sigma_mk_injective w (Diagram.id 0)

/-- A box without points is a multiple of the empty box. -/
theorem eq_boxCoeff_smul {y : Boxes} (hy : y ∈ LinearMap.range (boxEmb 0)) :
    y = boxCoeff y • boxUnit := by
  obtain ⟨w, rfl⟩ := hy
  have hsub : ∀ d : Diagram 0 0, d = Diagram.id 0 := fun d =>
    Subtype.ext (funext fun z => by rcases z with z | z <;> exact z.elim0)
  rw [boxCoeff_emb, boxUnit, ← map_smul, Finsupp.smul_single_one]
  exact congrArg _ (Finsupp.ext fun d => by rw [hsub d, Finsupp.single_eq_same])

/-- The reflected conjugate of a box inserted on the left of the box and closed by nested caps is
the Gram form of the box. -/
theorem boxCoeff_contract_adj (x : Diagram 0 (m + m) →₀ ℂ) :
    boxCoeff (contractWith (W := fun _ => Boxes) (fun {_} q => boxCap δ q) (s := false) 0 m
        (contractWith (W := fun _ => Boxes) (fun {_} q => boxCap δ q) (s := false) m m
          (boxIns δ 0 (boxAdj (boxEmb (m + m) x)) (boxEmb (m + m) x)))) =
      gramForm δ (conjLin x) x := by
  obtain ⟨C₁, hC₁, h₁⟩ := boxContract_emb (m := m + m) δ false m m (by omega)
  obtain ⟨C₂, hC₂, h₂⟩ := boxContract_emb (m := 0) δ false 0 m le_rfl
  have e₁ : m + m + (m + m) = m + m + 2 * m := by omega
  have e₂ : m + m = 0 + 2 * m := by omega
  have hcast₂ := isRel_single_cast e₂.symm rfl hC₂
  have hC₂' : ∀ z : Diagram 0 (m + m) →₀ ℂ,
      contractWith (W := fun _ => Boxes) (fun {_} q => boxCap δ q) (s := false) 0 m
          (boxEmb (m + m) z) =
        boxEmb 0 (compose δ z (Finsupp.single (C₂.cast e₂.symm rfl) 1)) := by
    suffices key : ∀ (a : ℕ) (h : a = 0 + 2 * m) (z : Diagram 0 a →₀ ℂ),
        contractWith (W := fun _ => Boxes) (fun {_} q => boxCap δ q) (s := false) 0 m
            (boxEmb a z) =
          boxEmb 0 (compose δ z (Finsupp.single (C₂.cast h.symm rfl) 1)) from key _ e₂
    rintro a rfl z
    exact h₂ z
  have hC₁' : ∀ z : Diagram 0 (m + m + (m + m)) →₀ ℂ,
      contractWith (W := fun _ => Boxes) (fun {_} q => boxCap δ q) (s := false) m m
          (boxEmb (m + m + (m + m)) z) =
        boxEmb (m + m) (compose δ z (Finsupp.single (C₁.cast e₁.symm rfl) 1)) := by
    suffices key : ∀ (a : ℕ) (h : a = m + m + 2 * m) (z : Diagram 0 a →₀ ℂ),
        contractWith (W := fun _ => Boxes) (fun {_} q => boxCap δ q) (s := false) m m
            (boxEmb a z) =
          boxEmb (m + m) (compose δ z (Finsupp.single (C₁.cast h.symm rfl) 1)) from key _ e₁
    rintro a rfl z
    exact h₁ z
  have hCC := IsRel.comp δ (isRel_single_cast e₁.symm rfl hC₁) hcast₂
    (fun X _ t => if t < m then X t else X (t + 2 * m)) (by
      rintro X Y Z ⟨a1, -, a3⟩ - t ht
      split_ifs with g
      · exact (a1 t g).symm
      · exact (a3 t (Nat.not_lt.1 g) ht).symm)
  rw [boxAdj_emb, boxIns_emb δ (Nat.zero_le _), hC₁', hC₂', boxCoeff_emb, compose_assoc,
    compose_assoc, gramForm_apply]
  refine congrArg (fun w => compose δ x w (Diagram.id 0)) ?_
  induction x using Finsupp.induction_linear with
  | zero => simp [conjLin]
  | add x y hx hy =>
    have e : conjLin (x + y) = conjLin x + conjLin y :=
      Finsupp.mapRange_add (hf := star_zero ℂ) star_add x y
    simp only [map_add, LinearMap.add_apply, e, hx, hy]
  | single D r =>
    simp only [conjLin, Finsupp.mapRange_single, mirrorLin_single, insBoxLin_single,
      flipLin_single, Complex.star_def]
    rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply,
      ← Finsupp.smul_single_one D.flip]
    refine congrArg (conj r • ·) ?_
    have hins := isRel_insBox (k := ℂ) 0 (m + m) (Nat.zero_le _) (D.mirrorCast rfl rfl)
    obtain ⟨D', hD', hR'⟩ := hCC
    rw [hD']
    have hCC' : IsRel (Finsupp.single D' (1 : ℂ)) _ := ⟨D', rfl, hR'⟩
    have h := IsRel.comp δ hins hCC'
      (fun X _ t => if t < m + m then X (m + m - 1 - t) else X (t - (m + m))) (by
        rintro X Y Z ⟨-, -, a3⟩ ⟨⟨-, b2, -⟩, -, c2, -⟩ t ht
        have hup : ∀ u, u < m + m → Y (u + (m + m)) = X u := fun u hu =>
          (a3 u (Nat.zero_le u) hu).symm
        split_ifs with g
        · rcases lt_or_ge t m with g' | g'
          · have := c2 t g'
            rw [Nat.zero_add, if_pos g', if_neg (by omega)] at this
            rw [this, ← hup (m + m - 1 - t) (by omega)]
            exact congrArg Y (by omega)
          · have := b2 (t - m) (by omega)
            rw [← hup (m + m - 1 - t) (by omega)]
            exact ((congrArg Y (by omega)).trans this).trans (congrArg Y (by omega))
        · rw [← hup (t - (m + m)) (by omega)]
          exact congrArg Y (by omega))
    refine IsRel.ext h (R' := fun X Z => D.BoxCompat X) ?_ fun X Z => ?_
    · refine (isRel_single D.flip).congr fun X Y => ?_
      have e : ∀ w : Fin 0 ⊕ Fin (m + m),
          Sum.elim (colRestr (m + m) X) (colRestr 0 Y) w.swap =
            Sum.elim (colRestr 0 X) (colRestr (m + m) X) w := by
        rintro (w | w)
        · exact w.elim0
        · rfl
      constructor
      · intro hc w
        have := hc w.swap
        change Sum.elim _ _ (Sum.swap (D.1 (Sum.swap (Sum.swap w)))) = _ at this
        rwa [Sum.swap_swap, e, e] at this
      · intro hc w
        obtain ⟨w, rfl⟩ : ∃ w', Sum.swap w' = w := ⟨w.swap, Sum.swap_swap w⟩
        change Sum.elim _ _ (Sum.swap (D.1 (Sum.swap (Sum.swap w)))) = _
        rw [Sum.swap_swap, e, e]
        exact hc w
    · obtain ⟨Dm, hDm, hRm⟩ := isRel_mirror (k := ℂ) D
      obtain rfl : D.mirrorCast rfl rfl = Dm := Finsupp.single_left_injective one_ne_zero hDm
      simp only [Nat.zero_add, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, true_and]
      unfold Diagram.BoxCompat
      rw [hRm]
      constructor
      · rintro ⟨⟨h2, -⟩, -⟩
        convert h2 using 2
        exact (colRestr_congr fun t ht => by
          dsimp only
          rw [if_pos (by omega)]
          exact congrArg X (by omega))
      · intro hD
        refine ⟨⟨?_, fun t ht => ?_⟩, ⟨fun t ht => ?_, fun u hu => ?_, fun t ht htm => ?_⟩,
          fun u hu => ?_, trivial⟩
        · convert hD using 2
          exact (colRestr_congr fun t ht => by
            dsimp only
            rw [if_pos (by omega)]
            exact congrArg X (by omega))
        · intro _
          rw [if_neg (by omega)]
          exact congrArg X (by omega)
        · rw [if_pos ht]
        · rcases lt_or_ge u m with g | g
          · rw [if_pos (show m + u < m + m by omega), if_neg (by omega)]
            exact congrArg X (by omega)
          · omega
        · rw [if_neg (show ¬ t < m by omega)]
        · rw [if_pos hu, if_pos (show u < m + m by omega), if_neg (by omega), if_neg (by omega)]
          exact congrArg X (by omega)

/-- **The Temperley–Lieb boxes at a loop value at least two form a subfactor calculus.** -/
def subfactorCalculus {δ : ℝ} (hδ : 2 ≤ δ) : SubfactorCalculus (fun _ : Bool => Boxes) where
  toStarCalculus := starCalculus δ
  coeff := boxCoeff
  coeff_unit _ := (boxCoeff_emb _).trans Finsupp.single_eq_same
  eq_coeff_smul := fun hy => eq_boxCoeff_smul hy
  finite _ m := Module.Finite.range (boxEmb m)
  δ_pos := by
    show (0 : ℝ) < δ
    linarith
  spherical := by
    intro x hx
    change x ∈ LinearMap.range (boxEmb 2) at hx
    show boxCoeff (boxCap (δ : ℂ) 0 (boxCap (δ : ℂ) 0 (boxIns (δ : ℂ) 1 x (boxCup (δ : ℂ) 0
      boxUnit)))) = boxCoeff (boxCap (δ : ℂ) 0 x)
    have hw : boxCup (δ : ℂ) 0 boxUnit ∈ LinearMap.range (boxEmb 2) := by
      rw [boxUnit, boxCup_emb _ le_rfl]
      exact boxEmb_mem _
    refine forall_boxEmb
      (boxCoeff ∘ₗ boxCap (δ : ℂ) 0 ∘ₗ boxCap (δ : ℂ) 0 ∘ₗ
        (boxIns (δ : ℂ) 1).flip (boxCup (δ : ℂ) 0 boxUnit))
      (boxCoeff ∘ₗ boxCap (δ : ℂ) 0) (fun E => ?_) hx
    obtain rfl : E = Diagram.cup := Subtype.ext (funext fun w => by
      rcases w with w | w
      · exact w.elim0
      · have hb := E.2.2.1 (Sum.inr w)
        rcases hE : E.1 (Sum.inr w) with v | v
        · exact v.elim0
        · rw [hE] at hb
          have hv : v ≠ w := fun h => hb (h ▸ rfl)
          show Sum.inr v = Sum.inr w.rev
          refine congrArg Sum.inr (Fin.ext ?_)
          rw [Fin.val_rev]
          have := Fin.val_ne_of_ne hv
          omega)
    simp only [LinearMap.comp_apply, LinearMap.flip_apply]
    show boxCoeff (boxCap (δ : ℂ) 0 (boxCap (δ : ℂ) 0 (boxCup (δ : ℂ) 1 _))) = _
    rw [boxCap_boxCup_succ _ hw (by omega)]
    refine congrArg boxCoeff (congrArg (boxCap (δ : ℂ) 0) ?_)
    exact boxIns_unit _ _
  positive := by
    intro n x hx hne
    change x ∈ LinearMap.range (boxEmb (n + n)) at hx
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨r, hr, e⟩ := gramForm_zero_conj_pos hδ x fun h => hne (by rw [h, map_zero])
    exact ⟨r, hr, (boxCoeff_contract_adj (δ : ℂ) x).trans e⟩

end TemperleyLiebB
