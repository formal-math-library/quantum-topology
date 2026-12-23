/-
The Temperley–Lieb planar algebra at a loop value at least two is a subfactor planar algebra.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.CalculusSubfactor
import Canon.Lemmas.PlanarAlgebra.TemperleyLiebCalculus
import Canon.PlanarAlgebra.Shaded.Dual
import Canon.PlanarAlgebra.Shaded.TemperleyLieb

/-!
# The Temperley–Lieb planar algebra in the calculus of boxes

Evaluating a tangle slice by slice is evaluating it in the calculus of cups, caps and insertions
of Temperley–Lieb boxes.  For a loop value at least two this makes the Temperley–Lieb planar
algebra, and likewise its dual, a subfactor planar algebra.

## Main results

* `ShadedPlanar.boxEmb_stackWord`: the two evaluations agree.
* `ShadedPlanar.isSubfactor_temperleyLieb`, `ShadedPlanar.isSubfactor_dual_temperleyLieb`: the
  planar algebra and its dual are subfactor planar algebras.
-/

noncomputable section

namespace ShadedPlanar

open TemperleyLiebB PlanarEmbedding
open scoped ComplexConjugate

variable {ι : Type} {X : ι → Colour} {s : Bool}

/-- Single boxes are reflected as the involution reflects them. -/
theorem boxEmb_star (δ : ℝ) {m : Colour} (v : TemperleyLiebSpace m) :
    boxEmb (2 * m.2) ((temperleyLieb δ).star v) = boxAdj (boxEmb (2 * m.2) v) := by
  rw [boxAdj_emb]
  refine congrArg _ ?_
  show Finsupp.mapRange conj (map_zero _) (mirrorLin rfl rfl v) = _
  induction v using Finsupp.induction_linear with
  | zero => simp [conjLin]
  | add x y hx hy =>
    have e : conjLin (x + y) = conjLin x + conjLin y :=
      Finsupp.mapRange_add (hf := star_zero ℂ) star_add x y
    rw [map_add, Finsupp.mapRange_add (map_add _), hx, hy, e, map_add]
  | single D r => simp [conjLin, mirrorLin_single, Finsupp.mapRange_single]

/-- A box between through strands on its two sides is an insertion. -/
theorem cast_tensorLin_eq_insBoxLin {p m j n : ℕ} (hp : p ≤ m) (e₁ : p + 0 + (m - p - 0) = m)
    (e₂ : p + j + (m - p - 0) = n) (hn : m + j = n) (E : Diagram 0 j →₀ ℂ) :
    Finsupp.mapDomain (Diagram.cast e₁ e₂)
        (tensorLin (tensorLin (Finsupp.single (Diagram.id p) 1) E)
          (Finsupp.single (Diagram.id (m - p - 0)) 1)) =
      castLin rfl hn (insBoxLin p m hp E) := by
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, Finsupp.mapDomain_add, hx, hy]
  | single D r =>
    rw [tensorLin_single_single, tensorLin_single_single, Finsupp.mapDomain_single,
      insBoxLin_single, castLin_single, one_mul, mul_one, ← Finsupp.smul_single_one,
      ← Finsupp.smul_single_one (D.insBox p m hp |>.cast rfl hn)]
    refine congrArg (r • ·) ?_
    have h := ((isRel_id (k := ℂ) p).tensor (isRel_box D)).tensor (isRel_id (m - p - 0))
    rw [tensorLin_single_single, mul_one, tensorLin_single_single, mul_one] at h
    refine (isRel_single_cast e₁ e₂ h).ext
      (isRel_single_cast rfl hn (isRel_insBox p m hp D)) fun X Y => ?_
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, fun t ht htm => ?_⟩
      have := h3 (t - p) (by omega)
      dsimp only at this
      rwa [show p + 0 + (t - p) = t by omega, show p + j + (t - p) = t + j by omega] at this
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, fun t ht => ?_⟩
      dsimp only
      rw [h3 (p + 0 + t) (by omega) (by omega)]
      exact congrArg Y (by omega)

/-- A cap between through strands on its two sides is a cap at its place. -/
theorem cast_tensorLin_eq_capAt {p m : ℕ} (hp : p ≤ m) (e₁ : p + 2 + (m + 2 - p - 2) = m + 2)
    (e₂ : p + 0 + (m + 2 - p - 2) = m) :
    Finsupp.mapDomain (Diagram.cast e₁ e₂)
        (tensorLin (tensorLin (Finsupp.single (Diagram.id p) (1 : ℂ))
          (Finsupp.single Diagram.arcDown 1))
          (Finsupp.single (Diagram.id (m + 2 - p - 2)) 1)) =
      Finsupp.single (Diagram.capAt p hp) 1 := by
  have hd : Diagram.arcDown = Diagram.capAt 0 (le_refl 0) := Subtype.ext (by decide)
  rw [hd]
  have h := ((isRel_id (k := ℂ) p).tensor (isRel_capAt 0 0 le_rfl)).tensor
    (isRel_id (m + 2 - p - 2))
  rw [tensorLin_single_single, mul_one, tensorLin_single_single, mul_one] at h ⊢
  rw [Finsupp.mapDomain_single]
  refine (isRel_single_cast e₁ e₂ h).ext (isRel_capAt p m hp) fun X Y => ?_
  constructor
  · rintro ⟨⟨h1, h2, -, -⟩, h3⟩
    refine ⟨h2, h1, fun t ht htm => ?_⟩
    have := h3 (t - p) (by omega)
    dsimp only at this
    rwa [show p + 2 + (t - p) = t + 2 by omega, show p + 0 + (t - p) = t by omega] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h2, h1, fun t ht => absurd ht (Nat.not_lt_zero t),
      fun t _ ht => absurd ht (Nat.not_lt_zero t)⟩, fun t ht => ?_⟩
    dsimp only
    rw [show p + 2 + t = p + 0 + t + 2 by omega]
    exact h3 _ (by omega) (by omega)

/-- One layer is one slice of the calculus. -/
theorem boxEmb_compose_layer (δ : ℝ) (x : ∀ i, TemperleyLiebSpace (X i)) {a : ℕ} (g : Slice ι)
    (h : g.Fits X s a) (v : Diagram 0 a →₀ ℂ) :
    boxEmb (a - g.inp + g.out X) (compose (δ : ℂ) v (g.layer x h)) =
      (starCalculus δ).stepOp (c := fun i => (X i).1) (s := s)
        (fun i => boxEmb (2 * (X i).2) (x i)) g (boxEmb a v) := by
  have hcastrfl : ∀ {u w : ℕ} (z : Diagram u w →₀ ℂ), castLin rfl rfl z = z := fun z =>
    Finsupp.mapDomain_id
  cases g with
  | min p =>
    show boxEmb (a + 2) (compose (δ : ℂ) v _) = boxIns (δ : ℂ) p _ (boxEmb a v)
    rw [boxIns_emb _ h]
    refine congrArg (fun w => boxEmb (a + 2) (compose (δ : ℂ) v w)) ?_
    exact (cast_tensorLin_eq_insBoxLin h _ _ rfl _).trans (hcastrfl _)
  | disc p i =>
    show boxEmb (a + 2 * (X i).2) (compose (δ : ℂ) v _) =
      boxIns (δ : ℂ) p (boxEmb _ (x i)) (boxEmb a v)
    rw [boxIns_emb _ h.1]
    refine congrArg (fun w => boxEmb (a + 2 * (X i).2) (compose (δ : ℂ) v w)) ?_
    exact (cast_tensorLin_eq_insBoxLin h.1 _ _ rfl _).trans (hcastrfl _)
  | max p =>
    change p + 2 ≤ a at h
    obtain ⟨m, rfl⟩ : ∃ m, a = m + 2 := ⟨a - 2, by omega⟩
    show boxEmb m (compose (δ : ℂ) v _) = boxCap (δ : ℂ) p (boxEmb (m + 2) v)
    rw [boxCap_emb _ (show p ≤ m by omega)]
    refine congrArg (fun w => boxEmb m (compose (δ : ℂ) v w)) ?_
    exact cast_tensorLin_eq_capAt (show p ≤ m by omega) _ _

/-- Stacking layers is evaluating in the calculus of boxes. -/
theorem boxEmb_stackWord (δ : ℝ) (x : ∀ i, TemperleyLiebSpace (X i)) {a b : ℕ}
    (w : List (Slice ι)) (h : Valid X s a w b) (v : Diagram 0 a →₀ ℂ) :
    boxEmb b (stackWord δ x a w b h v) =
      (starCalculus δ).eval (c := fun i => (X i).1) (s := s)
        (fun i => boxEmb (2 * (X i).2) (x i)) w (boxEmb a v) := by
  induction w generalizing a with
  | nil => cases h; rfl
  | cons g w ih =>
    show boxEmb b (stackWord δ x _ w b h.2 _) = _
    rw [ih h.2, boxEmb_compose_layer δ x g h.1, SliceCalculus.eval_cons]

/-- The evaluation in the calculus of boxes does not look at shadings. -/
theorem eval_shading (δ : ℝ) (c c' : ι → Bool) (s s' : Bool) (y : ι → Boxes) (w : List (Slice ι))
    (v : Boxes) :
    (starCalculus δ).eval (c := c) (s := s) y w v =
      (starCalculus δ).eval (c := c') (s := s') y w v := by
  induction w generalizing v with
  | nil => rfl
  | cons g w ih =>
    rw [SliceCalculus.eval_cons, SliceCalculus.eval_cons]
    cases g <;> exact ih _

/-- For a loop value at least two the Temperley–Lieb planar algebra is a subfactor planar
algebra. -/
theorem isSubfactor_temperleyLieb {δ : ℝ} (hδ : 2 ≤ δ) : IsSubfactor (temperleyLieb δ) δ :=
  (TemperleyLiebB.subfactorCalculus hδ).isSubfactor (temperleyLieb δ)
    (fun c => boxEmb (2 * c.2)) (fun _ => boxEmb_injective _) (fun _ => boxEmb_mem)
    (fun {_ _ _} T z => boxEmb_stackWord δ z T.word T.valid _) fun _ => boxEmb_star δ

/-- For a loop value at least two the dual of the Temperley–Lieb planar algebra is a subfactor
planar algebra. -/
theorem isSubfactor_dual_temperleyLieb {δ : ℝ} (hδ : 2 ≤ δ) :
    IsSubfactor (temperleyLieb δ).dual δ :=
  (TemperleyLiebB.subfactorCalculus hδ).isSubfactor (temperleyLieb δ).dual
    (fun c => boxEmb (2 * c.flip.2)) (fun _ => boxEmb_injective _) (fun _ => boxEmb_mem)
    (fun {_ _ _} T z => (boxEmb_stackWord δ z T.word T.flipShading.valid _).trans
      (eval_shading δ _ _ _ _ _ _ _))
    fun _ => boxEmb_star δ

/-- Nested caps in the calculus of boxes do not look at shadings. -/
theorem contract_shading (δ : ℝ) (s t : Bool) (c b : ℕ) (y : Boxes) :
    (starCalculus δ).contract (s := s) c b y = (starCalculus δ).contract (s := t) c b y := by
  induction b generalizing c with
  | zero => rfl
  | succ b ih =>
    rw [SliceCalculus.contract_succ, SliceCalculus.contract_succ, ih]
    rfl

/-- For a loop value at least two the trace form is positive on the spaces of both shadings. -/
theorem rightTrace_star_mul_self_pos {δ : ℝ} (hδ : 2 ≤ δ) (s : Bool) (n : ℕ)
    (x : TemperleyLiebSpace (s, n)) (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      (temperleyLieb δ).rightTrace ((temperleyLieb δ).mul ((temperleyLieb δ).star x) x) =
        (r : ℂ) := by
  have hx' : boxEmb (2 * n) x ∈ (starCalculus δ).gr false (n + n) := by
    show _ ∈ LinearMap.range (boxEmb (n + n))
    rw [← two_mul]
    exact boxEmb_mem _
  obtain ⟨r, hr, e⟩ := (TemperleyLiebB.subfactorCalculus hδ).positive (n := n)
    (x := boxEmb (2 * n) x) hx' fun h => hx (boxEmb_injective _ (h.trans (map_zero _).symm))
  refine ⟨r, hr, ((TemperleyLiebB.subfactorCalculus hδ).rightTrace_star_mul_self (temperleyLieb δ)
    (fun c => boxEmb (2 * c.2)) (fun _ => boxEmb_injective _) (fun _ => boxEmb_mem)
    (fun {_ _ _} T z => boxEmb_stackWord δ z T.word T.valid _) (fun _ => boxEmb_star δ) x).trans
    (Eq.trans ?_ e)⟩
  show boxCoeff ((starCalculus δ).contract (s := s) 0 n ((starCalculus δ).contract (s := s) n n
      ((starCalculus δ).ins (s := s) (t := s) 0 (boxAdj (boxEmb (2 * n) x))
        (boxEmb (2 * n) x)))) =
    boxCoeff ((starCalculus δ).contract (s := false) 0 n
      ((starCalculus δ).contract (s := false) n n
        ((starCalculus δ).ins (s := false) (t := false) 0 (boxAdj (boxEmb (2 * n) x))
          (boxEmb (2 * n) x))))
  rw [contract_shading δ s false, contract_shading δ s false]
  rfl

end ShadedPlanar

end
