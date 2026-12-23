import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.MapSpace
import Canon.Lemmas.StatementNotions.Supercohomology.PointHomotopy
import Canon.Lemmas.StatementNotions.Supercohomology.ProductClass

/-!
# The order of a supercohomology class of the point

The phases of a class without Majorana and fermion layers are added up over a cycle of degree four
in the homotopy quotient of the point by fermion parity.  The sum tells eight times the class whose
Majorana layer is the twist from the zero class, so that this class has order sixteen.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat

namespace StatementNotions

open Supercocycle Supersimplex

/-- The edges of the simplices of a cycle of degree four. -/
def cycleEdges : Fin 4 → Fin 6 → ZMod 2 :=
  ![![0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 1], ![1, 0, 0, 0, 1, 1], ![1, 0, 1, 0, 1, 0]]

/-- The coefficients of the cycle. -/
def cycleSign : Fin 4 → ℤ := ![1, -1, -1, 1]

/-- The simplices of the product of the cycle with an interval. -/
def prismCell (l : Fin 4) (j : Fin 5) (a b : Fin 6) : ZMod 2 :=
  pentachoron (cycleEdges l) (j.predAbove a) (j.predAbove b)

/-- The number of vertices of a tetrahedron at the first end of the interval. -/
def below (j : Fin 5) (a b c d : Fin 6) : ℕ :=
  let s (a : Fin 6) := if a ≤ j.castSucc then 1 else 0
  s a + s b + s c + s d

/-- The exponent of the coboundary of the phases on a simplex of the product. -/
def prismExponent (c : Fin 5 → ZMod 2) (l : Fin 4) (j : Fin 5) : ZMod 2 :=
  let t := twist (prismCell l j)
  let n a b d e := relative c (t a b d) (t a b e) (t a d e) (below j a b d e)
  t 0 1 2 * n 2 3 4 5 + cupOneSelf n 0 1 2 3 4 5

/-- The edges of a face at its first vertex. -/
def faceEdges (l : Fin 4) (j : Fin 5) (i : Fin 6) : Fin 6 → ZMod 2 :=
  let t := twist (prismCell l j) (i.succAbove 0)
  let a := i.succAbove 1
  let b := i.succAbove 2
  let c := i.succAbove 3
  let d := i.succAbove 4
  ![t a b, t a c, t a d, t b c, t b d, t c d]

/-- A string of elements of `ℤ/2` as the digits of a number. -/
def digits (w : Fin 6 → ZMod 2) : ℕ := Nat.ofDigits 2 (List.ofFn fun i => (w i).val)

/-- The sum of the phases over the boundary of the product of the cycle with an interval. -/
theorem sum_phases {M : Type} [AddCommGroup M] (P : ℕ → (Fin 6 → ZMod 2) → M) :
    ∑ l, cycleSign l • ∑ j : Fin 5, (-1 : ℤ) ^ (j : ℕ) • ∑ i : Fin 6, (-1 : ℤ) ^ (i : ℕ) •
      P (remaining (j + 1) i) (faceEdges l j i) =
      ∑ l, cycleSign l • P 0 (cycleEdges l) - ∑ l, cycleSign l • P 5 (cycleEdges l) := by
  have hd : ∀ w : Fin 6 → ZMod 2,
      (fun i : Fin 6 => ((digits w / 2 ^ (i : ℕ) : ℕ) : ZMod 2)) = w := by
    decide +kernel
  have h := sum_smul_eq_zero (κ := (Fin 4 × Fin 5 × Fin 6) ⊕ (Fin 4 × Fin 2))
    (Sum.elim (fun k => cycleSign k.1 * ((-1) ^ (k.2.1 : ℕ) * (-1) ^ (k.2.2 : ℕ)))
      fun k => cycleSign k.1 * (-1) ^ (k.2 + 1 : ℕ))
    (Sum.elim (fun k => (remaining (k.2.1 + 1) k.2.2, digits (faceEdges k.1 k.2.1 k.2.2)))
      fun k => (5 * k.2, digits (cycleEdges k.1)))
    (fun k => P k.1 fun i => ((k.2 / 2 ^ (i : ℕ) : ℕ) : ZMod 2)) (by decide +kernel)
  have h2 (l : Fin 4) : ∑ e : Fin 2, (cycleSign l * (-1) ^ (e + 1 : ℕ)) • P (5 * e) (cycleEdges l) =
      -(cycleSign l • P 0 (cycleEdges l) - cycleSign l • P 5 (cycleEdges l)) := by
    rw [Fin.sum_univ_two, neg_sub, sub_eq_neg_add, ← neg_smul]
    simp
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, hd, h2,
    Finset.sum_neg_distrib, Finset.sum_sub_distrib, add_neg_eq_zero] at h
  simpa only [Finset.smul_sum, smul_smul] using h

theorem sum_prismExponent : ∀ c : Fin 5 → ZMod 2,
    ∑ l, cycleSign l • ∑ j : Fin 5, (-1 : ℤ) ^ (j : ℕ) • prismExponent c l j = 0 := by
  decide +kernel

namespace Supersimplex

open Supercocycle

variable {ι : Type}

theorem root_pow (k : ZMod 8) (n : ℕ) : root k ^ n = root (n * k) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, root_zero]
  | succ n ih => rw [pow_succ, ih, ← root_add, Nat.cast_succ, add_one_mul]

/-- Twice a cocycle without Majorana layer. -/
theorem sum_self {x : Supersimplex ι} (h : x.majorana = 0) :
    (sum x x).majorana = 0 ∧ (sum x x).fermion = 0 ∧ ∀ a b c d e,
      (sum x x).phase a b c d e ^ 2 = x.phase a b c d e ^ 4 ∧
      (x.fermion = 0 → (sum x x).phase a b c d e = x.phase a b c d e ^ 2) := by
  have h0 (t : ι → ι → ι → ZMod 2) (β γ : ι → ι → ι → ι → ZMod 2) (a b c d e : ι) :
      stackRoot t 0 0 β γ a b c d e = 2 * (2 * lift (cross 0 β γ a b c d e)) := by
    have h : fermionCoboundary t 0 = 0 := by
      funext a b c d e
      simp [fermionCoboundary]
    simp [stackRoot, stackExponent, stackSign, h, cupOne, cross]
  have h1 (z : ZMod 8) : root (2 * (2 * z)) ^ 2 = 1 := by
    rw [root_pow, ← root_zero]
    congr 1
    revert z
    decide
  rw [sum_eq_stack x x rfl]
  refine ⟨?_, ?_, fun a b c d e => ⟨?_, fun h' => ?_⟩⟩
  · funext a b c
    exact CharTwo.add_self_eq_zero _
  · funext a b c d
    simp [stack, h, cupOne, CharTwo.add_self_eq_zero]
  · change (_ * _ * root (stackRoot _ x.majorana x.majorana _ _ _ _ _ _ _)) ^ 2 = _
    rw [h, h0, mul_pow, h1, mul_one, ← sq, ← pow_mul]
  · change _ * _ * root (stackRoot _ x.majorana x.majorana x.fermion x.fermion _ _ _ _ _) = _
    rw [h, h', h0]
    simp [cross, lift, root_zero, sq]

end Supersimplex

theorem universalParity_cell {X : Superspace.{0}} (x : X.X _⦋0⦌) {n : ℕ}
    (v : Fin (n + 1) → Fin (n + 1) → ZMod 2) (i j : Fin (n + 1)) :
    universalParity (cell x v).1 i j = v i i + v i j := by
  have h (a b c : ZMod 2) : a - c + (b - c) = a + b := by
    revert a b c
    decide
  exact h _ _ _

variable {X : Superspace.{0}} [SSet.KanComplex supercohomologySpace.X]

variable {u : (Superspace.mapSpace X supercohomologySpace) _⦋1⦌} (x : X.X _⦋0⦌)

variable (u) in
/-- The phase of a homotopy over a simplex of dimension four. -/
def phaseOver (k : ℕ) (w : Fin 6 → ZMod 2) : Additive ℂˣ :=
  .ofMul ((over u x k (pentachoron w)).phase 0 1 2 3 4)

/-- The coboundary of the phases of a homotopy between maps with zero Majorana and fermion layers
on a simplex of the product. -/
theorem phase_relation (hX : ∀ n, Subsingleton (X.X _⦋n⦌))
    (hT : ∀ {n} k (v : Fin (n + 1) → Fin (n + 1) → ZMod 2), (∀ i, v i i = 0) →
      twist (over u x k v).parity = twist v)
    (hM : ∀ (k : Fin 4) a, (over u x k (triangle a)).majorana 0 1 2 = 0) {c : Fin 5 → ZMod 2}
    (hN : ∀ (k : Fin 5) a b d,
      (over u x k (tetrahedron a b d)).fermion 0 1 2 3 = relative c a b d k)
    (l : Fin 4) (j : Fin 5) :
    ∑ i : Fin 6, (-1 : ℤ) ^ (i : ℕ) • phaseOver u x (remaining (j + 1) i) (faceEdges l j i) =
      .ofMul ((-1) ^ (prismExponent c l j).val) := by
  have hv : ∀ l j i, prismCell l j i i = 0 := by decide
  have hv' : ∀ l j i k, prismCell l j i k = prismCell l j k i := by decide +kernel
  let y := over u x (j + 1) (prismCell l j)
  have hP (i : Fin 6) := phase_over u x hX (hv l j) (hv' l j) (SimplexCategory.δ i) (k := j + 1)
    (l := remaining (j + 1) i) (by clear y; revert i j; decide)
  have hQ (a b d : Fin 6) (h : Monotone ![a, b, d]) : y.majorana a b d = 0 := by
    have e : ∀ f : Fin 3 → Fin 2, Monotone f →
        ∃ l : Fin 4, ∀ i, f i = (step 2 l).toOrderHom i := by decide
    let φ : ⦋2⦌ ⟶ ⦋5⦌ := SimplexCategory.mkHom ⟨![a, b, d], h⟩
    obtain ⟨m, hm⟩ := e _ (φ ≫ step 5 (j + 1)).toOrderHom.monotone
    exact (majorana_over u x hX (hv l j) (hv' l j) φ hm).trans (hM m _)
  have hR (a b d e : Fin 6) (h : Monotone ![a, b, d, e]) (hl : ∀ (j : Fin 5) i,
      ((SimplexCategory.mkHom ⟨![a, b, d, e], h⟩ : ⦋3⦌ ⟶ ⦋5⦌) ≫ step 5 (j + 1)).toOrderHom i =
        (step 3 (below j a b d e)).toOrderHom i) :
      y.fermion a b d e = relative c (twist (prismCell l j) a b d) (twist (prismCell l j) a b e)
        (twist (prismCell l j) a d e) (below j a b d e) :=
    (fermion_over u x hX (hv l j) (hv' l j) _ (hl j)).trans
      (hN ⟨_, by beta_reduce; split_ifs <;> decide⟩ _ _ _)
  have h0 : phaseCoboundary (twist y.parity) y.fermion
      (fermionCoboundary (twist y.parity) y.majorana) 0 1 2 3 4 5 =
      (-1) ^ (prismExponent c l j).val := by
    have q (a b d e f : Fin 6) (h : y.majorana d e f = 0) :
        fermionCoboundary (twist y.parity) y.majorana a b d e f = 0 :=
      (congrArg _ h).trans (mul_zero _)
    simp only [phaseCoboundary, cupTwo, cupOneSelf, q _ _ _ _ _ (hQ 3 4 5 (by decide)),
      q _ _ _ _ _ (hQ 2 4 5 (by decide)), q _ _ _ _ _ (hQ 2 3 5 (by decide)),
      q _ _ _ _ _ (hQ 2 3 4 (by decide)), hR 2 3 4 5 (by decide) (by decide),
      hR 0 3 4 5 (by decide) (by decide), hR 0 1 2 3 (by decide) (by decide),
      hR 0 1 4 5 (by decide) (by decide), hR 1 2 3 4 (by decide) (by decide),
      hR 0 1 2 5 (by decide) (by decide), mul_zero, add_zero, ZMod.val_zero, pow_zero, mul_one,
      div_one]
    rw [hT _ _ (hv l j)]
    rfl
  have hP' (i : Fin 6) : phaseOver u x (remaining (j + 1) i) (faceEdges l j i) = .ofMul
      (y.phase (i.succAbove 0) (i.succAbove 1) (i.succAbove 2) (i.succAbove 3) (i.succAbove 4)) :=
    congrArg Additive.ofMul (hP i).symm
  rw [← h0, ← y.coboundary_phase, Fin.sum_univ_six]
  simp only [hP']
  change (1 : ℤ) • Additive.ofMul (y.phase 1 2 3 4 5) + (-1 : ℤ) • .ofMul (y.phase 0 2 3 4 5) +
    (1 : ℤ) • .ofMul (y.phase 0 1 3 4 5) + (-1 : ℤ) • .ofMul (y.phase 0 1 2 4 5) +
    (1 : ℤ) • .ofMul (y.phase 0 1 2 3 5) + (-1 : ℤ) • .ofMul (y.phase 0 1 2 3 4) = _
  simp only [ofMul_mul, ofMul_div, one_smul, neg_smul]
  abel

/-- The phases on the cycle of homotopic maps with zero Majorana and fermion layers agree. -/
theorem cycle_eq (hX : ∀ n, Subsingleton (X.X _⦋n⦌))
    (hT : ∀ {n} k (v : Fin (n + 1) → Fin (n + 1) → ZMod 2), (∀ i, v i i = 0) →
      twist (over u x k v).parity = twist v)
    (hM0 : ∀ a, (over u x 0 (triangle a)).majorana 0 1 2 = 0)
    (hM3 : ∀ a, (over u x 3 (triangle a)).majorana 0 1 2 = 0)
    (hN0 : ∀ a b c, (over u x 0 (tetrahedron a b c)).fermion 0 1 2 3 = 0)
    (hN4 : ∀ a b c, (over u x 4 (tetrahedron a b c)).fermion 0 1 2 3 = 0) :
    ∑ l, cycleSign l • phaseOver u x 5 (cycleEdges l) =
      ∑ l, cycleSign l • phaseOver u x 0 (cycleEdges l) := by
  have hM := majorana_over_eq_zero x hX hM0 hM3
  obtain ⟨c, hN⟩ := exists_relative x hX hM hN0 hN4
  have h := sum_phases (phaseOver u x)
  simp only [phase_relation x hX hT hM hN] at h
  let ρ : ZMod 2 →+ Additive ℂˣ := AddMonoidHom.mk' (fun z => .ofMul ((-1) ^ z.val)) fun a b => by
    rw [← ofMul_mul, ← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ (neg_one_sq (R := ℂˣ))]
  have h1 := congrArg ρ (sum_prismExponent c)
  simp only [map_sum, map_zsmul, map_zero] at h1
  exact (sub_eq_zero.1 (h.symm.trans h1)).symm

variable {f g : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌}

theorem over_source (h : (Superspace.mapSpace X supercohomologySpace).δ 1 u = f) {n : ℕ}
    (v : Fin (n + 1) → Fin (n + 1) → ZMod 2) : over u x (n + 1) v = value f (cell x v) := by
  subst h
  exact congrArg (fun b => u.1.app (op ⦋n⦌) b (cell x v)) (congrArg Quiver.Hom.op
    (hom_eq (g := ⦋n⦌.const ⦋0⦌ 0 ≫ SimplexCategory.δ 1) fun i => if_pos i.is_lt))

theorem over_target (h : (Superspace.mapSpace X supercohomologySpace).δ 0 u = g) {n : ℕ}
    (v : Fin (n + 1) → Fin (n + 1) → ZMod 2) : over u x 0 v = value g (cell x v) := by
  subst h
  exact congrArg (fun b => u.1.app (op ⦋n⦌) b (cell x v)) (congrArg Quiver.Hom.op
    (hom_eq (g := ⦋n⦌.const ⦋0⦌ 0 ≫ SimplexCategory.δ 0) fun i =>
      (if_neg (Nat.not_lt_zero i) : (if (i : ℕ) < 0 then (0 : Fin 2) else 1) = 1)))

theorem matched_eq (hf : ∀ {n : SimplexCategoryᵒᵖ} p,
      (value (c := n) f p).parity = universalParity p.1) :
    matched (zeroMap X) f = f := map_ext fun p => by
  refine Eq.trans ?_ (withParity_parity (value f p))
  rw [hf]
  rfl

/-- The phases on the cycle of two maps without Majorana and fermion layers agree if the maps have
the same class. -/
theorem cycle_eq_of_mk_eq (hX : ∀ n, Subsingleton (X.X _⦋n⦌))
    (hf : ∀ {n : SimplexCategoryᵒᵖ} p, (value (c := n) f p).parity = universalParity p.1 ∧
      (value f p).majorana = 0 ∧ (value f p).fermion = 0)
    (hg : ∀ {n : SimplexCategoryᵒᵖ} p, (value (c := n) g p).parity = universalParity p.1 ∧
      (value g p).majorana = 0 ∧ (value g p).fermion = 0)
    (h : SSet.π₀.mk f = SSet.π₀.mk g) :
    ∑ l, cycleSign l • Additive.ofMul
        ((value f (cell x (pentachoron (cycleEdges l)))).phase 0 1 2 3 4) =
      ∑ l, cycleSign l • Additive.ofMul
        ((value g (cell x (pentachoron (cycleEdges l)))).phase 0 1 2 3 4) := by
  have := FurtherProofs.kanComplex_mapSpace X (Y := supercohomologySpace)
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  let u := matched (SSet.Edge.id (zeroMap X)).edge e.edge
  have hs : (Superspace.mapSpace X supercohomologySpace).δ 1 u = f :=
    (congrArg₂ matched (SSet.Edge.id (zeroMap X)).src_eq e.src_eq).trans
      (matched_eq fun p => (hf p).1)
  have ht : (Superspace.mapSpace X supercohomologySpace).δ 0 u = g :=
    (congrArg₂ matched (SSet.Edge.id (zeroMap X)).tgt_eq e.tgt_eq).trans
      (matched_eq fun p => (hg p).1)
  have hT {n : ℕ} (k) (v : Fin (n + 1) → Fin (n + 1) → ZMod 2) (hv : ∀ i, v i i = 0) :
      twist (over u x k v).parity = twist v := by
    have h : (over u x k v).parity = v := by
      refine (parity_withParity _ _).trans ?_
      funext i j
      exact (universalParity_cell x v i j).trans (by rw [hv, zero_add])
    rw [h]
  have h2 := cycle_eq x hX (u := u) hT
    (fun a => by rw [over_target x ht, (hg _).2.1]; rfl)
    (fun a => by rw [over_source x hs (n := 2), (hf _).2.1]; rfl)
    (fun a b c => by rw [over_target x ht, (hg _).2.2]; rfl)
    (fun a b c => by rw [over_source x hs (n := 3), (hf _).2.2]; rfl)
  simp only [phaseOver, over_source x hs, over_target x ht] at h2
  exact h2

/-- Twice a map. -/
noncomputable def double (f : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌) :
    (Superspace.mapSpace X supercohomologySpace) _⦋0⦌ :=
  mapSum f f

variable {n : SimplexCategoryᵒᵖ}
  (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj n)

/-- Eight times the class whose Majorana layer is the twist consists of signs. -/
theorem double_twistMap_three : (value (double (double (double (twistMap X)))) p).parity =
      universalParity p.1 ∧
    (value (double (double (double (twistMap X)))) p).majorana = 0 ∧
    (value (double (double (double (twistMap X)))) p).fermion = 0 ∧
    ∀ a b c d e, (value (double (double (double (twistMap X)))) p).phase a b c d e =
      root (4 * stackRoot (twist (universalParity p.1)) (twist (universalParity p.1))
        (twist (universalParity p.1)) 0 0 a b c d e) := by
  let x := ofTwist (universalParity p.1)
  have h1 : (sum x x).majorana = 0 := funext fun a => funext fun b => funext fun c =>
    CharTwo.add_self_eq_zero _
  have h2 (a b c d e) : (sum x x).phase a b c d e = root (stackRoot (twist (universalParity p.1))
      (twist (universalParity p.1)) (twist (universalParity p.1)) 0 0 a b c d e) := by
    rw [sum_eq_stack x x rfl]
    exact (congrArg (· * _) (one_mul 1)).trans (one_mul _)
  obtain ⟨h3, h4, h5⟩ := sum_self h1
  obtain ⟨h6, h7, h8⟩ := sum_self h3
  refine ⟨rfl, h6, h7, fun a b c d e => ((h8 a b c d e).2 h4).trans ((h5 a b c d e).1.trans ?_)⟩
  rw [h2, root_pow]
  rfl

/-- Sixteen times the class whose Majorana layer is the twist is zero. -/
theorem double_twistMap_four : double (double (double (double (twistMap X)))) = zeroMap X := by
  refine map_ext fun p => ?_
  obtain ⟨-, h1, h2, h3⟩ := double_twistMap_three p
  obtain ⟨h4, h5, h6⟩ := sum_self h1
  refine Supersimplex.ext rfl h4 h5 ?_
  funext a b c d e
  refine ((h6 a b c d e).2 h2).trans ?_
  rw [h3, root_pow]
  have h (z : ZMod 8) : (2 : ℕ) * (4 * z) = 0 := by
    revert z
    decide
  rw [h, root_zero]
  rfl

/-- Eight times the class of a point whose Majorana layer is the twist is not zero. -/
theorem mk_double_twistMap_three (hX : ∀ n, Subsingleton (X.X _⦋n⦌)) (x : X.X _⦋0⦌) :
    SSet.π₀.mk (double (double (double (twistMap X)))) ≠ SSet.π₀.mk (zeroMap X) := fun h => by
  have h1 := cycle_eq_of_mk_eq x hX (fun p => ⟨(double_twistMap_three p).1,
    (double_twistMap_three p).2.1, (double_twistMap_three p).2.2.1⟩) (fun p => ⟨rfl, rfl, rfl⟩) h
  let ρ : ZMod 8 →+ Additive ℂˣ := AddMonoidHom.mk' (fun k => .ofMul (root k)) fun j k =>
    congrArg Additive.ofMul (root_add j k)
  have h2 (l : Fin 4) : Additive.ofMul ((value (double (double (double (twistMap X))))
      (cell x (pentachoron (cycleEdges l)))).phase 0 1 2 3 4) =
      ρ (4 * stackRoot (twist (pentachoron (cycleEdges l))) (twist (pentachoron (cycleEdges l)))
        (twist (pentachoron (cycleEdges l))) 0 0 0 1 2 3 4) := by
    have hv : ∀ l i, pentachoron (cycleEdges l) i i = 0 := by decide
    have h : universalParity (cell x (pentachoron (cycleEdges l))).1 =
        pentachoron (cycleEdges l) := by
      funext i j
      exact (universalParity_cell x _ i j).trans (by rw [hv, zero_add])
    exact congrArg Additive.ofMul (((double_twistMap_three _).2.2.2 0 1 2 3 4).trans (by rw [h]))
  have h3 : ∑ l, cycleSign l • (4 * stackRoot (twist (pentachoron (cycleEdges l)))
      (twist (pentachoron (cycleEdges l))) (twist (pentachoron (cycleEdges l))) 0 0 0 1 2 3 4) =
      (4 : ZMod 8) := by
    decide +kernel
  simp only [h2, ← map_zsmul, ← map_sum, h3] at h1
  have h4 : root 4 = 1 := h1.trans (Finset.sum_eq_zero fun l _ => smul_zero _)
  have h5 : (-1 : ℂˣ) = 1 := (pow_one _).symm.trans ((neg_one_pow_val 1).trans h4)
  exact absurd (congrArg Units.val h5) (by norm_num)

end StatementNotions
