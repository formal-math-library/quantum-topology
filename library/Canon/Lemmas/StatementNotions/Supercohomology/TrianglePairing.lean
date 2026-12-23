import Canon.Lemmas.StatementNotions.Supercohomology.TriangleTwist

/-!
# Phases on products of triangles are signs

The phases of an operation on products of two triangles are bilinear in the Majorana layers on the
two triangles.  So they are trivial, or the sign of the product of these layers.

## Main results

* `StatementNotions.PairOperation.exists_onTriangles_eq`: the phases on products of triangles.
-/

namespace StatementNotions.PairOperation

open Supercocycle Supersimplex OverEdges FurtherProofs.EmergentFermions

variable {ι κ : Type} {D : PairOperation}

/-- The value on two triangles without a trivialisation of the twist. -/
noncomputable def pairing (D : PairOperation) (x y : Supersimplex (Fin 3)) : Additive ℂˣ :=
  D.onTriangles (pullback ![0, 1, 2, 2, 2] x) (pullback ![0, 0, 0, 1, 2] y) 0 1 2 3 4

theorem onTriangles_eq_pairing {x y : Supersimplex ι} (hx : x.parity = 0) (a b c d e : ι) :
    D.onTriangles x y a b c d e = D.pairing (pullback ![a, b, c] x) (pullback ![c, d, e] y) := by
  refine (onTriangles_pullback ![a, b, c, d, e] x y 0 1 2 3 4).symm.trans ?_
  refine onTriangles_eq_of_pullback ?_ ?_ ?_
  · funext i j
    change x.parity _ _ = x.parity _ _
    rw [hx]
    rfl
  · exact congrArg (fun v => pullback v x) (funext fun i => by fin_cases i <;> rfl)
  · exact congrArg (fun v => pullback v y) (funext fun i => by fin_cases i <;> rfl)

/-- A reduced triangle without a trivialisation of the twist is trivial on its edges. -/
theorem isPointed_of_isReduced {x : Supersimplex (Fin 3)} (hx : x.IsReduced) (h : x.parity = 0) :
    x.IsPointed := by
  rintro m v ⟨j, hj⟩
  have h1 : ∀ j : Fin 3, ∃ a b, ∀ i, i ≠ j → i = a ∨ i = b := by decide
  obtain ⟨a, b, hab⟩ := h1 j
  rw [hx.pullback_eq ⟨a, b, fun i => hab _ (hj i)⟩, h]
  rfl

/-- A simplex of dimension three is reduced if its faces are trivial on their edges. -/
theorem isReduced_of_isPointed {z : Supersimplex (Fin 4)}
    (hz : ∀ j : Fin 4, Supersimplex.IsPointed (pullback j.succAbove z)) :
    z.IsReduced ∧ z.parity = 0 := by
  have h (v : Fin 2 → Fin 4) : pullback v z = zero (Fin 2) := by
    obtain ⟨j, w, rfl, hw⟩ := exists_isPointed (by omega : 2 + 1 < 3 + 1) v
    exact hz j w hw
  have h0 : z.parity = 0 := funext fun a => funext fun b =>
    congrArg (fun x => x.parity 0 1) (h ![a, b])
  refine ⟨fun v => (h v).trans ?_, h0⟩
  rw [h0]
  rfl

theorem parity_pullback_eq_zero {x : Supersimplex ι} (hx : x.parity = 0) (φ : κ → ι) :
    (pullback φ x).parity = 0 :=
  funext fun i => funext fun j => congrFun (congrFun hx (φ i)) (φ j)

/-- Four triangles whose Majorana layers add up to zero are the faces of a simplex. -/
theorem exists_faces {x₀ x₁ x₂ x₃ : Supersimplex (Fin 3)} (h₀ : x₀.IsPointed) (h₁ : x₁.IsPointed)
    (h₂ : x₂.IsPointed) (h₃ : x₃.IsPointed) (h : x₀.majorana 0 1 2 + x₁.majorana 0 1 2 +
      x₂.majorana 0 1 2 + x₃.majorana 0 1 2 = 0) :
    ∃ z : Supersimplex (Fin 4), z.IsReduced ∧ z.parity = 0 ∧ pullback ![1, 2, 3] z = x₀ ∧
      pullback ![0, 2, 3] z = x₁ ∧ pullback ![0, 1, 3] z = x₂ ∧ pullback ![0, 1, 2] z = x₃ := by
  have hg (j : Fin 4) : Supersimplex.IsPointed (![x₀, x₁, x₂, x₃] j) := by
    fin_cases j
    exacts [h₀, h₁, h₂, h₃]
  have h4 : faceSum (fun x => x.majorana 0 1 2) ![x₀, x₁, x₂, x₃] = 0 := by
    refine (Fin.sum_univ_four _).trans ?_
    change (1 : ℤ) • x₀.majorana 0 1 2 + (-1 : ℤ) • x₁.majorana 0 1 2 +
      (1 : ℤ) • x₂.majorana 0 1 2 + (-1 : ℤ) • x₃.majorana 0 1 2 = 0
    simpa only [one_smul, neg_smul, Cochain.neg_eq_self] using h
  obtain ⟨z, hz⟩ := exists_filling hg (fun _ => h4) (by omega) (by omega)
  have hz' := isReduced_of_isPointed fun j => (hz j).symm ▸ hg j
  have h' (j : Fin 4) (v : Fin 3 → Fin 4) (hv : ∀ i, v i = j.succAbove i) :
      pullback v z = ![x₀, x₁, x₂, x₃] j := (congrArg (pullback · z) (funext hv)).trans (hz j)
  exact ⟨z, hz'.1, hz'.2, h' 0 _ (by decide), h' 1 _ (by decide), h' 2 _ (by decide),
    h' 3 _ (by decide)⟩

/-- A triangle that is trivial on its edges is reduced. -/
theorem _root_.StatementNotions.Supersimplex.IsPointed.isReduced {x : Supersimplex (Fin 3)}
    (hx : x.IsPointed) : x.IsReduced ∧ x.parity = 0 := by
  have h1 : ∀ a b : Fin 3, ∃ j, a ≠ j ∧ b ≠ j := by decide
  have h (v : Fin 2 → Fin 3) : pullback v x = zero (Fin 2) := by
    obtain ⟨j, hj, hj'⟩ := h1 (v 0) (v 1)
    exact hx v ⟨j, fun i => by fin_cases i; exacts [hj, hj']⟩
  have h0 : x.parity = 0 := funext fun a => funext fun b =>
    congrArg (fun x => x.parity 0 1) (h ![a, b])
  refine ⟨fun v => (h v).trans ?_, h0⟩
  rw [h0]
  rfl

variable (hD : D.IsPointed) (hD' : D.HasPhases)

include hD

/-- The value is zero if one of the two triangles is. -/
theorem pairing_eq_zero {x y : Supersimplex (Fin 3)} (hx : x.parity = 0) (hy : y.parity = 0)
    (h : (∃ γ, x = zeroWith γ) ∨ ∃ γ, y = zeroWith γ) : D.pairing x y = 0 := by
  refine hD.onTriangles_eq_zero ?_ (h.imp (fun ⟨γ, hγ⟩ => ⟨γ, ?_⟩) fun ⟨γ, hγ⟩ => ⟨γ, ?_⟩)
  · funext i j
    change y.parity _ _ = x.parity _ _
    rw [hx, hy]
    rfl
  · refine Eq.trans ?_ hγ
    exact congrArg (fun v => pullback v x) (funext fun i => by fin_cases i <;> rfl : _ = id)
  · refine Eq.trans ?_ hγ
    exact congrArg (fun v => pullback v y) (funext fun i => by fin_cases i <;> rfl : _ = id)

include hD'

/-- The relation between the values on the triangles of a simplex of dimension five. -/
theorem pairing_relation {x y : Supersimplex (Fin 6)} (hx : x.IsReduced) (hy : y.IsReduced)
    (hx' : x.parity = 0) (hy' : y.parity = 0) :
    D.pairing (pullback ![1, 2, 3] x) (pullback ![3, 4, 5] y) -
      D.pairing (pullback ![0, 2, 3] x) (pullback ![3, 4, 5] y) +
      D.pairing (pullback ![0, 1, 3] x) (pullback ![3, 4, 5] y) -
      D.pairing (pullback ![0, 1, 2] x) (pullback ![2, 4, 5] y) +
      D.pairing (pullback ![0, 1, 2] x) (pullback ![2, 3, 5] y) -
      D.pairing (pullback ![0, 1, 2] x) (pullback ![2, 3, 4] y) = 0 := by
  have h := deltaFour_onTriangles hD hD' hx hy (hy'.trans hx'.symm) 0 1 2 3 4 5
  simpa only [deltaFour, onTriangles_eq_pairing hx'] using h

/-- The value is additive in the first triangle. -/
theorem pairing_left {z : Supersimplex (Fin 4)} (hz : z.IsReduced) (hz' : z.parity = 0)
    {y : Supersimplex (Fin 3)} (hy : y.IsReduced) (hy' : y.parity = 0) :
    D.pairing (pullback ![1, 2, 3] z) y - D.pairing (pullback ![0, 2, 3] z) y +
      D.pairing (pullback ![0, 1, 3] z) y - D.pairing (pullback ![0, 1, 2] z) y = 0 := by
  let f : Fin 6 → Fin 4 := ![0, 1, 2, 3, 3, 3]
  let g : Fin 6 → Fin 3 := ![0, 0, 0, 0, 1, 2]
  have hf (v : Fin 3 → Fin 6) (w : Fin 3 → Fin 4) (h : ∀ i, f (v i) = w i) :
      pullback v (pullback f z) = pullback w z := congrArg (pullback · z) (funext h)
  have hg (v : Fin 3 → Fin 6) (w : Fin 3 → Fin 3) (h : ∀ i, g (v i) = w i) :
      pullback v (pullback g y) = pullback w y := congrArg (pullback · y) (funext h)
  have h := pairing_relation hD hD' (isReduced_pullback hz f) (isReduced_pullback hy g)
    (parity_pullback_eq_zero hz' f) (parity_pullback_eq_zero hy' g)
  have h0 (a : Fin 3) : D.pairing (pullback ![0, 1, 2] z) (pullback ![0, 0, a] y) = 0 :=
    pairing_eq_zero hD (parity_pullback_eq_zero hz' _) (parity_pullback_eq_zero hy' _)
      (.inr ⟨_, hy.pullback_eq ⟨0, a, fun i => by fin_cases i <;> simp⟩⟩)
  rwa [hf ![1, 2, 3] ![1, 2, 3] (by decide), hf ![0, 2, 3] ![0, 2, 3] (by decide),
    hf ![0, 1, 3] ![0, 1, 3] (by decide), hf ![0, 1, 2] ![0, 1, 2] (by decide),
    hg ![3, 4, 5] id (by decide), hg ![2, 4, 5] id (by decide),
    hg ![2, 3, 5] ![0, 0, 2] (by decide), hg ![2, 3, 4] ![0, 0, 1] (by decide), h0, h0, add_zero,
    sub_zero] at h

/-- The value is additive in the second triangle. -/
theorem pairing_right {x : Supersimplex (Fin 3)} (hx : x.IsReduced) (hx' : x.parity = 0)
    {z : Supersimplex (Fin 4)} (hz : z.IsReduced) (hz' : z.parity = 0) :
    D.pairing x (pullback ![1, 2, 3] z) - D.pairing x (pullback ![0, 2, 3] z) +
      D.pairing x (pullback ![0, 1, 3] z) - D.pairing x (pullback ![0, 1, 2] z) = 0 := by
  let f : Fin 6 → Fin 3 := ![0, 1, 2, 2, 2, 2]
  let g : Fin 6 → Fin 4 := ![0, 0, 0, 1, 2, 3]
  have hf (v : Fin 3 → Fin 6) (w : Fin 3 → Fin 3) (h : ∀ i, f (v i) = w i) :
      pullback v (pullback f x) = pullback w x := congrArg (pullback · x) (funext h)
  have hg (v : Fin 3 → Fin 6) (w : Fin 3 → Fin 4) (h : ∀ i, g (v i) = w i) :
      pullback v (pullback g z) = pullback w z := congrArg (pullback · z) (funext h)
  have h := pairing_relation hD hD' (isReduced_pullback hx f) (isReduced_pullback hz g)
    (parity_pullback_eq_zero hx' f) (parity_pullback_eq_zero hz' g)
  have h0 (a : Fin 3) : D.pairing (pullback ![a, 2, 2] x) (pullback ![1, 2, 3] z) = 0 :=
    pairing_eq_zero hD (parity_pullback_eq_zero hx' _) (parity_pullback_eq_zero hz' _)
      (.inl ⟨_, hx.pullback_eq ⟨a, 2, fun i => by fin_cases i <;> simp⟩⟩)
  rwa [hf ![1, 2, 3] ![1, 2, 2] (by decide), hf ![0, 2, 3] ![0, 2, 2] (by decide),
    hf ![0, 1, 3] id (by decide), hf ![0, 1, 2] id (by decide),
    hg ![3, 4, 5] ![1, 2, 3] (by decide), hg ![2, 4, 5] ![0, 2, 3] (by decide),
    hg ![2, 3, 5] ![0, 1, 3] (by decide), hg ![2, 3, 4] ![0, 1, 2] (by decide), h0, h0, sub_zero,
    zero_add] at h

/-- The value depends only on the Majorana layers. -/
theorem pairing_eq {x x' y y' : Supersimplex (Fin 3)} (hx : x.IsPointed) (hx' : x'.IsPointed)
    (hy : y.IsPointed) (hy' : y'.IsPointed) (h : x.majorana 0 1 2 = x'.majorana 0 1 2)
    (h' : y.majorana 0 1 2 = y'.majorana 0 1 2) : D.pairing x y = D.pairing x' y' := by
  have h0 : Supersimplex.IsPointed (zero (Fin 3)) := fun _ _ => rfl
  trans D.pairing x' y
  · obtain ⟨z, hz, hz', h1, h2, h3, h4⟩ := exists_faces h0 h0 hx hx' (by
      rw [h]
      exact (add_assoc _ _ _).trans ((congrArg _ (CharTwo.add_self_eq_zero _)).trans (add_zero _)))
    have h5 := pairing_left hD hD' hz hz' hy.isReduced.1 hy.isReduced.2
    rw [h1, h2, h3, h4, sub_self, zero_add] at h5
    exact sub_eq_zero.1 h5
  · obtain ⟨z, hz, hz', h1, h2, h3, h4⟩ := exists_faces h0 h0 hy hy' (by
      rw [h']
      exact (add_assoc _ _ _).trans ((congrArg _ (CharTwo.add_self_eq_zero _)).trans (add_zero _)))
    have h5 := pairing_right hD hD' hx'.isReduced.1 hx'.isReduced.2 hz hz'
    rw [h1, h2, h3, h4, sub_self, zero_add] at h5
    exact sub_eq_zero.1 h5

/-- Twice the value is zero. -/
theorem pairing_add_self {x y : Supersimplex (Fin 3)} (hx : x.IsPointed) (hy : y.IsPointed) :
    D.pairing x y + D.pairing x y = 0 := by
  have h0 : Supersimplex.IsPointed (zero (Fin 3)) := fun _ _ => rfl
  have h' : D.pairing (zero (Fin 3)) y = 0 :=
    pairing_eq_zero hD rfl hy.isReduced.2 (.inl ⟨0, rfl⟩)
  obtain ⟨z, hz, hz', h1, h2, h3, h4⟩ := exists_faces hx h0 hx h0 (by
    change x.majorana 0 1 2 + 0 + x.majorana 0 1 2 + 0 = 0
    rw [add_zero, add_zero]
    exact CharTwo.add_self_eq_zero _)
  have h5 := pairing_left hD hD' hz hz' hy.isReduced.1 hy.isReduced.2
  rwa [h1, h2, h3, h4, h', sub_zero, sub_zero] at h5

/-- The value is one, or the sign of the product of the Majorana layers. -/
theorem exists_pairing_eq : ∃ ε : ZMod 2, ∀ {x y : Supersimplex (Fin 3)}, x.IsPointed →
    y.IsPointed → D.pairing x y =
      .ofMul ((-1) ^ (ε * (x.majorana 0 1 2 * y.majorana 0 1 2)).val) := by
  have h0 : Supersimplex.IsPointed (zero (Fin 3)) := fun _ _ => rfl
  have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  obtain ⟨x₁, hx₁, hx₁'⟩ := exists_isPointed_majorana 1
  obtain ⟨ε, hε⟩ : ∃ ε : ZMod 2, D.pairing x₁ x₁ = .ofMul ((-1) ^ ε.val) := by
    have h := congrArg (fun u : Additive ℂˣ => (u.toMul : ℂ)) (pairing_add_self hD hD' hx₁ hx₁)
    rcases mul_self_eq_one_iff.1 h with h | h
    · exact ⟨0, Additive.toMul.injective (Units.ext h)⟩
    · exact ⟨1, Additive.toMul.injective (Units.ext (h.trans (by simp [ZMod.val_one])))⟩
  refine ⟨ε, fun {x y} hx hy => ?_⟩
  rcases h2 (x.majorana 0 1 2) with h | h
  · refine (pairing_eq hD hD' hx h0 hy hy h rfl).trans
      ((pairing_eq_zero hD rfl hy.isReduced.2 (.inl ⟨0, rfl⟩)).trans ?_)
    simp [h]
  rcases h2 (y.majorana 0 1 2) with h' | h'
  · refine (pairing_eq hD hD' hx hx hy h0 rfl h').trans
      ((pairing_eq_zero hD hx.isReduced.2 rfl (.inr ⟨0, rfl⟩)).trans ?_)
    simp [h']
  rw [pairing_eq hD hD' hx hx₁ hy hx₁ (h.trans hx₁'.symm) (h'.trans hx₁'.symm), hε, h, h', mul_one,
    mul_one]

/-- The value on two triangles without the trivialisation of the twist. -/
theorem exists_parity_eq_zero {x y : Supersimplex (Fin 5)} (hx : x.IsReduced) (hy : y.IsReduced)
    (h : y.parity = x.parity) : ∃ x' y' : Supersimplex (Fin 5), x'.IsReduced ∧ y'.IsReduced ∧
      x'.parity = 0 ∧ y'.parity = 0 ∧ x'.majorana = x.majorana ∧ y'.majorana = y.majorana ∧
      D.onTriangles x' y' 0 1 2 3 4 = D.onTriangles x y 0 1 2 3 4 := by
  have key (k : ℕ) (hk : k ≤ 5) : ∃ x' y' : Supersimplex (Fin 5), x'.IsReduced ∧ y'.IsReduced ∧
      y'.parity = x'.parity ∧ (∀ i j : Fin 5, (i : ℕ) < k ∨ (j : ℕ) < k → x'.parity i j = 0) ∧
      x'.majorana = x.majorana ∧ y'.majorana = y.majorana ∧
      D.onTriangles x' y' 0 1 2 3 4 = D.onTriangles x y 0 1 2 3 4 := by
    induction k with
    | zero => exact ⟨x, y, hx, hy, h, by simp, rfl, rfl, rfl⟩
    | succ k ih =>
      obtain ⟨x', y', h1, h2, h3, h4, h5, h6, h7⟩ := ih (by omega)
      let i : Fin 5 := ⟨k, hk⟩
      let γ (j l : Fin 5) : ZMod 2 := if j = i ∨ l = i then 0 else x'.parity j l
      refine ⟨withParity γ x', withParity γ y', isReduced_withParity h1 γ,
        isReduced_withParity h2 γ, (parity_withParity _ _).trans (parity_withParity _ _).symm,
        fun j l hjl => ?_, h5, h6,
        (onTriangles_withParity hD hD' h1 h2 h3 i fun j l hj hl => if_neg (by tauto)).trans h7⟩
      rw [parity_withParity]
      by_cases hi : j = i ∨ l = i
      · exact if_pos hi
      · refine (if_neg hi).trans (h4 j l ?_)
        simp only [i, Fin.ext_iff] at hi
        omega
  obtain ⟨x', y', h1, h2, h3, h4, h5⟩ := key 5 le_rfl
  have h6 : x'.parity = 0 := funext fun i => funext fun j => h4 i j (.inl i.2)
  exact ⟨x', y', h1, h2, h6, h3.trans h6, h5⟩

/-- The value on two triangles is one, or the sign of the product of the Majorana layers. -/
theorem exists_onTriangles_eq : ∃ ε : ZMod 2, ∀ {ι : Type} {x y : Supersimplex ι}, x.IsReduced →
    y.IsReduced → y.parity = x.parity → ∀ a b c d e, D.onTriangles x y a b c d e =
      .ofMul ((-1) ^ (ε * (x.majorana a b c * y.majorana c d e)).val) := by
  obtain ⟨ε, hε⟩ := exists_pairing_eq hD hD'
  refine ⟨ε, fun {ι x y} hx hy h a b c d e => ?_⟩
  let v := ![a, b, c, d, e]
  obtain ⟨x', y', h1, h2, h3, h4, h5, h6, h7⟩ := exists_parity_eq_zero hD hD'
    (isReduced_pullback hx v) (isReduced_pullback hy v)
    (congrArg (fun (γ : ι → ι → ZMod 2) i j => γ (v i) (v j)) h)
  refine (onTriangles_pullback v x y 0 1 2 3 4).symm.trans (h7.symm.trans ?_)
  rw [onTriangles_eq_pairing h3, hε (isPointed_of_isReduced (isReduced_pullback h1 _)
    (parity_pullback_eq_zero h3 _)) (isPointed_of_isReduced (isReduced_pullback h2 _)
    (parity_pullback_eq_zero h4 _))]
  change Additive.ofMul ((-1) ^ (ε * (x'.majorana 0 1 2 * y'.majorana 2 3 4)).val) = _
  rw [h5, h6]
  rfl

end StatementNotions.PairOperation
