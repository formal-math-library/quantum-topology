import Canon.Lemmas.StatementNotions.Supercohomology.Spread
import Canon.Lemmas.StatementNotions.Supercohomology.OverEdges
import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Normal

/-!
# Operations on cocycles that vanish if one of the two cocycles does

The value of such an operation on two reduced cocycles extends to pairs of vertices.  Its Majorana
layer is trivial, and its fermion layer is a coboundary.

## Main definitions

* `StatementNotions.PairOperation.IsPointed`: the operation vanishes if one of the two cocycles does.
* `StatementNotions.PairOperation.grid`: the value on pairs of vertices.
* `StatementNotions.PairOperation.closed`: the operation without the fermion layer.
-/

namespace StatementNotions

open Supercocycle Supersimplex OverEdges FurtherProofs.EmergentFermions

variable {ι κ : Type}

namespace PairOperation

/-- An operation that is zero if one of the two cocycles is zero. -/
structure IsPointed (D : PairOperation) : Prop where
  /-- The value is zero if the first cocycle is. -/
  left {ι : Type} (y : Supersimplex ι) : D.val (zeroWith y.parity) y = zeroWith y.parity
  /-- The value is zero if the second cocycle is. -/
  right {ι : Type} (x : Supersimplex ι) : D.val x (zeroWith x.parity) = zeroWith x.parity

variable (D : PairOperation)

/-- The value on pairs of vertices, for which the first cocycle is taken at the first vertices and
the second one at the second vertices. -/
noncomputable def grid (x y : Supersimplex ι) : Supersimplex (ι × ι) :=
  D.val (spread x) (pullback Prod.snd y)

theorem grid_pullback (φ : κ → ι) (x y : Supersimplex ι) :
    D.grid (pullback φ x) (pullback φ y) = pullback (Prod.map φ φ) (D.grid x y) :=
  D.val_pullback (Prod.map φ φ) (spread x) (pullback Prod.snd y)

theorem grid_translate (p : ι → ZMod 2) (x y : Supersimplex ι) :
    D.grid (translate p x) (translate p y) = translate (fun w => p w.2) (D.grid x y) :=
  (congrArg (D.val · _) (spread_translate p x)).trans
    (D.val_translate (fun w => p w.2) (spread x) (pullback Prod.snd y))

theorem grid_diagonal (x y : Supersimplex ι) :
    pullback (fun a => (a, a)) (D.grid x y) = D.val x y :=
  (D.val_pullback _ (spread x) (pullback Prod.snd y)).symm.trans
    (congrArg (D.val · y) (spread_diagonal x))

variable {D}

/-- The value is zero where one of the cocycles is zero. -/
theorem IsPointed.pullback_grid (hD : D.IsPointed) {x y : Supersimplex ι} (h : y.parity = x.parity)
    {w : κ → ι × ι}
    (hw : (∃ γ, pullback (fun i => (w i).1) x = zeroWith γ) ∨
      ∃ γ, pullback (fun i => (w i).2) y = zeroWith γ) :
    pullback w (D.grid x y) = zeroWith fun i j => x.parity (w i).2 (w j).2 := by
  refine (D.val_pullback w (spread x) (pullback Prod.snd y)).symm.trans ?_
  rcases hw with ⟨γ, hγ⟩ | ⟨γ, hγ⟩
  · rw [pullback_spread_eq_zeroWith hγ]
    have h' := hD.left (pullback w (pullback Prod.snd y))
    have h'' : (pullback w (pullback Prod.snd y)).parity = fun i j => x.parity (w i).2 (w j).2 :=
      congrArg (fun γ i j => γ (w i).2 (w j).2) h
    rwa [h''] at h'
  · have h1 : (pullback w (spread x)).parity = fun i j => x.parity (w i).2 (w j).2 :=
      funext fun i => funext fun j => parity_spread x _ _
    have h2 : γ = fun i j => x.parity (w i).2 (w j).2 :=
      (congrArg parity hγ).symm.trans (congrArg (fun γ i j => γ (w i).2 (w j).2) h)
    have h' := hD.right (pullback w (spread x))
    rw [h1, ← h2] at h'
    rw [← h2]
    exact (congrArg (D.val _) hγ).trans h'

/-- The values of reduced cocycles on pairs of vertices are zero on tuples in which one of the two
entries takes at most two values. -/
theorem IsPointed.pullback_grid_of_twoValued (hD : D.IsPointed) {x y : Supersimplex ι}
    (hx : x.IsReduced) (hy : y.IsReduced) (h : y.parity = x.parity) {n : ℕ} {v u : Fin n → ι}
    (hw : TwoValued v ∨ TwoValued u) :
    pullback (fun i => (v i, u i)) (D.grid x y) = zeroWith fun i j => x.parity (u i) (u j) :=
  hD.pullback_grid h (hw.imp (fun hw => ⟨_, hx.pullback_eq hw⟩) fun hw => ⟨_, hy.pullback_eq hw⟩)

theorem parity_snd {x y : Supersimplex ι} (h : y.parity = x.parity) :
    (pullback Prod.snd y : Supersimplex (ι × ι)).parity = (spread x).parity :=
  (congrArg (fun γ (w w' : ι × ι) => γ w.2 w'.2) h).trans
    (funext fun w => funext fun w' => (parity_spread x w w').symm)

/-- The Majorana layer of the value on two reduced cocycles is zero. -/
theorem IsPointed.majorana_eq_zero (hD : D.IsPointed) {x y : Supersimplex ι}
    (hx : x.IsReduced) (hy : y.IsReduced) (h : y.parity = x.parity) (a b c : ι) :
    (D.val x y).majorana a b c = 0 := by
  rw [← D.grid_diagonal x y]
  refine diagonal_two (f := (D.grid x y).majorana) (fun p q r s => ?_)
    (fun a b c p q r hw => ?_) a b c
  · have := (D.grid x y).majorana_coboundary p q r s
    simpa only [deltaTwo, CharTwo.sub_eq_add] using this
  · exact congrArg (fun z => z.majorana 0 1 2)
      (hD.pullback_grid_of_twoValued hx hy h (v := ![a, b, c]) (u := ![p, q, r]) hw)

/-- The cochain that the fermion layer of the value on two reduced cocycles is the coboundary of. -/
noncomputable def fillFermion (D : PairOperation) (x y : Supersimplex ι) (a b c : ι) : ZMod 2 :=
  fillDiagonalThree (D.grid x y).fermion a b c

/-- The fermion layer of the value on two reduced cocycles is a coboundary. -/
theorem IsPointed.fermion_eq (hD : D.IsPointed) {x y : Supersimplex ι}
    (hx : x.IsReduced) (hy : y.IsReduced) (h : y.parity = x.parity) (a b c d : ι) :
    (D.val x y).fermion a b c d = coboundaryTwo (D.fillFermion x y) a b c d := by
  rw [coboundaryTwo_eq]
  conv_lhs => rw [← D.grid_diagonal x y]
  refine diagonal_three (f := (D.grid x y).fermion) (fun p q r s t => ?_)
    (fun a b c d p q r s hw => ?_) a b c d
  · have h1 := (D.grid x y).coboundary_fermion p q r s t
    have h2 (a b c) := hD.majorana_eq_zero (isReduced_spread hx) (isReduced_pullback hy Prod.snd)
      (parity_snd h) a b c
    simp only [fermionCoboundary, grid, h2, mul_zero] at h1
    refine Eq.trans ?_ h1
    simp only [deltaThree, CharTwo.sub_eq_add]
    rfl
  · exact congrArg (fun z => z.fermion 0 1 2 3)
      (hD.pullback_grid_of_twoValued hx hy h (v := ![a, b, c, d]) (u := ![p, q, r, s]) hw)

theorem IsPointed.grid_left (hD : D.IsPointed) (y : Supersimplex ι) :
    D.grid (zeroWith y.parity) y = zeroWith fun w w' => y.parity w.2 w'.2 :=
  hD.pullback_grid (x := zeroWith y.parity) (y := y) (w := id) rfl
    (.inl ⟨fun w w' => y.parity w.1 w'.1, rfl⟩)

theorem IsPointed.grid_right (hD : D.IsPointed) (x : Supersimplex ι) :
    D.grid x (zeroWith x.parity) = zeroWith fun w w' => x.parity w.2 w'.2 :=
  hD.pullback_grid (x := x) (y := zeroWith x.parity) (w := id) rfl
    (.inr ⟨fun w w' => x.parity w.2 w'.2, rfl⟩)

variable (D) in
/-- The operation with the fermion layer changed by a coboundary. -/
noncomputable def closed : PairOperation where
  val x y := gauge (D.fillFermion x y) 0 (D.val x y)
  parity_val := D.parity_val
  val_pullback φ x y := by
    rw [D.val_pullback]
    refine (congrArg (fun z : Supersimplex _ => gauge (fillDiagonalThree z.fermion) 0
      (pullback φ (D.val x y))) (D.grid_pullback φ x y)).trans rfl
  val_translate p x y := by
    rw [D.val_translate]
    refine (congrArg (fun z : Supersimplex _ => gauge (fillDiagonalThree z.fermion) 0
      (translate p (D.val x y))) (D.grid_translate p x y)).trans ?_
    exact gauge_translate _ _ _ _

theorem IsPointed.closed (hD : D.IsPointed) : D.closed.IsPointed where
  left y := by
    refine (congrArg₂ (fun (z : Supersimplex _) => gauge (fillDiagonalThree z.fermion) 0)
      (hD.grid_left y) (hD.left y)).trans (gauge_zero _)
  right x := by
    refine (congrArg₂ (fun (z : Supersimplex _) => gauge (fillDiagonalThree z.fermion) 0)
      (hD.grid_right x) (hD.right x)).trans (gauge_zero _)

/-- The Majorana and fermion layers of the changed operation are zero on reduced cocycles. -/
theorem IsPointed.layers_closed (hD : D.IsPointed) {x y : Supersimplex ι}
    (hx : x.IsReduced) (hy : y.IsReduced) (h : y.parity = x.parity) :
    (D.closed.val x y).majorana = 0 ∧ (D.closed.val x y).fermion = 0 := by
  refine ⟨funext fun a => funext fun b => funext fun c => hD.majorana_eq_zero hx hy h a b c,
    funext fun a => funext fun b => funext fun c => funext fun d => ?_⟩
  change (D.val x y).fermion a b c d + coboundaryTwo (D.fillFermion x y) a b c d = 0
  rw [hD.fermion_eq hx hy h]
  exact CharTwo.add_self_eq_zero _

/-- The phases of the value on pairs of vertices, as a cochain. -/
noncomputable def gridPhase (D : PairOperation) (x y : Supersimplex ι) (a b c d e : ι × ι) :
    Additive ℂˣ :=
  .ofMul ((D.grid x y).phase a b c d e)

theorem deltaFour_gridPhase {x y : Supersimplex ι} (hm : (D.grid x y).majorana = 0)
    (hf : (D.grid x y).fermion = 0) (a b c d e f : ι × ι) :
    deltaFour (D.gridPhase x y) a b c d e f = 0 := by
  have h := congrArg Additive.ofMul ((D.grid x y).coboundary_phase a b c d e f)
  rw [hm, hf] at h
  simp only [ofMul_mul, ofMul_div] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · simp [phaseCoboundary, cupOneSelf, cupTwo, fermionCoboundary]

end PairOperation

end StatementNotions
