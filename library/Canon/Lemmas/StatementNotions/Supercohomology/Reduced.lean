import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.NaturalCocycle

/-!
# Reduced supercohomology cocycles

Every supercohomology class is that of cocycles whose layers are trivial where at most two vertices
occur.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat

namespace StatementNotions

open Supercocycle FurtherProofs.EmergentFermions

namespace Supersimplex

variable {ι κ : Type}

/-- The layers of a cocycle are trivial where at most two vertices occur. -/
def IsReduced (x : Supersimplex ι) : Prop :=
  ∀ v : Fin 2 → ι, pullback v x = zeroWith fun i j => x.parity (v i) (v j)

variable [LinearOrder ι] [LinearOrder κ]

/-- The cocycle with the Majorana layer removed on every edge, where `w` is one. -/
noncomputable def reduceMajorana (w : ι → ZMod 2) (x : Supersimplex ι) : Supersimplex ι :=
  stack x (boundary x.parity fun i j => w i * x.majorana (min i j) i j) rfl

/-- The cocycle with the fermion layer removed on every edge, where `w` is one. -/
noncomputable def reduceFermion (w : ι → ZMod 2) (x : Supersimplex ι) : Supersimplex ι :=
  gauge (fun i j k => w i * (x.fermion (min i (min j k)) i j k + x.fermion (min i (min j k)) j j j))
    0 x

/-- The cocycle with the phases removed on every edge, where `w` is one. -/
noncomputable def reducePhase (w : ι → ZMod 2) (x : Supersimplex ι) : Supersimplex ι :=
  rephase (fun i j k l => (x.phase (min i (min j (min k l))) i j k l)⁻¹ ^ (w i).val) x

theorem reduceMajorana_pullback (φ : κ →o ι) (w : ι → ZMod 2) (x : Supersimplex ι) :
    reduceMajorana (w ∘ φ) (pullback φ x) = pullback φ (reduceMajorana w x) := by
  refine congrArg (fun s => stack (pullback φ x) (boundary (pullback φ x).parity s) rfl)
    (funext fun i => funext fun j => congrArg (fun k => w (φ i) * x.majorana k (φ i) (φ j)) ?_)
  exact φ.monotone.map_min

theorem reduceFermion_pullback (φ : κ →o ι) (w : ι → ZMod 2) (x : Supersimplex ι) :
    reduceFermion (w ∘ φ) (pullback φ x) = pullback φ (reduceFermion w x) := by
  refine congrArg (gauge · 0 (pullback φ x)) (funext fun i => funext fun j => funext fun k =>
    congrArg (fun m => w (φ i) * (x.fermion m (φ i) (φ j) (φ k) +
      x.fermion m (φ j) (φ j) (φ j))) ?_)
  rw [φ.monotone.map_min, φ.monotone.map_min]

theorem reducePhase_pullback (φ : κ →o ι) (w : ι → ZMod 2) (x : Supersimplex ι) :
    reducePhase (w ∘ φ) (pullback φ x) = pullback φ (reducePhase w x) := by
  refine congrArg (rephase · (pullback φ x)) (funext fun i => funext fun j => funext fun k =>
    funext fun l => congrArg (fun m => (x.phase m (φ i) (φ j) (φ k) (φ l))⁻¹ ^ (w (φ i)).val) ?_)
  rw [φ.monotone.map_min, φ.monotone.map_min, φ.monotone.map_min]

theorem reduceMajorana_translate (p w : ι → ZMod 2) (x : Supersimplex ι) :
    reduceMajorana w (translate p x) = translate p (reduceMajorana w x) :=
  NaturalCocycle.stack_boundary_translate p x _

theorem reduceFermion_translate (p w : ι → ZMod 2) (x : Supersimplex ι) :
    reduceFermion w (translate p x) = translate p (reduceFermion w x) :=
  gauge_translate _ _ _ _

theorem reducePhase_translate (p w : ι → ZMod 2) (x : Supersimplex ι) :
    reducePhase w (translate p x) = translate p (reducePhase w x) := rfl

theorem reduceMajorana_zero (x : Supersimplex ι) : reduceMajorana 0 x = x := by
  refine Eq.trans ?_ (stack_boundary_zero x)
  exact congrArg (fun s => stack x (boundary x.parity s) rfl)
    (funext fun i => funext fun j => zero_mul _)

theorem reduceFermion_zero (x : Supersimplex ι) : reduceFermion 0 x = x := by
  refine Eq.trans ?_ (gauge_zero x)
  exact congrArg (gauge · 0 x) (funext fun i => funext fun j => funext fun k => zero_mul _)

theorem reducePhase_zero (x : Supersimplex ι) : reducePhase 0 x = x := rephase_one x

/-- The cocycle with all layers removed on every edge. -/
noncomputable def reduce (x : Supersimplex ι) : Supersimplex ι :=
  reducePhase 1 (reduceFermion 1 (reduceMajorana 1 x))

theorem reduce_eq_zeroWith (x : Supersimplex (Fin 2)) : reduce x = zeroWith x.parity := by
  let x1 := reduceMajorana 1 x
  let x2 := reduceFermion 1 x1
  have h2 : (2 : ZMod 2) = 0 := rfl
  have m1 : x1.majorana = 0 := by
    have h (i j : Fin 2) : x.majorana (min i j) i j = x.majorana 0 i j := by
      have h0 := x.majorana_coboundary 0 1 1 1
      fin_cases i <;> fin_cases j <;> try rfl
      change x.majorana 1 1 1 = x.majorana 0 1 1
      linear_combination h0 - 2 * x.majorana 0 1 1 * h2
    funext i j k
    have h0 := x.majorana_coboundary 0 i j k
    simp only [x1, reduceMajorana, stack, boundary, twist, Pi.one_apply, one_mul, h]
    change _ = (0 : ZMod 2)
    linear_combination h0
  have f2 : x2.fermion = 0 := by
    have h (i j k : Fin 2) : x1.fermion (min i (min j k)) i j k +
        x1.fermion (min i (min j k)) j j j = x1.fermion 0 i j k + x1.fermion 0 j j j := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> try rfl
      exact (CharTwo.add_self_eq_zero _).trans (CharTwo.add_self_eq_zero _).symm
    funext i j k l
    have h0 := x1.coboundary_fermion 0 i j k l
    rw [m1] at h0
    simp only [x2, reduceFermion, gauge, change, coboundaryTwo, Pi.one_apply, one_mul, h]
    simp only [fermionCoboundary, Pi.zero_apply, mul_zero] at h0 ⊢
    linear_combination h0 + (x1.fermion 0 j j j + x1.fermion 0 k k k) * h2
  have p2 (i j k l m n : Fin 2) : x2.phase j k l m n / x2.phase i k l m n * x2.phase i j l m n /
      x2.phase i j k m n * x2.phase i j k l n / x2.phase i j k l m = 1 := by
    have h : x2.majorana = 0 := m1
    rw [x2.coboundary_phase, f2, h]
    simp [phaseCoboundary, cupOneSelf, cupTwo, fermionCoboundary]
  have h (i j k l : Fin 2) : x2.phase (min i (min j (min k l))) i j k l = x2.phase 0 i j k l := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> try rfl
    have h0 := p2 0 1 1 1 1 1
    simpa [div_eq_one] using h0
  refine Supersimplex.ext rfl m1 f2 ?_
  funext i j k l m
  have h0 := p2 0 i j k l m
  have h1 : (1 : ZMod 2).val = 1 := rfl
  change (reducePhase 1 x2).phase i j k l m = 1
  refine Eq.trans ?_ h0
  simp only [reducePhase, rephase, Pi.one_apply, h1, pow_one, h, div_eq_mul_inv, inv_inv, mul_assoc]

theorem reduce_pullback (φ : κ →o ι) (x : Supersimplex ι) :
    reduce (pullback φ x) = pullback φ (reduce x) :=
  (congrArg (fun y => reducePhase 1 (reduceFermion 1 y)) (reduceMajorana_pullback φ 1 x)).trans
    ((congrArg (reducePhase 1) (reduceFermion_pullback φ 1 _)).trans (reducePhase_pullback φ 1 _))

theorem isReduced_reduce (x : Supersimplex ι) : IsReduced (reduce x) := by
  have h (φ : Fin 2 →o ι) : pullback φ (reduce x) = zeroWith fun i j => x.parity (φ i) (φ j) :=
    (reduce_pullback φ x).symm.trans (reduce_eq_zeroWith _)
  intro v
  rcases le_total (v 0) (v 1) with h0 | h0
  · exact h ⟨v, Fin.monotone_iff_le_succ.2 fun i => by fin_cases i; exact h0⟩
  · have h1 : v = (v ∘ Fin.rev) ∘ Fin.rev := funext fun i => (congrArg v (Fin.rev_rev i)).symm
    rw [h1]
    exact congrArg (pullback Fin.rev)
      (h ⟨v ∘ Fin.rev, Fin.monotone_iff_le_succ.2 fun i => by fin_cases i; exact h0⟩)

end Supersimplex

open Supersimplex

variable {X : Superspace.{0}}

/-- A natural change of cocycles gives a map with the same class. -/
theorem exists_value_eq (f : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌)
    (Φ : ∀ {n : ℕ}, (Fin (n + 1) → ZMod 2) → Supersimplex (Fin (n + 1)) →
      Supersimplex (Fin (n + 1)))
    (hΦ : ∀ {m n : ℕ} (φ : Fin (m + 1) →o Fin (n + 1)) (w : Fin (n + 1) → ZMod 2)
      (x : Supersimplex (Fin (n + 1))), Φ (w ∘ φ) (pullback φ x) = pullback φ (Φ w x))
    (hΦ' : ∀ {n : ℕ} (p w : Fin (n + 1) → ZMod 2) (x : Supersimplex (Fin (n + 1))),
      Φ w (translate p x) = translate p (Φ w x))
    (hΦ'' : ∀ {n : ℕ} (x : Supersimplex (Fin (n + 1))), Φ 0 x = x) :
    ∃ g : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌,
      (∀ {c : SimplexCategoryᵒᵖ} (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c),
        value g p = Φ 1 (value f p)) ∧ SSet.π₀.mk g = SSet.π₀.mk f := by
  refine ⟨⟨{ app := fun c b => ↾fun p => Φ 1 (f.1.app c b p), naturality := fun {c d} θ b => ?_ },
    fun c b z p => (congrArg (Φ 1) (f.2 c b z p)).trans (hΦ' _ _ _)⟩, fun p => rfl, ?_⟩
  · ext p
    exact (congrArg (fun m => Φ 1 (m p)) (f.1.naturality θ b)).trans (hΦ θ.unop.toOrderHom 1 _)
  · exact (mk_eq_mk (fun _ : Unit => f) (fun w x => Φ w (x ())) (fun φ w x => hΦ φ w _)
      (fun p w x => hΦ' p w _) (fun p => (hΦ'' _).symm) fun p => rfl).symm

/-- Every class is that of a map whose values are reduced. -/
theorem exists_isReduced (f : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌) :
    ∃ g, (∀ {c : SimplexCategoryᵒᵖ}
      (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c), (value g p).IsReduced) ∧
      SSet.π₀.mk g = SSet.π₀.mk f := by
  obtain ⟨g1, h1, h1'⟩ := exists_value_eq f reduceMajorana reduceMajorana_pullback
    reduceMajorana_translate reduceMajorana_zero
  obtain ⟨g2, h2, h2'⟩ := exists_value_eq g1 reduceFermion reduceFermion_pullback
    reduceFermion_translate reduceFermion_zero
  obtain ⟨g3, h3, h3'⟩ := exists_value_eq g2 reducePhase reducePhase_pullback
    reducePhase_translate reducePhase_zero
  refine ⟨g3, fun p => ?_, h3'.trans (h2'.trans h1')⟩
  rw [h3, h2, h1]
  exact isReduced_reduce _

end StatementNotions
