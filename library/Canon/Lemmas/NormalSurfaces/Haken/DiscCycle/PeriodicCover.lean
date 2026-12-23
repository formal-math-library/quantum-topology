/-
Two translated walks of a simply connected flag surface, seen in a quotient.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Cover

/-!
# Walks along two translated lines

Let a simply connected flag surface map onto another, equally under a translation.  Two walks,
each from a flag to its translate, in one component, have images that together cross the sides as
the boundary of finitely many cells does: a potential modulo two of the crossings changes by one
amount along both walks.

## Main results

* `NormalSurfaces.Haken.exists_cellWeight_of_periodic`: finitely many cells between two lines.
-/

open Equiv

namespace NormalSurfaces.Haken

variable {X Y : Type} {L : Fin 3 → Perm X} {M : Fin 3 → Perm Y} {π : X → Y}

/-- **Two walks from flags to their translates bound finitely many cells below.** -/
theorem exists_cellWeight_of_periodic (hL : ∀ k, Function.Involutive (L k))
    (hsc : IsFlipSimplyConnected L) (hM : ∀ k, Function.Involutive (M k))
    (hπ : ∀ k y, π (L k y) = M k (π y)) {T : X → X} (hT : ∀ k y, T (L k y) = L k (T y))
    (hπT : ∀ y, π (T y) = π y) {a b : X} {l l' m : List (Fin 3)} (hl : flipEnd L a l = T a)
    (hl' : flipEnd L b l' = T b) (hm : flipEnd L a m = b) :
    ∃ w : Fin 3 → (Y →₀ ZMod 2), (∀ i k, k ≠ i → ∀ y, w i (M k y) = w i y) ∧
      ∀ k y, (walkChain M (π a) l + walkChain M (π b) l') (k, y) =
        ∑ i ∈ Finset.univ.erase k, w i y := by
  classical
  refine exists_cellWeight_of_mem_closure M hM ?_
  let Q := (Fin 3 × Y →₀ ZMod 2) ⧸ AddSubgroup.closure (roundChains M)
  let : AddCommGroup Q := QuotientAddGroup.Quotient.addCommGroup _
  have htwo : ∀ q : Q, q + q = 0 := fun q => by
    induction q using QuotientAddGroup.induction_on with
    | _ c => rw [← QuotientAddGroup.mk_add, show c + c = 0 from
        Finsupp.ext fun _ => CharTwo.add_self_eq_zero _]; rfl
  let u : Fin 3 → X → Multiplicative Q := fun k y => Multiplicative.ofAdd (stepChain M k (π y) : _)
  have hu : ∀ y l, flipValue L u y l = Multiplicative.ofAdd ((walkChain M (π y) l : _) : Q) := by
    intro y l
    induction l generalizing y with
    | nil => simp [flipValue, walkChain]
    | cons k l ih => simp [flipValue, walkChain, ih, hπ, u, ofAdd_add]
  let c : FlipCochain L (Multiplicative Q) :=
    { val := u
      val_flip := fun k y => by
        refine eq_inv_of_mul_eq_one_left ?_
        have e : stepChain M k (π (L k y)) = stepChain M k (π y) := by
          rw [hπ, stepChain, hM k (π y), add_comm]
          rfl
        simp only [u, e, ← ofAdd_add, htwo, ofAdd_zero]
      round := fun i j y n hij hn => by
        rw [hu, (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure
          (show walkChain M (π y) (roundList i j n) ∈ roundChains M from
            ⟨π y, i, j, n, hij, by rw [← flipEnd_map hπ, hn], rfl⟩))]
        rfl }
  obtain ⟨R, hR⟩ := hsc.exists_potential hL c
  have hwalk : ∀ y l, R (flipEnd L y l) = R y * flipValue L u y l := fun y l => by
    induction l generalizing y with
    | nil => simp [flipValue]
    | cons k l ih => rw [flipEnd_cons, ih, hR, flipValue, mul_assoc]
  -- the potential grows by one amount along the translation
  let D : X → Multiplicative Q := fun y => (R y)⁻¹ * R (T y)
  have hD : ∀ k y, D (L k y) = D y := fun k y => by
    have e : u k (T y) = u k y := by simp only [u, hπT]
    show (R (L k y))⁻¹ * R (T (L k y)) = _
    rw [hT, hR, hR, show c.val k (T y) = c.val k y from e, mul_inv, mul_mul_mul_comm,
      inv_mul_cancel, mul_one]
  have hDl : ∀ y l, D (flipEnd L y l) = D y := fun y l => by
    induction l generalizing y with
    | nil => rfl
    | cons k l ih => rw [flipEnd_cons, ih, hD]
  have key : ∀ {y l}, flipEnd L y l = T y →
      ((walkChain M (π y) l : _) : Q) = Multiplicative.toAdd (D y) := fun {y l} h => by
    show _ = Multiplicative.toAdd ((R y)⁻¹ * R (T y))
    rw [← h, hwalk, inv_mul_cancel_left, hu, toAdd_ofAdd]
  refine (QuotientAddGroup.eq_zero_iff _).1 ?_
  rw [QuotientAddGroup.mk_add, key hl, key hl', ← hm, hDl]
  exact htwo _

end NormalSurfaces.Haken
