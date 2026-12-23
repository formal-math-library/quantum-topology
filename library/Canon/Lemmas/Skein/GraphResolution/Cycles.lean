import Canon.Lemmas.InvariantTheory.PermTrace
import Canon.Lemmas.Skein.GraphResolution.Generation
import Canon.Lemmas.Skein.GraphScalarEvaluation
import Canon.Lemmas.Skein.SLnWeb.CurveClass

/-!
# Regluings without vertices

When all vertices of a graph are removed and its edges are joined by a permutation, the reglued
graph consists of one loop for each cycle of the permutation, along the product of the elements of
the edges of the cycle. In the skein algebra its class is the trace monomial of the permutation.

## Main results

* `Skein.exists_curveClass_eq`: base paths for which the element of a loop is its class.
* `Skein.GraphSkeinAlgebra.loopGraph_mul_comm`: the class of a loop is a class function.
* `Skein.GraphSkeinAlgebra.of_regluing_perm`: the trace monomial.
-/

universe u v

open unitInterval FundamentalGroup Function InvariantTheory

noncomputable section

namespace Skein

open SikoraGraph CellMap SLnWeb

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ}

variable (x₀) in
/-- In a path connected space there are paths from the base point to all points for which the
element of a loop at the base point is its class. -/
theorem exists_curveClass_eq [PathConnectedSpace X] :
    ∃ c : ∀ x : X, Path.Homotopic.Quotient x₀ x,
      ∀ r : Path x₀ x₀, curveClass c r.toContinuousMap = Concat.mk r := by
  classical
  refine ⟨fun x ↦ if h : x = x₀ then (Path.Homotopic.Quotient.refl x₀).cast rfl h
    else Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x), fun r ↦ ?_⟩
  rw [curveClass_of_path, pathClass_mk]
  simp only [dif_pos]
  have h1 : MulOpposite.op (FundamentalGroup.fromPath
      ((Path.Homotopic.Quotient.refl x₀).cast rfl rfl)) = (1 : Concat X x₀) := rfl
  rw [h1, one_mul, inv_one, mul_one]

/-- A circle at the base point is the graph of a single loop. -/
theorem GraphRep.atBase_circle (hD : circle.IsGn n) (q : Path x₀ x₀) :
    GraphRep.atBase circle hD Empty.elim (fun _ ↦ q) = GraphRep.loop q := by
  refine congrArg (GraphRep.mk _ _) (ContinuousMap.ext fun x ↦ ?_)
  induction x using Quot.ind with
  | mk a =>
    rcases a with v | ⟨e, t⟩ | ⟨l, t⟩
    · exact v.elim
    · exact e.elim
    · rfl

/-- Conjugate elements give the same loop graph. -/
theorem loopGraph_conj (g h : Concat X x₀) :
    loopGraph n (h * g * h⁻¹) = loopGraph n g := by
  have hc : ∀ v : circle.V, circle.IsSource n v ∨ circle.IsSink n v := fun v ↦ v.elim
  have hl : ∀ g : Concat X x₀, loopGraph n g = Quot.mk _ (GraphRep.loop (loopRep g)) := fun g ↦ by
    rw [← GraphRep.loopGraph_eq, concatMk_loopRep]
  rw [hl, hl, ← GraphRep.atBase_circle hc, ← GraphRep.atBase_circle hc]
  refine GraphRep.mk_atBase_eq (SikoraGraph.Iso.refl circle) (fun _ ↦ 1) (fun _ ↦ h)
    (fun e ↦ e.elim) fun _ ↦ ?_
  rw [concatMk_loopRep, concatMk_loopRep]

namespace GraphSkeinAlgebra

variable (R : Type v) [CommRing R]

/-- The class of a loop depends only on the conjugacy class of its element. -/
theorem loopGraph_mul_comm (g h : Concat X x₀) :
    of X R n (loopGraph n (g * h)) = of X R n (loopGraph n (h * g)) := by
  rw [← loopGraph_conj (h * g) g, ← mul_assoc g h g, mul_inv_cancel_right]

/-- **The class of a graph reglued from loops at the base point along a permutation of all edges
is the trace monomial of the permutation.** -/
theorem of_regluing_perm [PathConnectedSpace X] {B D : SikoraGraph} {del : Set B.V}
    {J : B.E → B.E → Prop} (ρ : Regluing B D del J) (hdel : ∀ u, u ∈ del)
    (π : Equiv.Perm B.E) (hJ : ∀ e e', J e e' ↔ e' = π e) [IsEmpty B.L] [Fintype B.E]
    (p : B.E → Path x₀ x₀) (hD : D.IsGn n) (m : C(D.Realization, X))
    (hm : ∀ e t, m (D.cellPoint (ρ.strand e) (ρ.param e t)) = p e t) :
    of X R n (Quot.mk _ (GraphRep.mk D hD m)) =
      permTrace (fun g : Concat X x₀ ↦ of X R n (loopGraph n g)) (loopGraph_mul_comm R) π
        fun e ↦ Concat.mk (p e) := by
  classical
  have : IsEmpty D.V := ⟨fun w ↦ (ρ.vert w).2 (hdel _)⟩
  have : IsEmpty D.E := D.isEmpty_E
  let _ : Fintype D.L := Fintype.ofFinite _
  have hjoin : ∀ e, ρ.strand e = ρ.strand (π e) ∧
      (ρ.param e 1 = ρ.param (π e) 0 ∨ ρ.param e 1 = 1 ∧ ρ.param (π e) 0 = 0) := fun e ↦ by
    obtain ⟨h, h' | ⟨-, h1, h0⟩⟩ := ρ.join e (π e) ((hJ _ _).2 rfl)
    · exact ⟨h, Or.inl h'⟩
    · exact ⟨h, Or.inr ⟨h1, h0⟩⟩
  -- the first edge of every loop
  have hfirst : ∀ l : D.L, ∃ e, ρ.strand e = .inr l ∧ ρ.param e 0 = 0 := fun l ↦ by
    rcases ρ.cover (.inr l) 0 with ⟨e, t, he, ht⟩ | ⟨l₀, -⟩
    · obtain rfl := eq_zero_of_strictMono (ρ.mono e) ht
      exact ⟨e, he, ht⟩
    · exact isEmptyElim l₀
  choose e₀ hs₀ hp₀ using hfirst
  have hm0 : ∀ l, m (D.cellPoint (.inr l) 0) = x₀ := fun l ↦ by
    rw [← hs₀ l, ← hp₀ l, hm]
    exact (p _).source
  let q : D.L → Path x₀ x₀ := fun l ↦
    { toFun := fun t ↦ m (D.cellPoint (.inr l) t)
      continuous_toFun := m.continuous.comp (continuous_cellPoint _)
      source' := hm0 l
      target' := (congrArg m (Quot.sound (Glue.loop l))).symm.trans (hm0 l) }
  have hat : GraphRep.mk (n := n) D hD m = GraphRep.atBase D hD isEmptyElim q := by
    refine congrArg (GraphRep.mk _ _) (ContinuousMap.ext fun x ↦ ?_)
    induction x using Quot.ind with
    | mk a =>
      rcases a with v | ⟨e, t⟩ | ⟨l, t⟩
      · exact isEmptyElim v
      · exact isEmptyElim e
      · rfl
  rw [hat, of_atBase_eq_prod R D hD]
  obtain ⟨c, hloop⟩ := exists_curveClass_eq x₀
  let P : D.L → I → Concat X x₀ := fun l s ↦ potential c (q l).toContinuousMap s
  have hP : ∀ l e, ρ.strand e = .inr l →
      P l (ρ.param e 0) * Concat.mk (p e) = P l (ρ.param e 1) := fun l e he ↦ by
    have h : (q l).toContinuousMap.comp ⟨ρ.param e, ρ.cont e⟩ = (p e).toContinuousMap :=
      ContinuousMap.ext fun t ↦ show m (D.cellPoint (.inr l) (ρ.param e t)) = p e t by
        rw [← he, hm]
    rw [← hloop, ← h]
    exact potential_mul_curveClass_comp c (q l).toContinuousMap ⟨ρ.param e, ρ.cont e⟩
  -- once around a loop
  have hround : ∀ l, orbitProd π (fun e ↦ Concat.mk (p e)) (minimalPeriod π (e₀ l)) (e₀ l) =
      Concat.mk (q l) := by
    intro l
    have hstr : ∀ j, ρ.strand (π^[j] (e₀ l)) = .inr l := by
      intro j
      induction j with
      | zero => exact hs₀ l
      | succ j ih => rw [iterate_succ_apply', ← (hjoin _).1]; exact ih
    have hex : ∃ j, ρ.param (π^[j] (e₀ l)) 1 = 1 := by
      by_contra hno
      push Not at hno
      have hmono : StrictMono fun j : ℕ ↦ ρ.param (π^[j] (e₀ l)) 0 := by
        refine strictMono_nat_of_lt_succ fun j ↦ ?_
        obtain ⟨-, h | ⟨h, -⟩⟩ := hjoin (π^[j] (e₀ l))
        · rw [iterate_succ_apply', ← h]
          exact ρ.param_zero_lt_one _
        · exact absurd h (hno j)
      obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite fun j : ℕ ↦ π^[j] (e₀ l)
      exact hne (hmono.injective (congrArg (fun e ↦ ρ.param e 0) hij))
    let J₀ := Nat.find hex
    have hbefore : ∀ j ≤ J₀, P l (ρ.param (π^[j] (e₀ l)) 0) =
        orbitProd π (fun e ↦ Concat.mk (p e)) j (e₀ l) := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [Function.iterate_zero, id, hp₀, orbitProd_zero]
        exact potential_zero c _
      | succ j ih =>
        intro hj
        obtain ⟨-, h | ⟨h, -⟩⟩ := hjoin (π^[j] (e₀ l))
        · rw [iterate_succ_apply', ← h, ← hP l _ (hstr j), ih (Nat.le_of_succ_le hj),
            orbitProd_succ]
        · exact absurd h (Nat.find_min hex hj)
    have hlast : π^[J₀ + 1] (e₀ l) = e₀ l := by
      rw [iterate_succ_apply']
      obtain ⟨hs, h⟩ := hjoin (π^[J₀] (e₀ l))
      have h0 : ρ.param (π (π^[J₀] (e₀ l))) 0 = 0 := by
        rcases h with h | ⟨-, h⟩
        · exact absurd (h.symm.trans (Nat.find_spec hex)) (ρ.param_zero_ne_one _)
        · exact h
      exact ρ.eq_of_param_zero_eq (hs.symm.trans ((hstr J₀).trans (hs₀ l).symm))
        (h0.trans (hp₀ l).symm)
    have hper : minimalPeriod π (e₀ l) = J₀ + 1 := by
      refine le_antisymm (IsPeriodicPt.minimalPeriod_le (Nat.succ_pos _) hlast)
        (not_lt.1 fun hlt ↦ ?_)
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (minimalPeriod_perm_pos π (e₀ l)).ne'
      have hret : π^[j + 1] (e₀ l) = e₀ l :=
        (congrArg (fun k ↦ π^[k] (e₀ l)) hj.symm).trans iterate_minimalPeriod
      rw [hj] at hlt
      obtain ⟨-, h | ⟨h, -⟩⟩ := hjoin (π^[j] (e₀ l))
      · rw [← iterate_succ_apply' π j, hret, hp₀] at h
        exact ρ.param_one_ne_zero _ h
      · exact Nat.find_min hex (by omega) h
    rw [hper, orbitProd_succ, ← hbefore J₀ le_rfl, hP l _ (hstr J₀), Nat.find_spec hex]
    exact (potential_one c _).trans (hloop (q l))
  -- the loops are the cycles
  let F : D.L → Cycles π := fun l ↦ ⟦e₀ l⟧
  have hsame : ∀ a b, π.SameCycle a b → ρ.strand a = ρ.strand b := fun a b h ↦ by
    obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_iterate π a b).1 h
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', ← (hjoin _).1]
      exact ih ⟨k, by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
  have hF : Bijective F := by
    constructor
    · intro l l' h
      have h' := hsame _ _ (Quotient.exact h)
      rw [hs₀, hs₀] at h'
      exact Sum.inr_injective h'
    · intro c
      induction c using Quotient.inductionOn with
      | h e =>
        rcases hse : ρ.strand e with a | l
        · exact isEmptyElim a
        · refine ⟨l, Quotient.sound ?_⟩
          have h : Relation.EqvGen J (e₀ l) e := ρ.eqv _ _ ((hs₀ l).trans hse.symm)
          refine (?_ : ∀ a b, Relation.EqvGen J a b → π.SameCycle a b) _ _ h
          intro a b hab
          induction hab with
          | rel a b h => rw [(hJ a b).1 h]; exact ⟨1, by simp⟩
          | refl a => exact Equiv.Perm.SameCycle.refl π a
          | symm a b _ ih => exact ih.symm
          | trans a b d _ _ ih ih' => exact ih.trans ih'
  unfold permTrace
  refine Fintype.prod_bijective F hF _ _ fun l ↦ ?_
  exact (congrArg (fun g ↦ of X R n (loopGraph n g)) (hround l)).symm

end GraphSkeinAlgebra

end Skein
