/-
A closed walk in a simply connected flag surface bounds finitely many cells.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Cochain
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Finite even families of crossings bound finitely many cells

The chain of a walk counts modulo two how often it crosses each side.  Let finitely many ends of
crossings be given in pairs, the two ends of a pair on the two flags of one side, and let every
flag have an even number of them, as finitely many closed curves across the sides have.  In a
simply connected flag surface, finite or not, they cross the sides as the boundary of finitely
many cells does: there is a weight on the cells, zero on all but finitely many, whose two values
at the ends of a side add up to the count.  The reason is that the sides, taken modulo the walks
round points, are a cochain, so differences of a potential.

## Main results

* `NormalSurfaces.Haken.IsFlipSimplyConnected.exists_potential`: cochains have potentials.
* `NormalSurfaces.Haken.exists_cellWeight_of_mem_closure`: walks round points bound cells.
* `NormalSurfaces.Haken.exists_cellWeight_of_even`: an even family bounds finitely many cells.
-/

open Equiv

namespace NormalSurfaces.Haken

variable {X : Type} (L : Fin 3 → Perm X)

/-- The two flags of a side. -/
noncomputable def stepChain (k : Fin 3) (x : X) : Fin 3 × X →₀ ZMod 2 :=
  Finsupp.single (k, x) 1 + Finsupp.single (k, L k x) 1

/-- The sides that a walk crosses, counted modulo two. -/
noncomputable def walkChain : X → List (Fin 3) → (Fin 3 × X →₀ ZMod 2)
  | _, [] => 0
  | x, k :: l => stepChain L k x + walkChain (L k x) l

/-- The chains of the walks round a point. -/
def roundChains : Set (Fin 3 × X →₀ ZMod 2) :=
  {c | ∃ x i j n, i ≠ j ∧ flipEnd L x (roundList i j n) = x ∧
    c = walkChain L x (roundList i j n)}

private theorem flipValue_ofAdd (x : X) (l : List (Fin 3)) :
    flipValue L (fun k y => Multiplicative.ofAdd
        (stepChain L k y : (Fin 3 × X →₀ ZMod 2) ⧸ AddSubgroup.closure (roundChains L))) x l =
      Multiplicative.ofAdd
        (walkChain L x l : (Fin 3 × X →₀ ZMod 2) ⧸ AddSubgroup.closure (roundChains L)) := by
  induction l generalizing x with
  | nil => simp [flipValue, walkChain]
  | cons k l ih => simp [flipValue, walkChain, ih, ofAdd_add]

/-- **A cochain of a simply connected flag surface has a potential.** -/
theorem IsFlipSimplyConnected.exists_potential {L : Fin 3 → Perm X}
    (hsc : IsFlipSimplyConnected L) (hL : ∀ k, Function.Involutive (L k)) {H : Type} [Group H]
    (c : FlipCochain L H) : ∃ R : X → H, ∀ k x, R (L k x) = R x * c.val k x := by
  have hback := exists_flipEnd_back hL
  let S : Setoid X :=
    ⟨fun x y => ∃ l, flipEnd L x l = y, fun x => ⟨[], rfl⟩,
      fun {x y} ⟨l, hl⟩ => hl ▸ hback x l,
      fun {x y z} ⟨l, hl⟩ ⟨m, hm⟩ => ⟨l ++ m, by rw [flipEnd_append, hl, hm]⟩⟩
  let base : X → X := fun y => (Quotient.mk S y).out
  have hex : ∀ y, ∃ l, flipEnd L (base y) l = y := fun y => Quotient.mk_out (s := S) y
  choose path hpath using hex
  refine ⟨fun y => c.value (base y) (path y), fun k y => ?_⟩
  have hb : base (L k y) = base y :=
    congrArg Quotient.out (Quotient.sound (s := S) (Setoid.symm' S ⟨[k], rfl⟩))
  obtain ⟨m, hm⟩ := hback (base y) (path (L k y))
  rw [← hb, hpath (L k y)] at hm
  have h1 := hsc H c (base y) (path (L k y) ++ m)
    (by rw [flipEnd_append, ← hb, hpath, hm])
  have h2 := hsc H c (base y) (path y ++ [k] ++ m)
    (by rw [flipEnd_append, flipEnd_append, hpath, ← hb]; exact hm)
  simp only [FlipCochain.value, flipValue_append, flipEnd_append, hpath, flipEnd_cons,
    flipEnd_nil, flipValue, mul_one] at h1 h2
  rw [← hb, hpath (L k y)] at h1
  show c.value (base (L k y)) (path (L k y)) = _
  rw [eq_comm, ← mul_left_inj (a := flipValue L c.val (L k y) m)]
  exact (h2.trans h1.symm)

/-- **An even family is a sum of walks round points.** -/
private theorem sum_single_mem_closure (hL : ∀ k, Function.Involutive (L k))
    (hsc : IsFlipSimplyConnected L) {ι : Type*} (s : Finset ι) (side : ι → Fin 3) (flag : ι → X)
    (e : ι → ι) (hmem : ∀ i ∈ s, e i ∈ s) (hinv : ∀ i ∈ s, e (e i) = i)
    (hne : ∀ i ∈ s, e i ≠ i) (hside : ∀ i ∈ s, side (e i) = side i)
    (hflag : ∀ i ∈ s, flag (e i) = L (side i) (flag i))
    (heven : ∑ i ∈ s, Finsupp.single (flag i) (1 : ZMod 2) = 0) :
    ∑ i ∈ s, Finsupp.single (side i, flag i) (1 : ZMod 2) ∈
      AddSubgroup.closure (roundChains L) := by
  classical
  let Q := (Fin 3 × X →₀ ZMod 2) ⧸ AddSubgroup.closure (roundChains L)
  let : AddCommGroup Q := QuotientAddGroup.Quotient.addCommGroup _
  have htwo : ∀ q : Q, q + q = 0 := fun q => by
    induction q using QuotientAddGroup.induction_on with
    | _ c => rw [← QuotientAddGroup.mk_add, show c + c = 0 from
        Finsupp.ext fun a => CharTwo.add_self_eq_zero _]; rfl
  let c : FlipCochain L (Multiplicative Q) :=
    { val := fun k y => Multiplicative.ofAdd (stepChain L k y : _)
      val_flip := fun k y => by
        refine eq_inv_of_mul_eq_one_left ?_
        have : stepChain L k (L k y) = stepChain L k y := by
          rw [stepChain, hL k y, add_comm]
          rfl
        rw [← ofAdd_add, this, htwo]
        rfl
      round := fun i j y n hij hn => by
        rw [flipValue_ofAdd, (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure
          (show walkChain L y (roundList i j n) ∈ roundChains L from
            ⟨y, i, j, n, hij, hn, rfl⟩))]
        rfl }
  obtain ⟨R, hR⟩ := hsc.exists_potential hL c
  let f : X → ZMod 2 →+ Q := fun y => ZMod.lift 2
    ⟨zmultiplesHom Q (R y).toAdd, by simp [two_zsmul, htwo]⟩
  have hf : ∀ y, f y 1 = (R y).toAdd := fun y => by
    show ZMod.lift 2 _ ((1 : ℤ) : ZMod 2) = _
    rw [ZMod.lift_coe]
    simp
  have key : ∀ t : Finset ι, t ⊆ s → (∀ i ∈ t, e i ∈ t) →
      ((∑ i ∈ t, Finsupp.single (side i, flag i) (1 : ZMod 2) : _) : Q) =
        ∑ i ∈ t, (R (flag i)).toAdd := by
    intro t
    induction t using Finset.strongInduction with
    | _ t ih =>
      intro hts ht
      rcases t.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · simp
      have hi' := hts hi
      have hp : ({i, e i} : Finset ι) ⊆ t := by
        simp [Finset.insert_subset_iff, hi, ht i hi]
      have hsmall := ih (t \ {i, e i}) (Finset.sdiff_ssubset hp (Finset.insert_nonempty _ _))
        (Finset.sdiff_subset.trans hts) fun j hj => by
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj ⊢
          refine ⟨ht j hj.1, fun h => hj.2.2 ?_, fun h => hj.2.1 ?_⟩
          · rw [← h, hinv j (hts hj.1)]
          · rw [← hinv j (hts hj.1), h, hinv i hi']
      rw [← Finset.sum_sdiff hp, ← Finset.sum_sdiff hp (f := fun i => (R (flag i)).toAdd),
        QuotientAddGroup.mk_add, hsmall, Finset.sum_pair (hne i hi').symm,
        Finset.sum_pair (hne i hi').symm, hside i hi', hflag i hi', hR]
      congr 1
      show ((stepChain L (side i) (flag i) : _) : Q) = _
      simp only [c, toAdd_mul, toAdd_ofAdd]
      rw [← add_assoc, htwo, zero_add]
  refine (QuotientAddGroup.eq_zero_iff _).1 ((key s subset_rfl hmem).trans ?_)
  have h0 := congrArg (Finsupp.liftAddHom f) heven
  rw [map_sum, map_zero] at h0
  simpa [hf] using h0

private theorem flipEnd_roundList (x : X) (i j : Fin 3) (n : ℕ) :
    flipEnd L x (roundList i j n) = (L j ∘ L i)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [roundList, ih, Function.iterate_succ_apply]

private theorem walkChain_roundList (x : X) (i j : Fin 3) (n : ℕ) :
    walkChain L x (roundList i j n) = ∑ a ∈ Finset.range n,
      (stepChain L i ((L j ∘ L i)^[a] x) +
        stepChain L j (L i ((L j ∘ L i)^[a] x))) := by
  induction n generalizing x with
  | zero => simp [roundList, walkChain]
  | succ n ih =>
    rw [Finset.sum_range_succ', roundList, walkChain, walkChain, ih]
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, Function.comp_apply]
    ac_rfl

/-- The other two of three. -/
private theorem exists_third : ∀ i j : Fin 3, i ≠ j → ∃ m, ∀ k, k = m ↔ k ≠ i ∧ k ≠ j := by
  decide

/-- **A sum of walks round points bounds finitely many cells.** The cell `m` at a flag is the one
round which the two flips other than `m` turn. -/
theorem exists_cellWeight_of_mem_closure (hL : ∀ k, Function.Involutive (L k))
    {c : Fin 3 × X →₀ ZMod 2} (hc : c ∈ AddSubgroup.closure (roundChains L)) :
    ∃ w : Fin 3 → (X →₀ ZMod 2),
      (∀ m k, k ≠ m → ∀ y, w m (L k y) = w m y) ∧
        ∀ k y, c (k, y) = ∑ m ∈ Finset.univ.erase k, w m y := by
  classical
  induction hc using AddSubgroup.closure_induction with
  | zero => exact ⟨0, by simp, by simp⟩
  | add c d _ _ ihc ihd =>
    obtain ⟨v, hv, hvc⟩ := ihc
    obtain ⟨w, hw, hwd⟩ := ihd
    exact ⟨v + w, fun m k hk y => by simp [hv m k hk, hw m k hk],
      fun k y => by simp [hvc, hwd, Finset.sum_add_distrib]⟩
  | neg c _ ih =>
    obtain ⟨v, hv, hvc⟩ := ih
    exact ⟨-v, fun m k hk y => by simp [hv m k hk], fun k y => by
      rw [Finsupp.neg_apply, hvc, ← Finset.sum_neg_distrib]
      rfl⟩
  | mem c hc =>
    obtain ⟨x, i, j, n, hij, he, rfl⟩ := hc
    obtain ⟨m₀, hm₀⟩ := exists_third i j hij
    rw [flipEnd_roundList] at he
    set T := L j ∘ L i with hT
    let c : X →₀ ZMod 2 :=
      ∑ a ∈ Finset.range n, (Finsupp.single (T^[a] x) 1 + Finsupp.single (L i (T^[a] x)) 1)
    have hi := hL i
    have hj := hL j
    have hshift : ∀ y, ∑ a ∈ Finset.range n, Finsupp.single (T^[a + 1] x) (1 : ZMod 2) y =
        ∑ a ∈ Finset.range n, Finsupp.single (T^[a] x) (1 : ZMod 2) y := fun y =>
      add_right_cancel ((Finset.sum_range_succ' _ _).symm.trans
        ((Finset.sum_range_succ (fun a => Finsupp.single (T^[a] x) (1 : ZMod 2) y) n).trans
          (by rw [he]; simp)))
    have happ : ∀ y, c y = ∑ a ∈ Finset.range n, Finsupp.single (T^[a] x) (1 : ZMod 2) y +
        ∑ a ∈ Finset.range n, Finsupp.single (L i (T^[a] x)) (1 : ZMod 2) y := fun y => by
      simp [c, Finset.sum_add_distrib]
    have hci : ∀ y, c (L i y) = c y := fun y => by
      rw [happ, happ, add_comm]
      congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_
      · simp [Finsupp.single_apply, hi.injective.eq_iff]
      · simp [Finsupp.single_apply, hi.eq_iff]
    have hcj : ∀ y, c (L j y) = c y := fun y => by
      rw [happ, happ, add_comm, ← hshift (L j y), ← hshift y, add_comm]
      rw [add_comm (∑ a ∈ Finset.range n, Finsupp.single (T^[a + 1] x) (1 : ZMod 2) y)]
      congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_
      · simp [Finsupp.single_apply, Function.iterate_succ_apply', hT, hj.injective.eq_iff]
      · simp [Finsupp.single_apply, Function.iterate_succ_apply', hT, hj.eq_iff]
    refine ⟨Pi.single m₀ c, fun m k hk y => ?_, fun k y => ?_⟩
    · by_cases hm : m = m₀
      · subst hm
        rcases em (k = i) with rfl | hki
        · simpa using hci y
        · obtain rfl : k = j := by_contra fun hkj => hk ((hm₀ k).2 ⟨hki, hkj⟩)
          simpa using hcj y
      · simp [hm]
    · rw [walkChain_roundList]
      have hsum : ∑ m ∈ Finset.univ.erase k,
          (Pi.single m₀ c : Fin 3 → X →₀ ZMod 2) m y =
            if k = m₀ then 0 else c y := by
        split_ifs with hk
        · subst hk
          exact Finset.sum_eq_zero fun m hm => by simp [Finset.ne_of_mem_erase hm]
        · rw [Finset.sum_eq_single m₀ (fun m _ hm => by simp [hm]) fun hne =>
            absurd (Finset.mem_erase.2 ⟨Ne.symm hk, Finset.mem_univ _⟩) hne]
          simp
      rw [hsum]
      simp only [stepChain, Finsupp.finsetSum_apply, Finsupp.add_apply, ← hT]
      rcases em (k = m₀) with rfl | hk
      · obtain ⟨hki, hkj⟩ := (hm₀ k).1 rfl
        simp [hki.symm, hkj.symm]
      · rw [if_neg hk, happ, ← Finset.sum_add_distrib]
        rcases em (k = i) with rfl | hki
        · simp [Finsupp.single_apply, hij.symm]
        · obtain rfl : k = j := by_contra fun hkj => hk ((hm₀ k).2 ⟨hki, hkj⟩)
          have h0 : ∀ z, Finsupp.single (i, z) (1 : ZMod 2) (k, y) = 0 := fun z => by simp [hij]
          have h1 : ∀ z, Finsupp.single (k, z) (1 : ZMod 2) (k, y) = Finsupp.single z 1 y :=
            fun z => by simp [Finsupp.single_apply]
          have h2 : ∀ a, L k (L i (T^[a] x)) = T^[a + 1] x := fun a => by
            rw [Function.iterate_succ_apply', hT]
            rfl
          simp only [h0, h1, h2, add_zero, zero_add, Finset.sum_add_distrib]
          rw [hshift, add_comm]

/-- **An even family bounds finitely many cells.** The cell `m` at a flag is the one round which
the two flips other than `m` turn. -/
theorem exists_cellWeight_of_even (hL : ∀ k, Function.Involutive (L k))
    (hsc : IsFlipSimplyConnected L) {ι : Type*} (s : Finset ι) (side : ι → Fin 3) (flag : ι → X)
    (e : ι → ι) (hmem : ∀ i ∈ s, e i ∈ s) (hinv : ∀ i ∈ s, e (e i) = i)
    (hne : ∀ i ∈ s, e i ≠ i) (hside : ∀ i ∈ s, side (e i) = side i)
    (hflag : ∀ i ∈ s, flag (e i) = L (side i) (flag i))
    (heven : ∑ i ∈ s, Finsupp.single (flag i) (1 : ZMod 2) = 0) :
    ∃ w : Fin 3 → (X →₀ ZMod 2),
      (∀ m k, k ≠ m → ∀ y, w m (L k y) = w m y) ∧
        ∀ k y, (∑ i ∈ s, Finsupp.single (side i, flag i) (1 : ZMod 2)) (k, y) =
          ∑ m ∈ Finset.univ.erase k, w m y := by
  exact exists_cellWeight_of_mem_closure L hL
    (sum_single_mem_closure L hL hsc s side flag e hmem hinv hne hside hflag heven)

end NormalSurfaces.Haken
