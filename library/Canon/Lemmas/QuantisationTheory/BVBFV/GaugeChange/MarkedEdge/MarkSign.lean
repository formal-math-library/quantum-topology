/-
The sign of a graph with one form of another degree among its factors.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Basic
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.DataSign
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FactorOrder
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.Differential

/-!
# Rearranging a product with a marked factor

In place of one factor of a graph stands a form of one degree less, with the sign of the degrees
of the factors before it.  In any order of the factors given by keys this is the sign of the graph
in that order times the sign of the degrees before the mark in that order.

## Main results

* `QuantisationTheory.BVBFV.sortingSign_keyed_lower`: the sign of sorting with one degree lowered.
* `QuantisationTheory.BVBFV.graphSign_eq_sortingSign`: the sign of a graph by an order of factors.
* `QuantisationTheory.BVBFV.graphSign_mul_wedgeValue_set`: **the product with the mark in any
  order.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {J α : Type*} [LinearOrder α]

/-- With the degree of one item lowered by one, the sign of sorting changes by the degrees before
it and the degrees of lower key. -/
theorem sortingSign_keyed_lower [DecidableEq J] (deg : J → ℤ) (g : J → α) {pre post : List J}
    {a : J} (hne : ∀ b ∈ pre ++ post, b ≠ a) (hg : ∀ b ∈ pre, g b ≠ g a) :
    sortingSign (keyed (update deg a (deg a - 1)) g (pre ++ a :: post)) *
        (pre.map deg).sum.negOnePow =
      sortingSign (keyed deg g (pre ++ a :: post)) *
        (((pre ++ post).filter fun b => g b < g a).map deg).sum.negOnePow := by
  have hrest : ∀ L : List J, (∀ b ∈ L, b ≠ a) →
      keyed (update deg a (deg a - 1)) g L = keyed deg g L := fun L hL =>
    List.map_congr_left fun b hb => by rw [update_of_ne (hL b hb)]
  have hsplit : ∀ d : J → ℤ, sortingSign (keyed d g (pre ++ a :: post)) =
      (d a * (pre.map d).sum).negOnePow * (sortingSign (keyed d g (pre ++ post)) *
        (d a * (((pre ++ post).filter fun b => g b < g a).map d).sum).negOnePow) := fun d => by
    rw [keyed, List.map_append, List.map_cons, sortingSign_move_front _ _ _ fun y hy => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      exact hg b hb]
    rw [List.cons_append, sortingSign_cons, ← List.map_append]
    simp [crossParity, degreeTotal, List.filter_map, Function.comp_def]
  have hsum : ∀ L : List J, (∀ b ∈ L, b ≠ a) →
      (L.map (update deg a (deg a - 1))).sum = (L.map deg).sum := fun L hL =>
    congrArg List.sum (List.map_congr_left fun b hb => update_of_ne (hL b hb) _ _)
  rw [hsplit, hsplit, hrest _ hne, update_self,
    hsum _ fun b hb => hne b (List.mem_append_left _ hb),
    hsum _ fun b hb => hne b (List.mem_of_mem_filter hb)]
  set P := (pre.map deg).sum
  set S := (((pre ++ post).filter fun b => g b < g a).map deg).sum
  set s := sortingSign (keyed deg g (pre ++ post))
  rw [mul_left_comm _ s, mul_assoc s, mul_left_comm _ s, mul_assoc s, ← Int.negOnePow_add,
    ← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add]
  congr 1
  rw [Int.negOnePow_eq_iff]
  exact ⟨-S, by ring⟩

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
  {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The sign of a graph is that of another order of its factors, times the sign of sorting the
degrees of their forms into it. -/
theorem graphSign_eq_sortingSign (hP : IsGraph V G τ l P) (hdeg : ∀ r, G.deg r ≤ n + 1)
    (f : GraphSlot V G τ l → α) {L : List (GraphSlot V G τ l)}
    (hL : L.Perm (graphSlots V G τ l P))
    (hf : (L.flatMap (slotBlock P)).Pairwise fun s s' => f s < f s')
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N) :
    graphSign P = sortingSign (keyed slotItemDegree f (actionSlots V G τ l)) *
      dataSign (configurationDimension n k (boundaryCount G l) : ℤ) (L.map (slotData P)) *
        sortingSign (keyed (fun s => (slotDegree P s : ℤ)) f (graphSlots V G τ l P)) := by
  set L₀ := graphSlots V G τ l P with hL₀
  have h0 := flatMap_slotBlock_perm hP
  have hfull : ((L₀.flatMap (slotBlock P)).map f).Nodup :=
    ((hL.flatMap_right _).map f).nodup_iff.1 (List.pairwise_map.2 (hf.imp ne_of_lt))
  have e1 := sortingSign_perm slotItemDegree (f := f) (g := slotKey (HalfEdge.rank P)) h0.symm
    ((h0.map f).nodup_iff.1 hfull)
    ((h0.map _).nodup_iff.1 (List.pairwise_map.2 ((pairwise_slotKey_rank hP).imp ne_of_lt)))
    ((pairwise_slotKey_rank hP).imp fun h => h.le)
  obtain ⟨hin, hout⟩ := List.pairwise_flatMap.1 hf
  have hself : ∀ s, s ∈ slotBlock P s := fun s => by
    rcases s with v | h <;> simp [slotBlock]
  have hLf : L.Pairwise fun s s' => f s < f s' :=
    hout.imp fun {s s'} h => h s (hself s) s' (hself s')
  have hg : (L₀.map f).Nodup :=
    (hL.map f).nodup_iff.1 (List.pairwise_map.2 (hLf.imp ne_of_lt))
  have hblocks : ∀ s ∈ L₀, ∀ s' ∈ L₀, f s < f s' → ∀ z ∈ keyed slotItemDegree f (slotBlock P s),
      ∀ z' ∈ keyed slotItemDegree f (slotBlock P s'), z.2 < z'.2 := by
    intro s hs s' hs' hlt
    let R : GraphSlot V G τ l → GraphSlot V G τ l → Prop := fun a b =>
      f a < f b → ∀ z ∈ slotBlock P a, ∀ z' ∈ slotBlock P b, f z < f z'
    have hR : R s s' := by
      have hsym : L.Pairwise fun a b => R a b ∧ R b a := hout.imp fun {a b} h =>
        ⟨fun _ => h, fun hba => absurd (h a (hself a) b (hself b)) hba.not_gt⟩
      have : Std.Symm fun a b => R a b ∧ R b a := ⟨fun _ _ h => h.symm⟩
      exact (hsym.forall (hL.mem_iff.2 hs) (hL.mem_iff.2 hs') fun h => hlt.ne (congrArg f h)).1
    intro z hz z' hz'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hz'
    exact hR hlt a ha a' ha'
  have e2 := sortingSign_flatMap (fun s => keyed slotItemDegree f (slotBlock P s)) f L₀ hg hblocks
  rw [List.prod_eq_one (fun z hz => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hz
      exact sortingSign_eq_one (List.pairwise_map.2 ((hin s (hL.mem_iff.2 hs)).imp fun h => h.le))),
    mul_one, sortingSign_congr_degree (deg' := fun s => factorDegree (slotFactor P x y s)) f L₀
      (fun s hs => degreeTotal_slotBlock hP hdeg x y hs f)] at e2
  rw [show (L₀.flatMap fun s => keyed slotItemDegree f (slotBlock P s)) =
    keyed slotItemDegree f (L₀.flatMap (slotBlock P)) from List.map_flatMap.symm] at e2
  have e3 := parameterSign_mul_sortingSign_perm (slotFactor P x y) f
    (configurationDimension n k (boundaryCount G l)) hL.symm hg (nodup_slotPositions hP)
  rw [sortingSign_eq_one (l := keyed (fun s => factorDegree (slotFactor P x y s)) f L)
      (List.pairwise_map.2 (hLf.imp fun h => h.le)),
    sortingSign_eq_one (l := keyed (fun s => ((slotFactor P x y s).1.1 : ℤ)) f L)
      (List.pairwise_map.2 (hLf.imp fun h => h.le)), mul_one, mul_one,
    parameterSign_eq_dataSign, parameterSign_eq_dataSign, List.map_map, List.map_map] at e3
  have hfd : factorData ∘ slotFactor P x y = slotData P := rfl
  rw [hfd] at e3
  rw [e1, e2, graphSign, actionOrder_eq_keyed, ← e3, ← hL₀]
  change _ = _ * (_ * _ * sortingSign (keyed (fun s => (slotDegree P s : ℤ)) f L₀)) *
    sortingSign (keyed (fun s => (slotDegree P s : ℤ)) f L₀)
  generalize sortingSign (keyed (fun s => (slotDegree P s : ℤ)) f L₀) = T
  generalize sortingSign (keyed (fun s => factorDegree (slotFactor P x y s)) f L₀) = U
  generalize sortingSign (keyed slotItemDegree (slotKey (HalfEdge.rank P)) _) = A
  generalize dataSign _ (L₀.map (slotData P)) = B
  have hsq : ∀ A B U T : ℤˣ, A * B = A * U * (B * U * T) * T := fun A B U T => by
    rcases Int.units_eq_one_or U with rfl | rfl <;> rcases Int.units_eq_one_or T with rfl | rfl <;>
      simp
  exact hsq _ _ _ _

open Classical in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The product with a mark, with the sign of the degrees before it, in any order of the
factors.** -/
theorem graphSign_mul_wedgeValue_set (hP : IsGraph V G τ l P) (hdeg : ∀ r, G.deg r ≤ n + 1)
    (f : GraphSlot V G τ l → α) {pre post : List (GraphSlot V G τ l)} {a : GraphSlot V G τ l}
    (hL : (pre ++ a :: post).Perm (graphSlots V G τ l P))
    (hf : ((pre ++ a :: post).flatMap (slotBlock P)).Pairwise fun s s' => f s < f s')
    {i : Fin (graphSlots V G τ l P).length} (hi : (graphSlots V G τ l P).get i = a)
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    (b : HomForm (ConfigurationVector n k (boundaryCount G l))) (hb : b.1 + 1 = slotDegree P a)
    {N' : ℕ} (w : Fin N' → ConfigurationVector n k (boundaryCount G l)) :
    signValue (graphSign P) * (-1) ^ slotDegreeSum P ((graphSlots V G τ l P).take i) *
        wedgeValue (((graphSlots V G τ l P).map (slotHom P x y)).set i b) w =
      signValue (sortingSign (keyed slotItemDegree f (actionSlots V G τ l)) *
          dataSign (configurationDimension n k (boundaryCount G l) : ℤ)
            ((pre ++ a :: post).map (slotData P))) * (-1) ^ slotDegreeSum P pre *
        wedgeValue ((pre ++ a :: post).map (update (slotHom P x y) a b)) w := by
  have hnd₀ : (graphSlots V G τ l P).Nodup := nodup_graphSlots P
  obtain ⟨-, hout⟩ := List.pairwise_flatMap.1 hf
  have hself : ∀ s, s ∈ slotBlock P s := fun s => by
    rcases s with v | h <;> simp [slotBlock]
  have hLf : (pre ++ a :: post).Pairwise fun s s' => f s < f s' :=
    hout.imp fun {s s'} h => h s (hself s) s' (hself s')
  have hkeys : ((graphSlots V G τ l P).map f).Nodup :=
    (hL.map f).nodup_iff.1 (List.pairwise_map.2 (hLf.imp ne_of_lt))
  -- the products
  set pre₀ := (graphSlots V G τ l P).take i
  set post₀ := (graphSlots V G τ l P).drop (i + 1)
  have hsplit : (graphSlots V G τ l P) = pre₀ ++ a :: post₀ := by
    rw [← hi]
    exact ((congrArg ((graphSlots V G τ l P).take i ++ ·)
      (List.drop_eq_getElem_cons i.2).symm).trans (List.take_append_drop _ _)).symm
  have hnd : (a :: (pre₀ ++ post₀)).Nodup := (List.perm_middle.nodup_iff).1 (hsplit ▸ hnd₀)
  have hne : ∀ c ∈ pre₀ ++ post₀, c ≠ a := fun c hc h => (List.nodup_cons.1 hnd).1 (h ▸ hc)
  have hset : ((graphSlots V G τ l P).map (slotHom P x y)).set i b =
      (graphSlots V G τ l P).map (update (slotHom P x y) a b) := by
    have hmap : ∀ M' : List (GraphSlot V G τ l), (∀ c ∈ M', c ∈ pre₀ ++ post₀) →
        M'.map (update (slotHom P x y) a b) = M'.map (slotHom P x y) := fun M' hM =>
      List.map_congr_left fun c hc => update_of_ne (hne c (hM c hc)) _ _
    conv_rhs => rw [hsplit, List.map_append, List.map_cons, update_self,
      hmap _ fun c hc => List.mem_append_left _ hc, hmap _ fun c hc => List.mem_append_right _ hc,
      List.map_take, List.map_drop]
    rw [List.set_eq_take_append_cons_drop, if_pos (by simp)]
  have hperm := wedgeValue_perm (update (slotHom P x y) a b) (g := f) hL.symm hkeys w
  set d : GraphSlot V G τ l → ℤ := fun s => (slotDegree P s : ℤ)
  have hd : ∀ s, ((update (slotHom P x y) a b s).1 : ℤ) = update d a (d a - 1) s := fun s => by
    rcases eq_or_ne s a with rfl | h
    · simp only [update_self, d]; omega
    · simp only [update_of_ne h]; rfl
  have hsorted : ∀ d' : GraphSlot V G τ l → ℤ,
      sortingSign (keyed d' f (pre ++ a :: post)) = 1 := fun d' =>
    sortingSign_eq_one (List.pairwise_map.2 (hLf.imp fun h => h.le))
  simp only [keyed, hd] at hperm
  rw [hsorted, show signValue 1 = 1 by simp [signValue], one_mul] at hperm
  -- the signs
  have hlow := sortingSign_keyed_lower d f (pre := pre₀) (post := post₀) (a := a) hne fun c hc he =>
    hne c (List.mem_append_left _ hc)
      (List.inj_on_of_nodup_map hkeys (by simp [hsplit, hc]) (by simp [hsplit]) he)
  rw [← hsplit] at hlow
  have hfilter : (((pre₀ ++ post₀).filter fun c => f c < f a).map d).sum = (pre.map d).sum := by
    have hp : (pre₀ ++ post₀).Perm (pre ++ post) := by
      refine List.Perm.cons_inv (a := a) ?_
      refine (List.perm_middle.symm.trans ?_).trans List.perm_middle
      exact hsplit ▸ hL.symm
    rw [((hp.filter _).map d).sum_eq, List.filter_append]
    obtain ⟨-, hap, hall⟩ := List.pairwise_append.1 hLf
    rw [List.filter_eq_self.2 fun c hc => by simpa using hall c hc a List.mem_cons_self,
      List.filter_eq_nil_iff.2 fun c hc => by
        simpa using ((List.pairwise_cons.1 hap).1 c hc).le, List.append_nil]
  have hpow : ∀ (M' : List (GraphSlot V G τ l)),
      (-1 : ℝ) ^ slotDegreeSum P M' = signValue ((M'.map d).sum.negOnePow) := fun M' => by
    rw [← signValue_negOnePow]
    congr 2
    simp [slotDegreeSum, d, Nat.cast_list_sum, Function.comp_def]
  rw [hfilter] at hlow
  rw [hset, hpow, hpow, ← hperm,
    graphSign_eq_sortingSign hP hdeg f hL hf x y]
  set A := sortingSign (keyed slotItemDegree f (actionSlots V G τ l)) *
    dataSign (configurationDimension n k (boundaryCount G l) : ℤ)
      ((pre ++ a :: post).map (slotData P))
  set W := wedgeValue ((graphSlots V G τ l P).map (update (slotHom P x y) a b)) w
  have hlow' := congrArg signValue hlow
  simp only [signValue_mul, keyed] at hlow' ⊢
  set S := signValue (sortingSign ((graphSlots V G τ l P).map fun s => (d s, f s)))
  set T := signValue
    (sortingSign ((graphSlots V G τ l P).map fun s => (update d a (d a - 1) s, f s)))
  set p₀ := signValue ((pre₀.map d).sum.negOnePow)
  set p := signValue ((pre.map d).sum.negOnePow)
  linear_combination (signValue A * W * S * T) * hlow' -
    (signValue A * W * S * p₀) * signValue_mul_self (sortingSign
      ((graphSlots V G τ l P).map fun s => (update d a (d a - 1) s, f s))) +
    (signValue A * W * T * p) * signValue_mul_self (sortingSign
      ((graphSlots V G τ l P).map fun s => (d s, f s)))

end QuantisationTheory.BVBFV
