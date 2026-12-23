/-
Joinings of insertions with their external ones listed.
-/
import Canon.Lemmas.StatementNotions.BVBFV.FaceSum

/-!
# Joinings with listed external insertions

The sum over joinings `StatementNotions.BVBFV.joiningSum` labels the external insertions by the
letters of a word.  It is a sum over joinings together with the list of their external
insertions.  In dimension three, where all fields are odd, an edge taken out of such a joining
becomes the last two insertions of the list, at the cost of a factor `-i ħ`.

## Main definitions

* `StatementNotions.BVBFV.Enumerates`: a list of the elements with a property.
* `StatementNotions.BVBFV.joiningWeight`: the weight of a joining.
* `StatementNotions.BVBFV.IsLabelled`: a joining with its external insertions.

## Main results

* `StatementNotions.BVBFV.joiningSum_eq`: the sum over joinings.
* `StatementNotions.BVBFV.sum_labelled_eraseIdx`: **an edge taken out.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Lists

variable {I : Type*}

/-- Moving two neighbours of even total degree costs nothing. -/
theorem sortingSign_keyed_of_pair (deg : I → ℤ) {L : List I} (hL : L.Nodup) {a b : I} (ha : a ∈ L)
    (hb : b ∈ L) (hdeg : Even (deg a + deg b)) {f g : I → ℕ}
    (hfg : ∀ x ∈ L, x ≠ a → x ≠ b → f x = g x ∧ (f x < f a ∨ f b < f x) ∧ (g x < g a ∨ g b < g x))
    (hf : f b = f a + 1) (hg : g b = g a + 1) :
    sortingSign (keyed deg f L) = sortingSign (keyed deg g L) := by
  have hab : b ≠ a := fun h => by rw [h] at hf; omega
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem ha
  have hb' : b ∈ pre ++ post := by simpa [hab] using hb
  obtain ⟨pre', post', hR⟩ := List.append_of_mem hb'
  have hperm : (pre ++ a :: post).Perm (b :: a :: (pre' ++ post')) := by
    refine (List.perm_middle.trans (List.Perm.cons a ?_)).trans (List.Perm.swap b a _)
    rw [hR]
    exact List.perm_middle
  have hnd := hperm.nodup hL
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  have hne : ∀ x ∈ pre' ++ post', x ∈ pre ++ a :: post ∧ x ≠ a ∧ x ≠ b := fun x hx =>
    ⟨hperm.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)),
      fun h => hnd.2.1 (h ▸ hx), fun h => hnd.1.2 (h ▸ hx)⟩
  have key : ∀ f : I → ℕ, f b = f a + 1 →
      (∀ x ∈ pre' ++ post', f x < f a ∨ f b < f x) →
      sortingSign (keyed deg f (pre ++ a :: post)) =
        (deg a * (pre.map deg).sum).negOnePow * ((deg b * (deg a + (pre'.map deg).sum)).negOnePow *
          (sortingSign (keyed deg f (pre' ++ post')) * (deg b * deg a).negOnePow)) := by
    intro f hf hx
    have hx' : ∀ x ∈ pre ++ post, f x ≠ f a := fun x h => by
      rw [hR, List.perm_middle.mem_iff, List.mem_cons] at h
      rcases h with rfl | h
      · omega
      · have := hx x h; omega
    have h1 := sortingSign_move_front (keyed deg f pre) (keyed deg f post) (deg a, f a)
      fun y hy => by
        obtain ⟨x, h, rfl⟩ := List.mem_map.1 hy
        exact hx' x (List.mem_append_left _ h)
    have h2 := sortingSign_move_front (keyed deg f (a :: pre')) (keyed deg f post') (deg b, f b)
      fun y hy => by
        obtain ⟨x, h, rfl⟩ := List.mem_map.1 hy
        change f x ≠ f b
        rcases List.mem_cons.1 h with rfl | h
        · omega
        · have := hx x (List.mem_append_left _ h)
          omega
    have h3 : keyed deg f (pre ++ a :: post) =
        keyed deg f pre ++ (deg a, f a) :: keyed deg f post := by simp [keyed]
    have h4 : (deg a, f a) :: keyed deg f pre ++ keyed deg f post =
        keyed deg f (a :: pre') ++ (deg b, f b) :: keyed deg f post' := by
      have := congrArg (List.map fun x => (deg x, f x)) hR
      simp only [List.map_append, List.map_cons] at this
      simp only [keyed, List.cons_append, this, List.map_cons]
    have h5 : (keyed deg f (pre' ++ post')).filter (fun y => y.2 < f b) =
        (keyed deg f (pre' ++ post')).filter fun y => y.2 < f a := by
      refine List.filter_congr fun y hy => ?_
      obtain ⟨x, h, rfl⟩ := List.mem_map.1 hy
      have := hx x h
      rw [decide_eq_decide]
      change f x < f b ↔ f x < f a
      omega
    have h6 : (deg b, f b) :: keyed deg f (a :: pre') ++ keyed deg f post' =
        (deg b, f b) :: (deg a, f a) :: keyed deg f (pre' ++ post') := by simp [keyed]
    rw [h3, h1, h4, h2, h6, sortingSign_cons, sortingSign_cons, mul_assoc (sortingSign _),
      ← Int.negOnePow_add]
    refine congrArg₂ (· * ·) (by simp [degreeTotal, keyed, Function.comp_def])
      (congrArg₂ (· * ·) (by simp [degreeTotal, keyed, Function.comp_def]) (congrArg (_ * ·) ?_))
    rw [Int.negOnePow_eq_iff]
    simp only [crossParity, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.filter_cons, h5, decide_eq_true (show f a < f b by omega), if_true]
    obtain ⟨c, hc⟩ := hdeg
    refine ⟨c * (((keyed deg f (pre' ++ post')).filter fun y => y.2 < f a).map Prod.fst).sum, ?_⟩
    linear_combination
      (((keyed deg f (pre' ++ post')).filter fun y => y.2 < f a).map Prod.fst).sum * hc
  rw [key f hf fun x hx => (hfg x (hne x hx).1 (hne x hx).2.1 (hne x hx).2.2).2.1,
    key g hg fun x hx => (hfg x (hne x hx).1 (hne x hx).2.1 (hne x hx).2.2).2.2]
  have : keyed deg f (pre' ++ post') = keyed deg g (pre' ++ post') :=
    List.map_congr_left fun x hx => by rw [(hfg x (hne x hx).1 (hne x hx).2.1 (hne x hx).2.2).1]
  rw [this]

/-- Leaving out one member of a list after the other. -/
theorem sum_eraseIdx_filterMap [DecidableEq I] {J A : Type*} [AddCommMonoid A] {L : List I}
    (hL : L.Nodup) (f : I → Option J) (F : List J → A) :
    ∑ k : Fin (L.filterMap f).length, F ((L.filterMap f).eraseIdx k) =
      (L.map fun a => if (f a).isSome then
        F (L.filterMap fun x => if x = a then none else f x) else 0).sum := by
  induction L generalizing F with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨hx, hL⟩ := List.nodup_cons.1 hL
    have hself : (L.filterMap fun y => if y = x then none else f y) = L.filterMap f :=
      List.filterMap_congr fun y hy => if_neg fun h : y = x => hx (h ▸ hy)
    have hne : ∀ a ∈ L, x ≠ a := fun a ha h => hx (h ▸ ha)
    cases h : f x with
    | none =>
      rw [List.filterMap_cons_none h, ih hL, List.map_cons, List.sum_cons, h]
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, zero_add]
      refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
      rw [List.filterMap_cons_none (by rw [if_neg (hne a ha), h])]
    | some y =>
      rw [List.filterMap_cons_some h, List.map_cons, List.sum_cons, h]
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.eraseIdx_cons_zero,
        Fin.val_succ, List.eraseIdx_cons_succ]
      rw [ih hL fun l => F (y :: l), Option.isSome_some, if_pos rfl,
        List.filterMap_cons_none (f := fun z => if z = x then none else f z) (if_pos rfl), hself]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
      rw [List.filterMap_cons_some (by rw [if_neg (hne a ha), h])]

end Lists

section Labels

variable {H X : Type} {N : ℕ}

/-- The elements `x` are those with the property `p`, each once. -/
def Enumerates (x : Fin N → H) (p : H → Prop) : Prop :=
  Injective x ∧ ∀ h, p h ↔ ∃ c, x c = h

/-- The elements of a list as the elements with the property. -/
theorem Enumerates.bijective {x : Fin N → H} {p : H → Prop} (hx : Enumerates x p) :
    Bijective fun c => (⟨x c, (hx.2 _).2 ⟨c, rfl⟩⟩ : {h // p h}) :=
  ⟨fun _ _ h => hx.1 (congrArg Subtype.val h), fun h =>
    ((hx.2 h.1).1 h.2).imp fun _ => Subtype.ext⟩

/-- Labels on the elements with a property as lists of these elements. -/
theorem sum_labels {A : Type*} [AddCommMonoid A] (p : H → Prop) [DecidablePred p]
    [Fintype ({h // p h} → Fin N)] [Fintype (Fin N → H)] (a : H → X) (w : Fin N → X)
    [∀ σ : {h // p h} → Fin N, Decidable (Bijective σ ∧ ∀ h, w (σ h) = a h.1)]
    [∀ x : Fin N → H, Decidable (Enumerates x p ∧ ∀ c, a (x c) = w c)] (T : (H → ℕ) → A) :
    (∑ σ : {h // p h} → Fin N, if Bijective σ ∧ ∀ h, w (σ h) = a h.1 then
      T fun h => if hh : p h then (σ ⟨h, hh⟩).1 else 0 else 0) =
    ∑ x : Fin N → H,
      if Enumerates x p ∧ ∀ c, a (x c) = w c then T (extend x (fun c => c.1) 0) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun x hx =>
    (Equiv.ofBijective _ (Finset.mem_filter.1 hx).2.1.bijective).symm) (fun x hx => ?_)
    (fun x hx y hy h => funext fun c => ?_) (fun σ hσ => ?_)
    fun x hx => congrArg T (funext fun h => ?_)
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Equiv.bijective _, fun h => ?_⟩
    obtain ⟨c, rfl⟩ := (Finset.mem_filter.1 hx).2.1.bijective.2 h
    exact (congrArg w (Equiv.ofBijective_symm_apply_apply _ _ c)).trans
      ((Finset.mem_filter.1 hx).2.2 c).symm
  · have := congrArg Equiv.symm (DFunLike.coe_injective h)
    exact congrArg Subtype.val (DFunLike.congr_fun this c)
  · obtain ⟨-, hσ, hw⟩ := Finset.mem_filter.1 hσ
    set e := Equiv.ofBijective σ hσ
    refine ⟨fun c => (e.symm c).1, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ⟨Subtype.val_injective.comp e.symm.injective, fun h =>
        ⟨fun hh => ⟨e ⟨h, hh⟩, by simp⟩, ?_⟩⟩, fun c => ?_⟩, ?_⟩
    · rintro ⟨c, rfl⟩
      exact (e.symm c).2
    · rw [← hw]
      exact congrArg w (e.apply_symm_apply c)
    · funext h
      rw [Equiv.symm_apply_eq]
      exact (e.symm_apply_apply h).symm
  · have hx := (Finset.mem_filter.1 hx).2.1
    by_cases hh : p h
    · obtain ⟨c, rfl⟩ := (hx.2 h).1 hh
      rw [hx.1.extend_apply, dif_pos hh]
      exact congrArg Fin.val (Equiv.ofBijective_symm_apply_apply _ hx.bijective c).symm
    · rw [extend_apply' _ _ _ fun h' => hh ((hx.2 h).2 h'), dif_neg hh]
      rfl

/-- Two more elements at the end. -/
theorem enumerates_append_pair {x : Fin N → H} {a b : H} {p q : H → Prop}
    (hpq : ∀ h, p h ↔ q h ∧ h ≠ a ∧ h ≠ b) (ha : q a) (hb : q b) :
    Enumerates (Fin.append x ![a, b]) q ↔ Enumerates x p ∧ a ≠ b := by
  have hex : ∀ h, (∃ c, Fin.append x ![a, b] c = h) ↔ (∃ c, x c = h) ∨ a = h ∨ b = h := fun h => by
    constructor
    · rintro ⟨c, rfl⟩
      refine Fin.addCases (fun c => ?_) (fun c => ?_) c
      · exact Or.inl ⟨c, (Fin.append_left _ _ _).symm⟩
      · rw [Fin.append_right]
        fin_cases c <;> simp
    · rintro (⟨c, rfl⟩ | rfl | rfl)
      · exact ⟨_, Fin.append_left _ _ c⟩
      · exact ⟨Fin.natAdd N 0, Fin.append_right _ _ 0⟩
      · exact ⟨Fin.natAdd N 1, Fin.append_right _ _ 1⟩
  have hinj : Function.Injective ![a, b] ↔ a ≠ b := by
    simp [Function.Injective, Fin.forall_fin_two, eq_comm]
  rw [Enumerates, Enumerates, Fin.append_injective_iff, hinj]
  simp only [hex, hpq, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨⟨hx, hab, hne⟩, h⟩
    refine ⟨⟨hx, fun g => ?_⟩, hab⟩
    rw [h g]
    refine ⟨fun ⟨h1, h2, h3⟩ => h1.resolve_right fun e =>
      e.elim (fun e => h2 e.symm) fun e => h3 e.symm, ?_⟩
    rintro ⟨c, rfl⟩
    exact ⟨Or.inl ⟨c, rfl⟩, hne c⟩
  · rintro ⟨⟨hx, h⟩, hab⟩
    refine ⟨⟨hx, hab, fun c => ((h (x c)).2 ⟨c, rfl⟩).2⟩, fun g => ?_⟩
    rw [← h g]
    by_cases h1 : g = a
    · simp [h1, ha]
    by_cases h2 : g = b
    · simp [h2, hb]
    simp [h1, h2, Ne.symm h1, Ne.symm h2]

end Labels

/-- The insertions of a subgraph without boundary vertices. -/
abbrev BulkInsertion {n : ℕ} {P : PolarisedManifold n} {ι : Type} (V : Interaction n P.M ι)
    (G : GaugeData n P.M P.N) {k : ℕ} (τ : Fin k → V.Monomial) : Type :=
  HalfEdge V G τ ([] : List (G.variables ι).Point)

section Joinings

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {k N : ℕ} {τ : Fin k → V.Monomial}
  {Q : BulkInsertion V G τ → Option (BulkInsertion V G τ)} {a b : BulkInsertion V G τ}
  {x : Fin N → BulkInsertion V G τ}

/-- The positions tell the insertions apart. -/
theorem position_injective : Injective (HalfEdge.position : BulkInsertion V G τ → ℕ) := fun h h' =>
  List.inj_on_of_nodup_map
    (List.pairwise_map.2 (pairwise_position_insertionList.imp ne_of_lt)) (mem_insertionList h)
      (mem_insertionList h')

/-- The ranks of the insertions of a joining. -/
theorem collapsedRank_eq (Q : BulkInsertion V G τ → Option (BulkInsertion V G τ))
    (key : BulkInsertion V G τ → ℕ) (h : BulkInsertion V G τ) :
    collapsedRank V G τ [] Q key h =
      k + boundaryCount G ([] : List (G.variables ι).Point) + (Q h).elim
        (2 * (∑ v : Fin k, V.arity (τ v) +
          ∑ b : Fin (boundaryCount G ([] : List (G.variables ι).Point)),
            (blockAt G [] b).2.length) + key h)
        fun h' => if h.field.isLeft then 2 * h.position else 2 * h'.position + 1 := by
  rw [collapsedRank]
  cases Q h <;> cases h.field <;> rfl

/-- The vertices of the edge with the `A`-end `h`, if there is one. -/
def edgeAt (Q : BulkInsertion V G τ → Option (BulkInsertion V G τ)) (h : BulkInsertion V G τ) :
    Option (Fin k × Fin k) :=
  if h.field.isLeft then (Q h).map fun h' => (insertionVertex h, insertionVertex h') else none

/-- The edges of a joining by their `A`-ends. -/
theorem joinEdges_eq : joinEdges τ Q = (insertionList V G τ []).filterMap (edgeAt Q) := by
  refine List.filterMap_congr fun h _ => ?_
  rw [edgeAt]
  cases Q h <;> cases h.field <;> rfl

/-- The weight of a joining `Q` with the external insertions `x` and the value `r`. -/
def joiningWeight (Q : BulkInsertion V G τ → Option (BulkInsertion V G τ))
    (x : Fin N → BulkInsertion V G τ) (r : ℝ) : LaurentPolynomial ℂ :=
  hbarMonomial
    (((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τ [] Q *
      (((sortingSign (actionOrder V G τ []
        (collapsedRank V G τ [] Q (extend x (fun c => c.1) 0))) : ℤˣ) : ℤ) : ℂ) * (r : ℂ))
    (internalEdgeCount V G τ [] Q)

/-- The weight is additive in the value. -/
theorem joiningWeight_sum {J : Type*} (s : Finset J) (r : J → ℝ) :
    joiningWeight Q x (∑ j ∈ s, r j) = ∑ j ∈ s, joiningWeight Q x (r j) := by
  simp only [joiningWeight]
  rw [← hbarMonomial_sum, Complex.ofReal_sum, Finset.mul_sum]

/-- The weight with the value zero. -/
theorem joiningWeight_zero : joiningWeight Q x 0 = 0 := by
  rw [joiningWeight, Complex.ofReal_zero, mul_zero, hbarMonomial_zero]

/-- A joining with its external insertions, which are those of the fields `w`. -/
def IsLabelled (w : Fin N → ι ⊕ ι) (q : (BulkInsertion V G τ → Option (BulkInsertion V G τ)) ×
    (Fin N → BulkInsertion V G τ)) : Prop :=
  IsJoining V G τ [] q.1 ∧ Enumerates q.2 (fun h => q.1 h = none) ∧ ∀ c, (q.2 c).field = w c

open Classical in
/-- The sum over joinings as one over joinings with their external insertions. -/
theorem joiningSum_eq (c : V.Monomial → ℝ) {j : ℕ} {u : List (ι ⊕ ι)} (hN : u.length = N)
    {w : Fin N → ι ⊕ ι} (hw : ∀ a, u.get a = w (Fin.cast hN a))
    (F : List (Fin (j + 2) × Fin (j + 2)) → ℝ) :
    joiningSum V G c j u F = ∑ τ : Fin (j + 2) → V.Monomial,
      ∑ q ∈ Finset.univ.filter (fun q : (BulkInsertion V G τ → Option (BulkInsertion V G τ)) ×
        (Fin N → BulkInsertion V G τ) => IsLabelled w q),
      joiningWeight q.1 q.2
        (((List.finRange (j + 2)).map fun v => c (τ v)).prod * F (joinEdges τ q.1)) := by
  subst hN
  obtain rfl : u.get = w := funext hw
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun Q _ => ?_
  by_cases hQ : IsJoining V G τ [] Q
  · rw [if_pos hQ]
    refine (sum_labels (fun h => Q h = none) HalfEdge.field u.get fun key => hbarMonomial
      (((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τ [] Q *
        (((sortingSign (actionOrder V G τ [] (collapsedRank V G τ [] Q key)) : ℤˣ) : ℤ) : ℂ) *
        ((((List.finRange (j + 2)).map fun v => c (τ v)).prod * F (joinEdges τ Q) : ℝ) : ℂ))
      (internalEdgeCount V G τ [] Q)).trans (Finset.sum_congr rfl fun x _ => ?_)
    exact if_congr ⟨fun h => ⟨hQ, h⟩, fun h => h.2⟩ rfl rfl
  · rw [if_neg hQ]
    exact (Finset.sum_eq_zero fun x _ => if_neg fun h => hQ h.1).symm

open Classical in
/-- Leaving out one edge of a joining after the other. -/
theorem sum_eraseIdx_joinEdges [Fintype ι] {A : Type*} [AddCommMonoid A]
    (F : List (Fin k × Fin k) → A) :
    ∑ s : Fin (joinEdges τ Q).length, F ((joinEdges τ Q).eraseIdx s) =
      ∑ i, ∑ a, ∑ b, if Q a = some b ∧ a.field = Sum.inl i then
        F ((insertionList V G τ []).filterMap fun h => if h = a then none else edgeAt Q h)
          else 0 := by
  rw [joinEdges_eq, sum_eraseIdx_filterMap nodup_insertionList,
    ← List.sum_toFinset _ nodup_insertionList, Finset.sum_comm,
    show (insertionList V G τ []).toFinset = Finset.univ by ext; simp [mem_insertionList]]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [edgeAt]
  rcases a.field with i | i <;> cases Q a <;> simp [ite_and]

/-- A joining without the edge from `a` to `b`. -/
def cutPair (Q : BulkInsertion V G τ → Option (BulkInsertion V G τ))
    (a b : BulkInsertion V G τ) : BulkInsertion V G τ → Option (BulkInsertion V G τ) :=
  update (update Q a none) b none

/-- The other insertions keep their partners. -/
theorem cutPair_of_ne {h : BulkInsertion V G τ} (ha : h ≠ a) (hb : h ≠ b) :
    cutPair Q a b h = Q h := by
  rw [cutPair, update_of_ne hb, update_of_ne ha]

/-- The `A`-end of the edge taken out is external. -/
theorem cutPair_left : cutPair Q a b a = none := by
  by_cases h : a = b
  · rw [cutPair, h, update_self]
  · rw [cutPair, update_of_ne h, update_self]

/-- The `B`-end of the edge taken out is external. -/
theorem cutPair_right : cutPair Q a b b = none := by
  rw [cutPair, update_self]

/-- An edge less. -/
theorem internalEdgeCount_cutPair (hQ : IsJoining V G τ [] Q) (hab : Q a = some b) :
    internalEdgeCount V G τ [] Q = internalEdgeCount V G τ [] (cutPair Q a b) + 1 := by
  have hba := (hQ a b hab).1
  have hne : a ≠ b := by
    rintro rfl
    rcases (hQ a a hab).2.1 with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ <;> simp [h1] at h2
  have h : (Finset.univ.filter fun h => (Q h).isSome) =
      insert a (insert b (Finset.univ.filter fun h => (cutPair Q a b h).isSome)) := by
    ext h
    by_cases ha : h = a
    · simp [ha, hab]
    by_cases hb : h = b
    · simp [hb, hba]
    simp [ha, hb, cutPair_of_ne ha hb]
  rw [internalEdgeCount, internalEdgeCount, h,
    Finset.card_insert_of_notMem (by simp [hne, cutPair_left]),
    Finset.card_insert_of_notMem (by simp [cutPair_right])]
  exact Nat.add_div_right _ two_pos

/-- The edges of a joining without an edge. -/
theorem joinEdges_cutPair [DecidableEq (BulkInsertion V G τ)] (hQ : IsJoining V G τ [] Q)
    (hab : Q a = some b) (ha : a.field.isLeft) :
    joinEdges τ (cutPair Q a b) =
      (insertionList V G τ []).filterMap fun h => if h = a then none else edgeAt Q h := by
  rw [joinEdges_eq]
  refine List.filterMap_congr fun h _ => ?_
  by_cases h1 : h = a
  · simp [h1, edgeAt, cutPair_left]
  rw [if_neg h1]
  by_cases h2 : h = b
  · rcases (hQ a b hab).2.1 with ⟨i, h3, h4⟩ | ⟨i, h3, h4⟩
    · simp [h2, edgeAt, h4]
    · simp [h3] at ha
  · rw [edgeAt, cutPair_of_ne h1 h2, edgeAt]

/-- A joining with one more edge, from `a` to `b`. -/
def joinPair (Q : BulkInsertion V G τ → Option (BulkInsertion V G τ))
    (a b : BulkInsertion V G τ) : BulkInsertion V G τ → Option (BulkInsertion V G τ) :=
  update (update Q a (some b)) b (some a)

/-- An edge taken out and put in again. -/
theorem joinPair_cutPair (hab : Q a = some b) (hba : Q b = some a) :
    joinPair (cutPair Q a b) a b = Q := by
  funext h
  by_cases hb : h = b
  · rw [joinPair, hb, update_self, hba]
  by_cases ha : h = a
  · rw [joinPair, update_of_ne hb, ha, update_self, hab]
  rw [joinPair, update_of_ne hb, update_of_ne ha, cutPair_of_ne ha hb]

/-- An edge put in and taken out again. -/
theorem cutPair_joinPair (ha : Q a = none) (hb : Q b = none) :
    cutPair (joinPair Q a b) a b = Q := by
  funext h
  by_cases hb' : h = b
  · rw [hb', cutPair_right, hb]
  by_cases ha' : h = a
  · rw [ha', cutPair_left, ha]
  rw [cutPair_of_ne ha' hb', joinPair, update_of_ne hb', update_of_ne ha']

/-- When two insertions may be joined. -/
theorem canJoin_iff {i : ι} (ha : a.field = Sum.inl i) :
    a.CanJoin b ↔ b.field = Sum.inr i ∧ insertionVertex a ≠ insertionVertex b := by
  have hv : (∀ g g', a = Sum.inl g → b = Sum.inl g' → g.1 ≠ g'.1) ↔
      insertionVertex a ≠ insertionVertex b := by
    rcases a with a | a
    · rcases b with b | b
      · exact ⟨fun h => h a b rfl rfl, fun h g g' e e' => by cases e; cases e'; exact h⟩
      · exact (b.1 : Fin 0).elim0
    · exact (a.1 : Fin 0).elim0
  rw [HalfEdge.CanJoin, hv, ha]
  refine and_congr_left' ⟨?_, fun h => Or.inl ⟨i, rfl, h⟩⟩
  rintro (⟨j, h, h'⟩ | ⟨j, h, -⟩)
  · rw [h', Sum.inl.inj h]
  · cases h

/-- Which insertions may be joined is symmetric. -/
theorem canJoin_symm (h : a.CanJoin b) : b.CanJoin a :=
  ⟨h.1.symm.imp (fun ⟨i, h⟩ => ⟨i, h.symm⟩) fun ⟨i, h⟩ => ⟨i, h.symm⟩,
    fun g g' e e' => (h.2 g' g e' e).symm⟩

/-- A joining without an edge is a joining. -/
theorem isJoining_cutPair (hQ : IsJoining V G τ [] Q) (hab : Q a = some b) :
    IsJoining V G τ [] (cutPair Q a b) := by
  intro h h' e
  have ha : h ≠ a := fun he => by rw [he, cutPair_left] at e; cases e
  have hb : h ≠ b := fun he => by rw [he, cutPair_right] at e; cases e
  rw [cutPair_of_ne ha hb] at e
  have e' := hQ h h' e
  refine ⟨(cutPair_of_ne (fun he => hb ?_) fun he => ha ?_).trans e'.1, e'.2⟩
  · exact Option.some.inj (e'.1.symm.trans (he ▸ hab))
  · exact Option.some.inj (e'.1.symm.trans (he ▸ (hQ a b hab).1))

/-- A joining with one more edge is a joining. -/
theorem isJoining_joinPair (hQ : IsJoining V G τ [] Q) (ha : Q a = none) (hb : Q b = none)
    (hne : a ≠ b) (hab : a.CanJoin b) : IsJoining V G τ [] (joinPair Q a b) := by
  have h1 : joinPair Q a b a = some b := by rw [joinPair, update_of_ne hne, update_self]
  have h2 : joinPair Q a b b = some a := by rw [joinPair, update_self]
  have h3 : ∀ h, h ≠ a → h ≠ b → joinPair Q a b h = Q h := fun h ha hb => by
    rw [joinPair, update_of_ne hb, update_of_ne ha]
  intro h h' e
  by_cases ha' : h = a
  · subst ha'
    obtain rfl := Option.some.inj (h1.symm.trans e)
    exact ⟨h2, hab⟩
  by_cases hb' : h = b
  · subst hb'
    obtain rfl := Option.some.inj (h2.symm.trans e)
    exact ⟨h1, canJoin_symm hab⟩
  rw [h3 h ha' hb'] at e
  have e' := hQ h h' e
  refine ⟨(h3 h' (fun he => ?_) fun he => ?_).trans e'.1, e'.2⟩
  · rw [he, ha] at e'; cases e'.1
  · rw [he, hb] at e'; cases e'.1

/-- The ends of an edge taken out become the last two external insertions. -/
theorem IsLabelled.cut {w : Fin N → ι ⊕ ι} {i : ι} (hq : IsLabelled w (Q, x)) (hab : Q a = some b)
    (ha : a.field = Sum.inl i) :
    IsLabelled (Fin.append w ![Sum.inl i, Sum.inr i]) (cutPair Q a b, Fin.append x ![a, b]) ∧
      insertionVertex a ≠ insertionVertex b := by
  obtain ⟨hQ, hx, hw⟩ := hq
  have hba : Q b = some a := (hQ a b hab).1
  have hc := (canJoin_iff ha).1 (hQ a b hab).2
  have hne : a ≠ b := fun h => hc.2 (congrArg _ h)
  refine ⟨⟨isJoining_cutPair hQ hab, (enumerates_append_pair (p := fun h => Q h = none)
    (fun h => ?_) cutPair_left cutPair_right).2 ⟨hx, hne⟩, fun c => ?_⟩, hc.2⟩
  · by_cases h1 : h = a
    · simp [h1, hab]
    by_cases h2 : h = b
    · simp [h2, hba]
    simp [h1, h2, cutPair_of_ne h1 h2]
  · refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · simpa only [Fin.append_left] using hw c
    · simp only [Fin.append_right]
      fin_cases c
      · exact ha
      · exact hc.1

/-- The last two external insertions are joined if they lie at different vertices. -/
theorem IsLabelled.join {w : Fin N → ι ⊕ ι} {i : ι}
    (hq : IsLabelled (Fin.append w ![Sum.inl i, Sum.inr i]) (Q, Fin.append x ![a, b]))
    (hne : insertionVertex a ≠ insertionVertex b) :
    IsLabelled w (joinPair Q a b, x) ∧ joinPair Q a b a = some b ∧ a.field = Sum.inl i ∧
      Q a = none ∧ Q b = none := by
  obtain ⟨hQ, hx, hw⟩ := hq
  have hab : a ≠ b := fun h => hne (congrArg _ h)
  have hQa : Q a = none := (hx.2 a).2 ⟨Fin.natAdd N 0, Fin.append_right _ _ 0⟩
  have hQb : Q b = none := (hx.2 b).2 ⟨Fin.natAdd N 1, Fin.append_right _ _ 1⟩
  have hend : ∀ c, HalfEdge.field (![a, b] c) = ![Sum.inl i, Sum.inr i] c := fun c => by
    simpa only [Fin.append_right] using hw (Fin.natAdd N c)
  have ha : a.field = Sum.inl i := hend 0
  have hb : b.field = Sum.inr i := hend 1
  have h1 : joinPair Q a b a = some b := by rw [joinPair, update_of_ne hab, update_self]
  refine ⟨⟨isJoining_joinPair hQ hQa hQb hab ((canJoin_iff ha).2 ⟨hb, hne⟩),
    ((enumerates_append_pair (q := fun h => Q h = none) (fun h => ?_) hQa hQb).1 hx).1,
    fun c => ?_⟩, h1, ha, hQa, hQb⟩
  · by_cases ha' : h = a
    · simp [ha', h1]
    by_cases hb' : h = b
    · simp [hb', joinPair]
    simp [ha', hb', joinPair]
  · simpa only [Fin.append_left] using hw (Fin.castAdd 2 c)

end Joinings

section OddFields

variable {P : PolarisedManifold 2} {ι : Type} {V : Interaction 2 P.M ι} {G : GaugeData 2 P.M P.N}
  {k N : ℕ} {τ : Fin k → V.Monomial} {Q : BulkInsertion V G τ → Option (BulkInsertion V G τ)}
  {a b : BulkInsertion V G τ} {x : Fin N → BulkInsertion V G τ}

/-- **The sign of a joining without an edge.** -/
theorem sortingSign_cutPair (hQ : IsJoining V G τ [] Q) (hx : Enumerates x fun h => Q h = none)
    (hab : Q a = some b) (ha : a.field.isLeft) (hi : Injective (Fin.append x ![a, b])) :
    sortingSign (actionOrder V G τ [] (collapsedRank V G τ [] Q (extend x (fun c => c.1) 0))) =
      sortingSign (actionOrder V G τ []
        (collapsedRank V G τ [] (cutPair Q a b)
          (extend (Fin.append x ![a, b]) (fun c => c.1) 0))) := by
  set x' := Fin.append x ![a, b] with hx'
  have hval : ∀ c, extend x' (fun c => c.1) 0 (x' c) = c.1 := fun c => hi.extend_apply _ _ c
  have hva : extend x' (fun c => c.1) 0 a = N := by
    have := hval (Fin.natAdd N 0)
    rwa [hx', Fin.append_right] at this
  have hvb : extend x' (fun c => c.1) 0 b = N + 1 := by
    have := hval (Fin.natAdd N 1)
    rwa [hx', Fin.append_right] at this
  obtain ⟨hfa, hfb⟩ := collapsedRank_of_head hQ hab ha (extend x (fun c => c.1) 0)
  have hpos := position_lt_insertionCount (V := V) (G := G) (τ := τ) (S := [])
  set T := (∑ v, V.arity (τ v)) +
    ∑ b : Fin (boundaryCount G ([] : List (G.variables ι).Point)), (blockAt G [] b).2.length with hT
  have hext : ∀ (R : BulkInsertion V G τ → Option (BulkInsertion V G τ))
      (key : BulkInsertion V G τ → ℕ) h, R h = none → collapsedRank V G τ [] R key h =
        k + boundaryCount G ([] : List (G.variables ι).Point) + (2 * T + key h) :=
    fun R key h hR => by rw [collapsedRank_eq, hR, Option.elim_none]
  have hga := hext _ (extend x' (fun c => c.1) 0) a (cutPair_left (Q := Q) (b := b))
  have hgb := hext _ (extend x' (fun c => c.1) 0) b (cutPair_right (Q := Q) (a := a))
  rw [hva] at hga
  rw [hvb] at hgb
  have hdeg : ∀ h : BulkInsertion V G τ, slotItemDegree (Sum.inr h) = 1 := fun h => by
    change fieldDegree 2 h.field = 1
    rcases h.field with _ | _ <;> rfl
  rw [_root_.BVBFV.actionOrder_eq_keyed, _root_.BVBFV.actionOrder_eq_keyed]
  refine sortingSign_keyed_of_pair slotItemDegree nodup_actionSlots (mem_actionSlots (Sum.inr a))
    (mem_actionSlots (Sum.inr b)) (by rw [hdeg, hdeg]; exact ⟨1, rfl⟩) (fun s _ hsa hsb => ?_)
    (by simp only [slotKey, hfa, hfb]; omega) (by simp only [slotKey, hga, hgb]; omega)
  have hpa := hpos a
  rcases s with (v | v) | h
  · have := v.2
    simp only [slotKey, hfa, hfb, hga, hgb, true_and]
    omega
  · have := v.2
    simp only [slotKey, hfa, hfb, hga, hgb, true_and]
    omega
  · have hha : h ≠ a := fun e => hsa (congrArg _ e)
    have hhb : h ≠ b := fun e => hsb (congrArg _ e)
    have hph := hpos h
    have hne : h.position ≠ a.position := position_injective.ne hha
    rcases hh : Q h with _ | h'
    · obtain ⟨c, rfl⟩ := (hx.2 h).1 hh
      have h1 : extend x (fun c => c.1) 0 (x c) = c.1 := hx.1.extend_apply _ _ c
      have h2 := hval (Fin.castAdd 2 c)
      rw [hx', Fin.append_left, ← hx', Fin.val_castAdd] at h2
      have := c.2
      simp only [slotKey, hfa, hfb, hga, hgb, hext _ _ _ hh,
        hext _ _ _ ((cutPair_of_ne hha hhb).trans hh), h1, h2, true_and]
      omega
    · have hne' : h'.position ≠ a.position := position_injective.ne fun e => hhb <| by
        have := (hQ h h' hh).1
        rw [e, hab] at this
        exact (Option.some.inj this).symm
      have hph' := hpos h'
      simp only [slotKey, hfa, hfb, hga, hgb]
      simp only [collapsedRank_eq, cutPair_of_ne hha hhb, hh, Option.elim_some, true_and]
      split_ifs <;> omega

/-- **The weight of a joining without an edge.** -/
theorem joiningWeight_cutPair (hQ : IsJoining V G τ [] Q) (hx : Enumerates x fun h => Q h = none)
    (hab : Q a = some b) (ha : a.field.isLeft) (hi : Injective (Fin.append x ![a, b])) (r : ℝ) :
    joiningWeight Q x r = hbarMonomial (-Complex.I) 1 *
      joiningWeight (cutPair Q a b) (Fin.append x ![a, b]) r := by
  rw [joiningWeight, joiningWeight, hbarMonomial_mul, sortingSign_cutPair hQ hx hab ha hi,
    internalEdgeCount_cutPair hQ hab, pow_succ]
  congr 1
  · ring
  · push_cast
    ring

open Classical in
/-- **Joinings without an edge** are those with two more external insertions at different
vertices. -/
theorem sum_cutPair (w : Fin N → ι ⊕ ι) (i : ι) (C : ℝ) (F : List (Fin k × Fin k) → ℝ) :
    (∑ p ∈ Finset.univ.filter (fun p : ((BulkInsertion V G τ → Option (BulkInsertion V G τ)) ×
        (Fin N → BulkInsertion V G τ)) × BulkInsertion V G τ × BulkInsertion V G τ =>
          IsLabelled w p.1 ∧ p.1.1 p.2.1 = some p.2.2 ∧ p.2.1.field = Sum.inl i),
      joiningWeight p.1.1 p.1.2 (C * F ((insertionList V G τ []).filterMap fun h =>
        if h = p.2.1 then none else edgeAt p.1.1 h))) =
    hbarMonomial (-Complex.I) 1 *
      ∑ q ∈ Finset.univ.filter (fun q : (BulkInsertion V G τ → Option (BulkInsertion V G τ)) ×
        (Fin (N + 2) → BulkInsertion V G τ) =>
          IsLabelled (Fin.append w ![Sum.inl i, Sum.inr i]) q ∧
            insertionVertex (q.2 (Fin.natAdd N 0)) ≠ insertionVertex (q.2 (Fin.natAdd N 1))),
        joiningWeight q.1 q.2 (C * F (joinEdges τ q.1)) := by
  have happ : ∀ x' : Fin (N + 2) → BulkInsertion V G τ, Fin.append (fun c => x' (Fin.castAdd 2 c))
      ![x' (Fin.natAdd N 0), x' (Fin.natAdd N 1)] = x' := fun x' => by
    refine Eq.trans (congrArg _ (funext fun c => ?_)) Fin.append_castAdd_natAdd
    fin_cases c <;> rfl
  rw [Finset.mul_sum]
  refine Finset.sum_nbij'
    (fun p => (cutPair p.1.1 p.2.1 p.2.2, Fin.append p.1.2 ![p.2.1, p.2.2]))
    (fun q => ((joinPair q.1 (q.2 (Fin.natAdd N 0)) (q.2 (Fin.natAdd N 1)),
      fun c => q.2 (Fin.castAdd 2 c)), q.2 (Fin.natAdd N 0), q.2 (Fin.natAdd N 1)))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨Q, x⟩, a, b⟩ hp
    obtain ⟨hq, hab, ha⟩ := (Finset.mem_filter.1 hp).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hq.cut hab ha).1, ?_⟩
    simp only [Fin.append_right]
    exact (hq.cut hab ha).2
  · rintro ⟨Q, x'⟩ hp
    obtain ⟨hq, hne⟩ := (Finset.mem_filter.1 hp).2
    rw [← happ x'] at hq
    have := hq.join hne
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this.1, this.2.1, this.2.2.1⟩
  · rintro ⟨⟨Q, x⟩, a, b⟩ hp
    obtain ⟨hq, hab, ha⟩ := (Finset.mem_filter.1 hp).2
    simp only [Fin.append_left, Fin.append_right]
    exact Prod.ext (Prod.ext (joinPair_cutPair hab (hq.1 a b hab).1) rfl) rfl
  · rintro ⟨Q, x'⟩ hp
    obtain ⟨hq, hne⟩ := (Finset.mem_filter.1 hp).2
    rw [← happ x'] at hq
    have := hq.join hne
    exact Prod.ext (cutPair_joinPair this.2.2.2.1 this.2.2.2.2) (happ x')
  · rintro ⟨⟨Q, x⟩, a, b⟩ hp
    obtain ⟨hq, hab, ha⟩ := (Finset.mem_filter.1 hp).2
    have hl : a.field.isLeft := by rw [ha]; rfl
    rw [joinEdges_cutPair hq.1 hab hl]
    exact joiningWeight_cutPair hq.1 hq.2.1 hab hl (hq.cut hab ha).1.2.1.1 _

open Classical in
/-- **An edge taken out**: the sum over the joinings without one of their edges is one over the
joinings with two more external insertions, which lie at different vertices. -/
theorem sum_labelled_eraseIdx [Fintype ι] (w : Fin N → ι ⊕ ι) (r : ℝ)
    (F : List (Fin k × Fin k) → ℝ) :
    (∑ q ∈ Finset.univ.filter (fun q : (BulkInsertion V G τ → Option (BulkInsertion V G τ)) ×
        (Fin N → BulkInsertion V G τ) => IsLabelled w q),
      joiningWeight q.1 q.2 (r * ∑ s : Fin (joinEdges τ q.1).length,
        F ((joinEdges τ q.1).eraseIdx s))) =
    ∑ i, hbarMonomial (-Complex.I) 1 *
      ∑ q ∈ Finset.univ.filter (fun q : (BulkInsertion V G τ → Option (BulkInsertion V G τ)) ×
        (Fin (N + 2) → BulkInsertion V G τ) =>
          IsLabelled (Fin.append w ![Sum.inl i, Sum.inr i]) q ∧
            insertionVertex (q.2 (Fin.natAdd N 0)) ≠ insertionVertex (q.2 (Fin.natAdd N 1))),
        joiningWeight q.1 q.2 (r * F (joinEdges τ q.1)) := by
  simp only [← sum_cutPair]
  simp only [Finset.sum_filter, Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun Q _ => ?_) Finset.sum_comm
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) Finset.sum_comm
  by_cases hq : IsLabelled w (Q, x)
  · simp only [hq, true_and, if_true]
    rw [Finset.mul_sum, joiningWeight_sum,
      sum_eraseIdx_joinEdges fun es => joiningWeight Q x (r * F es)]
  · simp [hq]

end OddFields

end StatementNotions.BVBFV

end
