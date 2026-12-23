/-
Torsion and centralisers in a mirror group; isomorphisms of mirror groups.
-/
import Canon.Lemmas.LowDimensionalTopology.Mirror.Reflection
import Mathlib.GroupTheory.OrderOfElement

/-!
# Rigidity of mirror groups

Over a group without elements of finite order other than one, the elements of finite order of the
mirror group are the conjugates of
the mirrors, and what commutes with a mirror lies over its subgroup.  Hence every isomorphism of
mirror groups comes with an isomorphism of the base groups that carries the families of subgroups
onto each other up to conjugation.

## Main results

* `LowDimensionalTopology.MirrorGroup.exists_isConj_mirror_of_isOfFinOrder`: torsion.
* `LowDimensionalTopology.MirrorGroup.eq_and_mem_of_conj_mirror`: centralisers and conjugacy of mirrors.
* `LowDimensionalTopology.MirrorGroup.exists_mulEquiv_base`: isomorphisms are peripheral.
-/

noncomputable section

namespace LowDimensionalTopology.MirrorGroup

variable {G ι : Type*} [Group G] {H : ι → Subgroup G}

/-- A word and its powers stay reduced when its last letter differs from its first. -/
theorem isReducedWord_flatten_replicate {s : Letter H} {l : List (Letter H)}
    (hl : IsReducedWord (s :: l)) (hs : (s :: l).getLast (List.cons_ne_nil _ _) ≠ s) (n : ℕ) :
    IsReducedWord (List.replicate n (s :: l)).flatten := by
  induction n with
  | zero => simp [IsReducedWord]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    refine List.isChain_append.2 ⟨hl, ih, fun x hx y hy => ?_⟩
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hx
    cases hx
    cases n with
    | zero => simp at hy
    | succ n =>
      simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.head?_cons,
        Option.mem_def, Option.some.injEq] at hy
      exact hy ▸ hs

/-- The value of a repeated word. -/
theorem wordVal_flatten_replicate (l : List (Letter H)) (n : ℕ) :
    wordVal H (List.replicate n l).flatten = wordVal H l ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, wordVal_append, ih, pow_succ']

/-- A conjugate of a mirror by `G` is a reflection. -/
theorem isConj_mirror_reflection (s : Letter H) : IsConj (mirror H s.1) (reflection H s) :=
  isConj_iff.2 ⟨incl H s.2.out, rfl⟩

/-- A reduced word whose value has finite order is empty or its value is conjugate to a
mirror. -/
theorem eq_nil_or_exists_isConj_of_wordVal (l : List (Letter H)) (hl : IsReducedWord l)
    (hfin : IsOfFinOrder (wordVal H l)) :
    l = [] ∨ ∃ j, IsConj (mirror H j) (wordVal H l) := by
  match l with
  | [] => exact Or.inl rfl
  | [s] => exact Or.inr ⟨s.1, by simpa using isConj_mirror_reflection s⟩
  | s :: t :: l =>
    by_cases hlast : (t :: l).getLast (List.cons_ne_nil _ _) = s
    · have hsplit : (t :: l).dropLast ++ [s] = t :: l := by
        conv_rhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil t l), hlast]
      have hmid : IsReducedWord (t :: l).dropLast :=
        hl.tail.prefix ⟨[s], hsplit⟩
      have hne : (t :: l).dropLast ≠ [] := by
        intro h
        rw [h] at hsplit
        simp only [List.nil_append, List.cons.injEq] at hsplit
        exact (List.isChain_cons_cons.1 hl).1 hsplit.1
      have hval : wordVal H (s :: t :: l) =
          reflection H s * wordVal H (t :: l).dropLast * (reflection H s)⁻¹ := by
        rw [wordVal_cons, ← hsplit, wordVal_append, wordVal_cons, wordVal_nil, mul_one, hsplit,
          inv_eq_of_mul_eq_one_right (reflection_mul_self s), mul_assoc]
      have hconj : IsConj (wordVal H (t :: l).dropLast) (wordVal H (s :: t :: l)) :=
        isConj_iff.2 ⟨reflection H s, hval.symm⟩
      obtain h | ⟨j, hj⟩ := eq_nil_or_exists_isConj_of_wordVal _ hmid
        (by
          have h := (MulAut.conj (reflection H s)⁻¹).toMonoidHom.isOfFinOrder hfin
          rw [hval] at h
          simpa [mul_assoc] using h)
      · exact absurd h hne
      · exact Or.inr ⟨j, hj.trans hconj⟩
    · exfalso
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
      have hred : IsReducedWord (List.replicate n (s :: t :: l)).flatten :=
        isReducedWord_flatten_replicate hl (by simpa using hlast) n
      have h1 := word_wordVal_mul_incl hred (1 : G)
      rw [map_one, mul_one, wordVal_flatten_replicate, hpow, ← map_one (incl H), word_incl] at h1
      cases n with
      | zero => omega
      | succ n => simp [List.replicate_succ] at h1
  termination_by l.length
  decreasing_by simp

/-- Over a torsion free group the elements of finite order are the conjugates of the mirrors. -/
theorem exists_isConj_mirror_of_isOfFinOrder (hG : ∀ g : G, IsOfFinOrder g → g = 1)
    {x : MirrorGroup H} (hx : IsOfFinOrder x) (hne : x ≠ 1) : ∃ j, IsConj (mirror H j) x := by
  have hbase : toBase H x = 1 := hG _ ((toBase H).isOfFinOrder hx)
  rw [← wordVal_word_of_toBase_eq_one hbase] at hx hne ⊢
  obtain h | h := eq_nil_or_exists_isConj_of_wordVal _ (isReducedWord_word x) hx
  · exact absurd (by rw [h, wordVal_nil]) hne
  · exact h

/-- The mirrors are nontrivial. -/
theorem mirror_ne_one (j : ι) : mirror H j ≠ 1 := by
  intro h
  have h2 := parity_mirror H j
  rw [h, map_one] at h2
  exact absurd h2 (by decide)

/-- A mirror has finite order. -/
theorem isOfFinOrder_mirror (j : ι) : IsOfFinOrder (mirror H j) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [pow_two, mirror_mul_self]⟩

/-- The even elements of a mirror group over a torsion free group have infinite order. -/
theorem eq_one_of_isOfFinOrder_of_parity (hG : ∀ g : G, IsOfFinOrder g → g = 1)
    {x : MirrorGroup H} (hx : IsOfFinOrder x) (hev : parity H x = 1) : x = 1 := by
  by_contra hne
  obtain ⟨j, hj⟩ := exists_isConj_mirror_of_isOfFinOrder hG hx hne
  obtain ⟨c, hc⟩ := isConj_iff.1 hj
  rw [← hc, map_mul, map_mul, map_inv, mul_inv_cancel_comm, parity_mirror] at hev
  exact absurd hev (by decide)

/-- Words that conjugate a letter to a letter only conjugate it to itself. -/
theorem eq_of_wordVal_conj (l : List (Letter H)) :
    IsReducedWord l → ∀ {s t : Letter H},
      wordVal H l * reflection H s * (wordVal H l)⁻¹ = reflection H t → s = t := by
  induction l using List.reverseRecOn with
  | nil =>
    intro _ s t h
    simp only [wordVal_nil, one_mul, inv_one, mul_one] at h
    have hs := word_wordVal_mul_incl (List.isChain_singleton (R := (· ≠ ·)) s) (1 : G)
    have ht := word_wordVal_mul_incl (List.isChain_singleton (R := (· ≠ ·)) t) (1 : G)
    rw [wordVal_cons, wordVal_nil, mul_one, map_one, mul_one] at hs ht
    rw [h, ht] at hs
    simpa using hs.symm
  | append_singleton l u ih =>
    intro hl s t h
    by_cases hus : u = s
    · subst hus
      refine ih (hl.prefix (List.prefix_append l [u])) ?_
      rw [← h, wordVal_append, wordVal_cons, wordVal_nil, mul_one]
      group
    · exfalso
      have hrev : IsReducedWord (l ++ [u]).reverse :=
        List.isChain_reverse.2 (hl.imp fun _ _ h => Ne.symm h)
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hrev
      have hmid : IsReducedWord ((l ++ [u]) ++ s :: u :: l.reverse) := by
        refine List.isChain_append.2 ⟨hl, List.isChain_cons_cons.2 ⟨Ne.symm hus, hrev⟩, ?_⟩
        intro x hx y hy
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_def,
          Option.some.injEq, List.head?_cons] at hx hy
        subst hx hy
        exact hus
      have h1 := word_wordVal_mul_incl hmid (1 : G)
      have h2 := word_wordVal_mul_incl (List.isChain_singleton (R := (· ≠ ·)) t) (1 : G)
      have hval : wordVal H ((l ++ [u]) ++ s :: u :: l.reverse) = reflection H t := by
        rw [← h, wordVal_append, wordVal_cons s, show u :: l.reverse = (l ++ [u]).reverse by simp,
          wordVal_reverse, mul_assoc]
      rw [hval, map_one, mul_one] at h1
      rw [wordVal_cons, wordVal_nil, mul_one, map_one, mul_one, h1] at h2
      have h3 := congrArg List.length h2
      simp at h3
      omega

/-- A mirror is conjugate only to itself, and what commutes with it lies over its subgroup. -/
theorem eq_and_mem_of_conj_mirror {x : MirrorGroup H} {j k : ι}
    (h : x * mirror H j * x⁻¹ = mirror H k) : j = k ∧ toBase H x ∈ H j := by
  set g := toBase H x with hg
  have hx := wordVal_word_mul_incl x
  rw [← hg] at hx
  have hc : wordVal H (word x) * reflection H ⟨j, (g : G ⧸ H j)⟩ * (wordVal H (word x))⁻¹ =
      reflection H (baseLetter H k) := by
    rw [reflection_mk, reflection_baseLetter, ← h]
    conv_rhs => rw [← hx]
    group
  have := eq_of_wordVal_conj _ (isReducedWord_word x) hc
  obtain rfl : j = k := congrArg Sigma.fst this
  refine ⟨rfl, ?_⟩
  have hq : (g : G ⧸ H j) = ((1 : G) : G ⧸ H j) := eq_of_heq (Sigma.mk.inj this).2
  simpa using QuotientGroup.eq.1 hq.symm

/-- An element of `G` fixes the conjugacy class of a member exactly over that member. -/
theorem exists_commute_mirror_iff {j : ι} {g : G} :
    (∃ x, Commute x (mirror H j) ∧ toBase H x = g) ↔ g ∈ H j := by
  constructor
  · rintro ⟨x, hc, rfl⟩
    exact (eq_and_mem_of_conj_mirror (by rw [hc.eq, mul_inv_cancel_right])).2
  · exact fun hg => ⟨incl H g, commute_mirror H hg, toBase_incl H g⟩

variable {G' ι' : Type*} [Group G'] {H' : ι' → Subgroup G'}

/-- An isomorphism of mirror groups over torsion free groups sends every mirror to a conjugate
of a mirror. -/
theorem exists_isConj_map_mirror (hG' : ∀ g : G', IsOfFinOrder g → g = 1)
    (Ψ : MirrorGroup H ≃* MirrorGroup H') (j : ι) : ∃ k, IsConj (mirror H' k) (Ψ (mirror H j)) :=
  exists_isConj_mirror_of_isOfFinOrder hG' (Ψ.toMonoidHom.isOfFinOrder (isOfFinOrder_mirror j))
    fun h => mirror_ne_one j (Ψ.injective (h.trans (map_one Ψ).symm))

/-- An isomorphism of mirror groups descends to the base groups. -/
theorem toBase_map_incl_toBase (hG' : ∀ g : G', IsOfFinOrder g → g = 1)
    (Ψ : MirrorGroup H ≃* MirrorGroup H') (x : MirrorGroup H) :
    toBase H' (Ψ (incl H (toBase H x))) = toBase H' (Ψ x) := by
  have key : ((toBase H').comp Ψ.toMonoidHom).comp ((incl H).comp (toBase H)) =
      (toBase H').comp Ψ.toMonoidHom := by
    refine hom_ext (by ext g; simp) fun j => ?_
    obtain ⟨k, hk⟩ := exists_isConj_map_mirror hG' Ψ j
    obtain ⟨c, hc⟩ := isConj_iff.1 hk
    simp [← hc]
  exact DFunLike.congr_fun key x

/-- An isomorphism of mirror groups over torsion free groups comes with an isomorphism of the
groups and a bijection of the members, carrying each member to a conjugate of its partner. -/
theorem exists_mulEquiv_base (hG : ∀ g : G, IsOfFinOrder g → g = 1)
    (hG' : ∀ g : G', IsOfFinOrder g → g = 1)
    (Ψ : MirrorGroup H ≃* MirrorGroup H') :
    ∃ (φ : G ≃* G') (σ : ι ≃ ι') (d : ι → MirrorGroup H'),
      (∀ x, toBase H' (Ψ x) = φ (toBase H x)) ∧
      (∀ j, Ψ (mirror H j) = d j * mirror H' (σ j) * (d j)⁻¹) ∧
      ∀ j g, g ∈ H j ↔ (toBase H' (d j))⁻¹ * φ g * toBase H' (d j) ∈ H' (σ j) := by
  choose σ hσ using exists_isConj_map_mirror hG' Ψ
  choose τ hτ using exists_isConj_map_mirror hG Ψ.symm
  have inv1 : ∀ j, τ (σ j) = j := by
    intro j
    have h := (hτ (σ j)).trans (Ψ.symm.toMonoidHom.map_isConj (hσ j))
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at hc
    exact (eq_and_mem_of_conj_mirror hc).1
  have inv2 : ∀ k, σ (τ k) = k := by
    intro k
    have h := (hσ (τ k)).trans (Ψ.toMonoidHom.map_isConj (hτ k))
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    simp only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at hc
    exact (eq_and_mem_of_conj_mirror hc).1
  let φ : G ≃* G' :=
    { toFun := fun g => toBase H' (Ψ (incl H g))
      invFun := fun g => toBase H (Ψ.symm (incl H' g))
      left_inv := fun g => by
        dsimp only
        rw [toBase_map_incl_toBase hG Ψ.symm, Ψ.symm_apply_apply, toBase_incl]
      right_inv := fun g => by
        dsimp only
        rw [toBase_map_incl_toBase hG' Ψ, Ψ.apply_symm_apply, toBase_incl]
      map_mul' := fun g g' => by simp }
  have hφ : ∀ x, toBase H' (Ψ x) = φ (toBase H x) := fun x => (toBase_map_incl_toBase hG' Ψ x).symm
  choose d hd using fun j => isConj_iff.1 (hσ j)
  refine ⟨φ, ⟨σ, τ, inv1, inv2⟩, d, hφ, fun j => (hd j).symm, fun j g => ?_⟩
  show g ∈ H j ↔ (toBase H' (d j))⁻¹ * φ g * toBase H' (d j) ∈ H' (σ j)
  rw [← exists_commute_mirror_iff, ← exists_commute_mirror_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(d j)⁻¹ * Ψ x * d j, ?_, by simp [hφ]⟩
    have h1 : Commute (Ψ x) (Ψ (mirror H j)) := hx.map Ψ
    rw [← hd j] at h1
    simpa [mul_assoc] using h1.map (MulAut.conj (d j)⁻¹)
  · rintro ⟨y, hy, hyg⟩
    refine ⟨Ψ.symm (d j * y * (d j)⁻¹), ?_, ?_⟩
    · have h1 := hy.map (MulAut.conj (d j))
      simp only [MulAut.conj_apply, hd j] at h1
      simpa using h1.map Ψ.symm
    · apply φ.injective
      rw [← hφ, Ψ.apply_symm_apply]
      simp [hyg, mul_assoc]

end LowDimensionalTopology.MirrorGroup
