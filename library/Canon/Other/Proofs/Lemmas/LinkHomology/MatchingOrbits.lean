import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.ZMod

/-!
# Orbits of perfect matchings

For three perfect matchings `s`, `t`, `u` of a finite set `W`, the cycles of the three pairs glue
to a closed surface with one vertex for each point and one edge for each matched pair. Its Euler
characteristic gives `L + R + O ≤ #W / 2 + 2 K`, where `L`, `R`, `O` count the orbits of the pairs
and `K` those of the triple; if the matchings respect a two-colouring, the surface is orientable,
so the difference is even. This is what makes gluing of abstract cobordisms well defined.
-/

namespace Canon.BarNatan

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One step along one of the given permutations. -/
def Step (l : List (Equiv.Perm V)) (a b : V) : Prop :=
  ∃ σ ∈ l, σ a = b

open scoped Classical in
/-- The orbit of `i` under the given permutations. -/
noncomputable def orbitSet (l : List (Equiv.Perm V)) (i : V) : Finset V :=
  {j | Relation.EqvGen (Step l) i j}

/-- The number of orbits that meet `W`. -/
noncomputable def orbitCount (l : List (Equiv.Perm V)) (W : Finset V) : ℕ :=
  (W.image (orbitSet l)).card

section basic

variable {l : List (Equiv.Perm V)} {i j : V} {W : Finset V}

omit [DecidableEq V] in
lemma mem_orbitSet : j ∈ orbitSet l i ↔ Relation.EqvGen (Step l) i j := by
  simp [orbitSet]

omit [DecidableEq V] in
lemma mem_orbitSet_self : i ∈ orbitSet l i :=
  mem_orbitSet.2 (.refl i)

omit [DecidableEq V] in
lemma orbitSet_eq_iff : orbitSet l i = orbitSet l j ↔ Relation.EqvGen (Step l) i j := by
  refine ⟨fun h => mem_orbitSet.1 (h ▸ mem_orbitSet_self), fun h => ?_⟩
  ext k
  simp only [mem_orbitSet]
  exact ⟨fun hk => .trans _ _ _ (.symm _ _ h) hk, fun hk => .trans _ _ _ h hk⟩

omit [DecidableEq V] in
lemma orbitSet_apply {σ : Equiv.Perm V} (hσ : σ ∈ l) (i : V) :
    orbitSet l (σ i) = orbitSet l i :=
  orbitSet_eq_iff.2 (.symm _ _ (.rel _ _ ⟨σ, hσ, rfl⟩))

omit [DecidableEq V] in
/-- Orbits for more permutations are coarser. -/
lemma orbitSet_eq_of_subset {l' : List (Equiv.Perm V)} (h : ∀ σ ∈ l, σ ∈ l')
    (hij : orbitSet l i = orbitSet l j) : orbitSet l' i = orbitSet l' j :=
  orbitSet_eq_iff.2 <| (orbitSet_eq_iff.1 hij).mono fun _ _ ⟨σ, hσ, hab⟩ => ⟨σ, h σ hσ, hab⟩

omit [DecidableEq V] in
lemma orbitSet_subset (hW : ∀ σ ∈ l, ∀ a, σ a ∈ W ↔ a ∈ W) (hi : i ∈ W) :
    orbitSet l i ⊆ W := by
  intro j hj
  have : ∀ a b, Relation.EqvGen (Step l) a b → (a ∈ W ↔ b ∈ W) := by
    intro a b h
    induction h with
    | rel a b h => obtain ⟨σ, hσ, rfl⟩ := h; exact (hW σ hσ a).symm
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (this i j (mem_orbitSet.1 hj)).1 hi

end basic

section subtype

variable (W : Finset V) (l : List {σ : Equiv.Perm V // ∀ a, σ a ∈ W ↔ a ∈ W})

/-- Orbits inside an invariant set may be computed in that set. -/
lemma orbitCount_subtype :
    orbitCount (l.map fun σ => σ.1.subtypePerm σ.2) (Finset.univ : Finset W) =
      orbitCount (l.map (·.1)) W := by
  have key : ∀ a b : W,
      orbitSet (l.map fun σ => σ.1.subtypePerm σ.2) a =
        orbitSet (l.map fun σ => σ.1.subtypePerm σ.2) b ↔
      orbitSet (l.map (·.1)) (a : V) = orbitSet (l.map (·.1)) (b : V) := by
    intro a b
    rw [orbitSet_eq_iff, orbitSet_eq_iff]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · induction h with
      | rel x y h =>
        obtain ⟨_, hσ, rfl⟩ := h
        obtain ⟨σ, hσl, rfl⟩ := List.mem_map.1 hσ
        exact .rel _ _ ⟨σ.1, List.mem_map.2 ⟨σ, hσl, rfl⟩, rfl⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
    · suffices ∀ x y : V, Relation.EqvGen (Step (l.map (·.1))) x y →
          (x ∈ W ↔ y ∈ W) ∧ ∀ (hx : x ∈ W) (hy : y ∈ W),
            Relation.EqvGen (Step (l.map fun σ => σ.1.subtypePerm σ.2)) ⟨x, hx⟩ ⟨y, hy⟩ from
        (this a b h).2 a.2 b.2
      intro x y h
      induction h with
      | rel x y h =>
        obtain ⟨_, hσ, rfl⟩ := h
        obtain ⟨σ, hσl, rfl⟩ := List.mem_map.1 hσ
        exact ⟨(σ.2 x).symm, fun _ _ => .rel _ _ ⟨_, List.mem_map.2 ⟨σ, hσl, rfl⟩, rfl⟩⟩
      | refl => exact ⟨Iff.rfl, fun _ _ => .refl _⟩
      | symm _ _ _ ih => exact ⟨ih.1.symm, fun hx hy => .symm _ _ (ih.2 hy hx)⟩
      | trans _ _ _ _ _ ih ih' =>
        exact ⟨ih.1.trans ih'.1, fun hx hz =>
          .trans _ _ _ (ih.2 hx (ih.1.1 hx)) (ih'.2 (ih.1.1 hx) hz)⟩
  refine Finset.card_bij'
    (fun c hc => orbitSet (l.map (·.1)) ((Finset.mem_image.1 hc).choose : V))
    (fun c hc => orbitSet (l.map fun σ => σ.1.subtypePerm σ.2)
      ⟨(Finset.mem_image.1 hc).choose, (Finset.mem_image.1 hc).choose_spec.1⟩) ?_ ?_ ?_ ?_
  · exact fun c hc => Finset.mem_image_of_mem _ (Subtype.coe_prop _)
  · exact fun c hc => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro c hc
    have h := Finset.mem_image.1 hc
    exact (((key _ h.choose).2 (Finset.mem_image.1
      (Finset.mem_image_of_mem (orbitSet (l.map (·.1))) h.choose.2)).choose_spec.2)).trans
      h.choose_spec.2
  · intro c hc
    have h := Finset.mem_image.1 hc
    exact ((key _ ⟨_, h.choose_spec.1⟩).1 (Finset.mem_image.1
      (Finset.mem_image_of_mem (orbitSet (l.map fun σ => σ.1.subtypePerm σ.2))
        (Finset.mem_univ (⟨_, h.choose_spec.1⟩ : W)))).choose_spec.2).trans h.choose_spec.2

end subtype

section homology

/-- Mod 2 functions constant on each orbit. -/
def invariants (l : List (Equiv.Perm V)) : Submodule (ZMod 2) (V → ZMod 2) where
  carrier := {f | ∀ σ ∈ l, ∀ a, f (σ a) = f a}
  add_mem' hf hg σ hσ a := by simp [hf σ hσ a, hg σ hσ a]
  zero_mem' _ _ _ := rfl
  smul_mem' c _ hf σ hσ a := by simp [hf σ hσ a]

lemma finrank_invariants (l : List (Equiv.Perm V)) :
    Module.finrank (ZMod 2) (invariants l) = orbitCount l Finset.univ := by
  classical
  let cls : V → (Finset.univ : Finset V).image (orbitSet l) :=
    fun v => ⟨orbitSet l v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
  have hrange : LinearMap.range (LinearMap.funLeft (ZMod 2) (ZMod 2) cls) = invariants l := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩ σ hσ a
      simp [LinearMap.funLeft, cls, orbitSet_apply hσ]
    · intro hf
      have hconst : ∀ a b, Relation.EqvGen (Step l) a b → f a = f b := by
        intro a b h
        induction h with
        | rel a b h => obtain ⟨σ, hσ, rfl⟩ := h; exact (hf σ hσ a).symm
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      refine ⟨fun c => f (Finset.mem_image.1 c.2).choose, funext fun v => ?_⟩
      exact hconst _ _ (orbitSet_eq_iff.1 (Finset.mem_image.1 (cls v).2).choose_spec.2)
  rw [← hrange, LinearMap.finrank_range_of_inj
    (LinearMap.funLeft_injective_of_surjective _ _ _ ?_)]
  · rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]; rfl
  · rintro ⟨c, hc⟩
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨v, rfl⟩

/-- A fixed-point-free involution has half as many orbits as points. -/
lemma two_mul_orbitCount_single {s : Equiv.Perm V} (hs : ∀ a, s (s a) = a)
    (hs' : ∀ a, s a ≠ a) : 2 * orbitCount [s] Finset.univ = Fintype.card V := by
  have horb : ∀ a, orbitSet [s] a = {a, s a} := by
    intro a
    apply subset_antisymm
    · refine orbitSet_subset (fun σ hσ b => ?_) (by simp)
      rw [List.mem_singleton] at hσ
      subst hσ
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · exact .inr ((congr_arg σ h).symm.trans (hs b) ▸ rfl)
        · exact .inl (σ.injective h)
      · rintro (rfl | rfl)
        · exact .inr rfl
        · exact .inl (hs a)
    · simp [Finset.insert_subset_iff, mem_orbitSet_self,
        mem_orbitSet.2 (Relation.EqvGen.rel a (s a) ⟨s, List.mem_singleton.2 rfl, rfl⟩)]
  rw [orbitCount, ← Finset.card_univ,
    Finset.card_eq_sum_card_image (orbitSet [s]) (Finset.univ : Finset V)]
  rw [Finset.sum_const_nat (m := 2), mul_comm]
  intro c hc
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hc
  have : ({x | orbitSet [s] x = orbitSet [s] a} : Finset V) = {a, s a} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← horb a, mem_orbitSet, ← orbitSet_eq_iff]
    exact eq_comm
  rw [this, Finset.card_pair (hs' a).symm]

/-- The Euler characteristic inequality for three perfect matchings. -/
lemma orbitCount_add_le {s t u : Equiv.Perm V}
    (hs : ∀ a, s (s a) = a) (hs' : ∀ a, s a ≠ a) (ht : ∀ a, t (t a) = a) (ht' : ∀ a, t a ≠ a)
    (hu : ∀ a, u (u a) = a) (hu' : ∀ a, u a ≠ a) :
    2 * (orbitCount [s, t] Finset.univ + orbitCount [t, u] Finset.univ +
        orbitCount [s, u] Finset.univ) ≤
      Fintype.card V + 4 * orbitCount [s, t, u] Finset.univ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let face : (invariants [s, t] × invariants [t, u] × invariants [s, u]) →ₗ[ZMod 2]
      (invariants [s] × invariants [t] × invariants [u]) :=
    { toFun := fun f =>
        (⟨f.1.1 + f.2.2.1, fun σ hσ a => by
          simp only [List.mem_singleton] at hσ; subst hσ
          simp [f.1.2 σ (by simp) a, f.2.2.2 σ (by simp) a]⟩,
        ⟨f.1.1 + f.2.1.1, fun σ hσ a => by
          simp only [List.mem_singleton] at hσ; subst hσ
          simp [f.1.2 σ (by simp) a, f.2.1.2 σ (by simp) a]⟩,
        ⟨f.2.1.1 + f.2.2.1, fun σ hσ a => by
          simp only [List.mem_singleton] at hσ; subst hσ
          simp [f.2.1.2 σ (by simp) a, f.2.2.2 σ (by simp) a]⟩)
      map_add' := fun f g => by
        ext <;> simp [add_add_add_comm]
      map_smul' := fun c f => by ext <;> simp [mul_add] }
  let total : (invariants [s] × invariants [t] × invariants [u]) →ₗ[ZMod 2] (V → ZMod 2) :=
    (invariants [s]).subtype.coprod ((invariants [t]).subtype.coprod (invariants [u]).subtype)
  have hcomp : LinearMap.range face ≤ LinearMap.ker total := by
    rintro _ ⟨f, rfl⟩
    simp only [LinearMap.mem_ker]
    ext a
    simp [face, total]
    have hsum : ∀ x y z : ZMod 2, x + z + (x + y + (y + z)) = 0 := fun x y z => by
      linear_combination (x + y + z) * CharTwo.two_eq_zero (R := ZMod 2)
    exact hsum _ _ _
  have hker : Module.finrank (ZMod 2) (LinearMap.ker face) ≤
      orbitCount [s, t, u] Finset.univ := by
    have hval : ∀ x : LinearMap.ker face,
        x.1.2.2.1 = x.1.1.1 ∧ x.1.2.1.1 = x.1.1.1 := by
      intro x
      have h := LinearMap.mem_ker.1 x.2
      simp only [face, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero] at h
      have h₁ : x.1.1.1 + x.1.2.2.1 = 0 := congr_arg Subtype.val h.1
      have h₂ : x.1.1.1 + x.1.2.1.1 = 0 := congr_arg Subtype.val h.2.1
      exact ⟨((add_eq_zero_iff_eq_neg.1 h₁).trans (ZModModule.neg_eq_self _)).symm,
        ((add_eq_zero_iff_eq_neg.1 h₂).trans (ZModModule.neg_eq_self _)).symm⟩
    rw [← finrank_invariants]
    refine LinearMap.finrank_le_finrank_of_injective
      (f := LinearMap.codRestrict (invariants [s, t, u])
        ((invariants [s, t]).subtype ∘ₗ LinearMap.fst _ _ _ ∘ₗ (LinearMap.ker face).subtype)
        fun x σ hσ a => ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl | rfl
      · exact x.1.1.2 σ (by simp) a
      · exact x.1.1.2 σ (by simp) a
      · simpa [(hval x).1] using x.1.2.2.2 σ (by simp) a
    · intro x y h
      have h2 := congr_arg Subtype.val h
      have h' : x.1.1.1 = y.1.1.1 := h2
      refine Subtype.ext (Prod.ext (Subtype.ext h') (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
      · rw [(hval x).2, (hval y).2, h']
      · rw [(hval x).1, (hval y).1, h']
  have hrep : ∀ c ∈ (Finset.univ : Finset V).image (orbitSet [s, t, u]),
      ∃ v, orbitSet [s, t, u] v = c := fun c hc => by
    simpa using hc
  choose rep hrep using hrep
  let S : Finset (V → ZMod 2) :=
    ((Finset.univ : Finset V).image (orbitSet [s, t, u])).attach.image
      fun c => Pi.single (rep c.1 c.2) 1
  have hpair : ∀ (σ : Equiv.Perm V), (∀ a, σ (σ a) = a) → (∀ a, σ a ≠ a) → ∀ a,
      Pi.single a (1 : ZMod 2) + Pi.single (σ a) 1 ∈ invariants [σ] := by
    intro σ h h' a τ hτ b
    rw [List.mem_singleton] at hτ
    subst hτ
    simp only [Pi.add_apply, Pi.single_apply]
    have e₁ : (τ b = a ↔ b = τ a) :=
      ⟨fun e => (h b).symm.trans (congr_arg τ e), fun e => e ▸ h a⟩
    have e₂ : (τ b = τ a ↔ b = a) := τ.apply_eq_iff_eq
    simp only [e₁, e₂]
    exact add_comm _ _
  have hlink : ∀ a b, Relation.EqvGen (Step [s, t, u]) a b →
      Pi.single a (1 : ZMod 2) + Pi.single b 1 ∈ LinearMap.range total := by
    intro a b h
    induction h with
    | rel a b h =>
      obtain ⟨σ, hσ, rfl⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl | rfl
      · exact ⟨(⟨_, hpair σ hs hs' a⟩, 0, 0), by simp [total]⟩
      · exact ⟨(0, ⟨_, hpair σ ht ht' a⟩, 0), by simp [total]⟩
      · exact ⟨(0, 0, ⟨_, hpair σ hu hu' a⟩), by simp [total]⟩
    | refl a => rw [ZModModule.add_self]; exact zero_mem _
    | symm _ _ _ ih => rwa [add_comm]
    | trans a b c _ _ ih ih' =>
      convert add_mem ih ih' using 1
      rw [add_assoc, ← add_assoc (Pi.single b _ : V → ZMod 2), ZModModule.add_self, zero_add]
  have htop : LinearMap.range total ⊔ Submodule.span (ZMod 2) (S : Set (V → ZMod 2)) = ⊤ := by
    refine eq_top_iff.2 fun f _ => ?_
    rw [pi_eq_sum_univ' f]
    refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
    have hc : orbitSet [s, t, u] a ∈ (Finset.univ : Finset V).image (orbitSet [s, t, u]) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ a)
    have hin : Pi.single (rep _ hc) (1 : ZMod 2) ∈ Submodule.span (ZMod 2) (S : Set (V → ZMod 2)) :=
      Submodule.subset_span (Finset.mem_image.2 ⟨⟨_, hc⟩, Finset.mem_attach _ _, rfl⟩)
    convert Submodule.add_mem_sup (hlink a (rep _ hc) (orbitSet_eq_iff.1 (hrep _ hc).symm)) hin
      using 1
    rw [add_assoc, ZModModule.add_self, add_zero]
  have hS : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (S : Set (V → ZMod 2))) ≤
      orbitCount [s, t, u] Finset.univ :=
    (finrank_span_finset_le_card S).trans
      (Finset.card_image_le.trans (Finset.card_attach).le)
  have h₁ := LinearMap.finrank_range_add_finrank_ker face
  have h₂ := LinearMap.finrank_range_add_finrank_ker total
  have h₃ := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range total)
    (Submodule.span (ZMod 2) (S : Set (V → ZMod 2)))
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at h₃
  have h₄ := Submodule.finrank_mono hcomp
  simp only [Module.finrank_prod, finrank_invariants] at h₁ h₂
  have := two_mul_orbitCount_single hs hs'
  have := two_mul_orbitCount_single ht ht'
  have := two_mul_orbitCount_single hu hu'
  omega

end homology

section parity

lemma sign_eq_neg_one_pow_card_add_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) {ι : Type*} [DecidableEq ι] (f : α → ι)
    (hf : ∀ a b, f a = f b ↔ π.SameCycle a b) :
    Equiv.Perm.sign π = (-1) ^ (Fintype.card α + (Finset.univ.image f).card) := by
  classical
  let g : α → α ⊕ Equiv.Perm α := fun a => if π a = a then .inl a else .inr (π.cycleOf a)
  have hfix : ∀ {a b}, π a = a → π.SameCycle a b → b = a := by
    rintro a b ha ⟨k, rfl⟩
    exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self ha k
  have hg : ∀ a b, g a = g b ↔ π.SameCycle a b := by
    intro a b
    simp only [g]
    split_ifs with ha hb hb
    · simp only [Sum.inl.injEq]
      exact ⟨fun h => h ▸ .refl _ _, fun h => (hfix ha h).symm⟩
    · simp only [false_iff]
      exact fun h => hb ((hfix ha h).symm ▸ ha)
    · simp only [false_iff]
      exact fun h => ha ((hfix hb h.symm).symm ▸ hb)
    · simp only [Sum.inr.injEq]
      exact (Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support
        (Equiv.Perm.mem_support.2 ha) (Equiv.Perm.mem_support.2 hb)).symm
  have hcard : (Finset.univ.image f).card = (Finset.univ.image g).card := by
    refine Finset.card_bij (fun c hc => g (Finset.mem_image.1 hc).choose) ?_ ?_ ?_
    · exact fun c hc => Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · intro c hc d hd h
      rw [← (Finset.mem_image.1 hc).choose_spec.2, ← (Finset.mem_image.1 hd).choose_spec.2,
        hf, ← hg]
      exact h
    · intro c hc
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hc
      have ha := Finset.mem_image_of_mem f (Finset.mem_univ a)
      exact ⟨f a, ha, (hg _ _).2 ((hf _ _).1 (Finset.mem_image.1 ha).choose_spec.2)⟩
  have himg : Finset.univ.image g = π.supportᶜ.disjSum π.cycleFactorsFinset := by
    ext x
    rcases x with a | c
    · simp [g, ite_eq_iff]
    · simp only [Finset.inr_mem_disjSum, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha⟩
        simp only [g] at ha
        split_ifs at ha with h
        cases ha
        exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Equiv.Perm.mem_support.2 h)
      · intro hc
        obtain ⟨a, ha⟩ :=
          (Equiv.Perm.mem_cycleFactorsFinset_iff.1 hc).1.nonempty_support
        have : a ∈ π.support := Equiv.Perm.mem_cycleFactorsFinset_support_le hc ha
        refine ⟨a, ?_⟩
        simp only [g, if_neg (Equiv.Perm.mem_support.1 this), Sum.inr.injEq]
        exact (Equiv.Perm.cycle_is_cycleOf ha hc).symm
  have hct : Multiset.card π.cycleType = π.cycleFactorsFinset.card := by
    simp [Equiv.Perm.cycleType_def]
  rw [Equiv.Perm.sign_of_cycleType, hcard, himg, Finset.card_disjSum, Finset.card_compl,
    Equiv.Perm.sum_cycleType, hct]
  have := Finset.card_le_univ π.support
  have e : Fintype.card α + (Fintype.card α - π.support.card + π.cycleFactorsFinset.card) =
      π.support.card + π.cycleFactorsFinset.card + 2 * (Fintype.card α - π.support.card) := by
    omega
  rw [e, pow_add _ _ (2 * _), pow_mul]
  simp

variable {col : V → Bool}

/-- The orbits of two colour-reversing involutions are the cycles of their product on one
colour. -/
lemma sign_restrict_mul {s t : Equiv.Perm V} (hs : ∀ a, s (s a) = a) (ht : ∀ a, t (t a) = a)
    (cs : ∀ a, col (s a) = !col a) (ct : ∀ a, col (t a) = !col a) :
    Equiv.Perm.sign ((t * s).subtypePerm (p := fun a => col a = true)
        fun a => by simp [ct, cs]) =
      (-1) ^ (Fintype.card {a // col a = true} + orbitCount [s, t] Finset.univ) := by
  have hcov : ∀ v : V, ∃ a : {a // col a = true}, orbitSet [s, t] a.1 = orbitSet [s, t] v := by
    intro v
    by_cases hv : col v = true
    · exact ⟨⟨v, hv⟩, rfl⟩
    · exact ⟨⟨s v, by simp [cs, hv]⟩, orbitSet_apply (by simp) v⟩
  set π := (t * s).subtypePerm (p := fun a => col a = true) fun a => by simp [ct, cs] with hπ
  have hne : ∀ a : {a // col a = true}, col (t a.1) = false := fun a => by simp [ct, a.2]
  let norm : V → {a // col a = true} := fun v =>
    if hv : col v = true then ⟨v, hv⟩ else ⟨s v, by simp [cs, hv]⟩
  have hnorm : ∀ a b, Relation.EqvGen (Step [s, t]) a b → π.SameCycle (norm a) (norm b) := by
    intro a b h
    induction h with
    | rel a b h =>
      obtain ⟨σ, hσ, rfl⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl
      · have : norm (σ a) = norm a := by
          by_cases ha : col a = true <;> simp [norm, cs, ha, hs]
        rw [this]
      · by_cases ha : col a = true
        · have : π (norm (σ a)) = norm a := Subtype.ext (by simp [norm, ct, ha, hπ, hs, ht])
          exact (this ▸ Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)).symm
        · have : norm (σ a) = π (norm a) := Subtype.ext (by simp [norm, ct, ha, hπ, hs])
          rw [this]
          exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
    | refl => exact .refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  rw [sign_eq_neg_one_pow_card_add_sameCycle π (fun a => orbitSet [s, t] a.1)]
  · congr 3
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a.1, rfl⟩
    · rintro ⟨v, rfl⟩; exact hcov v
  · intro a b
    constructor
    · intro h
      simpa [norm, a.2, b.2] using hnorm _ _ (orbitSet_eq_iff.1 h)
    · rintro ⟨k, rfl⟩
      have hstep : ∀ x : {a // col a = true},
          orbitSet [s, t] (π x).1 = orbitSet [s, t] x.1 := fun x =>
        (orbitSet_apply (σ := t) (by simp) (s x.1)).trans (orbitSet_apply (by simp) x.1)
      induction k with
      | zero => simp
      | succ k ih => rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, hstep, ih]
      | pred k ih =>
        have h : π ((π ^ (-(k : ℤ) - 1)) a) = (π ^ (-(k : ℤ))) a := by
          rw [← Equiv.Perm.mul_apply, ← zpow_one_add]; congr 2; ring
        rw [ih, ← h, hstep]

omit [DecidableEq V] in
/-- A colour-reversing involution matches the two colours. -/
lemma two_mul_card_colour {s : Equiv.Perm V} (cs : ∀ a, col (s a) = !col a) :
    2 * Fintype.card {a // col a = true} = Fintype.card V := by
  let e : {a // col a = true} ≃ {a // ¬col a = true} :=
    s.subtypeEquiv fun a => by simp [cs]
  have h := Fintype.card_congr (Equiv.sumCompl fun a => col a = true)
  rw [Fintype.card_sum, ← Fintype.card_congr e] at h
  omega

/-- Three colour-reversing matchings glue to an orientable surface. -/
lemma exists_genus_matchings {s t u : Equiv.Perm V}
    (hs : ∀ a, s (s a) = a) (ht : ∀ a, t (t a) = a) (hu : ∀ a, u (u a) = a)
    (cs : ∀ a, col (s a) = !col a) (ct : ∀ a, col (t a) = !col a)
    (cu : ∀ a, col (u a) = !col a) :
    ∃ g : ℕ, 2 * (orbitCount [s, t] Finset.univ + orbitCount [t, u] Finset.univ +
      orbitCount [s, u] Finset.univ) + 4 * g =
        Fintype.card V + 4 * orbitCount [s, t, u] Finset.univ := by
  have nofix : ∀ {σ : Equiv.Perm V}, (∀ a, col (σ a) = !col a) → ∀ a, σ a ≠ a :=
    fun c a h => absurd (c a) (by rw [h]; cases col a <;> simp)
  have hle := orbitCount_add_le hs (nofix cs) ht (nofix ct) hu (nofix cu)
  have hmul : (t * s).subtypePerm (p := fun a => col a = true) (fun a => by simp [ct, cs]) =
      ((u * t).subtypePerm (p := fun a => col a = true) (fun a => by simp [cu, ct]))⁻¹ *
        (u * s).subtypePerm (p := fun a => col a = true) (fun a => by simp [cu, cs]) := by
    rw [eq_inv_mul_iff_mul_eq]
    exact Equiv.ext fun a => Subtype.ext (congr_arg u (ht (s a)))
  have hsign := congr_arg Equiv.Perm.sign hmul
  rw [map_mul, Equiv.Perm.sign_inv, sign_restrict_mul hs ht cs ct,
    sign_restrict_mul ht hu ct cu, sign_restrict_mul hs hu cs cu, ← pow_add] at hsign
  rw [Int.units_pow_eq_pow_mod_two, Int.units_pow_eq_pow_mod_two (-1) (_ + _ + (_ + _))] at hsign
  have hcard := two_mul_card_colour cs
  refine ⟨(Fintype.card {a // col a = true} + 2 * orbitCount [s, t, u] Finset.univ -
    (orbitCount [s, t] Finset.univ + orbitCount [t, u] Finset.univ +
      orbitCount [s, u] Finset.univ)) / 2, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one
      (Fintype.card {a // col a = true} + orbitCount [s, t] Finset.univ) with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one (Fintype.card {a // col a = true} +
      orbitCount [t, u] Finset.univ + (Fintype.card {a // col a = true} +
        orbitCount [s, u] Finset.univ)) with h' | h' <;>
    rw [h, h'] at hsign <;> first | omega | exact absurd hsign (by decide)

/-- The same count inside an invariant set. -/
theorem exists_genus_matchings_on {s t u : Equiv.Perm V} {W : Finset V}
    (hs : ∀ a, s (s a) = a) (ht : ∀ a, t (t a) = a) (hu : ∀ a, u (u a) = a)
    (cs : ∀ a, col (s a) = !col a) (ct : ∀ a, col (t a) = !col a)
    (cu : ∀ a, col (u a) = !col a)
    (Ws : ∀ a ∈ W, s a ∈ W) (Wt : ∀ a ∈ W, t a ∈ W) (Wu : ∀ a ∈ W, u a ∈ W) :
    ∃ g : ℕ, 2 * (orbitCount [s, t] W + orbitCount [t, u] W + orbitCount [s, u] W) + 4 * g =
      W.card + 4 * orbitCount [s, t, u] W := by
  have cl : ∀ {σ : Equiv.Perm V}, (∀ a, σ (σ a) = a) → (∀ a ∈ W, σ a ∈ W) →
      ∀ a, σ a ∈ W ↔ a ∈ W := fun h h' a => ⟨fun ha => h a ▸ h' _ ha, h' a⟩
  obtain ⟨g, hg⟩ := exists_genus_matchings (col := fun a : W => col a)
    (s := s.subtypePerm (cl hs Ws)) (t := t.subtypePerm (cl ht Wt))
    (u := u.subtypePerm (cl hu Wu))
    (fun a => Subtype.ext (hs a)) (fun a => Subtype.ext (ht a)) (fun a => Subtype.ext (hu a))
    (fun a => cs a) (fun a => ct a) (fun a => cu a)
  refine ⟨g, ?_⟩
  have e₁ := orbitCount_subtype W [⟨s, cl hs Ws⟩, ⟨t, cl ht Wt⟩]
  have e₂ := orbitCount_subtype W [⟨t, cl ht Wt⟩, ⟨u, cl hu Wu⟩]
  have e₃ := orbitCount_subtype W [⟨s, cl hs Ws⟩, ⟨u, cl hu Wu⟩]
  have e₄ := orbitCount_subtype W [⟨s, cl hs Ws⟩, ⟨t, cl ht Wt⟩, ⟨u, cl hu Wu⟩]
  simp only [List.map_cons, List.map_nil] at e₁ e₂ e₃ e₄
  rw [← e₁, ← e₂, ← e₃, ← e₄]
  simpa using hg

end parity

end Canon.BarNatan
