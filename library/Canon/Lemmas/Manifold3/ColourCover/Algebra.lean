/-
The flat subgroups of the reflection group of a two-coloured graph of faces.
-/
import Canon.Lemmas.GroupTheory.CoxeterExtension.Colouring
import Canon.Lemmas.GroupTheory.CoxeterExtension.GenInjective
import Canon.Lemmas.GroupTheory.RightAngledCoxeter.Centraliser
import Canon.Lemmas.GroupTheory.RightAngledCoxeter.Extension
import Canon.Lemmas.Manifold3.ColourCover.Basic

/-!
# Flat subgroups over a two-coloured pattern

Let a torsion-free group act on a two-coloured graph of faces as on that of the lifted discs of a
pattern, so that two faces of one colour have at most two neighbours in common.  In the extension
of the right-angled Coxeter group of the graph a free abelian subgroup of rank two is conjugate
into the acting group or into the group of a square, and the elements commuting with the
translation along two opposite vertices of a square lie in the group of that square.  Two squares
meet the colour kernel trivially, and the acting group is malnormal.

## Main definitions

* `Manifold3.IsMedialSquare`: four faces round a square.

## Main results

* `Manifold3.IsMedialGraph.exists_conj_le_range_or_square`
* `Manifold3.IsMedialGraph.mem_closure_of_commute_translation`
* `Manifold3.IsMedialGraph.eq_one_of_mem_squares`
* `Manifold3.IsMedialGraph.mem_range_incl_of_conj`
-/

open CoxeterExtension SemidirectProduct SimpleGraph

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

namespace Manifold3

/-- Plain `a`, `c` and shaded `v`, `v'`, each plain one adjacent to each shaded one. -/
structure IsMedialSquare {F : Type} (D : SimpleGraph F) (κ : F → Bool) (a c v v' : F) : Prop where
  /-- The plain faces differ. -/
  plain_ne : a ≠ c
  /-- The shaded faces differ. -/
  shaded_ne : v ≠ v'
  /-- The first face is plain. -/
  plain_left : κ a = false
  /-- The second face is plain. -/
  plain_right : κ c = false
  /-- The third face is shaded. -/
  shaded_left : κ v = true
  /-- The fourth face is shaded. -/
  shaded_right : κ v' = true
  /-- The first is adjacent to the third. -/
  adj_left_left : D.Adj a v
  /-- The first is adjacent to the fourth. -/
  adj_left_right : D.Adj a v'
  /-- The second is adjacent to the third. -/
  adj_right_left : D.Adj c v
  /-- The second is adjacent to the fourth. -/
  adj_right_right : D.Adj c v'

namespace IsMedialGraph

variable {G : Type} [Group G] {F : Type} [MulAction G F] {D : SimpleGraph F} {κ : F → Bool}
  (hM : IsMedialGraph G D κ)

omit hM in
/-- An element supported in a set of faces is in the group of its reflections. -/
private theorem mem_closure_of_retraction (hD : IsInvariant G D) {S : Set F}
    {x : D.coxeterMatrix.Group} (hx : D.coxeterRetraction S x = x) :
    (inl x : Ext hD) ∈ Subgroup.closure (gen hD '' S) := by
  rw [← hx]
  clear hx
  induction x using D.coxeterMatrix.toCoxeterSystem.simple_induction_left with
  | one => simp [one_mem]
  | mul_simple_left x w ih =>
    rw [map_mul, map_mul]
    refine mul_mem ?_ ih
    by_cases hw : w ∈ S
    · rw [D.coxeterRetraction_simple_of_mem hw]
      exact Subgroup.subset_closure ⟨w, hw, rfl⟩
    · rw [D.coxeterRetraction_simple_of_notMem hw, map_one]
      exact one_mem _

omit hM in
/-- An element of the group of the reflections of a set of faces is a Coxeter element supported
in it. -/
private theorem retraction_of_mem_closure (hD : IsInvariant G D) {S : Set F} {z : Ext hD}
    (hz : z ∈ Subgroup.closure (gen hD '' S)) :
    ∃ x, D.coxeterRetraction S x = x ∧ inl x = z := by
  have h : Subgroup.closure (gen hD '' S) ≤
      ((D.coxeterRetraction S).eqLocus (MonoidHom.id _)).map
        (SemidirectProduct.inl : _ →* Ext hD) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, D.coxeterRetraction_simple_of_mem hw, rfl⟩
  obtain ⟨x, hx, hxz⟩ := h hz
  exact ⟨x, hx, hxz⟩

include hM

/-- Faces with a common neighbour have one colour. -/
theorem colour_eq_of_common {p q u : F} (hp : D.Adj u p) (hq : D.Adj u q) : κ p = κ q := by
  have h₁ := hM.colour_ne u p hp
  have h₂ := hM.colour_ne u q hq
  revert h₁ h₂
  generalize κ p = x
  generalize κ q = y
  generalize κ u = z
  revert x y z
  decide

/-- Faces of one colour are not adjacent. -/
theorem not_adj_of_colour_eq {p q : F} (h : κ p = κ q) : ¬ D.Adj p q :=
  fun e => hM.colour_ne p q e h

variable (h2 : ∀ u v, u ≠ v → κ u = true → κ v = true →
  {a | D.Adj u a ∧ D.Adj v a}.encard ≤ 2)
include h2

/-- Two faces of one colour have at most two neighbours in common. -/
theorem encard_common_le {p q : F} (hne : p ≠ q) (h : κ p = κ q) :
    (D.neighborSet p ∩ D.neighborSet q).encard ≤ 2 := by
  rcases hp : κ p with _ | _
  · refine le_of_eq_of_le (congrArg Set.encard ?_) (hM.ncard_common p q hne hp (h ▸ hp))
    ext v
    exact ⟨fun hv => ⟨hv.1.symm, hv.2.symm⟩, fun hv => ⟨hv.1.symm, hv.2.symm⟩⟩
  · refine le_of_eq_of_le (congrArg Set.encard ?_) (h2 p q hne hp (h ▸ hp))
    ext v
    rfl

/-- Two different common neighbours are all the common neighbours. -/
theorem common_eq_pair {p q u v : F} (hne : p ≠ q) (huv : u ≠ v) (hup : D.Adj u p)
    (huq : D.Adj u q) (hvp : D.Adj v p) (hvq : D.Adj v q) :
    D.neighborSet p ∩ D.neighborSet q = {u, v} := by
  refine (Set.Finite.eq_of_subset_of_encard_le (s := {u, v}) (Set.toFinite _) ?_ ?_).symm
  · rintro w (rfl | rfl)
    exacts [⟨hup.symm, huq.symm⟩, ⟨hvp.symm, hvq.symm⟩]
  · rw [Set.encard_pair huv]
    exact hM.encard_common_le h2 hne (hM.colour_eq_of_common hup huq)

variable (htf : ∀ (g : G) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1)
include htf

/-- **Centralisers.**  What commutes with an element of infinite order written in two faces
`p`, `q` with the common neighbours `u`, `v` is written in these four. -/
theorem mem_closure_of_commute {p q u v : F} (hne : p ≠ q) (huv : u ≠ v) (hup : D.Adj u p)
    (huq : D.Adj u q) (hvp : D.Adj v p) (hvq : D.Adj v q) {e : D.coxeterMatrix.Group}
    (he : D.coxeterRetraction {p, q} e = e) (hinf : ¬ IsOfFinOrder e)
    {z : Ext hM.invariant} (hz : Commute z (inl e)) :
    z ∈ Subgroup.closure (gen hM.invariant '' {p, q, u, v}) := by
  set x := z.right with hx
  have hl : z.left * autHom hM.invariant x e = e * z.left := by
    simpa [hx] using congrArg SemidirectProduct.left hz.eq
  have himg := D.coxeterRetraction_image_autHom hM.invariant x he
  have hconj : z.left⁻¹ * e * z.left = autHom hM.invariant x e := by
    rw [mul_assoc, ← hl, inv_mul_cancel_left]
  obtain ⟨hpi, hqi⟩ := pair_subset_of_conj (K := (x • ·) '' {p, q}) he hinf (hconj ▸ himg)
  rw [Set.image_pair] at hpi hqi
  -- the acting part keeps the pair, so its square fixes a face
  have hfix : x ^ 2 • p = p := by
    rw [pow_two, mul_smul]
    rcases hpi with h | h
    · rw [← h, ← h]
    · rcases hqi with h' | h'
      · rw [← h', show x • q = p from h.symm]
      · exact absurd (h.trans h'.symm) hne
  have hx1 : x = 1 := htf x 2 two_ne_zero (hM.eq_one_of_smul_eq _ p hfix)
  have hz' : z = inl z.left := SemidirectProduct.ext rfl hx1
  have hcomm : Commute z.left e := by
    rw [commute_iff_eq, ← hl, hx1, map_one, MulAut.one_apply]
  have hsupp := coxeterRetraction_eq_self_of_commute he hinf hcomm
  rw [hM.common_eq_pair h2 hne huv hup huq hvp hvq] at hsupp
  rw [hz']
  refine mem_closure_of_retraction hM.invariant (coxeterRetraction_eq_self_of_subset ?_ hsupp)
  rintro w ((rfl | rfl) | (rfl | rfl)) <;> simp

/-- **The flat subgroups.**  Two commuting elements without a relation between their powers are
conjugate into the acting group or into the group of a square. -/
theorem exists_conj_mem_range_or_square {g h : Ext hM.invariant} (hgh : Commute g h)
    (hind : ∀ i j : ℤ, g ^ i * h ^ j = 1 → i = 0 ∧ j = 0) :
    (∃ w, w⁻¹ * g * w ∈ (incl hM.invariant).range ∧ w⁻¹ * h * w ∈ (incl hM.invariant).range) ∨
      ∃ a c v v', IsMedialSquare D κ a c v v' ∧
        ∃ w, w⁻¹ * g * w ∈ Subgroup.closure (gen hM.invariant '' {a, c, v, v'}) ∧
          w⁻¹ * h * w ∈ Subgroup.closure (gen hM.invariant '' {a, c, v, v'}) := by
  rcases exists_conj_inr_or_exists_commute_pair
      (fun x y _ hxy i j u hu => hxy i j (hM.eq_one_of_smul_eq _ u hu)) hgh hind with
    ⟨a, ha, hb⟩ | ⟨a, e, i, j, u, v, heq, hinf, huv, -, ⟨x, hx, -, hxu, -⟩ | ⟨hsupp, -, -⟩⟩
  · refine Or.inl ⟨inl a, ⟨g.right, ?_⟩, h.right, ?_⟩
    · conv_rhs => rw [ha]
      simp [incl, mul_assoc]
    · conv_rhs => rw [hb]
      simp [incl, mul_assoc]
  · exact absurd ((hM.eq_one_of_smul_eq _ u hxu) ▸ IsOfFinOrder.one) hx
  · -- the support is a pair and spans a square with the two faces
    obtain ⟨p, hp, q, hq, hpq, -⟩ := exists_pair_of_not_isOfFinOrder hsupp hinf
    have hN := hM.common_eq_pair h2 huv hpq hp.1.symm hp.2.symm hq.1.symm hq.2.symm
    rw [hN] at hsupp
    have hcomm : ∀ z, Commute z (g ^ i * h ^ j) →
        (inl a)⁻¹ * z * inl a ∈
          Subgroup.closure (gen hM.invariant '' {p, q, u, v}) := fun z hz => by
      refine hM.mem_closure_of_commute h2 htf hpq huv hp.1 hq.1 hp.2 hq.2 hsupp hinf ?_
      have := hz.map (MulAut.conj ((inl a : Ext hM.invariant))⁻¹).toMonoidHom
      simpa [heq, mul_assoc] using this
    have hg := hcomm g (((Commute.refl g).zpow_right i).mul_right (hgh.zpow_right j))
    have hh := hcomm h ((hgh.symm.zpow_right i).mul_right ((Commute.refl h).zpow_right j))
    have hcp := hM.colour_eq_of_common hp.1 hq.1
    have hcu := hM.colour_eq_of_common hp.1.symm hp.2.symm
    rcases hκ : κ p with _ | _
    · have hu : κ u = true := Bool.eq_true_of_not_eq_false fun e' =>
        hM.colour_ne u p hp.1 (e'.trans hκ.symm)
      exact Or.inr ⟨p, q, u, v, ⟨hpq, huv, hκ, hcp ▸ hκ, hu, hcu ▸ hu, hp.1.symm, hp.2.symm,
        hq.1.symm, hq.2.symm⟩, _, hg, hh⟩
    · have hu : κ u = false := Bool.eq_false_of_not_eq_true fun e' =>
        hM.colour_ne u p hp.1 (e'.trans hκ.symm)
      have hset : ({p, q, u, v} : Set F) = {u, v, p, q} := by
        ext w
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hset] at hg hh
      exact Or.inr ⟨u, v, p, q, ⟨huv, hpq, hu, hcu ▸ hu, hκ, hcp ▸ hκ, hp.1, hq.1, hp.2, hq.2⟩,
        _, hg, hh⟩

/-- **Free abelian subgroups of rank two** are conjugate into the acting group or into the group
of a square. -/
theorem exists_conj_le_range_or_square (A : Subgroup (Ext hM.invariant))
    (hA : Nonempty (A ≃* Multiplicative (ℤ × ℤ))) :
    (∃ w, ∀ z ∈ A, w⁻¹ * z * w ∈ (incl hM.invariant).range) ∨
      ∃ a c v v', IsMedialSquare D κ a c v v' ∧
        ∃ w, ∀ z ∈ A, w⁻¹ * z * w ∈ Subgroup.closure (gen hM.invariant '' {a, c, v, v'}) := by
  obtain ⟨e⟩ := hA
  let f : Multiplicative (ℤ × ℤ) →* Ext hM.invariant := A.subtype.comp e.symm.toMonoidHom
  set g := f (.ofAdd (1, 0))
  set h := f (.ofAdd (0, 1))
  have hdec : ∀ i j : ℤ, g ^ i * h ^ j = f (.ofAdd (i, j)) := fun i j => by
    rw [← map_zpow f, ← map_zpow f, ← map_mul f, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
    simp
  have hgen : ∀ z ∈ A, ∀ (K : Subgroup (Ext hM.invariant)) w, w⁻¹ * g * w ∈ K →
      w⁻¹ * h * w ∈ K → w⁻¹ * z * w ∈ K := fun z hz K w hg hh => by
    obtain ⟨⟨i, j⟩, hij⟩ := Multiplicative.ofAdd.surjective (e ⟨z, hz⟩)
    have hzf : z = g ^ i * h ^ j := by
      rw [hdec, hij]
      simp [f]
    have := mul_mem (zpow_mem hg i) (zpow_mem hh j)
    rw [show w⁻¹ * g * w = MulAut.conj w⁻¹ g by simp, show w⁻¹ * h * w = MulAut.conj w⁻¹ h by simp,
      ← map_zpow (MulAut.conj w⁻¹) g, ← map_zpow (MulAut.conj w⁻¹) h,
      ← map_mul (MulAut.conj w⁻¹), ← hzf] at this
    simpa using this
  have hind : ∀ i j : ℤ, g ^ i * h ^ j = 1 → i = 0 ∧ j = 0 := fun i j hij => by
    rw [hdec, ← map_one f] at hij
    have := Multiplicative.ofAdd.injective
      ((show Function.Injective f from A.subtype_injective.comp e.symm.injective) hij)
    simpa using this
  rcases hM.exists_conj_mem_range_or_square h2 htf
      (show Commute g h from (Commute.all _ _).map f) hind with
    ⟨w, hg, hh⟩ | ⟨a, c, v, v', hs, w, hg, hh⟩
  · exact Or.inl ⟨w, fun z hz => hgen z hz _ w hg hh⟩
  · exact Or.inr ⟨a, c, v, v', hs, w, fun z hz => hgen z hz _ w hg hh⟩

/-- **Centralisers of translations.**  What commutes with a nonzero power of the product of the
two plain reflections of a square lies in the group of that square. -/
theorem mem_closure_of_commute_translation {a c v v' : F} (hs : IsMedialSquare D κ a c v v')
    {n : ℤ} (hn : n ≠ 0) {z : Ext hM.invariant}
    (hz : Commute z ((gen hM.invariant a * gen hM.invariant c) ^ n)) :
    z ∈ Subgroup.closure (gen hM.invariant '' {a, c, v, v'}) := by
  set e : D.coxeterMatrix.Group := (D.coxeterMatrix.toCoxeterSystem.simple a *
    D.coxeterMatrix.toCoxeterSystem.simple c) ^ n with he
  have hinl : (inl e : Ext hM.invariant) = (gen hM.invariant a * gen hM.invariant c) ^ n := by
    rw [he, map_zpow, map_mul]
    rfl
  refine hM.mem_closure_of_commute h2 htf hs.plain_ne hs.shaded_ne hs.adj_left_left.symm
    hs.adj_right_left.symm hs.adj_left_right.symm hs.adj_right_right.symm (e := e) ?_ ?_
    (hinl ▸ hz)
  · rw [he, map_zpow, map_mul, D.coxeterRetraction_simple_of_mem (by simp),
      D.coxeterRetraction_simple_of_mem (by simp)]
  · intro hf
    have hnot := not_isOfFinOrder_gen_mul_gen hM.invariant hs.plain_ne
      (hM.not_adj_of_colour_eq (hs.plain_left.trans hs.plain_right.symm))
    have := MonoidHom.isOfFinOrder (SemidirectProduct.inl : _ →* Ext hM.invariant) hf
    rw [hinl] at this
    obtain ⟨m, hm, h1⟩ := isOfFinOrder_iff_zpow_eq_one.1 this
    rw [← zpow_mul] at h1
    exact hnot (isOfFinOrder_iff_zpow_eq_one.2 ⟨n * m, mul_ne_zero hn hm, h1⟩)

/-- **Two squares meet the colour kernel trivially.** -/
theorem eq_one_of_mem_squares {a c v v' a' c' w w' : F} (hs : IsMedialSquare D κ a c v v')
    (hs' : IsMedialSquare D κ a' c' w w') (hne : ({a, c, v, v'} : Set F) ≠ {a', c', w, w'})
    {z : Ext hM.invariant} (hz : z ∈ Subgroup.closure (gen hM.invariant '' {a, c, v, v'}))
    (hz' : z ∈ Subgroup.closure (gen hM.invariant '' {a', c', w, w'}))
    (hker : z ∈ (colourHom hM.invariant κ hM.colour_smul).ker) : z = 1 := by
  refine eq_one_of_pow_eq_one_of_colour hM.invariant κ hM.colour_smul hM.colour_ne htf hker
    two_ne_zero ?_
  obtain ⟨x, hx, rfl⟩ := retraction_of_mem_closure hM.invariant hz
  obtain ⟨y, hy, hxy⟩ := retraction_of_mem_closure hM.invariant hz'
  rw [inl_injective hxy] at hy
  rw [← map_pow, pow_two, mul_self_eq_one_of_isClique ?_ (coxeterRetraction_inter_eq_self hx hy),
    map_one]
  -- in both squares two faces of one colour determine the square
  have key : ∀ {a c v v' p q : F}, IsMedialSquare D κ a c v v' →
      p ∈ ({a, c, v, v'} : Set F) → q ∈ ({a, c, v, v'} : Set F) → p ≠ q → κ p = κ q →
      ({a, c, v, v'} : Set F) = {p, q} ∪ (D.neighborSet p ∩ D.neighborSet q) := by
    intro a c v v' p q hs hp hq hpq hκ
    have h₁ := hM.common_eq_pair h2 hs.plain_ne hs.shaded_ne hs.adj_left_left.symm
      hs.adj_right_left.symm hs.adj_left_right.symm hs.adj_right_right.symm
    have h₂ := hM.common_eq_pair h2 hs.shaded_ne hs.plain_ne hs.adj_left_left
      hs.adj_left_right hs.adj_right_left hs.adj_right_right
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl hpq
        | (simp [hs.plain_left, hs.plain_right, hs.shaded_left, hs.shaded_right] at hκ; done)
        | (first | rw [h₁] | rw [Set.inter_comm, h₁] | rw [h₂] | rw [Set.inter_comm, h₂]
           ext z
           simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
           tauto)
  intro p hp q hq hpq
  by_cases hκ : κ p = κ q
  · exact absurd ((key hs hp.1 hq.1 hpq hκ).trans (key hs' hp.2 hq.2 hpq hκ).symm) hne
  have hadj : ∀ {p q}, p ∈ ({a, c, v, v'} : Set F) → q ∈ ({a, c, v, v'} : Set F) →
      κ p = false → κ q = true → D.Adj p q := by
    intro p q hp hq hκp hκq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      first
        | exact hs.adj_left_left
        | exact hs.adj_left_right
        | exact hs.adj_right_left
        | exact hs.adj_right_right
        | simp [hs.plain_left, hs.plain_right, hs.shaded_left, hs.shaded_right] at hκp hκq
  rcases hκp : κ p with _ | _
  · exact hadj hp.1 hq.1 hκp (Bool.eq_true_of_not_eq_false fun e => hκ (hκp.trans e.symm))
  · exact (hadj hq.1 hp.1
      (Bool.eq_false_of_not_eq_true fun e => hκ (hκp.trans e.symm)) hκp).symm

omit h2 in
/-- **The acting group is malnormal**: an element conjugating a nontrivial element of it into it
lies in it. -/
theorem mem_range_incl_of_conj {g : G} (hg : g ≠ 1) {z : Ext hM.invariant}
    (hz : z⁻¹ * incl hM.invariant g * z ∈ (incl hM.invariant).range) :
    z ∈ (incl hM.invariant).range := by
  classical
  obtain ⟨g', hg'⟩ := hz
  have he : incl hM.invariant g * z = z * incl hM.invariant g' := by
    rw [hg']
    group
  have hl : autHom hM.invariant g z.left = z.left := by
    simpa [incl] using congrArg SemidirectProduct.left he
  refine ⟨z.right, SemidirectProduct.ext ?_ (by simp)⟩
  -- a smallest support of the Coxeter part is kept by `g`
  have hne : {S : Finset F | D.coxeterRetraction S z.left = z.left}.Nonempty :=
    D.exists_finset_coxeterRetraction_eq_self z.left
  set U := Function.argminOn Finset.card {S : Finset F | D.coxeterRetraction S z.left = z.left} hne
  have hU : D.coxeterRetraction U z.left = z.left :=
    Function.argminOn_mem Finset.card {S : Finset F | D.coxeterRetraction S z.left = z.left} hne
  rcases U.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · rw [h0, Finset.coe_empty, coxeterRetraction_empty] at hU
    simp [incl, ← hU]
  · exfalso
    have himg := D.coxeterRetraction_image_autHom hM.invariant g hU
    rw [hl, ← Finset.coe_image] at himg
    have hint := coxeterRetraction_inter_eq_self hU himg
    rw [← Finset.coe_inter] at hint
    have hle : U.card ≤ (U ∩ U.image (g • ·)).card := Function.argminOn_le Finset.card
      {S : Finset F | D.coxeterRetraction S z.left = z.left} hint
    have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle
    have hsub : U ⊆ U.image (g • ·) := fun y hy =>
      (Finset.mem_inter.1 (heq.symm.subset hy)).2
    obtain ⟨m, hm, hfix⟩ := exists_pow_smul_eq_of_image_eq (MulAction.injective g)
      (Finset.eq_of_subset_of_card_le hsub
        (Finset.card_image_of_injective _ (MulAction.injective g)).le).symm hx
    exact hg (htf g m hm.ne' (hM.eq_one_of_smul_eq _ x hfix))

end IsMedialGraph

end Manifold3

end
