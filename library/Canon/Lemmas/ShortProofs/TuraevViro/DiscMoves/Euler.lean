/-
A connected starred set of triangles of Euler characteristic one is a disc.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Recognition
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Discs by the Euler characteristic

For a set of triangles whose stars are fans at a rim and cycles elsewhere, connected across its
edges and with `V + F = E + 1`, the boundary modulo two is injective and its image has the
dimension of the cycles, so the set is acyclic and therefore a disc.

## Main definitions

* `IsEdgeConnected D`: any two triangles are joined through common edges.

## Main results

* `isAcyclic_of_euler`: acyclicity.
* `disc_of_isStarred_euler`: the disc.
-/

namespace ShortProofs.TuraevViroExtended.DiscMoves

variable {U : Type*} [DecidableEq U]

/-- Any two triangles are joined by triangles in which neighbours share an edge. -/
def IsEdgeConnected (D : Finset (Finset U)) : Prop :=
  ∀ t ∈ D, ∀ t' ∈ D, Relation.ReflTransGen
    (fun a b => a ∈ D ∧ b ∈ D ∧ (a ∩ b).card = 2) t t'

variable {w : List U} {D : Finset (Finset U)}

/-- A set of triangles without boundary in a connected starred set is empty. -/
theorem eq_empty_of_boundarySum_eq_zero (h : IsStarred w D) (hconn : IsEdgeConnected D)
    {S : Finset (Finset U)} (hS : S ⊆ D) (hz : ∀ e ∈ edges D, boundarySum S e = 0) : S = ∅ := by
  have hstep : ∀ a b : Finset U, a ∈ D → b ∈ D → (a ∩ b).card = 2 → a ∈ S → b ∈ S := by
    intro a b ha hb hab haS
    obtain ⟨x, y, hxy, e⟩ := Finset.card_eq_two.1 hab
    have hm : ∀ i ∈ ({x, y} : Finset U), i ∈ a ∧ i ∈ b := fun i hi =>
      Finset.mem_inter.1 (e ▸ hi)
    obtain ⟨hxa, hxb⟩ := hm x (by simp)
    obtain ⟨hya, hyb⟩ := hm y (by simp)
    by_contra hbS
    have hne : a ≠ b := fun e => hbS (e ▸ haS)
    have hns : ¬IsSide w x y := by
      have key : ∀ {i j : U}, (i, j) ∈ sides w → i ∈ a → j ∈ a → i ∈ b → j ∈ b → False := by
        intro i j hp h1 h2 h3 h4
        obtain ⟨z, -, -, hf⟩ := h.filter_side hp
        have m1 : a ∈ D.filter fun t => i ∈ t ∧ j ∈ t := Finset.mem_filter.2 ⟨ha, h1, h2⟩
        have m2 : b ∈ D.filter fun t => i ∈ t ∧ j ∈ t := Finset.mem_filter.2 ⟨hb, h3, h4⟩
        rw [hf, Finset.mem_singleton] at m1 m2
        exact hne (m1.trans m2.symm)
      rintro (e | e)
      exacts [key e hxa hya hxb hyb, key e hya hxa hyb hxb]
    have hpair : D.filter (fun t => x ∈ t ∧ y ∈ t) = {a, b} := by
      refine (Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_).symm
      · rcases Finset.mem_insert.1 ht with rfl | ht
        · exact Finset.mem_filter.2 ⟨ha, hxa, hya⟩
        · obtain rfl := Finset.mem_singleton.1 ht
          exact Finset.mem_filter.2 ⟨hb, hxb, hyb⟩
      · rw [h.card_filter_of_not_isSide ha hxa hya hxy hns, Finset.card_pair hne]
    have hSf : S.filter (fun t => x ∈ t ∧ y ∈ t) = {a} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨ht, hxt, hyt⟩ => ?_, fun e => e ▸ ⟨haS, hxa, hya⟩⟩
      have : t ∈ ({a, b} : Finset (Finset U)) :=
        hpair ▸ Finset.mem_filter.2 ⟨hS ht, hxt, hyt⟩
      rcases Finset.mem_insert.1 this with e | e
      · exact e
      · exact absurd (Finset.mem_singleton.1 e ▸ ht) hbS
    have := hz _ ((mem_edges_pair hxy).2 ⟨a, ha, hxa, hya⟩)
    rw [boundarySum_pair, hSf, Finset.card_singleton, Nat.cast_one] at this
    exact one_ne_zero this
  by_contra hne
  obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2 hne
  have hall : D ⊆ S := by
    intro t' ht'
    have := hconn t (hS ht) t' ht'
    induction this with
    | refl => exact ht
    | tail _ hr ih => exact hstep _ _ hr.1 hr.2.1 hr.2.2 (ih hr.1)
  obtain rfl : S = D := hS.antisymm hall
  obtain ⟨p, hp⟩ : ∃ p, p ∈ sides w := by
    cases w with
    | nil => exact absurd h.three_le_length (by simp)
    | cons a l => exact ⟨_, (exists_mem_sides (List.mem_cons_self (a := a) (l := l))).1.choose_spec⟩
  have he : ({p.1, p.2} : Finset U) ∈ sideEdges w :=
    Finset.mem_image.2 ⟨p, List.mem_toFinset.2 hp, rfl⟩
  have := hz _ (h.sideEdges_subset he)
  rw [h.boundarySum_self (h.sideEdges_subset he), if_pos he] at this
  exact one_ne_zero this

/-- In a connected set of triangles one vertex and the edges generate all vertices. -/
theorem eq_top_of_edges (hconn : IsEdgeConnected D) {v₀ : U} (hv₀ : v₀ ∈ D.biUnion id)
    (R : Submodule (ZMod 2) ({v // v ∈ D.biUnion id} → ZMod 2))
    (h₀ : Pi.single ⟨v₀, hv₀⟩ 1 ∈ R)
    (hedge : ∀ x y (hx : x ∈ D.biUnion id) (hy : y ∈ D.biUnion id), x ≠ y → {x, y} ∈ edges D →
      Pi.single ⟨x, hx⟩ (1 : ZMod 2) + Pi.single ⟨y, hy⟩ 1 ∈ R) : R = ⊤ := by
  have htri : ∀ t ∈ D, ∀ x y (hx : x ∈ D.biUnion id) (hy : y ∈ D.biUnion id),
      x ∈ t → y ∈ t → Pi.single ⟨x, hx⟩ (1 : ZMod 2) ∈ R →
        Pi.single ⟨y, hy⟩ (1 : ZMod 2) ∈ R := by
    intro t ht x y hx hy hxt hyt hR
    by_cases hxy : x = y
    · subst hxy
      exact hR
    · exact (R.add_mem_iff_right hR).1
        (hedge x y hx hy hxy ((mem_edges_pair hxy).2 ⟨t, ht, hxt, hyt⟩))
  obtain ⟨t₀, ht₀, hvt₀⟩ := Finset.mem_biUnion.1 hv₀
  have hall : ∀ t ∈ D, ∀ x (hx : x ∈ D.biUnion id), x ∈ t →
      Pi.single ⟨x, hx⟩ (1 : ZMod 2) ∈ R := by
    intro t ht
    have := hconn t₀ ht₀ t ht
    induction this with
    | refl => exact fun x hx hxt => htri _ ht₀ v₀ x hv₀ hx hvt₀ hxt h₀
    | @tail a b _ hr ih =>
      intro x hx hxt
      obtain ⟨y, hy⟩ : (a ∩ b).Nonempty := Finset.card_pos.1 (by rw [hr.2.2]; omega)
      obtain ⟨hya, hyb⟩ := Finset.mem_inter.1 hy
      have hym : y ∈ D.biUnion id := Finset.mem_biUnion.2 ⟨a, hr.1, hya⟩
      exact htri b hr.2.1 y x hym hx hyb hxt (ih hr.1 y hym hya)
  rw [eq_top_iff]
  intro f _
  rw [← Finset.univ_sum_single f]
  refine R.sum_mem fun v _ => ?_
  obtain ⟨t, ht, hvt⟩ := Finset.mem_biUnion.1 v.2
  have := R.smul_mem (f v) (hall t ht v.1 v.2 hvt)
  rwa [← Pi.single_smul', smul_eq_mul, mul_one] at this

open Module in
/-- A linear map onto all but one direction has a small kernel. -/
theorem finrank_ker_add_le {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [AddCommGroup N] [Module K N] [FiniteDimensional K N]
    (f : M →ₗ[K] N) (s : N) (htop : LinearMap.range f ⊔ Submodule.span K {s} = ⊤) :
    finrank K (LinearMap.ker f) + finrank K N ≤ finrank K M + 1 := by
  have hle := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f)
    (Submodule.span K {s})
  rw [htop, finrank_top] at hle
  have hs : finrank K (Submodule.span K {s}) ≤ 1 := by
    simpa using finrank_span_le_card (R := K) ({s} : Set N)
  have := LinearMap.finrank_range_add_finrank_ker f
  omega

open Module in
/-- **Connectedness and `V + F = E + 1` give acyclicity.** -/
theorem isAcyclic_of_euler (h : IsStarred w D) (hconn : IsEdgeConnected D)
    (heuler : (D.biUnion id).card + D.card = (edges D).card + 1) : IsAcyclic D := by
  refine ⟨fun S hS hz => eq_empty_of_boundarySum_eq_zero h hconn hS hz, ?_⟩
  intro Z hZ heven
  let d₂ : ({t // t ∈ D} → ZMod 2) →ₗ[ZMod 2] ({e // e ∈ edges D} → ZMod 2) :=
    (Matrix.of fun (e : {e // e ∈ edges D}) (t : {t // t ∈ D}) =>
      if e.1 ⊆ t.1 then (1 : ZMod 2) else 0).mulVecLin
  let d₁ : ({e // e ∈ edges D} → ZMod 2) →ₗ[ZMod 2] ({v // v ∈ D.biUnion id} → ZMod 2) :=
    (Matrix.of fun (v : {v // v ∈ D.biUnion id}) (e : {e // e ∈ edges D}) =>
      if v.1 ∈ e.1 then (1 : ZMod 2) else 0).mulVecLin
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  let supp : ({t // t ∈ D} → ZMod 2) → Finset (Finset U) := fun f =>
    (Finset.univ.filter fun t => f t = 1).image Subtype.val
  have hsupp : ∀ f, supp f ⊆ D := fun f t ht => by
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht
    exact s.2
  have hd₂ : ∀ f e, d₂ f e = boundarySum (supp f) e.1 := fun f e => by
    simp only [d₂, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [boundarySum, Finset.filter_image, Finset.card_image_of_injective _
      Subtype.val_injective, ← Finset.sum_boole, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases h01 (f t) with e' | e' <;> simp [e']
  have hd₁ : ∀ g v, d₁ g v =
      ∑ e ∈ Finset.univ.filter (fun e : {e // e ∈ edges D} => v.1 ∈ e.1), g e := fun g v => by
    simp only [d₁, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_filter]
  have hcomp : LinearMap.range d₂ ≤ LinearMap.ker d₁ := by
    rintro g ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    funext v
    rw [hd₁, Pi.zero_apply]
    simp only [hd₂]
    have key := sum_boundarySum (S := supp f) (E := edges D) v.1
      (fun t ht => h.card_eq t (hsupp f ht)) (fun e he => card_of_mem_edges he)
      (Finset.biUnion_subset_biUnion_of_subset_left _ (hsupp f))
    rw [← key]
    refine Finset.sum_bij (fun e _ => e.1) (fun e he => ?_) (fun e _ e' _ hee => Subtype.ext hee)
      (fun e he => ?_) fun _ _ => rfl
    · exact Finset.mem_filter.2 ⟨e.2, (Finset.mem_filter.1 he).2⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
      exact ⟨⟨e, h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, rfl⟩
  have hinj : Function.Injective d₂ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hS : supp f = ∅ := eq_empty_of_boundarySum_eq_zero h hconn (hsupp f) fun e he => by
      rw [← hd₂ f ⟨e, he⟩, hf]
      rfl
    funext t
    rcases h01 (f t) with e | e
    · exact e
    · have : t.1 ∈ supp f :=
        Finset.mem_image.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩, rfl⟩
      exact absurd (hS ▸ this) (Finset.notMem_empty _)
  -- the vertices are joined by edges
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ ∈ D.biUnion id := by
    obtain ⟨x, hx⟩ : ∃ x, x ∈ w := List.exists_mem_of_length_pos (by
      have := h.three_le_length; omega)
    obtain ⟨⟨j, hj⟩, -⟩ := exists_mem_sides hx
    obtain ⟨z, -, -, hf⟩ := h.filter_side hj
    obtain ⟨ht, hxt, -⟩ := Finset.mem_filter.1 (hf.symm ▸ Finset.mem_singleton_self _ :
      ({x, j, z} : Finset U) ∈ D.filter fun t => x ∈ t ∧ j ∈ t)
    exact ⟨x, Finset.mem_biUnion.2 ⟨_, ht, hxt⟩⟩
  let δ : {v // v ∈ D.biUnion id} → ({v // v ∈ D.biUnion id} → ZMod 2) := fun v => Pi.single v 1
  have htop : LinearMap.range d₁ ⊔ Submodule.span (ZMod 2) {δ ⟨v₀, hv₀⟩} = ⊤ := by
    refine eq_top_of_edges hconn hv₀ _
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) fun x y hx hy hxy he => ?_
    refine Submodule.mem_sup_left ⟨Pi.single ⟨{x, y}, he⟩ 1, ?_⟩
    funext v
    rw [hd₁, Finset.sum_pi_single', Pi.add_apply]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Pi.single_apply, Subtype.ext_iff]
    by_cases h1 : v.1 = x <;> by_cases h2 : v.1 = y <;> simp [h1, h2, hxy, Ne.symm hxy]
  have hker : finrank (ZMod 2) (LinearMap.ker d₁) ≤ finrank (ZMod 2) (LinearMap.range d₂) := by
    have hk := finrank_ker_add_le d₁ (δ ⟨v₀, hv₀⟩) htop
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hk
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    omega
  let g : {e // e ∈ edges D} → ZMod 2 := fun e => if e.1 ∈ Z then 1 else 0
  have hg : g ∈ LinearMap.ker d₁ := by
    rw [LinearMap.mem_ker]
    funext v
    rw [hd₁, Pi.zero_apply, Finset.sum_boole, Finset.filter_filter]
    refine (ZMod.natCast_eq_zero_iff_even).2 ?_
    convert heven v.1 using 1
    refine Finset.card_bij (fun e _ => e.1) (fun e he => ?_) (fun e _ e' _ hee => Subtype.ext hee)
      fun e he => ?_
    · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 he
      exact Finset.mem_filter.2 ⟨h2, h1⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
      exact ⟨⟨e, hZ h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, h1⟩, rfl⟩
  rw [← Submodule.eq_of_le_of_finrank_le hcomp hker] at hg
  obtain ⟨f, hf⟩ := hg
  exact ⟨supp f, hsupp f, fun e he => by rw [← hd₂ f ⟨e, he⟩, hf]⟩

/-- **A connected set of triangles with fans at a rim, cycles elsewhere and Euler characteristic
one is a disc.** -/
theorem disc_of_isStarred_euler (h : IsStarred w D) (hconn : IsEdgeConnected D)
    (heuler : (D.biUnion id).card + D.card = (edges D).card + 1) : Disc w D :=
  disc_of_isStarred_isAcyclic h (isAcyclic_of_euler h hconn heuler)

end ShortProofs.TuraevViroExtended.DiscMoves
