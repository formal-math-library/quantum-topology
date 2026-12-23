/-
Colourings of equivariant triangles and their boundaries.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.FreeColouring
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.Abel

/-!
# Changes of colourings of triangles

A free group acts freely on triangles, every edge of which lies in exactly two of them.  A
colouring with finitely many changes is a sum of the colourings by the cones of the free group and
of a colouring of finitely many triangles, so a cocycle that kills the boundaries of the cones
sums to zero over the edges where any such colouring changes.

## Main results

* `LowDimensionalTopology.Polyhedron.TriangleAction.boundarySum_eq_zero`
-/

open Finset Function
open scoped Pointwise Classical

noncomputable section

namespace LowDimensionalTopology.Polyhedron

variable {α : Type*} {k : ℕ}

/-- The triangles containing an edge. -/
def edgeStar (T : Set (Finset α)) (e : Finset α) : Set (Finset α) :=
  {t | e.card = 2 ∧ t ∈ T ∧ e ⊆ t}

/-- The change of a colouring of the triangles across an edge. -/
def jump (T : Set (Finset α)) (F : Finset α → ZMod 2) (e : Finset α) : ZMod 2 :=
  ∑ᶠ t ∈ edgeStar T e, F t

/-- The sum of a function of the edges over the edges across which a colouring changes. -/
def boundarySum (T : Set (Finset α)) (ω : Finset α → ZMod 2) (F : Finset α → ZMod 2) : ZMod 2 :=
  ∑ᶠ e, jump T F e * ω e

/-- Colourings that agree on the triangles change alike. -/
theorem jump_congr {T : Set (Finset α)} {F F' : Finset α → ZMod 2} (h : ∀ t ∈ T, F t = F' t) :
    jump T F = jump T F' :=
  funext fun _ => finsum_mem_congr rfl fun _ ht => h _ ht.2.1

/-- A colouring of finitely many triangles changes finitely often. -/
theorem finite_support_jump_of_finite {T : Set (Finset α)} {F : Finset α → ZMod 2}
    (hF : {t | t ∈ T ∧ F t ≠ 0}.Finite) : (support (jump T F)).Finite := by
  refine (hF.biUnion fun t _ => t.powerset.finite_toSet).subset fun e he => ?_
  by_contra hn
  refine he (finsum_mem_eq_zero_of_forall_eq_zero fun t ht => ?_)
  by_contra h
  exact hn (Set.mem_biUnion ⟨ht.2.1, h⟩ (Finset.mem_coe.2 (Finset.mem_powerset.2 ht.2.2)))

variable [MulAction (FreeGroup (Fin k)) α]

/-- A free action on triangles with finitely many orbits, each edge in exactly two triangles. -/
structure TriangleAction (T : Set (Finset α)) (R : Finset (Finset α)) : Prop where
  free : ∀ (g : FreeGroup (Fin k)) (x : α), g • x = x → g = 1
  card_three : ∀ t ∈ T, t.card = 3
  smul_mem : ∀ (g : FreeGroup (Fin k)), ∀ t ∈ T, g • t ∈ T
  existsUnique_other : ∀ t ∈ T, ∀ a ∈ t, ∃! t', t' ∈ T ∧ t' ≠ t ∧ t.erase a ⊆ t'
  connected : ∀ S ⊆ T, S.Nonempty →
    (∀ t ∈ S, ∀ t' ∈ T, 2 ≤ (t ∩ t').card → t' ∈ S) → S = T
  subset : ↑R ⊆ T
  existsUnique_smul_mem : ∀ t ∈ T, ∃! g : FreeGroup (Fin k), g • t ∈ R

namespace TriangleAction

variable {T : Set (Finset α)} {R : Finset (Finset α)} (A : TriangleAction (k := k) T R)
include A

theorem eq_one_of_smul_edge {g : FreeGroup (Fin k)} {e : Finset α} (he : e.card = 2)
    (hg : g • e = e) : g = 1 := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he
  have ha : g • a ∈ ({a, b} : Finset α) := hg ▸ Finset.smul_mem_smul_finset (by simp)
  have hb : g • b ∈ ({a, b} : Finset α) := hg ▸ Finset.smul_mem_smul_finset (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with ha | ha
  · exact A.free g a ha
  rcases hb with hb | hb
  · refine A.free (g ^ 2) a (by rw [pow_two, mul_smul, ha, hb]) |> fun h => ?_
    exact (pow_eq_one_iff_left (by norm_num)).1 h
  · exact A.free g b hb

theorem exists_erase_eq {t e : Finset α} (ht : t ∈ T) (he : e.card = 2) (het : e ⊆ t) :
    ∃ a ∈ t, t.erase a = e := by
  obtain ⟨a, ha, hae⟩ : ∃ a ∈ t, a ∉ e := Finset.exists_mem_notMem_of_card_lt_card
    (by rw [he, A.card_three t ht]; norm_num)
  refine ⟨a, ha, (Finset.eq_of_subset_of_card_le (Finset.subset_erase.2 ⟨het, hae⟩) ?_).symm⟩
  rw [he, Finset.card_erase_of_mem ha, A.card_three t ht]

theorem card_erase {t : Finset α} (ht : t ∈ T) {a : α} (ha : a ∈ t) : (t.erase a).card = 2 := by
  rw [Finset.card_erase_of_mem ha, A.card_three t ht]

theorem edgeStar_eq {t t' : Finset α} {a : α} (ht : t ∈ T) (ha : a ∈ t) (ht' : t' ∈ T)
    (hne : t' ≠ t) (hsub : t.erase a ⊆ t') : edgeStar T (t.erase a) = {t, t'} := by
  ext s
  simp only [edgeStar, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, hs, hse⟩
    by_cases h : s = t
    · exact Or.inl h
    · exact Or.inr ((A.existsUnique_other t ht a ha).unique ⟨hs, h, hse⟩ ⟨ht', hne, hsub⟩)
  · rintro (rfl | rfl)
    exacts [⟨A.card_erase ht ha, ht, Finset.erase_subset _ _⟩, ⟨A.card_erase ht ha, ht', hsub⟩]

theorem edgeStar_cases (e : Finset α) :
    edgeStar T e = ∅ ∨ ∃ t t', t ≠ t' ∧ t ∈ T ∧ t' ∈ T ∧ edgeStar T e = {t, t'} := by
  rcases (edgeStar T e).eq_empty_or_nonempty with h | ⟨t, he, ht, het⟩
  · exact Or.inl h
  obtain ⟨a, ha, rfl⟩ := A.exists_erase_eq ht he het
  obtain ⟨t', ⟨ht', hne, hsub⟩, -⟩ := A.existsUnique_other t ht a ha
  exact Or.inr ⟨t, t', Ne.symm hne, ht, ht', A.edgeStar_eq ht ha ht' hne hsub⟩

theorem jump_eq {t t' e : Finset α} (ht : t ∈ T) (ht' : t' ∈ T) (hne : t ≠ t') (he : e.card = 2)
    (h : e ⊆ t) (h' : e ⊆ t') (F : Finset α → ZMod 2) : jump T F e = F t + F t' := by
  obtain ⟨a, ha, rfl⟩ := A.exists_erase_eq ht he h
  rw [jump, A.edgeStar_eq ht ha ht' hne.symm h', finsum_mem_pair hne]

theorem jump_add (F F' : Finset α → ZMod 2) (e : Finset α) :
    jump T (F + F') e = jump T F e + jump T F' e := by
  rcases A.edgeStar_cases e with h | ⟨t, t', hne, -, -, h⟩ <;> simp only [jump, h]
  · simp
  · rw [finsum_mem_pair hne, finsum_mem_pair hne, finsum_mem_pair hne]
    simp only [Pi.add_apply]
    abel

theorem jump_const (c : ZMod 2) (e : Finset α) : jump T (fun _ => c) e = 0 := by
  rcases A.edgeStar_cases e with h | ⟨t, t', hne, -, -, h⟩ <;> simp only [jump, h]
  · simp
  · rw [finsum_mem_pair hne, CharTwo.add_self_eq_zero]

theorem edgeStar_smul (g : FreeGroup (Fin k)) (e : Finset α) :
    edgeStar T (g • e) = (g • ·) '' edgeStar T e := by
  ext s
  constructor
  · rintro ⟨he, hs, hse⟩
    exact ⟨g⁻¹ • s, ⟨by simpa using he, A.smul_mem _ _ hs,
      Finset.smul_finset_subset_iff.1 hse⟩, smul_inv_smul g s⟩
  · rintro ⟨s, ⟨he, hs, hse⟩, rfl⟩
    exact ⟨by simpa using he, A.smul_mem _ _ hs, Finset.smul_finset_subset_smul_finset hse⟩

theorem jump_comp_smul (F : Finset α → ZMod 2) (g : FreeGroup (Fin k)) (e : Finset α) :
    jump T (fun t => F (g • t)) e = jump T F (g • e) := by
  rw [jump, jump, A.edgeStar_smul, finsum_mem_image (MulAction.injective g).injOn]

/-- A colouring changes finitely often when its changes are. -/
theorem finite_setOf_ne {F : Finset α → ZMod 2} (hF : (support (jump T F)).Finite)
    {t t' : Finset α} (ht : t ∈ T) (ht' : t' ∈ T) :
    {g : FreeGroup (Fin k) | F (g • t) ≠ F (g • t')}.Finite := by
  let S : Set (Finset α) := {s | s ∈ T ∧ {g : FreeGroup (Fin k) | F (g • t) ≠ F (g • s)}.Finite}
  have hS : S = T := A.connected S (fun s hs => hs.1) ⟨t, ht, by simp⟩ fun s hs s' hs' hcard => by
    rcases eq_or_ne s s' with rfl | hne
    · exact hs
    obtain ⟨e, hes, he⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨hs', ((hs.2.union ((hF.preimage (f := fun g : FreeGroup (Fin k) => g • e) ?_))).subset
      fun g hg => ?_)⟩
    · intro g _ h _ hgh
      refine inv_mul_eq_one.1 (A.eq_one_of_smul_edge he ?_)
      simp only at hgh
      rw [mul_smul, ← hgh, inv_smul_smul]
    · by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, mem_support, ne_eq, not_or,
        not_not] at hn
      refine hg (hn.1.trans ?_)
      have := hn.2
      rw [A.jump_eq (A.smul_mem g _ hs.1) (A.smul_mem g _ hs')
        (fun h => hne (MulAction.injective g h))
        (by simpa using he)
        (Finset.smul_finset_subset_smul_finset (hes.trans Finset.inter_subset_left))
        (Finset.smul_finset_subset_smul_finset (hes.trans Finset.inter_subset_right))] at this
      exact CharTwo.add_eq_zero.1 this
  exact (hS.symm ▸ ht' : t' ∈ S).2

theorem finite_support_jump_add {F F' : Finset α → ZMod 2} (hF : (support (jump T F)).Finite)
    (hF' : (support (jump T F')).Finite) : (support (jump T (F + F'))).Finite := by
  refine (hF.union hF').subset fun e he => ?_
  by_contra hn
  simp only [Set.mem_union, mem_support, ne_eq, not_or, not_not] at hn
  exact he (by rw [A.jump_add, hn.1, hn.2, add_zero])

theorem boundarySum_add {F F' : Finset α → ZMod 2} (ω : Finset α → ZMod 2)
    (hF : (support (jump T F)).Finite) (hF' : (support (jump T F')).Finite) :
    boundarySum T ω (F + F') = boundarySum T ω F + boundarySum T ω F' := by
  simp only [boundarySum, A.jump_add, add_mul]
  exact finsum_add_distrib (hF.subset (support_mul_subset_left _ _))
    (hF'.subset (support_mul_subset_left _ _))

theorem boundarySum_single {t : Finset α} (ht : t ∈ T) (ω : Finset α → ZMod 2) :
    boundarySum T ω (fun s => if s = t then 1 else 0) = ∑ a ∈ t, ω (t.erase a) := by
  have hj : ∀ e, jump T (fun s => if s = t then 1 else 0) e =
      if e.card = 2 ∧ e ⊆ t then 1 else 0 := fun e => by
    split_ifs with h
    · obtain ⟨a, ha, rfl⟩ := A.exists_erase_eq ht h.1 h.2
      obtain ⟨t', ⟨ht', hne, hsub⟩, -⟩ := A.existsUnique_other t ht a ha
      rw [A.jump_eq ht ht' hne.symm h.1 h.2 hsub, if_pos rfl, if_neg hne, add_zero]
    · exact finsum_mem_eq_zero_of_forall_eq_zero fun s hs =>
        if_neg fun h' : s = t => h ⟨hs.1, h' ▸ hs.2.2⟩
  rw [boundarySum, finsum_eq_sum_of_support_subset _ (s := t.image t.erase) fun e he => ?_,
    Finset.sum_image (Finset.erase_injOn t)]
  · exact Finset.sum_congr rfl fun a ha => by
      rw [hj, if_pos ⟨A.card_erase ht ha, Finset.erase_subset _ _⟩, one_mul]
  · have h : jump T _ e ≠ 0 := left_ne_zero_of_mul he
    rw [hj] at h
    obtain ⟨a, ha, hae⟩ := A.exists_erase_eq ht
        (ite_ne_right_iff.1 h).1.1 (ite_ne_right_iff.1 h).1.2
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨a, ha, hae⟩)

/-- Colourings of finitely many triangles have cocycles sum to zero on their boundary. -/
theorem boundarySum_eq_zero_of_finite {ω : Finset α → ZMod 2}
    (hω : ∀ t ∈ T, ∑ a ∈ t, ω (t.erase a) = 0) (s : Finset (Finset α)) :
    ∀ F : Finset α → ZMod 2, (∀ t ∈ T, F t ≠ 0 → t ∈ s) → boundarySum T ω F = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro F hF
    have : ∀ e, jump T F e = 0 := fun e => finsum_mem_eq_zero_of_forall_eq_zero fun t ht => by
      by_contra h
      simpa using hF t ht.2.1 h
    simp [boundarySum, this]
  | insert t s _ ih =>
    intro F hF
    have hfin : {u | u ∈ T ∧ F u ≠ 0}.Finite :=
      (insert t s).finite_toSet.subset fun u hu => hF u hu.1 hu.2
    by_cases h : t ∈ T ∧ F t ≠ 0
    · let E : Finset α → ZMod 2 := fun u => if u = t then 1 else 0
      have hE : (support (jump T E)).Finite := finite_support_jump_of_finite
        ((Set.finite_singleton t).subset fun u hu => by
          by_contra hn
          exact hu.2 (if_neg hn))
      have hF1 : F t = 1 := (Fin.eq_one_of_ne_zero _ h.2 : _)
      have hrest : ∀ u ∈ T, (F + E) u ≠ 0 → u ∈ s := fun u hu hne => by
        by_cases hut : u = t
        · subst hut
          exact absurd (by simp [E, hF1]; rfl) hne
        · have : F u ≠ 0 := by simpa [E, hut] using hne
          exact (Finset.mem_insert.1 (hF u hu this)).resolve_left hut
      have := ih _ hrest
      rwa [A.boundarySum_add ω (finite_support_jump_of_finite hfin) hE,
        A.boundarySum_single h.1, hω t h.1, add_zero] at this
    · refine ih F fun u hu hne => (Finset.mem_insert.1 (hF u hu hne)).resolve_left ?_
      rintro rfl
      exact h ⟨hu, hne⟩

theorem boundarySum_comp_smul {ω : Finset α → ZMod 2}
    (hω : ∀ (g : FreeGroup (Fin k)) e, ω (g • e) = ω e) (F : Finset α → ZMod 2)
    (g : FreeGroup (Fin k)) : boundarySum T ω (fun t => F (g • t)) = boundarySum T ω F := by
  simp only [boundarySum, A.jump_comp_smul]
  rw [← finsum_comp_equiv (MulAction.toPerm g) (f := fun e => jump T F e * ω e)]
  exact finsum_congr fun e => by simp [hω]

/-- The element translating a triangle to its representative. -/
theorem exists_label : ∃ ℓ : Finset α → FreeGroup (Fin k),
    (∀ t ∈ T, ∃ r ∈ R, ℓ t • r = t) ∧ (∀ r ∈ R, ℓ r = 1) ∧
      ∀ g : FreeGroup (Fin k), ∀ t ∈ T, ℓ (g • t) = g * ℓ t := by
  choose h hh huniq using fun t : T => A.existsUnique_smul_mem t.1 t.2
  let ℓ : Finset α → FreeGroup (Fin k) := fun t => if ht : t ∈ T then (h ⟨t, ht⟩)⁻¹ else 1
  have key : ∀ (t : Finset α) (ht : t ∈ T) (u : FreeGroup (Fin k)), u⁻¹ • t ∈ R → ℓ t = u := by
    intro t ht u hu
    simp only [ℓ, dif_pos ht]
    rw [← huniq ⟨t, ht⟩ _ hu, inv_inv]
  refine ⟨ℓ, fun t ht => ?_, fun r hr => key r (A.subset hr) 1 (by simpa using hr), ?_⟩
  · refine ⟨_, hh ⟨t, ht⟩, ?_⟩
    simp [ℓ, ht]
  · intro g t ht
    refine key _ (A.smul_mem g t ht) _ ?_
    simp only [ℓ, dif_pos ht]
    simpa [mul_smul] using hh ⟨t, ht⟩

theorem finite_support_jump_cone {ℓ : Finset α → FreeGroup (Fin k)}
    (hℓ : ∀ t ∈ T, ∃ r ∈ R, ℓ t • r = t)
    (hℓ' : ∀ g : FreeGroup (Fin k), ∀ t ∈ T, ℓ (g • t) = g * ℓ t)
    (c : FreeGroup (Fin k) × Fin k) : (support (jump T fun t => cone c (ℓ t))).Finite := by
  have hfin : ∀ u : FreeGroup (Fin k), {g | cone c (g * u) ≠ cone c g}.Finite := by
    intro u
    induction u using FreeGroup.induction_on with
    | C1 => simp
    | of a =>
      refine (Set.finite_singleton c.1).subset fun g hg => ?_
      by_contra hn
      exact hg (cone_mul_of fun h => hn (by simp [h]))
    | inv_of a _ =>
      refine (Set.finite_singleton (c.1 * FreeGroup.of a)).subset fun g hg => ?_
      by_contra hn
      refine hg ?_
      have hc : c ≠ (g * (FreeGroup.of a)⁻¹, a) := fun h => hn (by simp [h])
      simpa using (cone_mul_of hc).symm
    | mul u v hu hv =>
      refine (hu.union (hv.preimage (f := (· * u)) (mul_left_injective u).injOn)).subset
        fun g hg => ?_
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, ne_eq, not_or, not_not] at hn
      exact hg (by rw [← mul_assoc, hn.2, hn.1])
  -- the changes are translates of finitely many edges by finitely many elements
  have hpair : {p : Finset α × Finset α | p.1 ∈ R ∧ p.2 ∈ T ∧ p.2 ≠ p.1 ∧
      ∃ a ∈ p.1, p.1.erase a ⊆ p.2}.Finite := by
    choose o ho huo using fun x : {x : Finset α × α // x.1 ∈ R ∧ x.2 ∈ x.1} =>
      A.existsUnique_other x.1.1 (A.subset x.2.1) x.1.2 x.2.2
    have : Finite {x : Finset α × α // x.1 ∈ R ∧ x.2 ∈ x.1} :=
      (((R ×ˢ R.biUnion id).finite_toSet).subset fun x hx => Finset.mem_product.2
        ⟨hx.1, Finset.mem_biUnion.2 ⟨x.1, hx.1, hx.2⟩⟩).to_subtype
    refine (Set.finite_range fun x => (x.1.1, o x)).subset ?_
    rintro ⟨r, t⟩ ⟨hr, ht, hne, a, ha, hsub⟩
    exact ⟨⟨(r, a), hr, ha⟩, Prod.ext rfl (huo ⟨(r, a), hr, ha⟩ t ⟨ht, hne, hsub⟩).symm⟩
  refine (hpair.biUnion fun p _ => (hfin (ℓ p.2)).biUnion fun g _ =>
    ((g • p.1).powerset : Finset (Finset α)).finite_toSet).subset fun e he => ?_
  rcases A.edgeStar_cases e with h | ⟨t, t', hne, ht, ht', h⟩
  · exact absurd (by simp [jump, h]) he
  obtain ⟨h2, -, hsub⟩ : t ∈ edgeStar T e := h ▸ Set.mem_insert _ _
  obtain ⟨-, -, hsub'⟩ : t' ∈ edgeStar T e := h ▸ Set.mem_insert_of_mem _ rfl
  have hval : cone c (ℓ t) + cone c (ℓ t') ≠ 0 := by
    rwa [mem_support, jump, h, finsum_mem_pair hne] at he
  obtain ⟨r, hr, hrt⟩ := hℓ t ht
  obtain ⟨a, ha, hae⟩ := A.exists_erase_eq (A.subset hr) (e := (ℓ t)⁻¹ • e) (by simpa using h2)
    (Finset.subset_smul_finset_iff.1 (show e ⊆ ℓ t • r from hrt.symm ▸ hsub))
  refine Set.mem_biUnion (x := (r, (ℓ t)⁻¹ • t')) ⟨hr, A.smul_mem _ _ ht', fun h' => hne ?_,
    a, ha, hae ▸ Finset.smul_finset_subset_smul_finset hsub'⟩ (Set.mem_biUnion (x := ℓ t) ?_ ?_)
  · rw [← hrt, ← (inv_smul_eq_iff.1 h')]
  · intro h'
    rw [hℓ' _ _ ht', mul_inv_cancel_left] at h'
    exact hval (by rw [h', CharTwo.add_self_eq_zero])
  · exact Finset.mem_coe.2 (Finset.mem_powerset.2 (hrt.symm ▸ hsub))

/-- **A colouring has boundary sum zero** against a cocycle that kills the boundaries of the
cones. -/
theorem boundarySum_eq_zero {ℓ : Finset α → FreeGroup (Fin k)}
    (hℓ : ∀ t ∈ T, ∃ r ∈ R, ℓ t • r = t)
    (hℓg : ∀ g : FreeGroup (Fin k), ∀ t ∈ T, ℓ (g • t) = g * ℓ t) {r₀ : Finset α} (hr₀T : r₀ ∈ T)
    {ω : Finset α → ZMod 2} (hδ : ∀ t ∈ T, ∑ a ∈ t, ω (t.erase a) = 0)
    (hcone : ∀ c, boundarySum T ω (fun t => cone c (ℓ t)) = 0) {X : Finset α → ZMod 2}
    (hXfin : (support (jump T X)).Finite) : boundarySum T ω X = 0 := by
  have hjump : ∀ c : FreeGroup (Fin k) × Fin k, (support (jump T fun t => cone c (ℓ t))).Finite :=
    A.finite_support_jump_cone hℓ hℓg
  -- the colouring is a sum of cones up to finitely many triangles
  let f : FreeGroup (Fin k) → ZMod 2 := fun g => X (g • r₀)
  have hf : {e : FreeGroup (Fin k) × Fin k | f (e.1 * FreeGroup.of e.2) ≠ f e.1}.Finite := by
    refine (Set.finite_iUnion fun j : Fin k => (A.finite_setOf_ne hXfin
      (A.smul_mem (FreeGroup.of j) _ hr₀T) hr₀T).image (·, j)).subset fun e he => ?_
    exact Set.mem_iUnion.2 ⟨e.2, e.1, by simpa [f, mul_smul] using he, rfl⟩
  obtain ⟨c, hc⟩ := exists_eq_add_sum_cone hf
  let Y : Finset α → ZMod 2 := fun t => c + ∑ e ∈ hf.toFinset, cone e (ℓ t)
  have hY : (support (jump T Y)).Finite ∧ boundarySum T ω Y = 0 := by
    suffices ∀ s : Finset (FreeGroup (Fin k) × Fin k),
        (support (jump T fun t => c + ∑ e ∈ s, cone e (ℓ t))).Finite ∧
          boundarySum T ω (fun t => c + ∑ e ∈ s, cone e (ℓ t)) = 0 from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simp [boundarySum, Function.support, A.jump_const]
    | insert e s he ih =>
      have : (fun t => c + ∑ e' ∈ insert e s, cone e' (ℓ t)) =
          (fun t => c + ∑ e' ∈ s, cone e' (ℓ t)) + fun t => cone e (ℓ t) := by
        funext t
        simp [Finset.sum_insert he, add_comm, add_left_comm]
      rw [this, A.boundarySum_add ω ih.1 (hjump e), ih.2, hcone, add_zero]
      exact ⟨A.finite_support_jump_add ih.1 (hjump e), rfl⟩
  have hD : {t | t ∈ T ∧ (X + Y) t ≠ 0}.Finite := by
    refine ((R.finite_toSet.biUnion fun r hr => (A.finite_setOf_ne hXfin (A.subset hr) hr₀T).image
      (· • r))).subset fun t ht => ?_
    obtain ⟨r, hr, hrt⟩ := hℓ t ht.1
    refine Set.mem_biUnion hr ⟨ℓ t, fun h => ht.2 ?_, hrt⟩
    have : X (ℓ t • r₀) = Y t := hc (ℓ t)
    rw [hrt, this] at h
    simp [h, CharTwo.add_self_eq_zero]
  have hdec : X = Y + (X + Y) := by
    funext t
    simp [add_comm (X t), ← add_assoc, CharTwo.add_self_eq_zero]
  rw [hdec, A.boundarySum_add ω hY.1 (finite_support_jump_of_finite hD), hY.2,
    A.boundarySum_eq_zero_of_finite hδ hD.toFinset _ fun t ht hne =>
      hD.mem_toFinset.2 ⟨ht, hne⟩, add_zero]

end TriangleAction

end LowDimensionalTopology.Polyhedron
