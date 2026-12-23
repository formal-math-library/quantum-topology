/-
Potentials for closed values on the edges of a planar map given by two permutations.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Closed values on a planar map

Let a permutation go round the faces of a connected map and an involution change the side of an
edge, so that their product goes round the vertices.  If the vertices and faces are at least two
more than the edges, values mod two on the edges that sum to zero round every face are the changes
of values at the vertices.

## Main results

* `NormalSurfaces.Knottedness.exists_vertexValue_of_planar`.
-/

namespace NormalSurfaces.Knottedness

open Equiv

variable {X : Type*}

/-- A function that neither permutation changes is constant on a connected map. -/
theorem eq_of_forall_apply [Finite X] {B : Type*} {a b : Perm X}
    (hconn : ∀ x y, (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b) x y)
    {f : X → B} (ha : ∀ x, f (a x) = f x) (hb : ∀ x, f (b x) = f x) (x y : X) : f x = f y :=
  (sup_le (Perm.sameCycle_setoid_le_of_step a (Setoid.ker f) fun z => (ha z).symm)
    (Perm.sameCycle_setoid_le_of_step b (Setoid.ker f) fun z => (hb z).symm) (hconn x y) :)

/-- A linear form on values mod two with only constants in its kernel loses at most one
dimension. -/
theorem finrank_le_finrank_range_add_one {V E : Type*} [Finite V]
    (L : (V → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2))
    (hL : ∀ g, L g = 0 → ∀ u v, g u = g v) :
    Nat.card V ≤ Module.finrank (ZMod 2) (LinearMap.range L) + 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · simp
  have hinj : Function.Injective ((LinearMap.proj v).comp (LinearMap.ker L).subtype :
      LinearMap.ker L →ₗ[ZMod 2] ZMod 2) := by
    intro g h e
    refine Subtype.ext (funext fun u => ?_)
    rw [hL g.1 g.2 u v, hL h.1 h.2 u v]
    exact e
  have h₁ := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_self] at h₁
  have h₂ := L.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at h₂
  rw [Nat.card_eq_fintype_card]
  omega

open Classical in
/-- The class of an involution is a pair. -/
theorem fibre_eq_pair [Fintype X] {b : Perm X} (hb : ∀ x, b (b x) = x)
    (e : Quotient (Perm.SameCycle.setoid b)) :
    ({x | (⟦x⟧ : Quotient (Perm.SameCycle.setoid b)) = e} : Finset X) = {e.out, b e.out} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro rfl
    have h := Quotient.mk_out (s := Perm.SameCycle.setoid b) x
    rcases (sameCycle_iff_of_involutive hb).1 h with h | h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact e.out_eq
    · rw [show (⟦b e.out⟧ : Quotient (Perm.SameCycle.setoid b)) = ⟦e.out⟧ from
        Quotient.sound (Perm.SameCycle.symm ⟨1, by simp⟩), e.out_eq]

/-- **Closed values on a planar map are changes of values at the vertices.** -/
theorem exists_vertexValue_of_planar [Fintype X] {a b : Perm X} (hb : ∀ x, b (b x) = x)
    (hne : ∀ x, b x ≠ x)
    (hconn : ∀ x y, (Perm.SameCycle.setoid a ⊔ Perm.SameCycle.setoid b) x y)
    (hplanar : Nat.card (Quotient (Perm.SameCycle.setoid b)) + 2 ≤
      Nat.card (Quotient (Perm.SameCycle.setoid (a * b))) +
        Nat.card (Quotient (Perm.SameCycle.setoid a)))
    {w : X → ZMod 2} (hwb : ∀ x, w (b x) = w x)
    (hwa : ∀ f : X → ZMod 2, (∀ x, f (a x) = f x) → ∑ x, f x * w x = 0) :
    ∃ c : X → ZMod 2, (∀ x, c (a (b x)) = c x) ∧ ∀ x, w x = c x + c (a x) := by
  classical
  let E := Quotient (Perm.SameCycle.setoid b)
  let V := Quotient (Perm.SameCycle.setoid (a * b))
  let F := Quotient (Perm.SameCycle.setoid a)
  have hv : ∀ x, (⟦a (b x)⟧ : V) = ⟦x⟧ := fun x =>
    Quotient.sound (Perm.SameCycle.symm ⟨1, by simp⟩)
  have hf : ∀ x, (⟦a x⟧ : F) = ⟦x⟧ := fun x => Quotient.sound (Perm.SameCycle.symm ⟨1, by simp⟩)
  have he : ∀ x, (⟦b x⟧ : E) = ⟦x⟧ := fun x => Quotient.sound (Perm.SameCycle.symm ⟨1, by simp⟩)
  have hout : ∀ {H : X → ZMod 2}, (∀ x, H (b x) = H x) → ∀ x, H (⟦x⟧ : E).out = H x :=
    fun {H} hH x => (Perm.sameCycle_setoid_le_of_step b (Setoid.ker H) (fun z => (hH z).symm)
      (Quotient.mk_out (s := Perm.SameCycle.setoid b) x) :)
  -- the changes along the edges of values at the vertices and at the faces
  let δ : (V → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) :=
    { toFun := fun g e => g ⟦e.out⟧ + g ⟦a e.out⟧
      map_add' := fun g h => funext fun e => by simp only [Pi.add_apply]; abel
      map_smul' := fun r g => funext fun e => by simp [mul_add] }
  let τ : (F → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) :=
    { toFun := fun g e => g ⟦e.out⟧ + g ⟦b e.out⟧
      map_add' := fun g h => funext fun e => by simp only [Pi.add_apply]; abel
      map_smul' := fun r g => funext fun e => by simp [mul_add] }
  have hδ : ∀ g x, δ g ⟦x⟧ = g ⟦x⟧ + g ⟦a x⟧ := fun g x => by
    refine hout (H := fun z => g ⟦z⟧ + g ⟦a z⟧) (fun z => ?_) x
    have h := hv (b z)
    rw [hb] at h
    rw [hv z, h, add_comm]
  have hτ : ∀ g x, τ g ⟦x⟧ = g ⟦x⟧ + g ⟦b x⟧ := fun g x =>
    hout (H := fun z => g ⟦z⟧ + g ⟦b z⟧) (fun z => by rw [hb, add_comm]) x
  let pair : (E → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (E → ZMod 2) :=
    LinearMap.mk₂ (ZMod 2) (fun u v => ∑ e, u e * v e)
      (fun u u' v => by simp [add_mul, Finset.sum_add_distrib])
      (fun r u v => by simp [Finset.mul_sum, mul_assoc])
      (fun u v v' => by simp [mul_add, Finset.sum_add_distrib])
      (fun r u v => by simp [Finset.mul_sum, mul_left_comm])
  have hpair : Function.Injective pair := fun u v h => funext fun e => by
    have h' := LinearMap.congr_fun h (Pi.single e 1)
    simp only [pair, LinearMap.mk₂_apply, Pi.single_apply, mul_ite, mul_one, mul_zero] at h'
    rwa [Fintype.sum_ite_eq', Fintype.sum_ite_eq'] at h'
  have hann : ∀ u : E → ZMod 2,
      (∀ f : X → ZMod 2, (∀ x, f (a x) = f x) → ∑ x, f x * u ⟦x⟧ = 0) →
        pair u ∈ (LinearMap.range τ).dualAnnihilator := by
    intro u hu
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨g, rfl⟩
    refine Eq.trans ?_ (hu (fun x => g ⟦x⟧) fun x => congrArg g (hf x))
    show ∑ e, u e * τ g e = _
    rw [← Finset.sum_fiberwise Finset.univ (fun x => (⟦x⟧ : E))]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hfib : ({x | (⟦x⟧ : E) = e} : Finset X) = {e.out, b e.out} := fibre_eq_pair hb e
    rw [hfib, Finset.sum_pair (hne e.out).symm, he, e.out_eq]
    show u e * (g ⟦e.out⟧ + g ⟦b e.out⟧) = _
    ring
  have hδann : (LinearMap.range δ).map pair ≤ (LinearMap.range τ).dualAnnihilator := by
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    refine hann _ fun f hf' => ?_
    simp only [hδ, mul_add, Finset.sum_add_distrib]
    rw [← CharTwo.add_eq_zero.2 (rfl : ∑ x, f x * g ⟦x⟧ = _)]
    congr 1
    refine (Fintype.sum_equiv a _ _ fun x => ?_)
    rw [hf']
  have hVdim := finrank_le_finrank_range_add_one δ fun g hg => by
    refine Quotient.ind₂ fun x y => ?_
    have ha' : ∀ z, g ⟦a z⟧ = g ⟦z⟧ := fun z => by
      have h := congrFun hg ⟦z⟧
      rw [hδ] at h
      exact (CharTwo.add_eq_zero.1 h).symm
    exact eq_of_forall_apply hconn (f := fun z => g ⟦z⟧) ha'
      (fun z => (ha' (b z)).symm.trans (congrArg g (hv z))) x y
  have hFdim := finrank_le_finrank_range_add_one τ fun g hg => by
    refine Quotient.ind₂ fun x y => ?_
    exact eq_of_forall_apply hconn (f := fun z => g ⟦z⟧) (fun z => congrArg g (hf z))
      (fun z => by
        have h := congrFun hg ⟦z⟧
        rw [hτ] at h
        exact (CharTwo.add_eq_zero.1 h).symm) x y
  have hle : Module.finrank (ZMod 2) (LinearMap.range τ).dualAnnihilator ≤
      Module.finrank (ZMod 2) ((LinearMap.range δ).map pair) := by
    have h₁ := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range τ)
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h₁
    rw [← ((Submodule.equivMapOfInjective pair hpair (LinearMap.range δ))).finrank_eq]
    change _ + 2 ≤ _ at hplanar
    simp only [E, V, F] at hVdim hFdim h₁ ⊢
    omega
  have hw : pair (fun e => w e.out) ∈ (LinearMap.range δ).map pair := by
    rw [Submodule.eq_of_le_of_finrank_le hδann hle]
    refine hann _ fun f hf' => Eq.trans ?_ (hwa f hf')
    exact Finset.sum_congr rfl fun x _ => by rw [hout hwb]
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := hw
  refine ⟨fun x => g ⟦x⟧, fun x => congrArg g (hv x), fun x => ?_⟩
  have h := congrFun (hpair hg) ⟦x⟧
  rw [hδ, hout hwb] at h
  exact h.symm

end NormalSurfaces.Knottedness
