/-
Generic Azumaya property of an algebra with a leading basis and a central lattice.
-/
import Canon.Lemmas.RingTheory.LeadingExponent.Casimir
import Canon.Lemmas.Unicity.Generic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Finiteness
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Jacobson.Ring

/-!
# The rank over the centre and the generic Azumaya property

In an algebra with a leading basis and a central lattice let `R` be the classes of the indices at
which the leading coefficient is symmetric.  The classes of the leads of the central elements
are those in `R`, so that the representatives of `G ⧸ R` are a basis over the centre after
inverting one central element, and the algebra is generically Azumaya of rank `|G ⧸ R|`.

## Main results

* `LeadingExponent.IsCentralLattice.moduleFinite_center`: the algebra is finite over its centre.
* `LeadingExponent.IsCentralLattice.exists_basis_center`: the basis over the centre.
* `LeadingExponent.IsCentralLattice.exists_isAzumaya_tensor`: the generic Azumaya property.
* `LeadingExponent.IsCentralLattice.exists_sub_algebraMap_mem`: the maximal ideals of the centre
  have residue field `k` when `k` is algebraically closed.
-/

open scoped TensorProduct

namespace LeadingExponent

namespace IsCentralLattice

variable {k A P G Γ : Type*} [Field k] [Ring A] [Algebra k A] [AddCommMonoid P] [AddCommGroup G]
  [Fintype G] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {b : Module.Basis P k A} {l : ℕ} {cl : P →+ G} {ρ : G → P} {div : P → P} {ord : P →+ Γ}
  {c : P → P → k} (h : IsCentralLattice b l cl ρ div) (hb : IsLeadingBasis b ord c)
  (hcard : (Fintype.card G : k) ≠ 0) (R : AddSubgroup G)
  (hR : ∀ p, cl p ∈ R ↔ ∀ q, c p q = c q p)

include h in
/-- The algebra is finite over its centre. -/
theorem moduleFinite_center : Module.Finite (Subring.center A) A := by
  classical
  refine ⟨⟨Finset.univ.image fun g => b (ρ g), eq_top_iff.mpr fun x _ => ?_⟩⟩
  rw [← h.sum_latticeHom_classCoord_mul x]
  refine Submodule.sum_mem _ fun g _ => ?_
  exact Submodule.smul_mem _ (⟨_, h.latticeHom_mem_center (classCoord b cl div g x)⟩ :
    Subring.center A) (Submodule.subset_span (by simp))

include h hb hcard hR in
/-- **A basis over the centre after inverting one element**, indexed by `G ⧸ R`. -/
theorem exists_basis_center : ∃ (e : Fin R.index → A) (d : Subring.center A), d ≠ 0 ∧
    LinearIndependent (Subring.center A) e ∧
    ∀ x, ∃ v : Fin R.index → Subring.center A, d • x = ∑ j, v j • e j := by
  classical
  have := hb.isDomain
  have : IsDomain (AddMonoidAlgebra k P) :=
    Function.Injective.isDomain h.latticeHom h.latticeHom_injective
  obtain ⟨δ, hδ, hz⟩ := h.exists_central_hasLead hb hcard
  let σ : Fin R.index ≃ G ⧸ R := (Finite.equivFinOfCardEq rfl).symm
  let t : Fin R.index → G := fun j => (σ j).out
  have ht : ∀ i j, t i - t j ∈ R → i = j := fun i j hij => σ.injective <| by
    have e : ((t i : G) : G ⧸ R) = ((t j : G) : G ⧸ R) := by
      rw [QuotientAddGroup.eq, neg_add_eq_sub, ← neg_sub]
      exact neg_mem hij
    simpa [t] using e
  have hlead1 : ∀ g, HasLead b ord (b (ρ g)) (ρ g) := fun g =>
    hasLead_of_mem_atMost hb.ord_injective (basis_mem_atMost le_rfl)
      (by rw [b.repr_self, Finsupp.single_eq_same]; exact one_ne_zero)
  -- the classes of the leads of central elements
  have hcen : ∀ (z : Subring.center A) p, HasLead b ord (z : A) p → cl p ∈ R := fun z p hp =>
    (hR p).mpr fun q => hp.coeff_comm hb ((Subring.mem_center_iff.mp z.2 (b q)).symm)
  -- independence over the centre
  have hli : LinearIndependent (Subring.center A) fun j => b (ρ (t j)) := by
    refine Fintype.linearIndependent_iff.mpr fun v hv => ?_
    by_contra hne
    rw [not_forall] at hne
    set s := Finset.univ.filter fun j => v j ≠ 0
    have hs : s.Nonempty := by
      obtain ⟨j, hj⟩ := hne
      exact ⟨j, by simp [s, hj]⟩
    have hp : ∀ j, ∃ p, v j ≠ 0 → HasLead b ord (v j : A) p ∧ cl p ∈ R := by
      intro j
      by_cases hj : v j = 0
      · exact ⟨0, fun h0 => absurd hj h0⟩
      · obtain ⟨p, hp⟩ := exists_hasLead (b := b) hb.ord_injective
          (x := (v j : A)) (fun e => hj (Subtype.ext e))
        exact ⟨p, fun _ => ⟨hp, hcen _ _ hp⟩⟩
    choose p hp using hp
    refine sum_ne_zero_of_hasLead (b := b) hb.ord_injective hs
      (f := fun j => (v j : A) * b (ρ (t j))) (p := fun j => p j + ρ (t j))
      (fun j hj => (hp j (Finset.mem_filter.mp hj).2).1.mul hb (hlead1 _)) (fun i hi j hj e => ?_) ?_
    · refine ht i j ?_
      have e1 := congrArg cl e
      rw [map_add, map_add, h.cl_rep, h.cl_rep] at e1
      have e2 : t i - t j = cl (p j) - cl (p i) := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm (t i), e1]
      rw [e2]
      exact sub_mem (hp j (Finset.mem_filter.mp hj).2).2 (hp i (Finset.mem_filter.mp hi).2).2
    · rw [Finset.sum_subset (Finset.subset_univ s) fun j _ hj => ?_]
      · exact hv
      · have : v j = 0 := by simpa [s] using hj
        simp [this]
  -- a spanning family of as many elements as classes
  have hzR : ∀ r : R, ∃ z : Subring.center A, ∃ p, HasLead b ord (z : A) p ∧ cl p = r := by
    intro r
    obtain ⟨z, hzc, hzl⟩ := hz (ρ (r : G)) ((hR _).mp (by rw [h.cl_rep]; exact r.2))
    exact ⟨⟨z, hzc⟩, _, hzl, by rw [map_add, h.cl_rep, hδ, add_zero]⟩
  choose z zp hzl hzc using hzR
  let ι := R × Fin R.index
  let w : ι → A := fun i => (z i.1 : A) * b (ρ (t i.2))
  obtain ⟨eG⟩ : Nonempty (ι ≃ G) := ⟨Fintype.equivOfCardEq (by
    simp only [ι, ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_fin]
    exact R.card_mul_index)⟩
  let W : Matrix ι ι (AddMonoidAlgebra k P) :=
    Matrix.of fun i j => classCoord b cl div (eG j) (w i)
  have hw : ∀ i, w i = ∑ j, h.latticeHom (W i j) * b (ρ (eG j)) := fun i =>
    (h.sum_latticeHom_classCoord_mul (w i)).symm.trans (Equiv.sum_comp eG
      fun g => h.latticeHom (classCoord b cl div g (w i)) * b (ρ g)).symm
  have hdet : W.det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv, hvW⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    set s := Finset.univ.filter fun i => v i ≠ 0
    have hs : s.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      exact ⟨i, by simpa [s] using hi⟩
    have hp : ∀ i, ∃ p, v i ≠ 0 → HasLead b ord (h.latticeHom (v i)) p ∧ cl p = 0 := by
      intro i
      by_cases hi : v i = 0
      · exact ⟨0, fun h0 => absurd hi h0⟩
      · obtain ⟨p, hp⟩ := h.exists_hasLead_latticeHom hb hi
        exact ⟨p, fun _ => hp⟩
    choose p hp using hp
    refine sum_ne_zero_of_hasLead (b := b) hb.ord_injective hs
      (f := fun i => h.latticeHom (v i) * w i) (p := fun i => p i + (zp i.1 + ρ (t i.2)))
      (fun i hi => (hp i (Finset.mem_filter.mp hi).2).1.mul hb ((hzl i.1).mul hb (hlead1 _)))
      (fun i hi j hj e => ?_) ?_
    · have e1 := congrArg cl e
      rw [map_add, map_add, map_add, map_add, h.cl_rep, h.cl_rep, hzc, hzc,
        (hp i (Finset.mem_filter.mp hi).2).2, (hp j (Finset.mem_filter.mp hj).2).2, zero_add,
        zero_add] at e1
      have e2 : i.2 = j.2 := ht _ _ (by
        rw [show t i.2 - t j.2 = (j.1 : G) - i.1 by
          rw [sub_eq_sub_iff_add_eq_add, add_comm (t i.2), e1]]
        exact sub_mem j.1.2 i.1.2)
      rw [e2] at e1
      exact Prod.ext (Subtype.ext (add_right_cancel e1)) e2
    · rw [Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by
        rw [show v i = 0 by simpa [s] using hi, map_zero, zero_mul]]
      simp only [hw, Finset.mul_sum, ← mul_assoc, ← map_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_mul, ← map_sum, show ∑ i, v i * W i j = Matrix.vecMul v W j from rfl, hvW,
        Pi.zero_apply, map_zero, zero_mul]
  refine ⟨fun j => b (ρ (t j)), ⟨_, h.latticeHom_mem_center W.det⟩, ?_, hli, fun x => ?_⟩
  · intro e
    exact hdet (h.latticeHom_injective ((congrArg Subtype.val e).trans (map_zero _).symm))
  have hrep : ∀ g, h.latticeHom W.det * b (ρ (eG g)) =
      ∑ i, h.latticeHom (W.adjugate g i) * w i := by
    intro g
    simp only [hw, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm, Finset.sum_eq_single g]
    · rw [← Finset.sum_mul, ← map_sum, show ∑ i, W.adjugate g i * W i g = (W.adjugate * W) g g
        from rfl, W.adjugate_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    · intro j _ hj
      rw [← Finset.sum_mul, ← map_sum, show ∑ i, W.adjugate g i * W i j = (W.adjugate * W) g j
        from rfl, W.adjugate_mul, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hj), smul_zero,
        map_zero, zero_mul]
    · exact fun hn => absurd (Finset.mem_univ g) hn
  refine ⟨fun j => ∑ g, ∑ r : R, ⟨_, h.latticeHom_mem_center (classCoord b cl div (eG g) x)⟩ *
    ⟨_, h.latticeHom_mem_center (W.adjugate g (r, j))⟩ * z r, ?_⟩
  show h.latticeHom W.det * x = ∑ j, _ • b (ρ (t j))
  conv_lhs => rw [← h.sum_latticeHom_classCoord_mul x, Finset.mul_sum,
    ← Equiv.sum_comp eG fun g => h.latticeHom W.det * (h.latticeHom (classCoord b cl div g x) *
      b (ρ g))]
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm (γ := Fin R.index)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_assoc, (h.latticeHom_commute W.det _).eq, mul_assoc, hrep, Fintype.sum_prod_type,
    Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [w, Subring.smul_def, Subring.coe_mul, smul_eq_mul, mul_assoc]

include h hb hcard hR in
/-- **The generic Azumaya property**: for a nonzero central `z` the base change of the algebra to
every nonzero commutative algebra over the centre in which `z` is invertible is an Azumaya
algebra of rank `|G ⧸ R|`. -/
theorem exists_isAzumaya_tensor.{w} : ∃ z : Subring.center A, z ≠ 0 ∧
    ∀ (S : Type w) [CommRing S] [Nontrivial S] [Algebra (Subring.center A) S],
      IsUnit (algebraMap (Subring.center A) S z) → IsAzumaya S (S ⊗[Subring.center A] A) ∧
        Module.finrank S (S ⊗[Subring.center A] A) = R.index := by
  have := hb.isDomain
  have := h.moduleFinite_center
  have hprime : ∀ a a' : A, (∀ r, a * r * a' = 0) → a = 0 ∨ a' = 0 := fun a a' ha =>
    mul_eq_zero.mp (by simpa using ha 1)
  obtain ⟨z, hz, hS⟩ := Unicity.exists_isAzumaya_tensor_subringCenter.{w} (A := A) hprime
  refine ⟨z, hz, fun S _ _ _ hu => ⟨(hS S hu).1, ?_⟩⟩
  rw [(hS S hu).2]
  obtain ⟨e, d, hd, hli, hspan⟩ := h.exists_basis_center hb hcard R hR
  choose v hv using hspan
  have := Unicity.isDomain_subringCenter_of_prime hprime
  exact Unicity.finrank_tensor_of_generic_data hli hv (FractionRing (Subring.center A))
    (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hd))

include h in
/-- Over an algebraically closed field every maximal ideal of the centre has residue field
`k`. -/
theorem exists_sub_algebraMap_mem [IsAlgClosed k] [AddMonoid.FG P]
    (m : Ideal (Subring.center A)) (hm : m.IsMaximal) (x : Subring.center A) :
    ∃ (a : k) (ha : algebraMap k A a ∈ Subring.center A), x - ⟨_, ha⟩ ∈ m := by
  classical
  let f : k →+* Subring.center A := (algebraMap k A).codRestrict _ fun a =>
    Subring.mem_center_iff.mpr fun y => (Algebra.commutes a y).symm
  let ψ : AddMonoidAlgebra k P →+* Subring.center A :=
    h.latticeHom.toRingHom.codRestrict _ h.latticeHom_mem_center
  let _ : Algebra k (Subring.center A) := f.toAlgebra
  let _ : Algebra (AddMonoidAlgebra k P) A :=
    h.latticeHom.toRingHom.toAlgebra' fun p y => (h.latticeHom_commute p y).eq
  let _ : Algebra (AddMonoidAlgebra k P) (Subring.center A) := ψ.toAlgebra
  have : IsScalarTower k (AddMonoidAlgebra k P) (Subring.center A) :=
    IsScalarTower.of_algebraMap_eq fun a => Subtype.ext (h.latticeHom.commutes a).symm
  have : IsNoetherianRing (AddMonoidAlgebra k P) :=
    Algebra.FiniteType.isNoetherianRing k _
  have : Module.Finite (AddMonoidAlgebra k P) A := by
    refine ⟨⟨Finset.univ.image fun g => b (ρ g), eq_top_iff.mpr fun y _ => ?_⟩⟩
    rw [← h.sum_latticeHom_classCoord_mul y]
    refine Submodule.sum_mem _ fun g _ => ?_
    exact Submodule.smul_mem _ (classCoord b cl div g y) (Submodule.subset_span (by simp))
  let inc : Subring.center A →ₗ[AddMonoidAlgebra k P] A :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : Module.Finite (AddMonoidAlgebra k P) (Subring.center A) :=
    Module.Finite.of_injective inc Subtype.val_injective
  have : Algebra.FiniteType k (Subring.center A) :=
    Algebra.FiniteType.trans (R := k) (S := AddMonoidAlgebra k P) inferInstance inferInstance
  let _ := Ideal.Quotient.field m
  have : Algebra.FiniteType k (Subring.center A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) (Ideal.Quotient.mkₐ_surjective k m)
  have : Module.Finite k (Subring.center A ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing k _
  obtain ⟨a, ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := k) (K := Subring.center A ⧸ m)).2 (Ideal.Quotient.mk m x)
  refine ⟨a, (f a).2, Ideal.Quotient.eq.mp ?_⟩
  rw [← ha]
  rfl

end IsCentralLattice

end LeadingExponent
