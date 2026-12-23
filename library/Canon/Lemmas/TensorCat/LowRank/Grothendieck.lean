import Canon.Lemmas.LowRank.Data
import Canon.Lemmas.Grothendieck.EquivOfStructureConstants
import Canon.Lemmas.Grothendieck.SimpleClassBasis
import Canon.Lemmas.TensorCat.GrothendieckEquivalence
import Canon.TensorCat.GrothendieckEquivalence

/-!
# Grothendieck equivalence of fusion categories and equivalence of their fusion rules

The fusion rule of a fusion category over an algebraically closed field `k` is the function
`N x y z = dim Hom(z, x ⊗ y)` on the isomorphism classes of simple objects.  Two fusion
categories are Grothendieck equivalent exactly when a bijection of their classes of simple
objects carries one fusion rule to the other.

* `TensorCat.IsGrothendieckEquivalent.symm`, `trans`: Grothendieck equivalence is symmetric
  and transitive, for all monoidal categories with zero morphisms.
* `TensorCat.isGrothendieckEquivalent_of_fusionRuleEquiv`: fusion categories with equivalent
  fusion rules are Grothendieck equivalent.
* `TensorCat.isGrothendieckEquivalent_of_fusionRuleEquiv_of_fusionRuleEquiv`: the same when
  both fusion rules are equivalent to a third rule.
* `TensorCat.IsGrothendieckEquivalent.fusionRuleEquiv`: Grothendieck equivalent fusion
  categories have equivalent fusion rules.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory ModularData

universe w v₁ v₂ v₃ u₁ u₂ u₃ x

section Relation

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [HasZeroMorphisms E] [MonoidalCategory E]

/-- Grothendieck equivalence is symmetric. -/
theorem IsGrothendieckEquivalent.symm (h : IsGrothendieckEquivalent C D) :
    IsGrothendieckEquivalent D C :=
  GrothendieckRing.exists_ringEquiv_symm h

/-- Grothendieck equivalence is transitive. -/
theorem IsGrothendieckEquivalent.trans (h₁ : IsGrothendieckEquivalent C D)
    (h₂ : IsGrothendieckEquivalent D E) : IsGrothendieckEquivalent C E :=
  GrothendieckRing.exists_ringEquiv_trans h₁ h₂

end Relation

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsFusion k D]

include k in
/-- Two fusion categories over an algebraically closed field whose fusion rules differ by a
bijection of the classes of simple objects are Grothendieck equivalent. -/
theorem isGrothendieckEquivalent_of_fusionRuleEquiv
    (h : FusionRuleEquiv (fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
      (fun x y z : SimpleClass D => fusionCoeff k x.out y.out z.out)) :
    IsGrothendieckEquivalent C D := by
  classical
  obtain ⟨e, he⟩ := h
  have hfinC : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinD : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k D
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype (SimpleClass D) := Fintype.ofFinite _
  obtain ⟨i, -, hi⟩ := GrothendieckRing.exists_ringEquiv_of_forall_exists_finsupp k
    (fun a : SimpleClass C => a.out) (fun a : SimpleClass C => (e a).out)
    (fun a => inferInstance) (fun a => inferInstance)
    (fun a b hab => SimpleClass.eq_of_nonempty_out_iso hab)
    (fun a b hab => e.injective (SimpleClass.eq_of_nonempty_out_iso hab))
    (fun Z hZ => SimpleClass.exists_nonempty_iso_out Z hZ)
    (fun Z hZ => by
      obtain ⟨a, ha⟩ := SimpleClass.exists_nonempty_iso_out Z hZ
      exact ⟨e.symm a, by rwa [e.apply_symm_apply]⟩)
    (fun a b => by
      refine ⟨Finsupp.equivFunOnFinite.symm fun c => (fusionCoeff k a.out b.out c.out : ℤ),
        ?_, ?_⟩
      · rw [GrothendieckRing.mk_tensor, GrothendieckRing.mk_out_mul_mk_out k, Finsupp.sum_fintype]
        · rfl
        · exact fun c => zero_smul ℤ _
      · rw [GrothendieckRing.mk_tensor, GrothendieckRing.mk_out_mul_mk_out k, Finsupp.sum_fintype]
        · rw [← e.sum_comp]
          exact Finset.sum_congr rfl fun c _ => by
            have h := he a b c
            simp only at h
            rw [← h]
            rfl
        · exact fun c => zero_smul ℤ _)
  exact ⟨i, hi⟩

include k in
/-- Two fusion categories over an algebraically closed field whose fusion rules are both
equivalent to one rule `R` are Grothendieck equivalent. -/
theorem isGrothendieckEquivalent_of_fusionRuleEquiv_of_fusionRuleEquiv {J : Type x}
    {R : J → J → J → ℕ}
    (h : FusionRuleEquiv (fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out) R)
    (h' : FusionRuleEquiv (fun x y z : SimpleClass D => fusionCoeff k x.out y.out z.out) R) :
    IsGrothendieckEquivalent C D :=
  isGrothendieckEquivalent_of_fusionRuleEquiv k (h.trans h'.symm)

include k in
/-- Grothendieck equivalent fusion categories over an algebraically closed field have the same
fusion rule up to a bijection of the classes of simple objects. -/
theorem IsGrothendieckEquivalent.fusionRuleEquiv (h : IsGrothendieckEquivalent C D) :
    FusionRuleEquiv (fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
      (fun x y z : SimpleClass D => fusionCoeff k x.out y.out z.out) := by
  classical
  obtain ⟨f, hf⟩ := h
  have hfinC : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinD : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k D
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype (SimpleClass D) := Fintype.ofFinite _
  have hliD := GrothendieckRing.linearIndependent_mk_out k (C := D)
  have hliC := GrothendieckRing.linearIndependent_mk_out k (C := C)
  have hinjD : Function.Injective fun a : SimpleClass D => (GrothendieckRing.mk a.out :
      GrothendieckRing D) := hliD.injective
  have hinjC : Function.Injective fun a : SimpleClass C => (GrothendieckRing.mk a.out :
      GrothendieckRing C) := hliC.injective
  have hex : ∀ a : SimpleClass C, ∃ b : SimpleClass D,
      (GrothendieckRing.mk b.out : GrothendieckRing D) = f (GrothendieckRing.mk a.out) := by
    intro a
    have hmem : f (GrothendieckRing.mk a.out) ∈ GrothendieckRing.simpleClasses D := by
      rw [← hf]
      exact ⟨_, ⟨a.out, inferInstance, rfl⟩, rfl⟩
    rw [← GrothendieckRing.range_mk_out_eq_simpleClasses] at hmem
    exact hmem
  choose φ hφ using hex
  have hφinj : Function.Injective φ := by
    intro a b hab
    apply hinjC
    apply f.injective
    change f (GrothendieckRing.mk a.out) = f (GrothendieckRing.mk b.out)
    rw [← hφ a, ← hφ b, hab]
  have hφsurj : Function.Surjective φ := by
    intro b
    have hmem : (GrothendieckRing.mk b.out : GrothendieckRing D) ∈
        GrothendieckRing.simpleClasses D := ⟨b.out, inferInstance, rfl⟩
    rw [← hf] at hmem
    obtain ⟨y, hy, hyb⟩ := hmem
    rw [← GrothendieckRing.range_mk_out_eq_simpleClasses] at hy
    obtain ⟨a, rfl⟩ := hy
    refine ⟨a, ?_⟩
    apply hinjD
    change GrothendieckRing.mk (φ a).out = GrothendieckRing.mk b.out
    rw [hφ a]
    exact hyb
  let e : SimpleClass C ≃ SimpleClass D := Equiv.ofBijective φ ⟨hφinj, hφsurj⟩
  refine ⟨e, fun a b c => ?_⟩
  have h1 : f (GrothendieckRing.mk a.out * GrothendieckRing.mk b.out) =
      ∑ c : SimpleClass C, (fusionCoeff k a.out b.out c.out : ℤ) •
        (GrothendieckRing.mk (e c).out : GrothendieckRing D) := by
    rw [GrothendieckRing.mk_out_mul_mk_out k, map_sum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [map_zsmul]
      congr 1
      exact (hφ c).symm
  have h2 : f (GrothendieckRing.mk a.out * GrothendieckRing.mk b.out) =
      ∑ c : SimpleClass C, (fusionCoeff k (e a).out (e b).out (e c).out : ℤ) •
        (GrothendieckRing.mk (e c).out : GrothendieckRing D) := by
    rw [map_mul, ← hφ a, ← hφ b]
    change GrothendieckRing.mk (e a).out * GrothendieckRing.mk (e b).out = _
    rw [GrothendieckRing.mk_out_mul_mk_out k, ← e.sum_comp]
  have hli' : LinearIndependent ℤ fun c : SimpleClass C =>
      (GrothendieckRing.mk (e c).out : GrothendieckRing D) :=
    hliD.comp e e.injective
  have h3 := h1.symm.trans h2
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h3
  simp only [← sub_smul] at h3
  have h4 := (Fintype.linearIndependent_iff.mp hli') _ h3 c
  exact_mod_cast sub_eq_zero.mp h4

end Fusion

end TensorCat
