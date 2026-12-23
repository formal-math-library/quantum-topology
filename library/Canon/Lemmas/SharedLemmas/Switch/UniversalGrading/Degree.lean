import Canon.CategoryTheory.Monoidal.Fusion.FrobeniusPerron
import Canon.Lemmas.RingTheory.FusionUniversalGrading
import Canon.Lemmas.TensorCat.GradingSimple
import Canon.Lemmas.TensorCat.WeaklyIntegralGrading

/-!
# Degrees of simple objects and the adjoint subcategory

Let `C` be a fusion category over an algebraically closed field. A grading of `C` by a group is
the same as a map from the classes of simple objects to the group that is multiplicative on the
fusion rules: the degree of a simple constituent of `X ⊗ Y` is the product of the degrees of `X`
and `Y`.

* `SharedLemmas.UniversalGrading.exists_degree`: the degrees of the simple objects in a grading;
* `SharedLemmas.UniversalGrading.adjointSubcategory_le_of_degree`: every degree is `1` on the
  adjoint subcategory;
* `SharedLemmas.UniversalGrading.exists_degree_adjointSubcategory`: some surjective degree is `1`
  nowhere else;
* `SharedLemmas.UniversalGrading.existsUnique_monoidHom_degree`: every degree factors through such a
  degree by a unique homomorphism of groups.
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory hiding fusionCoeff
open CategoryTheory.Limits Module TensorCat

universe w w₁ w₂ v u

namespace SharedLemmas.UniversalGrading

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- There is a non-zero morphism between two objects exactly when their morphisms form a space of
non-zero dimension. -/
theorem exists_ne_zero_iff_finrank_ne_zero (X Z : C) :
    (∃ f : X ⟶ Z, f ≠ 0) ↔ finrank k (X ⟶ Z) ≠ 0 := by
  have := IsLocallyFinite.finite_hom (k := k) X Z
  rw [← Nat.pos_iff_ne_zero]
  exact Module.finrank_pos_iff_exists_ne_zero.symm

include k in
/-- A grading of a fusion category is given by the degrees of the simple objects: the degree is
multiplicative on the fusion rules, a component consists of the objects all of whose simple
constituents have that degree, and the grading is faithful exactly when every degree occurs. -/
theorem exists_degree {G : Type w₁} [Group G] (γ : Grading G C) :
    ∃ d : SimpleClass C → G,
      (∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 → d z = d x * d y) ∧
      (∀ g, γ.component g = ofSimpleClasses {a | d a = g}) ∧
      (γ.IsFaithful ↔ Function.Surjective d) := by
  have := IsLocallyFinite.hasKernels k C
  choose d hd using fun a : SimpleClass C => γ.exists_component_of_simple a.out
  have hcomp : ∀ g, γ.component g = ofSimpleClasses {a | d a = g} := by
    intro g
    ext Z
    refine ⟨fun hZ a ⟨f, hf⟩ => γ.eq_of_hom_ne_zero (hd a) hZ hf, fun hZ => ?_⟩
    obtain ⟨D⟩ := nonempty_decomposition_out k Z
    obtain ⟨b, hpt, ⟨hb⟩⟩ := D.exists_bicone
    rw [← hpt]
    refine γ.biproduct_mem g b hb fun j => ?_
    have h := hZ (D.idx j) ⟨D.ι j, fun h0 => SimpleClass.id_out_ne_zero (D.idx j) (by
      rw [← D.ι_π j, h0, zero_comp])⟩
    exact h ▸ hd (D.idx j)
  refine ⟨d, fun x y z h => ?_, hcomp, fun hγ g => ?_, fun hd' g => ?_⟩
  · obtain ⟨f, hf⟩ := (exists_ne_zero_iff_finrank_ne_zero k z.out _).2 h
    exact γ.eq_of_hom_ne_zero (hd z) (γ.tensor_mem (hd x) (hd y)) hf
  · obtain ⟨Z, hZ, hZ0⟩ := hγ g
    obtain ⟨a, ha⟩ := exists_finrank_out_ne_zero k hZ0
    rw [hcomp] at hZ
    exact ⟨a, hZ a ((exists_ne_zero_iff_finrank_ne_zero k a.out Z).2 ha)⟩
  · obtain ⟨a, rfl⟩ := hd' g
    exact ⟨a.out, hd a, Simple.not_isZero _⟩

variable [IsAlgClosed k]

/-- The fusion rules of a fusion category over an algebraically closed field form a system of
fusion rules. -/
theorem isFusionSystem [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] :
    FusionClosure.IsFusionSystem
      (fun a b c : SimpleClass C => fusionCoeff k a.out b.out c.out) (SimpleClass.unit k C)
      (SimpleClass.dual k) :=
  SimpleClass.isFusionSystem_of_split k (IsLocallyFinite.exists_eq_smul_id_of_simple k)

section Degree

variable {G : Type w₁} [Group G] {d : SimpleClass C → G}
  (hd : ∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 → d z = d x * d y)

include hd

/-- The degree of a constituent of the product of a simple object with its dual is `1`. -/
theorem degree_eq_one_of_dual {i l : SimpleClass C}
    (h : fusionCoeff k i.out (SimpleClass.dual k i).out l.out ≠ 0) : d l = 1 := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let := Fintype.ofFinite (SimpleClass C)
  exact FusionClosure.IsAdjointLabel.map_eq_one (isFusionSystem k) hd (.base h)

/-- The degree of the unit object is `1`. -/
theorem degree_unit : d (SimpleClass.unit k C) = 1 := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let := Fintype.ofFinite (SimpleClass C)
  have h := isFusionSystem k (C := C)
  exact degree_eq_one_of_dual k hd (i := SimpleClass.unit k C) (by
    rw [h.dual_one]
    simp)

/-- The degree of the dual of a simple object is the inverse of its degree. -/
theorem degree_dual (a : SimpleClass C) : d (SimpleClass.dual k a) = (d a)⁻¹ := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let := Fintype.ofFinite (SimpleClass C)
  have h := hd a (SimpleClass.dual k a) (SimpleClass.unit k C) (by
    rw [(isFusionSystem k (C := C)).dual_one]
    simp)
  rw [degree_unit k hd] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- **The adjoint subcategory has degree `1`.** A degree that is multiplicative on the fusion rules
is `1` on every simple constituent of an object of the adjoint subcategory. -/
theorem adjointSubcategory_le_of_degree [RightRigidCategory C] [HasBinaryBiproducts C] :
    adjointSubcategory C ≤ ofSimpleClasses {a | d a = 1} := by
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have hT : IsThickMonoidal (ofSimpleClasses {a | d a = 1}) :=
    isThickMonoidal_ofSimpleClasses k _ (degree_unit k hd) fun i j l hi hj hl =>
      (hd i j l hl).trans (by rw [show d i = 1 from hi, show d j = 1 from hj, one_mul])
  intro X hX
  refine hX _ hT.prop_unit (fun hY hZ => hT.prop_tensor _ _ hY hZ)
    (fun {Y} hY => IsThickMonoidal.prop_rightDual k _ (X := Y) hY) ?_ ?_
    (fun hY hZ => hT.prop_biprod _ (BinaryBiproduct.isBilimit _ _) hY hZ) ?_
  · intro Y Z f _ hZ a ⟨g, hg⟩
    exact hZ a ⟨g ≫ f, fun h0 => hg (by rw [← cancel_mono f, h0, zero_comp])⟩
  · intro Y Z f _ hY a ha
    rw [exists_ne_zero_iff_finrank_ne_zero k, ← finrank_hom_symm_of_split k hsplit,
      ← exists_ne_zero_iff_finrank_ne_zero k] at ha
    obtain ⟨g, hg⟩ := ha
    refine hY a ?_
    rw [exists_ne_zero_iff_finrank_ne_zero k, ← finrank_hom_symm_of_split k hsplit,
      ← exists_ne_zero_iff_finrank_ne_zero k]
    exact ⟨f ≫ g, fun h0 => hg (by rw [← cancel_epi f, h0, comp_zero])⟩
  · intro Y _ a ha
    have := IsMultitensor.simple_of_exactPairing k Y Yᘁ
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso Y
    obtain ⟨q⟩ := SimpleClass.nonempty_exactPairing_out_dual k (SimpleClass.mk Y)
    have q' : ExactPairing (SimpleClass.mk Y).out Yᘁ := exactPairingCongrLeft e
    refine degree_eq_one_of_dual k hd (i := SimpleClass.mk Y) ?_
    rw [fusionCoeff, (Linear.homCongr k (Iso.refl a.out) (e ⊗ᵢ rightDualIso q q')).finrank_eq]
    exact (exists_ne_zero_iff_finrank_ne_zero k a.out _).1 ha

end Degree

section AdjointSubcategory

variable [RightRigidCategory C] [HasBinaryBiproducts C]

/-- **A degree that is `1` on the adjoint subcategory only.** There is a surjective degree,
multiplicative on the fusion rules, whose value is `1` only on simple objects of the adjoint
subcategory. -/
theorem exists_degree_adjointSubcategory :
    ∃ (U : Type u) (_ : Group U) (d : SimpleClass C → U), Function.Surjective d ∧
      (∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 → d z = d x * d y) ∧
      ∀ a, d a = 1 → adjointSubcategory C a.out := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let := Fintype.ofFinite (SimpleClass C)
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have : (adjointSubcategory C).IsStableUnderRetracts :=
    ⟨fun r hY P h1 h2 h3 h4 h5 h6 h7 => h4 r.i (hY P h1 h2 h3 h4 h5 h6 h7)⟩
  obtain ⟨U, hU, d, hsurj, hmul, hone, -⟩ :=
    FusionClosure.exists_universalGrading.{u, u} (isFusionSystem k (C := C))
  refine ⟨U, hU, d, hsurj, hmul, fun a ha => FusionClosure.IsAdjointLabel.induction_le
    (D := fun l : SimpleClass C => adjointSubcategory C l.out) (fun i l hl => ?_)
    (fun i j l hi hj hl => ?_) ((hone a).1 ha)⟩
  · obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso k i (i.out)ᘁ
    refine prop_out_of_finrank_ne_zero k _ hsplit (Z := i.out ⊗ (i.out)ᘁ)
      (fun P _ _ _ _ _ _ h7 => h7 _ inferInstance) l ?_
    rwa [← (Linear.homCongr k (Iso.refl l.out) (whiskerLeftIso i.out e)).finrank_eq]
  · exact prop_out_of_finrank_ne_zero k _ hsplit (Z := i.out ⊗ j.out)
      (fun P h1 h2 h3 h4 h5 h6 h7 =>
        h2 (hi P h1 h2 h3 h4 h5 h6 h7) (hj P h1 h2 h3 h4 h5 h6 h7)) l hl

/-- **Universality.** Let `d` be a surjective degree whose value is `1` only on simple objects of
the adjoint subcategory. Every degree is the composite of `d` with a unique homomorphism of
groups. -/
theorem existsUnique_monoidHom_degree {U : Type w₁} [Group U] {G : Type w₂} [Group G]
    {d : SimpleClass C → U} (hsurj : Function.Surjective d)
    (hd : ∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 → d z = d x * d y)
    (hone : ∀ a, d a = 1 → adjointSubcategory C a.out) {d' : SimpleClass C → G}
    (hd' : ∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 → d' z = d' x * d' y) :
    ∃! π : U →* G, ∀ a, π (d a) = d' a := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let := Fintype.ofFinite (SimpleClass C)
  have h := isFusionSystem k (C := C)
  have hfib : ∀ a b, d a = d b → d' a = d' b := by
    intro a b hab
    obtain ⟨z, hz⟩ := FusionClosure.exists_ne_zero h a (SimpleClass.dual k b)
    have h1 : d z = 1 := by rw [hd _ _ _ hz, degree_dual k hd, hab, mul_inv_cancel]
    have h2 : d' z = 1 :=
      (ofSimpleClasses_out_iff k _ z).1 (adjointSubcategory_le_of_degree k hd' _ (hone z h1))
    rwa [hd' _ _ _ hz, degree_dual k hd', mul_inv_eq_one] at h2
  choose s hs using hsurj
  refine ⟨MonoidHom.mk' (fun u => d' (s u)) fun u v => ?_,
    fun a => hfib _ _ (hs (d a)), fun π hπ => MonoidHom.ext fun u => ?_⟩
  · obtain ⟨z, hz⟩ := FusionClosure.exists_ne_zero h (s u) (s v)
    rw [← hd' _ _ _ hz]
    exact hfib _ _ (by rw [hs, hd _ _ _ hz, hs, hs])
  · simpa [hs] using hπ (s u)

end AdjointSubcategory

end SharedLemmas.UniversalGrading
