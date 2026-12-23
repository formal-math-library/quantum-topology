/-
The double centralizer theorem for braided fusion categories, without a ribbon structure.
-/
import Canon.Lemmas.DeligneProduct.Generation
import Canon.Lemmas.Pivotal.NormalizedOrthogonality
import Canon.Lemmas.SquaredNorm.Fusion
import Canon.Lemmas.TensorCat.CentralizerModular
import Canon.Lemmas.TensorCat.STilde

/-!
# The double centralizer theorem for braided fusion categories

Let `C` be a braided fusion category over an algebraically closed field of characteristic zero.
No spherical or ribbon structure is assumed.

* `TensorCat.isNondegenerate_iff_hasTrivialMugerCenter`: the matrix `S̃` is non-degenerate if
  and only if the transparent objects are the sums of copies of the unit object;
* `TensorCat.centralizer_centralizer_of_hasTrivialMugerCenter`: in that case the centralizer
  of the centralizer of a fusion subcategory is the subcategory itself.

The dimensions that occur are products of the left and right dimensions of simple objects,
whose finite sums are not zero by the positivity of the squared norms.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- The sum over a non-empty set of classes of simple objects of the products of the left and
right dimensions, taken with any two-sided duals, is not zero. -/
theorem sum_leftDim_mul_rightDim_ne_zero (X' : SimpleClass C → C)
    [∀ a : SimpleClass C, ExactPairing a.out (X' a)]
    [∀ a : SimpleClass C, ExactPairing (X' a) a.out] (dL dR : SimpleClass C → k)
    (hdL : ∀ a : SimpleClass C, Pivotal.leftTrace a.out (X' a) (𝟙 a.out) = dL a • 𝟙 (𝟙_ C))
    (hdR : ∀ a : SimpleClass C, Pivotal.rightTrace a.out (X' a) (𝟙 a.out) = dR a • 𝟙 (𝟙_ C))
    (S : Finset (SimpleClass C)) (hS : S.Nonempty) : ∑ a ∈ S, dL a * dR a ≠ 0 := by
  let r : RigidCategory C := IsMultitensor.rigidCategory k C
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k))
  let ψ : ∀ a : SimpleClass C, a.out ≅ ((a.outᘁ : C)ᘁ : C) := fun a =>
    (nonempty_iso_rightDual_rightDual k a.out).some
  have hval : ∀ a : SimpleClass C, dL a * dR a =
      endScalar k (quantumTraceB (ψ a).hom) * endScalar k (quantumTraceB ((ψ a).invᘁ)) := by
    intro a
    rw [endScalar_quantumTrace_mul_eq_trace_mul k (Iso.refl a.out) (ψ a) (Y₂ := X' a), hdL,
      hdR, endScalar_smul_id k h1, endScalar_smul_id k h1, mul_comm]
  have : Nonempty S := hS.to_subtype
  rw [← Finset.sum_coe_sort]
  refine SquaredNorm.sum_ne_zero_of_nonneg_roots _ (fun a => ?_) fun a => ?_
  · rw [hval]
    exact endScalar_quantumTrace_mul_ne_zero k (ψ a)
  · rw [hval]
    exact exists_monic_aeval_endScalar_quantumTrace_mul k (ψ a)

variable [BraidedCategory C]

omit [IsAlgClosed k] [CharZero k] in
include k in
/-- The unit class is the only class of transparent simple objects when the Müger centre is
trivial. -/
theorem SimpleClass.eq_of_forall_centralize_of_hasTrivialMugerCenter
    (h : HasTrivialMugerCenter C) {one a : SimpleClass C} (e1 : one.out ≅ 𝟙_ C)
    (ha : ∀ b : SimpleClass C, Centralize a.out b.out) : a = one := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hM : mugerCenter C a.out :=
    (centralizer_iff_forall_simpleClass k ⊤ a.out).mpr fun b _ => ha b
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := h a.out hM
  obtain ⟨j, hj⟩ : ∃ j, e.hom ≫ b.π j ≠ 0 := by
    by_contra hno
    push Not at hno
    apply SimpleClass.id_out_ne_zero a
    have h0 : e.hom = 0 := hb.isLimit.hom_ext fun j => by
      cases j with
      | mk j => simpa using hno j
    rw [← e.hom_inv_id, h0, Limits.zero_comp]
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  by_contra hne
  apply hj
  rw [← Category.comp_id (e.hom ≫ b.π j), ← e1.inv_hom_id, ← Category.assoc,
    SimpleClass.homOrthogonal_out.eq_zero hne ((e.hom ≫ b.π j) ≫ e1.inv), Limits.zero_comp]

open Classical in
/-- In a braided fusion category over an algebraically closed field of characteristic zero, the
matrix `S̃` is non-degenerate exactly when the Müger centre is trivial. -/
theorem isNondegenerate_iff_hasTrivialMugerCenter :
    IsNondegenerate k C ↔ HasTrivialMugerCenter C := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  let r : RigidCategory C := IsMultitensor.rigidCategory k C
  let X' : SimpleClass C → C := fun a => (a.out)ᘁ
  let _ : ∀ a : SimpleClass C, ExactPairing (X' a) a.out := fun a =>
    Pivotal.twistedSwap a.out (a.out)ᘁ (Iso.refl _)
  choose m hm using fun v i : SimpleClass C =>
    hsplit v.out inferInstance (Pivotal.encircle i.out (X' i) v.out)
  choose dR hdR using fun i : SimpleClass C =>
    hsplit (𝟙_ C) hsimple1 (Pivotal.rightTrace i.out (X' i) (𝟙 i.out))
  choose dL hdL using fun i : SimpleClass C =>
    hsplit (𝟙_ C) hsimple1 (Pivotal.leftTrace i.out (X' i) (𝟙 i.out))
  obtain ⟨dual, hdual'⟩ := SimpleClass.exists_dual_of_split k hsplit X'
  have hdual : ∀ i, Nonempty (X' i ≅ (dual i).out) := fun i => ⟨(hdual' i).some.symm⟩
  obtain ⟨e1⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  have hs : ∀ (a : SimpleClass C) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙 a.out :=
    fun a => hsplit a.out inferInstance
  rw [isNondegenerate_iff_isUnit_det k X' m hm dR hdR]
  constructor
  · intro hdet
    have hK : IsUnit (Matrix.of fun v i : (Finset.univ : Finset (SimpleClass C)) =>
        m v i / dR i).det := by
      let e : (Finset.univ : Finset (SimpleClass C)) ≃ SimpleClass C :=
        Equiv.subtypeUnivEquiv Finset.mem_univ
      rw [show (Matrix.of fun v i : (Finset.univ : Finset (SimpleClass C)) => m v i / dR i) =
        (Matrix.of fun v i => m v i / dR i).submatrix e e from rfl, Matrix.det_submatrix_equiv_self]
      exact hdet
    have hZ := (Pivotal.exists_iso_tensor_of_isUnit_det_encircle (fun a : SimpleClass C => a.out)
      X' SimpleClass.homOrthogonal_out hs SimpleClass.id_out_ne_zero
      (fun Z => nonempty_decomposition_out k Z) _ e1 dual hdual Finset.univ (Finset.mem_univ _)
      (fun _ _ => Finset.mem_univ _)
      (fun y _ z _ => ⟨(nonempty_decomposition_out k _).some, fun _ => Finset.mem_univ _⟩)
      m hm dR hdR hK).1
    intro Y hY
    obtain ⟨D⟩ := nonempty_decomposition_out k Y
    have hidx : ∀ j, D.idx j = SimpleClass.mk (𝟙_ C) := fun j => hZ _ (Finset.mem_univ _)
      fun u _ => (centralizer_of_retract ⟨D.ι j, D.π j, D.ι_π j⟩ hY) u.out trivial
    let e : ∀ j, (D.idx j).out ≅ 𝟙_ C := fun j => eqToIso (by rw [hidx j]) ≪≫ e1
    let D' : Decomposition (fun _ : Unit => 𝟙_ C) Y :=
      { n := D.n
        idx := fun _ => ()
        ι := fun j => (e j).inv ≫ D.ι j
        π := fun j => D.π j ≫ (e j).hom
        ι_π := fun j => by
          rw [Category.assoc, ← Category.assoc (D.ι j), D.ι_π, Category.id_comp, Iso.inv_hom_id]
        ι_π_ne := fun j j' h => by
          rw [Category.assoc, ← Category.assoc (D.ι j), D.ι_π_ne j j' h, Limits.zero_comp,
            Limits.comp_zero]
        total := by simpa using D.total }
    obtain ⟨b, hpt, ⟨hb⟩⟩ := D'.exists_bicone
    exact ⟨_, b, ⟨hb⟩, ⟨eqToIso hpt.symm⟩⟩
  · intro h
    have hcen : ∀ w : SimpleClass C, (∀ u : SimpleClass C,
        Pivotal.monodromy w.out u.out = 𝟙 (w.out ⊗ u.out)) → w = SimpleClass.mk (𝟙_ C) :=
      fun w hw => SimpleClass.eq_of_forall_centralize_of_hasTrivialMugerCenter k h e1 hw
    have hD := sum_leftDim_mul_rightDim_ne_zero k X' dL dR hdL hdR Finset.univ
      ⟨SimpleClass.mk (𝟙_ C), Finset.mem_univ _⟩
    have hrow := Pivotal.sum_normalized_mul_dual_column (fun a : SimpleClass C => a.out) X'
      SimpleClass.homOrthogonal_out hs SimpleClass.id_out_ne_zero
      (fun Z => nonempty_decomposition_out k Z) _ e1 dual hdual m hm dL dR hdL hdR hcen hD
    let B : Matrix (SimpleClass C) (SimpleClass C) k := Matrix.of fun i w =>
      (∑ l, dL l * dR l)⁻¹ * (dL i * dR i * (dL w * dR w) * (m (dual w) i / dR i))
    have hBM : B * Matrix.of (fun v i => m v i / dR i) = 1 := by
      ext i j
      calc _ = (∑ l, dL l * dR l)⁻¹ * ∑ w, dL i * dR i * (dL w * dR w) * (m (dual w) i / dR i) *
            (m w j / dR j) := by
            rw [Matrix.mul_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun w _ => by simp only [B, Matrix.of_apply]; ring
        _ = _ := by
            rw [hrow i j, Matrix.one_apply, mul_ite, mul_zero, inv_mul_cancel₀ hD]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (IsUnit.of_mul_eq_one_right _ hBM)

open Classical in
include k in
/-- **The double centralizer theorem** (Drinfeld, Gelaki, Nikshych, Ostrik, Theorem 3.10): in a
braided fusion category with trivial Müger centre over an algebraically closed field of
characteristic zero, a fusion subcategory is the centralizer of its centralizer. -/
theorem centralizer_centralizer_of_hasTrivialMugerCenter (h : HasTrivialMugerCenter C)
    (P : ObjectProperty C) [IsThickMonoidal P]
    (hP : ∀ X X' : C, ExactPairing X X' → P X → P X') :
    centralizer (centralizer P) = P := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasFiniteBiproducts k C
  refine le_antisymm (fun Y hY => ?_) (le_centralizer_centralizer P)
  obtain ⟨DY⟩ := nonempty_decomposition_out k Y
  refine IsThickMonoidal.prop_of_decomposition P DY fun j => ?_
  have hz : centralizer (centralizer P) (DY.idx j).out :=
    centralizer_of_retract ⟨DY.ι j, DY.π j, DY.ι_π j⟩ hY
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  let r : RigidCategory C := IsMultitensor.rigidCategory k C
  let X' : SimpleClass C → C := fun a => (a.out)ᘁ
  let _ : ∀ a : SimpleClass C, ExactPairing (X' a) a.out := fun a =>
    Pivotal.twistedSwap a.out (a.out)ᘁ (Iso.refl _)
  choose m hm using fun v i : SimpleClass C =>
    hsplit v.out inferInstance (Pivotal.encircle i.out (X' i) v.out)
  choose dR hdR using fun i : SimpleClass C =>
    hsplit (𝟙_ C) hsimple1 (Pivotal.rightTrace i.out (X' i) (𝟙 i.out))
  choose dL hdL using fun i : SimpleClass C =>
    hsplit (𝟙_ C) hsimple1 (Pivotal.leftTrace i.out (X' i) (𝟙 i.out))
  obtain ⟨dual, hdual'⟩ := SimpleClass.exists_dual_of_split k hsplit X'
  have hdual : ∀ i, Nonempty (X' i ≅ (dual i).out) := fun i => ⟨(hdual' i).some.symm⟩
  obtain ⟨e1⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  let K : Finset (SimpleClass C) := Finset.univ.filter fun a => P a.out
  have hK : ∀ a, a ∈ K ↔ P a.out := fun a => by simp [K]
  refine (hK _).mp (Pivotal.mem_of_forall_monodromy_eq_id (fun a : SimpleClass C => a.out) X'
    SimpleClass.homOrthogonal_out (fun a => hsplit a.out inferInstance)
    SimpleClass.id_out_ne_zero (fun Z => nonempty_decomposition_out k Z) _ e1 dual hdual m hm dL
    dR hdL hdR
    (fun w hw => SimpleClass.eq_of_forall_centralize_of_hasTrivialMugerCenter k h e1 hw)
    (sum_leftDim_mul_rightDim_ne_zero k X' dL dR hdL hdR) K
    ((hK _).mpr (IsThickMonoidal.prop_of_iso P e1.symm P.prop_unit)) (fun i hi => (hK _).mpr
      (IsThickMonoidal.prop_of_iso P (hdual i).some (hP i.out _ inferInstance ((hK i).mp hi))))
    (fun y hy z hz => ?_) _ fun v hv => (hz v.out ?_).symm)
  · obtain ⟨D⟩ := nonempty_decomposition_out k (y.out ⊗ z.out)
    exact ⟨D, fun j => (hK _).mpr (P.prop_of_retract ⟨D.ι j, D.π j, D.ι_π j⟩
      (P.prop_tensor ((hK y).mp hy) ((hK z).mp hz)))⟩
  · exact (centralizer_iff_forall_simpleClass k P v.out).mpr fun a ha => hv a ((hK a).mpr ha)

end TensorCat
