/-
The central class of a representation, without a spherical structure.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.CenterRow
import Canon.Lemmas.SphericalCover.Integral

/-!
# The dimension over the formal codegree of a pseudo-unitary fusion category

The classes of simple objects of the spherical cover of a fusion category `C` lie two over each
class of `C`. Pulling a representation of the fusion rule of `C` back to the cover doubles the
formal codegree, and pushing a central family of multiplicities forward keeps it central. So the
statement of `FarTopology.Subfactor.exists_central_mul_sq_eq` holds without a spherical
structure.

## Main results

* `FarTopology.Subfactor.exists_cover_projection`: the classes of the cover.
* `FarTopology.Subfactor.exists_central_mul_sq_eq_of_squaredNorm`
-/

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe v u

namespace FarTopology.Subfactor

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C] [IsFusion ℂ C]

/-- The classes of simple objects of the spherical cover lie two over each class of `C`, with
the same squared norm. -/
theorem exists_cover_projection [IsFusion ℂ (SphericalCover C)] :
    ∃ e : SimpleClass C × Bool ≃ SimpleClass (SphericalCover C), ∀ t,
      Nonempty ((SphericalCover.forget C).obj (e t).out ≅ t.1.out) ∧
        squaredNorm ℂ (e t).out = squaredNorm ℂ t.1.out := by
  classical
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  obtain ⟨q, d, hN, hsimple, hsurj⟩ := SphericalCover.exists_simple_signObj ℂ h2 (C := C)
  let e : SimpleClass C × Bool ≃ SimpleClass (SphericalCover C) :=
    @SimpleClass.equivOfComplete _ _ _ _ (SphericalCover.signObj hN) hsimple
      (SphericalCover.signObj_injective hN h2) hsurj
  refine ⟨e, fun t => ?_⟩
  obtain ⟨φ⟩ : Nonempty ((e t).out ≅ SphericalCover.signObj hN t) :=
    @SimpleClass.nonempty_out_mk_iso _ _ _ (SphericalCover.signObj hN t) (hsimple t)
  refine ⟨⟨(SphericalCover.forget C).mapIso φ⟩, ?_⟩
  have := hsimple t
  let := q t.1
  rw [squaredNorm_eq_of_iso ℂ φ,
    squaredNorm_eq_mul_of_exactPairing ℂ (SphericalCover.signObj hN t)
      (SphericalCover.dualObj (SphericalCover.signObj hN t))
      (SphericalCover.leftTrace_frameObj hN t.1 _ _)
      (SphericalCover.rightTrace_frameObj hN t.1 _ _),
    squaredNorm_eq_mul_of_exactPairing ℂ t.1.out (t.1.outᘁ : C) (hN.leftTrace_id t.1)
      (hN.rightTrace_id t.1)]
  rcases t with ⟨a, b⟩
  cases b <;> simp

variable {C}

/-- **The central class of a representation, for a pseudo-unitary fusion category.** If the
squared norm of every simple object is the square of its Frobenius–Perron dimension, a
representation of the fusion rule with scalar commutant and formal codegree `f` gives natural
numbers `v`, central in the fusion ring, with
`f ^ 2 * (∑ v x * FPdim x) ^ 2 = (∑ FPdim x ^ 2) ^ 2`. -/
theorem exists_central_mul_sq_eq_of_squaredNorm [Fintype (SimpleClass C)]
    (hnorm : ∀ a : SimpleClass C, squaredNorm ℂ a.out = (FPdim a.out : ℂ) ^ 2)
    {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] {ρ : SimpleClass C → Matrix m m ℂ}
    (hρ : ∀ x y, ρ x * ρ y = ∑ z, (fusionCoeff ℂ x.out y.out z.out : ℂ) • ρ z)
    (hρ1 : ρ (SimpleClass.unit ℂ C) = 1)
    (hirr : ∀ A : Matrix m m ℂ, (∀ a, ρ a * A = A * ρ a) → ∃ c : ℂ, A = c • 1)
    {f : ℂ} (hf : ∑ x, ρ x * ρ (SimpleClass.dual ℂ x) = ((Fintype.card m : ℂ) * f) • 1) :
    ∃ v : SimpleClass C → ℕ,
      (∀ y w : SimpleClass C, ∑ x : SimpleClass C, v x * fusionCoeff ℂ x.out y.out w.out =
        ∑ x : SimpleClass C, v x * fusionCoeff ℂ y.out x.out w.out) ∧
      f ^ 2 * (∑ x : SimpleClass C, (v x : ℂ) * (FPdim x.out : ℂ)) ^ 2 =
        (∑ x : SimpleClass C, (FPdim x.out : ℂ) ^ 2) ^ 2 := by
  classical
  have hP : IsFusion ℂ (SphericalCover C) := SphericalCover.isFusion ℂ two_ne_zero
  have hfinP : Finite (SimpleClass (SphericalCover C)) :=
    SimpleClass.finite_of_isFiniteAbelian ℂ _
  let _ : Fintype (SimpleClass (SphericalCover C)) := Fintype.ofFinite _
  obtain ⟨e, he⟩ := exists_cover_projection C
  set π : SimpleClass (SphericalCover C) → SimpleClass C := fun y => (e.symm y).1 with hπ
  have hiso : ∀ y, Nonempty ((SphericalCover.forget C).obj y.out ≅ (π y).out) := fun y => by
    have h := (he (e.symm y)).1
    rwa [Equiv.apply_symm_apply] at h
  have hFP : ∀ y : SimpleClass (SphericalCover C), FPdim y.out = FPdim (π y).out := fun y => by
    let _ := IsLocallyFinite.toAbelian ℂ C
    have := preservesFiniteLimits_of_isSemisimple ℂ (SphericalCover.forget C)
    have := preservesFiniteColimits_of_isSemisimple ℂ (SphericalCover.forget C)
    obtain ⟨φ⟩ := hiso y
    rw [← FrobeniusPerron.FPdim_map_obj ℂ ℂ (SphericalCover.forget C) y.out]
    exact FrobeniusPerron.FPdim_eq_of_iso φ
  -- multiplicities in a product of two classes of the cover
  have h := isSplitSemisimple_out ℂ (C := C) inferInstance
  have hh := isSplitSemisimple_out ℂ (C := SphericalCover C) inferInstance
  have h0 := fun i : SimpleClass C => SimpleClass.id_out_ne_zero i
  have hmult : ∀ A B c, ∑ W, fusionCoeff ℂ A.out B.out W.out * (if π W = c then 1 else 0) =
      fusionCoeff ℂ (π A).out (π B).out c.out := by
    intro A B c
    have hfin : ∀ W : SimpleClass (SphericalCover C),
        Module.Finite ℂ (c.out ⟶ (SphericalCover.forget C).obj W.out) := fun W =>
      (h.decomp _).some.finite_hom h.orth h.scalar h0 c
    have h1 := (hh.decomp (A.out ⊗ B.out)).some.finrank_hom_map (SphericalCover.forget C) hh.orth
      hh.scalar (fun i => SimpleClass.id_out_ne_zero i) c.out
    obtain ⟨φA⟩ := hiso A
    obtain ⟨φB⟩ := hiso B
    have h2 : Module.finrank ℂ (c.out ⟶ (SphericalCover.forget C).obj (A.out ⊗ B.out)) =
        fusionCoeff ℂ (π A).out (π B).out c.out :=
      (Linear.homCongr ℂ (Iso.refl c.out) (φA ⊗ᵢ φB)).finrank_eq
    rw [← h2, h1]
    refine Finset.sum_congr rfl fun W _ => congrArg (fusionCoeff ℂ A.out B.out W.out * ·) ?_
    obtain ⟨φ⟩ := hiso W
    rw [(Linear.homCongr ℂ (Iso.refl c.out) φ).finrank_eq,
      CategoryTheory.Semisimple.finrank_hom_family h.orth h.scalar h0 c (π W)]
    simp only [eq_comm]
  have hρ' : ∀ A B, ρ (π A) * ρ (π B) =
      ∑ W, (fusionCoeff ℂ A.out B.out W.out : ℂ) • ρ (π W) := by
    intro A B
    rw [hρ, Finset.sum_congr rfl fun c _ => by rw [← hmult A B c]]
    simp only [Nat.cast_sum, Finset.sum_smul, Nat.cast_ite,
      Nat.cast_zero, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    simp
  have hπ1 : π (SimpleClass.unit ℂ (SphericalCover C)) = SimpleClass.unit ℂ C := by
    obtain ⟨φ⟩ := hiso (SimpleClass.unit ℂ (SphericalCover C))
    obtain ⟨ψ⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := SphericalCover C)
    obtain ⟨χ⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
    exact SimpleClass.eq_of_nonempty_out_iso
      ⟨φ.symm ≪≫ (SphericalCover.forget C).mapIso ψ ≪≫ χ.symm⟩
  have hπdual : ∀ y, π (SimpleClass.dual ℂ y) = SimpleClass.dual ℂ (π y) := by
    intro y
    obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual ℂ y
    obtain ⟨φ⟩ := hiso y
    obtain ⟨φ'⟩ := hiso (SimpleClass.dual ℂ y)
    let _ : ExactPairing ((SphericalCover.forget C).obj y.out)
        ((SphericalCover.forget C).obj (SimpleClass.dual ℂ y).out) :=
      Functor.Monoidal.mapExactPairing (SphericalCover.forget C) y.out _
    let _ : ExactPairing (π y).out (π (SimpleClass.dual ℂ y)).out :=
      exactPairingCongr φ.symm φ'.symm
    obtain ⟨ψ⟩ := SimpleClass.nonempty_dual_out_iso ℂ (π y) (π (SimpleClass.dual ℂ y)).out
    exact (SimpleClass.eq_of_nonempty_out_iso ⟨ψ⟩).symm
  -- two classes over each class
  have hsum2 : ∀ {M : Type} [AddCommMonoid M] (g : SimpleClass C → M),
      ∑ y, g (π y) = ∑ a, (g a + g a) := fun g => by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp [π, two_nsmul]
  have hf' : ∑ y, ρ (π y) * ρ (π (SimpleClass.dual ℂ y)) =
      ((Fintype.card m : ℂ) * (2 * f)) • 1 := by
    simp only [hπdual]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [π, Equiv.symm_apply_apply, Fintype.sum_bool, Finset.sum_add_distrib, hf]
    rw [← add_smul]
    congr 1
    ring
  obtain ⟨v, hv, hsq⟩ := exists_central_mul_sq_eq (C := SphericalCover C)
    (fun y => by
      have h := (he (e.symm y)).2
      rw [Equiv.apply_symm_apply] at h
      rw [h, hnorm, hFP])
    hρ' (by rw [hπ1, hρ1])
    (fun A hA => hirr A fun a => by
      have h := hA (e (a, true))
      simpa [π] using h)
    hf'
  refine ⟨fun c => ∑ W, v W * (if π W = c then 1 else 0), fun y w => ?_, ?_⟩
  · have hpush : ∀ g : SimpleClass C → ℕ,
        ∑ c, (∑ W, v W * (if π W = c then 1 else 0)) * g c = ∑ W, v W * g (π W) := fun g => by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp
    have hY : π (e (y, true)) = y := by simp [π]
    rw [hpush fun c => fusionCoeff ℂ c.out y.out w.out,
      hpush fun c => fusionCoeff ℂ y.out c.out w.out, ← hY]
    simp only [← hmult, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun U _ => by rw [← Finset.sum_mul, ← Finset.sum_mul, hv]
  · have hD : ∑ y : SimpleClass (SphericalCover C), (FPdim y.out : ℂ) ^ 2 =
        2 * ∑ a : SimpleClass C, (FPdim a.out : ℂ) ^ 2 := by
      rw [Finset.sum_congr rfl fun y _ => by rw [hFP y],
        hsum2 fun a => (FPdim a.out : ℂ) ^ 2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => (two_mul _).symm
    have hsum : ∑ x : SimpleClass C,
        ((∑ W, v W * (if π W = x then 1 else 0) : ℕ) : ℂ) * (FPdim x.out : ℂ) =
        ∑ W, (v W : ℂ) * (FPdim W.out : ℂ) := by
      simp only [hFP, mul_ite, mul_one, mul_zero, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
        Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp
    rw [hD] at hsq
    simp only [hsum]
    linear_combination hsq / 4

end FarTopology.Subfactor
