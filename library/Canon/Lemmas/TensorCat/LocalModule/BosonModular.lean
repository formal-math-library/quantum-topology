import Canon.BraidRep.Basic
import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.BraidRep.ShiftCentral
import Canon.Lemmas.DefectTQFT.Walls.LocalModular
import Canon.Lemmas.TensorCat.LocalModule.CyclicBoson
import Canon.Lemmas.TensorCat.LocalModule.FreeRibbon
import Canon.TensorCat.LinearRibbonCat
import Canon.TensorCat.ModularTensorCategory

/-!
# Condensing a boson of finite order in a modular tensor category

Let `C` be a modular tensor category over an algebraically closed field of characteristic zero and
`b` a boson of order `n`: `b^{⊗n} ≅ 𝟙`, and the braiding of `b` with itself and the twist of `b` are
identities.  When tensoring with `b^{⊗i}`, `0 < i < n`, fixes no simple object, the local modules
over `𝟙 ⊕ b ⊕ ⋯ ⊕ b^{⊗(n-1)}` are a modular tensor category whose simple objects are the orbits of
`b` on the simple objects of `C` that centralize `b`, with the twists, the dimensions and the
S-matrix of `C` (`TensorCat.exists_modular_of_boson`).
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidRep

namespace TensorCat

/-- A modular category is a modular tensor category, and conversely: over a field a square matrix is
invertible exactly when its bilinear form is non-degenerate. -/
theorem isModularTensorCategory_iff (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} : IsModularTensorCategory k θ ↔ IsModular k θ := by
  classical
  refine and_congr_right fun _ => ⟨fun ⟨_, h⟩ => ⟨inferInstance, ?_⟩, fun ⟨_, h⟩ =>
    ⟨Fintype.ofFinite _, ?_⟩⟩
  · exact Matrix.nondegenerate_iff_det_ne_zero.2 ((Matrix.isUnit_iff_isUnit_det _).1 h).ne_zero
  · let _ := Fintype.ofFinite (SimpleClass C)
    exact (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.nondegenerate_iff_det_ne_zero.1 h).isUnit

/-- **Condensing a boson of finite order that acts freely.**  Let `C` be a modular tensor category
with twist `θ` over an algebraically closed field of characteristic zero, `b` an object with
`b^{⊗n} ≅ 𝟙` whose braiding with itself and whose twist are identities, and suppose that no simple
object `a` is isomorphic to `b^{⊗i} ⊗ a` for `0 < i < n`.  Then there are a modular tensor category
`D` and a surjection `Φ` from the simple objects of `C` with trivial double braiding with `b` to
those of `D` whose fibres are the orbits of `b`, and `Φ` preserves the twists, the dimensions and
the entries of the S-matrix. -/
theorem exists_modular_of_boson {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModularTensorCategory k θ) (b : C) (n : ℕ) (hn : 0 < n)
    (hb : Nonempty (tensorPow b n ≅ 𝟙_ C)) (hβ : (β_ b b).hom = 𝟙 (b ⊗ b))
    (hθ : θ.hom.app b = 𝟙 b)
    (hfree : ∀ a : SimpleClass C, ∀ i, 0 < i → i < n →
      IsEmpty (tensorPow b i ⊗ a.out ≅ a.out)) :
    ∃ (D : LinearRibbonCat.{max u v, v} k)
      (Φ : {a : SimpleClass C // (β_ a.out b).hom ≫ (β_ b a.out).hom = 𝟙 (a.out ⊗ b)} →
        SimpleClass D.Obj),
      IsModularTensorCategory k D.twist ∧ Function.Surjective Φ ∧
      (∀ a c, Φ a = Φ c ↔ ∃ i, i < n ∧ Nonempty (tensorPow b i ⊗ a.1.out ≅ c.1.out)) ∧
      (∀ a, twistScalar k D.twist (Φ a).out = twistScalar k θ a.1.out) ∧
      (∀ a, ribbonScalarDim k D.twist (Φ a).out = ribbonScalarDim k θ a.1.out) ∧
      ∀ a c, sMatrix k D.twist (Φ a) (Φ c) = sMatrix k θ a.1 c.1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨φ⟩ := hb
  have hF : IsFusion k C := hC.1.1
  have := IsMultitensor.hasCoequalizers k C
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft k
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight k
  have : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have hCm : IsModular k θ := (isModularTensorCategory_iff k).1 hC
  have hM : HasTrivialMugerCenter C := DefectTQFT.Walls.hasTrivialMugerCenter_of_isModular hCm
  have hθr : IsRibbon θ := hC.1.2
  have hbb : Centralize b b := by
    unfold Centralize
    rw [hβ, Category.comp_id]
  have hbi : IsInvertible b := CyclicAlgebra.isInvertible_of_iso φ
  have hfree' : ∀ (S : C) [Simple S], ∀ i, 0 < i → i < m + 1 →
      IsEmpty (S ≅ S ⊗ tensorPow b i) := by
    intro S _ i h0 hi
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso S
    exact ⟨fun f => (hfree (SimpleClass.mk S) i h0 hi).false
      (whiskerLeftIso _ e ≪≫ β_ _ _ ≪≫ f.symm ≪≫ e.symm)⟩
  -- the condensable algebra `A = 𝟙 ⊕ b ⊕ ⋯ ⊕ b^{⊗m}`
  have hφ : φ.hom ▷ b ≫ (λ_ b).hom =
      (FrobeniusSchur.tensorPowShift b (m + 1)).hom ≫ b ◁ φ.hom ≫ (ρ_ b).hom :=
    whiskerRight_comp_leftUnitor_hom_of_braiding_eq_id b hβ (m + 1) φ.hom
  let _ : MonObj (CyclicAlgebra.obj b m) := CyclicAlgebra.monObj b m φ.hom hφ
  have hA : IsCondensable k (CyclicAlgebra.obj b m) :=
    have hs : Simple (𝟙_ C) := IsFusion.simple_unit k C
    CyclicAlgebra.isCondensable k φ hβ (Nat.cast_ne_zero.2 m.succ_ne_zero) (hfree' (𝟙_ C)) hφ
  have hcomm : IsCommMonObj (CyclicAlgebra.obj b m) := hA.1
  have hθA : θ.hom.app (CyclicAlgebra.obj b m) = 𝟙 _ :=
    CyclicAlgebra.twist_app_obj hθr.1 hθ hbb m
  -- the modular category of local modules
  have hL : IsFusion k (LocalMod (CyclicAlgebra.obj b m)) :=
    LocalMod.isFusion_of_isNondegenerate k hM hA
  have := IsLocallyFinite.hasKernels k (LocalMod (CyclicAlgebra.obj b m))
  obtain ⟨hR⟩ := IsMultitensor.rigid (k := k) (C := LocalMod (CyclicAlgebra.obj b m))
  let _ : RightRigidCategory (LocalMod (CyclicAlgebra.obj b m)) := hR.toRightRigidCategory
  -- the free modules on the simple objects that centralize `b`
  have hcen : ∀ a : {a : SimpleClass C //
      (β_ a.out b).hom ≫ (β_ b a.out).hom = 𝟙 (a.out ⊗ b)},
      Centralize a.1.out (CyclicAlgebra.obj b m) := fun a => CyclicAlgebra.centralize_obj a.2 m
  let F := fun a => LocalMod.free (CyclicAlgebra.obj b m) a.1.out (hcen a)
  have hF : ∀ a, Simple (F a) := fun a =>
    CyclicAlgebra.simple_free k hbi (hcen a) (hfree' a.1.out)
  have e : ∀ a, (SimpleClass.mk (F a)).out ≅ F a := fun a =>
    (SimpleClass.nonempty_out_mk_iso (F a)).some
  let r : CyclicAlgebra.obj b m ⟶ 𝟙_ C := CyclicAlgebra.proj b m 0
  have hr : MonObj.one ≫ r = 𝟙 (𝟙_ C) := CyclicAlgebra.incl_proj_self b m 0
  refine ⟨{ Obj := LocalMod (CyclicAlgebra.obj b m)
            twist := LocalMod.twistIso hθr.1 hθA
            isRibbon := LocalMod.isRibbon_twistIso hA hθr hθA },
    fun a => SimpleClass.mk (F a),
    (isModularTensorCategory_iff k).2 (DefectTQFT.Walls.isModular_twistIso hCm hA hθA),
    fun q => ?_, fun a c => ?_, fun a => ?_, fun a => ?_, fun a c => ?_⟩
  · obtain ⟨N, hN, rfl⟩ : ∃ (N : LocalMod (CyclicAlgebra.obj b m)) (_ : Simple N),
        SimpleClass.mk N = q := ⟨q.out, inferInstance, q.mk_out⟩
    obtain ⟨a, g, ha, hg⟩ := exists_simpleClass_hom_ne_zero k
      (fun h0 => id_nonzero N (LocalMod.hom_ext h0))
      (CyclicAlgebra.centralize_localMod b m φ hφ N)
    exact ⟨⟨a, ha⟩, (SimpleClass.mk_eq_mk_iff _ _).2
      (LocalMod.nonempty_free_iso (hcen ⟨a, ha⟩) N hg)⟩
  · refine (SimpleClass.mk_eq_mk_iff _ _).trans ((CyclicAlgebra.nonempty_free_iso_free_iff k hbi
      (hcen a) (hcen c)).trans (exists_congr fun i => and_congr_right fun _ => ?_))
    exact ⟨fun ⟨f⟩ => ⟨β_ _ _ ≪≫ f.symm⟩, fun ⟨f⟩ => ⟨f.symm ≪≫ β_ _ _⟩⟩
  · exact (twistScalar_eq_of_iso k _ (e a)).trans
      (LocalMod.twistScalar_free k r hr hθr.1 hθA (hcen a))
  · exact (ribbonScalarDim_eq_of_iso k _ (e a)).trans
      (LocalMod.ribbonScalarDim_free k r hr hθr.1 hθA (hcen a))
  · exact (congrArg (endScalar k) (sPairing_congr _ (e a) (e c))).trans
      (LocalMod.endScalar_sPairing_free k r hr hθr.1 hθA (hcen a) (hcen c))

end TensorCat
