import Canon.Lemmas.SharedLemmas.Switch.UniversalGrading.Degree
import Canon.Lemmas.Semisimple.AdditiveExtension
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal automorphisms of the identity functor

A monoidal natural automorphism of the identity functor of a fusion category over an algebraically
closed field is a scalar on every simple object, and these scalars are multiplicative on the
fusion rules. Conversely every such family of non-zero scalars comes from an automorphism.

* `SharedLemmas.UniversalGrading.exists_scalar_of_aut`: the scalars of an automorphism;
* `SharedLemmas.UniversalGrading.exists_aut_of_scalar`: the automorphism with given scalars;
* `SharedLemmas.UniversalGrading.exists_mulEquiv_aut`: the automorphisms are the characters of the
  universal grading group.

The automorphism is extended from the simple objects to all objects by
`CategoryTheory.Semisimple.exists_natIso_of_additive`.
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory hiding fusionCoeff
open CategoryTheory.Limits Module TensorCat

universe w w₁ v u

namespace SharedLemmas.UniversalGrading

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- A natural family of endomorphisms that is the same scalar on all simple constituents of an
object is this scalar on the object. -/
theorem eq_smul_id_of_forall_out {T : ∀ X : C, X ⟶ X}
    (hT : ∀ {X Y : C} (f : X ⟶ Y), f ≫ T Y = T X ≫ f) {Z : C} {s : k}
    (h : ∀ a : SimpleClass C, (∃ f : a.out ⟶ Z, f ≠ 0) → T a.out = s • 𝟙 a.out) :
    T Z = s • 𝟙 Z := by
  obtain ⟨D⟩ := nonempty_decomposition_out k Z
  refine D.hom_ext_of_map_ι (P := 𝟭 C) fun j => ?_
  change D.ι j ≫ T Z = D.ι j ≫ (s • 𝟙 Z)
  rw [hT, h _ ⟨D.ι j, fun h0 => SimpleClass.id_out_ne_zero (D.idx j) (by
    rw [← D.ι_π j, h0, zero_comp])⟩, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Category.comp_id]

variable [IsAlgClosed k]

/-- **The scalars of an automorphism.** A monoidal natural automorphism of the identity functor is a
non-zero scalar on every simple object, and the scalars are multiplicative on the fusion rules. -/
theorem exists_scalar_of_aut (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    ∃ c : SimpleClass C → kˣ,
      (∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 → c z = c x * c y) ∧
      ∀ a : SimpleClass C, ψ.hom.hom.app a.out = ((c a : kˣ) : k) • 𝟙 a.out := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  let T : ∀ X : C, X ⟶ X := fun X => ψ.hom.hom.app X
  have hT : ∀ {X Y : C} (f : X ⟶ Y), f ≫ T Y = T X ≫ f := fun f => ψ.hom.hom.naturality f
  have htens : ∀ X Y : C, T (X ⊗ Y) = T X ⊗ₘ T Y := fun X Y =>
    (Category.id_comp _).symm.trans ((ψ.hom.isMonoidal.tensor X Y).trans (Category.comp_id _))
  have hsc : ∀ a : SimpleClass C, ∃ c : kˣ, T a.out = (c : k) • 𝟙 a.out := by
    intro a
    obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance (T a.out)
    refine ⟨Units.mk0 c fun h0 => id_nonzero a.out ?_, hc⟩
    have h1 : T a.out ≫ ψ.inv.hom.app a.out = 𝟙 a.out :=
      congrArg (fun t => t.hom.app a.out) ψ.hom_inv_id
    rw [← h1, hc, h0, zero_smul]
    exact zero_comp
  choose c hc using hsc
  refine ⟨c, fun x y z h => ?_, hc⟩
  obtain ⟨f, hf⟩ := (exists_ne_zero_iff_finrank_ne_zero k z.out _).2 h
  have h1 : f ≫ T (x.out ⊗ y.out) = ((c x : k) * (c y : k)) • f := by
    rw [htens, hc, hc, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, id_whiskerRight, whiskerLeft_id, Linear.smul_comp,
      Category.id_comp, smul_smul, Linear.comp_smul, Category.comp_id]
  rw [hT, hc, Linear.smul_comp, Category.id_comp] at h1
  exact Units.ext (smul_left_injective k hf h1)

/-- **The automorphism with given scalars.** Every family of non-zero scalars on the simple objects
that is multiplicative on the fusion rules comes from a monoidal natural automorphism of the
identity functor. -/
theorem exists_aut_of_scalar {c : SimpleClass C → kˣ}
    (hc : ∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 → c z = c x * c y) :
    ∃ ψ : Aut (LaxMonoidalFunctor.of (𝟭 C)),
      ∀ a : SimpleClass C, ψ.hom.hom.app a.out = ((c a : kˣ) : k) • 𝟙 a.out := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasKernels k C
  have hdec := nonempty_decomposition_out k (C := C)
  obtain ⟨τ, hτ⟩ := Semisimple.exists_natIso_of_additive hdec (𝟭 C) (𝟭 C)
    (fun a => ⟨((c a : kˣ) : k) • 𝟙 a.out, (((c a)⁻¹ : kˣ) : k) • 𝟙 a.out,
      by simp [smul_smul], by simp [smul_smul]⟩) fun {a b} u => by
        by_cases hab : a = b
        · subst hab
          simp
        · rw [SimpleClass.homOrthogonal_out.eq_zero hab u]
          simp
  let T : ∀ X : C, X ⟶ X := fun X => τ.hom.app X
  have hT : ∀ {X Y : C} (f : X ⟶ Y), f ≫ T Y = T X ≫ f := fun f => τ.hom.naturality f
  have hTc : ∀ a : SimpleClass C, T a.out = ((c a : kˣ) : k) • 𝟙 a.out := hτ
  have hunit : T (𝟙_ C) = 𝟙 (𝟙_ C) := by
    obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
    rw [← cancel_epi e.hom, hT, hTc, degree_unit k hc, Units.val_one, one_smul, Category.id_comp,
      Category.comp_id]
  have htens₀ : ∀ a b : SimpleClass C, T (a.out ⊗ b.out) = T a.out ⊗ₘ T b.out := by
    intro a b
    rw [hTc, hTc, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, id_whiskerRight, whiskerLeft_id, Linear.smul_comp,
      Category.id_comp, smul_smul, ← Units.val_mul]
    refine eq_smul_id_of_forall_out k hT fun z hz => ?_
    rw [hTc, hc a b z ((exists_ne_zero_iff_finrank_ne_zero k _ _).1 hz)]
  have htens₁ : ∀ (a : SimpleClass C) (Y : C), T (a.out ⊗ Y) = T a.out ⊗ₘ T Y := by
    intro a Y
    obtain ⟨D⟩ := hdec Y
    refine D.hom_ext_of_map_ι (P := tensorLeft a.out) fun j => ?_
    change a.out ◁ D.ι j ≫ T (a.out ⊗ Y) = a.out ◁ D.ι j ≫ (T a.out ⊗ₘ T Y)
    rw [hT, htens₀, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      hT (D.ι j), Category.comp_id, Category.id_comp]
  have htens : ∀ X Y : C, T (X ⊗ Y) = T X ⊗ₘ T Y := by
    intro X Y
    obtain ⟨D⟩ := hdec X
    refine D.hom_ext_of_map_ι (P := tensorRight Y) fun j => ?_
    change D.ι j ▷ Y ≫ T (X ⊗ Y) = D.ι j ▷ Y ≫ (T X ⊗ₘ T Y)
    rw [hT, htens₁, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      hT (D.ι j), Category.comp_id, Category.id_comp]
  exact ⟨LaxMonoidalFunctor.isoOfComponents (fun X => τ.app X) (fun f => τ.hom.naturality f)
    ((Category.id_comp _).trans hunit) fun X Y => (Category.id_comp _).trans
      ((htens X Y).trans (Category.comp_id _).symm), hTc⟩

/-- **Automorphisms and characters.** Let `d` be a surjective degree whose value is `1` only on
simple objects of the adjoint subcategory. The monoidal natural automorphisms of the identity
functor are the characters of the group of degrees: each acts on a simple object by the value of
its character at the degree. -/
theorem exists_mulEquiv_aut [RightRigidCategory C] [HasBinaryBiproducts C] {U : Type w₁} [Group U]
    {d : SimpleClass C → U} (hsurj : Function.Surjective d)
    (hd : ∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 → d z = d x * d y)
    (hone : ∀ a, d a = 1 → adjointSubcategory C a.out) :
    ∃ e : Aut (LaxMonoidalFunctor.of (𝟭 C)) ≃* (U →* kˣ),
      ∀ (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))) (a : SimpleClass C),
        ψ.hom.hom.app a.out = ((e ψ (d a) : kˣ) : k) • 𝟙 a.out := by
  have hex : ∀ ψ : Aut (LaxMonoidalFunctor.of (𝟭 C)), ∃ χ : U →* kˣ, ∀ a : SimpleClass C,
      ψ.hom.hom.app a.out = ((χ (d a) : kˣ) : k) • 𝟙 a.out := by
    intro ψ
    obtain ⟨c, hc, hψ⟩ := exists_scalar_of_aut k ψ
    obtain ⟨χ, hχ, -⟩ := existsUnique_monoidHom_degree k hsurj hd hone hc
    exact ⟨χ, fun a => by rw [hχ]; exact hψ a⟩
  choose χ hχ using hex
  have hinj : ∀ χ₁ χ₂ : U →* kˣ, (∀ a : SimpleClass C,
      ((χ₁ (d a) : kˣ) : k) • 𝟙 a.out = ((χ₂ (d a) : kˣ) : k) • 𝟙 a.out) → χ₁ = χ₂ := by
    intro χ₁ χ₂ h
    refine MonoidHom.ext fun u => ?_
    obtain ⟨a, rfl⟩ := hsurj u
    exact Units.ext (smul_left_injective k (id_nonzero a.out) (h a))
  let φ : Aut (LaxMonoidalFunctor.of (𝟭 C)) →* (U →* kˣ) :=
    MonoidHom.mk' χ fun ψ ψ' => hinj _ _ fun a => by
      refine (hχ (ψ * ψ') a).symm.trans
        ((congrArg₂ (CategoryStruct.comp (X := a.out) (Y := a.out) (Z := a.out))
          (hχ ψ' a) (hχ ψ a)).trans ?_)
      rw [Linear.smul_comp, Category.id_comp, smul_smul, MonoidHom.mul_apply, Units.val_mul,
        mul_comm]
  refine ⟨MulEquiv.ofBijective φ ⟨fun ψ ψ' h => Iso.ext (LaxMonoidalFunctor.hom_ext
    (Semisimple.natTrans_ext_of_additive (nonempty_decomposition_out k) (P := 𝟭 C) fun a => ?_)),
    fun χ' => ?_⟩, hχ⟩
  · have h' : χ ψ = χ ψ' := h
    rw [hχ, hχ, h']
  · obtain ⟨ψ, hψ⟩ := exists_aut_of_scalar k (c := fun a => χ' (d a))
      fun x y z h => by rw [hd x y z h, map_mul]
    exact ⟨ψ, hinj _ _ fun a => (hχ ψ a).symm.trans (hψ a)⟩

end SharedLemmas.UniversalGrading
