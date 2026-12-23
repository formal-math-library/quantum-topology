/-
The tensor automorphisms of the identity functor and the characters of a universal grading group.
-/
import Canon.Lemmas.TensorCat.UniversalGrading.Factorization
import Canon.Lemmas.TensorCat.UniversalGrading.MonodromyScalar
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Tensor automorphisms of the identity functor

A monoidal natural automorphism of the identity functor of a fusion category over an
algebraically closed field is a scalar on each simple object, and these scalars are multiplicative
along the constituents of tensor products. So they are the values of a character of the
universal grading group (Etingof–Gelaki–Nikshych–Ostrik, Proposition 4.14.3).

* `TensorCat.Grading.characterScalar`: the endomorphism that is `χ u` on the objects of degree
  `u`;
* `TensorCat.Grading.exists_autIdentity_of_character`: it is a monoidal natural automorphism;
* `TensorCat.exists_mulEquiv_autIdentity_characters`: Proposition 4.14.3.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w w' v u

namespace TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

namespace Grading

variable {G : Type w'} [Group G] (γ : Grading G C) (χ : G →* kˣ)

/-- The endomorphism of `X` that is the scalar `χ u` on the summands of degree `u`. -/
noncomputable def characterScalar (X : C) : X ⟶ X :=
  let h := γ.exists_decomposition X
  let d := h.choose_spec.choose
  let b := h.choose_spec.choose_spec.choose_spec.choose
  let e := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.some
  ∑ i, ((χ (d i) : kˣ) : k) • (e.hom ≫ b.π i ≫ b.ι i ≫ e.inv)

/-- On the morphisms out of an object of degree `u` the endomorphism is the scalar `χ u`. -/
theorem comp_characterScalar {u : G} {X Y : C} (hY : γ.component u Y) (f : Y ⟶ X) :
    f ≫ γ.characterScalar χ X = ((χ u : kˣ) : k) • f := by
  let h := γ.exists_decomposition X
  let b := h.choose_spec.choose_spec.choose_spec.choose
  let e := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.some
  obtain ⟨hd, ⟨hb⟩, -⟩ := h.choose_spec.choose_spec.choose_spec.choose_spec
  change f ≫ (∑ i, _ • (e.hom ≫ b.π i ≫ b.ι i ≫ e.inv)) = _
  rw [Preadditive.comp_sum]
  calc ∑ i, f ≫ (((χ (h.choose_spec.choose i) : kˣ) : k) • (e.hom ≫ b.π i ≫ b.ι i ≫ e.inv))
      = ∑ i, ((χ u : kˣ) : k) • (f ≫ e.hom ≫ b.π i ≫ b.ι i ≫ e.inv) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Linear.comp_smul]
        by_cases hi : u = h.choose_spec.choose i
        · rw [hi]
        · have h0 : f ≫ e.hom ≫ b.π i = 0 := γ.eq_zero_of_ne hi hY (hd i) _
          rw [reassoc_of% h0, zero_comp, smul_zero, smul_zero]
    _ = ((χ u : kˣ) : k) • f := by
        have := IsBilimit.total hb
        rw [← Finset.smul_sum, ← Preadditive.comp_sum, ← Preadditive.comp_sum]
        simp only [← Category.assoc (b.π _), ← Preadditive.sum_comp]
        rw [this]
        erw [Category.id_comp, e.hom_inv_id, Category.comp_id]

/-- Two morphisms out of an object are equal when they agree on homogeneous objects. -/
theorem hom_ext_component {X Z : C} {f g : X ⟶ Z}
    (h : ∀ (u : G) (Y : C), γ.component u Y → ∀ i : Y ⟶ X, i ≫ f = i ≫ g) : f = g := by
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  rw [← cancel_epi e.inv, ← Category.id_comp (e.inv ≫ f), ← Category.id_comp (e.inv ≫ g),
    ← IsBilimit.total hb, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Category.assoc]
  exact congrArg (b.π i ≫ ·) (by simpa using h _ _ (hY i) (b.ι i ≫ e.inv))

/-- The endomorphism is natural. -/
theorem characterScalar_naturality {X Y : C} (f : X ⟶ Y) :
    γ.characterScalar χ X ≫ f = f ≫ γ.characterScalar χ Y :=
  γ.hom_ext_component fun u Z hZ i => by
    rw [reassoc_of% γ.comp_characterScalar χ hZ i, Linear.smul_comp,
      ← Category.assoc, γ.comp_characterScalar χ hZ]

/-- On an object of degree `u` the endomorphism is `χ u`. -/
theorem characterScalar_of_mem {u : G} {X : C} (hX : γ.component u X) :
    γ.characterScalar χ X = ((χ u : kˣ) : k) • 𝟙 X := by
  simpa using γ.comp_characterScalar χ hX (𝟙 X)

/-- The endomorphism of a tensor product is the tensor product of the endomorphisms. -/
theorem characterScalar_tensor [MonoidalPreadditive C] [MonoidalLinear k C] (X Y : C) :
    γ.characterScalar χ (X ⊗ Y) = γ.characterScalar χ X ⊗ₘ γ.characterScalar χ Y := by
  have key : ∀ (u : G) (A : C), γ.component u A → ∀ B : C,
      γ.characterScalar χ (A ⊗ B) = γ.characterScalar χ A ⊗ₘ γ.characterScalar χ B := by
    intro u A hA B
    obtain ⟨n, d, Z, b, hZ, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition B
    have hid : 𝟙 (A ⊗ B) = ∑ j, A ◁ (e.hom ≫ b.π j) ≫ A ◁ (b.ι j ≫ e.inv) := by
      simp only [← whiskerLeft_comp, Category.assoc, ← whiskerLeft_sum, ← Preadditive.comp_sum]
      simp only [← Category.assoc (b.π _), ← Preadditive.sum_comp, IsBilimit.total hb]
      simp
    rw [← Category.id_comp (γ.characterScalar χ (A ⊗ B)),
      ← Category.id_comp (γ.characterScalar χ A ⊗ₘ γ.characterScalar χ B), hid,
      Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Category.assoc, Category.assoc, γ.comp_characterScalar χ (γ.tensor_mem hA (hZ j)),
      γ.characterScalar_of_mem χ hA, MonoidalCategory.tensorHom_def,
      MonoidalLinear.smul_whiskerRight,
      id_whiskerRight, Linear.smul_comp, Category.id_comp]
    simp only [Linear.comp_smul]
    rw [← whiskerLeft_comp A (b.ι j ≫ e.inv), γ.comp_characterScalar χ (hZ j),
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, smul_smul, map_mul, Units.val_mul]
  obtain ⟨n, d, Z, b, hZ, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  have hid : 𝟙 (X ⊗ Y) = ∑ j, (e.hom ≫ b.π j) ▷ Y ≫ (b.ι j ≫ e.inv) ▷ Y := by
    simp only [← comp_whiskerRight, Category.assoc, ← sum_whiskerRight, ← Preadditive.comp_sum]
    simp only [← Category.assoc (b.π _), ← Preadditive.sum_comp, IsBilimit.total hb]
    simp
  rw [← Category.id_comp (γ.characterScalar χ (X ⊗ Y)),
    ← Category.id_comp (γ.characterScalar χ X ⊗ₘ γ.characterScalar χ Y), hid,
    Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Category.assoc, Category.assoc, ← characterScalar_naturality, key _ _ (hZ j)]
  congr 1
  rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
    Category.id_comp, characterScalar_naturality]

/-- A character of the grading group gives a monoidal natural automorphism of the identity
functor. -/
theorem exists_autIdentity_of_character [MonoidalPreadditive C] [MonoidalLinear k C] :
    ∃ ψ : Aut (LaxMonoidalFunctor.of (𝟭 C)), ∀ (u : G) (X : C), γ.component u X →
      ψ.hom.hom.app X = ((χ u : kˣ) : k) • 𝟙 X := by
  have hinv : ∀ (χ χ' : G →* kˣ), χ * χ' = 1 → ∀ X : C,
      γ.characterScalar χ X ≫ γ.characterScalar χ' X = 𝟙 X := fun χ χ' hχ X =>
    γ.hom_ext_component fun u Y hY i => by
      have h1 : ((χ u : kˣ) : k) * ((χ' u : kˣ) : k) = 1 :=
        congrArg Units.val (DFunLike.congr_fun hχ u)
      rw [reassoc_of% γ.comp_characterScalar χ hY i, Linear.smul_comp,
        γ.comp_characterScalar χ' hY, smul_smul, h1, one_smul, Category.comp_id]
  refine ⟨LaxMonoidalFunctor.isoOfComponents
    (fun X => ⟨γ.characterScalar χ X, γ.characterScalar χ⁻¹ X,
      hinv χ χ⁻¹ (mul_inv_cancel χ) X, hinv χ⁻¹ χ (inv_mul_cancel χ) X⟩)
    (fun f => (γ.characterScalar_naturality χ f).symm) ?_ (fun X Y => ?_),
    fun u X hX => γ.characterScalar_of_mem χ hX⟩
  · simp only [γ.characterScalar_of_mem χ γ.unit_mem, map_one, Units.val_one, one_smul]
    exact Category.comp_id _
  · simp only [γ.characterScalar_tensor χ X Y]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

end Grading

variable (k) [IsAlgClosed k] [IsFusion k C]

/-- **Proposition 4.14.3.** For a faithful grading whose component of degree `1` lies in the
adjoint part, the monoidal natural automorphisms of the identity functor are the characters of
the grading group: each is the scalar `χ u` on the objects of degree `u`, for one character
`χ`. -/
theorem exists_mulEquiv_autIdentity_characters {U : Type w'} [Group U] (γ : Grading U C)
    (hγ : γ.IsFaithful) (hγ1 : γ.component 1 ≤ adjointPart k C) :
    ∃ e : Aut (LaxMonoidalFunctor.of (𝟭 C)) ≃* (U →* kˣ),
      ∀ (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))) (u : U) (X : C), γ.component u X →
        ψ.hom.hom.app X = ((e ψ u : kˣ) : k) • 𝟙 X := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨d, hmul, hd, hfaith⟩ := γ.exists_simpleClassDegree k
  have hker : ∀ a, d a = 1 → a ∈ adjointClasses k C := fun a ha =>
    (ofSimpleClasses_out_iff k _ a).1 (hγ1 _ (by
      rw [hd]; exact (ofSimpleClasses_out_iff k _ a).2 ha))
  have hex : ∀ ψ : Aut (LaxMonoidalFunctor.of (𝟭 C)), ∃ χ : U →* kˣ, ∀ (u : U) (X : C),
      γ.component u X → ψ.hom.hom.app X = ((χ u : kˣ) : k) • 𝟙 X := by
    intro ψ
    let T : ∀ X : C, X ⟶ X := fun X => ψ.hom.hom.app X
    let T' : ∀ X : C, X ⟶ X := fun X => ψ.inv.hom.app X
    have hTT' : ∀ X, T X ≫ T' X = 𝟙 X := fun X =>
      congrArg (fun t => t.hom.app X) ψ.hom_inv_id
    have hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ T Y = T X ≫ f := fun f => ψ.hom.hom.naturality f
    have htens : ∀ X Y : C, T (X ⊗ Y) = T X ⊗ₘ T Y := fun X Y =>
      (Category.id_comp _).symm.trans ((ψ.hom.isMonoidal.tensor X Y).trans (Category.comp_id _))
    have hsc : ∀ a : SimpleClass C, ∃ c : kˣ, T a.out = (c : k) • 𝟙 a.out := by
      intro a
      obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance (T a.out)
      refine ⟨Units.mk0 c fun h0 => id_nonzero a.out ?_, hc⟩
      rw [← hTT' a.out, hc, h0, zero_smul, zero_comp]
    choose c hc using hsc
    have hcmul : ∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 →
        c z = c x * c y := by
      intro x y z h
      obtain ⟨f, hf⟩ := (exists_hom_ne_zero_iff k z _).2 h
      have hn := hnat f
      rw [htens, hc, hc, hc, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
        MonoidalLinear.whiskerLeft_smul, id_whiskerRight, whiskerLeft_id] at hn
      simp only [Linear.smul_comp, Linear.comp_smul, Category.comp_id, Category.id_comp,
        smul_smul] at hn
      refine Units.ext ?_
      by_contra hne
      refine hf ((smul_eq_zero.1 (show ((c z : k) - ((c x : k) * (c y : k))) • f = 0 by
        rw [sub_smul, mul_comm, hn, sub_self])).resolve_left (sub_ne_zero.2 ?_))
      simpa using hne
    obtain ⟨π, hπ, -⟩ := exists_unique_monoidHom_of_degree k d (hfaith.1 hγ) hmul hker c hcmul
    refine ⟨π, fun u X hX => ?_⟩
    obtain ⟨D⟩ := nonempty_decomposition_out k X
    change T X = _
    rw [← Category.id_comp (T X), ← D.total, Preadditive.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : d (D.idx i) = u := by
      rw [hd] at hX
      exact hX _ ⟨D.ι i, fun h0 => by
        apply SimpleClass.id_out_ne_zero (D.idx i)
        rw [← D.ι_π i, h0, zero_comp]⟩
    rw [Category.assoc, hnat, hc, ← hπ, hi, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul]
  choose χ hχ using hex
  -- a character is determined by the scalars, as no component is zero
  have huniq : ∀ χ₁ χ₂ : U →* kˣ,
      (∀ (u : U) (X : C), γ.component u X →
        ((χ₁ u : kˣ) : k) • 𝟙 X = ((χ₂ u : kˣ) : k) • 𝟙 X) → χ₁ = χ₂ := fun χ₁ χ₂ h =>
    MonoidHom.ext fun u => by
      obtain ⟨X, hX, hX0⟩ := hγ u
      exact Units.ext (smul_id_inj (fun h0 => hX0 ((IsZero.iff_id_eq_zero _).2 h0)) (h u X hX))
  let φ : Aut (LaxMonoidalFunctor.of (𝟭 C)) →* (U →* kˣ) :=
    MonoidHom.mk' χ fun ψ ψ' => huniq _ _ fun u X hX => by
      refine ((hχ (ψ * ψ') u X hX).symm.trans
        (show (ψ'.hom.hom.app X : X ⟶ X) ≫ (ψ.hom.hom.app X : X ⟶ X) = _ from ?_))
      refine (congrArg₂ (CategoryStruct.comp (X := X) (Y := X) (Z := X))
        (hχ ψ' u X hX) (hχ ψ u X hX)).trans ?_
      rw [Linear.smul_comp, Category.id_comp, smul_smul, MonoidHom.mul_apply, Units.val_mul,
        mul_comm]
  refine ⟨MulEquiv.ofBijective φ ⟨fun ψ ψ' h => Iso.ext (LaxMonoidalFunctor.hom_ext
    (NatTrans.ext (funext fun X => γ.hom_ext_component fun u Y hY i => ?_))),
    fun χ' => ?_⟩, fun ψ u X hX => hχ ψ u X hX⟩
  · have h' : χ ψ = χ ψ' := h
    have hY' : ψ.hom.hom.app Y = ψ'.hom.hom.app Y := by rw [hχ ψ u Y hY, hχ ψ' u Y hY, h']
    exact (ψ.hom.hom.naturality i).trans ((congrArg (· ≫ i) hY').trans
      (ψ'.hom.hom.naturality i).symm)
  · obtain ⟨ψ, hψ⟩ := γ.exists_autIdentity_of_character χ'
    exact ⟨ψ, huniq _ _ fun u X hX => (hχ ψ u X hX).symm.trans (hψ u X hX)⟩

end TensorCat
