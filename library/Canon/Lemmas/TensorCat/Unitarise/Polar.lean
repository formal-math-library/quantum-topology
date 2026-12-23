/-
Polar decomposition of monoidal equivalences of semisimple C*-tensor categories.
-/
import Canon.Lemmas.TensorCat.Unitarise.CocycleCalculus
import Canon.Lemmas.TensorCat.Unitarise.Daggerise
import Canon.Lemmas.TensorCat.Unitarise.Twist
import Canon.Lemmas.TensorCat.UnitaryIso
import Canon.TensorCat.UnitaryEquivalence

/-!
# Polar decomposition of monoidal equivalences

Let `C` and `D` be semisimple C*-categories with monoidal structures whose tensor product
commutes with the daggers and whose coherence isomorphisms are unitary.  There may be infinitely
many simple objects and the unit need not be simple.  Then a linear monoidal equivalence
`F : C ⥤ D` is monoidally isomorphic to a unitary monoidal equivalence followed by the
auto-equivalence `(𝟭 D, p)` of a positive twist `p`
(`TensorCat.exists_iso_unitary_comp_twist`).

For a monoidal dagger equivalence `G` the endomorphisms `μ ≫ μ†` of the objects `G X ⊗ G Y`
extend to a natural family `t` on all pairs of objects of `D`, which satisfies the 2-cocycle
identity.  Its square root `p` is again one, and `G` followed by `(𝟭 D, p⁻¹)` has unitary
structure isomorphisms.
-/

universe v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory Functor.LaxMonoidal Functor.OplaxMonoidal

section Instances

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [MonoidalCategory E] (p : TensorTwist E)

/-- The twisted identity functor is additive. -/
instance : p.functor.Additive where

/-- The twisted identity functor is linear. -/
instance [Linear ℂ E] : p.functor.Linear ℂ where

end Instances

section Roots

/-- The square root of a positive real number, as an everywhere positive function of a complex
number through the logarithm of its real part. -/
private noncomputable def rt (z : ℂ) : ℂ := (Real.exp (Real.log z.re / 2) : ℂ)

/-- The fourth root of a positive real number, as an everywhere positive function. -/
private noncomputable def rt₄ (z : ℂ) : ℂ := (Real.exp (Real.log z.re / 4) : ℂ)

/-- The square root is multiplicative on the positive real numbers. -/
private theorem rt_mul : ∀ x ∈ ((↑) : ℝ → ℂ) '' Set.Ioi 0,
    ∀ y ∈ ((↑) : ℝ → ℂ) '' Set.Ioi 0, rt (x * y) = rt x * rt y := by
  rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩
  have hr' : (0 : ℝ) < r := hr
  have hs' : (0 : ℝ) < s := hs
  simp only [rt, ← Complex.ofReal_mul, Complex.ofReal_re, Real.log_mul hr'.ne' hs'.ne']
  rw [add_div, Real.exp_add]

/-- The square of the square root. -/
private theorem rt_mul_rt : ∀ x ∈ ((↑) : ℝ → ℂ) '' Set.Ioi 0, rt x * rt x = x := by
  rintro _ ⟨r, hr, rfl⟩
  simp only [rt, ← Complex.ofReal_mul, Complex.ofReal_re, ← Real.exp_add, add_halves]
  rw [Real.exp_log hr]

/-- The square of the fourth root is the square root. -/
private theorem rt₄_mul_rt₄ (z : ℂ) : rt₄ z * rt₄ z = rt z := by
  simp only [rt, rt₄, ← Complex.ofReal_mul, ← Real.exp_add]
  ring_nf

variable {A : Type*} [Ring A] [Algebra ℂ A] {a : A} {S : Set ℂ}

/-- The functional calculus turns a pointwise product of functions into a product. -/
theorem HasEigenvalues.fcalc_mul_self (h : HasEigenvalues a S) {φ ψ χ : ℂ → ℂ}
    (hχ : ∀ x ∈ S, φ x * ψ x = χ x) : fcalc φ a * fcalc ψ a = fcalc χ a := by
  obtain ⟨n, E, ev, hE, hev⟩ := h
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℂ, ∀ i, p.eval (ev i) = φ (ev i) :=
    ⟨Lagrange.interpolate (Finset.univ.image ev) id φ, fun i =>
      Lagrange.eval_interpolate_at_node (v := id) φ (Set.injOn_id _)
        (Finset.mem_image_of_mem ev (Finset.mem_univ i))⟩
  obtain ⟨q, hq⟩ : ∃ q : Polynomial ℂ, ∀ i, q.eval (ev i) = ψ (ev i) :=
    ⟨Lagrange.interpolate (Finset.univ.image ev) id ψ, fun i =>
      Lagrange.eval_interpolate_at_node (v := id) ψ (Set.injOn_id _)
        (Finset.mem_image_of_mem ev (Finset.mem_univ i))⟩
  rw [hE.fcalc_eq_aeval hp, hE.fcalc_eq_aeval hq, ← map_mul,
    hE.fcalc_eq_aeval (φ := χ) (p := p * q)
      (fun i => by rw [Polynomial.eval_mul, hp, hq, hχ _ (hev i)])]

end Roots

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [DaggerCategory D] [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D]

omit [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] in
/-- For an isomorphism `m` the endomorphism `m ≫ m†` is diagonalisable with positive
eigenvalues. -/
theorem hasEigenvalues_comp_dagger {A B : D} (m : A ⟶ B) [IsIso m] :
    HasEigenvalues (A := End A) (m ≫ dagger m) (((↑) : ℝ → ℂ) '' Set.Ioi 0) := by
  have : IsIso (dagger m) :=
    ⟨⟨dagger (inv m), by rw [← dagger_comp, IsIso.inv_hom_id, dagger_id],
      by rw [← dagger_comp, IsIso.hom_inv_id, dagger_id]⟩⟩
  refine hasEigenvalues_of_isIso_of_forall_simple _ (by rw [dagger_comp, dagger_dagger])
    fun S _ w => ?_
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (daggerInner_self_nonneg (w ≫ m))
  refine ⟨(daggerInner (w ≫ m) (w ≫ m)).re, hre, ?_⟩
  have h : daggerInner (w ≫ m) (w ≫ m) = ((daggerInner (w ≫ m) (w ≫ m)).re : ℂ) :=
    Complex.ext rfl (by simpa using him.symm)
  rw [← h, ← comp_dagger_eq_daggerInner_smul, dagger_comp]
  simp only [Category.assoc]

variable (G : C ⥤ D) [G.Monoidal] [G.EssSurj]

/-- The extension to all pairs of objects of the endomorphisms `μ ≫ μ†` of `G X ⊗ G Y`, through
chosen preimages of the objects. -/
noncomputable def polarSquare (d d' : D) : d ⊗ d' ⟶ d ⊗ d' :=
  ((G.objObjPreimageIso d).inv ⊗ₘ (G.objObjPreimageIso d').inv) ≫
    (μ G (G.objPreimage d) (G.objPreimage d') ≫
      dagger (μ G (G.objPreimage d) (G.objPreimage d'))) ≫
    ((G.objObjPreimageIso d).hom ⊗ₘ (G.objObjPreimageIso d').hom)

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [MonoidalPreadditive D]
  [MonoidalLinear ℂ D] in
/-- The extended endomorphisms are diagonalisable with positive eigenvalues. -/
theorem hasEigenvalues_polarSquare (d d' : D) :
    HasEigenvalues (A := End (d ⊗ d')) (polarSquare G d d') (((↑) : ℝ → ℂ) '' Set.Ioi 0) :=
  (hasEigenvalues_comp_dagger (μ G (G.objPreimage d) (G.objPreimage d'))).map
    (End.conjAlgHom (tensorIso (G.objObjPreimageIso d) (G.objObjPreimageIso d')))

variable {G} (hG : IsDaggerFunctor G)
  (hT : ∀ {W X Y Z : D} (f : W ⟶ X) (g : Y ⟶ Z), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g)
  (hTC : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g)

include hG hT hTC

omit [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D] [MonoidalPreadditive D]
  [MonoidalLinear ℂ D] [G.EssSurj] in
/-- The endomorphisms `μ ≫ μ†` are natural. -/
theorem tensorHom_comp_μ_comp_dagger {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (G.map f ⊗ₘ G.map g) ≫ μ G Y₁ Y₂ ≫ dagger (μ G Y₁ Y₂) =
      (μ G X₁ X₂ ≫ dagger (μ G X₁ X₂)) ≫ (G.map f ⊗ₘ G.map g) := by
  have h := congrArg dagger (μ_natural G (dagger f) (dagger g))
  rw [dagger_comp, dagger_comp, hT, ← hG, ← hG, ← hG, hTC, dagger_dagger, dagger_dagger] at h
  have h' : G.map (f ⊗ₘ g) ≫ dagger (μ G Y₁ Y₂) =
      dagger (μ G X₁ X₂) ≫ (G.map f ⊗ₘ G.map g) := h.symm
  rw [μ_natural_assoc, h', Category.assoc]

variable [G.Full]

omit [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D] [MonoidalPreadditive D]
  [MonoidalLinear ℂ D] in
/-- At objects in the image of `G` the extension is `μ ≫ μ†`, along any isomorphisms. -/
theorem comp_polarSquare {X Y : C} {d d' : D} (f : G.obj X ⟶ d) (g : G.obj Y ⟶ d') :
    (f ⊗ₘ g) ≫ polarSquare G d d' = (μ G X Y ≫ dagger (μ G X Y)) ≫ (f ⊗ₘ g) := by
  obtain ⟨a, ha⟩ := G.map_surjective (f ≫ (G.objObjPreimageIso d).inv)
  obtain ⟨b, hb⟩ := G.map_surjective (g ≫ (G.objObjPreimageIso d').inv)
  unfold polarSquare
  rw [tensorHom_comp_tensorHom_assoc, ← ha, ← hb,
    ← Category.assoc (G.map a ⊗ₘ G.map b), tensorHom_comp_μ_comp_dagger hG hT hTC,
    Category.assoc, tensorHom_comp_tensorHom, ha, hb]
  simp

omit [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D] [MonoidalPreadditive D]
  [MonoidalLinear ℂ D] in
/-- The extension is natural. -/
theorem tensorHom_comp_polarSquare {d₁ d₂ e₁ e₂ : D} (f : d₁ ⟶ e₁) (g : d₂ ⟶ e₂) :
    (f ⊗ₘ g) ≫ polarSquare G e₁ e₂ = polarSquare G d₁ d₂ ≫ (f ⊗ₘ g) := by
  rw [← cancel_epi ((G.objObjPreimageIso d₁).hom ⊗ₘ (G.objObjPreimageIso d₂).hom),
    tensorHom_comp_tensorHom_assoc, comp_polarSquare hG hT hTC,
    ← Category.assoc _ (polarSquare _ _ _), comp_polarSquare hG hT hTC]
  simp only [Category.assoc, tensorHom_comp_tensorHom]

omit [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D] [MonoidalPreadditive D]
  [MonoidalLinear ℂ D] in
/-- At objects in the image of `G` the extension is `μ ≫ μ†`. -/
theorem polarSquare_obj (X Y : C) :
    polarSquare G (G.obj X) (G.obj Y) = μ G X Y ≫ dagger (μ G X Y) := by
  simpa using comp_polarSquare hG hT hTC (𝟙 (G.obj X)) (𝟙 (G.obj Y))

omit [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D] [MonoidalPreadditive D]
  [MonoidalLinear ℂ D] in
/-- The extension is self-adjoint. -/
theorem dagger_polarSquare (d d' : D) : dagger (polarSquare G d d') = polarSquare G d d' := by
  let e := G.objObjPreimageIso d
  let e' := G.objObjPreimageIso d'
  have h1 := congrArg dagger (comp_polarSquare hG hT hTC e.hom e'.hom)
  rw [dagger_comp, dagger_comp, dagger_comp, dagger_dagger] at h1
  have h2 := tensorHom_comp_polarSquare hG hT hTC (dagger e.hom) (dagger e'.hom)
  rw [polarSquare_obj hG hT hTC, ← hT, ← h1] at h2
  have : IsIso (dagger (e.hom ⊗ₘ e'.hom)) :=
    (daggerIso (tensorIso e e')).isIso_hom
  exact (cancel_mono (dagger (e.hom ⊗ₘ e'.hom))).1 h2

variable (hαD : ∀ X Y Z : D, dagger (α_ X Y Z).hom = (α_ X Y Z).inv)
  (hαC : ∀ X Y Z : C, dagger (α_ X Y Z).hom = (α_ X Y Z).inv)

include hαD hαC

omit [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D] [MonoidalPreadditive D]
  [MonoidalLinear ℂ D] in
/-- The extension satisfies the 2-cocycle identity at objects in the image of `G`. -/
theorem polarSquare_cocycle_obj (X Y Z : C) :
    polarSquare G (G.obj X) (G.obj Y) ▷ G.obj Z ≫ polarSquare G (G.obj X ⊗ G.obj Y) (G.obj Z) ≫
        (α_ (G.obj X) (G.obj Y) (G.obj Z)).hom =
      (α_ (G.obj X) (G.obj Y) (G.obj Z)).hom ≫ G.obj X ◁ polarSquare G (G.obj Y) (G.obj Z) ≫
        polarSquare G (G.obj X) (G.obj Y ⊗ G.obj Z) := by
  let L := μ G X Y ▷ G.obj Z ≫ μ G (X ⊗ Y) Z
  let R := G.obj X ◁ μ G Y Z ≫ μ G X (Y ⊗ Z)
  have hW : ∀ {W X Y : D} (f : X ⟶ Y), dagger (f ▷ W) = dagger f ▷ W := fun f => by
    rw [← tensorHom_id, hT, dagger_id, tensorHom_id]
  have hW' : ∀ {W X Y : D} (f : X ⟶ Y), dagger (W ◁ f) = W ◁ dagger f := fun f => by
    rw [← id_tensorHom, hT, dagger_id, id_tensorHom]
  have h1 : L ≫ dagger L = polarSquare G (G.obj X) (G.obj Y) ▷ G.obj Z ≫
      polarSquare G (G.obj X ⊗ G.obj Y) (G.obj Z) := by
    have h2 := tensorHom_comp_polarSquare hG hT hTC (μ G X Y) (𝟙 (G.obj Z))
    have h3 := tensorHom_comp_polarSquare hG hT hTC (dagger (μ G X Y)) (𝟙 (G.obj Z))
    rw [tensorHom_id, polarSquare_obj hG hT hTC] at h2 h3
    rw [dagger_comp, hW, polarSquare_obj hG hT hTC, comp_whiskerRight]
    simp only [L, Category.assoc] at h3 ⊢
    rw [h3]
  have h1' : R ≫ dagger R = G.obj X ◁ polarSquare G (G.obj Y) (G.obj Z) ≫
      polarSquare G (G.obj X) (G.obj Y ⊗ G.obj Z) := by
    have h3 := tensorHom_comp_polarSquare hG hT hTC (𝟙 (G.obj X)) (dagger (μ G Y Z))
    rw [id_tensorHom, polarSquare_obj hG hT hTC] at h3
    rw [dagger_comp, hW', polarSquare_obj hG hT hTC, MonoidalCategory.whiskerLeft_comp]
    simp only [R, Category.assoc] at h3 ⊢
    rw [h3]
  -- the associativity of `μ`, and its adjoint
  have h4 : L ≫ G.map (α_ X Y Z).hom = (α_ (G.obj X) (G.obj Y) (G.obj Z)).hom ≫ R := by
    simp only [L, R, Category.assoc]
    exact Functor.LaxMonoidal.associativity G X Y Z
  have h5 : dagger L ≫ (α_ (G.obj X) (G.obj Y) (G.obj Z)).hom =
      G.map (α_ X Y Z).hom ≫ dagger R := by
    have h := congrArg dagger h4
    rw [dagger_comp, dagger_comp (α_ _ _ _).hom, hαD, ← hG, hαC] at h
    rw [← cancel_epi (G.map (α_ X Y Z).inv), ← Category.assoc, h, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, ← G.map_comp_assoc, Iso.inv_hom_id, G.map_id,
      Category.id_comp]
  rw [← Category.assoc, ← h1, ← h1', Category.assoc, h5, reassoc_of% h4]

omit [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D] [MonoidalPreadditive D]
  [MonoidalLinear ℂ D] in
/-- The extension satisfies the 2-cocycle identity. -/
theorem polarSquare_cocycle (a b c : D) :
    polarSquare G a b ▷ c ≫ polarSquare G (a ⊗ b) c ≫ (α_ a b c).hom =
      (α_ a b c).hom ≫ a ◁ polarSquare G b c ≫ polarSquare G a (b ⊗ c) := by
  let e := G.objObjPreimageIso a
  let f := G.objObjPreimageIso b
  let g := G.objObjPreimageIso c
  rw [← cancel_epi ((e.hom ⊗ₘ f.hom) ⊗ₘ g.hom)]
  have h := congrArg (· ≫ (e.hom ⊗ₘ f.hom ⊗ₘ g.hom))
    (polarSquare_cocycle_obj hG hT hTC hαD hαC (G.objPreimage a) (G.objPreimage b)
        (G.objPreimage c))
  simp only [Category.assoc, ← associator_naturality] at h
  have n1 : ((e.hom ⊗ₘ f.hom) ⊗ₘ g.hom) ≫ polarSquare G a b ▷ c =
      polarSquare G _ _ ▷ _ ≫ ((e.hom ⊗ₘ f.hom) ⊗ₘ g.hom) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_polarSquare hG hT hTC,
      ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  have n2 : (e.hom ⊗ₘ f.hom ⊗ₘ g.hom) ≫ a ◁ polarSquare G b c =
      _ ◁ polarSquare G _ _ ≫ (e.hom ⊗ₘ f.hom ⊗ₘ g.hom) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_polarSquare hG hT hTC,
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  rw [reassoc_of% n1, reassoc_of% (tensorHom_comp_polarSquare hG hT hTC (e.hom ⊗ₘ f.hom) g.hom),
    associator_naturality_assoc, reassoc_of% n2,
    tensorHom_comp_polarSquare hG hT hTC e.hom (f.hom ⊗ₘ g.hom)]
  exact h

omit [MonoidalPreadditive D] [MonoidalLinear ℂ D] hαD hαC in
/-- A self-adjoint square root of the extension. -/
theorem exists_eq_comp_dagger_rt (d d' : D) : ∃ r : d ⊗ d' ⟶ d ⊗ d',
    (fcalc (A := End (d ⊗ d')) rt (polarSquare G d d') : d ⊗ d' ⟶ d ⊗ d') = r ≫ dagger r := by
  refine ⟨fcalc (A := End (d ⊗ d')) rt₄ (polarSquare G d d'), ?_⟩
  rw [dagger_fcalc _ (dagger_polarSquare hG hT hTC d d') (fun _ => Complex.conj_ofReal _)]
  exact ((hasEigenvalues_polarSquare G d d').fcalc_mul_self fun x _ => rt₄_mul_rt₄ x).symm

/-- The positive twist of a monoidal dagger equivalence: the square root of `polarSquare`. -/
noncomputable def polarTwist : TensorTwist D where
  iso d d' :=
    @asIso _ _ _ _ (fcalc (A := End (d ⊗ d')) rt (polarSquare G d d') : d ⊗ d' ⟶ d ⊗ d')
      (isIso_fcalc _ (dagger_polarSquare hG hT hTC d d') fun _ => ⟨_, Real.exp_pos _, rfl⟩)
  natural f g :=
    comp_fcalc_eq_fcalc_comp (f ⊗ₘ g) (hasEigenvalues_polarSquare G _ _)
      (hasEigenvalues_polarSquare G _ _) (tensorHom_comp_polarSquare hG hT hTC f g) rt
  cocycle X Y Z :=
    fcalc_twoCocycle (polarSquare G) (fun f g => tensorHom_comp_polarSquare hG hT hTC f g)
      (hasEigenvalues_polarSquare G) (polarSquare_cocycle hG hT hTC hαD hαC) rt_mul X Y Z

/-- The tensor isomorphisms of the dagger equivalence followed by the inverse twist are
unitary. -/
theorem dagger_μ_comp_polarTwist_symm (X Y : C) :
    dagger (μ (G ⋙ (polarTwist hG hT hTC hαD hαC).symm.functor) X Y) =
      δ (G ⋙ (polarTwist hG hT hTC hαD hαC).symm.functor) X Y := by
  let p := (polarTwist hG hT hTC hαD hαC).iso (G.obj X) (G.obj Y)
  have hsq : p.hom ≫ p.hom = μ G X Y ≫ dagger (μ G X Y) := by
    have hE := hasEigenvalues_polarSquare G (G.obj X) (G.obj Y)
    rw [← polarSquare_obj hG hT hTC X Y]
    exact (hE.fcalc_mul_self rt_mul_rt).trans hE.fcalc_id
  have hsa : dagger p.hom = p.hom :=
    dagger_fcalc _ (dagger_polarSquare hG hT hTC _ _) fun _ => Complex.conj_ofReal _
  have key : μ (G ⋙ (polarTwist hG hT hTC hαD hαC).symm.functor) X Y ≫
      dagger (μ (G ⋙ (polarTwist hG hT hTC hαD hαC).symm.functor) X Y) = 𝟙 (G.obj X ⊗ G.obj Y) := by
    change (p.inv ≫ μ G X Y) ≫ dagger (p.inv ≫ μ G X Y) = _
    rw [dagger_comp, Category.assoc, ← Category.assoc (μ G X Y), ← hsq]
    calc p.inv ≫ (p.hom ≫ p.hom) ≫ dagger p.inv = dagger p.hom ≫ dagger p.inv := by
          rw [hsa, Category.assoc, Iso.inv_hom_id_assoc]
      _ = 𝟙 _ := by rw [← dagger_comp, Iso.inv_hom_id, dagger_id]
  have h := congrArg (δ (G ⋙ (polarTwist hG hT hTC hαD hαC).symm.functor) X Y ≫ ·) key
  simp only [Functor.Monoidal.δ_μ_assoc] at h
  exact h.trans (Category.comp_id _)

omit [MonoidalPreadditive D] [MonoidalLinear ℂ D] [IsLocallyFinite ℂ D] [IsSemisimple D]
  [IsCStarCat D] [G.EssSurj] [G.Full] hTC hαD hαC in
/-- A monoidal dagger functor with unitary tensor isomorphisms has a unitary unit isomorphism.
The unit object need not be simple. -/
theorem dagger_ε_of_isDaggerFunctor
    (hlD : ∀ X : D, dagger (λ_ X).hom = (λ_ X).inv)
    (hlC : ∀ X : C, dagger (λ_ X).hom = (λ_ X).inv)
    (hμ : ∀ X Y : C, dagger (μ G X Y) = δ G X Y) : dagger (ε G) = η G := by
  have h1 : ε G ▷ G.obj (𝟙_ C) =
      (λ_ (G.obj (𝟙_ C))).hom ≫ G.map (λ_ (𝟙_ C)).inv ≫ δ G (𝟙_ C) (𝟙_ C) := by
    rw [Functor.LaxMonoidal.left_unitality G (𝟙_ C)]
    simp only [Category.assoc]
    rw [← G.map_comp_assoc, Iso.hom_inv_id, G.map_id, Category.id_comp,
      Functor.Monoidal.μ_δ, Category.comp_id]
  have hW : dagger (ε G ▷ G.obj (𝟙_ C)) = dagger (ε G) ▷ G.obj (𝟙_ C) := by
    rw [← tensorHom_id, hT, dagger_id, tensorHom_id]
  have h2 : (ε G ≫ dagger (ε G)) ▷ G.obj (𝟙_ C) = 𝟙 _ := by
    have h3 : dagger (δ G (𝟙_ C) (𝟙_ C)) = μ G (𝟙_ C) (𝟙_ C) := by
      rw [← hμ, dagger_dagger]
    have h4 : dagger (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).hom := by rw [← hlC, dagger_dagger]
    rw [comp_whiskerRight, ← hW, h1, dagger_comp, dagger_comp, hlD, h3, ← hG, h4]
    simp only [Category.assoc]
    rw [Functor.Monoidal.δ_μ_assoc, ← G.map_comp_assoc, Iso.inv_hom_id, G.map_id,
      Category.id_comp, Iso.hom_inv_id]
  -- `G 𝟙` is isomorphic to the unit object
  have h5 : (ε G ≫ dagger (ε G)) ▷ 𝟙_ D = 𝟙 _ := by
    rw [← cancel_mono (𝟙_ D ◁ (Functor.Monoidal.εIso G).hom), ← whisker_exchange, h2,
      Category.comp_id, Category.id_comp]
  have key : ε G ≫ dagger (ε G) = 𝟙 (𝟙_ D) := by
    rw [whiskerRight_id] at h5
    rw [← cancel_epi (ρ_ (𝟙_ D)).hom, ← cancel_mono (ρ_ (𝟙_ D)).inv]
    simpa using h5
  calc dagger (ε G) = η G ≫ ε G ≫ dagger (ε G) := by rw [Functor.Monoidal.η_ε_assoc]
    _ = η G := by rw [key, Category.comp_id]

omit hG in
/-- **Polar decomposition.** A `ℂ`-linear monoidal equivalence between semisimple C*-tensor
categories, not assumed to respect the daggers, is monoidally isomorphic to a unitary monoidal
equivalence followed by the auto-equivalence of a positive twist. -/
theorem exists_iso_unitary_comp_twist [IsLocallyFinite ℂ C] [IsSemisimple C] [IsCStarCat C]
    (hlD : ∀ X : D, dagger (λ_ X).hom = (λ_ X).inv)
    (hlC : ∀ X : C, dagger (λ_ X).hom = (λ_ X).inv)
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ] [F.IsEquivalence] :
    ∃ (U : C ⥤ D) (_ : U.Monoidal) (p : TensorTwist D) (i : F ≅ U ⋙ p.functor),
      U.Additive ∧ U.Linear ℂ ∧ U.IsEquivalence ∧ IsUnitaryMonoidalFunctor U ∧
        (∀ X Y : D, ∃ r : X ⊗ Y ⟶ X ⊗ Y, (p.iso X Y).hom = r ≫ dagger r) ∧
          NatTrans.IsMonoidal i.hom := by
  obtain ⟨w, hw⟩ := exists_isDaggerFunctor_conjFunctor F
  let K := conjFunctor F w
  have : K.IsEquivalence := Functor.isEquivalence_of_iso (conjFunctorIso F w)
  let p := polarTwist (G := K) hw hT hTC hαD hαC
  let U := K ⋙ p.symm.functor
  have hUd : IsDaggerFunctor U := hw
  have hμ := dagger_μ_comp_polarTwist_symm (G := K) hw hT hTC hαD hαC
  have hKA : K.Additive := Functor.additive_of_iso (conjFunctorIso F w)
  have hUA : U.Additive := ⟨fun {X Y f g} => K.map_add (f := f) (g := g)⟩
  have hUL : U.Linear ℂ :=
    ⟨fun {X Y} f r => by
      change (w X).inv ≫ F.map (r • f) ≫ (w Y).hom = r • ((w X).inv ≫ F.map f ≫ (w Y).hom)
      rw [F.map_smul, Linear.smul_comp, Linear.comp_smul]⟩
  let i : F ≅ U ⋙ p.functor :=
    NatIso.ofComponents (fun X => w X) fun f => (conjFunctorIso F w).hom.naturality f
  refine ⟨U, inferInstance, p, i, hUA, hUL, inferInstance,
    ⟨hUd, hμ, dagger_ε_of_isDaggerFunctor hUd hT hlD hlC hμ⟩,
    exists_eq_comp_dagger_rt hw hT hTC, ⟨?_, ?_⟩⟩
  · have h := NatTrans.IsMonoidal.unit (τ := (conjFunctorIso F w).hom)
    refine h.trans ?_
    change ε K = p.unitAut.inv ≫ p.symm.unitAut.inv ≫ ε K
    have h' : p.symm.unitAut.inv = p.unitAut.hom := by
      rw [← cancel_epi p.symm.unitAut.hom, Iso.hom_inv_id, p.symm_unitAut_hom, Iso.inv_hom_id]
    rw [h', Iso.inv_hom_id_assoc]
  · intro X Y
    have h := NatTrans.IsMonoidal.tensor (τ := (conjFunctorIso F w).hom) X Y
    refine h.trans ?_
    change _ = _ ≫ (p.iso (K.obj X) (K.obj Y)).hom ≫ (p.iso (K.obj X) (K.obj Y)).inv ≫ μ K X Y
    rw [Iso.hom_inv_id_assoc]
    rfl

omit [IsSemisimple D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] [G.Monoidal] [G.EssSurj]
  [G.Full] hG hT hTC hαD hαC in
/-- A linear unitary monoidal functor that is an equivalence is a unitary monoidal equivalence,
since in a C*-category isomorphic objects are unitarily isomorphic. -/
theorem isUnitaryMonoidalEquivalence_of_isCStarCat (U : C ⥤ D) [U.Monoidal]
    [U.IsEquivalence] [U.Additive] [U.Linear ℂ] (hU : IsUnitaryMonoidalFunctor U) :
    IsUnitaryMonoidalEquivalence U :=
  ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩,
    hU, fun Y => ⟨U.objPreimage Y,
      exists_unitary_iso_of_isCStarPositive IsCStarCat.cstarPositive (U.objObjPreimageIso Y)⟩⟩

end TensorCat
