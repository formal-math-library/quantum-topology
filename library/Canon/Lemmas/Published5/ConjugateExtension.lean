/-
A braided crossed extension whose components of conjugate degrees differ.
-/
import Canon.Lemmas.TensorCat.GCentre.CrossingExists
import Canon.Lemmas.TensorCat.GCentre.Fusion
import Canon.Lemmas.TensorCat.GCentre.FusionAnchor
import Canon.Lemmas.TensorCat.GCentre.InductionAdjoint
import Canon.Lemmas.TensorCat.GCentre.Structure
import Canon.Lemmas.TensorCat.GFusion.RepresentativeSet
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CrossedToGraded
import Canon.Lemmas.TensorCat.Picard.ExtensionInvariants
import Canon.Lemmas.TensorCat.VecG.RepresentativeFamily
import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Components of conjugate degrees that differ as module categories

For a surjection `φ : Γ →* Q` of finite groups, the centre of the vector spaces graded by `Γ`
relative to the degrees in the kernel is a braided `Q`-crossed extension of its trivial component.
For `φ n = 1` let `c` be the object of the trivial component induced from the line of degree `n`.
Whether every non-zero object `x` of degree `g` has a non-zero map `c ⊗ x ⟶ x` depends only on the
component of degree `g` as a module category, and can be read off from products of conjugates in
`Γ`.

For the signs of three letters, permuted with the letters, this tells two transpositions apart.

* `Published5.ConjugateExtension.isFusion_of_isGFusion`: a fusion graded category of a finite group
  is a fusion category.
* `Published5.ConjugateExtension.neutralExtension`: a braided crossed fusion category with a
  faithful grading extends its trivial component.
* `Published5.ConjugateExtension.MeetsDegree`: the invariant.
* `Published5.ConjugateExtension.centreExtension`: the relative centre as an extension.
* `Published5.ConjugateExtension.exists_not_isEquivalent_componentModule`: the example.
-/

noncomputable section

namespace Published5.ConjugateExtension

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction

universe w w' v u t

section Fusion

variable {k : Type w} [Field k] {G : Type w'} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C}

/-- For a finite group a fusion graded category is a fusion category. -/
theorem isFusion_of_isGFusion (hγ : γ.IsGFusion k) : IsFusion k C := by
  have := hγ.hasFiniteBiproducts
  exact SemisimpleAbelian.isFusion_of_split_family k
    (fun p : Σ g, Fin (hγ.rank g) => hγ.simples p.1 p.2) (fun p f => hγ.end_eq_smul p.1 p.2 f)
    (fun _ _ h f => hγ.simples_hom_eq_zero h f) hγ.exists_simples_bicone
    ⟨PivotalCategoryB.rigidCategory C⟩ inferInstance inferInstance hγ.unit_end

end Fusion

section Neutral

variable {k : Type w} [Field k] {G : Type t} [Group G]
  (D : BraidedGCrossedFusion.{w, t, w, w + 1} k G)

/-- The trivial component of a braided crossed fusion category is a fusion category. -/
theorem isFusion_neutral : IsFusion k (D.crossed.grading.component 1).FullSubcategory :=
  D.crossed.grading.isFusion_component_one k

attribute [local instance] isFusion_neutral

/-- The trivial component of a braided crossed fusion category, as a finite tensor category. -/
abbrev neutral : FinTensorCat.{w, w, w + 1} k where
  carrier := (D.crossed.grading.component 1).FullSubcategory
  isFiniteAbelian := inferInstance
  tensor_bilinear :=
    @isRightExactBilinear_curriedTensor_of_rigid k _ _ _ _ _ _
      (IsMultitensor.monoidalPreadditiveB k) IsMultitensor.monoidalLinear (IsMultitensor.rigid k)
  rigid := IsMultitensor.rigid k

/-- Its braiding. -/
instance : BraidedCategory (neutral D).carrier :=
  D.crossed.trivialComponentBraided

/-- A braided crossed fusion category with a faithful grading extends its trivial component. -/
def neutralExtension (hD : D.crossed.grading.IsFaithful) :
    BraidedGCrossedExtension k G (neutral D).carrier where
  total := D
  isFaithful := hD
  emb := 𝟭 (D.crossed.grading.component 1).FullSubcategory
  monoidal := inferInstance
  isTensorFunctor :=
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  isEquivalence := inferInstance
  map_braiding _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

end Neutral

section Transport

variable {k : Type w} [Field k] {G : Type t} [Group G] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] {X : BraidedGCrossedExtension k G C.carrier}

/-- The object `c` of `C` has a non-zero map `c ⊗ x ⟶ x` to every non-zero object `x` of
degree `g`. -/
def MeetsDegree (X : BraidedGCrossedExtension k G C.carrier) (c : C.carrier) (g : G) : Prop :=
  ∀ x : X.total.carrier, X.total.crossed.grading.component g x →
    Subsingleton ((X.emb.obj c).obj ⊗ x ⟶ x) → IsZero x

/-- Components that are equivalent as module categories agree on it. -/
theorem MeetsDegree.of_componentModule {c : C.carrier} {g g' : G}
    (h : (X.gradedExtension.componentModule g').IsEquivalent
      (X.gradedExtension.componentModule g)) (hX : MeetsDegree X c g) : MeetsDegree X c g' := by
  intro y hy hs
  obtain ⟨F, -, hF⟩ := h
  let M := (X.gradedExtension.componentModule g').toBimod
  let N := (X.gradedExtension.componentModule g).toBimod
  let y' : M.carrier := ⟨y, hy⟩
  let z : (X.total.crossed.grading.component g).FullSubcategory := F.toFunctor.obj y'
  let e : c ⊙ₗ F.toFunctor.obj y' ≅ F.toFunctor.obj (c ⊙ₗ y') :=
    Functor.LeftLinear.μₗIso F.toFunctor c y'
  have hs' : Subsingleton (c ⊙ₗ y' ⟶ y') :=
    ⟨fun a b => ObjectProperty.hom_ext _ (hs.elim a.hom b.hom)⟩
  have hz := hX z.obj z.property ⟨fun a b => by
    let a' : c ⊙ₗ F.toFunctor.obj y' ⟶ F.toFunctor.obj y' := ObjectProperty.homMk a
    let b' : c ⊙ₗ F.toFunctor.obj y' ⟶ F.toFunctor.obj y' := ObjectProperty.homMk b
    obtain ⟨a₁, ha⟩ := F.toFunctor.map_surjective (e.inv ≫ a')
    obtain ⟨b₁, hb⟩ := F.toFunctor.map_surjective (e.inv ≫ b')
    have h : a' = b' := by rw [← cancel_epi e.inv, ← ha, ← hb, hs'.elim a₁ b₁]
    exact congrArg (fun f => f.hom) h⟩
  have h₀ : 𝟙 y' = 0 := F.toFunctor.map_injective (ObjectProperty.hom_ext _ (hz.eq_of_src _ _))
  exact (IsZero.iff_id_eq_zero y).2 (congrArg (fun f => f.hom) h₀)

end Transport

section Centre

variable {Γ : Type} [Group Γ]

/-- The complex vector spaces graded by a group. -/
abbrev Spaces (Γ : Type) [Group Γ] : Type 1 :=
  VecG ℂ (1 : groupCohomology.mulCocycles₃ Γ ℂˣ)

/-- The line of degree `a`. -/
abbrev line (a : Γ) : Spaces Γ :=
  VecG.single ℂ (1 : groupCohomology.mulCocycles₃ Γ ℂˣ) a

/-- A non-zero map joins basis vectors of the same degree. -/
theorem exists_deg_eq_of_ne_zero {X Y : Spaces Γ} {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ i j, X.deg i = Y.deg j := by
  by_contra! h
  exact hf (VecG.hom_ext fun i j => VecG.mat_eq_zero f (h i j))

/-- Basis vectors of the same degree are joined by a non-zero map. -/
theorem exists_ne_zero_of_deg_eq {X Y : Spaces Γ} {i : X.ι} {j : Y.ι} (h : X.deg i = Y.deg j) :
    ∃ f : X ⟶ Y, f ≠ 0 := by
  refine ⟨VecG.proj X i ≫ eqToHom (congrArg line h) ≫ VecG.incl Y j, fun h0 =>
    VecG.id_single_ne_zero (k := ℂ) (ω := (1 : groupCohomology.mulCocycles₃ Γ ℂˣ)) (X.deg i) ?_⟩
  have h1 := congrArg (fun f => VecG.incl X i ≫ f ≫ VecG.proj Y j) h0
  simp only [Category.assoc, VecG.incl_proj, Category.comp_id, comp_zero, zero_comp,
    reassoc_of% VecG.incl_proj X i] at h1
  calc 𝟙 _ = eqToHom (congrArg line h) ≫ eqToHom (congrArg line h).symm :=
        ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl)).symm
    _ = 0 := by rw [h1, zero_comp]

variable {Q : Type t} [Group Q] (φ : Γ →* Q)

/-- The grading by a quotient of the group. -/
abbrev degrees : Grading Q (Spaces Γ) :=
  VecG.gradingOfHom φ

/-- The squares of the dimensions of the simple objects of degree `1` do not add up to zero. -/
theorem sum_dim_ne_zero (n : ℕ) (I : Fin n → Spaces Γ)
    (hI : (degrees φ).IsRepresentativeSimples ℂ 1 I) :
    ∑ i, (PivotalCategoryB.dim (I i) ≫ PivotalCategoryB.dim (I i)) ≠ 0 := by
  obtain ⟨j, hj⟩ := hI.unit_mem rfl
  have h : ∑ i, (PivotalCategoryB.dim (I i) ≫ PivotalCategoryB.dim (I i)) =
      ((∑ i, Fintype.card (I i).ι ^ 2 : ℕ) : ℂ) • 𝟙 (𝟙_ (Spaces Γ)) := by
    simp [VecG.dim_eq, smul_smul, ← Finset.sum_smul, pow_two]
  rw [h]
  refine fun h0 => (smul_eq_zero.1 h0).elim (fun h1 => ?_) (VecG.id_single_ne_zero 1)
  have h2 := (Finset.sum_eq_zero_iff.1 (Nat.cast_eq_zero.1 h1)) j (Finset.mem_univ j)
  rw [hj, Fintype.card_eq_one_iff (α := (𝟙_ (Spaces Γ)).ι).2 ⟨PUnit.unit, fun _ => rfl⟩] at h2
  exact one_ne_zero h2

variable {φ} in
/-- The degrees of an object of the relative centre are closed under conjugation by elements of
degree `1`. -/
theorem exists_deg_conj (A : (degrees φ).GCentre) (i : A.1.ι) {b : Γ} (hb : φ b = 1) :
    ∃ j, A.1.deg j = b⁻¹ * A.1.deg i * b := by
  obtain ⟨⟨_, j⟩, hj⟩ := VecG.exists_deg_eq_of_iso (A.2.β (line b) fun _ => hb).symm (i, PUnit.unit)
  have hj' : b * A.1.deg j = A.1.deg i * b := hj
  exact ⟨j, by rw [mul_assoc, ← hj', inv_mul_cancel_left]⟩

variable {φ} in
/-- An object of the relative centre that is not zero has a basis vector. -/
theorem nonempty_ι {A : (degrees φ).GCentre} (hA : ¬ IsZero A) : Nonempty A.1.ι :=
  VecG.nonempty_ι_of_not_isZero (X := A.1) fun h =>
    hA ((IsZero.iff_id_eq_zero A).2 (Grading.GCentre.hom_ext (h.eq_of_src _ _)))

variable [Finite Γ]

/-- Idempotents of graded vector spaces split. -/
theorem isIdempotentComplete_spaces : IsIdempotentComplete (Spaces Γ) :=
  have : IsFusion ℂ (Spaces Γ) := VecG.isFusion
  IsFusion.isIdempotentComplete ℂ

attribute [local instance] isIdempotentComplete_spaces

variable {φ} (hφ : Function.Surjective φ)

include hφ in
/-- The graded vector spaces are fusion graded. -/
theorem isGFusion_degrees : (degrees φ).IsGFusion ℂ :=
  VecG.isGFusion_gradingOfHom φ hφ

include hφ in
/-- Their relative centre is a fusion category. -/
theorem isFusion_centre [Finite Q] : IsFusion ℂ (degrees φ).GCentre := by
  let _ := Grading.GCentre.rightRigid (degrees φ)
  let _ := Grading.GCentre.pivotal (degrees φ)
  exact isFusion_of_isGFusion ((isGFusion_degrees hφ).centre_isGFusion (sum_dim_ne_zero φ))

/-- The relative centre as a braided crossed fusion category. -/
def centre [Finite Q] : BraidedGCrossedFusion.{0, t, 0, 1} ℂ Q where
  carrier := (degrees φ).GCentre
  isFusion := isFusion_centre hφ
  crossed := Grading.Crossing.structure' (isGFusion_degrees hφ).anchor fun g A =>
    Grading.Crossing.ofAnchor ((isGFusion_degrees hφ).anchor g) A

/-- Its grading is faithful. -/
theorem isFaithful_centre [Finite Q] : (centre hφ).crossed.grading.IsFaithful := fun g => by
  have hγ := isGFusion_degrees hφ
  have := hγ.hasFiniteBiproducts
  obtain ⟨A, hA, hA0⟩ := Grading.GCentre.exists_obj_ne_zero (hγ.isRepresentativeSimples 1)
    (hγ.simples g ⟨0, hγ.rank_pos g⟩) ((hγ.isRepresentativeSimples g).mem _)
    (hγ.simples_id_ne_zero g _) hγ.exists_simples_iso_unit
  exact ⟨A, hA, fun h => hA0 (h.eq_of_src _ _)⟩

/-- The relative centre as an extension of its trivial component. -/
abbrev centreExtension [Finite Q] : BraidedGCrossedExtension ℂ Q (neutral (centre hφ)).carrier :=
  neutralExtension (centre hφ) (isFaithful_centre hφ)

/-- The object of the relative centre induced from a line. -/
abbrev orbit (a : Γ) : (degrees φ).GCentre :=
  haveI := (isGFusion_degrees hφ).hasFiniteBiproducts
  Grading.GCentre.induced ((isGFusion_degrees hφ).isRepresentativeSimples 1) (line a)

/-- Maps out of it are the maps out of the line. -/
def orbitHomEquiv (a : Γ) (A : (degrees φ).GCentre) : (orbit hφ a ⟶ A) ≃ (line a ⟶ A.1) :=
  haveI := (isGFusion_degrees hφ).hasFiniteBiproducts
  (Grading.GCentre.inducedHomEquiv ((isGFusion_degrees hφ).isRepresentativeSimples 1) (line a)
    A).toEquiv

/-- Its degrees are conjugates by elements of degree `1`. -/
theorem exists_deg_orbit (a : Γ) (i : (orbit hφ a).1.ι) :
    ∃ b, φ b = 1 ∧ (orbit hφ a).1.deg i = b⁻¹ * a * b := by
  have := (isGFusion_degrees hφ).hasFiniteBiproducts
  have hI := (isGFusion_degrees hφ).isRepresentativeSimples 1
  let S := (isGFusion_degrees hφ).simples 1
  let T := CenterInduction.summand S (Grading.GCentre.duals S) (line a)
  let f := VecG.incl (⨁ T) i
  have hf : f ≠ 0 := fun h => VecG.id_single_ne_zero ((⨁ T).deg i) (by
    rw [← VecG.incl_proj (⨁ T) i]
    exact (congrArg (· ≫ VecG.proj (⨁ T) i) h).trans zero_comp)
  obtain ⟨j, hj⟩ : ∃ j, f ≫ biproduct.π T j ≠ 0 := by
    by_contra! h
    exact hf (biproduct.hom_ext _ _ fun j => (h j).trans zero_comp.symm)
  obtain ⟨u, ⟨l, v, l'⟩, h⟩ := exists_deg_eq_of_ne_zero hj
  have := VecG.subsingleton_ι_of_end_scalar (hI.end_scalar j).2
  obtain rfl : l = l' := Subsingleton.elim _ _
  exact ⟨(S j).deg l, hI.mem j l, h.trans (mul_assoc _ _ _).symm⟩

/-- They are mapped to the same element of the quotient. -/
theorem component_orbit (a : Γ) : (degrees φ).component (φ a) (orbit hφ a).1 := fun i => by
  obtain ⟨b, hb, h⟩ := exists_deg_orbit hφ a i
  rw [h, map_mul, map_mul, map_inv, hb, inv_one, one_mul, mul_one]

/-- The induced object of an element of degree `1`, in the trivial component. -/
def orbitObj [Finite Q] {n : Γ} (hn : φ n = 1) : (neutral (centre hφ)).carrier :=
  ⟨orbit hφ n, hn ▸ component_orbit hφ n⟩

/-- It meets a degree whose elements are all products of `n` with a conjugate. -/
theorem meetsDegree [Finite Q] {n : Γ} (hn : φ n = 1) {g : Q}
    (h : ∀ a, φ a = g → ∃ b, φ b = 1 ∧ n * (b⁻¹ * a * b) = a) :
    MeetsDegree (centreExtension hφ) (orbitObj hφ hn) g := by
  intro (A : (degrees φ).GCentre) hA (hs : Subsingleton (orbit hφ n ⊗ A ⟶ A))
  by_contra h0
  obtain ⟨i⟩ := nonempty_ι h0
  obtain ⟨b, hb, hab⟩ := h _ (hA i)
  obtain ⟨j, hj⟩ := exists_deg_conj A i hb
  obtain ⟨f, hf⟩ := exists_ne_zero_of_deg_eq (X := line n ⊗ A.1) (i := (PUnit.unit, j))
    ((congrArg (n * ·) hj).trans hab)
  let _ := Grading.GCentre.rightRigid (degrees φ)
  have h₁ : Subsingleton (orbit hφ n ⟶ A ⊗ Aᘁ) :=
    (tensorRightHomEquiv (orbit hφ n) A (Aᘁ) A).symm.subsingleton
  have h₂ : Subsingleton (line n ⟶ A.1 ⊗ A.1ᘁ) := (orbitHomEquiv hφ n (A ⊗ Aᘁ)).symm.subsingleton
  exact hf ((tensorRightHomEquiv _ A.1 (A.1ᘁ) A.1).injective (Subsingleton.elim _ _))

/-- It does not meet a degree without products of conjugates of `n` and of an element that are
conjugate to that element. -/
theorem not_meetsDegree [Finite Q] {n : Γ} (hn : φ n = 1) {g : Q}
    (h : ∀ a, φ a = g → ∀ b c d, φ b = 1 → φ c = 1 → φ d = 1 →
      b⁻¹ * n * b * (c⁻¹ * a * c) ≠ d⁻¹ * a * d) :
    ¬ MeetsDegree (centreExtension hφ) (orbitObj hφ hn) g := by
  intro hm
  obtain ⟨A, hA, hA0⟩ : ∃ A : (degrees φ).GCentre, (degrees φ).component g A.1 ∧ ¬ IsZero A :=
    isFaithful_centre hφ g
  obtain ⟨i⟩ := nonempty_ι hA0
  have ha := hA i
  have h0 (f : orbit hφ n ⊗ orbit hφ (A.1.deg i) ⟶ orbit hφ (A.1.deg i)) : f = 0 := by
    by_contra hf
    obtain ⟨⟨u, v⟩, w, huv⟩ := exists_deg_eq_of_ne_zero fun h => hf (Grading.GCentre.hom_ext h)
    obtain ⟨b, hb, hu⟩ := exists_deg_orbit hφ n u
    obtain ⟨c, hc, hv⟩ := exists_deg_orbit hφ _ v
    obtain ⟨d, hd, hw⟩ := exists_deg_orbit hφ _ w
    exact h _ ha b c d hb hc hd (by rw [← hu, ← hv, ← hw]; exact huv)
  have hz : IsZero (orbit hφ (A.1.deg i)) := hm (orbit hφ (A.1.deg i))
    (ha ▸ component_orbit hφ _) ⟨fun f f' => (h0 f).trans (h0 f').symm⟩
  obtain ⟨f, hf⟩ := exists_ne_zero_of_deg_eq (X := line (A.1.deg i)) (i := PUnit.unit)
    (show _ = A.1.deg i from rfl)
  exact hf ((orbitHomEquiv hφ _ A).symm.injective (hz.eq_of_src _ _))

end Centre

section Example

open SemidirectProduct

/-- The permutations of three letters, in the universe of the classification. -/
abbrev Letters : Type 2 :=
  ULift.{2} (Equiv.Perm (Fin 3))

/-- The signs of three letters, permuted with the letters. -/
abbrev Signs : Type :=
  (Fin 3 → ℤˣ) ⋊[mulAutArrow] Equiv.Perm (Fin 3)

instance : Finite Signs :=
  Finite.of_equiv _ equivProd.symm

/-- The permutation of the letters. -/
def permutation : Signs →* Letters :=
  MulEquiv.ulift.symm.toMonoidHom.comp rightHom

theorem surjective_permutation : Function.Surjective permutation :=
  MulEquiv.ulift.symm.surjective.comp rightHom_surjective

theorem right_eq_one {b : Signs} (hb : permutation b = 1) : b.right = 1 :=
  congrArg ULift.down hb

/-- The first two signs reversed. -/
def reversal : Signs :=
  inl (Pi.mulSingle 0 (-1) * Pi.mulSingle 1 (-1))

/-- **Components of conjugate degrees can be different module categories.** -/
theorem exists_not_isEquivalent_componentModule :
    ∃ (C : FinTensorCat.{0, 0, 1} ℂ) (_ : BraidedCategory C.carrier) (_ : IsFusion ℂ C.carrier)
      (G : Type 2) (_ : Group G) (_ : Finite G) (X : BraidedGCrossedExtension ℂ G C.carrier)
      (g s : G), ¬ (X.gradedExtension.componentModule (s * g * s⁻¹)).IsEquivalent
        (X.gradedExtension.componentModule g) := by
  have hn : permutation reversal = 1 := congrArg ULift.up (rightHom_inl _)
  refine ⟨neutral (centre surjective_permutation), inferInstance, isFusion_neutral _, Letters,
    inferInstance, inferInstance, centreExtension surjective_permutation,
    ULift.up (Equiv.swap 0 1), ULift.up (Equiv.swap 1 2), fun h => ?_⟩
  refine not_meetsDegree surjective_permutation hn ?_ (MeetsDegree.of_componentModule h
    (meetsDegree surjective_permutation hn ?_))
  · intro a ha b c d hb hc hd he
    have ha' : a.right = Equiv.swap 0 2 := (congrArg ULift.down ha).trans (by decide)
    have hs (x : Fin 3 → ℤˣ) : mulAutArrow (Equiv.swap (0 : Fin 3) 2) x 1 = x 1 := rfl
    have h1 : -(c.left 1 * a.left 1 * c.left 1) = d.left 1 * a.left 1 * d.left 1 := by
      simpa [-mulAutArrow_apply_apply, reversal, right_eq_one hb, right_eq_one hc, right_eq_one hd,
        ha', hs] using congrArg (fun x : Signs => x.left 1) he
    generalize a.left 1 = x, c.left 1 = y, d.left 1 = z at h1
    revert x y z
    decide
  · intro a ha
    have ha' : a.right = Equiv.swap 0 1 := congrArg ULift.down ha
    refine ⟨inl (Pi.mulSingle 0 (-1)), congrArg ULift.up (rightHom_inl _),
      SemidirectProduct.ext (funext fun i => ?_) (by simp [reversal])⟩
    have hs (x : ℤˣ) : (Pi.mulSingle 0 (-1) * Pi.mulSingle 1 (-1) : Fin 3 → ℤˣ) i *
        ((Pi.mulSingle 0 (-1) : Fin 3 → ℤˣ) i * x *
          mulAutArrow (Equiv.swap (0 : Fin 3) 1) (Pi.mulSingle 0 (-1)) i) = x := by
      revert i x
      decide
    simpa [-mulAutArrow_apply_apply, reversal, ha'] using hs (a.left i)

end Example

end Published5.ConjugateExtension

end
