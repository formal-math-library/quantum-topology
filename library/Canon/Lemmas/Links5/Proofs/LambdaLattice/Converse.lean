import Canon.Lemmas.Links5.Proofs.LambdaLattice.OfEvenModel
import Canon.Lemmas.Links5.Proofs.LambdaLattice.Sign

/-!
# The λ-lattice of a triple in the two parts of the library, both ways
-/

universe v u

namespace Links5

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory
open Canon (tensorPow)
open Canon.Subfactor.StandardLambdaLattice (evalLast insertLast)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerCategory C] {M : Type u} [Category.{v} M]
  [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M] {X : M} {conj : M ⥤ C}
  [conj.LeftLinear C] {U : Canon.UnitaryModuleStructure C M}
  {rbar : ∀ c : C, c ⟶ conj.obj (c ⊙ₗ X)} {r : ∀ m : M, m ⟶ conj.obj m ⊙ₗ X} {d : ℝ}
  {A : C} {b : conj.obj X ≅ A} {β : ℂ}

/-- If the comparison is unitary up to a scalar on two factors, it is on all. -/
theorem dagger_evenPower_hom_of_eq_smul (hs : IsSolution X conj rbar r d) (hU : HasDaggers U)
    (h : (evenPower b 1).hom ≫ dagger (evenPower b 1).hom = β • 𝟙 (evenObj C X conj 1)) (n : ℕ) :
    dagger (evenPower b n).hom = β ^ n • (evenPower b n).inv := by
  have hb : dagger b.hom = β • b.inv := by
    have h1 : dagger ((evenLeft C X conj 0).hom ≫ b.hom ▷ 𝟙_ C ≫ A ◁ 𝟙 (𝟙_ C)) =
        β • ((A ◁ 𝟙 (𝟙_ C) ≫ b.inv ▷ 𝟙_ C) ≫ (evenLeft C X conj 0).inv) := by
      have h2 := congrArg ((evenPower b 1).inv ≫ ·) h
      change (evenPower b 1).inv ≫ (evenPower b 1).hom ≫ dagger (evenPower b 1).hom = _ at h2
      rw [Iso.inv_hom_id_assoc, Linear.comp_smul, Category.comp_id] at h2
      exact h2
    rw [whiskerLeft_id, Category.comp_id, Category.id_comp, dagger_comp, dagger_evenLeft_hom hs hU,
      hU.dagger_whiskerRight, ← Linear.smul_comp, cancel_mono, ← MonoidalLinear.smul_whiskerRight,
      whiskerRight_iff] at h1
    exact h1
  induction n with
  | zero =>
    rw [pow_zero, one_smul]
    exact dagger_id _
  | succ n ih =>
    change dagger ((evenLeft C X conj n).hom ≫ b.hom ▷ evenObj C X conj n ≫
      A ◁ (evenPower b n).hom) = β ^ (n + 1) • ((A ◁ (evenPower b n).inv ≫
        b.inv ▷ evenObj C X conj n) ≫ (evenLeft C X conj n).inv)
    rw [dagger_comp, dagger_comp, hU.dagger_whiskerLeft, hU.dagger_whiskerRight, ih, hb,
      dagger_evenLeft_hom hs hU, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul, smul_smul, Linear.smul_comp, pow_succ]

/-- The adjoints of the inverse comparisons, if the comparison is unitary up to a real scalar. -/
theorem dagger_evenPower_inv_of_eq_smul (hs : IsSolution X conj rbar r d) (hU : HasDaggers U)
    (hβ : β ≠ 0) (hβ' : starRingEnd ℂ β = β)
    (h : (evenPower b 1).hom ≫ dagger (evenPower b 1).hom = β • 𝟙 (evenObj C X conj 1)) (n : ℕ) :
    dagger (evenPower b n).inv = (β ^ n)⁻¹ • (evenPower b n).hom := by
  have h2 := congrArg dagger (dagger_evenPower_hom_of_eq_smul hs hU h n)
  rw [dagger_dagger, map_smulₛₗ, map_pow, hβ'] at h2
  rw [h2, smul_smul, inv_mul_cancel₀ (pow_ne_zero n hβ), one_smul]

section Model

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  {e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A} {t c : ℂ}
  {ψ : ∀ n, End (tensorPow A n) →ₐ[ℂ] 𝔄} {ψ' : ∀ n, End (tensorPow A n ⊙ₗ X) →ₐ[ℂ] 𝔄}

/-- An object whose endomorphisms map to a λ-lattice is not zero. -/
theorem id_ne_zero_of_algHom (L : LambdaLattice 𝔄) {D : Type*} [Category* D] [Preadditive D]
    [Linear ℂ D] {Y : D} (φ : End Y →ₐ[ℂ] 𝔄) : 𝟙 Y ≠ 0 := fun h =>
  LambdaLattice.one_ne_zero_of_lambdaLattice L
    ((map_one φ).symm.trans ((congrArg φ h).trans (map_zero φ)))

theorem eq_of_smul_id_eq {D : Type*} [Category* D] [Preadditive D] [Linear ℂ D] {Y : D} {p q : ℂ}
    (hY : 𝟙 Y ≠ 0) (h : p • 𝟙 Y = q • 𝟙 Y) : p = q := by
  have h2 : (p - q) • 𝟙 Y = 0 := by rw [sub_smul, h, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hY)

variable (h : IsPowerModel L U e t c ψ ψ') (hs : IsSolution X conj rbar r d) (hU : HasDaggers U)
  (hb : IsComparison e b r) (hβ : β ≠ 0) (hβ' : starRingEnd ℂ β = β)
  (h1 : (evenPower b 1).hom ≫ dagger (evenPower b 1).hom = β • 𝟙 (evenObj C X conj 1))

include h hs hU hb hβ hβ' h1

/-- The squared norm of the unit is the dimension, up to the scalar of the comparison. -/
theorem IsPowerModel.eq_mul : t = β * d := by
  refine eq_of_smul_id_eq (id_ne_zero_of_algHom L (ψ 0)) ((h.insertLast_comp 0).symm.trans ?_)
  have h3 : insertLast e 0 = (evenPower b 0).inv ≫ rbar (evenObj C X conj 0) ≫
      (evenPower b (0 + 1)).hom := by
    rw [← evenPower_comp_insertLast hs hU hb 0, Iso.inv_hom_id_assoc]
  rw [hU.dagger_eq, h3, dagger_comp, dagger_comp, dagger_evenPower_inv_of_eq_smul hs hU hβ hβ' h1]
  simp only [Category.assoc, pow_zero, inv_one, one_smul]
  rw [reassoc_of% h1, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    reassoc_of% (hs.rbar_comp_dagger (evenObj C X conj 0)), Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Linear.comp_smul, Iso.inv_hom_id, smul_smul]

/-- The squared norm of the evaluation is the dimension, up to the scalar of the comparison. -/
theorem IsPowerModel.eq_inv_mul [ActionLinear ℂ C M] : c = β⁻¹ * d := by
  refine eq_of_smul_id_eq (id_ne_zero_of_algHom L (ψ' 0)) ((h.comp_evalLast 0).symm.trans ?_)
  have h3 : evalLast e 0 = (evenPower b (0 + 1)).inv ⊵ₗ X ≫
      dagger (r (evenObj C X conj 0 ⊙ₗ X)) ≫ (evenPower b 0).hom ⊵ₗ X := by
    rw [← evenPower_comp_evalLast hs hU hb 0, inv_hom_actionHomLeft_assoc]
  have h4 : dagger (evenPower b (0 + 1)).inv ≫ (evenPower b (0 + 1)).inv = β⁻¹ • 𝟙 _ := by
    rw [dagger_evenPower_inv_of_eq_smul hs hU hβ hβ' h1, Linear.smul_comp, Iso.hom_inv_id, zero_add,
      pow_one]
  rw [hU.moduleDagger_eq, h3, dagger_comp, dagger_comp, dagger_dagger, hU.dagger_actionHomLeft,
    hU.dagger_actionHomLeft, dagger_evenPower_hom_of_eq_smul hs hU h1 0, pow_zero, one_smul]
  simp only [Category.assoc]
  rw [← comp_actionHomLeft_assoc, h4, ActionLinear.smul_actionHomLeft, id_actionHomLeft,
    Linear.smul_comp, Category.id_comp]
  rw [Linear.comp_smul, reassoc_of% (hs.r_comp_dagger (evenObj C X conj 0 ⊙ₗ X)), Linear.smul_comp,
    Category.id_comp, Linear.comp_smul, Linear.comp_smul, inv_hom_actionHomLeft, smul_smul]

/-- The modulus of the lattice is the dimension of `X`. -/
theorem IsPowerModel.modulus_eq [ActionLinear ℂ C M] (hd : 0 < d) : L.modulus = d := by
  have h2 := h.mul_eq
  rw [h.eq_mul hs hU hb hβ hβ' h1, h.eq_inv_mul hs hU hb hβ hβ' h1,
    show β * d * (β⁻¹ * d) = d ^ 2 by field_simp] at h2
  have h3 : d ^ 2 = L.modulus ^ 2 := by exact_mod_cast h2
  exact ((sq_eq_sq₀ hd.le L.modulus_pos.le).1 h3).symm

/-- Maps that match a λ-lattice with the tensor powers of `A` match it with the alternating
products as the associated lattice, if the comparison is unitary up to a scalar. -/
theorem IsPowerModel.isEvenModel [ActionLinear ℂ C M] (hd : 0 < d) :
    IsEvenModel L rbar r (evenMap b ψ) (oddMap b ψ') where
  toIsRowModel := h.isRowModel hs hU hb
  map_dagger n f := by
    obtain ⟨f, rfl⟩ : ∃ f₀ : tensorPow A n ⟶ tensorPow A n, isoConj (evenPower b n) f₀ = f :=
      (isoConj (evenPower b n)).surjective f
    rw [evenMap_isoConj, ← h.map_dagger, hU.dagger_eq, ← evenMap_isoConj (b := b)]
    refine congrArg (evenMap b ψ n) ?_
    change dagger ((evenPower b n).hom ≫ f ≫ (evenPower b n).inv) =
      (evenPower b n).hom ≫ dagger f ≫ (evenPower b n).inv
    rw [dagger_comp, dagger_comp, dagger_evenPower_hom_of_eq_smul hs hU h1,
      dagger_evenPower_inv_of_eq_smul hs hU hβ hβ' h1, Linear.comp_smul, Linear.smul_comp,
      Linear.smul_comp, smul_smul, mul_inv_cancel₀ (pow_ne_zero n hβ), one_smul, Category.assoc]
  map_dagger' n f := by
    obtain ⟨f, rfl⟩ : ∃ f₀ : tensorPow A n ⊙ₗ X ⟶ tensorPow A n ⊙ₗ X,
      isoConj ((actionRight C X).mapIso (evenPower b n)) f₀ = f := (isoConj _).surjective f
    rw [oddMap_isoConj, ← h.map_dagger', hU.moduleDagger_eq, ← oddMap_isoConj (b := b)]
    refine congrArg (oddMap b ψ' n) ?_
    change dagger ((evenPower b n).hom ⊵ₗ X ≫ f ≫ (evenPower b n).inv ⊵ₗ X) =
      (evenPower b n).hom ⊵ₗ X ≫ dagger f ≫ (evenPower b n).inv ⊵ₗ X
    rw [dagger_comp, dagger_comp, hU.dagger_actionHomLeft, hU.dagger_actionHomLeft,
      dagger_evenPower_hom_of_eq_smul hs hU h1, dagger_evenPower_inv_of_eq_smul hs hU hβ hβ' h1,
      ActionLinear.smul_actionHomLeft, ActionLinear.smul_actionHomLeft, Linear.comp_smul,
      Linear.smul_comp, Linear.smul_comp, smul_smul, mul_inv_cancel₀ (pow_ne_zero n hβ), one_smul,
      Category.assoc]
  e_odd n := by
    have h2 : (evenPower b (n + 1)).hom ≫ dagger (evenPower b (n + 1)).hom = β ^ (n + 1) • 𝟙 _ := by
      rw [dagger_evenPower_hom_of_eq_smul hs hU h1, Linear.comp_smul, Iso.hom_inv_id]
    have h3 : dagger (evenPower b n).inv ≫ (evenPower b n).inv = (β ^ n)⁻¹ • 𝟙 _ := by
      rw [dagger_evenPower_inv_of_eq_smul hs hU hβ hβ' h1, Linear.smul_comp, Iso.hom_inv_id]
    rw [h.e_odd_eq hs hU hb n, h.eq_mul hs hU hb hβ hβ' h1, h.modulus_eq hs hU hb hβ hβ' h1 hd, h2,
      h3, Linear.smul_comp, Category.id_comp, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
      smul_smul]
    refine (congrArg _ (map_smul (evenMap b ψ (n + 1)) _ _)).trans ?_
    rw [smul_smul]
    congr 1
    field_simp
    ring
  e_even n := by
    have h2 : (evenPower b n).hom ≫ dagger (evenPower b n).hom = β ^ n • 𝟙 _ := by
      rw [dagger_evenPower_hom_of_eq_smul hs hU h1, Linear.comp_smul, Iso.hom_inv_id]
    have h3 : dagger (evenPower b (n + 1)).inv ≫ (evenPower b (n + 1)).inv =
        (β ^ (n + 1))⁻¹ • 𝟙 _ := by
      rw [dagger_evenPower_inv_of_eq_smul hs hU hβ hβ' h1, Linear.smul_comp, Iso.hom_inv_id]
    rw [h.e_even_eq hs hU hb n, h.eq_inv_mul hs hU hb hβ hβ' h1, h.modulus_eq hs hU hb hβ hβ' h1 hd,
      h2, h3, ActionLinear.smul_actionHomLeft, ActionLinear.smul_actionHomLeft, id_actionHomLeft,
      id_actionHomLeft, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Linear.comp_smul,
      Category.comp_id, smul_smul]
    refine (congrArg _ (map_smul (oddMap b ψ' (n + 1)) _ _)).trans ?_
    rw [smul_smul]
    congr 1
    field_simp
    ring

end Model

variable {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  [ActionLinear ℂ C M] {rbar : 𝟭 C ⟶ actionRight C X ⋙ conj} {r : 𝟭 M ⟶ conj ⋙ actionRight C X}

/-- A λ-lattice that is the lattice of the triple in the proofs is the one associated with
`(C, M, X)`, for every standard solution of the conjugate equations. -/
theorem isAssociated_of_isLatticeOfTripleVia (hU : HasDaggers U)
    (hs : IsStandardSolution C X conj rbar r d) (hd : 0 < d) {hL : L.IsStandard}
    {e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A}
    (h : (L.toOther hL).IsLatticeOfTripleVia U e) : L.IsAssociated X conj rbar r := by
  obtain ⟨t, c, ψ, ψ', hψ⟩ := exists_isPowerModel hU h
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_ne_zero_of_algHom L (ψ 0)
  have hs' := isSolution hs h1
  obtain ⟨b, hb⟩ := exists_isComparison hs' hU e
  obtain ⟨β, hβ, hβ', hT⟩ := hψ.exists_eq_smul hs hs' hU hd.ne' hb h1
  have h2 := hψ.isEvenModel hs' hU hb hβ hβ' hT hd
  rw [← hψ.modulus_eq hs' hU hb hβ hβ' hT hd] at hs
  exact h2.isAssociated hU hs

/-- **The two parts of the library agree on the λ-lattice of `(C, M, X)`.** For a unitary action and a standard
solution of the conjugate equations, a λ-lattice is the associated one exactly if it is the lattice
of the triple in the proofs, for some internal endomorphism object of `X`. -/
theorem isAssociated_iff (hU : HasDaggers U) (hs : IsStandardSolution C X conj rbar r d)
    (hd : 0 < d) (hL : L.IsStandard) :
    L.IsAssociated X conj rbar r ↔ ∃ A : C, (L.toOther hL).IsLatticeOfTriple U X A :=
  ⟨fun h => ⟨_, isLatticeOfTriple_of_isAssociated hU h⟩,
    fun ⟨_, _, h⟩ => isAssociated_of_isLatticeOfTripleVia hU hs hd h⟩

end Links5
