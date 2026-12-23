import Canon.Other.Proofs.Lemmas.Category.Unitary.HomSpace
import Canon.Other.Proofs.Lemmas.Category.Unitary.Positive
import Canon.Other.Proofs.Lemmas.Category.Modular.SplitFamily

/-!
# Positive definite forms on a unitary fusion category

A dagger without isotropic vectors gives definite forms on the morphisms out of simple objects, of
a sign that may depend on the object and on the simple object. Correcting the dagger by these
signs gives a unitary structure whose forms are positive definite, so that a unitary fusion
category has a dagger in which sums of `f ≫ f†` vanish only when every term does.
-/

open CategoryTheory MonoidalCategory ComplexConjugate

noncomputable section

namespace Canon

universe v u w

namespace MonoidalUnitaryStructure

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]

/-- The sums of `f ≫ f†` are zero only when every term is. -/
def IsSumPositive {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    (U : MonoidalUnitaryStructure C) : Prop :=
  ∀ (X : C) (ι : Type) [Fintype ι] (Y : ι → C) (f : ∀ i, X ⟶ Y i),
    ∑ i, f i ≫ U.dagger (f i) = 0 → ∀ i, f i = 0

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C]
  (U : MonoidalUnitaryStructure C)

/-- Positive definite forms make sums of `f ≫ f†` definite. -/
theorem IsPositiveDefinite.isSumPositive (hU : U.IsPositiveDefinite) : U.IsSumPositive := by
  intro X ι _ Y f h i
  refine hom_ext_simple fun S _ g => ?_
  rw [Limits.comp_zero]
  by_contra hg
  have e : ∑ j, (U.homInner (g ≫ f j) (g ≫ f j)) • 𝟙 S = 0 := by
    have h' := congrArg (fun p => g ≫ p ≫ U.dagger g) h
    simp only [Limits.zero_comp, Limits.comp_zero, Preadditive.sum_comp, Preadditive.comp_sum,
      Category.assoc] at h'
    rw [← h']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← U.homInner_smul_id, U.dagger_comp]
    simp
  rw [← Finset.sum_smul, smul_eq_zero] at e
  have e' := congrArg Complex.re (e.resolve_right (id_nonzero S))
  rw [Complex.re_sum, Complex.zero_re, Finset.sum_eq_zero_iff_of_nonneg] at e'
  · exact (U.re_homInner_pos hU hg).ne' (e' i (Finset.mem_univ i))
  · exact fun j _ => (U.homCore hU S (Y j)).re_inner_nonneg _

/-- The sign of the form on the morphisms out of the representative of `s` into `X`. -/
def homSign (s : SimpleClass C) (X : C) : ℝ :=
  (U.exists_sign_homForm X s.rep).choose

/-- The sign is `1` or `-1`. -/
theorem homSign_mul_self (s : SimpleClass C) (X : C) : U.homSign s X * U.homSign s X = 1 := by
  rcases (U.exists_sign_homForm X s.rep).choose_spec.1 with h | h <;> simp [homSign, h]

/-- A non-zero morphism has a value of the sign of its form. -/
theorem homSign_mul_pos {s : SimpleClass C} {X : C} {h : s.rep ⟶ X} (hh : h ≠ 0) :
    0 < U.homSign s X * (U.homInner h h).re := by
  have e : U.homForm (U.dagger h) (U.dagger h) = U.homInner h h := by
    rw [homForm, U.dagger_dagger, homInner]
  rw [← e]
  exact (U.exists_sign_homForm X s.rep).choose_spec.2 (U.dagger h) fun h0 =>
    hh (by rw [← U.dagger_dagger h, h0, U.dagger_zero'])

/-- The sign is read off from any non-zero value of the form. -/
theorem homSign_eq {s : SimpleClass C} {X : C} {h : s.rep ⟶ X} (hh : h ≠ 0) {σ : ℝ}
    (hσ : σ * σ = 1) (hpos : 0 < σ * (U.homInner h h).re) : U.homSign s X = σ := by
  have h1 := U.homSign_mul_pos hh
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;>
    rcases mul_self_eq_one_iff.1 (U.homSign_mul_self s X) with e | e <;>
    first | exact e | (rw [e] at h1; linarith)

/-- The endomorphism of `X` by the signs of its forms. -/
def signEnd (X : C) : X ⟶ X :=
  let d := (isSplittingFamily_simpleRep ℂ (C := C)).exists_sum_eq_id X
  ∑ i, (U.homSign (d.choose_spec.choose i) X : ℂ) •
    (d.choose_spec.choose_spec.choose i ≫ d.choose_spec.choose_spec.choose_spec.choose i)

/-- The signs act by scalars on the morphisms out of simple objects. -/
theorem comp_signEnd {s : SimpleClass C} {X : C} (h : s.rep ⟶ X) :
    h ≫ U.signEnd X = (U.homSign s X : ℂ) • h := by
  let d := (isSplittingFamily_simpleRep ℂ (C := C)).exists_sum_eq_id X
  conv_rhs => rw [← Category.comp_id h, ← d.choose_spec.choose_spec.choose_spec.choose_spec,
    Preadditive.comp_sum, Finset.smul_sum]
  rw [signEnd, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Linear.comp_smul]
  by_cases hs : s = d.choose_spec.choose i
  · subst hs; rfl
  · rw [← Category.assoc,
      (isSplittingFamily_simpleRep ℂ (C := C)).eq_zero _ _ hs (h ≫ _), Limits.zero_comp,
      smul_zero, smul_zero]

/-- The signs act by scalars on the morphisms into simple objects. -/
theorem signEnd_comp {s : SimpleClass C} {X : C} (g : X ⟶ s.rep) :
    U.signEnd X ≫ g = (U.homSign s X : ℂ) • g := by
  let d := (isSplittingFamily_simpleRep ℂ (C := C)).exists_sum_eq_id X
  conv_rhs => rw [← Category.id_comp g, ← d.choose_spec.choose_spec.choose_spec.choose_spec,
    Preadditive.sum_comp, Finset.smul_sum]
  rw [signEnd, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Linear.smul_comp]
  by_cases hs : d.choose_spec.choose i = s
  · subst hs; rfl
  · rw [Category.assoc,
      (isSplittingFamily_simpleRep ℂ (C := C)).eq_zero _ _ hs (_ ≫ g), Limits.comp_zero,
      smul_zero, smul_zero]

/-- Morphisms out of the representatives separate morphisms. -/
theorem hom_ext_rep {X Y : C} {a b : X ⟶ Y}
    (h : ∀ (s : SimpleClass C) (f : s.rep ⟶ X), f ≫ a = f ≫ b) : a = b :=
  hom_ext_simple fun S _ f => by
    obtain ⟨e⟩ := SimpleClass.rep_mk S
    rw [← cancel_epi e.hom, ← Category.assoc, ← Category.assoc, h]

/-- The signs square to the identity. -/
theorem signEnd_signEnd (X : C) : U.signEnd X ≫ U.signEnd X = 𝟙 X := by
  refine hom_ext_rep fun s f => ?_
  rw [← Category.assoc, U.comp_signEnd, U.comp_signEnd, smul_smul, Category.comp_id,
    ← Complex.ofReal_mul, U.homSign_mul_self]
  simp

/-- The signs are self-adjoint. -/
theorem dagger_signEnd (X : C) : U.dagger (U.signEnd X) = U.signEnd X := by
  refine hom_ext_rep fun s f => ?_
  rw [U.comp_signEnd, ← U.dagger_dagger f, ← U.dagger_comp, U.signEnd_comp, U.dagger_smul]
  simp

/-- Unitary isomorphisms commute with the signs. -/
theorem signEnd_naturality {X Y : C} (w : X ≅ Y) (hw : U.dagger w.hom = w.inv) :
    U.signEnd X ≫ w.hom = w.hom ≫ U.signEnd Y := by
  refine hom_ext_rep fun s f => ?_
  rw [← Category.assoc, U.comp_signEnd, Linear.smul_comp, ← Category.assoc, U.comp_signEnd]
  by_cases hf : f = 0
  · simp [hf]
  congr 2
  symm
  refine U.homSign_eq (h := f ≫ w.hom) (fun h0 => hf ?_) (U.homSign_mul_self s X) ?_
  · rw [← Category.comp_id f, ← w.hom_inv_id, ← Category.assoc, h0, Limits.zero_comp]
  · have : U.homInner (f ≫ w.hom) (f ≫ w.hom) = U.homInner f f := by
      rw [homInner, homInner, U.dagger_comp, hw]
      simp
    rw [this]
    exact U.homSign_mul_pos hf

/-- The dagger corrected by the signs of its forms. -/
def signDagger {X Y : C} (f : X ⟶ Y) : Y ⟶ X :=
  U.signEnd Y ≫ U.dagger f ≫ U.signEnd X

/-- The corrected dagger of a unitary isomorphism is its inverse. -/
theorem signDagger_iso {X Y : C} (w : X ≅ Y) (hw : U.dagger w.hom = w.inv) :
    U.signDagger w.hom = w.inv := by
  rw [signDagger, hw, ← cancel_mono w.hom, Iso.inv_hom_id, Category.assoc, Category.assoc,
    U.signEnd_naturality w hw, Iso.inv_hom_id_assoc, U.signEnd_signEnd]

/-- The sign of a tensor product of representatives carries the signs of the tensorands to the sign
of the product. -/
theorem comp_tensor_signEnd {s a b : SimpleClass C} {X X' : C} (e : s.rep ⟶ a.rep ⊗ b.rep)
    (p : a.rep ⟶ X) (q : b.rep ⟶ X') :
    (e ≫ (p ⊗ₘ q)) ≫ U.signEnd (X ⊗ X') ≫ (U.signEnd X ⊗ₘ U.signEnd X') =
      (U.homSign s (a.rep ⊗ b.rep) : ℂ) • (e ≫ (p ⊗ₘ q)) := by
  by_cases h0 : e ≫ (p ⊗ₘ q) = 0
  · simp [h0]
  have he : e ≠ 0 := fun h => h0 (by rw [h, Limits.zero_comp])
  have hp : p ≠ 0 := fun h => h0 (by rw [h, tensorHom_def]; simp)
  have hq : q ≠ 0 := fun h => h0 (by rw [h, tensorHom_def]; simp)
  have hval : U.homInner (e ≫ (p ⊗ₘ q)) (e ≫ (p ⊗ₘ q)) =
      U.homInner p p * U.homInner q q * U.homInner e e := by
    refine endScalar_eq_iff.2 ?_
    rw [U.dagger_comp, U.dagger_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc,
      U.homInner_smul_id, U.homInner_smul_id, tensorHom_def]
    simp [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, smul_smul,
      U.homInner_smul_id, mul_comm]
  have hs : U.homSign s (X ⊗ X') =
      U.homSign a X * U.homSign b X' * U.homSign s (a.rep ⊗ b.rep) := by
    refine U.homSign_eq h0 ?_ ?_
    · linear_combination U.homSign_mul_self a X * (U.homSign b X' * U.homSign b X') *
        (U.homSign s (a.rep ⊗ b.rep) * U.homSign s (a.rep ⊗ b.rep)) +
        U.homSign_mul_self b X' * (U.homSign s (a.rep ⊗ b.rep) * U.homSign s (a.rep ⊗ b.rep)) +
        U.homSign_mul_self s (a.rep ⊗ b.rep)
    · have him : ∀ {S Y : C} [Simple S] (g : S ⟶ Y), (U.homInner g g).im = 0 := fun g =>
        Complex.conj_eq_iff_im.1 (U.homInner_conj g g)
      have := mul_pos (mul_pos (U.homSign_mul_pos hp) (U.homSign_mul_pos hq))
        (U.homSign_mul_pos he)
      rw [hval, Complex.mul_re, Complex.mul_re, Complex.mul_im, him p, him q, him e]
      simp only [mul_zero, zero_mul, sub_zero, add_zero]
      linarith
  rw [← Category.assoc, U.comp_signEnd, hs, Linear.smul_comp, Category.assoc,
    tensorHom_comp_tensorHom, U.comp_signEnd, U.comp_signEnd, tensorHom_def]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul, ← tensorHom_def]
  congr 1
  push_cast
  have h1 : (U.homSign a X : ℂ) * U.homSign a X = 1 := by
    rw [← Complex.ofReal_mul, U.homSign_mul_self]; simp
  have h2 : (U.homSign b X' : ℂ) * U.homSign b X' = 1 := by
    rw [← Complex.ofReal_mul, U.homSign_mul_self]; simp
  linear_combination (U.homSign s (a.rep ⊗ b.rep) : ℂ) *
    ((U.homSign b X' : ℂ) * U.homSign b X') * h1 + (U.homSign s (a.rep ⊗ b.rep) : ℂ) * h2

/-- Morphisms out of a tensor product are determined on products of representatives. -/
theorem tensor_hom_ext_rep {X X' Z : C} {a b : X ⊗ X' ⟶ Z}
    (h : ∀ (t t' s : SimpleClass C) (e : s.rep ⟶ t.rep ⊗ t'.rep) (p : t.rep ⟶ X)
      (q : t'.rep ⟶ X'), (e ≫ (p ⊗ₘ q)) ≫ a = (e ≫ (p ⊗ₘ q)) ≫ b) : a = b := by
  obtain ⟨n, i, u, v, huv⟩ := (isSplittingFamily_simpleRep ℂ (C := C)).exists_sum_eq_id X
  obtain ⟨n', i', u', v', huv'⟩ := (isSplittingFamily_simpleRep ℂ (C := C)).exists_sum_eq_id X'
  have key : ∀ j j', (v j ⊗ₘ v' j') ≫ a = (v j ⊗ₘ v' j') ≫ b := fun j j' =>
    hom_ext_rep fun s e => by simpa using h (i j) (i' j') s e (v j) (v' j')
  rw [← Category.id_comp a, ← Category.id_comp b, ← id_tensorHom_id, ← huv, ← huv']
  simp only [sum_tensor, tensor_sum, ← tensorHom_comp_tensorHom, Preadditive.sum_comp,
    Category.assoc, key]

/-- The corrected dagger is monoidal. -/
theorem signDagger_tensorHom {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    U.signDagger (f ⊗ₘ g) = U.signDagger f ⊗ₘ U.signDagger g := by
  let η : ∀ A B : C, A ⊗ B ⟶ A ⊗ B := fun A B =>
    U.signEnd (A ⊗ B) ≫ (U.signEnd A ⊗ₘ U.signEnd B)
  have hη : η Y Y' ≫ (U.dagger f ⊗ₘ U.dagger g) = (U.dagger f ⊗ₘ U.dagger g) ≫ η X X' := by
    refine tensor_hom_ext_rep fun t t' s e p q => ?_
    rw [← Category.assoc, U.comp_tensor_signEnd, Linear.smul_comp, ← Category.assoc,
      Category.assoc e, tensorHom_comp_tensorHom, U.comp_tensor_signEnd]
  have : IsSplitMono (U.signEnd X ⊗ₘ U.signEnd X') :=
    IsSplitMono.mk' ⟨U.signEnd X ⊗ₘ U.signEnd X', by
      simp [tensorHom_comp_tensorHom, U.signEnd_signEnd]⟩
  rw [signDagger, signDagger, signDagger, U.dagger_tensorHom, ← tensorHom_comp_tensorHom,
    ← tensorHom_comp_tensorHom, ← cancel_mono (U.signEnd X ⊗ₘ U.signEnd X')]
  simp only [Category.assoc]
  change U.signEnd (Y ⊗ Y') ≫ (_ ⊗ₘ _) ≫ η X X' = _
  rw [← hη]
  simp [η, reassoc_of% U.signEnd_signEnd, tensorHom_comp_tensorHom, U.signEnd_signEnd]

variable {U}

/-- A unitary structure with positive definite forms, from any unitary structure. -/
def positiveCorrection (U : MonoidalUnitaryStructure C) : MonoidalUnitaryStructure C where
  dagger := U.signDagger
  dagger_comp {X Y Z} f g := by
    simp [signDagger, U.dagger_comp, reassoc_of% U.signEnd_signEnd]
  dagger_dagger f := by
    simp [signDagger, U.dagger_comp, U.dagger_signEnd, U.dagger_dagger,
      reassoc_of% U.signEnd_signEnd, U.signEnd_signEnd]
  dagger_add f g := by simp [signDagger, U.dagger_add, Preadditive.add_comp, Preadditive.comp_add]
  dagger_smul z f := by simp [signDagger, U.dagger_smul, Linear.smul_comp, Linear.comp_smul]
  eq_zero_of_dagger_comp_self {X Y} f h := by
    have h1 : U.dagger f ≫ U.signEnd X ≫ f = 0 := by
      have := congrArg (fun p => U.signEnd Y ≫ p) h
      simpa [signDagger, reassoc_of% U.signEnd_signEnd] using this
    have h0 : U.dagger f = 0 := hom_ext_rep fun s g => by
      rw [Limits.comp_zero]
      by_contra hg
      have h2 : g ≫ U.dagger f ≫ f = 0 := by
        have := congrArg (fun p => g ≫ p) h1
        simp only [Limits.comp_zero] at this
        rw [← Category.assoc g, ← Category.assoc (g ≫ U.dagger f), U.comp_signEnd,
          Linear.smul_comp, smul_eq_zero] at this
        rcases this with hσ | hz
        · exact absurd (U.homSign_mul_self s X) (by simp [Complex.ofReal_eq_zero.1 hσ])
        · simpa using hz
      have h3 : U.homInner (g ≫ U.dagger f) (g ≫ U.dagger f) = 0 := by
        refine endScalar_eq_iff.2 ?_
        rw [zero_smul, U.dagger_comp, U.dagger_dagger, Category.assoc,
            ← Category.assoc (U.dagger f),
          ← Category.assoc g, h2, Limits.zero_comp]
      have h4 := U.homSign_mul_pos hg
      simp [h3] at h4
    rw [← U.dagger_dagger f, h0, U.dagger_zero']
  dagger_tensorHom := U.signDagger_tensorHom
  dagger_associator X Y Z := U.signDagger_iso (α_ X Y Z) (U.dagger_associator X Y Z)
  dagger_leftUnitor X := U.signDagger_iso (λ_ X) (U.dagger_leftUnitor X)
  dagger_rightUnitor X := U.signDagger_iso (ρ_ X) (U.dagger_rightUnitor X)

/-- The corrected dagger has positive definite forms. -/
theorem isPositiveDefinite_positiveCorrection : U.positiveCorrection.IsPositiveDefinite := by
  intro S X _ f r hr hf
  obtain ⟨e⟩ := SimpleClass.rep_mk S
  set s := SimpleClass.mk S
  have hvalue : ∀ {Z : C} (g : s.rep ⟶ Z),
      g ≫ U.signDagger g =
        ((U.homSign s Z * U.homSign s s.rep : ℝ) : ℂ) • (U.homInner g g • 𝟙 s.rep) :=
            fun {Z} g => by
    rw [signDagger, ← Category.assoc, U.comp_signEnd, Linear.smul_comp, ← Category.assoc g,
      U.homInner_smul_id, Linear.smul_comp, U.comp_signEnd]
    rw [smul_smul, smul_smul, smul_smul, Complex.ofReal_mul]
    ring_nf
  have him : ∀ {Z : C} (g : s.rep ⟶ Z), (U.homInner g g).im = 0 := fun g =>
    Complex.conj_eq_iff_im.1 (U.homInner_conj g g)
  have hid : U.homSign s s.rep = 1 := by
    refine U.homSign_eq (h := 𝟙 s.rep) (id_nonzero s.rep) (one_mul 1) ?_
    rw [show U.homInner (𝟙 s.rep) (𝟙 s.rep) = 1 from endScalar_eq_iff.2 (by simp [U.dagger_id'])]
    simp
  have hpos : ∀ {Z : C} (g : s.rep ⟶ Z), g ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ g ≫ U.signDagger g = (c : ℂ) • 𝟙 s.rep := fun {Z} g hg => by
    refine ⟨_, U.homSign_mul_pos hg, ?_⟩
    rw [hvalue, hid, smul_smul]
    congr 1
    refine Complex.ext ?_ ?_ <;> simp [him g]
  obtain ⟨c, hc, hce⟩ := hpos e.hom fun h =>
    id_nonzero S (by rw [← e.inv_hom_id, h, Limits.comp_zero])
  obtain ⟨d, hd, hde⟩ := hpos (e.hom ≫ f) fun h =>
    hf (by rw [← cancel_epi e.hom, h, Limits.comp_zero])
  have h1 := U.positiveCorrection.dagger_comp e.hom f
  change U.signDagger (e.hom ≫ f) = U.signDagger f ≫ U.signDagger e.hom at h1
  rw [h1, Category.assoc] at hde
  change f ≫ U.signDagger f = r • 𝟙 S at hr
  rw [reassoc_of% hr, Linear.smul_comp, Category.id_comp, Linear.comp_smul, hce, smul_smul] at hde
  have hrc := smul_left_injective ℂ (id_nonzero s.rep) hde
  have := congrArg Complex.re hrc
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at this
  exact pos_of_mul_pos_left (this ▸ hd) hc.le

end MonoidalUnitaryStructure

/-- A unitary fusion category has a unitary structure with positive definite forms. -/
theorem IsUnitary.exists_isPositiveDefinite {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [IsFusionCategory ℂ C] [BraidedCategory C] (h : IsUnitary C) :
    ∃ U : UnitaryStructure C, U.toMonoidalUnitaryStructure.IsPositiveDefinite ∧
      U.toMonoidalUnitaryStructure.IsSumPositive := by
  obtain ⟨U⟩ := h
  have hP := MonoidalUnitaryStructure.isPositiveDefinite_positiveCorrection
    (U := U.toMonoidalUnitaryStructure)
  exact ⟨{ toMonoidalUnitaryStructure := U.toMonoidalUnitaryStructure.positiveCorrection
           dagger_braiding := fun X Y => U.toMonoidalUnitaryStructure.signDagger_iso (β_ X Y)
             (U.dagger_braiding X Y) }, hP, hP.isSumPositive⟩

end Canon
