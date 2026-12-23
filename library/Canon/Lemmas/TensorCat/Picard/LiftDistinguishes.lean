/-
Two lifted extensions with one underlying extension that are not equivalent.
-/
import Canon.GroupCohomology.AbelianCohomologyComap
import Canon.Lemmas.TensorCat.Picard.InequivalentExtensions
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.TensorCat.Picard.LiftedExtension

/-!
# The identification of the lift is part of a lifted extension

Let `C` be the semion category and `G = ℤ/2`. The graded vector spaces of `ℤ/2 × ℤ/2`, with the
semion cocycle of the first factor, graded by the second factor and with trivial action, extend
`C`. Their action on `C` is identified with the trivial lift by identities, and also by the
monoidal automorphism `(-1)^deg` in the non-trivial degree. An equivalence between the two would
send the object `(0, 1)`, whose associator is trivial, to one whose associator is `-1`.

* `TensorCat.SemionLift.plainLifted`, `TensorCat.SemionLift.signedLifted`: the two extensions.
* `TensorCat.SemionLift.plainLifted_not_isEquivalent`: they are not equivalent.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology

open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TensorCat.SemionLift

open VecG

/-- The group with two elements. -/
abbrev Two : Type := Multiplicative (ZMod 2)

/-- The semion cocycle of the first factor. -/
abbrev totalCocycle : mulAbelianCocycles₃ (Two × Two) ℂˣ :=
  mulAbelianCocycles₃.comap (MonoidHom.fst Two Two) semion

/-- The first factor is compatible with the cocycles. -/
def inlHom : AbelianCocycleHom semion totalCocycle where
  toMonoidHom := MonoidHom.inl Two Two
  map_cocycle _ _ _ := rfl
  map_braid _ _ := rfl

/-- The semion category as a finite tensor category. -/
abbrev semionCat : FinTensorCat.{0, 0, 1} ℂ :=
  FinTensorCat.vecG ℂ (mulAbelianCocycles₃.toCocycle semion)

/-- The braiding of the semion category. -/
@[implicit_reducible] def semionCatBraided : BraidedCategory semionCat.carrier :=
  inferInstanceAs (BraidedCategory (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)))

attribute [local instance] semionCatBraided

/-- The graded vector spaces of `ℤ/2 × ℤ/2` extend the semion category. -/
def semionExtension : BraidedGCrossedExtension ℂ Two semionCat.carrier :=
  extensionOfHom (MonoidHom.snd Two Two) inlHom (by decide) (by decide) (by decide)

/-- The trivial lift. -/
abbrev trivialSemionLift :
    MonoidalFunctor (Discrete Two) (BraidedAutGroupoid ℂ semionCat.carrier) :=
  MonoidalFunctor.trivial (Discrete Two) (BraidedAutGroupoid ℂ semionCat.carrier)

theorem autTensorator_trivialSemionLift (g h : Two) (b : semionCat.carrier) :
    autTensorator trivialSemionLift (rfl : g * h = g * h) b = 𝟙 b :=
  (Category.comp_id _).trans rfl

/-- The pairing of the two factors: `-1` on the generators. -/
def pairSign (g a : Two) : ℂˣ := if g = genTwo ∧ a = genTwo then -1 else 1

theorem pairSign_mul_right (g a b : Two) : pairSign g (a * b) = pairSign g a * pairSign g b := by
  rcases eq_one_or_eq_genTwo g with rfl | rfl <;> rcases eq_one_or_eq_genTwo a with rfl | rfl <;>
    rcases eq_one_or_eq_genTwo b with rfl | rfl <;>
      simp [pairSign, one_ne_genTwo, genTwo_mul_genTwo]

theorem pairSign_mul_left (g h a : Two) : pairSign (g * h) a = pairSign g a * pairSign h a := by
  rcases eq_one_or_eq_genTwo g with rfl | rfl <;> rcases eq_one_or_eq_genTwo h with rfl | rfl <;>
    rcases eq_one_or_eq_genTwo a with rfl | rfl <;>
      simp [pairSign, one_ne_genTwo, genTwo_mul_genTwo]

theorem pairSign_one_right (g : Two) : pairSign g 1 = 1 := if_neg fun h => one_ne_genTwo h.2

/-- The object `b` in the extension. -/
abbrev inclObj (b : semionCat.carrier) : VecG ℂ (mulAbelianCocycles₃.toCocycle totalCocycle) :=
  (pushOfHom (MonoidHom.snd Two Two) inlHom).obj b

/-- A function of the degree as an automorphism of an object in the extension. -/
def scaleIso (χ : Two → ℂˣ) (b : semionCat.carrier) : inclObj b ≅ inclObj b :=
  monoIso (Equiv.refl _) (Obj.DegPreserving.refl (inclObj b))
    fun i => χ ((inclObj b).deg i).1

/-- These automorphisms are natural. -/
theorem scaleIso_naturality (χ : Two → ℂˣ) {b b' : semionCat.carrier} (f : b ⟶ b') :
    (pushOfHom (MonoidHom.snd Two Two) inlHom).map f ≫ (scaleIso χ b').hom =
      (scaleIso χ b).hom ≫ (pushOfHom (MonoidHom.snd Two Two) inlHom).map f := by
  apply VecG.hom_ext
  intro i j
  simp only [scaleIso, monoIso_hom]
  erw [mat_comp_mono, mat_mono_comp]
  change mat f i j * (χ (b'.deg j) : ℂ) = (χ (b.deg i) : ℂ) * mat f i j
  by_cases h : b.deg i = b'.deg j
  · rw [h, mul_comm]
  · rw [mat_eq_zero f h, zero_mul, mul_zero]

/-- For a character they respect tensor products. -/
theorem scaleIso_tensor (χ : Two → ℂˣ) (hχ : ∀ a b, χ (a * b) = χ a * χ b)
    (X Y : VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) :
    (pushμ inlHom.toCocycleHom X Y).hom ≫ (scaleIso χ (X ⊗ Y)).hom =
      ((scaleIso χ X).hom ⊗ₘ (scaleIso χ Y).hom) ≫ (pushμ inlHom.toCocycleHom X Y).hom := by
  apply VecG.hom_ext
  rintro ⟨i, j⟩ ⟨i', j'⟩
  erw [mat_pushμ_hom_comp, mat_comp_pushμ_hom]
  change (if (i, j) = (i', j') then (χ (X.deg i * Y.deg j) : ℂ) else 0) =
    (if i = i' then (χ (X.deg i) : ℂ) else 0) * (if j = j' then (χ (Y.deg j) : ℂ) else 0)
  rw [hχ, Units.val_mul]
  by_cases h : i = i' <;> by_cases h' : j = j' <;> simp [h, h']

/-- Identification with the trivial lift by characters of the degree, one for each `g`. -/
def liftedOfPairing (χ : Two → Two → ℂˣ) (hr : ∀ g a b, χ g (a * b) = χ g a * χ g b)
    (hl : ∀ g h a, χ (g * h) a = χ g a * χ h a) : LiftedExtension trivialSemionLift where
  extension := semionExtension
  liftIso g := NatIso.ofComponents
    (fun b => (semionExtension.total.crossed.grading.component 1).isoMk (scaleIso (χ g) b))
    (fun f => ObjectProperty.hom_ext _ (scaleIso_naturality (χ g) f))
  liftIso_monoidal g :=
    { unit := ObjectProperty.hom_ext _ (by
        have h1 : χ g 1 = 1 := mul_left_cancel (a := χ g 1) (by rw [← hr, mul_one, mul_one])
        change (𝟙 _ ≫ (pushε inlHom.toCocycleHom).hom) ≫ (scaleIso (χ g) (𝟙_ _)).hom =
          (pushε inlHom.toCocycleHom).hom ≫ 𝟙 (inclObj (𝟙_ semionCat.carrier))
        have h2 : (scaleIso (χ g) (𝟙_ semionCat.carrier)).hom = 𝟙 _ :=
          (mono_refl_eq_id_iff _ _).2 fun _ => congrArg Units.val h1
        rw [h2]
        simp)
      tensor := fun X Y => ObjectProperty.hom_ext _ (by
        change (𝟙 _ ≫ (pushμ inlHom.toCocycleHom X Y).hom) ≫ (scaleIso (χ g) (X ⊗ Y)).hom =
          ((scaleIso (χ g) X).hom ⊗ₘ (scaleIso (χ g) Y).hom) ≫
            (pushμ inlHom.toCocycleHom X Y).hom ≫ 𝟙 (inclObj (X ⊗ Y))
        exact ((congrArg (· ≫ _) (Category.id_comp _)).trans
          (scaleIso_tensor (χ g) (hr g) X Y)).trans
            (congrArg (_ ≫ ·) (Category.comp_id _).symm)) }
  liftIso_γ g h b := by
    rw [autTensorator_trivialSemionLift]
    change 𝟙 _ ≫ (scaleIso (χ (g * h)) b).hom = (scaleIso (χ h) b).hom ≫
      (scaleIso (χ g) b).hom ≫ 𝟙 (inclObj b)
    refine (Category.id_comp _).trans (Eq.trans ?_
      (congrArg ((scaleIso (χ h) b).hom ≫ ·) (Category.comp_id _).symm))
    simp only [scaleIso, monoIso_hom]
    rw [mono_comp_mono]
    refine mono_congr (fun _ => rfl) fun i => ?_
    change (χ (g * h) (b.deg i) : ℂ) = (χ h (b.deg i) : ℂ) * (χ g (b.deg i) : ℂ)
    rw [hl, Units.val_mul, mul_comm]

/-- The extension identified with the trivial lift by identities. -/
def plainLifted : LiftedExtension trivialSemionLift :=
  liftedOfPairing (fun _ _ => 1) (fun _ _ _ => (one_mul 1).symm) fun _ _ _ => (one_mul 1).symm

/-- The extension identified with the trivial lift by the sign of the degree. -/
def signedLifted : LiftedExtension trivialSemionLift :=
  liftedOfPairing pairSign pairSign_mul_right pairSign_mul_left

theorem plainLifted_extension : plainLifted.extension = signedLifted.extension := rfl

/-- A monoidal functor carries a self-pairing with trivial associator to one. -/
theorem selfPairing_map {C D : Type*} [Category C] [MonoidalCategory C] [Category D]
    [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {X : C} (p : X ⊗ X ⟶ 𝟙_ C)
    (hp : p ▷ X ≫ (λ_ X).hom = (α_ X X X).hom ≫ X ◁ p ≫ (ρ_ X).hom) :
    (μ F X X ≫ F.map p ≫ η F) ▷ F.obj X ≫ (λ_ (F.obj X)).hom =
      (α_ (F.obj X) (F.obj X) (F.obj X)).hom ≫ F.obj X ◁ (μ F X X ≫ F.map p ≫ η F) ≫
        (ρ_ (F.obj X)).hom := by
  have h := congrArg (fun f => μ F X X ▷ F.obj X ≫ μ F (X ⊗ X) X ≫ F.map f) hp
  simp only [Functor.map_comp, Functor.LaxMonoidal.associativity_assoc] at h
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simpa [Functor.LaxMonoidal.left_unitality, Functor.LaxMonoidal.right_unitality] using h

/-- **The lift identification is part of the data.** -/
theorem plainLifted_not_isEquivalent : ¬ plainLifted.IsEquivalent signedLifted := by
  rintro ⟨F, hF, θ, -, hθ⟩
  let W := mulAbelianCocycles₃.toCocycle totalCocycle
  let F' : VecG ℂ W ⥤ VecG ℂ W := F.functor
  let _ : F'.Monoidal := F.monoidal
  have : F'.Additive := F.isTensorFunctor.1
  let c : VecG ℂ (mulAbelianCocycles₃.toCocycle semion) :=
    single ℂ (mulAbelianCocycles₃.toCocycle semion) genTwo
  let Y : VecG ℂ W := (pushOfHom (MonoidHom.snd Two Two) inlHom).obj c
  let X : VecG ℂ W := single ℂ W ((1 : Two), genTwo)
  let t : F'.obj Y ≅ Y := θ.app c
  let ηg : F'.obj Y ⟶ F'.obj Y := (F.η genTwo).hom.app Y
  let η₁ : F'.obj X ⟶ F'.obj X := (F.η 1).hom.app X
  -- the lift clause
  have hη : ηg = -𝟙 _ := by
    have h : F'.map (scaleIso (fun _ => 1) c).hom ≫ t.hom =
        ηg ≫ t.hom ≫ (scaleIso (pairSign genTwo) c).hom := hθ genTwo c
    have h1 : (scaleIso (fun _ => 1) c).hom = 𝟙 Y :=
      (mono_refl_eq_id_iff Y _).2 fun _ => Units.val_one
    have h2 : (scaleIso (pairSign genTwo) c).hom = -𝟙 Y := by
      apply VecG.hom_ext
      rintro ⟨⟩ ⟨⟩
      change ((pairSign genTwo genTwo : ℂˣ) : ℂ) = -(1 : ℂ)
      simp [pairSign]
    rw [h1, h2, CategoryTheory.Functor.map_id, Category.id_comp, Preadditive.comp_neg,
      Category.comp_id, Preadditive.comp_neg] at h
    rw [← cancel_mono t.hom, Preadditive.neg_comp, Category.id_comp]
    exact neg_eq_iff_eq_neg.1 h.symm
  -- translations by `1` are carried along identically
  have h₁ : η₁ = 𝟙 _ := by
    have key : ∀ m : Two, m = 1 → (F.η m).hom.app X = (F.η 1).hom.app X := by
      rintro m rfl
      rfl
    have h : η₁ ≫ η₁ ≫ 𝟙 _ = F'.map (𝟙 X) ≫ η₁ :=
      (F.η_γ 1 1 X).trans (congrArg (F'.map (𝟙 X) ≫ ·) (key (1 * 1) (one_mul 1)))
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
    have : IsIso η₁ := ((F.η 1).app X).isIso_hom
    rw [← cancel_epi η₁, h, Category.comp_id]
  have hbg : F'.map (β_ X Y).hom ≫ δ F' Y X ≫ ηg ▷ F'.obj X =
      δ F' X Y ≫ (β_ (F'.obj X) (F'.obj Y)).hom := F.map_braiding genTwo X (fun _ => rfl) Y
  have hb1 : F'.map (β_ Y X).hom ≫ δ F' X Y ≫ η₁ ▷ F'.obj Y =
      δ F' Y X ≫ (β_ (F'.obj Y) (F'.obj X)).hom := F.map_braiding 1 Y (fun _ => rfl) X
  rw [hη, ← neg_one_smul ℂ (𝟙 _), MonoidalLinear.smul_whiskerRight] at hbg
  simp only [id_whiskerRight, neg_one_smul] at hbg
  rw [h₁, id_whiskerRight, Category.comp_id] at hb1
  have hsrc : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ := by
    rw [double_braiding_eq]
    refine (mono_refl_eq_id_iff (X ⊗ Y) _).2 ?_
    rintro ⟨⟨⟩, ⟨⟩⟩
    change ((semion.1.2 1 genTwo * semion.1.2 genTwo 1 : ℂˣ) : ℂ) = 1
    simp [semion_braid, one_ne_genTwo]
  have hdd : (β_ (F'.obj X) (F'.obj Y)).hom ≫ (β_ (F'.obj Y) (F'.obj X)).hom = -𝟙 _ := by
    rw [← cancel_epi (δ F' X Y), ← reassoc_of% hbg, Preadditive.neg_comp, Category.id_comp,
      Preadditive.comp_neg, Preadditive.comp_neg, ← hb1, ← F'.map_comp_assoc, hsrc,
      CategoryTheory.Functor.map_id, Category.id_comp, Preadditive.comp_neg, Category.comp_id]
  obtain ⟨j, hj⟩ := exists_deg_eq_of_iso t PUnit.unit
  have hd : ∀ i, ((F'.obj X).deg i).1 = genTwo := fun i => by
    rcases eq_one_or_eq_genTwo ((F'.obj X).deg i).1 with hi | hi
    · exfalso
      have h := congrArg (fun f => mat f (i, j) (i, j)) hdd
      rw [double_braiding_eq] at hdd
      replace h := congrArg (fun f => mat f (i, j) (i, j)) hdd
      erw [mat_mono_apply, mat_neg_apply, mat_id_apply_self, if_pos rfl] at h
      change ((semion.1.2 ((F'.obj X).deg i).1 ((F'.obj Y).deg j).1 *
        semion.1.2 ((F'.obj Y).deg j).1 ((F'.obj X).deg i).1 : ℂˣ) : ℂ) = -1 at h
      rw [hi] at h
      norm_num [semion_braid, one_ne_genTwo] at h
    · exact hi
  -- the associator of `X` is carried along
  let p : X ⊗ X ≅ 𝟙_ (VecG ℂ W) :=
    monoIso (Equiv.prodPUnit PUnit) (fun _ =>
      (by decide : (1 : Two × Two) = ((1 : Two), genTwo) * ((1 : Two), genTwo))) fun _ => 1
  have hp : p.hom ▷ X ≫ (λ_ X).hom = (α_ X X X).hom ≫ X ◁ p.hom ≫ (ρ_ X).hom := by
    apply VecG.hom_ext
    rintro ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩ ⟨⟩
    change mat (p.hom ▷ X ≫ (VecG.leftUnitor X).hom) _ _ =
      mat ((VecG.associator X X X).hom ≫ X ◁ p.hom ≫ (VecG.rightUnitor X).hom) _ _
    simp only [VecG.associator, VecG.leftUnitor, VecG.rightUnitor, monoIso_hom, mat_comp_mono,
      mat_mono_comp]
    erw [mat_whiskerRight]
    simp [p, W, totalCocycle, mulAbelianCocycles₃.toCocycle_apply,
      mulAbelianCocycles₃.comap, semion, one_ne_genTwo, X]
  let Z : VecG ℂ W := F'.obj X
  let q : Z ⊗ Z ≅ 𝟙_ (VecG ℂ W) :=
    Functor.Monoidal.μIso F' X X ≪≫ F'.mapIso p ≪≫ (Functor.Monoidal.εIso F').symm
  have hq : q.hom ▷ Z ≫ (λ_ Z).hom = (α_ Z Z Z).hom ≫ Z ◁ q.hom ≫ (ρ_ Z).hom := by
    simpa [q, Z] using selfPairing_map F' p.hom hp
  have key : ∀ i i' i'' l : Z.ι, (if i'' = l then mat q.hom (i, i') PUnit.unit else 0) =
      if i = l then -mat q.hom (i', i'') PUnit.unit else 0 := fun i i' i'' l => by
    have h := congrArg (fun f => mat f ((i, i'), i'') l) hq
    change mat (q.hom ▷ Z ≫ (VecG.leftUnitor Z).hom) ((i, i'), i'') l =
      mat ((VecG.associator Z Z Z).hom ≫ Z ◁ q.hom ≫ (VecG.rightUnitor Z).hom) ((i, i'), i'') l
      at h
    simp only [VecG.associator, VecG.leftUnitor, VecG.rightUnitor, monoIso_hom, mat_comp_mono,
      mat_mono_comp] at h
    erw [mat_whiskerRight, mat_whiskerLeft] at h
    simp [W, totalCocycle, mulAbelianCocycles₃.toCocycle_apply, mulAbelianCocycles₃.comap,
      semion, one_ne_genTwo, hd, Z] at h
    exact h
  have h0 : ∀ i i' : Z.ι, mat q.hom (i, i') PUnit.unit = 0 := fun i i' => by
    by_cases h : i = i'
    · subst h
      have h := key i i i i
      rw [if_pos rfl, if_pos rfl] at h
      exact self_eq_neg.1 h
    · simpa [h] using key i i' i' i'
  have h1 := congrArg (fun f => mat f PUnit.unit PUnit.unit) q.inv_hom_id
  rw [mat_comp_apply, mat_id_apply_self] at h1
  refine zero_ne_one ((Finset.sum_eq_zero fun r _ => ?_).symm.trans h1)
  exact mul_eq_zero_of_right _ (h0 r.1 r.2)

/-- Two lifted extensions with one underlying extension need not be equivalent. -/
theorem exists_not_isEquivalent_of_extension_eq :
    ∃ (C : FinTensorCat.{0, 0, 1} ℂ) (_ : BraidedCategory C.carrier) (G : Type) (_ : Group G)
      (L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid ℂ C.carrier))
      (E E' : LiftedExtension L), E.extension = E'.extension ∧ ¬ E.IsEquivalent E' :=
  ⟨semionCat, semionCatBraided, Two, inferInstance, _, plainLifted, signedLifted,
    plainLifted_extension, plainLifted_not_isEquivalent⟩

end TensorCat.SemionLift

end
