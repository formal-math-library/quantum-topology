import Canon.CategoryTheory.Monoidal.Fusion.GroupAction
import Mathlib.RepresentationTheory.FDRep
import Mathlib.CategoryTheory.Action.Monoidal

noncomputable section

namespace InversionActionModel

open CategoryTheory MonoidalCategory

/-- `ℤ/3`, written multiplicatively. -/
abbrev Z3 := Multiplicative (ZMod 3)

/-- `ℤ/2`, written multiplicatively. -/
abbrev Z2 := Multiplicative (ZMod 2)

/-- The field `𝔽₇`, which contains the cube roots of unity `1, 2, 4`. -/
abbrev F7 := ZMod 7

/-- `7` is prime. -/
instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Restriction along a group endomorphism is strict monoidal (identity components). -/
def resCoreMonoidal {V : Type*} [Category V] [MonoidalCategory V] {A : Type*} [Monoid A]
    (f : A →* A) : (Action.res V f).CoreMonoidal where
  εIso := Action.mkIso (Iso.refl _)
  μIso _ _ := Action.mkIso (Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm
  μIso_hom_natural_left _ _ := by
    ext; simp [Action.mkIso]; exact (Category.comp_id _).trans (Category.id_comp _).symm
  μIso_hom_natural_right _ _ := by
    ext; simp [Action.mkIso]; exact (Category.comp_id _).trans (Category.id_comp _).symm
  associativity _ _ _ := by
    ext; simp [Action.mkIso]
    erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).symm
  left_unitality _ := by
    ext; simp [Action.mkIso]; erw [id_whiskerRight, Category.id_comp, Category.id_comp]; rfl
  right_unitality _ := by
    ext; simp [Action.mkIso]; erw [whiskerLeft_id, Category.id_comp, Category.id_comp]; rfl

/-- Restriction along an automorphism `σ` of `ℤ/3`, as an object of `Aut⊗(Rep_{𝔽₇}(ℤ/3))`. -/
def resAut (σ : Z3 ≃* Z3) : TensorAutoequivalence F7 (FDRep F7 Z3) where
  toFunctor := Action.res _ (σ : Z3 →* Z3)
  monoidal := (resCoreMonoidal _).toMonoidal
  isEquivalence := (Action.resEquiv _ σ).isEquivalence_functor

/-- The tensor autoequivalence of `Rep_{𝔽₇}(ℤ/3)` given by restriction along the inversion
`a ↦ a⁻¹` of `ℤ/3`: conjugation by a transposition of `S₃` on `Rep(A₃)`. -/
def invRes : TensorAutoequivalence F7 (FDRep F7 Z3) := resAut (MulEquiv.inv Z3)

/-- `2 ^ a` in `𝔽₇` is a character of `ℤ/3`. -/
lemma two_pow_val_add (a b : ZMod 3) :
    (2 : F7) ^ (a + b).val = 2 ^ a.val * 2 ^ b.val := by
  revert a b; decide

/-- The character `a ↦ 2 ^ a` of `ℤ/3` over `𝔽₇` (`2` is a primitive cube root of unity). -/
def characterRep : Representation F7 Z3 F7 where
  toFun a := (2 : F7) ^ (Multiplicative.toAdd a).val • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by
    ext
    simp only [toAdd_mul, two_pow_val_add, Module.End.mul_apply, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq, smul_eq_mul]
    ring

/-- The one-dimensional representation of `ℤ/3` on which the generator acts by `2`. -/
abbrev character : FDRep F7 Z3 := FDRep.of characterRep

/-- The generator of `ℤ/3`. -/
abbrev gen : Z3 := Multiplicative.ofAdd 1

/-- `invRes` sends the character `a ↦ 2 ^ a` to the non-isomorphic character `a ↦ 4 ^ a`. -/
theorem invRes_obj_character_not_iso :
    IsEmpty (invRes.toFunctor.obj character ≅ character) := by
  refine ⟨fun i => ?_⟩
  have h := congrArg (fun f => f 1) (FDRep.Iso.conj_ρ i gen)
  have h4 : (FDRep.ρ (invRes.toFunctor.obj character) gen) = (4 : F7) • LinearMap.id := rfl
  rw [h4] at h
  simp [LinearEquiv.conj_apply, characterRep] at h
  exact absurd h (by decide)

/-- The automorphism `σ_g` of `ℤ/3` by which `g ∈ ℤ/2` acts: `σ_1 = id`, and the
inversion `a ↦ a⁻¹` for the generator. -/
def invSigma (g : Z2) : Z3 ≃* Z3 := if g = 1 then MulEquiv.refl Z3 else MulEquiv.inv Z3

/-- `σ_{gh} = σ_h ∘ σ_g`. -/
lemma invSigma_mul (g h : Z2) (a : Z3) : invSigma (g * h) a = invSigma h (invSigma g a) := by
  unfold invSigma
  revert g h a
  decide

/-- `σ_1 = id`. -/
lemma invSigma_one (a : Z3) : invSigma 1 a = a := by simp [invSigma]

/-- `T_g`, restriction along `σ_g`. -/
abbrev invT (g : Z2) : TensorAutoequivalence F7 (FDRep F7 Z3) := resAut (invSigma g)

/-- `T_g ∘ T_h ≅ T_{gh}`, identity on underlying spaces. -/
def invMuNat (g h : Z2) :
    (invT h).toFunctor ⋙ (invT g).toFunctor ≅ (invT (g * h)).toFunctor :=
  NatIso.ofComponents (fun M => Action.mkIso (Iso.refl M.V) fun a => by
    change Action.ρ M (invSigma h (invSigma g a)) ≫ 𝟙 _ = 𝟙 _ ≫ Action.ρ M (invSigma (g * h) a)
    rw [invSigma_mul, Category.comp_id, Category.id_comp])
    fun f => Action.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- `𝟭 ≅ T_1`, identity on underlying spaces. -/
def invEpsNat : 𝟭 (FDRep F7 Z3) ≅ (invT 1).toFunctor :=
  NatIso.ofComponents (fun M => Action.mkIso (Iso.refl M.V) fun a => by
    change Action.ρ M a ≫ 𝟙 _ = 𝟙 _ ≫ Action.ρ M (invSigma 1 a)
    rw [invSigma_one, Category.comp_id, Category.id_comp])
    fun f => Action.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The components of `T_g ∘ T_h ≅ T_{gh}` have identity underlying maps. -/
lemma invMuNat_hom_app_hom (g h : Z2) (M : FDRep F7 Z3) :
    ((invMuNat g h).hom.app M).hom = 𝟙 M.V := rfl

/-- The components of `𝟭 ≅ T_1` have identity underlying maps. -/
lemma invEpsNat_hom_app_hom (M : FDRep F7 Z3) : (invEpsNat.hom.app M).hom = 𝟙 M.V := rfl

/-- `μ` of `T_g` has identity underlying map. -/
lemma invT_μ_hom (g : Z2) (X Y : FDRep F7 Z3) :
    (Functor.LaxMonoidal.μ (invT g).toFunctor X Y).hom = 𝟙 _ := rfl

/-- `ε` of `T_g` has identity underlying map. -/
lemma invT_ε_hom (g : Z2) : (Functor.LaxMonoidal.ε (invT g).toFunctor).hom = 𝟙 _ := rfl

/-- `T_g` is the identity on underlying maps. -/
lemma invT_map_hom (g : Z2) {X Y : FDRep F7 Z3} (f : X ⟶ Y) :
    ((invT g).toFunctor.map f).hom = f.hom := rfl

/-- `invMuNat` is monoidal. -/
instance invMuNat_isMonoidal (g h : Z2) : NatTrans.IsMonoidal (invMuNat g h).hom where
  unit := by
    apply Action.hom_ext
    simp only [Action.comp_hom, Functor.LaxMonoidal.comp_ε, invT_ε_hom, invT_map_hom,
      invMuNat_hom_app_hom]
    rfl
  tensor X Y := by
    apply Action.hom_ext
    simp only [Action.comp_hom, Action.tensorHom_hom, Functor.LaxMonoidal.comp_μ, invT_μ_hom,
      invT_map_hom, invMuNat_hom_app_hom]
    erw [id_tensorHom_id]
    rfl

/-- `invEpsNat` is monoidal. -/
instance invEpsNat_isMonoidal : NatTrans.IsMonoidal invEpsNat.hom where
  unit := by
    apply Action.hom_ext
    simp only [Action.comp_hom, invT_ε_hom, invEpsNat_hom_app_hom]
    rfl
  tensor X Y := by
    apply Action.hom_ext
    simp only [Action.comp_hom, Action.tensorHom_hom, invT_μ_hom, invEpsNat_hom_app_hom,
      Functor.LaxMonoidal.id_μ, Action.id_hom]
    erw [id_tensorHom_id]
    rfl

/-- Components of `F ◁ β` in `Aut⊗`. -/
lemma aut_whiskerLeft_app (F : TensorAutoequivalence F7 (FDRep F7 Z3))
    {G G' : TensorAutoequivalence F7 (FDRep F7 Z3)} (β : G ⟶ G') (M : FDRep F7 Z3) :
    (F ◁ β).iso.hom.app M = F.toFunctor.map (β.iso.hom.app M) := rfl

/-- Components of `α ▷ G` in `Aut⊗`. -/
lemma aut_whiskerRight_app {F F' : TensorAutoequivalence F7 (FDRep F7 Z3)} (α : F ⟶ F')
    (G : TensorAutoequivalence F7 (FDRep F7 Z3)) (M : FDRep F7 Z3) :
    (α ▷ G).iso.hom.app M = α.iso.hom.app (G.toFunctor.obj M) := rfl

/-- Components of the associator of `Aut⊗`. -/
lemma aut_associator_app (F G H : TensorAutoequivalence F7 (FDRep F7 Z3)) (M : FDRep F7 Z3) :
    (α_ F G H).hom.iso.hom.app M = 𝟙 _ := rfl

/-- Components of the left unitor of `Aut⊗`. -/
lemma aut_leftUnitor_app (F : TensorAutoequivalence F7 (FDRep F7 Z3)) (M : FDRep F7 Z3) :
    (λ_ F).hom.iso.hom.app M = 𝟙 _ := rfl

/-- Components of the right unitor of `Aut⊗`. -/
lemma aut_rightUnitor_app (F : TensorAutoequivalence F7 (FDRep F7 Z3)) (M : FDRep F7 Z3) :
    (ρ_ F).hom.iso.hom.app M = 𝟙 _ := rfl

/-- The functor `g ↦ T_g`. -/
abbrev invFunctor : Discrete Z2 ⥤ TensorAutoequivalence F7 (FDRep F7 Z3) := Discrete.functor invT

/-- The images of the morphisms of `Cat(ℤ/2)` have identity components. -/
lemma invFunctor_map_app_hom {a b : Discrete Z2} (f : a ⟶ b) (M : FDRep F7 Z3) :
    ((invFunctor.map f).iso.hom.app M).hom = 𝟙 _ := by
  rcases a with ⟨a⟩
  rcases b with ⟨b⟩
  obtain rfl : a = b := Discrete.eq_of_hom f
  rw [Subsingleton.elim f (𝟙 _), CategoryTheory.Functor.map_id]
  rfl

/-- `T_g` is the identity on underlying maps. -/
lemma invFunctor_obj_map_hom (X : Discrete Z2) {M N : FDRep F7 Z3} (f : M ⟶ N) :
    ((invFunctor.obj X).toFunctor.map f).hom = f.hom := rfl

/-- The monoidal structure of `g ↦ T_g`: `μ` and `ε` have identity components (the
`NatTrans.IsMonoidal` instances are passed explicitly to `TensorAutoequivalence.isoMk`). -/
def invFunctorCoreMonoidal : invFunctor.CoreMonoidal where
  εIso := @TensorAutoequivalence.isoMk _ _ _ _ _ _ _ _ _ invEpsNat invEpsNat_isMonoidal
  μIso X Y := @TensorAutoequivalence.isoMk _ _ _ _ _ _ _ _ _ (invMuNat X.as Y.as)
    (invMuNat_isMonoidal X.as Y.as)
  μIso_hom_natural_left f X := by
    refine TensorAutoequivalence.hom_ext fun M => Action.hom_ext _ _ ?_
    simp only [TensorAutoequivalence.comp_iso_hom_app, Action.comp_hom, aut_whiskerRight_app,
      invFunctor_map_app_hom]
    rfl
  μIso_hom_natural_right X f := by
    refine TensorAutoequivalence.hom_ext fun M => Action.hom_ext _ _ ?_
    simp only [TensorAutoequivalence.comp_iso_hom_app, Action.comp_hom, aut_whiskerLeft_app,
      invFunctor_map_app_hom, invFunctor_obj_map_hom]
    rfl
  associativity X Y Z := by
    refine TensorAutoequivalence.hom_ext fun M => Action.hom_ext _ _ ?_
    simp only [TensorAutoequivalence.comp_iso_hom_app, Action.comp_hom, aut_whiskerLeft_app,
      aut_whiskerRight_app, aut_associator_app, invFunctor_map_app_hom, invFunctor_obj_map_hom,
      Action.id_hom]
    rfl
  left_unitality X := by
    refine TensorAutoequivalence.hom_ext fun M => Action.hom_ext _ _ ?_
    simp only [TensorAutoequivalence.comp_iso_hom_app, Action.comp_hom, aut_whiskerRight_app,
      aut_leftUnitor_app, invFunctor_map_app_hom, Action.id_hom]
    rfl
  right_unitality X := by
    refine TensorAutoequivalence.hom_ext fun M => Action.hom_ext _ _ ?_
    simp only [TensorAutoequivalence.comp_iso_hom_app, Action.comp_hom, aut_whiskerLeft_app,
      aut_rightUnitor_app, invFunctor_map_app_hom, invFunctor_obj_map_hom, Action.id_hom]
    rfl

end InversionActionModel
