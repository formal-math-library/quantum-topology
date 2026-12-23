import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Braided functors that differ only in a tensor isomorphism

For a field `K` and a unit `u` of `K`, the braided functor `TensorCat.twistedUnitFunctor K u`
goes from the group `{1, -1}` of units of `ℤ`, seen as a discrete braided category, to the
category of `K`-modules.  It sends both objects to the unit object `K`, and its tensor
isomorphism `K ⊗ K ≅ K` is the multiplication of `K`, followed at the pair `(-1, -1)` by
multiplication by `u`.  All these functors have the same underlying functor
(`TensorCat.twistedUnitFunctorIso`).  If a monoidal functor followed by a monoidal natural
isomorphism carries `twistedUnitFunctor K 1` to `twistedUnitFunctor K w`, then `w` is the
inverse of a square of `K` (`TensorCat.exists_mul_self_of_isMonoidal_twistedUnitFunctor`).
Over the field `ℂ(X)` of rational functions the unit `X` is no such inverse, its degree being
odd, so no monoidal functor carries `twistedUnitFunctor ℂ(X) 1` to `twistedUnitFunctor ℂ(X) X`
up to a monoidal natural isomorphism (`TensorCat.not_isMonoidal_twistedUnitFunctor_X`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (K : Type) [Field K]

/-- The symmetric `2`-cocycle on the group `{1, -1}` with values in the units of `K` whose
only value different from `1` is `u`, at the pair `(-1, -1)`. -/
def twistedUnitCocycle (u : Kˣ) (a b : ℤˣ) : Kˣ :=
  if a = -1 ∧ b = -1 then u else 1

variable {K}

/-- The function `twistedUnitCocycle K u` satisfies the `2`-cocycle identity. -/
theorem twistedUnitCocycle_assoc (u : Kˣ) (a b c : ℤˣ) :
    twistedUnitCocycle K u a b * twistedUnitCocycle K u (a * b) c =
      twistedUnitCocycle K u b c * twistedUnitCocycle K u a (b * c) := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;> simp [twistedUnitCocycle]

/-- The cocycle `twistedUnitCocycle K u` is symmetric. -/
theorem twistedUnitCocycle_comm (u : Kˣ) (a b : ℤˣ) :
    twistedUnitCocycle K u a b = twistedUnitCocycle K u b a := by
  simp [twistedUnitCocycle, and_comm]

/-- The cocycle `twistedUnitCocycle K u` takes the value `1` when its first argument is `1`. -/
theorem twistedUnitCocycle_one_left (u : Kˣ) (a : ℤˣ) : twistedUnitCocycle K u 1 a = 1 := by
  simp [twistedUnitCocycle]

/-- The cocycle `twistedUnitCocycle K u` takes the value `1` when its second argument is `1`. -/
theorem twistedUnitCocycle_one_right (u : Kˣ) (a : ℤˣ) : twistedUnitCocycle K u a 1 = 1 := by
  simp [twistedUnitCocycle]

/-- The cocycle `twistedUnitCocycle K 1` of the unit `1` is constant with value `1`. -/
theorem twistedUnitCocycle_one (a b : ℤˣ) : twistedUnitCocycle K 1 a b = 1 := by
  simp [twistedUnitCocycle]

/-- The value of `twistedUnitCocycle K u` at the pair `(-1, -1)` is `u`. -/
theorem twistedUnitCocycle_neg_one_neg_one (u : Kˣ) :
    twistedUnitCocycle K u (-1) (-1) = u := by
  simp [twistedUnitCocycle]

noncomputable section

/-- Multiplication by a unit of `K`, as an automorphism of the unit object of the category of
`K`-modules. -/
def unitScalarIso (c : Kˣ) : 𝟙_ (ModuleCat.{0} K) ≅ 𝟙_ (ModuleCat.{0} K) where
  hom := (c : K) • 𝟙 _
  inv := ((c⁻¹ : Kˣ) : K) • 𝟙 _
  hom_inv_id := by simp [smul_smul]
  inv_hom_id := by simp [smul_smul]

variable (K) in
/-- The functor from the discrete category on the group `{1, -1}` to `K`-modules that is
constant at the unit object `K`.  Its braided structure depends on the unit `u`: the tensor
isomorphism `K ⊗ K ≅ K` is the multiplication, followed at `(-1, -1)` by multiplication by
`u`. -/
def twistedUnitFunctor (_u : Kˣ) : Discrete ℤˣ ⥤ ModuleCat.{0} K :=
  (Functor.const _).obj (𝟙_ _)

/-- The functor `twistedUnitFunctor K u` sends every object to the unit object of the category of
`K`-modules. -/
@[simp]
theorem twistedUnitFunctor_obj (u : Kˣ) (a : Discrete ℤˣ) :
    (twistedUnitFunctor K u).obj a = 𝟙_ (ModuleCat.{0} K) :=
  rfl

/-- The functor `twistedUnitFunctor K u` sends every morphism to an identity. -/
@[simp]
theorem twistedUnitFunctor_map (u : Kˣ) {a b : Discrete ℤˣ} (f : a ⟶ b) :
    (twistedUnitFunctor K u).map f = 𝟙 _ :=
  rfl

/-- The unit and tensor isomorphisms of `twistedUnitFunctor K u`. -/
def twistedUnitFunctorCoreMonoidal (u : Kˣ) : (twistedUnitFunctor K u).CoreMonoidal where
  εIso := Iso.refl _
  μIso a b := λ_ (𝟙_ _) ≪≫ unitScalarIso (twistedUnitCocycle K u a.as b.as)
  μIso_hom_natural_left := by
    rintro ⟨a⟩ ⟨b⟩ ⟨⟨h⟩⟩ ⟨c⟩
    cases h
    simp
  μIso_hom_natural_right := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨⟨h⟩⟩
    cases h
    simp
  associativity := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    simp only [twistedUnitFunctor_obj, twistedUnitFunctor_map, Iso.trans_hom, unitScalarIso,
      Category.comp_id, Linear.comp_smul, Linear.smul_comp, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, smul_smul]
    have hc : ((twistedUnitCocycle K u (a * b) c : Kˣ) : K) * (twistedUnitCocycle K u a b : Kˣ) =
        (twistedUnitCocycle K u a (b * c) : Kˣ) * (twistedUnitCocycle K u b c : Kˣ) := by
      rw [← Units.val_mul, ← Units.val_mul, mul_comm, twistedUnitCocycle_assoc, mul_comm]
    have hm : (λ_ (𝟙_ (ModuleCat.{0} K))).hom ▷ 𝟙_ (ModuleCat.{0} K) ≫
        (λ_ (𝟙_ (ModuleCat.{0} K))).hom =
        (α_ (𝟙_ (ModuleCat.{0} K)) (𝟙_ (ModuleCat.{0} K)) (𝟙_ (ModuleCat.{0} K))).hom ≫
          𝟙_ (ModuleCat.{0} K) ◁ (λ_ (𝟙_ (ModuleCat.{0} K))).hom ≫
            (λ_ (𝟙_ (ModuleCat.{0} K))).hom := by
      rw [← Category.assoc, triangle, unitors_equal]
    exact hm ▸ congrArg (· • _) hc
  left_unitality := by
    rintro ⟨a⟩
    simp only [twistedUnitFunctor_obj, twistedUnitFunctor_map, Iso.trans_hom, unitScalarIso,
      Category.comp_id, Linear.comp_smul, Iso.refl_hom, id_whiskerRight, Category.id_comp]
    rw [show (𝟙_ (Discrete ℤˣ)).as = 1 from rfl, twistedUnitCocycle_one_left, Units.val_one,
      one_smul]
  right_unitality := by
    rintro ⟨a⟩
    simp only [twistedUnitFunctor_obj, twistedUnitFunctor_map, Iso.trans_hom, unitScalarIso,
      Category.comp_id, Linear.comp_smul, Iso.refl_hom, whiskerLeft_id, Category.id_comp]
    rw [show (𝟙_ (Discrete ℤˣ)).as = 1 from rfl, twistedUnitCocycle_one_right, Units.val_one,
      one_smul, unitors_equal]

/-- The monoidal structure of `twistedUnitFunctor K u`, whose tensor isomorphism is twisted by the
cocycle `twistedUnitCocycle K u`. -/
instance twistedUnitFunctorMonoidal (u : Kˣ) : (twistedUnitFunctor K u).Monoidal :=
  (twistedUnitFunctorCoreMonoidal u).toMonoidal

/-- The tensor isomorphism of `twistedUnitFunctor K u` at the pair `(a, b)` is the left unitor
of the unit object, which is the multiplication `K ⊗ K ≅ K`, followed by multiplication by
the value of the cocycle. -/
theorem μ_twistedUnitFunctor (u : Kˣ) (a b : Discrete ℤˣ) :
    Functor.LaxMonoidal.μ (twistedUnitFunctor K u) a b =
      (λ_ (𝟙_ (ModuleCat.{0} K))).hom ≫
        (((twistedUnitCocycle K u a.as b.as : Kˣ) : K) • 𝟙 (𝟙_ (ModuleCat.{0} K))) :=
  rfl

/-- The monoidal functor `twistedUnitFunctor K u` is braided. -/
instance twistedUnitFunctorBraided (u : Kˣ) : (twistedUnitFunctor K u).Braided where
  braided := by
    rintro ⟨a⟩ ⟨b⟩
    change ((λ_ (𝟙_ (ModuleCat.{0} K))).hom ≫
        (((twistedUnitCocycle K u a b : Kˣ) : K) • 𝟙 (𝟙_ (ModuleCat.{0} K)))) ≫
          𝟙 (𝟙_ (ModuleCat.{0} K)) =
      (β_ (𝟙_ (ModuleCat.{0} K)) (𝟙_ (ModuleCat.{0} K))).hom ≫
        (λ_ (𝟙_ (ModuleCat.{0} K))).hom ≫
          (((twistedUnitCocycle K u b a : Kˣ) : K) • 𝟙 (𝟙_ (ModuleCat.{0} K)))
    rw [Category.comp_id, twistedUnitCocycle_comm u b a, ← Category.assoc]
    congr 1
    rw [unitors_equal, braiding_rightUnitor, unitors_equal]

/-- The functors `twistedUnitFunctor K u` and `twistedUnitFunctor K w` have the same
underlying functor. -/
def twistedUnitFunctorIso (u w : Kˣ) : twistedUnitFunctor K u ≅ twistedUnitFunctor K w :=
  Iso.refl _

/-- An endomorphism of the unit object of the category of `K`-modules is multiplication by
an element of `K`. -/
theorem exists_eq_smul_id_tensorUnit (v : 𝟙_ (ModuleCat.{0} K) ⟶ 𝟙_ (ModuleCat.{0} K)) :
    ∃ s : K, v = s • 𝟙 (𝟙_ (ModuleCat.{0} K)) := by
  refine ⟨v.hom (1 : K), ?_⟩
  ext
  simp

/-- The left unitor of the unit object of the category of `K`-modules is not zero: a scalar
that fixes it is `1`. -/
theorem eq_one_of_leftUnitor_eq_smul (c : K)
    (h : (λ_ (𝟙_ (ModuleCat.{0} K))).hom = c • (λ_ (𝟙_ (ModuleCat.{0} K))).hom) : c = 1 := by
  have := congrArg (fun f => f.hom ((1 : K) ⊗ₜ[K] (1 : K))) h
  simpa using this.symm

/-- If a monoidal functor `F` and a monoidal natural isomorphism carry `twistedUnitFunctor K 1`
to `twistedUnitFunctor K w`, then `w` is the inverse of a square of `K`: the isomorphism at
`-1`, compared with the unit isomorphism of `F`, is multiplication by a scalar `s`, and the
compatibility with the tensor isomorphisms at `(-1, -1)` reads `w s² = 1`. -/
theorem exists_mul_self_of_isMonoidal_twistedUnitFunctor (w : Kˣ)
    (F : ModuleCat.{0} K ⥤ ModuleCat.{0} K) [F.Monoidal]
    (e : twistedUnitFunctor K 1 ⋙ F ≅ twistedUnitFunctor K w)
    (he : NatTrans.IsMonoidal e.hom) : ∃ s : K, (w : K) * (s * s) = 1 := by
  have hunit := he.unit
  have htens := he.tensor (Discrete.mk (-1)) (Discrete.mk (-1))
  rw [Functor.LaxMonoidal.comp_ε] at hunit
  rw [Functor.LaxMonoidal.comp_μ] at htens
  set a : F.obj (𝟙_ (ModuleCat.{0} K)) ⟶ 𝟙_ (ModuleCat.{0} K) :=
    e.hom.app (Discrete.mk 1) with ha
  set b : F.obj (𝟙_ (ModuleCat.{0} K)) ⟶ 𝟙_ (ModuleCat.{0} K) :=
    e.hom.app (Discrete.mk (-1)) with hb
  have h1 : Functor.LaxMonoidal.ε F ≫ a = 𝟙 (𝟙_ (ModuleCat.{0} K)) := by
    have h : (Functor.LaxMonoidal.ε F ≫ F.map (𝟙 (𝟙_ (ModuleCat.{0} K)))) ≫ a =
        𝟙 (𝟙_ (ModuleCat.{0} K)) := hunit
    rwa [F.map_id, Category.comp_id] at h
  have h2 : (Functor.LaxMonoidal.μ F (𝟙_ (ModuleCat.{0} K)) (𝟙_ (ModuleCat.{0} K)) ≫
      F.map ((λ_ (𝟙_ (ModuleCat.{0} K))).hom ≫
        (((twistedUnitCocycle K 1 (-1) (-1) : Kˣ) : K) • 𝟙 (𝟙_ (ModuleCat.{0} K))))) ≫ a =
      (b ⊗ₘ b) ≫ (λ_ (𝟙_ (ModuleCat.{0} K))).hom ≫
        (((twistedUnitCocycle K w (-1) (-1) : Kˣ) : K) • 𝟙 (𝟙_ (ModuleCat.{0} K))) := htens
  rw [twistedUnitCocycle_one, twistedUnitCocycle_neg_one_neg_one, Units.val_one, one_smul,
    Category.comp_id] at h2
  have h3 : Functor.LaxMonoidal.μ F (𝟙_ (ModuleCat.{0} K)) (𝟙_ (ModuleCat.{0} K)) ≫
      F.map (λ_ (𝟙_ (ModuleCat.{0} K))).hom =
        Functor.OplaxMonoidal.η F ▷ F.obj (𝟙_ (ModuleCat.{0} K)) ≫
          (λ_ (F.obj (𝟙_ (ModuleCat.{0} K)))).hom := by
    rw [Functor.LaxMonoidal.left_unitality F, ← Category.assoc (Functor.OplaxMonoidal.η F ▷ _),
      Functor.Monoidal.whiskerRight_η_ε, Category.id_comp]
  have ha' : a = Functor.OplaxMonoidal.η F := by
    calc a = (Functor.OplaxMonoidal.η F ≫ Functor.LaxMonoidal.ε F) ≫ a := by
          rw [Functor.Monoidal.η_ε, Category.id_comp]
      _ = Functor.OplaxMonoidal.η F := by rw [Category.assoc, h1, Category.comp_id]
  obtain ⟨s, hs⟩ := exists_eq_smul_id_tensorUnit (Functor.LaxMonoidal.ε F ≫ b)
  have hb' : b = a ≫ (s • 𝟙 (𝟙_ (ModuleCat.{0} K))) := by
    rw [← hs, ha', ← Category.assoc, Functor.Monoidal.η_ε, Category.id_comp]
  rw [h3, Category.assoc, ← leftUnitor_naturality, ← Category.assoc, ← tensorHom_def, ← ha',
    hb', ← tensorHom_comp_tensorHom, Category.assoc] at h2
  have : IsIso a := ⟨⟨Functor.LaxMonoidal.ε F, by rw [ha', Functor.Monoidal.η_ε], h1⟩⟩
  have h4 := (cancel_epi (a ⊗ₘ a)).1 h2
  simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Category.comp_id, smul_smul] at h4
  exact ⟨s, eq_one_of_leftUnitor_eq_smul _ h4⟩

/-- In the field of rational functions over `ℂ`, the variable `X` is not the inverse of a
square: the degree of `X s²` is odd. -/
theorem ratFunc_X_mul_self_ne_one (s : RatFunc ℂ) : (RatFunc.X : RatFunc ℂ) * (s * s) ≠ 1 := by
  intro h
  have hs : s ≠ 0 := by
    rintro rfl
    simp at h
  have hd := congrArg RatFunc.intDegree h
  rw [RatFunc.intDegree_mul RatFunc.X_ne_zero (mul_ne_zero hs hs), RatFunc.intDegree_mul hs hs,
    RatFunc.intDegree_X, RatFunc.intDegree_one] at hd
  omega

/-- Over the field `ℂ(X)`, no monoidal functor carries `twistedUnitFunctor ℂ(X) 1` to
`twistedUnitFunctor ℂ(X) X` up to a monoidal natural isomorphism. -/
theorem not_isMonoidal_twistedUnitFunctor_X
    (F : ModuleCat.{0} (RatFunc ℂ) ⥤ ModuleCat.{0} (RatFunc ℂ)) [F.Monoidal]
    (e : twistedUnitFunctor (RatFunc ℂ) 1 ⋙ F ≅
      twistedUnitFunctor (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) :
    ¬ NatTrans.IsMonoidal e.hom := fun he => by
  obtain ⟨s, hs⟩ := exists_mul_self_of_isMonoidal_twistedUnitFunctor _ F e he
  exact ratFunc_X_mul_self_ne_one s hs

end

end TensorCat
