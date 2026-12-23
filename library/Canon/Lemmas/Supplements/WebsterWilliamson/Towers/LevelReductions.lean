import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.FlatReductions
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.UniversalBounds

/-!
# Reductions of modules over quotient rings

In an abelian category, the objects that `c ^ n` kills are the modules over the ring modulo `c ^ n`.
Their inclusion in the modules over the ring modulo `c ^ (n + 1)` has a left adjoint, the reduction
modulo `c ^ n`. The bounded complexes of flat modules have derived reductions.

## Main definitions

* `Supplements.Towers.levelReduction hc n`: the reduction.
* `Supplements.Towers.levelAdjunction hc hB n`: the adjunction.

## Main result

* `Supplements.Towers.levelReduction_of_flat`
-/

open CategoryTheory Limits DerivedCategory WebsterWilliamson FurtherNotions.WebsterWilliamson

noncomputable section

namespace Supplements.Towers

variable {C : Type*} [Category* C] [Abelian C] {c : ℕ}

theorem pow_smul_id_cokernel (n : ℕ) (V : C) : c ^ n • 𝟙 (cokernel (c ^ n • 𝟙 V)) = 0 :=
  (cancel_epi (cokernel.π _)).1 (by
    have := cokernel.condition (c ^ n • 𝟙 V)
    rwa [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id (cokernel.π _),
      ← Preadditive.comp_nsmul, ← comp_zero (f := cokernel.π (c ^ n • 𝟙 V))] at this)

theorem pow_smul_id_comp {n : ℕ} {V W : C} (hW : c ^ n • 𝟙 W = 0) (f : V ⟶ W) :
    (c ^ n • 𝟙 V) ≫ f = 0 := by
  rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id f, ← Preadditive.comp_nsmul, hW,
    comp_zero]

variable {B : ℕ → ObjectProperty C} (hc : ∀ n V, B n V ↔ c ^ n • 𝟙 V = 0) (hB : Monotone B)

/-- The reduction modulo `c ^ n` of the modules over the ring modulo `c ^ (n + 1)`. -/
@[simps]
def levelReduction (n : ℕ) : (B (n + 1)).FullSubcategory ⥤ (B n).FullSubcategory where
  obj V := ⟨cokernel (c ^ n • 𝟙 V.obj), (hc n _).2 (pow_smul_id_cokernel n V.obj)⟩
  map f := ObjectProperty.homMk (cokernel.map _ _ f.hom f.hom (by simp))
  map_id V := by
    ext : 1
    exact (cancel_epi (cokernel.π _)).1 (by simp)
  map_comp f g := by
    ext : 1
    exact (cancel_epi (cokernel.π _)).1 (by simp)

/-- The reduction is left adjoint to the inclusion. -/
def levelAdjunction (n : ℕ) : levelReduction hc n ⊣ classInclusion hB n where
  unit :=
    { app _ := ObjectProperty.homMk (cokernel.π _)
      naturality _ _ _ := ObjectProperty.hom_ext _ (cokernel.π_desc _ _ _).symm }
  counit :=
    { app V := ObjectProperty.homMk (cokernel.desc _ (𝟙 V.obj) ((Category.comp_id _).trans
        ((hc n _).1 V.property)))
      naturality _ _ f := ObjectProperty.hom_ext _ ((cancel_epi (cokernel.π _)).1
        ((cokernel.π_desc_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
          ((congrArg (f.hom ≫ ·) (cokernel.π_desc _ _ _)).trans ((Category.comp_id _).trans
            ((cokernel.π_desc_assoc _ _ _ _).trans (Category.id_comp _)).symm))))) }
  left_triangle_components _ := ObjectProperty.hom_ext _ ((cancel_epi (cokernel.π _)).1
    ((cokernel.π_desc_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (cokernel.π _ ≫ ·) (cokernel.π_desc _ _ _)))))
  right_triangle_components _ := ObjectProperty.hom_ext _ (cokernel.π_desc _ _ _)

variable [∀ n, (B n).IsClosedUnderSubobjects] [∀ n, (B n).IsClosedUnderQuotients]
  [∀ n, (B n).IsClosedUnderFiniteProducts] [∀ n, (B n).ContainsZero]

instance additive_levelReduction (n : ℕ) : (levelReduction hc n).Additive where
  map_add {V W f g} := by
    have h {V W : (B (n + 1)).FullSubcategory} (f : V ⟶ W) :
        cokernel.π _ ≫ ((levelReduction hc n).map f).hom = f.hom ≫ cokernel.π _ :=
      cokernel.π_desc _ _ _
    refine ObjectProperty.hom_ext _ ((cancel_epi (cokernel.π _)).1 ((h _).trans ?_))
    refine (Preadditive.add_comp _ _ _ f.hom g.hom _).trans ?_
    exact (congrArg₂ (· + ·) (h f).symm (h g).symm).trans (Preadditive.comp_add _ _ _ _ _ _).symm

theorem isReduction_levelAdjunction (n : ℕ) : IsReduction (levelAdjunction hc hB n) c n where
  smul_eq_zero V := ObjectProperty.hom_ext _ ((hc _ _).1 V.property)
  epi V := (B (n + 1)).ι.epi_of_epi_map (inferInstanceAs (Epi (cokernel.π (c ^ n • 𝟙 V.obj))))
  exact V := ⟨ObjectProperty.hom_ext _ (cokernel.condition (c ^ n • 𝟙 V.obj)),
    (ShortComplex.exact_map_iff_of_faithful _ (B (n + 1)).ι).1
      (ShortComplex.exact_cokernel (c ^ n • 𝟙 V.obj))⟩

variable (hC : ∀ X : C, ∃ (P : C) (p : P ⟶ X), Epi p ∧ Mono (c • 𝟙 P))

include hc hC

/-- Every module over the ring modulo `c ^ (n + 1)` is a quotient of a flat one. -/
theorem exists_epi_hasRoots (n : ℕ) (V : (B (n + 1)).FullSubcategory) :
    ∃ (W : _) (p : W ⟶ V), Epi p ∧ HasRoots c 1 n W := by
  obtain ⟨P, p, hp, hP⟩ := hC V.obj
  let W : (B (n + 1)).FullSubcategory := ⟨_, (hc (n + 1) _).2 (pow_smul_id_cokernel (n + 1) P)⟩
  let q : W ⟶ V := ObjectProperty.homMk
    (cokernel.desc _ p (pow_smul_id_comp ((hc (n + 1) _).1 V.property) p))
  have hW : c ^ (1 + n) • 𝟙 W.obj = 0 := by
    rw [add_comm 1 n]
    exact (hc _ _).1 W.property
  obtain ⟨w, h⟩ := (hasRoots_iff_exact hW).1
    (hasRoots_cokernel (ShortComplex.exact_cokernel (c ^ (n + 1) • 𝟙 P)))
  exact ⟨W, q, (B (n + 1)).ι.epi_of_epi_map (epi_of_epi_fac (cokernel.π_desc _ p _)),
    (hasRoots_iff_exact (ObjectProperty.hom_ext _ hW)).2 ⟨ObjectProperty.hom_ext _ w,
      (ShortComplex.exact_map_iff_of_faithful _ (B (n + 1)).ι).1 h⟩⟩

/-- The derived reduction of a bounded complex `X` of flat modules over the ring modulo
`c ^ (n + 1)` is the complex `X / c ^ n`. It consists of flat modules, and its cohomology lies in
every class of modules that contains the cohomology of `X` and is closed under exact sequences. -/
theorem levelReduction_of_flat [∀ n, HasDerivedCategory (B n).FullSubcategory]
    [EnoughInjectives C] {D R : Type*} [Category* D] [Abelian D] [CommRing R] [Linear R D]
    (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] [Φ.Faithful]
    (P : ObjectProperty C) [IsClosedUnderExact P] [P.ContainsZero] {n : ℕ}
    {X : CochainComplex (B (n + 1)).FullSubcategory ℤ} {a b : ℤ} (ha : X.IsStrictlyGE a)
    (hb : X.IsStrictlyLE b) (hX : ∀ i (x y : R), x * y = c ^ (n + 1) →
      KillsMultiples x y (Φ.obj (X.X i).obj))
    (hP : ∀ i, P ((homologyFunctor _ i).obj (Q.obj X)).obj) :
    (∀ i (x y : R), x * y = c ^ n →
      KillsMultiples x y (Φ.obj ((levelReduction hc n).obj (X.X i)).obj)) ∧
    (∀ i, P ((homologyFunctor _ i).obj
      (Q.obj (((levelReduction hc n).mapHomologicalComplex _).obj X))).obj) ∧
    ∀ W, TStructure.t.plus W → Function.Bijective fun f ↦
      derivedUnit (levelAdjunction hc hB n) X ≫
        (classInclusion hB n).mapDerivedCategory.map (Y := W) f := by
  have h := isReduction_levelAdjunction hc hB n
  have := enoughInjectives_of_pow hc
  have hX' (i : ℤ) : HasRoots c 1 n (X.X i) := by
    refine hasRoots_of_killsMultiples (R := R) ((B (n + 1)).ι ⋙ Φ) ?_ (hX i _ _ ?_)
    · rw [add_comm 1 n]
      exact h.smul_eq_zero _
    · rw [pow_one, ← pow_succ']
  exact ⟨fun i x y hxy ↦ killsMultiples_map h ((B (n + 1)).ι ⋙ Φ) hxy
    (hX i _ _ (by rw [← mul_assoc, hxy, pow_succ])),
    fun i ↦ prop_homologyFunctor_reduction h (P := P.inverseImage (B (n + 1)).ι) hb hX' hP i,
    fun W ↦ bijective_derivedUnit_comp_map_of_hasRoots h (exists_epi_hasRoots hc hC n) ha hb hX'⟩

end Supplements.Towers
