import Canon.Lemmas.Supplements.WebsterWilliamson.FlatComplexes
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.UniversalTransitions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.FlatModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.InjectiveDimension

/-!
# Bounds for complexes with universal transition maps

Let the transition maps of a sequence of complexes of modules over the rings `R / c ^ n` be
universal, so that each complex is the derived tensor product of the next one. Then the cohomology
of all complexes lies in the same degrees as that of the complex of modules over `R / c`. The proof
uses that an injective module over `R / c ^ (n + 1)` is an extension of an injective module over
`R / c` by an injective module over `R / c ^ n`.

## Main results

* `Supplements.Towers.isZero_homologyFunctor_iff_injective`: maps to injective objects detect the
  cohomology.
* `Supplements.Towers.exists_shortExact_injective`: the extension of injective modules.
* `Supplements.Towers.isZero_homologyFunctor_towerMember`: the bounds.
-/

open CategoryTheory Limits Opposite DerivedCategory Pretriangulated FurtherNotions.WebsterWilliamson

noncomputable section

namespace Supplements.Towers

section Injective

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] [EnoughInjectives A]

/-- A complex has no cohomology in a degree, if and only if it has no maps to the injective objects
in that degree. -/
theorem isZero_homologyFunctor_iff_injective {K : DerivedCategory A} {i : ℤ} :
    IsZero ((homologyFunctor A i).obj K) ↔
      ∀ (J : A) [Injective J] (f : K ⟶ (singleFunctor A i).obj J), f = 0 := by
  refine ⟨fun h J _ f ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨X, Y, g, g', δ, hT, hX, hY, hg, -⟩ := exists_triangle_truncation K i
    have : X.IsLE (i - 1) := (isLE_iff _ _).2 fun j hj ↦ by
      obtain rfl | hj := (show i ≤ j by lia).eq_or_lt
      · have := hg i le_rfl
        exact h.of_iso (asIso ((homologyFunctor A i).map g))
      · exact X.isZero_of_isLE i j hj
    have h₀ : g ≫ f = 0 := TStructure.t.zero (g ≫ f) (i - 1) i (by lia)
    obtain ⟨f', rfl⟩ := Triangle.yoneda_exact₂ _ hT f h₀
    have : f' = 0 := eq_zero_of_injective Y (i.lt_succ) f'
    exact (congrArg (_ ≫ ·) this).trans comp_zero
  · obtain ⟨L, ⟨e⟩⟩ : ∃ L, Nonempty (K ≅ Q.obj L) := ⟨_, ⟨(Q.objObjPreimageIso K).symm⟩⟩
    let J := Injective.under (L.homology i)
    let E := (CochainComplex.singleFunctor A i).obj J
    have hE (j : ℤ) : Injective (E.X j) ∧ ∃ f : L.homology j ⟶ E.X j, j = i → Mono f := by
      obtain rfl | hj := eq_or_ne j i
      · let a : E.X j ≅ J := HomologicalComplex.singleObjXSelf (.up ℤ) j J
        exact ⟨.of_iso a.symm inferInstance, Injective.ι _ ≫ a.inv, fun _ ↦ inferInstance⟩
      · exact ⟨(HomologicalComplex.isZero_single_obj_X (.up ℤ) i J j hj).injective, 0,
          (hj · |>.elim)⟩
    choose _ f hf using hE
    obtain ⟨φ, hφ⟩ := SatakeTheory.CoarseFunctor.exists_hom_of_homology L E
      (fun _ _ ↦ HomologicalComplex.single_obj_d ..) f
    obtain ⟨a, ha⟩ := hφ i
    have h₀ : Q.map φ = 0 := (cancel_epi e.hom).1 ((h J _).trans comp_zero.symm)
    have h₁ : (HomologicalComplex.homologyFunctor A (.up ℤ) i).map φ = 0 := by
      have := NatIso.naturality_1 (homologyFunctorFactors A i) φ
      rw [← this]
      simp [h₀]
    have h₂ : f i = 0 := by
      rw [← ha]
      exact (congrArg (· ≫ a.hom) h₁).trans zero_comp
    have := hf i rfl
    have h₃ : IsZero (L.homology i) := (IsZero.iff_id_eq_zero _).2 ((cancel_mono (f i)).1 (by
      rw [h₂, comp_zero, comp_zero]))
    exact h₃.of_iso ((homologyFunctor A i).mapIso e ≪≫ (homologyFunctorFactors A i).app L)

end Injective

/-- An object of a full subcategory is injective, if all maps from the subcategory to an injective
object factor through it. -/
theorem injective_of_forall_fac {A C : Type*} [Category* A] [Category* C] {F : A ⥤ C} [F.Full]
    [F.Faithful] [F.PreservesMonomorphisms] {J' : A} {J : C} [Injective J] (j : F.obj J' ⟶ J)
    [Mono j] (h : ∀ (Y : A) (f : F.obj Y ⟶ J), ∃ g, g ≫ j = f) : Injective J' where
  factors {X Y} f m _ := by
    obtain ⟨g, hg⟩ := h Y (Injective.factorThru (F.map f ≫ j) (F.map m))
    obtain ⟨g, rfl⟩ := F.map_surjective g
    exact ⟨g, F.map_injective ((cancel_mono j).1 (by simp [hg]))⟩

section Levels

variable {C : Type*} [Category* C] [Abelian C] {c : ℕ}

theorem pow_smul_id_kernel (n : ℕ) (J : C) : c ^ n • 𝟙 (kernel (c ^ n • 𝟙 J)) = 0 :=
  (cancel_mono (kernel.ι _)).1 (by simpa using kernel.condition (c ^ n • 𝟙 J))

theorem exists_comp_kernel_ι {n : ℕ} {J Y : C} (hY : c ^ n • 𝟙 Y = 0) (f : Y ⟶ J) :
    ∃ g, g ≫ kernel.ι (c ^ n • 𝟙 J) = f :=
  ⟨kernel.lift _ f (by
    rw [Preadditive.comp_nsmul, Category.comp_id, ← Category.id_comp f, ← Preadditive.nsmul_comp,
      hY, zero_comp]), kernel.lift_ι _ _ _⟩

variable {B : ℕ → ObjectProperty C}
  [∀ n, (B n).IsClosedUnderSubobjects] [∀ n, (B n).IsClosedUnderQuotients]
  [∀ n, (B n).IsClosedUnderFiniteProducts] [∀ n, (B n).ContainsZero]
  (hc : ∀ n V, B n V ↔ c ^ n • 𝟙 V = 0)

include hc

theorem enoughInjectives_of_pow [EnoughInjectives C] (n : ℕ) :
    EnoughInjectives (B n).FullSubcategory where
  presentation X := by
    let J := Injective.under X.obj
    obtain ⟨g, hg⟩ := exists_comp_kernel_ι ((hc n _).1 X.property) (Injective.ι X.obj)
    have : Mono (g ≫ kernel.ι (c ^ n • 𝟙 J)) := by
      rw [hg]
      infer_instance
    exact ⟨{
      J := ⟨_, (hc n _).2 (pow_smul_id_kernel n J)⟩
      injective := injective_of_forall_fac (F := (B n).ι) (kernel.ι (c ^ n • 𝟙 J))
        fun Y ↦ exists_comp_kernel_ι ((hc n _).1 Y.property)
      f := ObjectProperty.homMk g
      mono := (B n).ι.mono_of_mono_map (mono_of_mono g (kernel.ι (c ^ n • 𝟙 J))) }⟩

/-- The elements of an injective module over the ring modulo `c ^ (n + 1)` that `c` kills are
multiples of `c ^ n`. -/
theorem hasRoots_of_injective (hP : ∀ X : C, ∃ (P : C) (p : P ⟶ X), Epi p ∧ Mono (c • 𝟙 P)) (n : ℕ)
    {J : (B (n + 1)).FullSubcategory} [Injective J] : HasRoots c 1 n J.obj := by
  intro X x hx
  rw [pow_one] at hx
  obtain ⟨P, p, hp, hP⟩ := hP X
  let r := cokernel.π (c ^ (n + 1) • 𝟙 P)
  have hr : c ^ (n + 1) • r = 0 := by
    have := cokernel.condition (c ^ (n + 1) • 𝟙 P)
    rwa [Preadditive.nsmul_comp, Category.id_comp] at this
  let Q : (B (n + 1)).FullSubcategory :=
    ⟨cokernel (c ^ (n + 1) • 𝟙 P), (hc _ _).2 ((cancel_epi r).1 (by simpa using hr))⟩
  let u := Abelian.factorThruImage (c ^ n • r)
  let i := Abelian.image.ι (c ^ n • r)
  let I : (B (n + 1)).FullSubcategory :=
    ⟨Abelian.image (c ^ n • r), (B (n + 1)).prop_of_mono i Q.property⟩
  have hu : kernel.ι u ≫ p ≫ x = 0 := by
    have h₀ : (c ^ n • kernel.ι u) ≫ r = 0 := by
      rw [Preadditive.nsmul_comp, ← Preadditive.comp_nsmul]
      refine (congrArg (kernel.ι u ≫ ·) (Abelian.image.fac (c ^ n • r)).symm).trans ?_
      rw [kernel.condition_assoc, zero_comp]
    obtain ⟨Y, q, _, z, hz⟩ := (ShortComplex.exact_cokernel
      (c ^ (n + 1) • 𝟙 P)).exact_up_to_refinements (c ^ n • kernel.ι u) h₀
    have := mono_pow_smul hP n
    have hz' : q ≫ kernel.ι u = c • z := (cancel_mono (c ^ n • 𝟙 P)).1 (by
      replace hz : q ≫ (c ^ n • kernel.ι u) = z ≫ (c ^ (n + 1) • 𝟙 P) := hz
      simpa [smul_smul, ← pow_succ] using hz)
    rw [← cancel_epi q, reassoc_of% hz', Preadditive.nsmul_comp, ← Preadditive.comp_nsmul,
      ← Preadditive.comp_nsmul, hx, comp_zero, comp_zero, comp_zero]
  obtain ⟨v, hv⟩ : ∃ v, u ≫ v = p ≫ x :=
    ⟨(ShortComplex.exact_kernel u).desc _ hu, (ShortComplex.exact_kernel u).g_desc _ hu⟩
  let i' : I ⟶ Q := ObjectProperty.homMk i
  have : Mono i' := (B (n + 1)).ι.mono_of_mono_map (inferInstanceAs (Mono i))
  let w := Injective.factorThru (ObjectProperty.homMk v : I ⟶ J) i'
  have hw : i ≫ w.hom = v :=
    congr(($(Injective.comp_factorThru (ObjectProperty.homMk v : I ⟶ J) i')).hom)
  refine ⟨P, p, hp, r ≫ w.hom, ?_⟩
  rw [← hv, ← hw, ← Preadditive.nsmul_comp, ← Category.assoc]
  exact congrArg (· ≫ w.hom) (Abelian.image.fac (c ^ n • r))

/-- An injective module over the ring modulo `c ^ (n + 1)` is an extension of an injective module
over the ring modulo `c` by one over the ring modulo `c ^ n`. -/
theorem exists_shortExact_injective (hB : Monotone B)
    (hP : ∀ X : C, ∃ (P : C) (p : P ⟶ X), Epi p ∧ Mono (c • 𝟙 P)) (n : ℕ)
    (J : (B (n + 1)).FullSubcategory) [Injective J] :
    ∃ (J₁ : (B n).FullSubcategory) (J₃ : (B 1).FullSubcategory)
      (f : (ObjectProperty.ιOfLE (hB n.le_succ)).obj J₁ ⟶ J)
      (g : J ⟶ (ObjectProperty.ιOfLE (hB (Nat.le_add_left 1 n))).obj J₃) (w : f ≫ g = 0),
        Injective J₁ ∧ Injective J₃ ∧ (ShortComplex.mk f g w).ShortExact := by
  have h₁ := pow_smul_id_kernel (c := c) n J.obj
  have h₃ := pow_smul_id_kernel (c := c) 1 J.obj
  let p := kernel.lift (c ^ 1 • 𝟙 J.obj) (c ^ n • 𝟙 J.obj) (by
    simpa [smul_smul, ← pow_succ'] using (hc _ _).1 J.property)
  have hp : p ≫ kernel.ι _ = c ^ n • 𝟙 J.obj := kernel.lift_ι _ _ _
  have hp' : kernel.ι (c ^ n • 𝟙 J.obj) ≫ p = 0 := (cancel_mono (kernel.ι _)).1 (by
    rw [Category.assoc, hp, kernel.condition, zero_comp])
  let J₁ : (B n).FullSubcategory := ⟨_, (hc n _).2 h₁⟩
  let J₃ : (B 1).FullSubcategory := ⟨_, (hc 1 _).2 h₃⟩
  let f : (ObjectProperty.ιOfLE (hB n.le_succ)).obj J₁ ⟶ J := ObjectProperty.homMk (kernel.ι _)
  let f₃ : (ObjectProperty.ιOfLE (hB (Nat.le_add_left 1 n))).obj J₃ ⟶ J :=
    ObjectProperty.homMk (kernel.ι _)
  have : Mono f := (B (n + 1)).ι.mono_of_mono_map (inferInstanceAs (Mono (kernel.ι _)))
  have : Mono f₃ := (B (n + 1)).ι.mono_of_mono_map (inferInstanceAs (Mono (kernel.ι _)))
  have hι {m : ℕ} (h : m ≤ n + 1) : (ObjectProperty.ιOfLE (hB h)).PreservesMonomorphisms :=
    ⟨fun g _ ↦ (B (n + 1)).ι.mono_of_mono_map (inferInstanceAs (Mono ((B m).ι.map g)))⟩
  have := hι n.le_succ
  have := hι (Nat.le_add_left 1 n)
  refine ⟨J₁, J₃, f, ObjectProperty.homMk p, ObjectProperty.hom_ext _ hp',
    injective_of_forall_fac f fun Y g ↦ ?_, injective_of_forall_fac f₃ fun Y g ↦ ?_, ?_⟩
  · obtain ⟨g', hg'⟩ := exists_comp_kernel_ι ((hc n _).1 Y.property) g.hom
    exact ⟨ObjectProperty.homMk g', ObjectProperty.hom_ext _ hg'⟩
  · obtain ⟨g', hg'⟩ := exists_comp_kernel_ι ((hc 1 _).1 Y.property) g.hom
    exact ⟨ObjectProperty.homMk g', ObjectProperty.hom_ext _ hg'⟩
  · obtain ⟨Y, q, _, y, hy⟩ := hasRoots_of_injective hc hP n (J := J) (kernel.ι (c ^ 1 • 𝟙 J.obj))
      (by simpa only [Preadditive.comp_nsmul, Category.comp_id] using
        kernel.condition (c ^ 1 • 𝟙 J.obj))
    have hq : y ≫ p = q := (cancel_mono (kernel.ι _)).1 (by
      rw [Category.assoc, hp, hy, Preadditive.comp_nsmul, Category.comp_id])
    have : Epi p := epi_of_epi_fac hq
    let φ : ShortComplex.mk (kernel.ι (c ^ n • 𝟙 J.obj)) p hp' ⟶ .mk _ _ (kernel.condition _) :=
      ⟨𝟙 _, 𝟙 _, kernel.ι (c ^ 1 • 𝟙 J.obj), by simp, by simp [hp]⟩
    have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι _))
    exact
      { exact := (ShortComplex.exact_map_iff_of_faithful _ (B (n + 1)).ι).1
          ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (ShortComplex.exact_kernel _))
        epi_g := (B (n + 1)).ι.epi_of_epi_map (inferInstanceAs (Epi p)) }

variable [∀ n, HasDerivedCategory (B n).FullSubcategory] {hB : Monotone B}

omit hc in
theorem eq_zero_of_surjective {n : ℕ} {i : ℤ} {K : DerivedCategory (B n).FullSubcategory}
    {K' : DerivedCategory (B (n + 1)).FullSubcategory}
    {u : K' ⟶ (classInclusion hB n).mapDerivedCategory.obj K} {V : (B n).FullSubcategory}
    (hu : Function.Surjective fun f : K ⟶ (singleFunctor _ i).obj V ↦
      u ≫ (classInclusion hB n).mapDerivedCategory.map f)
    (hK : ∀ f : K ⟶ (singleFunctor _ i).obj V, f = 0)
    (f : K' ⟶ (singleFunctor _ i).obj ((classInclusion hB n).obj V)) : f = 0 := by
  let a := ((classInclusion hB n).mapDerivedCategorySingleFunctor i).app V
  obtain ⟨g, hg⟩ := hu (f ≫ a.inv)
  exact (cancel_mono a.inv).1 (hg.symm.trans (by simp [hK g]))

/-- If the transition maps of a sequence of complexes are universal and the complex over the ring
modulo `c` has no cohomology in a degree, then none of the complexes has. -/
theorem isZero_homologyFunctor_of_surjective [EnoughInjectives C]
    (hP : ∀ X : C, ∃ (P : C) (p : P ⟶ X), Epi p ∧ Mono (c • 𝟙 P))
    {K : ∀ n, DerivedCategory (B n).FullSubcategory} {i : ℤ}
    (u : ∀ n, K (n + 1) ⟶ (classInclusion hB n).mapDerivedCategory.obj (K n))
    (hu : ∀ n V, Function.Surjective fun f : K n ⟶ (singleFunctor _ i).obj V ↦
      u n ≫ (classInclusion hB n).mapDerivedCategory.map f)
    (h : IsZero ((homologyFunctor _ i).obj (K 1))) (n : ℕ) :
    IsZero ((homologyFunctor _ i).obj (K n)) := by
  have := enoughInjectives_of_pow hc
  rw [isZero_homologyFunctor_iff_injective] at h
  have h₁ (n : ℕ) (J : (B 1).FullSubcategory) [Injective J]
      (f : K (n + 1) ⟶ (singleFunctor _ i).obj
        ((ObjectProperty.ιOfLE (hB (Nat.le_add_left 1 n))).obj J)) : f = 0 := by
    induction n with
    | zero => exact h J f
    | succ n ih => exact eq_zero_of_surjective (hu (n + 1) _) ih f
  induction n with
  | zero =>
    have h₀ := (hc 0 _).1 ((homologyFunctor _ i).obj (K 0)).property
    rw [pow_zero, one_smul] at h₀
    exact (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ h₀)
  | succ n ih =>
    rw [isZero_homologyFunctor_iff_injective] at ih ⊢
    intro J _ f
    obtain ⟨J₁, J₃, g, g', w, _, _, hJ⟩ := exists_shortExact_injective hc hB hP n J
    obtain ⟨δ, hT⟩ := exists_distTriang_singleFunctor hJ i
    obtain ⟨f', hf'⟩ := Triangle.coyoneda_exact₂ _ hT f (h₁ n J₃ _)
    exact hf'.trans
      ((congrArg (· ≫ _) (eq_zero_of_surjective (hu n J₁) (ih J₁) f')).trans zero_comp)

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {e : A ≌ System B}
  [e.functor.Additive] {K : DerivedCategory A}

/-- The cohomology of a complex with universal transition maps lies in the same degrees as the
cohomology of its reduction modulo `c`. -/
theorem isZero_homologyFunctor_towerMember [EnoughInjectives C]
    (hP : ∀ X : C, ∃ (P : C) (p : P ⟶ X), Epi p ∧ Mono (c • 𝟙 P)) {i : ℤ}
    (hK : ∀ n V, Function.Surjective
      fun f : (towerMember e n).mapDerivedCategory.obj K ⟶ (singleFunctor _ i).obj V ↦
        memberTransition hB e n K ≫ (classInclusion hB n).mapDerivedCategory.map f)
    (h : IsZero ((homologyFunctor _ i).obj ((towerMember e 1).mapDerivedCategory.obj K))) :
    IsZero ((homologyFunctor _ i).obj K) :=
  (isZero_homologyFunctor_iff (towerMember e) fun _ ↦ isZero_of_towerMember e).2
    (isZero_homologyFunctor_of_surjective hc hP
      (K := fun n ↦ (towerMember e n).mapDerivedCategory.obj K)
        (fun n ↦ memberTransition hB e n K) hK h)

end Levels

end Supplements.Towers
