import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicFamily
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.SatakeTheory.PinningPart2.CupTransfer.Corepresented
import Canon.Lemmas.SatakeTheory.PinningPart2.CupTransfer.Correspond
import Canon.Lemmas.SatakeTheory.PinningPart2.CupTransfer.SupportedPart

/-!
# Pushing extensions from a closed subset to its image is injective

Let `g : X ⟶ Y` be a closed immersion of smooth proper varieties with fundamental class `γ` and
`Z ⊆ X` closed. A class generating the extensions by `O_(n+d)` of images detects maps from
holonomic complexes to shifts of `O_n`, and holonomic complexes living on the image of `Z` are
images, so the supported part of `O_n` is a direct summand of that of `O_(n+d)`. Hence pushing
extensions from `Z` to its image is injective.

## Main results

* `SatakeTheory.CupTransfer.exists_iso_image`
* `SatakeTheory.CupTransfer.eq_zero_of_map_comp_generates`
* `SatakeTheory.CupTransfer.injective_push_image`
-/

noncomputable section

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement DerivedCategory Pretriangulated

namespace SatakeTheory.CupTransfer

section Generic

universe w₁ w₂ w₁' w₂'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w₁} C] [HasDerivedCategory.{w₁'} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w₂} D] [HasDerivedCategory.{w₂'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- A class out of an image, as a shifted map out of a derived image. -/
def fromImage {Q : D} {M : C} {d : ℕ} (τ : Ext (F.obj M) Q d) :
    ShiftedHom (F.mapDerivedCategory.obj ((singleFunctor C 0).obj M))
      ((singleFunctor D 0).obj Q) (d : ℤ) :=
  (F.mapDerivedCategorySingleFunctor 0).hom.app M ≫ τ.hom

/-- An image between a class into an image and one out of an image. -/
theorem hom_comp_mapExactFunctor_comp {P Q : D} {M N : C} {a l b al t : ℕ} (h₁ : a + l = al)
    (h₂ : al + b = t) (A : Ext P (F.obj M) a) (x : Ext M N l) (τ : Ext (F.obj N) Q b) :
    ((A.comp (x.mapExactFunctor F) h₁).comp τ h₂).hom =
      (overImage F A).comp ((x.hom.map F.mapDerivedCategory).comp (fromImage F τ)
        (show (b : ℤ) + l = (l + b : ℕ) by omega)) (show ((l + b : ℕ) : ℤ) + a = t by omega) := by
  subst h₁ h₂
  rw [Ext.comp_hom, Ext.comp_hom, Ext.mapExactFunctor_hom, ← ShiftedHom.comp_assoc _ _ _
    (show (l : ℤ) + a = (a + l : ℕ) by omega) (show (b : ℤ) + l = (l + b : ℕ) by omega) (by omega)]
  simp only [overImage, fromImage, ShiftedHom.comp, Functor.map_comp, Category.assoc]
  congr 3
  simp only [← Category.assoc]
  exact congrArg (· ≫ _) (congrArg (· ≫ _)
    ((shiftFunctorAdd' (DerivedCategory D) (l : ℤ) (a : ℤ) ((a + l : ℕ) : ℤ)
      (by omega)).inv.naturality ((F.mapDerivedCategorySingleFunctor 0).hom.app N)))

/-- An image between two classes vanishes when its second part composed with the last does. -/
theorem comp_mapExactFunctor_comp_eq_zero {P Q : D} {M N : C} {a l b al t : ℕ} (h₁ : a + l = al)
    (h₂ : al + b = t) (A : Ext P (F.obj M) a) (x : Ext M N l) (τ : Ext (F.obj N) Q b)
    {K : DerivedCategory C} {i j r : ℤ} (w : ShiftedHom ((singleFunctor C 0).obj M) K i)
    (z : ShiftedHom K ((singleFunctor C 0).obj N) j) (hij : j + i = l) (hx : x.hom = w.comp z hij)
    (hr : (b : ℤ) + j = r)
    (hz : (z.map F.mapDerivedCategory).comp (fromImage F τ) hr = 0) :
    (A.comp (x.mapExactFunctor F) h₁).comp τ h₂ = 0 := by
  refine Ext.homEquiv.injective ((hom_comp_mapExactFunctor_comp F h₁ h₂ A x τ).trans ?_)
  rw [hx, ShiftedHom.map_comp, ShiftedHom.comp_assoc _ _ _ _ hr (by omega), hz,
    ShiftedHom.comp_zero, ShiftedHom.comp_zero]
  exact (Ext.zero_hom ..).symm

omit [HasExt.{w₁} C] in
/-- Precomposition with a map of the source of a class. -/
theorem fromImage_mk₀_comp {M N : C} {Q : D} {d : ℕ} (f : M ⟶ N) (σ : Ext (F.obj N) Q d) :
    fromImage F ((Ext.mk₀ (F.map f)).comp σ (zero_add d)) =
      F.mapDerivedCategory.map ((singleFunctor C 0).map f) ≫ fromImage F σ := by
  simp only [fromImage, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ.hom)
    ((F.mapDerivedCategorySingleFunctor 0).hom.naturality f).symm)).trans (Category.assoc _ _ _)

/-- If one class detects maps to shifts of `O`, so does every class it comes from, when `O` has a
finite-dimensional space of endomorphisms. -/
theorem eq_zero_of_map_comp_fromImage {k : Type*} [Field k] [Linear k C] {O : C} {Q : D} {d : ℕ}
    [FiniteDimensional k (O ⟶ O)] {τ τ₀ : Ext (F.obj O) Q d}
    {P : ObjectProperty (DerivedCategory C)}
    (hO : P ((singleFunctor C 0).obj O))
    (h₀ : ∀ x, P x → ∀ (j r : ℤ) (hr : (d : ℤ) + j = r)
      (z : ShiftedHom x ((singleFunctor C 0).obj O) j),
      (z.map F.mapDerivedCategory).comp (fromImage F τ₀) hr = 0 → z = 0)
    (hτ : Function.Surjective fun y : Ext O O 0 =>
      (y.mapExactFunctor F).comp τ (rfl : 0 + d = 0 + d))
    {x : DerivedCategory C} (hx : P x) {j r : ℤ} (hr : (d : ℤ) + j = r)
    (z : ShiftedHom x ((singleFunctor C 0).obj O) j)
    (hz : (z.map F.mapDerivedCategory).comp (fromImage F τ) hr = 0) : z = 0 := by
  let S := singleFunctor C 0
  obtain ⟨f₁, hf₁⟩ : ∃ f₁ : O ⟶ O, (Ext.mk₀ (F.map f₁)).comp τ (zero_add d) = τ₀ := by
    obtain ⟨y, hy⟩ := hτ (τ₀.comp (Ext.mk₀ (𝟙 _)) (show d + 0 = 0 + d by omega))
    obtain ⟨f₁, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    simp only [Ext.mapExactFunctor_mk₀] at hy
    have key : ∀ l (h : d + 0 = l) (h' : 0 + d = l),
        (Ext.mk₀ (F.map f₁)).comp τ h' = τ₀.comp (Ext.mk₀ (𝟙 _)) h →
          (Ext.mk₀ (F.map f₁)).comp τ (zero_add d) = τ₀ := by
      rintro l h h' hu
      obtain rfl : l = d := by omega
      rwa [Ext.comp_mk₀_id] at hu
    exact ⟨f₁, key _ _ _ hy⟩
  have hf₁' : Function.Injective (Linear.rightComp k O f₁) := (injective_iff_map_eq_zero _).2
    fun f (hf : f ≫ f₁ = 0) => S.map_injective <| by
      have h := h₀ _ hO 0 d (add_zero _) (ShiftedHom.mk₀ 0 rfl (S.map f))
      rw [ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp] at h
      have h' : F.mapDerivedCategory.map (S.map f) ≫ fromImage F τ₀ = 0 := by
        rw [← hf₁, fromImage_mk₀_comp, ← Category.assoc, ← Functor.map_comp, ← S.map_comp, hf,
          S.map_zero, Functor.map_zero, zero_comp]
      exact ((ShiftedHom.homEquiv (0 : ℤ) rfl).injective ((h h').trans
        (ShiftedHom.mk₀_zero _ _ 0 rfl).symm)).trans (S.map_zero _ _).symm
  obtain ⟨f, hf⟩ := LinearMap.surjective_of_injective hf₁' (𝟙 O)
  replace hf : f ≫ f₁ = 𝟙 O := hf
  have hτ : fromImage F τ = F.mapDerivedCategory.map (S.map f) ≫ fromImage F τ₀ := by
    rw [← hf₁, fromImage_mk₀_comp, ← Category.assoc, ← Functor.map_comp, ← S.map_comp, hf, S.map_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have h := h₀ x hx j r hr (z ≫ (S.map f)⟦j⟧' ) (by
    rw [← ShiftedHom.comp_mk₀ z 0 rfl, ShiftedHom.map_comp, ShiftedHom.map_mk₀,
      ShiftedHom.comp_assoc _ _ _ _ (show (d : ℤ) + 0 = d from add_zero _) (by omega),
      ShiftedHom.mk₀_comp, ← hτ, hz])
  rw [show z = (z ≫ (S.map f)⟦j⟧' ) ≫ (S.map f₁)⟦j⟧' by
    rw [Category.assoc, ← Functor.map_comp, ← S.map_comp, hf, S.map_id,
      CategoryTheory.Functor.map_id, Category.comp_id], h, zero_comp]

/-- A map is killed when the class it comes from is pushed to zero: `y` is the factorisation of a
class `b` through a complex `K` whose image is a direct summand of `K'`. -/
theorem map_comp_eq_zero_of_push {O M : C} {O' M' : D} {d i : ℕ} (A : Ext M' (F.obj M) d)
    (b : Ext M O i) (τ : Ext (F.obj O) O' d) (γ : Ext O' (F.obj O) d) (r : O ⟶ M) (r' : O' ⟶ M')
    (hr : (Ext.mk₀ r').comp A (zero_add d) = γ.comp (Ext.mk₀ (F.map r)) (add_zero d))
    {K : DerivedCategory C} (y : (singleFunctor C 0).obj M ⟶ K)
    (e : ShiftedHom K ((singleFunctor C 0).obj O) (i : ℤ)) (hy : y ≫ e = b.hom)
    {K' : DerivedCategory D} (c : ShiftedHom K' ((singleFunctor D 0).obj O') ((i + d : ℕ) : ℤ))
    {v : F.mapDerivedCategory.obj K ⟶ K'} (hv : v ≫ c =
      (e.map F.mapDerivedCategory).comp (fromImage F τ) (show (d : ℤ) + i = (i + d : ℕ) by omega))
    {v' : K' ⟶ F.mapDerivedCategory.obj K} (hv' : v ≫ v' = 𝟙 _)
    (hc : ∀ f : (singleFunctor D 0).obj M' ⟶ K'⟦(d : ℤ)⟧, f ≫ c⟦(d : ℤ)⟧' = 0 → f = 0)
    (hγ : ∀ f : (singleFunctor C 0).obj O ⟶ K,
      overImage F γ ≫ (F.mapDerivedCategory.map f)⟦(d : ℤ)⟧' = 0 → f = 0)
    (h0 : (A.comp (b.mapExactFunctor F) rfl).comp τ rfl = 0) :
    (singleFunctor C 0).map r ≫ y = 0 := by
  have hpush := (hom_comp_mapExactFunctor_comp F rfl rfl A b τ).symm.trans
    ((congrArg Ext.hom h0).trans (Ext.zero_hom ..))
  rw [← hy, ← ShiftedHom.mk₀_comp (M := ℤ) 0 rfl y e, ShiftedHom.map_comp, ShiftedHom.map_mk₀,
    ShiftedHom.comp_assoc _ _ _ _ (show (d : ℤ) + i = (i + d : ℕ) by omega) (by omega),
    ← ShiftedHom.comp_assoc _ _ _ (show (0 : ℤ) + d = d from zero_add _) _ (by omega),
    ShiftedHom.comp_mk₀, ← hv] at hpush
  have ha : overImage F A ≫ (F.mapDerivedCategory.map y)⟦(d : ℤ)⟧' = 0 := by
    have h₁ : (overImage F A ≫ (F.mapDerivedCategory.map y)⟦(d : ℤ)⟧' ) ≫
        (v ≫ c)⟦(d : ℤ)⟧' = 0 := by
      rw [← cancel_mono ((shiftFunctorAdd' _ ((i + d : ℕ) : ℤ) (d : ℤ) ((d + i + d : ℕ) : ℤ)
        (by omega)).inv.app _), Category.assoc, zero_comp]
      exact hpush
    rw [Functor.map_comp, ← Category.assoc] at h₁
    simpa [← Functor.map_comp, hv'] using congrArg (· ≫ v'⟦(d : ℤ)⟧' ) (hc _ h₁)
  refine hγ _ ?_
  have h := congrArg (fun z => Ext.hom z ≫
    ((F.mapDerivedCategorySingleFunctor 0).inv.app M)⟦(d : ℤ)⟧' ) hr
  simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, Category.assoc,
    ← Functor.map_comp] at h
  have hn : (singleFunctor D 0).map (F.map r) ≫ (F.mapDerivedCategorySingleFunctor 0).inv.app M =
      (F.mapDerivedCategorySingleFunctor 0).inv.app O ≫
        F.mapDerivedCategory.map ((singleFunctor C 0).map r) :=
    (F.mapDerivedCategorySingleFunctor 0).inv.naturality r
  rw [hn] at h
  simp only [overImage, Functor.map_comp, Category.assoc] at ha h ⊢
  rw [← reassoc_of% h, ha, comp_zero]

end Generic

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] {g : X ⟶ Y} [IsClosedImmersion g.left]
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]

/-- The image of a complex lives on a closed subset exactly when the complex lives on its
preimage. -/
theorem supportedOn_image_iff {W : Set Y.left} (hW : IsClosed W)
    (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) :
    supportedOn W ((pushforwardDModule g).mapDerivedCategory.obj K) ↔
      supportedOn (g.left ⁻¹' W) K := by
  refine forall_congr' fun i => ?_
  let e := ((pushforwardDModule g).mapDerivedHomologyIso i).app K
  refine ⟨fun h x hx => Semipurity.isZero_stalkAb_of_isZeroOn
    ((isZeroOn_pushforwardDModule_iff g _ (W := ⟨Wᶜ, hW.isOpen_compl⟩)).1
      (LanglandsSatake.isZeroOn_of_isZero_stalkAb fun y hy =>
        (h y hy).of_iso ((SheafOfModules.stalkAb _ y).mapIso e).symm)) hx, fun h y hy => ?_⟩
  exact (isZero_stalkAb_pushforward g (Z := g.left ⁻¹' W) (fun x hx => hx) h hW hy).of_iso
    ((SheafOfModules.stalkAb _ y).mapIso e)

/-- **Holonomic complexes living on a closed immersed variety are images.** -/
theorem exists_iso_image
    {C : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hC : holonomicComplexes Y C) (hCs : supportedOn (Set.range g.left) C) :
    ∃ D, holonomicComplexes X D ∧
      Nonempty ((pushforwardDModule g).mapDerivedCategory.obj D ≅ C) := by
  let F := (holonomicComplexes X).ι ⋙ (pushforwardDModule g).mapDerivedCategory
  have : F.Full := ⟨fun {A B} f => by
    obtain ⟨a, ha⟩ :=
      (bijective_mapDerivedCategory_pushforward (g := g) A.obj B.obj B.property.1).2 f
    exact ⟨ObjectProperty.homMk a, ha⟩⟩
  let S : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf Y)) := fun M =>
    IsHolonomicDModule M ∧ ∀ y, y ∉ Set.range g.left →
      IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Y) y).obj M)
  have : S.IsClosedUnderIsomorphisms := ⟨fun φ h =>
    ⟨(IsHolonomicDModule (X := Y)).prop_of_iso φ h.1,
      fun y hy => (h.2 y hy).of_iso ((SheafOfModules.stalkAb _ y).mapIso φ).symm⟩⟩
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hH⟩ := id hC
  obtain ⟨D, ⟨φ⟩⟩ : F.essImage C := DerivedCategory.prop_of_homology_mem _ S (fun i M hM => by
    obtain ⟨N, hN, ⟨e⟩⟩ := exists_isHolonomic_iso_embeddingImage g hM.1
      (essImage_embeddingImage_of_isQuasicoherentDModule g
        (isHolonomicDModule_iff.1 hM.1).1.1 hM.2)
    refine ObjectProperty.prop_of_iso _
      (((singleFunctors (SheafOfModules.{u} (differentialOperatorSheaf Y))).shiftIso (-i) i 0
        (by omega)).app M) ?_
    refine F.essImage.le_shift (-i) _ ⟨⟨(singleFunctor _ 0).obj N, holonomicComplexes_single hN⟩,
      ⟨?_⟩⟩
    exact ((pushforwardDModule g).mapDerivedCategorySingleFunctor 0).app N ≪≫
      (singleFunctor _ 0).mapIso e) C a b fun i _ _ => ⟨hH i, hCs i⟩
  exact ⟨D.obj, D.property, ⟨φ⟩⟩

variable [IsProper Y.hom] [IsProper X.hom] [IsAlgClosed k] {d : ℕ}
  {γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) d}
  (hγ : IsFundamentalClass γ)

include hγ
set_option maxHeartbeats 1600000 in

/-- **One class detects maps to shifts of `O_n`.** -/
theorem exists_detecting (n : ℕ) :
    ∃ τ₀ : Ext ((pushforwardDModule g).obj (structureModuleOfDim X n))
        (structureModuleOfDim Y (n + d)) d,
      ∀ (x : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))),
        holonomicComplexes X x → ∀ (j r : ℤ) (hr : (d : ℤ) + j = r)
          (z : ShiftedHom x ((singleFunctor _ 0).obj (structureModuleOfDim X n)) j),
          (z.map (pushforwardDModule g).mapDerivedCategory).comp
            (fromImage (pushforwardDModule g) τ₀) hr = 0 → z = 0 := by
  let O := structureModuleOfDim X n
  obtain ⟨Φ, hΦ, hnat⟩ := LanglandsSatake.hasNatDuality_structureModuleOfDim (X := X) n
  obtain ⟨t, ht⟩ := exists_trace_of_natBijective
    (holonomicComplexes_single (isHolonomicDModule_structureModuleOfDim n)) Φ hΦ hnat
  obtain ⟨_, hX⟩ := exists_isPerfect X n
  have := hX.finite
  obtain ⟨t', ht'⟩ := exists_isPerfect Y (n + d)
  obtain ⟨τ₀, hτ⟩ := exists_trace (pushforwardDModule g) (gysinClassPart γ (n + d) n)
    (t.comp (Ext.homLinearEquiv (R := k) (X := O) (Y := O) (n := 2 * n)).toLinearMap) t'
    (show d + 2 * n + d = 2 * (n + d) by omega)
    (LanglandsSatake.bijective_parts_of_isFundamentalClass g hγ n O rfl)
    (ht'.bijective _ (isHolonomic_image g (isHolonomicDModule_structureModuleOfDim n)) _ _ _)
  refine ⟨τ₀, fun x hx j r hr z hz => ?_⟩
  let m : ℤ := ((2 * n : ℕ) : ℤ) - j
  let ε := (shiftFunctorAdd' (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) j
    m ((2 * n : ℕ) : ℤ) (by omega)).app ((singleFunctor _ 0).obj O)
  suffices z⟦m⟧' ≫ ε.inv = 0 by
    apply (shiftFunctor _ m).map_injective
    rw [Functor.map_zero, ← cancel_mono ε.inv, this, zero_comp]
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_
  obtain ⟨w, rfl⟩ := (ht _ ((holonomicComplexes X).le_shift m _ hx)).2 φ
  change t (ShiftedHom.comp w z (show j + m = ((2 * n : ℕ) : ℤ) by omega)) = 0
  obtain ⟨c, hc⟩ := (Ext.homLinearEquiv (R := k) (X := O) (Y := O) (n := 2 * n)).surjective
    (ShiftedHom.comp w z (show j + m = ((2 * n : ℕ) : ℤ) by omega))
  rw [← hc]
  refine (hτ c).symm.trans ?_
  have h : pushTop (k := k) (pushforwardDModule g) (gysinClassPart γ (n + d) n) τ₀
      (show d + 2 * n + d = 2 * (n + d) by omega) c = 0 :=
    comp_mapExactFunctor_comp_eq_zero (pushforwardDModule g) rfl
      (show d + 2 * n + d = 2 * (n + d) by omega) _ c τ₀ w z _ hc hr hz
  rw [h, map_zero]

set_option maxHeartbeats 1600000 in
/-- **A generating class detects maps to shifts of `O_n`.** -/
theorem eq_zero_of_map_comp_generates {n : ℕ}
    {τ : Ext ((pushforwardDModule g).obj (structureModuleOfDim X n))
      (structureModuleOfDim Y (n + d)) d}
    (hgen : IsGenerating (pushforwardDModule g) IsHolonomicDModule (2 * n) τ)
    {x : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hx : holonomicComplexes X x) {j r : ℤ} (hr : (d : ℤ) + j = r)
    (z : ShiftedHom x ((singleFunctor _ 0).obj (structureModuleOfDim X n)) j)
    (hz : (z.map (pushforwardDModule g).mapDerivedCategory).comp
      (fromImage (pushforwardDModule g) τ) hr = 0) : z = 0 := by
  let O := structureModuleOfDim X n
  obtain ⟨τ₀, h₀⟩ := exists_detecting hγ n
  have hO := isHolonomicDModule_structureModuleOfDim (X := X) n
  obtain ⟨t, ht⟩ := exists_isPerfect X n
  have := ht.finite
  have : FiniteDimensional k (Ext O O 0) := FiniteDimensional.of_injective _
    (ht.bijective O hO 0 (2 * n) (zero_add _)).1
  have : FiniteDimensional k (O ⟶ O) := Module.Finite.equiv (Ext.linearEquiv₀ (R := k))
  exact eq_zero_of_map_comp_fromImage (k := k) (pushforwardDModule g) (holonomicComplexes_single hO)
    h₀ (hgen _ hO 0 (Nat.zero_le _)) hx hr z hz

omit [IsProper Y.hom] [IsAlgClosed k] in
/-- **A fundamental class detects maps into holonomic complexes.** -/
theorem eq_zero_of_overImage_comp {n : ℕ}
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hK : holonomicComplexes X K) (f : (singleFunctor _ 0).obj (structureModuleOfDim X n) ⟶ K)
    (hf : overImage (pushforwardDModule g) (gysinClassPart γ (n + d) n) ≫
      ((pushforwardDModule g).mapDerivedCategory.map f)⟦(d : ℤ)⟧' = 0) : f = 0 := by
  have hγn : gysinShifted g γ n = overImage (pushforwardDModule g) (gysinClassPart γ (n + d) n) :=
    rfl
  refine (ShiftedHom.homEquiv (0 : ℤ) rfl).injective
    (((bijective_gysinShifted (g := g) hγ n hK (show (0 : ℤ) + d = d from zero_add _)).1
      (a₁ := ShiftedHom.mk₀ 0 rfl f) (a₂ := 0) ?_).trans (ShiftedHom.mk₀_zero _ _ 0 rfl).symm)
  simp only [ShiftedHom.map_mk₀, ShiftedHom.comp_mk₀]
  rw [hγn, hf, ShiftedHom.map_zero, ShiftedHom.comp_zero]

variable {Z : Set X.left} {W : Set Y.left} (hZ : IsClosed Z) (hW : IsClosed W)
  (hsub : ∀ x ∈ Z, g.left x ∈ W)

set_option maxHeartbeats 1600000 in
/-- **Pushing extensions from a closed subset to its image is injective.** -/
theorem injective_push_image (hWZ : W ⊆ g.left '' Z) {n : ℕ}
    {τ : Ext ((pushforwardDModule g).obj (structureModuleOfDim X n))
      (structureModuleOfDim Y (n + d)) d}
    (hgen : IsGenerating (pushforwardDModule g) IsHolonomicDModule (2 * n) τ) (i : ℕ)
    [PreservesFiniteLimits (extendByZero (R := differentialOperatorSheaf Y) hW.isLocallyClosed)]
    [PreservesFiniteColimits (extendByZero (R := differentialOperatorSheaf Y) hW.isLocallyClosed)] :
    Function.Injective (pushExt (k := k) (pushforwardDModule g) (gysinClassPart γ (n + d) n) τ
      (extendByZero hZ.isLocallyClosed) (extendByZero hW.isLocallyClosed)
      (supportComparison g hZ hW hsub) i) := by
  refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
  -- the supported parts
  obtain ⟨D₀, e, hD₀, hD₀Z, he, -⟩ := exists_supportedPart hZ
    ((holonomicComplexes X).le_shift (i : ℤ) _
      (holonomicComplexes_single (isHolonomicDModule_structureModuleOfDim n)))
  obtain ⟨C, c, hC, hCW, hc, hc'⟩ := exists_supportedPart hW
    ((holonomicComplexes Y).le_shift (((i + d : ℕ) : ℤ)) _
      (holonomicComplexes_single (isHolonomicDModule_structureModuleOfDim (n + d))))
  obtain ⟨D, hD, ⟨φ⟩⟩ := exists_iso_image (g := g) hC fun l y hy =>
    hCW l y fun h => hy (Set.image_subset_range _ _ (hWZ h))
  have hDZ : supportedOn Z D := fun l x hx => by
    refine (supportedOn_image_iff (g := g) hW D).1 (fun l' y hy => ?_) l x fun h => hx ?_
    · exact (hCW l' y hy).of_iso
        ((SheafOfModules.stalkAb _ y).mapIso ((homologyFunctor _ l').mapIso φ))
    · obtain ⟨x', hx', he⟩ := hWZ h
      exact g.left.isClosedEmbedding.injective he ▸ hx'
  obtain ⟨v, hv⟩ := (hc _ ((supportedOn_image_iff (g := g) hW D₀).2 fun l x hx =>
    hD₀Z l x fun h => hx (hsub x h))).2
      ((ShiftedHom.map (a := (i : ℤ)) e (pushforwardDModule g).mapDerivedCategory).comp
        (fromImage (pushforwardDModule g) τ) (show (d : ℤ) + i = (i + d : ℕ) by omega))
  -- the comparison of the supported parts is a split monomorphism
  obtain ⟨v', hv'⟩ : ∃ v', v ≫ v' = 𝟙 _ := by
    obtain ⟨u₀, hu₀⟩ := (bijective_mapDerivedCategory_pushforward (g := g) D₀ D hD.1).2
      (v ≫ φ.inv)
    obtain ⟨x, a, δ, hT⟩ := distinguished_cocone_triangle₁ u₀
    have hx : holonomicComplexes X x :=
      ObjectProperty.ext_of_isTriangulatedClosed₁ _ _ hT hD₀ hD
    have ha : a ≫ u₀ = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have hav : (pushforwardDModule g).mapDerivedCategory.map a ≫ v = 0 := by
      rw [← cancel_mono φ.inv, zero_comp, Category.assoc]
      exact (congrArg (_ ≫ ·) hu₀.symm).trans
        (((Functor.map_comp _ _ _).symm.trans (congrArg _ ha)).trans (Functor.map_zero _ _ _))
    have hae : a ≫ e = 0 := by
      refine eq_zero_of_map_comp_generates hγ hgen hx
        (show (d : ℤ) + i = (i + d : ℕ) by omega) (a ≫ e) ?_
      rw [← ShiftedHom.mk₀_comp (M := ℤ) 0 rfl a e, ShiftedHom.map_comp, ShiftedHom.map_mk₀,
        ShiftedHom.comp_assoc _ _ _ _ (show (d : ℤ) + i = (i + d : ℕ) by omega) (by omega),
        ShiftedHom.mk₀_comp]
      exact ((congrArg (_ ≫ ·) hv.symm).trans (Category.assoc _ _ _).symm).trans
        ((congrArg (· ≫ c) hav).trans zero_comp)
    have ha0 : a = 0 :=
      (he x (supportedOn_obj₁ hZ hT hD₀Z hDZ)).1 (hae.trans zero_comp.symm)
    obtain ⟨s, hs⟩ := Triangle.yoneda_exact₂ _ hT (𝟙 D₀)
      (show a ≫ 𝟙 _ = 0 by rw [ha0, zero_comp])
    refine ⟨φ.inv ≫ (pushforwardDModule g).mapDerivedCategory.map s, ?_⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hu₀.symm).trans
      ((Functor.map_comp _ _ _).symm.trans ((congrArg _ hs.symm).trans
        (CategoryTheory.Functor.map_id _ _))))
  -- the pushed extension
  obtain ⟨y, hy⟩ := (he _ (supportedOn_single_extendByZero hZ _)).2 b.hom
  replace hy : y ≫ e = b.hom := hy
  suffices hy0 : y = 0 by
    refine Ext.homEquiv.injective (hy.symm.trans ?_)
    rw [hy0]
    exact zero_comp.trans (Ext.zero_hom ..).symm
  refine eq_zero_of_restrictToClosed_comp hZ hD₀.1 hD₀Z y ?_
  have key := @map_comp_eq_zero_of_push (SheafOfModules.{u} (differentialOperatorSheaf X)) _ _ _ _
    (SheafOfModules.{u} (differentialOperatorSheaf Y)) _ _ _ _ (pushforwardDModule g) _ _ _
  refine key _ b τ (gysinClassPart γ (n + d) n)
    (restrictToClosed _ hZ) (restrictToClosed _ hW) ?_ y e hy c hv hv'
    (hc' _ _ (supportedOn_single_extendByZero hW _)) (eq_zero_of_overImage_comp hγ hD₀) hb
  rw [map_restrictToClosed_eq g hZ hW hsub, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero, comp_mk₀_restrictToClosed hW,
    Ext.comp_assoc_of_third_deg_zero]

/-- **Pushing from a closed subset to its image is injective.** -/
theorem isPushInjectiveAlong_image (hW : IsClosed (g.left '' Z)) (a : ℕ) :
    IsPushInjectiveAlong (k := k) (F := pushforwardDModule g) (fun n => gysinClassPart γ (n + d) n)
      (supportComparison g hZ hW fun x hx => ⟨x, hx, rfl⟩) IsHolonomicDModule a := by
  constructor
  exact fun n i _ τ hτ _ _ => injective_push_image hγ hZ hW _ subset_rfl hτ i

end SatakeTheory.CupTransfer

end
