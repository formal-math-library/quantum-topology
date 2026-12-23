import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.OperatorVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.CrystalFibre
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PoleProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.UnitScalars
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.SingleCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.FlatPullback
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# The fibre of the crystal of the differential operators

The crystal of the D-module of operators on an affine open `W` of a smooth curve has, at a point of
`W`, a fibre with a countable basis.  The basis comes from the divided powers of a derivation, which
are a basis of the fibre of the D-module itself, since the fibres of the crystals of flat D-modules
are the crystals of their fibres.

## Main results

* `SatakeTheory.CoarseFunctor.exists_basis_of_iso`: bases of the values of a functor that is computed
  by another one.
* `SatakeTheory.CoarseFunctor.exists_operatorFibre`: the basis of the fibre, and the action of the
  operators on it.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  Opposite SSet
open DerivedCategory (singleFunctor)
open DerivedGeometry.SmoothCrystals (fromKFlat)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Functors that preserve coproducts keep the universal property of a family of maps. -/
theorem bijective_map_comp {C D J : Type*} [Category* C] [Category* D] {o M : C} {m : J → (o ⟶ M)}
    (hm : ∀ Q, Function.Bijective fun (g : M ⟶ Q) j => m j ≫ g) (F : C ⥤ D)
    [PreservesColimitsOfShape (Discrete J) F] (Q : D) :
    Function.Bijective fun (g : F.obj M ⟶ Q) j => F.map (m j) ≫ g := by
  have h : IsColimit (Cofan.mk M m) := Cofan.IsColimit.mk _
    (fun s => (Equiv.ofBijective _ (hm s.pt)).symm s.inj)
    (fun s j => congrFun ((Equiv.ofBijective _ (hm s.pt)).apply_symm_apply s.inj) j)
    fun s g hg => (Equiv.ofBijective _ (hm s.pt)).eq_symm_apply.2 (funext hg)
  have h' := isColimitCofanMkObjOfIsColimit F _ _ h
  exact ⟨fun g g' e => Cofan.IsColimit.hom_ext h' _ _ (congrFun e),
    fun φ => ⟨Cofan.IsColimit.desc h' φ, funext (Cofan.IsColimit.fac h' φ)⟩⟩

section Computed

variable {A B D D' : Type*} [Category* A] [Category* B] [Category* D] [Category* D']
  {P : ObjectProperty A} {Φ : A ⥤ D} {T : D ⥤ D'} {t : A ⥤ B} {F : B ⥤ D'}
  (θ : P.ι ⋙ Φ ⋙ T ≅ P.ι ⋙ t ⋙ F) {o : B} {e : D} (i : T.obj e ≅ F.obj o)

variable [T.Full] (M : P.FullSubcategory)

/-- A map to a value of the functor `Φ` that is given by a map to the value of `t`. -/
def valueMap (m : o ⟶ t.obj M.obj) : e ⟶ Φ.obj M.obj :=
  T.preimage (i.hom ≫ F.map m ≫ θ.inv.app M)

theorem map_valueMap (m : o ⟶ t.obj M.obj) :
    T.map (valueMap θ i M m) = i.hom ≫ F.map m ≫ θ.inv.app M :=
  T.map_preimage _

variable {M}

theorem valueMap_comp [T.Faithful] {N : P.FullSubcategory} (m : o ⟶ t.obj M.obj)
    (f : M.obj ⟶ N.obj) : valueMap θ i M m ≫ Φ.map f = valueMap θ i N (m ≫ t.map f) := by
  refine T.map_injective ?_
  have h := θ.inv.naturality (ObjectProperty.homMk f : M ⟶ N)
  simp only [Functor.comp_map, ObjectProperty.ι_map] at h
  rw [T.map_comp, map_valueMap, map_valueMap, F.map_comp]
  simp only [Category.assoc]
  exact congrArg (fun g => i.hom ≫ F.map m ≫ g) h.symm

theorem bijective_valueMap_comp [T.IsEquivalence] {J : Type*}
    [PreservesColimitsOfShape (Discrete J) F] {m : J → (o ⟶ t.obj M.obj)}
    (hm : ∀ Q, Function.Bijective fun (g : t.obj M.obj ⟶ Q) j => m j ≫ g) (Q : D) :
    Function.Bijective fun (g : Φ.obj M.obj ⟶ Q) j => valueMap θ i M (m j) ≫ g := by
  let hT := Functor.FullyFaithful.ofFullyFaithful T
  let a : (J → (e ⟶ Q)) ≃ (J → (F.obj o ⟶ T.obj Q)) :=
    Equiv.piCongrRight fun _ => hT.homEquiv.trans (i.homCongr (Iso.refl _))
  let b : (Φ.obj M.obj ⟶ Q) ≃ (F.obj (t.obj M.obj) ⟶ T.obj Q) :=
    hT.homEquiv.trans ((θ.app M).homCongr (Iso.refl _))
  have h : (fun (g : Φ.obj M.obj ⟶ Q) j => valueMap θ i M (m j) ≫ g) =
      a.symm ∘ (fun g j => F.map (m j) ≫ g) ∘ b := by
    funext g
    refine a.eq_symm_apply.2 (funext fun j => ?_)
    change i.inv ≫ T.map (valueMap θ i M (m j) ≫ g) ≫ 𝟙 _ =
      F.map (m j) ≫ θ.inv.app M ≫ T.map g ≫ 𝟙 _
    simp [map_valueMap]
  rw [h]
  exact a.symm.bijective.comp ((bijective_map_comp hm F _).comp b.bijective)

theorem valueMap_eq_zero_iff [Preadditive B] [Preadditive D] [Preadditive D'] [T.Additive]
    [F.Additive] [T.Faithful] [F.Faithful] (m : o ⟶ t.obj M.obj) :
    valueMap θ i M m = 0 ↔ m = 0 := by
  rw [← T.map_eq_zero_iff, map_valueMap, Preadditive.IsIso.comp_left_eq_zero,
    Preadditive.IsIso.comp_right_eq_zero, F.map_eq_zero_iff]

theorem valueMap_sum_smul {k : Type*} [Semiring k] [Preadditive B] [Preadditive D]
    [Preadditive D'] [Linear k B] [Linear k D] [Linear k D'] [T.Additive] [T.Linear k] [T.Faithful]
    [F.Additive] (hF : ∀ c : k, F.map (c • 𝟙 o) = c • 𝟙 _) {J : Type*} (s : Finset J) (c : J → k)
    (m : J → (o ⟶ t.obj M.obj)) :
    valueMap θ i M (∑ j ∈ s, c j • m j) = ∑ j ∈ s, c j • valueMap θ i M (m j) := by
  have h (j : J) : F.map (c j • m j) = c j • F.map (m j) := by
    rw [← Category.id_comp (m j), ← Linear.smul_comp, F.map_comp, hF, Linear.smul_comp,
      Category.id_comp, Category.id_comp]
  refine T.map_injective ?_
  simp only [map_valueMap, T.map_sum, F.map_sum, h, T.map_smul, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]

omit [T.Full] in
include θ i in
/-- **Bases of the values of a functor** that is computed by another one. -/
theorem exists_basis_of_iso {k : Type*} [Semiring k] [Preadditive B] [Preadditive D]
    [Preadditive D'] [Linear k B] [Linear k D] [Linear k D'] [T.IsEquivalence] [T.Additive]
    [T.Linear k] [F.Faithful] [F.Additive] {J : Type*} [PreservesColimitsOfShape (Discrete J) F]
    (hF : ∀ c : k, F.map (c • 𝟙 o) = c • 𝟙 _) {M : A} (hM : P M) (m : J → (o ⟶ t.obj M))
    (hm : ∀ Q, Function.Bijective fun (g : t.obj M ⟶ Q) j => m j ≫ g) :
    ∃ δ : J → (e ⟶ Φ.obj M),
      (∀ Q, Function.Bijective fun (g : Φ.obj M ⟶ Q) j => δ j ≫ g) ∧
      (∀ (f : M ⟶ M) j (s : Finset J) (c : J → k), m j ≫ t.map f = ∑ b ∈ s, c b • m b →
        δ j ≫ Φ.map f = ∑ b ∈ s, c b • δ b) ∧
      ∀ {N : A} (_ : P N) (f : M ⟶ N) j, δ j ≫ Φ.map f = 0 ↔ m j ≫ t.map f = 0 := by
  let M' : P.FullSubcategory := ⟨M, hM⟩
  refine ⟨fun j => valueMap θ i M' (m j), bijective_valueMap_comp θ i (M := M') hm,
    fun f j s c h => ?_, fun {N} hN f j => ?_⟩
  · refine (valueMap_comp θ i (M := M') (N := M') (m j) f).trans ?_
    rw [h]
    exact valueMap_sum_smul θ i (M := M') hF s c m
  · rw [valueMap_comp θ i (M := M') (N := ⟨N, hN⟩) (m j) f]
    exact valueMap_eq_zero_iff θ i (M := ⟨N, hN⟩) _

end Computed

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]
  [hD : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}

omit hD in
/-- Multiples of sheaves that are isomorphic to the structure sheaf. -/
theorem sectionScalar_eq_smul {Y : Prestack k} {K : StableHomotopy (isStableCategory_qcoh Y)}
    (u : K ≅ unitObject Y) (c : k) : (sectionScalar K c : K ⟶ K) = c • 𝟙 K := by
  refine (cancel_mono u.hom).1 (Eq.trans (b := u.hom ≫ (sectionScalar (unitObject Y) c :
    unitObject Y ⟶ unitObject Y)) (sectionScalar_comp u.hom c) ?_)
  rw [sectionScalar_unitObject, Linear.comp_smul, Category.comp_id, Linear.smul_comp,
    Category.id_comp]

/-- Scalars act on the crystal of the functions. -/
theorem crystalOf_map_smul_id {X : (smoothSeparatedFiniteType k).FullSubcategory}
    (hL : ∀ K (c : k), (E X).map (c • 𝟙 K) = sectionScalar ((E X).obj K) c)
    (u : (crystalOf E X).obj (DModule.structureSheaf X.obj) ≅
      unitObject (schemePrestack X.obj).deRham) (c : k) :
    (crystalOf E X).map (c • 𝟙 (DModule.structureSheaf X.obj)) = c • 𝟙 _ := by
  refine Eq.trans ((congrArg (E X).map ?_).trans (hL _ c)) (sectionScalar_eq_smul u c)
  rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id]

/-- The crystals of D-modules form a faithful functor that preserves countable sums. -/
theorem crystalOf_properties {X : (smoothSeparatedFiniteType k).FullSubcategory}
    (hE : IsCrystalComparison X (E X)) : (crystalOf E X).Faithful ∧ (crystalOf E X).Additive ∧
      PreservesColimitsOfShape (Discrete ℕ) (crystalOf E X) := by
  have : (E X).IsEquivalence := hE.isEquivalence
  have : IsNoetherian X.obj.left :=
    SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType X.property
  have := preservesCoproducts_single (E X) (ULift.{u} ℕ)
  have : (E X).Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨inferInstance, inferInstance,
    preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift) _⟩

/-- The fibres of the crystals of flat D-modules. -/
theorem nonempty_fibre_iso {X : (smoothSeparatedFiniteType k).FullSubcategory}
    {x : smoothPoint k ⟶ X} (hT : Nonempty (transferKFlat x.hom ⋙
      (fromKFlat (smoothPoint k).obj ⋙ DerivedCategory.Q) ⋙ E (smoothPoint k) ≅
        ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙ hoPull ((schemeDeRham k).map x.hom)))
    {z : point k ⟶ (schemePrestack X.obj).deRham}
    (hz : toPoint _ ≫ z = (schemeDeRham k).map x.hom) :
    Nonempty ((flatDModules X.obj).ι ⋙ (crystalOf E X ⋙ hoPull z) ⋙
        hoPull (toPoint (schemePrestack (smoothPoint k).obj).deRham) ≅
      (flatDModules X.obj).ι ⋙ transferDModule x.hom ⋙ crystalOf E (smoothPoint k)) := by
  obtain ⟨i⟩ := hT
  obtain ⟨θ⟩ := nonempty_flatCrystal_pullback_iso x i
  exact ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft (crystalOf E X) (hoPullComp hz)) ≪≫ θ⟩

/-- The crystals of the D-modules on the point. -/
theorem exists_pointCrystals (hE : ∀ X, IsCrystalComparison X (E X))
    (hL : ∀ X K (c : k), (E X).map (c • 𝟙 K) = sectionScalar ((E X).obj K) c)
    (u : (crystalOf E (smoothPoint k)).obj (DModule.structureSheaf (smoothPoint k).obj) ≅
      unitObject (schemePrestack (smoothPoint k).obj).deRham) :
    ∃ F : DModule (Point.point k) ⥤
        StableHomotopy (isStableCategory_qcoh (schemePrestack (smoothPoint k).obj).deRham),
      F = crystalOf E (smoothPoint k) ∧ F.Faithful ∧ F.Additive ∧
      PreservesColimitsOfShape (Discrete ℕ) F ∧
      Nonempty (F.obj (DModule.structureSheaf (Point.point k)) ≅ unitObject _) ∧
      ∀ c : k, F.map (c • 𝟙 (DModule.structureSheaf (Point.point k))) = c • 𝟙 _ :=
  have h := crystalOf_properties (hE (smoothPoint k))
  ⟨crystalOf E (smoothPoint k), rfl, h.1, h.2.1, h.2.2, ⟨u⟩, crystalOf_map_smul_id (hL _) u⟩

/-- **The fibre of the crystal of the operators at a point of a curve.** It has a basis that is dual
to the powers of a uniformiser `s`: an operator `P` acts on it from the right by the coefficients of
the power series of the functions `P (s ^ b)`. -/
theorem exists_operatorFibre (hE : ∀ X, IsCrystalComparison X (E X))
    (hL : ∀ X K (c : k), (E X).map (c • 𝟙 K) = sectionScalar ((E X).obj K) c)
    (hT : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
      Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
        ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙ hoPull ((schemeDeRham k).map f.hom)))
    (hO : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, Nonempty ((crystalOf E X).obj
      (DModule.structureSheaf X.obj) ≅ unitObject (schemePrestack X.obj).deRham))
    {X : (smoothSeparatedFiniteType k).FullSubcategory} [X.obj.left.IsSeparated]
    [SmoothOfRelativeDimension 1 X.obj.hom] {x : smoothPoint k ⟶ X}
    {z : point k ⟶ (schemePrestack X.obj).deRham}
    (hz : toPoint _ ≫ z = (schemeDeRham k).map x.hom)
    {W : X.obj.left.Opens} (hW : IsAffineOpen W) {hx : ratPointImage x.hom ∈ W}
    {s : Γ(X.obj.left, W)} (hs : IsUniformizerAt x.hom (X.obj.left.presheaf.germ W _ hx s)) :
    let Φ := crystalOf E X ⋙ hoPull z
    ∃ δ : ℕ → (unitObject (point k) ⟶ Φ.obj (extendOperators hW)),
      (∀ Q : StableHomotopy (isStableCategory_qcoh (point k)),
        Function.Bijective fun (g : Φ.obj (extendOperators hW) ⟶ Q) j => δ j ≫ g) ∧
      (∀ (P : OperatorsOn W) (j N : ℕ),
        (∀ b ≥ N, (seriesAt hs (P.1 ⟨W, le_rfl⟩ (s ^ b))).coeff j = 0) →
        δ j ≫ Φ.map (timesOperator hW hW le_rfl P) =
          ∑ b ∈ Finset.range N, (seriesAt hs (P.1 ⟨W, le_rfl⟩ (s ^ b))).coeff j • δ b) ∧
      ∀ j, δ j ≫ Φ.map (timesSectionHom hW hW le_rfl (M := DModule.structureSheaf X.obj)
        (1 : Γ(X.obj.left, W))) = 0 ↔ j ≠ 0 := by
  intro Φ
  have : IsIso (schemePrestack (smoothPoint k).obj).deRham.proj :=
    isIso_proj_schemeDeRham_final (k := k)
  have : (hoPull (toPoint (schemePrestack (smoothPoint k).obj).deRham)).IsEquivalence :=
    StableHomotopy.isEquivalence_map
      (LanglandsSpectral.RK1.isEquivalence_underlyingPullback_toPoint_of_isIso k _)
  obtain ⟨u⟩ := hO (smoothPoint k)
  obtain ⟨F, hF, _, _, _, ⟨u'⟩, hF'⟩ := exists_pointCrystals hE hL u
  have θ : Nonempty ((flatDModules X.obj).ι ⋙ (crystalOf E X ⋙ hoPull z) ⋙
        hoPull (toPoint (schemePrestack (smoothPoint k).obj).deRham) ≅
      (flatDModules X.obj).ι ⋙ transferDModule (Y := Point.point k) x.hom ⋙ F) :=
    hF ▸ nonempty_fibre_iso (hT x) hz
  obtain ⟨θ⟩ := θ
  obtain ⟨m, h₁, h₂, h₃⟩ := exists_fibreBasis hW hs
  obtain ⟨δ, h₁', h₂', h₃'⟩ := exists_basis_of_iso θ (eqToIso (hoPull_obj_unitObject _) ≪≫ u'.symm)
    hF' (flatDModules_extendOperators hW) m h₁
  exact ⟨δ, h₁', fun P j N hN => h₂' _ j _ _ (h₂ P j N hN), fun j =>
    (h₃' (flatDModules_extendAffine hW (flatDModules_structureSheaf X.obj)) _ j).trans (h₃ j)⟩

end SatakeTheory.CoarseFunctor
