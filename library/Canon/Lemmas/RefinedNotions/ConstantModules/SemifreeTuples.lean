import Canon.Lemmas.DerivedGeometry.DG.SemifreeTensorQuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeCategory
import Canon.Lemmas.DerivedGeometry.DGModule.TupleTwoOutOfThree
import Canon.Lemmas.InfinityCat.LocalizationBridge
import Canon.Lemmas.InfinityCat.RelativeLocalization.OperatorSegal
import Canon.Lemmas.InfinityCat.RelativeLocalization.PowerRecognition
import Canon.Lemmas.InfinityCat.RelativeLocalization.TransportsAlong
import Canon.Lemmas.RefinedNotions.ConstantModules.Constants
import Canon.Lemmas.SatakeTheory.ForgetfulFunctor.SemifreeComplex

/-!
# Tuples of semifree modules

The tuples of semifree modules of one length are the power of the category of semifree modules,
and tensor products keep quasi-isomorphisms.  So a symmetric monoidal map out of all tuples is the
localisation at the quasi-isomorphisms as soon as it is so on single modules.

## Main definitions and results

* `RefinedNotions.ConstantModules.tupleFunctor R n`: the power as the tuples of length `n`;
* `RefinedNotions.ConstantModules.isStableVertical_verticalQuasiIsos`: tensor products keep
  quasi-isomorphisms;
* `RefinedNotions.ConstantModules.isOperatorCategory_toFinPtd`: the tuples are a category of
  operators, and quasi-isomorphisms are detected by the members;
* `RefinedNotions.ConstantModules.isLocalizationAt_of_modules`,
  `RefinedNotions.ConstantModules.isLocalization_of_modules`: the recognition.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat SSet

noncomputable section

namespace RefinedNotions.ConstantModules

open DerivedGeometry DerivedGeometry.Koszul Operators RelativeLocalization

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {n : ℕ}

/-- A family of modules as a tuple. -/
abbrev tupleOf (M : Fin n → SemifreeModuleCat R.obj) : SemifreeOperators R :=
  ⟨FinPtd.of n, M⟩

section

variable {L M N : Fin n → SemifreeModuleCat R.obj}

/-- A family of maps of modules, as a map of tuples. -/
def familyMap (f : M ⟶ N) : tupleOf M ⟶ tupleOf N :=
  ⟨ModuleTuple.unaryHom (X := (tupleOf M).toModuleTuple) (Y := (tupleOf N).toModuleTuple)
    (𝟙 R) (𝟙 (FinPtd.of.{u} n)) id (fun j => ModuleTuple.fibre_id j)
    fun j => ModuleTuple.toRestrictId (f j).hom, rfl⟩

/-- A map followed by a family of maps of modules: there is no sign. -/
theorem comp_familyMap_maps {X : SemifreeOperators R} (F : X ⟶ tupleOf M) (f : M ⟶ N) (j : Fin n)
    (x : ∀ a, ((X.obj a).toDGModule).Homog) :
    ((F ≫ familyMap f).1.maps j).toFun x = (f j).hom.toLinearMap ((F.1.maps j).toFun x) :=
  ModuleTuple.comp_unaryHom_maps (X := (tupleOf M).toModuleTuple) (Y := (tupleOf N).toModuleTuple)
    (𝟙 R) (𝟙 (FinPtd.of.{u} n)) id (fun j => ModuleTuple.fibre_id j)
    (fun j => ModuleTuple.toRestrictId (f j).hom) F.1 j x

variable (M) in
theorem familyMap_id : familyMap (𝟙 M) = 𝟙 (tupleOf M) :=
  Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl)

theorem familyMap_comp (f : L ⟶ M) (g : M ⟶ N) : familyMap (f ≫ g) = familyMap f ≫ familyMap g :=
  Subtype.ext (ModuleTuple.Hom.ext (Category.id_comp _).symm (Category.id_comp _).symm fun j x =>
    (comp_familyMap_maps (familyMap f) g j x).symm)

/-- The maps of tuples determine the maps of modules. -/
theorem familyMap_injective : Function.Injective (familyMap (M := M) (N := N)) :=
    fun f g h => funext fun a => by
  refine InducedCategory.hom_ext (DGModule.Hom.ext (LinearMap.ext fun x => ?_))
  induction x using DGModule.induction_on with
  | h₀ => rw [map_zero, map_zero]
  | hadd u v hu hv => rw [map_add, map_add, hu, hv]
  | hmem m u hu =>
    have h' := congrArg (fun K : tupleOf M ⟶ tupleOf N => (K.1.maps a).toFun
      (DGModule.slot (fun b => DGModule.zeroHomog _) a ⟨m, u, hu⟩)) h
    have hs (f : M ⟶ N) : ((familyMap f).1.maps a).toFun
        (DGModule.slot (fun b => DGModule.zeroHomog _) a ⟨m, u, hu⟩) = (f a).hom.toLinearMap u := by
      change (f a).hom.toLinearMap (DGModule.slot (M := fun b => (M b).toDGModule)
        (fun b => DGModule.zeroHomog _) a ⟨m, u, hu⟩ a).val = _
      simp
    exact (hs f).symm.trans (h'.trans (hs g))

/-- Every map of tuples over the identity of positions is a family of maps of modules. -/
theorem exists_eq_familyMap (F : tupleOf M ⟶ tupleOf N)
    (hF : F.1.indexHom = 𝟙 (FinPtd.of.{u} n)) : ∃ f : M ⟶ N, F = familyMap f := by
  obtain ⟨⟨φ, α, G⟩, hφ⟩ := F
  obtain rfl : φ = 𝟙 R := hφ
  obtain rfl : α = 𝟙 (FinPtd.of.{u} n) := hF
  choose g hg using fun a => MultilinearMap.exists_hom_eq (A := R.obj) (G a)
    (ModuleTuple.fibre_id (n := FinPtd.of.{u} n) a)
  exact ⟨fun a => InducedCategory.homMk (g a),
    Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun a x => hg a x)⟩

end

variable (R n) in
/-- Families of modules, as the tuples of one length. -/
def tupleFunctor :
    (Fin n → SemifreeModuleCat R.obj) ⥤
      (SemifreeOperators.toFinPtd R).Fiber (FinPtd.of.{u + 1} n) where
  obj M := ⟨tupleOf M, rfl⟩
  map f := ⟨familyMap f, IsHomLift.map (SemifreeOperators.toFinPtd R) (familyMap f)⟩
  map_id M := Subtype.ext (familyMap_id M)
  map_comp f g := Subtype.ext (familyMap_comp f g)

instance : (tupleFunctor R n).Faithful where
  map_injective h := familyMap_injective (congrArg Subtype.val h)

instance : (tupleFunctor R n).Full where
  map_surjective {M N} F := by
    have h : F.1.1.indexHom = 𝟙 (FinPtd.of.{u} n) :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ (SemifreeOperators.toFinPtd R)
        (tupleOf M) (tupleOf N) (𝟙 (FinPtd.of.{u + 1} n)) F.1 F.2).symm
    obtain ⟨f, hf⟩ := exists_eq_familyMap F.1 h
    exact ⟨f, Subtype.ext hf.symm⟩

instance : (tupleFunctor R n).EssSurj where
  mem_essImage := by
    rintro ⟨⟨⟨m⟩, K⟩, h⟩
    obtain rfl : m = n := congrArg ULift.down h
    exact ⟨K, ⟨Iso.refl _⟩⟩

instance : (tupleFunctor R n).IsEquivalence where

variable {M N : Fin n → SemifreeModuleCat R.obj}

/-- A family of maps is a quasi-isomorphism of tuples exactly when each member is one. -/
theorem isQuasiIso_familyMap_iff (f : M ⟶ N) : ModuleTuple.IsQuasiIso (familyMap f).1 ↔
    ∀ a, SemifreeModuleCat.quasiIsomorphisms R.obj (f a) :=
  let F : (⟨R, FinPtd.of n, fun a => (M a).toDGModule⟩ : ModuleTuple.{u} k) ⟶
    ⟨R, FinPtd.of n, fun a => (N a).toDGModule⟩ := (familyMap f).1
  have : IsIso F.indexHom := inferInstanceAs (IsIso (𝟙 (FinPtd.of.{u} n)))
  ModuleTuple.isQuasiIso_iff (f := F) (fun j => ModuleTuple.fibre_id j) (q := fun j => (f j).hom)
    fun _ _ => rfl

variable (M) in
/-- The projection of a tuple to its member at a position. -/
def memberProjection (a : Fin n) : tupleOf M ⟶ tupleOf fun _ : Fin 1 => M a :=
  ⟨(tupleOf M).toModuleTuple.projHom a, rfl⟩

theorem memberProjection_natural (f : M ⟶ N) (a : Fin n) :
    familyMap f ≫ memberProjection N a =
      memberProjection M a ≫ familyMap (fun _ : Fin 1 => f a) :=
  Subtype.ext (ModuleTuple.Hom.ext rfl ((Category.id_comp _).trans (Category.comp_id _).symm)
    fun j x => (ModuleTuple.comp_projHom_maps (X := (tupleOf N).toModuleTuple) a
      (familyMap f).1 j x).trans
        (comp_familyMap_maps (memberProjection M a) (fun _ : Fin 1 => f a) j x).symm)

variable (R n) in
/-- The projections to the members, as a transformation. -/
def memberProjections (a : Fin n) : tupleFunctor R n ⋙ Functor.Fiber.fiberInclusion ⟶
    (componentTuple n a ⋙ tupleFunctor R 1) ⋙ Functor.Fiber.fiberInclusion where
  app M := memberProjection M a
  naturality _ _ f := memberProjection_natural f a

variable (M) in
/-- The projection to a member is strongly coCartesian. -/
theorem isStronglyCocartesian_memberProjection (a : Fin n) :
    (SemifreeOperators.toFinPtd R).IsStronglyCocartesian (FinPtd.rho.{u + 1} n a)
      (memberProjection M a) :=
  (isUniversalArrow_of_isLevelLift (memberProjection M a) (ModuleTuple.isLevelLift_projHom
    (X := (tupleOf M).toModuleTuple) a fun b => ⟨M b, rfl⟩)).isStronglyCocartesian
      (IsHomLift.map (SemifreeOperators.toFinPtd R) (memberProjection M a))

/-! ### Tensor products keep quasi-isomorphisms -/

variable (M) in
/-- The tuple of the tensor products over the fibres of a pointed map. -/
abbrev tensorTuple {m : ℕ} (α : FinPtd.of.{u} n ⟶ FinPtd.of m) : Fin m → SemifreeModuleCat R.obj :=
  fun j => semifreeTensor (𝟙 R : R ⟶ R).hom M (fibre α j)

variable (M) in
/-- The universal multilinear map to the tensor products. -/
def toTensor {m : ℕ} (α : FinPtd.of.{u} n ⟶ FinPtd.of m) : tupleOf M ⟶ tupleOf (tensorTuple M α) :=
  ⟨ModuleTuple.tensorHom (𝟙 R) M α, rfl⟩

variable (M) in
/-- The universal multilinear map is strongly coCartesian. -/
theorem isStronglyCocartesian_toTensor {m : ℕ} (α : FinPtd.of.{u} n ⟶ FinPtd.of m) :
    (SemifreeOperators.toFinPtd R).IsStronglyCocartesian
      (show (SemifreeOperators.toFinPtd R).obj (tupleOf M) ⟶ FinPtd.of.{u + 1} m from α)
      (toTensor M α) :=
  (isUniversalArrow_of_isLevelLift _
    (ModuleTuple.isLevelLift_tensorHom (𝟙 R) M α)).isStronglyCocartesian
      (IsHomLift.map (SemifreeOperators.toFinPtd R) (toTensor M α))

/-- Every pointed map has a strongly coCartesian lift. -/
theorem exists_isStronglyCocartesian (X : SemifreeOperators R) {d : FinPtd.{u + 1}}
    (α : (SemifreeOperators.toFinPtd R).obj X ⟶ d) : ∃ (Y : SemifreeOperators R) (F : X ⟶ Y),
      (SemifreeOperators.toFinPtd R).IsStronglyCocartesian α F := by
  obtain ⟨m⟩ := d
  exact ⟨_, toTensor X.obj α, isStronglyCocartesian_toTensor X.obj α⟩

/-- Quasi-isomorphisms of modules give a quasi-isomorphism of tensor products. -/
theorem quasiIsomorphisms_of_toTensor {m : ℕ} {α : FinPtd.of.{u} n ⟶ FinPtd.of m} {f : M ⟶ N}
    {g : tensorTuple M α ⟶ tensorTuple N α}
    (h : toTensor M α ≫ familyMap g = familyMap f ≫ toTensor N α)
    (hf : ∀ a, SemifreeModuleCat.quasiIsomorphisms R.obj (f a)) (j : Fin m) :
    SemifreeModuleCat.quasiIsomorphisms R.obj (g j) := by
  refine quasiIsomorphisms_semifreeTensor (M := M) (N := N) (fun a => (f a).hom)
    (fun a _ => hf a) (g j).hom fun x => ?_
  refine (comp_familyMap_maps (toTensor M α) g j x).symm.trans
    ((congrArg (fun K : tupleOf M ⟶ tupleOf (tensorTuple N α) => (K.1.maps j).toFun x) h).trans ?_)
  change ((crossing (familyMap f).1.indexHom _ _).negOnePow : ℤ) •
    (semifreeTensorMap (𝟙 R : R ⟶ R).hom N (fibre α j)).toFun _ = _
  rw [show crossing (familyMap f).1.indexHom _ _ = 0 from crossing_id_eq_zero _ _,
    Int.negOnePow_zero, Units.val_one, one_smul]
  refine (semifreeTensorMap (𝟙 R : R ⟶ R).hom N (fibre α j)).congr' fun a _ =>
    DGModule.Homog.ext ?_ rfl
  exact (Finset.sum_congr (ModuleTuple.fibre_id (n := FinPtd.of.{u} n) a) fun _ _ => rfl).trans
    (Finset.sum_singleton _ a)

variable (R) in
/-- The quasi-isomorphisms of tuples over an identity of positions. -/
def verticalQuasiIsos : MorphismProperty (SemifreeOperators R) := fun X _ F =>
  (SemifreeOperators.toFinPtd R).IsHomLift (𝟙 ((SemifreeOperators.toFinPtd R).obj X)) F ∧
    ModuleTuple.IsQuasiIso F.1

/-- A family of maps is a vertical quasi-isomorphism exactly when its members are
quasi-isomorphisms. -/
theorem verticalQuasiIsos_familyMap_iff (f : M ⟶ N) : verticalQuasiIsos R (familyMap f) ↔
    ∀ a, SemifreeModuleCat.quasiIsomorphisms R.obj (f a) :=
  (and_iff_right (IsHomLift.map (SemifreeOperators.toFinPtd R) (familyMap f))).trans
    (isQuasiIso_familyMap_iff f)

/-- What holds of families of maps of modules holds of every map over an identity of positions. -/
theorem vertical_induction {motive : ∀ {X Y : SemifreeOperators R}, (X ⟶ Y) → Prop}
    (h : ∀ {n : ℕ} {M N : Fin n → SemifreeModuleCat R.obj} (f : M ⟶ N), motive (familyMap f))
    {X Y : SemifreeOperators R} (F : X ⟶ Y)
    (hF : (SemifreeOperators.toFinPtd R).IsHomLift
      (𝟙 ((SemifreeOperators.toFinPtd R).obj X)) F) : motive F := by
  obtain ⟨⟨m⟩, M⟩ := X
  obtain ⟨⟨m'⟩, N⟩ := Y
  obtain rfl : m' = m := congrArg ULift.down (@IsHomLift.codomain_eq _ _ _ _
    (SemifreeOperators.toFinPtd R) _ _ _ _ (𝟙 (FinPtd.of.{u + 1} m)) F hF)
  obtain ⟨f, rfl⟩ := exists_eq_familyMap (M := M) (N := N) F
    (@IsHomLift.eq_of_isHomLift _ _ _ _ (SemifreeOperators.toFinPtd R) (tupleOf M) (tupleOf N)
      (𝟙 (FinPtd.of.{u + 1} m')) F hF).symm
  exact h f

/-- A family of maps that is an isomorphism of tuples consists of isomorphisms. -/
theorem isIso_of_isIso_familyMap (f : M ⟶ N) [IsIso (familyMap f)] : IsIso f := by
  obtain ⟨g, hg⟩ := exists_eq_familyMap (inv (familyMap f))
    ((Category.id_comp _).symm.trans (congrArg (fun K : tupleOf M ⟶ tupleOf M => K.1.indexHom)
      (IsIso.hom_inv_id (familyMap f))))
  refine ⟨g, familyMap_injective ?_, familyMap_injective ?_⟩
  · rw [familyMap_comp, ← hg, IsIso.hom_inv_id, familyMap_id]
  · rw [familyMap_comp, ← hg, IsIso.inv_hom_id, familyMap_id]

/-- An isomorphism of semifree modules is a quasi-isomorphism. -/
theorem quasiIsomorphisms_of_isIso {A B : SemifreeModuleCat R.obj} (f : A ⟶ B) [IsIso f] :
    SemifreeModuleCat.quasiIsomorphisms R.obj f :=
  have h₁ (x) : (inv f).hom.toLinearMap (f.hom.toLinearMap x) = x :=
    congrArg (fun K : A ⟶ A => K.hom.toLinearMap x) (IsIso.hom_inv_id f)
  have h₂ (y) : f.hom.toLinearMap ((inv f).hom.toLinearMap y) = y :=
    congrArg (fun K : B ⟶ B => K.hom.toLinearMap y) (IsIso.inv_hom_id f)
  DGModule.quasiIsomorphisms_of_bijective ⟨Function.LeftInverse.injective h₁,
    Function.RightInverse.surjective h₂⟩ fun _ y hy => ⟨_, (inv f).hom.map_mem hy, h₂ y⟩

variable (R) in
/-- **Tensor products keep quasi-isomorphisms of tuples of semifree modules.** -/
theorem isStableVertical_verticalQuasiIsos :
    IsStableVertical (SemifreeOperators.toFinPtd R) (verticalQuasiIsos R) := by
  have hv : ∀ ⦃X Y : SemifreeOperators R⦄ (F : X ⟶ Y), verticalQuasiIsos R F →
      (SemifreeOperators.toFinPtd R).IsHomLift (𝟙 ((SemifreeOperators.toFinPtd R).obj X)) F :=
    fun _ _ _ h => h.1
  have hiso : ∀ ⦃X Y : SemifreeOperators R⦄ (F : X ⟶ Y) [IsIso F],
      (SemifreeOperators.toFinPtd R).IsHomLift (𝟙 ((SemifreeOperators.toFinPtd R).obj X)) F →
        verticalQuasiIsos R F := fun X Y F hF h => by
    revert hF
    refine vertical_induction (motive := fun F => IsIso F → verticalQuasiIsos R F)
      (fun f hf => (verticalQuasiIsos_familyMap_iff f).2 fun a => ?_) F h
    have := isIso_of_isIso_familyMap f
    have : IsIso (f a) :=
      ⟨inv f a, congrFun (IsIso.hom_inv_id f) a, congrFun (IsIso.inv_hom_id f) a⟩
    exact quasiIsomorphisms_of_isIso (f a)
  have hcomp : ∀ ⦃X Y Z : SemifreeOperators R⦄ (F : X ⟶ Y) (G : Y ⟶ Z), verticalQuasiIsos R F →
      verticalQuasiIsos R G → verticalQuasiIsos R (F ≫ G) := fun X Y Z F G hF hG => by
    have := hF.1
    have e : (SemifreeOperators.toFinPtd R).obj Y = (SemifreeOperators.toFinPtd R).obj X :=
      IsHomLift.codomain_eq (SemifreeOperators.toFinPtd R) (𝟙 _) F
    have : (SemifreeOperators.toFinPtd R).IsHomLift (𝟙 ((SemifreeOperators.toFinPtd R).obj X)) G :=
      e ▸ hG.1
    exact ⟨inferInstance, ModuleTuple.IsQuasiIso.comp hF.2 hG.2 F.2 G.2⟩
  suffices key : ∀ {i j : FinPtd.{u + 1}} (f : i ⟶ j),
      TransportsAlong (SemifreeOperators.toFinPtd R) (verticalQuasiIsos R) f from
    ⟨hv, hiso, hcomp, fun _ _ _ _ _ _ f => @key _ _ f _ _ _ _⟩
  intro i j f
  refine transportsAlong_of_lifts hv hiso hcomp
    (fun X X' φ => ∃ (m : ℕ) (α : FinPtd.of.{u} X.index.card ⟶ FinPtd.of m),
      (⟨X', φ⟩ : Σ Z, X ⟶ Z) = ⟨_, toTensor X.obj α⟩) (fun X hX => ?_) ?_
  · subst hX
    obtain ⟨m⟩ := j
    exact ⟨_, toTensor X.obj f, ⟨m, f, rfl⟩, isStronglyCocartesian_toTensor X.obj f⟩
  · rintro ⟨⟨n⟩, M⟩ X' ⟨⟨n'⟩, N⟩ Y' φ φ' w w' ⟨m, α, h⟩ ⟨m', β, h'⟩ hφ hφ' hw' e hw
    cases h
    cases h'
    let P := SemifreeOperators.toFinPtd R
    have h₁ : P.IsHomLift f (toTensor M α) := hφ.toIsHomLift
    have h₂ : P.IsHomLift f (toTensor N β) := hφ'.toIsHomLift
    obtain rfl : FinPtd.of.{u + 1} n = i := @IsHomLift.domain_eq _ _ _ _ P _ _ _ _ f _ h₁
    obtain rfl : FinPtd.of.{u + 1} m = j := @IsHomLift.codomain_eq _ _ _ _ P _ _ _ _ f _ h₁
    obtain rfl : n' = n := congrArg ULift.down (@IsHomLift.domain_eq _ _ _ _ P _ _ _ _ f _ h₂)
    obtain rfl : m' = m := congrArg ULift.down (@IsHomLift.codomain_eq _ _ _ _ P _ _ _ _ f _ h₂)
    obtain rfl : f = α := @IsHomLift.eq_of_isHomLift _ _ _ _ P (tupleOf M)
      (tupleOf (tensorTuple M α)) f (toTensor M α) h₁
    obtain rfl : f = β := @IsHomLift.eq_of_isHomLift _ _ _ _ P (tupleOf N)
      (tupleOf (tensorTuple N β)) f (toTensor N β) h₂
    obtain ⟨g, rfl⟩ := exists_eq_familyMap w (@IsHomLift.eq_of_isHomLift _ _ _ _ P (tupleOf M)
      (tupleOf N) (𝟙 _) w hw.1).symm
    obtain ⟨g', rfl⟩ := exists_eq_familyMap w' (@IsHomLift.eq_of_isHomLift _ _ _ _ P
      (tupleOf (tensorTuple M f)) (tupleOf (tensorTuple N f)) (𝟙 _) w' hw').symm
    exact (verticalQuasiIsos_familyMap_iff g').2
      (quasiIsomorphisms_of_toTensor e ((verticalQuasiIsos_familyMap_iff g).1 hw))

/-! ### The category of operators -/

variable (R) in
/-- **The tuples of semifree modules are a category of operators**: multilinear maps into a tuple
are the families of multilinear maps into its members. -/
theorem isOperatorCategory_toFinPtd : IsOperatorCategory (SemifreeOperators.toFinPtd R) where
  exists_lift := exists_isStronglyCocartesian
  exists_tuple {n} x hx := by
    choose M hM using show ∀ i, ∃ M : SemifreeModuleCat R.obj, x i = tupleOf fun _ : Fin 1 => M
      from fun i => by
        have h := hx i
        generalize x i = X at h
        obtain ⟨⟨m⟩, M⟩ := X
        obtain rfl : m = 1 := congrArg ULift.down h
        exact ⟨M 0, congrArg tupleOf (funext fun j => congrArg M (Fin.fin_one_eq_zero j))⟩
    obtain rfl : x = fun i => tupleOf fun _ : Fin 1 => M i := funext hM
    exact ⟨tupleOf M, memberProjection M, rfl, isStronglyCocartesian_memberProjection M⟩
  existsUnique_components {n X x} π hX hπ Z φ f hf := by
    obtain ⟨⟨m⟩, M⟩ := X
    obtain rfl : m = n := congrArg ULift.down hX
    let P := SemifreeOperators.toFinPtd R
    have hc := isStronglyCocartesian_memberProjection M
    have hπ' (i) : P.IsStronglyCocartesian (FinPtd.rho.{u + 1} m i) (π i) := hπ i
    let e (i : Fin m) : (tupleOf fun _ : Fin 1 => M i) ≅ x i :=
      Functor.IsCocartesian.codomainUniqueUpToIso P (FinPtd.rho.{u + 1} m i) (memberProjection M i)
        (π i)
    have he (i : Fin m) : memberProjection M i ≫ (e i).hom = π i :=
      Functor.IsCocartesian.fac P (FinPtd.rho.{u + 1} m i) (memberProjection M i) (π i)
    have hlift (i : Fin m) : P.IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (e i).hom :=
      Functor.IsCocartesian.map_isHomLift P (FinPtd.rho.{u + 1} m i) (memberProjection M i) (π i)
    have hg (i : Fin m) : (f i ≫ (e i).inv).1.indexHom = φ ≫ FinPtd.rho.{u + 1} m i := by
      have := hf i
      have h : P.IsHomLift ((φ ≫ FinPtd.rho.{u + 1} m i) ≫ 𝟙 _) (f i ≫ (e i).inv) := inferInstance
      rw [Category.comp_id] at h
      exact (@IsHomLift.eq_of_isHomLift _ _ _ _ P Z (tupleOf fun _ : Fin 1 => M i)
        (φ ≫ FinPtd.rho.{u + 1} m i) _ h).symm
    obtain ⟨h, ⟨hA, hI, hh⟩, huniq⟩ := ModuleTuple.existsUnique_comp_projHom
      (X := (tupleOf M).toModuleTuple) (Z := Z.toModuleTuple) (𝟙 R) φ
      (fun i => (f i ≫ (e i).inv).1) (fun i => (f i ≫ (e i).inv).2) hg
    have hhe (i : Fin m) : (⟨h, hA⟩ : Z ⟶ tupleOf M) ≫ memberProjection M i = f i ≫ (e i).inv :=
      Subtype.ext (hh i)
    refine ⟨⟨h, hA⟩, ⟨hI ▸ IsHomLift.map P (⟨h, hA⟩ : Z ⟶ tupleOf M), fun i => ?_⟩,
      fun h' ⟨h₁, h₂⟩ => Subtype.ext (huniq h'.1 ⟨h'.2, ?_, fun i => ?_⟩)⟩
    · rw [← he i, ← Category.assoc, hhe, Category.assoc, (e i).inv_hom_id, Category.comp_id]
    · exact (@IsHomLift.eq_of_isHomLift _ _ _ _ P Z (tupleOf M) φ h' h₁).symm
    · exact congrArg Subtype.val ((Iso.eq_comp_inv (e i)).2 ((Category.assoc _ _ _).trans
        ((congrArg (h' ≫ ·) (he i)).trans (h₂ i))) : h' ≫ memberProjection M i = f i ≫ (e i).inv)

/-- Vertical quasi-isomorphisms are detected by the components. -/
theorem verticalQuasiIsos_of_componentHom
    {X Y : (SemifreeOperators.toFinPtd R).Fiber (FinPtd.of.{u + 1} n)} (F : X ⟶ Y)
    (hF : ∀ i, verticalQuasiIsos R (componentHom (isOperatorCategory_toFinPtd R) F i).1) :
    verticalQuasiIsos R F.1 := by
  let P := SemifreeOperators.toFinPtd R
  let hP := isOperatorCategory_toFinPtd R
  have hW := isStableVertical_verticalQuasiIsos R
  obtain ⟨⟨⟨m⟩, M⟩, hX⟩ := X
  obtain rfl : m = n := congrArg ULift.down hX
  obtain ⟨⟨⟨m'⟩, N⟩, hY⟩ := Y
  obtain rfl : m' = m := congrArg ULift.down hY
  obtain ⟨f, rfl⟩ := @Functor.map_surjective (Fin m' → SemifreeModuleCat R.obj) _ _ _ M N
    (tupleFunctor R m') _ F
  refine (verticalQuasiIsos_familyMap_iff f).2 fun (i : Fin m') => ?_
  let μ (K : Fin m' → SemifreeModuleCat R.obj) :
      tupleOf K ⟶ (member hP ((tupleFunctor R m').obj K) i).1 :=
    memberHom hP ((tupleFunctor R m').obj K) i
  have hμ (K) : P.IsStronglyCocartesian (FinPtd.rho.{u + 1} m' i) (μ K) :=
    isOperatorTuple_memberHom hP ((tupleFunctor R m').obj K) i
  have hc (K : Fin m' → SemifreeModuleCat R.obj) :
      P.IsStronglyCocartesian (FinPtd.rho.{u + 1} m' i) (memberProjection K i) :=
    isStronglyCocartesian_memberProjection K i
  let e (K : Fin m' → SemifreeModuleCat R.obj) :=
    Functor.IsCocartesian.codomainUniqueUpToIso P (FinPtd.rho.{u + 1} m' i) (μ K)
      (memberProjection K i)
  have he (K) : μ K ≫ (e K).hom = memberProjection K i :=
    Functor.IsCocartesian.fac P (FinPtd.rho.{u + 1} m' i) (μ K) (memberProjection K i)
  have hl (K) : P.IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (e K).hom :=
    Functor.IsCocartesian.map_isHomLift P (FinPtd.rho.{u + 1} m' i) (μ K) (memberProjection K i)
  let g : tupleOf (fun _ : Fin 1 => M i) ⟶ tupleOf fun _ : Fin 1 => N i :=
    familyMap fun _ : Fin 1 => f i
  have hg : P.IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) g := IsHomLift.map P g
  let c := componentHom hP ((tupleFunctor R m').map f) i
  have := c.2
  have hμc : μ M ≫ c.1 = familyMap f ≫ μ N := memberHom_componentHom hP _ i
  have hgc : (e M).hom ≫ g = c.1 ≫ (e N).hom := by
    refine Functor.IsStronglyCocartesian.ext P (FinPtd.rho.{u + 1} m' i) (μ M) (𝟙 _) ?_
    rw [← Category.assoc, he, ← Category.assoc, hμc, Category.assoc, he]
    exact (memberProjection_natural f i).symm
  exact (verticalQuasiIsos_familyMap_iff (fun _ : Fin 1 => f i)).1 (hW.transport
    (𝟙 (FinPtd.of.{u + 1} 1)) (e M).hom (e N).hom c.1 g inferInstance inferInstance hg hgc (hF i)) 0

section

variable {X : SemifreeOperators R} {m : ℕ} (α : X.index ⟶ FinPtd.of m)
  {s : Fin m → Fin X.index.card} (hs : ∀ j, fibre α j = {s j})

/-- The members of a tuple in another order. -/
def reorder : X ⟶ tupleOf fun j => X.obj (s j) :=
  ⟨ModuleTuple.unaryHom (X := X.toModuleTuple) (Y := (tupleOf fun j => X.obj (s j)).toModuleTuple)
    (𝟙 R) α s hs fun j => ModuleTuple.toRestrictId (𝟙 (X.obj (s j)).toDGModule), rfl⟩

/-- The tuple in another order is isomorphic. -/
theorem isIso_reorder [h : IsIso α] : IsIso (reorder α hs) := by
  have : IsIso ((SemifreeOperators.toFinPtd R).map (reorder α hs)) := ⟨h.out⟩
  refine (isUniversalArrow_of_isLevelLift (reorder α hs) (ModuleTuple.isLevelLift_of_genTuple
    (P := X.obj) (Q := fun j => X.obj (s j)) (reorder α hs).1
    (fun j => gensSingleEquiv X.obj (s j) (hs j)) fun j b => DGModule.Homog.ext ?_ ?_)).isIso
  · exact (Finset.sum_congr (hs j) fun _ _ => rfl).trans ((Finset.sum_singleton _ (s j)).trans
      (congrArg DGModule.Homog.degree (genTuple_gensSingleEquiv X.obj (s j) (hs j) b)))
  · exact (congrArg DGModule.Homog.val (genTuple_gensSingleEquiv X.obj (s j) (hs j) b) :)

end

section

variable {Q : SSet.{u + 1}} {q : Q ⟶ NFin.{u + 1}} (hq : IsSymmetricMonoidal q)
  {Λ : nerve (SemifreeOperators R) ⟶ Q} (hΛ : IsSymMonFunctor (SemifreeOperators.toNFin R) q Λ)
  {l : nerve (SemifreeModuleCat R.obj) ⟶ (underlying q : SSet.{u + 1})}
  (hlι : l ≫ (underlying q).ι = nerveMap (SatakeTheory.semifreeSingle R) ≫ Λ)
  (hl : IsLocalizationAt (nerveEdges (SemifreeModuleCat.quasiIsomorphisms R.obj)) l)

include hq hΛ hlι hl

/-- **Recognition of the localisation of tuples of semifree modules.**  A symmetric monoidal map
out of the tuples is the localisation at the quasi-isomorphisms over identities when it is so on
single modules. -/
theorem isLocalizationAt_of_modules : IsLocalizationAt (nerveEdges (verticalQuasiIsos R)) Λ :=
  isLocalizationAt_of_powers exists_isStronglyCocartesian (isStableVertical_verticalQuasiIsos R)
    (tupleFunctor R) (fun _ => inferInstance) (memberProjections R)
    (fun _ a M => isStronglyCocartesian_memberProjection M a)
    (fun _ _ _ f => verticalQuasiIsos_familyMap_iff f) hq hΛ hlι hl

/-- A symmetric monoidal map out of the tuples is the localisation at all quasi-isomorphisms when
it is so on single modules. -/
theorem isLocalization_of_modules :
    InfinityCat.IsLocalization Λ (SemifreeOperators.quasiIsos R) := by
  have : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory Q := quasicategory_of_innerFibration q
  refine isLocalization_of_isLocalizationAt_mem (isLocalizationAt_of_generated
    (isLocalizationAt_of_modules hq hΛ hlι hl) (fun _ he => he.2) fun E hE G hG e he => ?_)
  obtain ⟨X, Y, F, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨s, hs, g, hg, hF⟩ := ModuleTuple.exists_unaryHom_of_isQuasiIso F.1 F.2 he
  have := isIso_reorder (h := he.1) F.1.indexHom hs
  let M : Fin Y.index.card → SemifreeModuleCat R.obj := fun j => X.obj (s j)
  let N : Fin Y.index.card → SemifreeModuleCat R.obj := Y.obj
  let f : M ⟶ N := fun j => InducedCategory.homMk (g j)
  have e : F = reorder F.1.indexHom hs ≫ familyMap f := by
    refine Subtype.ext (hF.trans (ModuleTuple.Hom.ext (Category.id_comp _).symm
      (Category.comp_id _).symm fun j x => ?_))
    exact (comp_familyMap_maps (reorder F.1.indexHom hs) f j x).symm
  rw [e]
  exact isInvertibleEdge_app_comp G (LocalizationExistence.isInvertibleEdge_app G
    (isInvertibleEdge_nerve_mk₁ _)) (hG _ ((verticalQuasiIsos_familyMap_iff f).2 hg))

end

end RefinedNotions.ConstantModules
