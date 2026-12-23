import Canon.RepresentationTheory.GeometricLanglands.Satake.Tannakian
import Canon.RepresentationTheory.GeometricLanglands.Satake.Tannakian.Sanity
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.TensorProduct.Finite

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry.Perfectoid.PerfdData
open scoped TensorProduct

namespace NT.Witnesses.RepresentationTheory.GeometricLanglands.Satake.Tannakian

section Tower

variable {W : Type} [Group W]

/-- `S ⊗_R V`, `W` acting on `V`. -/
def bcRep {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (V : Rep.{0} R W) :
    Rep.{0} S W :=
  Rep.of (X := S ⊗[R] V)
    { toFun := fun w => (V.ρ w).baseChange S
      map_one' := by ext; simp
      map_mul' := fun _ _ => by ext; simp }

/-- Base change `S ⊗_R − : Rep_W(R) → Rep_W(S)`. -/
def bcFunctor (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    Rep.{0} R W ⥤ Rep.{0} S W where
  obj := bcRep
  map f := Rep.ofHom
    { toLinearMap := f.hom.toLinearMap.baseChange S
      isIntertwining' := fun w => by ext; simp [Rep.hom_comm_apply] }
  map_id _ := by ext; exact (Rep.id_apply _ _).symm
  map_comp _ _ := by ext; rfl

@[simp]
theorem bcRep_ρ_tmul {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (V : Rep.{0} R W)
    (w : W) (s : S) (v : V) : ((bcFunctor R S).obj V).ρ w (s ⊗ₜ[R] v) = s ⊗ₜ V.ρ w v :=
  rfl

@[simp]
theorem bcFunctor_map_tmul {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {V V' : Rep.{0} R W} (f : V ⟶ V') (s : S) (v : V) :
    ((bcFunctor R S).map f).hom (s ⊗ₜ[R] v) = s ⊗ₜ f.hom v :=
  rfl

/-- `S`-linear maps out of `S ⊗_R M` agree if they agree on pure tensors. -/
theorem tensor_linearMap_ext {R S M P : Type} [CommRing R] [CommRing S] [A : Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module S P] {f g : S ⊗[R] M →ₗ[S] P}
    (h : ∀ s m, f (s ⊗ₜ m) = g (s ⊗ₜ m)) : f = g :=
  LinearMap.ext fun x => x.induction_on (by rw [map_zero, map_zero]) h
    fun x y hx hy => by rw [map_add, map_add, hx, hy]

/-- A `W`-equivariant linear equivalence is an isomorphism of representations. -/
def repIso {R : Type} [CommRing R] {A B : Rep.{0} R W} (e : A.V ≃ₗ[R] B.V)
    (he : ∀ w, e.toLinearMap ∘ₗ A.ρ w = B.ρ w ∘ₗ e.toLinearMap) : A ≅ B where
  hom := ConcreteCategory.ofHom (C := Rep.{0} R W) ⟨e.toLinearMap, he⟩
  inv := ConcreteCategory.ofHom (C := Rep.{0} R W)
    ⟨e.symm.toLinearMap, fun w => LinearMap.ext fun x => e.injective (by
      simpa using (LinearMap.congr_fun (he w) (e.symm x)).symm)⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext x; exact e.apply_symm_apply x

@[simp]
theorem repIso_hom_apply {R : Type} [CommRing R] {A B : Rep.{0} R W} (e : A.V ≃ₗ[R] B.V) (he)
    (x : A) : (repIso e he).hom.hom x = e x :=
  rfl

/-- `R ⊗_R − ≅ 𝟭`. -/
def bcSelfIso (R : Type) [CommRing R] : bcFunctor (W := W) R R ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun V => repIso (TensorProduct.lid R V) fun w => TensorProduct.ext' fun r v =>
      ((V.ρ w).map_smul r v).symm)
    fun f => Rep.hom_ext (Representation.IntertwiningMap.ext
      (TensorProduct.ext' fun r v => (f.hom.toLinearMap.map_smul r v).symm))

/-- `R ⊗_R − ≅ 𝟭` for an algebra structure `R → R` equal to the identity one. -/
def bcSelfIso' (R : Type) [CommRing R] (A : Algebra R R) (hA : A = Algebra.id R) :
    @bcFunctor W _ R R _ _ A ≅ 𝟭 _ := by
  subst hA
  exact bcSelfIso R

theorem bcSelfIso'_hom_tmul (R : Type) [CommRing R] (A : Algebra R R) (hA : A = Algebra.id R)
    (V : Rep.{0} R W) (r : R) (v : V) :
    ((bcSelfIso' R A hA).hom.app V).hom (@TensorProduct.tmul R _ R V _ _ A.toModule _ r v) =
      r • v := by
  subst hA
  rfl

theorem bcSelfIso'_inv_apply (R : Type) [CommRing R] (A : Algebra R R) (hA : A = Algebra.id R)
    (V : Rep.{0} R W) (v : V) :
    ((bcSelfIso' R A hA).inv.app V).hom v =
      @TensorProduct.tmul R _ R V _ _ A.toModule _ 1 v := by
  subst hA
  rfl

/-- `T ⊗_R − ≅ T ⊗_S (S ⊗_R −)`. -/
def bcCompIso (R S T : Type) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
    [Algebra R T] [IsScalarTower R S T] :
    bcFunctor (W := W) R T ≅ bcFunctor R S ⋙ bcFunctor S T :=
  NatIso.ofComponents
    (fun V => repIso (B := (bcFunctor S T).obj ((bcFunctor R S).obj V))
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T V).symm
      fun _ => tensor_linearMap_ext fun _ _ => rfl)
    fun _ => Rep.hom_ext (Representation.IntertwiningMap.ext
      (tensor_linearMap_ext fun _ _ => rfl))

theorem bcCompIso_hom_tmul (R S T : Type) [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra S T] [Algebra R T] [IsScalarTower R S T] (V : Rep.{0} R W) (t : T) (v : V) :
    (((bcCompIso R S T).hom.app V).hom (t ⊗ₜ[R] v) : T ⊗[S] (S ⊗[R] V)) = t ⊗ₜ (1 ⊗ₜ v) :=
  rfl

/-- Left unit law: `T ⊗_R − → T ⊗_T (T ⊗_R −) → T ⊗_R −` is the identity. -/
theorem bcCompIso_bcSelfIso'_left {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (A : Algebra S S) (hA : A = Algebra.id S) (hT : @IsScalarTower R S S _ A.toSMul _)
    (V : Rep.{0} R W) :
    (@bcCompIso W _ R S S _ _ _ _ A _ hT).hom.app V ≫
      (bcSelfIso' S A hA).hom.app ((bcFunctor R S).obj V) = 𝟙 _ := by
  subst hA
  refine Rep.hom_ext (Representation.IntertwiningMap.ext
    (tensor_linearMap_ext fun s v => ?_))
  change s • ((1 : S) ⊗ₜ[R] v) = s ⊗ₜ v
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Right unit law: `S ⊗_R − → S ⊗_R (R ⊗_R −) → S ⊗_R −` is the identity. -/
theorem bcCompIso_bcSelfIso'_right {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (A : Algebra R R) (hA : A = Algebra.id R) (hT : @IsScalarTower R R S A.toSMul _ _)
    (V : Rep.{0} R W) :
    (@bcCompIso W _ R R S _ _ _ A _ _ hT).hom.app V ≫
      (bcFunctor R S).map ((bcSelfIso' R A hA).hom.app V) = 𝟙 _ := by
  subst hA
  refine Rep.hom_ext (Representation.IntertwiningMap.ext
    (tensor_linearMap_ext fun s v => ?_))
  change s ⊗ₜ[R] ((1 : R) • v) = s ⊗ₜ v
  rw [one_smul]

end Tower

section ZModTower

/-- `ℤ/n → ℤ/m` for `m ∣ n`, as an algebra. -/
abbrev zAlg {m n : ℕ} (h : m ∣ n) : Algebra (ZMod n) (ZMod m) :=
  (ZMod.castHom h (ZMod m)).toAlgebra

theorem zAlg_refl (n : ℕ) : zAlg (dvd_refl n) = Algebra.id (ZMod n) :=
  Algebra.algebra_ext _ _ fun r => by
    change ZMod.castHom (dvd_refl n) (ZMod n) r = r
    rw [ZMod.castHom_self]
    rfl

theorem zAlg_comp {l m n : ℕ} (h₁ : l ∣ m) (h₂ : m ∣ n) (x : ZMod n) :
    ZMod.castHom h₁ (ZMod l) (ZMod.castHom h₂ (ZMod m) x) = ZMod.castHom (h₁.trans h₂) (ZMod l) x :=
  RingHom.congr_fun (Subsingleton.elim ((ZMod.castHom h₁ (ZMod l)).comp (ZMod.castHom h₂ _))
    (ZMod.castHom (h₁.trans h₂) _)) x

theorem zTower {l m n : ℕ} (h₁ : l ∣ m) (h₂ : m ∣ n) :
    letI := zAlg h₁; letI := zAlg h₂; letI := zAlg (h₁.trans h₂)
    IsScalarTower (ZMod n) (ZMod m) (ZMod l) := by
  let := zAlg h₁; let := zAlg h₂; let := zAlg (h₁.trans h₂)
  exact IsScalarTower.of_algebraMap_eq fun x => (zAlg_comp h₁ h₂ x).symm

/-- For discrete `W`, every linear action is continuous in the module topology. -/
theorem isContinuousAction_of_discrete (Λ : Type) [CommRing Λ] [TopologicalSpace Λ]
    [IsTopologicalRing Λ] {V : Type} [AddCommGroup V] [Module Λ V] {W : Type}
    [TopologicalSpace W] [DiscreteTopology W] (a : W → V →ₗ[Λ] V) :
    Module.IsContinuousAction Λ fun w v => a w v := by
  let := moduleTopology Λ V
  have : IsModuleTopology Λ V := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd Λ V
  exact continuous_prod_of_discrete_left.mpr fun w => IsModuleTopology.continuous_of_linearMap (a w)

/-- The Weil group `ℤ` of a finite field (discrete). -/
abbrev WeilFq : Type := Multiplicative ℤ

/-- `Rep_W(ℤ/n)`, `W = ℤ`. -/
abbrev RepCont (p : ℕ) (n : ZMod.PrimeToPIndex p) : Type 1 :=
  (Rep.continuousObjects (ZMod n.1) WeilFq).FullSubcategory

/-- `Rep_W(ℤ/n)` (`W = ℤ` discrete) is closed under `⊗` and contains the unit `ℤ/n`. -/
instance continuousObjects_isMonoidal (n : ℕ) :
    (Rep.continuousObjects (ZMod n) WeilFq).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (Module.Finite (ZMod n) (ZMod n)),
    inferInstanceAs (Module.Projective (ZMod n) (ZMod n)),
    isContinuousAction_of_discrete _ fun w => (𝟙_ (Rep.{0} (ZMod n) WeilFq)).ρ w⟩
  prop_tensor X Y hX hY := by
    have := hX.1
    have := hX.2.1
    have := hY.1
    have := hY.2.1
    exact ⟨inferInstanceAs (Module.Finite (ZMod n) (X.V ⊗[ZMod n] Y.V)),
      inferInstanceAs (Module.Projective (ZMod n) (X.V ⊗[ZMod n] Y.V)),
      isContinuousAction_of_discrete _ fun w => (X ⊗ Y).ρ w⟩

theorem bc_mem {m n : ℕ} (h : m ∣ n) (V : Rep.{0} (ZMod n) WeilFq)
    (hV : Rep.continuousObjects (ZMod n) WeilFq V) :
    Rep.continuousObjects (ZMod m) WeilFq ((@bcFunctor WeilFq _ _ _ _ _ (zAlg h)).obj V) := by
  let := zAlg h
  have := hV.1
  have := hV.2.1
  exact ⟨(inferInstance : Module.Finite (ZMod m) (ZMod m ⊗[ZMod n] V)),
    (inferInstance : Module.Projective (ZMod m) (ZMod m ⊗[ZMod n] V)),
    isContinuousAction_of_discrete _ fun w => _⟩

/-- `− ⊗ ℤ/m : Rep_W(ℤ/n) → Rep_W(ℤ/m)`. -/
def redZ (p : ℕ) {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) : RepCont p n ⥤ RepCont p m :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ @bcFunctor WeilFq _ _ _ _ _ (zAlg h))
    fun V => bc_mem h V.obj V.property

/-- `− ⊗_{ℤ/n} ℤ/n ≅ 𝟭`. -/
def redIdZ (p : ℕ) (n : ZMod.PrimeToPIndex p) : redZ p (dvd_refl n.1) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun V => ObjectProperty.isoMk _
      ((bcSelfIso' _ (zAlg (dvd_refl n.1)) (zAlg_refl n.1)).app V.obj))
    fun f => ObjectProperty.hom_ext _
      ((bcSelfIso' _ (zAlg (dvd_refl n.1)) (zAlg_refl n.1)).hom.naturality f.hom)

/-- `− ⊗_{ℤ/n} ℤ/l ≅ (− ⊗_{ℤ/n} ℤ/m) ⊗_{ℤ/m} ℤ/l`. -/
def redCompZ (p : ℕ) {l m n : ZMod.PrimeToPIndex p} (h₁ : l.1 ∣ m.1) (h₂ : m.1 ∣ n.1) :
    redZ p (h₁.trans h₂) ≅ redZ p h₂ ⋙ redZ p h₁ :=
  letI := zAlg h₁; letI := zAlg h₂; letI := zAlg (h₁.trans h₂); haveI := zTower h₁ h₂
  NatIso.ofComponents
    (fun V => ObjectProperty.isoMk _ ((bcCompIso (ZMod n.1) (ZMod m.1) (ZMod l.1)).app V.obj))
    fun f => ObjectProperty.hom_ext _
      ((bcCompIso (W := WeilFq) (ZMod n.1) (ZMod m.1) (ZMod l.1)).hom.naturality f.hom)

theorem redCompZ_redIdZ_left (p : ℕ) {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1)
    (X : RepCont p n) :
    (redCompZ p (dvd_refl m.1) h).hom.app X ≫ (redIdZ p m).hom.app ((redZ p h).obj X) = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ ?_
  let := zAlg h
  exact bcCompIso_bcSelfIso'_left (zAlg (dvd_refl m.1)) (zAlg_refl m.1) (zTower _ _) X.obj

theorem redCompZ_redIdZ_right (p : ℕ) {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1)
    (X : RepCont p n) :
    (redCompZ p h (dvd_refl n.1)).hom.app X ≫ (redZ p h).map ((redIdZ p n).hom.app X) = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ ?_
  let := zAlg h
  exact bcCompIso_bcSelfIso'_right (zAlg (dvd_refl n.1)) (zAlg_refl n.1) (zTower _ _) X.obj

theorem fullSub_comp_hom {C : Type*} [Category C] {P : ObjectProperty C}
    {X Y Z : P.FullSubcategory} {i : X ⟶ Y} {f : Y ⟶ Z} {k : X ⟶ Z} (h : i ≫ f = k) :
    i.hom ≫ f.hom = k.hom := by
  subst h
  rfl

/-- A full subcategory has the equalizers that lie in it. -/
theorem fullSub_hasEqualizer {C : Type*} [Category C] {P : ObjectProperty C}
    {A B : P.FullSubcategory} (f g : A ⟶ B) [Limits.HasEqualizer f.hom g.hom]
    (h : P (Limits.equalizer f.hom g.hom)) : Limits.HasEqualizer f g := by
  let E : P.FullSubcategory := ⟨Limits.equalizer f.hom g.hom, h⟩
  let i : E ⟶ A := ObjectProperty.homMk (Limits.equalizer.ι f.hom g.hom)
  have w : i ≫ f = i ≫ g :=
    ObjectProperty.hom_ext _ (Limits.equalizer.condition f.hom g.hom)
  have hs {X : P.FullSubcategory} (j : X ⟶ A) (hj : j ≫ f = j ≫ g) :
      j.hom ≫ f.hom = j.hom ≫ g.hom := by
    have e := fullSub_comp_hom hj
    exact e
  let l {X : P.FullSubcategory} (j : X ⟶ A) (hj : j ≫ f = j ≫ g) : X ⟶ E :=
    ObjectProperty.homMk (Limits.equalizer.lift j.hom (hs j hj))
  have fac {X : P.FullSubcategory} (j : X ⟶ A) (hj : j ≫ f = j ≫ g) : l j hj ≫ i = j :=
    ObjectProperty.hom_ext _ (Limits.equalizer.lift_ι j.hom (hs j hj))
  have uniq {X : P.FullSubcategory} (j : X ⟶ A) (hj : j ≫ f = j ≫ g) (m : X ⟶ E)
      (hm : m ≫ i = j) : m = l j hj := by
    have e := fullSub_comp_hom hm
    refine ObjectProperty.hom_ext _ ?_
    exact Limits.equalizer.hom_ext (f := f.hom) (g := g.hom)
      (e.trans (Limits.equalizer.lift_ι j.hom (hs j hj)).symm)
  exact Limits.HasLimit.mk ⟨Limits.Fork.ofι i w, Limits.Fork.IsLimit.mk _
    (fun s => l (Limits.Fork.ι s) (Limits.Fork.condition s))
    (fun s => fac (Limits.Fork.ι s) (Limits.Fork.condition s))
    (fun s m hm => uniq (Limits.Fork.ι s) (Limits.Fork.condition s) m hm)⟩

/-- A full subcategory has the coequalizers that lie in it. -/
theorem fullSub_hasCoequalizer {C : Type*} [Category C] {P : ObjectProperty C}
    {A B : P.FullSubcategory} (f g : A ⟶ B) [Limits.HasCoequalizer f.hom g.hom]
    (h : P (Limits.coequalizer f.hom g.hom)) : Limits.HasCoequalizer f g := by
  let E : P.FullSubcategory := ⟨Limits.coequalizer f.hom g.hom, h⟩
  let q : B ⟶ E := ObjectProperty.homMk (Limits.coequalizer.π f.hom g.hom)
  have w : f ≫ q = g ≫ q :=
    ObjectProperty.hom_ext _ (Limits.coequalizer.condition f.hom g.hom)
  have hs {X : P.FullSubcategory} (j : B ⟶ X) (hj : f ≫ j = g ≫ j) :
      f.hom ≫ j.hom = g.hom ≫ j.hom := by
    have e := fullSub_comp_hom hj
    exact e
  let l {X : P.FullSubcategory} (j : B ⟶ X) (hj : f ≫ j = g ≫ j) : E ⟶ X :=
    ObjectProperty.homMk (Limits.coequalizer.desc j.hom (hs j hj))
  have fac {X : P.FullSubcategory} (j : B ⟶ X) (hj : f ≫ j = g ≫ j) : q ≫ l j hj = j :=
    ObjectProperty.hom_ext _ (Limits.coequalizer.π_desc j.hom (hs j hj))
  have uniq {X : P.FullSubcategory} (j : B ⟶ X) (hj : f ≫ j = g ≫ j) (m : E ⟶ X)
      (hm : q ≫ m = j) : m = l j hj := by
    have e := fullSub_comp_hom hm
    refine ObjectProperty.hom_ext _ ?_
    exact Limits.coequalizer.hom_ext (f := f.hom) (g := g.hom)
      (e.trans (Limits.coequalizer.π_desc j.hom (hs j hj)).symm)
  exact Limits.HasColimit.mk ⟨Limits.Cofork.ofπ q w, Limits.Cofork.IsColimit.mk _
    (fun s => l (Limits.Cofork.π s) (Limits.Cofork.condition s))
    (fun s => fac (Limits.Cofork.π s) (Limits.Cofork.condition s))
    (fun s m hm => uniq (Limits.Cofork.π s) (Limits.Cofork.condition s) m hm)⟩

/-- A direct summand of an object of `Rep_W(ℤ/n)` is in `Rep_W(ℤ/n)`. -/
theorem continuousObjects_of_retract {p : ℕ} {n : ZMod.PrimeToPIndex p} (A : RepCont p n)
    {E : Rep.{0} (ZMod n.1) WeilFq} (i : E ⟶ A.obj) (r : A.obj ⟶ E) (h : i ≫ r = 𝟙 E) :
    Rep.continuousObjects (ZMod n.1) WeilFq E := by
  obtain ⟨hf, hp, _⟩ := A.property
  have hf' : Module.Finite (ZMod n.1) A.obj.V := hf
  have hp' : Module.Projective (ZMod n.1) A.obj.V := hp
  have e (x : E.V) : r.hom (i.hom x) = x := by
    have e' := congrArg (fun k : E ⟶ E => k.hom x) h
    exact e'
  have hE : Module.Finite (ZMod n.1) E.V :=
    Module.Finite.of_surjective r.hom.toLinearMap fun x => ⟨i.hom x, e x⟩
  have hE' : Module.Projective (ZMod n.1) E.V :=
    Module.Projective.of_split i.hom.toLinearMap r.hom.toLinearMap (LinearMap.ext fun x => e x)
  exact ⟨hE, hE', isContinuousAction_of_discrete _ fun w => E.ρ w⟩

theorem repCont_hasEqualizer {p : ℕ} {n : ZMod.PrimeToPIndex p} {A B : RepCont p n}
    (f g : A ⟶ B) (h : IsSplitMono (Limits.equalizer.ι f.hom g.hom)) :
    Limits.HasEqualizer f g :=
  fullSub_hasEqualizer f g (continuousObjects_of_retract A (Limits.equalizer.ι f.hom g.hom)
    (retraction (Limits.equalizer.ι f.hom g.hom)) (IsSplitMono.id _))

theorem repCont_hasCoequalizer {p : ℕ} {n : ZMod.PrimeToPIndex p} {A B : RepCont p n}
    (f g : A ⟶ B) (h : IsSplitEpi (Limits.coequalizer.π f.hom g.hom)) :
    Limits.HasCoequalizer f g :=
  fullSub_hasCoequalizer f g (continuousObjects_of_retract B
    (section_ (Limits.coequalizer.π f.hom g.hom)) (Limits.coequalizer.π f.hom g.hom)
    (IsSplitEpi.id _))

theorem redCompZ_assoc (p : ℕ) {k l m n : ZMod.PrimeToPIndex p} (h₁ : k.1 ∣ l.1)
    (h₂ : l.1 ∣ m.1) (h₃ : m.1 ∣ n.1) (X : RepCont p n) :
    (redCompZ p (h₁.trans h₂) h₃).hom.app X ≫ (redCompZ p h₁ h₂).hom.app ((redZ p h₃).obj X) =
      (redCompZ p h₁ (h₂.trans h₃)).hom.app X ≫ (redZ p h₁).map ((redCompZ p h₂ h₃).hom.app X) := by
  refine ObjectProperty.hom_ext _ (Rep.hom_ext (Representation.IntertwiningMap.ext
    (tensor_linearMap_ext (A := zAlg ((h₁.trans h₂).trans h₃)) fun s v => ?_)))
  rfl

/-- The tower `(Sat_G(ℤ/n))_n` for the trivial group `G = 1` over a finite field: by Drinfeld's
lemma `Sat_1(ℤ/n) = LocSys(Div¹, ℤ/n) ≃ Rep_W(ℤ/n)`, `W = ℤ`, with base change `− ⊗ ℤ/m` and the
fibre functor the identity. -/
def trivialGroupSatakeTower (p : ℕ) : SatakeTower p WeilFq (RepCont p) where
  red h := redZ p h
  redId n := redIdZ p n
  redComp h₁ h₂ := redCompZ p h₁ h₂
  redComp_redId_left h X := redCompZ_redIdZ_left p h X
  redComp_redId_right h X := redCompZ_redIdZ_right p h X
  redComp_assoc h₁ h₂ h₃ X := redCompZ_assoc p h₁ h₂ h₃ X
  fibre _ := 𝟭 _
  fibre_faithful n := inferInstanceAs (𝟭 (RepCont p n)).Faithful
  fibre_reflectsIsomorphisms n := inferInstanceAs (𝟭 (RepCont p n)).ReflectsIsomorphisms
  fibre_preservesFiniteLimits n :=
    inferInstanceAs (Limits.PreservesFiniteLimits (𝟭 (RepCont p n)))
  fibre_preservesFiniteColimits n :=
    inferInstanceAs (Limits.PreservesFiniteColimits (𝟭 (RepCont p n)))
  hasEqualizer _ _ _ f g h := repCont_hasEqualizer f g h
  hasCoequalizer _ _ _ f g h := repCont_hasCoequalizer f g h
  fibreTensor _ _ _ := Iso.refl _
  fibreTensor_natural _ _ _ _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  fibreUnit _ := Iso.refl _
  fibreRed _ := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl
  fibreRed_refl n A x := by
    exact (bcSelfIso'_inv_apply _ _ _ A.obj x).symm
  fibreRed_trans h₁ h₂ A x := rfl

/-- The unit `ℤ/n ∈ Rep_W(ℤ/n)` (trivial action). -/
def unitRep (p : ℕ) (n : ZMod.PrimeToPIndex p) : RepCont p n :=
  ⟨Rep.trivial (ZMod n.1) WeilFq (ZMod n.1),
    ⟨inferInstanceAs (Module.Finite (ZMod n.1) (ZMod n.1)),
      inferInstanceAs (Module.Projective (ZMod n.1) (ZMod n.1)),
      isContinuousAction_of_discrete _ fun w => (Rep.trivial (ZMod n.1) WeilFq (ZMod n.1)).ρ w⟩⟩

/-- `ℤ/n ⊗_{ℤ/n} ℤ/m ≅ ℤ/m`. -/
def unitIso (p : ℕ) {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) :
    ((trivialGroupSatakeTower p).red h).obj (unitRep p n) ≅ unitRep p m :=
  letI := zAlg h
  ObjectProperty.isoMk _ (repIso (B := (unitRep p m).obj)
    (TensorProduct.AlgebraTensorModule.rid (ZMod n.1) (ZMod m.1) (ZMod m.1))
    fun _ => tensor_linearMap_ext fun _ _ => rfl)

/-- The unit object `Ẑ^p = (ℤ/n)_n` of `Ŝat_1(Ẑ^p)` for the trivial group. -/
def trivialGroupUnitCompleted (p : ℕ) : (trivialGroupSatakeTower p).Completed where
  obj := unitRep p
  iso h := unitIso p h
  iso_refl n := by
    refine Iso.ext (ObjectProperty.hom_ext _ (Rep.hom_ext (Representation.IntertwiningMap.ext
      (tensor_linearMap_ext (A := zAlg (dvd_refl n.1)) fun s r => ?_))))
    change ZMod.castHom (dvd_refl n.1) (ZMod n.1) r * s =
      ((bcSelfIso' _ (zAlg (dvd_refl n.1)) (zAlg_refl n.1)).hom.app (unitRep p n).obj).hom
        (@TensorProduct.tmul _ _ _ _ _ _ (zAlg (dvd_refl n.1)).toModule _ s r)
    rw [bcSelfIso'_hom_tmul, ZMod.castHom_self]
    exact mul_comm _ _
  cocycle {l m n} h₁ h₂ := by
    refine ObjectProperty.hom_ext _ (Rep.hom_ext (Representation.IntertwiningMap.ext
      (tensor_linearMap_ext (A := zAlg (h₁.trans h₂)) fun s r => ?_)))
    change ZMod.castHom h₁ (ZMod l.1) (ZMod.castHom h₂ (ZMod m.1) r * 1) * s =
      ZMod.castHom (h₁.trans h₂) (ZMod l.1) r * s
    rw [mul_one]
    exact congrArg (· * s) (zAlg_comp h₁ h₂ (show ZMod n.1 from r))

/-- The tower `(Sat_1(ℤ/n))_{5 ∤ n} = (Rep_W(ℤ/n))_n`, `W = ℤ`, of the trivial group over a
finite field of characteristic `5`, with base change and the identity fibre functor. -/
def trivSatakeTower5 : SatakeTower 5 WeilFq (RepCont 5) :=
  trivialGroupSatakeTower 5

/-- The unit object `(ℤ/n)_{5 ∤ n}` of `Ŝat_1(Ẑ^5)`. -/
def trivUnitCompleted5 : trivSatakeTower5.Completed :=
  trivialGroupUnitCompleted 5

section Fibre

variable {p : ℕ}

/-- `v ↦ 1 ⊗ v`, `V → ℤ/m ⊗_{ℤ/n} V`. -/
def redVec {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) (V : Rep.{0} (ZMod n.1) WeilFq) :
    V →+ (@bcFunctor WeilFq _ _ _ _ _ (zAlg h)).obj V :=
  letI := zAlg h
  (TensorProduct.mk (ZMod n.1) (ZMod m.1) V 1).toAddMonoidHom

/-- `ℤ/n → ℤ/m` is surjective. -/
theorem castHom_surjective {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) :
    Function.Surjective (ZMod.castHom h (ZMod m.1)) :=
  (Rep.unitSystem p WeilFq).π_surjective h

/-- Right exactness: `1 ⊗ x = 0` in `ℤ/m ⊗_{ℤ/n} V` iff `x ∈ m V`. -/
theorem redVec_eq_zero_iff {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1)
    (V : Rep.{0} (ZMod n.1) WeilFq) (x : V) :
    redVec h V x = 0 ↔ ∃ y : V, x = (m.1 : ZMod n.1) • y := by
  let := zAlg h
  let f : ZMod n.1 →ₗ[ZMod n.1] ZMod n.1 := (m.1 : ZMod n.1) • LinearMap.id
  let g : ZMod n.1 →ₗ[ZMod n.1] ZMod m.1 := Algebra.linearMap (ZMod n.1) (ZMod m.1)
  have hfg : Function.Exact f g := fun y => by
    rw [Set.mem_range]
    refine ((Rep.unitSystem p WeilFq).π_eq_zero_iff h y).trans ?_
    exact ⟨fun ⟨z, hz⟩ => ⟨z, hz.symm⟩, fun ⟨z, hz⟩ => ⟨z, hz.symm⟩⟩
  have hg : Function.Surjective g := castHom_surjective h
  have hex := rTensor_exact V hfg hg
  have h1 : redVec h V x = 0 ↔ g.rTensor V ((1 : ZMod n.1) ⊗ₜ x) = 0 := by
    change _ ↔ algebraMap (ZMod n.1) (ZMod m.1) 1 ⊗ₜ x = 0
    rw [map_one]
    rfl
  rw [h1, hex]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨TensorProduct.lid (ZMod n.1) V z, ?_⟩
    have := congrArg (TensorProduct.lid (ZMod n.1) V) hz
    rw [TensorProduct.lid_tmul, one_smul] at this
    rw [← this, LinearMap.rTensor_smul, LinearMap.rTensor_id, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul]
  · rintro ⟨y, rfl⟩
    refine ⟨1 ⊗ₜ y, ?_⟩
    rw [LinearMap.rTensor_tmul]
    change ((m.1 : ZMod n.1) • (1 : ZMod n.1)) ⊗ₜ y = _
    rw [TensorProduct.smul_tmul]

/-- `1 ⊗ −` is surjective onto `ℤ/m ⊗_{ℤ/n} V`. -/
theorem redVec_surjective {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1)
    (V : Rep.{0} (ZMod n.1) WeilFq) : Function.Surjective (redVec h V) := by
  let := zAlg h
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul s v =>
    obtain ⟨r, rfl⟩ := castHom_surjective h s
    refine ⟨r • v, ?_⟩
    change (1 : ZMod m.1) ⊗ₜ[ZMod n.1] (r • v) = _
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, map_add _ _ _⟩

variable (A : (trivialGroupSatakeTower p).Completed)

/-- The reduction `V_n → V_m` of `F̂(A)`: `v ↦ 1 ⊗ v`, then `A_n ⊗ ℤ/m ≅ A_m`. -/
def piZ {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) : (A.obj n).obj →+ (A.obj m).obj :=
  (A.iso h).hom.hom.hom.toLinearMap.toAddMonoidHom.comp (redVec h (A.obj n).obj)

theorem piZ_apply {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) (x : (A.obj n).obj) :
    piZ A h x = (A.iso h).hom.hom.hom (redVec h (A.obj n).obj x) :=
  rfl

/-- `F̂(A) = (A_n)_n ∈ Rep^{cont}_W(Ẑ^p)`, with the reductions `piZ`. -/
def fibreSystem : Rep.ContinuousSystem WeilFq p where
  obj n := (A.obj n).obj
  mem n := (A.obj n).property
  π h := piZ A h
  π_smul {m n} h r x := by
    let := zAlg h
    have e : redVec h (A.obj n).obj (r • x) =
        (ZMod.castHom h (ZMod m.1) r • ((1 : ZMod m.1) ⊗ₜ[ZMod n.1] x) :
          ZMod m.1 ⊗[ZMod n.1] (A.obj n).obj) := by
      change (1 : ZMod m.1) ⊗ₜ[ZMod n.1] (r • x) = _
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]
      rfl
    rw [piZ_apply, piZ_apply, e]
    exact (A.iso h).hom.hom.hom.toLinearMap.map_smul _ _
  π_equivariant {m n} h w x := by
    rw [piZ_apply, piZ_apply]
    exact Rep.hom_comm_apply (A.iso h).hom.hom w (redVec h (A.obj n).obj x)
  π_surjective {m n} h := by
    intro y
    obtain ⟨x, hx⟩ := redVec_surjective h (A.obj n).obj ((A.iso h).inv.hom.hom y)
    refine ⟨x, ?_⟩
    rw [piZ_apply, hx]
    exact congrArg (fun f => f.hom.hom y) (A.iso h).inv_hom_id
  π_eq_zero_iff {m n} h x := by
    rw [piZ_apply, ← redVec_eq_zero_iff h]
    constructor
    · intro hx
      have := congrArg (A.iso h).inv.hom.hom hx
      rw [map_zero] at this
      exact (congrArg (fun f => f.hom.hom (redVec h (A.obj n).obj x))
        (A.iso h).hom_inv_id).symm.trans this
    · intro hx
      rw [hx]
      exact (A.iso h).hom.hom.hom.toLinearMap.map_zero
  π_refl n x := by
    rw [piZ_apply, A.iso_refl]
    exact (bcSelfIso'_hom_tmul _ (zAlg (dvd_refl n.1)) (zAlg_refl n.1) _ 1 x).trans (one_smul _ _)
  π_trans {l m n} h₁ h₂ x := by
    rw [piZ_apply, ← A.cocycle h₁ h₂]
    rfl

/-- `F̂ : Ŝat_1(Ẑ^p) → Rep^{cont}_W(Ẑ^p)`, `A ↦ (A_n)_n`. -/
def completedFibre (p : ℕ) :
    (trivialGroupSatakeTower p).Completed ⥤ Rep.ContinuousSystem WeilFq p where
  obj := fibreSystem
  map {A B} f := ⟨fun n => (f.1 n).hom, fun {m n} h x => by
    change piZ B h ((f.1 n).hom.hom x) = (f.1 m).hom.hom (piZ A h x)
    exact congrArg (fun g => g.hom.hom (redVec h (A.obj n).obj x)) (f.2 h)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The fibre functor `F̂ : Ŝat_1(Ẑ^p) → Rep^{cont}_W(Ẑ^p)` of the trivial group, `A ↦ (A_n)_n`
(level `n`: the identity fibre functor of `Sat_1(ℤ/n) = Rep_W(ℤ/n)`). -/
def trivialGroupCompletedFibre (p : ℕ) : (trivialGroupSatakeTower p).CompletedFibreFunctor where
  functor := completedFibre p
  reduction _ _ := Iso.refl _
  reduction_naturality _ _ := rfl
  reduction_π _ _ _ _ _ := rfl

end Fibre

/-- The fibre functor `Ŝat_1(Ẑ^5) → Rep^{cont}_W(Ẑ^5)`, `A ↦ (A_n)_{5 ∤ n}`, of the trivial group
over a finite field of characteristic `5`, `W = ℤ`. -/
def trivCompletedFibre5 : trivSatakeTower5.CompletedFibreFunctor :=
  trivialGroupCompletedFibre 5

end ZModTower

section ComodMonoidal

open HopfAlgebra

variable {Λ : Type} [CommRing Λ] {H : Type} [CommRing H] [HopfAlgebra Λ H]

/-- The tensor coaction is natural in comodule maps. -/
theorem tensorCoaction_map {X X' Y Y' : Type} [AddCommGroup X] [Module Λ X] [AddCommGroup X']
    [Module Λ X'] [AddCommGroup Y] [Module Λ Y] [AddCommGroup Y'] [Module Λ Y']
    (πX : X →ₗ[Λ] X ⊗[Λ] H) (πX' : X' →ₗ[Λ] X' ⊗[Λ] H) (πY : Y →ₗ[Λ] Y ⊗[Λ] H)
    (πY' : Y' →ₗ[Λ] Y' ⊗[Λ] H) (f : X →ₗ[Λ] X') (g : Y →ₗ[Λ] Y')
    (hf : πX' ∘ₗ f = f.rTensor H ∘ₗ πX) (hg : πY' ∘ₗ g = g.rTensor H ∘ₗ πY) :
    Bialgebra.tensorCoaction πX' πY' ∘ₗ TensorProduct.map f g =
      (TensorProduct.map f g).rTensor H ∘ₗ Bialgebra.tensorCoaction πX πY := by
  refine TensorProduct.ext' fun x y => ?_
  have ex : πX' (f x) = f.rTensor H (πX x) := LinearMap.congr_fun hf x
  have ey : πY' (g y) = g.rTensor H (πY y) := LinearMap.congr_fun hg y
  simp only [Bialgebra.tensorCoaction, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.map_tmul, LinearEquiv.coe_coe, ex, ey]
  generalize πX x = a
  generalize πY y = b
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, TensorProduct.add_tmul, ha, ha']
  | tmul x h =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b b' hb hb' => simp only [map_add, TensorProduct.tmul_add, hb, hb']
    | tmul y h' => simp

/-- The tensor coaction is associative. -/
theorem tensorCoaction_assoc {X Y Z : Type} [AddCommGroup X] [Module Λ X] [AddCommGroup Y]
    [Module Λ Y] [AddCommGroup Z] [Module Λ Z]
    (πX : X →ₗ[Λ] X ⊗[Λ] H) (πY : Y →ₗ[Λ] Y ⊗[Λ] H) (πZ : Z →ₗ[Λ] Z ⊗[Λ] H) :
    Bialgebra.tensorCoaction πX (Bialgebra.tensorCoaction πY πZ) ∘ₗ
        (TensorProduct.assoc Λ X Y Z).toLinearMap =
      (TensorProduct.assoc Λ X Y Z).toLinearMap.rTensor H ∘ₗ
        Bialgebra.tensorCoaction (Bialgebra.tensorCoaction πX πY) πZ := by
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp only [Bialgebra.tensorCoaction, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
  generalize πX x = a
  generalize πY y = b
  generalize πZ z = c
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, ha, ha']
  | tmul x h =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b b' hb hb' =>
      simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hb, hb']
    | tmul y h' =>
      induction c using TensorProduct.induction_on with
      | zero => simp
      | add c c' hc hc' =>
        simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hc, hc']
      | tmul z h'' => simp [mul_assoc]

/-- The tensor coaction with the unit coaction on the left. -/
theorem tensorCoaction_lid {X : Type} [AddCommGroup X] [Module Λ X] (πX : X →ₗ[Λ] X ⊗[Λ] H) :
    πX ∘ₗ (TensorProduct.lid Λ X).toLinearMap =
      (TensorProduct.lid Λ X).toLinearMap.rTensor H ∘ₗ
        Bialgebra.tensorCoaction ((TensorProduct.mk Λ Λ H).flip 1) πX := by
  refine TensorProduct.ext' fun r x => ?_
  simp only [Bialgebra.tensorCoaction, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul, LinearMap.flip_apply,
    TensorProduct.mk_apply, map_smul]
  generalize πX x = b
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add b b' hb hb' => simp only [map_add, TensorProduct.tmul_add, smul_add, hb, hb']
  | tmul y h => simp [TensorProduct.smul_tmul']

/-- The tensor coaction with the unit coaction on the right. -/
theorem tensorCoaction_rid {X : Type} [AddCommGroup X] [Module Λ X] (πX : X →ₗ[Λ] X ⊗[Λ] H) :
    πX ∘ₗ (TensorProduct.rid Λ X).toLinearMap =
      (TensorProduct.rid Λ X).toLinearMap.rTensor H ∘ₗ
        Bialgebra.tensorCoaction πX ((TensorProduct.mk Λ Λ H).flip 1) := by
  refine TensorProduct.ext' fun x r => ?_
  simp only [Bialgebra.tensorCoaction, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul, LinearMap.flip_apply,
    TensorProduct.mk_apply, map_smul]
  generalize πX x = b
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add b b' hb hb' => simp only [map_add, TensorProduct.add_tmul, smul_add, hb, hb']
  | tmul y h => simp [TensorProduct.smul_tmul']

end ComodMonoidal

section ComodCat

open HopfAlgebra

variable {Λ : Type} [CommRing Λ] {H : Type} [CommRing H] [HopfAlgebra Λ H] {W : Type} [Group W]
  {act : W →* (H ≃ₐ[Λ] H)}

/-- An isomorphism of representations compatible with the coactions is an isomorphism of
comodules. -/
def comodIsoMk {M N : EquivariantComodule act} (e : M.V ≅ N.V)
    (h : N.comodule.coact ∘ₗ e.hom.hom.toLinearMap =
      e.hom.hom.toLinearMap.rTensor H ∘ₗ M.comodule.coact) : M ≅ N where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    have hi : ∀ x, e.inv.hom (e.hom.hom x) = x := fun x =>
      congrArg (fun f => f.hom x) e.hom_inv_id
    have hi' : ∀ y, e.hom.hom (e.inv.hom y) = y := fun y =>
      congrArg (fun f => f.hom y) e.inv_hom_id
    have h1 : e.inv.hom.toLinearMap ∘ₗ e.hom.hom.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => hi x
    refine LinearMap.ext fun y => ?_
    calc M.comodule.coact (e.inv.hom y)
        = (e.inv.hom.toLinearMap.rTensor H ∘ₗ e.hom.hom.toLinearMap.rTensor H)
            (M.comodule.coact (e.inv.hom y)) := by
          rw [← LinearMap.rTensor_comp, h1, LinearMap.rTensor_id]; rfl
      _ = e.inv.hom.toLinearMap.rTensor H
            ((N.comodule.coact ∘ₗ e.hom.hom.toLinearMap) (e.inv.hom y)) := by
          rw [h]; rfl
      _ = _ := by
          change e.inv.hom.toLinearMap.rTensor H (N.comodule.coact (e.hom.hom (e.inv.hom y))) = _
          rw [hi']
          rfl⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

theorem coact_id (M : EquivariantComodule act) :
    M.comodule.coact ∘ₗ (LinearMap.id : M.V →ₗ[Λ] M.V) =
      (LinearMap.id : M.V →ₗ[Λ] M.V).rTensor H ∘ₗ M.comodule.coact := by
  rw [LinearMap.rTensor_id]
  rfl

/-- The tensor structure of `Rep(Spec H ⋊ W)`, lifted from `Rep_W(Λ)`. -/
instance comodMonoidalStruct : MonoidalCategoryStruct (EquivariantComodule act) where
  tensorObj := EquivariantComodule.tensorObj
  whiskerLeft M N N' f := ⟨M.V ◁ f.1, tensorCoaction_map M.comodule.coact M.comodule.coact
    N.comodule.coact N'.comodule.coact LinearMap.id f.1.hom.toLinearMap (coact_id M) f.2⟩
  whiskerRight {M M'} f N := ⟨f.1 ▷ N.V, tensorCoaction_map M.comodule.coact M'.comodule.coact
    N.comodule.coact N.comodule.coact f.1.hom.toLinearMap LinearMap.id f.2 (coact_id N)⟩
  tensorHom {M M' N N'} f g := ⟨f.1 ⊗ₘ g.1, tensorCoaction_map M.comodule.coact
    M'.comodule.coact N.comodule.coact N'.comodule.coact f.1.hom.toLinearMap g.1.hom.toLinearMap
    f.2 g.2⟩
  tensorUnit := EquivariantComodule.tensorUnitObj act
  associator M N P := comodIsoMk (α_ M.V N.V P.V)
    (tensorCoaction_assoc M.comodule.coact N.comodule.coact P.comodule.coact)
  leftUnitor M := comodIsoMk (λ_ M.V) (tensorCoaction_lid M.comodule.coact)
  rightUnitor M := comodIsoMk (ρ_ M.V) (tensorCoaction_rid M.comodule.coact)

instance : (EquivariantComodule.forget act).Faithful :=
  ⟨fun h => Subtype.ext h⟩

/-- `Rep(Spec H ⋊ W)` is monoidal, the forgetful functor to `Rep_W(Λ)` strictly monoidal. -/
instance comodMonoidal : MonoidalCategory (EquivariantComodule act) :=
  Monoidal.induced (EquivariantComodule.forget act)
    { μIso := fun _ _ => Iso.refl _
      whiskerLeft_eq := fun _ _ _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
      whiskerRight_eq := fun _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
      tensorHom_eq := fun _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
      εIso := Iso.refl _
      associator_eq := fun X Y Z => by
        change (α_ X.V Y.V Z.V).hom = 𝟙 _ ≫ (𝟙 (X.V ⊗ Y.V : Rep.{0} Λ W) ▷ Z.V) ≫
          (α_ X.V Y.V Z.V).hom ≫
          ((𝟙 X.V ⊗ₘ 𝟙 (Y.V ⊗ Z.V : Rep.{0} Λ W)) ≫ 𝟙 _)
        simp
      leftUnitor_eq := fun X => by
        change (λ_ X.V).hom = 𝟙 _ ≫ (𝟙 (𝟙_ (Rep.{0} Λ W)) ▷ X.V) ≫ (λ_ X.V).hom
        simp
      rightUnitor_eq := fun X => by
        change (ρ_ X.V).hom = 𝟙 _ ≫ (X.V ◁ 𝟙 (𝟙_ (Rep.{0} Λ W))) ≫ (ρ_ X.V).hom
        simp }

/-- Comodules internal to `Rep_W(Λ)` form a monoidal full subcategory. -/
instance comodCont_isMonoidal [TopologicalSpace Λ] [TopologicalSpace W]
    [(Rep.continuousObjects Λ W).IsMonoidal] :
    ((Rep.continuousObjects Λ W).inverseImage (EquivariantComodule.forget act)).IsMonoidal where
  prop_unit := (Rep.continuousObjects Λ W).prop_unit
  prop_tensor _ _ hX hY := (Rep.continuousObjects Λ W).prop_tensor hX hY

end ComodCat

section GmTower

open HopfAlgebra

variable {p : ℕ}

/-- `Ẑ^p = lim_{p ∤ n} ℤ/n`. -/
abbrev HatZ (p : ℕ) : Type := ZMod.primeToPCompletion p

/-- `Ẑ^p[T, T⁻¹]`, the Hopf algebra of `𝔾_m` over `Ẑ^p`. -/
abbrev LHat (p : ℕ) : Type := LaurentPolynomial (HatZ p)

/-- `ℤ/n ⊗_{Ẑ^p} Ẑ^p[T, T⁻¹]`, the Hopf algebra of `𝔾_{m, ℤ/n}`. -/
abbrev HGm (p : ℕ) (n : ZMod.PrimeToPIndex p) : Type := ZMod n.1 ⊗[HatZ p] LHat p

/-- `W` acts trivially on `𝔾_m` (split torus). -/
abbrev actGm (p : ℕ) (n : ZMod.PrimeToPIndex p) : WeilFq →* (HGm p n ≃ₐ[ZMod n.1] HGm p n) := 1

/-- `Rep(𝔾_{m, ℤ/n})` internal to `Rep_W(ℤ/n)`: by geometric Satake for the torus,
`Sat_{𝔾_m}(ℤ/n)`. -/
abbrev SatGm (p : ℕ) (n : ZMod.PrimeToPIndex p) : Type 1 :=
  ((Rep.continuousObjects (ZMod n.1) WeilFq).inverseImage
    (EquivariantComodule.forget (actGm p n))).FullSubcategory

/-- `S`-linear maps out of `S ⊗_R M` agree if they agree on `1 ⊗ m`. -/
theorem tensor_linearMap_ext_one {R S M P : Type} [CommRing R] [CommRing S] [A : Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module S P] {f g : S ⊗[R] M →ₗ[S] P}
    (h : ∀ m, f (1 ⊗ₜ m) = g (1 ⊗ₜ m)) : f = g :=
  tensor_linearMap_ext fun s m => by
    rw [show s ⊗ₜ[R] m = s • ((1 : S) ⊗ₜ[R] m) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, map_smul, h]

theorem hatTower {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1) :
    letI := zAlg h
    IsScalarTower (HatZ p) (ZMod n.1) (ZMod m.1) := by
  letI := zAlg h
  exact IsScalarTower.of_algebraMap_eq fun x => (x.2 m n h).symm

variable {m n : ZMod.PrimeToPIndex p} (h : m.1 ∣ n.1)

/-- `ℤ/m ⊗_{ℤ/n} H_n ≅ H_m`. -/
def kappa : letI := zAlg h
    ZMod m.1 ⊗[ZMod n.1] HGm p n ≃ₗ[ZMod m.1] HGm p m :=
  letI := zAlg h
  haveI := hatTower h
  TensorProduct.AlgebraTensorModule.cancelBaseChange (HatZ p) (ZMod n.1) (ZMod m.1) (ZMod m.1)
    (LHat p)

/-- `ψ : H_n → H_m`, `r ⊗ a ↦ r̄ ⊗ a`. -/
def psi : HGm p n →+ HGm p m :=
  letI := zAlg h
  (kappa h).toLinearMap.toAddMonoidHom.comp
    (TensorProduct.mk (ZMod n.1) (ZMod m.1) (HGm p n) 1).toAddMonoidHom

theorem psi_tmul (r : ZMod n.1) (a : LHat p) :
    psi h (r ⊗ₜ a) = ZMod.castHom h (ZMod m.1) r ⊗ₜ a := by
  letI := zAlg h
  change (r • (1 : ZMod m.1)) ⊗ₜ[HatZ p] a = _
  rw [Algebra.smul_def, mul_one]
  rfl

/-- `ℤ/m ⊗_{ℤ/n} (V ⊗ H_n) → (ℤ/m ⊗_{ℤ/n} V) ⊗ H_m`. -/
def bcChain (V : Type) [AddCommGroup V] [Module (ZMod n.1) V] : letI := zAlg h
    ZMod m.1 ⊗[ZMod n.1] (V ⊗[ZMod n.1] HGm p n) →ₗ[ZMod m.1]
      (ZMod m.1 ⊗[ZMod n.1] V) ⊗[ZMod m.1] HGm p m :=
  letI := zAlg h
  (kappa h).toLinearMap.lTensor _ ∘ₗ
    (TensorProduct.AlgebraTensorModule.distribBaseChange (ZMod n.1) (ZMod m.1) V
      (HGm p n)).toLinearMap

/-- `Θ : V ⊗ H_n → (ℤ/m ⊗ V) ⊗ H_m`, `v ⊗ c ↦ (1 ⊗ v) ⊗ ψ c`. -/
def theta (V : Type) [AddCommGroup V] [Module (ZMod n.1) V] :
    letI := zAlg h
    V ⊗[ZMod n.1] HGm p n →+ (ZMod m.1 ⊗[ZMod n.1] V) ⊗[ZMod m.1] HGm p m :=
  letI := zAlg h
  (bcChain h V).toAddMonoidHom.comp
    (TensorProduct.mk (ZMod n.1) (ZMod m.1) (V ⊗[ZMod n.1] HGm p n) 1).toAddMonoidHom

theorem theta_tmul (V : Type) [AddCommGroup V] [Module (ZMod n.1) V] (v : V) (c : HGm p n) :
    letI := zAlg h
    theta h V (v ⊗ₜ c) = ((1 : ZMod m.1) ⊗ₜ[ZMod n.1] v) ⊗ₜ[ZMod m.1] psi h c :=
  rfl

/-- `Θ₃ : V ⊗ H_n ⊗ H_n → (ℤ/m ⊗ V) ⊗ H_m ⊗ H_m`, `v ⊗ c ⊗ d ↦ (1 ⊗ v) ⊗ ψ c ⊗ ψ d`. -/
def theta3 (V : Type) [AddCommGroup V] [Module (ZMod n.1) V] :
    letI := zAlg h
    V ⊗[ZMod n.1] (HGm p n ⊗[ZMod n.1] HGm p n) →+
      (ZMod m.1 ⊗[ZMod n.1] V) ⊗[ZMod m.1] (HGm p m ⊗[ZMod m.1] HGm p m) :=
  letI := zAlg h
  (((TensorProduct.map (kappa h).toLinearMap (kappa h).toLinearMap ∘ₗ
      (TensorProduct.AlgebraTensorModule.distribBaseChange (ZMod n.1) (ZMod m.1) (HGm p n)
        (HGm p n)).toLinearMap).lTensor _ ∘ₗ
    (TensorProduct.AlgebraTensorModule.distribBaseChange (ZMod n.1) (ZMod m.1) V
      (HGm p n ⊗[ZMod n.1] HGm p n)).toLinearMap).toAddMonoidHom.comp
    (TensorProduct.mk (ZMod n.1) (ZMod m.1) _ 1).toAddMonoidHom)

theorem theta3_tmul (V : Type) [AddCommGroup V] [Module (ZMod n.1) V] (v : V) (c d : HGm p n) :
    letI := zAlg h
    theta3 h V (v ⊗ₜ (c ⊗ₜ d)) =
      ((1 : ZMod m.1) ⊗ₜ[ZMod n.1] v) ⊗ₜ[ZMod m.1] (psi h c ⊗ₜ[ZMod m.1] psi h d) :=
  rfl

theorem castHom_algebraMap (x : HatZ p) :
    ZMod.castHom h (ZMod m.1) (algebraMap (HatZ p) (ZMod n.1) x) =
      algebraMap (HatZ p) (ZMod m.1) x :=
  x.2 m n h

theorem theta_rTensor {V V₂ : Type} [AddCommGroup V] [Module (ZMod n.1) V] [AddCommGroup V₂]
    [Module (ZMod n.1) V₂] (f : V →ₗ[ZMod n.1] V₂) (b : V ⊗[ZMod n.1] HGm p n) :
    letI := zAlg h
    theta h V₂ (f.rTensor _ b) = (f.baseChange (ZMod m.1)).rTensor _ (theta h V b) := by
  letI := zAlg h
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul v c => rfl

set_option synthInstance.maxHeartbeats 100000 in
theorem psi_comul (c : HGm p n) :
    letI := zAlg h
    Coalgebra.comul (R := ZMod m.1) (psi h c) =
      (TensorProduct.map (kappa h).toLinearMap (kappa h).toLinearMap ∘ₗ
        (TensorProduct.AlgebraTensorModule.distribBaseChange (ZMod n.1) (ZMod m.1) (HGm p n)
          (HGm p n)).toLinearMap) (1 ⊗ₜ Coalgebra.comul (R := ZMod n.1) c) := by
  letI := zAlg h
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
  | tmul r a =>
    rw [psi_tmul, TensorProduct.comul_tmul, TensorProduct.comul_tmul, CommSemiring.comul_apply,
      CommSemiring.comul_apply]
    generalize Coalgebra.comul (R := HatZ p) a = t
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | tmul a₁ a₂ =>
      simp only [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
        LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul]
      show _ = psi h (1 ⊗ₜ a₁) ⊗ₜ psi h (r ⊗ₜ a₂)
      rw [psi_tmul, psi_tmul, map_one]

/-- The coaction of `ℤ/m ⊗_{ℤ/n} M`: `s ⊗ v ↦ s · Θ(π v)`. -/
def bcCoact (M : EquivariantComodule (actGm p n)) :
    letI := zAlg h
    ZMod m.1 ⊗[ZMod n.1] M.V →ₗ[ZMod m.1] (ZMod m.1 ⊗[ZMod n.1] M.V) ⊗[ZMod m.1] HGm p m :=
  letI := zAlg h
  bcChain h M.V ∘ₗ M.comodule.coact.baseChange (ZMod m.1)

theorem bcCoact_one (M : EquivariantComodule (actGm p n)) (v : M.V) :
    letI := zAlg h
    bcCoact h M ((1 : ZMod m.1) ⊗ₜ v) = theta h M.V (M.comodule.coact v) :=
  rfl

theorem theta_assoc (M : EquivariantComodule (actGm p n)) (b : M.V ⊗[ZMod n.1] HGm p n) :
    letI := zAlg h
    TensorProduct.assoc (ZMod m.1) _ _ _ ((bcCoact h M).rTensor _ (theta h M.V b)) =
      theta3 h M.V (TensorProduct.assoc (ZMod n.1) _ _ _ (M.comodule.coact.rTensor _ b)) := by
  letI := zAlg h
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul v c =>
    rw [theta_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, bcCoact_one]
    generalize M.comodule.coact v = b
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
    | tmul v' c' => rfl

theorem theta_comul (V : Type) [AddCommGroup V] [Module (ZMod n.1) V]
    (b : V ⊗[ZMod n.1] HGm p n) :
    letI := zAlg h
    (Coalgebra.comul (R := ZMod m.1) (A := HGm p m)).lTensor _ (theta h V b) =
      theta3 h V ((Coalgebra.comul (R := ZMod n.1) (A := HGm p n)).lTensor _ b) := by
  letI := zAlg h
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul v c =>
    rw [theta_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, psi_comul]
    generalize Coalgebra.comul (R := ZMod n.1) c = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | tmul c d => rfl

theorem theta_counit (V : Type) [AddCommGroup V] [Module (ZMod n.1) V]
    (b : V ⊗[ZMod n.1] HGm p n) :
    letI := zAlg h
    TensorProduct.rid (ZMod m.1) _ ((Coalgebra.counit (R := ZMod m.1) (A := HGm p m)).lTensor _
        (theta h V b)) =
      (1 : ZMod m.1) ⊗ₜ[ZMod n.1] TensorProduct.rid (ZMod n.1) V
        ((Coalgebra.counit (R := ZMod n.1) (A := HGm p n)).lTensor _ b) := by
  letI := zAlg h
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, TensorProduct.tmul_add]
  | tmul v c =>
    rw [theta_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      TensorProduct.rid_tmul]
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_smul, ha, hb, TensorProduct.tmul_add]
    | tmul r a =>
      rw [psi_tmul, TensorProduct.counit_tmul, TensorProduct.counit_tmul]
      rw [TensorProduct.smul_tmul', ← TensorProduct.smul_tmul]
      congr 1
      simp only [smul_eq_mul, mul_one, Algebra.smul_def, CommSemiring.counit_apply]
      change _ = ZMod.castHom h (ZMod m.1) _
      simp only [map_mul, castHom_algebraMap]

/-- `ℤ/m ⊗_{ℤ/n} M`, a comodule over `H_m = ℤ/m ⊗_{ℤ/n} H_n`. -/
def bcComod (M : EquivariantComodule (actGm p n)) : EquivariantComodule (actGm p m) where
  V := (@bcFunctor WeilFq _ _ _ _ _ (zAlg h)).obj M.V
  comodule :=
    { coact := bcCoact h M
      coassoc := by
        letI := zAlg h
        refine tensor_linearMap_ext_one fun v => ?_
        change TensorProduct.assoc _ _ _ _ ((bcCoact h M).rTensor _ (bcCoact h M (1 ⊗ₜ v))) =
          (Coalgebra.comul (R := ZMod m.1) (A := HGm p m)).lTensor _ (bcCoact h M (1 ⊗ₜ v))
        rw [bcCoact_one, theta_assoc, theta_comul]
        exact congrArg (theta3 h M.V) (LinearMap.congr_fun M.comodule.coassoc v)
      coact_counit := by
        letI := zAlg h
        refine tensor_linearMap_ext_one fun v => ?_
        change TensorProduct.rid _ _ ((Coalgebra.counit (R := ZMod m.1) (A := HGm p m)).lTensor _
          (bcCoact h M (1 ⊗ₜ v))) = 1 ⊗ₜ v
        rw [bcCoact_one, theta_counit]
        exact congrArg _ (LinearMap.congr_fun M.comodule.coact_counit v) }
  equivariant w := by
    letI := zAlg h
    refine tensor_linearMap_ext_one fun v => ?_
    change bcCoact h M (1 ⊗ₜ M.V.ρ w v) =
      ((M.V.ρ w).baseChange (ZMod m.1)).rTensor _ (bcCoact h M (1 ⊗ₜ v))
    rw [bcCoact_one, bcCoact_one, ← theta_rTensor]
    exact congrArg (theta h M.V) (LinearMap.congr_fun (M.equivariant w) v)

/-- `ℤ/m ⊗_{ℤ/n} f` for a comodule map `f`. -/
def bcComodMap {M N : EquivariantComodule (actGm p n)} (f : M ⟶ N) : bcComod h M ⟶ bcComod h N :=
  ⟨(@bcFunctor WeilFq _ _ _ _ _ (zAlg h)).map f.1, by
    letI := zAlg h
    refine tensor_linearMap_ext_one fun v => ?_
    change bcCoact h N (1 ⊗ₜ f.1.hom v) =
      (f.1.hom.toLinearMap.baseChange (ZMod m.1)).rTensor _ (bcCoact h M (1 ⊗ₜ v))
    rw [bcCoact_one, bcCoact_one, ← theta_rTensor]
    exact congrArg (theta h N.V) (LinearMap.congr_fun f.2 v)⟩

/-- `− ⊗ ℤ/m : Sat_{𝔾_m}(ℤ/n) → Sat_{𝔾_m}(ℤ/m)`. -/
def redGm : SatGm p n ⥤ SatGm p m where
  obj A := ⟨bcComod h A.obj, bc_mem h A.obj.V A.property⟩
  map f := ObjectProperty.homMk (bcComodMap h f.hom)
  map_id A := ObjectProperty.hom_ext _ (Subtype.ext
    ((@bcFunctor WeilFq _ _ _ _ _ (zAlg h)).map_id A.obj.V))
  map_comp f g := ObjectProperty.hom_ext _ (Subtype.ext
    ((@bcFunctor WeilFq _ _ _ _ _ (zAlg h)).map_comp f.hom.1 g.hom.1))

theorem psi_refl (c : HGm p n) : psi (dvd_refl n.1) c = c := by
  induction c using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add a b ha hb => rw [map_add, ha, hb]
  | tmul r a => rw [psi_tmul, ZMod.castHom_self]; rfl

theorem bcCoact_refl (M : EquivariantComodule (actGm p n)) (b : M.V ⊗[ZMod n.1] HGm p n) :
    (((bcSelfIso' _ (zAlg (dvd_refl n.1)) (zAlg_refl n.1)).hom.app M.V).hom.toLinearMap.rTensor
      (HGm p n)) (theta (dvd_refl n.1) M.V b) = b := by
  induction b using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add a b ha hb =>
    refine (congrArg _ (map_add (theta (dvd_refl n.1) M.V) a b)).trans ?_
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) ha hb)
  | tmul v c =>
    refine (congrArg _ (theta_tmul (dvd_refl n.1) M.V v c)).trans ?_
    refine (LinearMap.rTensor_tmul _ _ _ _).trans ?_
    exact congrArg₂ (TensorProduct.tmul (ZMod n.1))
      ((bcSelfIso'_hom_tmul _ (zAlg (dvd_refl n.1)) (zAlg_refl n.1) M.V 1 v).trans (one_smul _ v))
      (psi_refl c)

/-- `− ⊗_{ℤ/n} ℤ/n ≅ 𝟭` on `Sat_{𝔾_m}(ℤ/n)`. -/
def redIdGm (n : ZMod.PrimeToPIndex p) : redGm (dvd_refl n.1) ≅ 𝟭 (SatGm p n) :=
  NatIso.ofComponents
    (fun A => ObjectProperty.isoMk _ (comodIsoMk
      ((bcSelfIso' _ (zAlg (dvd_refl n.1)) (zAlg_refl n.1)).app A.obj.V)
      (tensor_linearMap_ext_one (A := zAlg (dvd_refl n.1)) fun v =>
        (congrArg A.obj.comodule.coact ((bcSelfIso'_hom_tmul _ (zAlg (dvd_refl n.1))
          (zAlg_refl n.1) A.obj.V 1 v).trans (one_smul _ v))).trans
            (bcCoact_refl A.obj (A.obj.comodule.coact v)).symm)))
    fun f => ObjectProperty.hom_ext _ (Subtype.ext
      ((bcSelfIso' _ (zAlg (dvd_refl n.1)) (zAlg_refl n.1)).hom.naturality f.hom.1))

theorem theta_comp {l : ZMod.PrimeToPIndex p} (h₁ : l.1 ∣ m.1) (h₂ : m.1 ∣ n.1) (V : Type)
    [AddCommGroup V] [Module (ZMod n.1) V] (b : V ⊗[ZMod n.1] HGm p n) :
    letI := zAlg h₁; letI := zAlg h₂; letI := zAlg (h₁.trans h₂); haveI := zTower h₁ h₂
    theta h₁ (ZMod m.1 ⊗[ZMod n.1] V) (theta h₂ V b) =
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange (ZMod n.1) (ZMod m.1) (ZMod l.1)
        (ZMod l.1) V).symm.toLinearMap.rTensor _) (theta (h₁.trans h₂) V b) := by
  letI := zAlg h₁; letI := zAlg h₂; letI := zAlg (h₁.trans h₂); haveI := zTower h₁ h₂
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul v c =>
    rw [theta_tmul, theta_tmul, theta_tmul, LinearMap.rTensor_tmul]
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
    | tmul r a =>
      rw [psi_tmul, psi_tmul, psi_tmul, zAlg_comp]
      rfl

/-- `− ⊗_{ℤ/n} ℤ/l ≅ (− ⊗_{ℤ/n} ℤ/m) ⊗_{ℤ/m} ℤ/l` on `Sat_{𝔾_m}`. -/
def redCompGm {l : ZMod.PrimeToPIndex p} (h₁ : l.1 ∣ m.1) (h₂ : m.1 ∣ n.1) :
    redGm (h₁.trans h₂) ≅ redGm h₂ ⋙ redGm h₁ :=
  letI := zAlg h₁; letI := zAlg h₂; letI := zAlg (h₁.trans h₂); haveI := zTower h₁ h₂
  NatIso.ofComponents
    (fun A => ObjectProperty.isoMk _ (comodIsoMk
      ((bcCompIso (ZMod n.1) (ZMod m.1) (ZMod l.1)).app A.obj.V)
      (tensor_linearMap_ext_one (A := zAlg (h₁.trans h₂)) fun v =>
        theta_comp h₁ h₂ A.obj.V (A.obj.comodule.coact v))))
    fun f => ObjectProperty.hom_ext _ (Subtype.ext
      ((bcCompIso (W := WeilFq) (ZMod n.1) (ZMod m.1) (ZMod l.1)).hom.naturality f.hom.1))

/-- The fibre functor `Sat_{𝔾_m}(ℤ/n) → Rep_W(ℤ/n)`: the underlying representation. -/
def fibreGm (n : ZMod.PrimeToPIndex p) : SatGm p n ⥤ RepCont p n :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ EquivariantComodule.forget (actGm p n))
    fun A => A.property

end GmTower

/-- The tower `(Sat_{𝔾_m}(ℤ/n))_n` for the split torus `G = 𝔾_m` over a finite field: by geometric
Satake for tori, `Sat_{𝔾_m}(ℤ/n) ≃ Rep(𝔾_{m, ℤ/n})` internal to `Rep_W(ℤ/n)`, `W = ℤ`, with base
change `ℤ/m ⊗_{ℤ/n} −` of comodules and the fibre functor the underlying representation. -/
def gmSatakeTower (p : ℕ) : SatakeTower p WeilFq (SatGm p) where
  red h := redGm h
  redId n := redIdGm n
  redComp h₁ h₂ := redCompGm h₁ h₂
  redComp_redId_left {m n} h X := ObjectProperty.hom_ext _ (Subtype.ext (by
    let := zAlg h
    exact bcCompIso_bcSelfIso'_left (zAlg (dvd_refl m.1)) (zAlg_refl m.1) (zTower _ _) X.obj.V))
  redComp_redId_right {m n} h X := ObjectProperty.hom_ext _ (Subtype.ext (by
    let := zAlg h
    exact bcCompIso_bcSelfIso'_right (zAlg (dvd_refl n.1)) (zAlg_refl n.1) (zTower _ _) X.obj.V))
  redComp_assoc h₁ h₂ h₃ X := ObjectProperty.hom_ext _ (Subtype.ext (Rep.hom_ext
    (Representation.IntertwiningMap.ext
      (tensor_linearMap_ext (A := zAlg ((h₁.trans h₂).trans h₃)) fun _ _ => rfl))))
  fibre n := fibreGm n
  fibre_faithful n := (ComplementaryLemmas.SatakeTower.gmSatakeTower p).fibre_faithful n
  fibre_reflectsIsomorphisms n :=
    (ComplementaryLemmas.SatakeTower.gmSatakeTower p).fibre_reflectsIsomorphisms n
  fibre_preservesFiniteLimits n :=
    (ComplementaryLemmas.SatakeTower.gmSatakeTower p).fibre_preservesFiniteLimits n
  fibre_preservesFiniteColimits n :=
    (ComplementaryLemmas.SatakeTower.gmSatakeTower p).fibre_preservesFiniteColimits n
  hasEqualizer n _ _ f g h := (ComplementaryLemmas.SatakeTower.gmSatakeTower p).hasEqualizer n f g h
  hasCoequalizer n _ _ f g h :=
    (ComplementaryLemmas.SatakeTower.gmSatakeTower p).hasCoequalizer n f g h
  fibreTensor _ _ _ := Iso.refl _
  fibreTensor_natural _ _ _ _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  fibreUnit _ := Iso.refl _
  fibreRed _ := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl
  fibreRed_refl n A x := (bcSelfIso'_inv_apply _ _ _ A.obj.V x).symm
  fibreRed_trans _ _ _ _ := rfl

section GmDual

open HopfAlgebra LaurentPolynomial

variable {p : ℕ}

/-- `Ẑ^p` has no `n`-torsion for `n` prime to `p`. -/
theorem hatZ_torsionFree (n : ZMod.PrimeToPIndex p) (y : HatZ p) (hy : n.1 • y = 0) : y = 0 := by
  refine Subtype.ext (funext fun k => ?_)
  let nk : ZMod.PrimeToPIndex p :=
    ⟨n.1 * k.1, Nat.mul_pos n.2.1 k.2.1, Nat.coprime_mul_iff_left.mpr ⟨n.2.2, k.2.2⟩⟩
  have hk : k.1 ∣ nk.1 := dvd_mul_left k.1 n.1
  have e1 : (n.1 : ZMod nk.1) * y.1 nk = 0 := by
    have := congrFun (congrArg Subtype.val hy) nk
    simpa [nsmul_eq_mul] using this
  haveI : NeZero nk.1 := ⟨nk.2.1.ne'⟩
  have e2 : nk.1 ∣ n.1 * (y.1 nk).val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact e1
  have e3 : k.1 ∣ (y.1 nk).val := Nat.dvd_of_mul_dvd_mul_left n.2.1 e2
  rw [← y.2 k nk hk, ← ZMod.natCast_zmod_val (y.1 nk), map_natCast,
    (ZMod.natCast_eq_zero_iff _ _).mpr e3]
  rfl

/-- The `k`-th coefficient `Ẑ^p[T, T⁻¹] → Ẑ^p`. -/
def coeffK (k : ℤ) : LHat p →ₗ[HatZ p] HatZ p :=
  Finsupp.lapply k ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv (HatZ p)).toLinearMap

/-- The character `χ_k : 𝔾_m → 𝔾_m`, `t ↦ t^k`: the comodule `ℤ/n`, `v ↦ v ⊗ T^k`. -/
def chiComod (n : ZMod.PrimeToPIndex p) (k : ℤ) : EquivariantComodule (actGm p n) where
  V := 𝟙_ (Rep.{0} (ZMod n.1) WeilFq)
  comodule :=
    { coact := (TensorProduct.mk (ZMod n.1) (ZMod n.1) (HGm p n)).flip (1 ⊗ₜ T k)
      coassoc := by
        ext
        simp [TensorProduct.comul_tmul, CommSemiring.comul_apply, comul_T]
      coact_counit := by
        ext
        simp [TensorProduct.counit_tmul, CommSemiring.counit_apply, counit_T] }
  equivariant w := by
    ext
    simp

/-- `χ_k ∈ Sat_{𝔾_m}(ℤ/n)`. -/
def chiGm (n : ZMod.PrimeToPIndex p) (k : ℤ) : SatGm p n :=
  ⟨chiComod n k, (Rep.continuousObjects (ZMod n.1) WeilFq).prop_unit⟩

/-- A `ℤ/n`-submodule of `ℤ/n ⊗ Ẑ^p[T, T⁻¹]` containing every `1 ⊗ T^k` is everything. -/
theorem span_eq_top_of_T (n : ZMod.PrimeToPIndex p) (P : Submodule (ZMod n.1) (HGm p n))
    (hT : ∀ k : ℤ, (1 : ZMod n.1) ⊗ₜ[HatZ p] (T k : LHat p) ∈ P) : P = ⊤ := by
  have h1 : ∀ f : LHat p, (1 : ZMod n.1) ⊗ₜ[HatZ p] f ∈ P := fun f => by
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg => rw [TensorProduct.tmul_add]; exact P.add_mem hf hg
    | C_mul_T k a =>
      rw [← smul_eq_C_mul, ← TensorProduct.smul_tmul, ← mul_one (a • (1 : ZMod n.1)),
        ← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact P.smul_mem _ (hT k)
  refine Submodule.eq_top_iff'.mpr fun y => ?_
  induction y using TensorProduct.induction_on with
  | zero => exact P.zero_mem
  | add a b ha hb => exact P.add_mem ha hb
  | tmul r f =>
    rw [← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul']
    exact P.smul_mem r (h1 f)

/-- The Tannaka dual group of `Ŝat_{𝔾_m}(Ẑ^p)` for the split torus `G = 𝔾_m`: `Ǧ = 𝔾_m`,
`H_G = Ẑ^p[T, T⁻¹]` (trivial `W`-action), with `Sat_{𝔾_m}(ℤ/n) = Rep(𝔾_{m, ℤ/n})` at every
level, `ℤ/n ⊗ H_G` spanned by the matrix coefficients `T^k` of the characters `χ_k`. -/
def gmTannakaDual (p : ℕ) : SatakeTower.TannakaDualGroup (gmSatakeTower p) where
  H := LHat p
  act := 1
  comul_act _ := by
    change _ ∘ₗ LinearMap.id = TensorProduct.map LinearMap.id LinearMap.id ∘ₗ _
    rw [TensorProduct.map_id]
    rfl
  continuous_act := by
    let _ := moduleTopology (HatZ p) (LHat p)
    exact continuous_snd
  actMod _ := 1
  actMod_tmul _ _ _ := rfl
  equivalence _ := CategoryTheory.Equivalence.refl
  iso _ := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl
  tensorIso _ _ _ := Iso.refl _
  tensorIso_hom _ _ _ := by
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    simp
  unitIso _ := Iso.refl _
  unitIso_hom _ := by
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    simp
  torsionFree n x hx := by
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun k => ?_)
    refine hatZ_torsionFree n _ ?_
    have := congrArg (coeffK k) hx
    rwa [map_nsmul, map_zero] at this
  separated x hx := by
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun k => ?_)
    refine Subtype.ext (funext fun n => ?_)
    have := congrArg (TensorProduct.rid (HatZ p) (ZMod n.1) ∘
      (coeffK (p := p) k).lTensor (ZMod n.1)) (hx n)
    simp only [Function.comp_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero,
      Algebra.smul_def, mul_one] at this
    exact this
  span_matrixElement n := span_eq_top_of_T n _ fun k => Submodule.subset_span
    ⟨chiGm n k, LinearMap.id, (1 : ZMod n.1), by
      change _ = TensorProduct.lid _ _ (LinearMap.rTensor _ LinearMap.id
        ((1 : ZMod n.1) ⊗ₜ[ZMod n.1] ((1 : ZMod n.1) ⊗ₜ[HatZ p] (T k : LHat p))))
      rw [LinearMap.rTensor_tmul, LinearMap.id_apply, TensorProduct.lid_tmul, one_smul]⟩
  equivalence_red h A := by
    refine ⟨theta h A.obj.V, fun v r a => ?_, fun v => rfl⟩
    exact (theta_tmul h A.obj.V v _).trans (congrArg _ (psi_tmul h r a))

/-- The tower `(Sat_{𝔾_m}(ℤ/n))_{5 ∤ n} = (Rep(𝔾_{m, ℤ/n}))_n` of the split torus over a finite
field of characteristic `5`, `W = ℤ`. -/
def gmSatakeTower5 : SatakeTower 5 WeilFq (SatGm 5) :=
  gmSatakeTower 5

/-- The Tannaka dual group `Ǧ = 𝔾_m`, `H_G = Ẑ^5[T, T⁻¹]`, of `Ŝat_{𝔾_m}(Ẑ^5)` for the split
torus over a finite field of characteristic `5`, `W = ℤ` acting trivially. -/
def gmTannakaDual5 : SatakeTower.TannakaDualGroup gmSatakeTower5 :=
  gmTannakaDual 5

end GmDual

end NT.Witnesses.RepresentationTheory.GeometricLanglands.Satake.Tannakian
