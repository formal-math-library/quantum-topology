import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImageHolonomic
import Canon.Lemmas.LanglandsSatake.Convolution.PartHypotheses
import Canon.Lemmas.LanglandsSatake.DerivedCategory.NaturalEndomorphism
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PartBound
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PartTotal
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ProductParts

/-!
# Bounds on the parts of a composite

Let `g : X ⟶ Y` and `f : Y ⟶ Z` be smooth and let `N` be a module on `X`, decomposed along the
pairs of relative dimensions of `g` and `f` with the degrees `r - δ'`, `r` the relative dimension
of `g`. If `g_* N` is bounded below by `-δ'`, the right adjoint of the inverse image along `g`
takes this target to degrees at least `0`; the cohomology of the parts over the part `W_s` of `f`
lives on `W_s`, so if the direct images along `f` of the cohomology of the whole are bounded below
by `-δ`, the right adjoint along `f` takes it to degrees at least `s - δ`.

## Main results

* `LanglandsSatake.nonempty_kInjectiveDerived_compParts_iso`,
  `LanglandsSatake.isGE_kInjectiveDerived_compParts`,
  `LanglandsSatake.isLE_kInjectiveDerived_compParts`,
  `LanglandsSatake.isGE_kInjectiveDerived_homology_partTarget`
-/

noncomputable section

universe w₁ w₂ w₃ u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  DerivedCategory ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] DerivedCategory.kInjectiveDerivedCommShift

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

section Fixed

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {U V : Opens T}
  (hU : IsClosed (U : Set T))

/-- The extension from a smaller part is fixed by the projection onto a part. -/
theorem clopenProjection_app_extendFromOpen (hV : IsClosed (V : Set T)) (h : V ≤ U)
    (M : SheafOfModules.{u} R) :
    (clopenProjection R hU).app ((extendFromOpen V R).obj M) = 𝟙 _ := by
  let s := extendFromClopenSection R hV M
  let v := (extendFromOpenUnit V R).app M
  have hsv : s ≫ v = 𝟙 _ := extendFromClopenSection_unit R hV M
  have hp : (clopenProjection R hV).app M ≫ (clopenProjection R hU).app M =
      (clopenProjection R hV).app M := by
    rw [← NatTrans.comp_app, clopenProjection_comp, clopenProjection_congr (inf_eq_left.2 h) _ hV]
  have hs : s ≫ (clopenProjection R hU).app M = s := by
    have : s ≫ (clopenProjection R hV).app M = s := by
      change s ≫ v ≫ s = s
      rw [← Category.assoc, hsv, Category.id_comp]
    rw [← this, Category.assoc, hp]
  have hn : (clopenProjection R hU).app ((extendFromOpen V R).obj M) ≫ s =
      s ≫ (clopenProjection R hU).app M :=
    ((clopenProjection R hU).naturality s).symm
  refine (Category.comp_id _).symm.trans ((congrArg ((clopenProjection R hU).app _ ≫ ·)
    hsv.symm).trans ((Category.assoc _ _ _).symm.trans ?_))
  exact (congrArg (· ≫ v) (hn.trans hs)).trans hsv

/-- A module fixed by the projection onto a part is its extension from it. -/
def isoExtendFromOpenOfFixed {M : SheafOfModules.{u} R} (h : (clopenProjection R hU).app M = 𝟙 M) :
    M ≅ (extendFromOpen U R).obj M where
  hom := (extendFromOpenUnit U R).app M
  inv := extendFromClopenSection R hU M
  hom_inv_id := h
  inv_hom_id := extendFromClopenSection_unit R hU M

/-- A summand fixed by the projection onto a part is a summand of the extension from it. -/
def retractExtendFromOpenOfFixed {M M' : SheafOfModules.{u} R} (r : Retract M M')
    (h : (clopenProjection R hU).app M = 𝟙 M) : Retract M ((extendFromOpen U R).obj M') where
  i := r.i ≫ (extendFromOpenUnit U R).app M'
  r := extendFromClopenSection R hU M' ≫ r.r
  retract := by
    have hn : r.i ≫ (clopenProjection R hU).app M' = (clopenProjection R hU).app M ≫ r.i :=
      (clopenProjection R hU).naturality r.i
    rw [h] at hn
    change r.i ≫ (clopenProjection R hU).app M' = 𝟙 M ≫ r.i at hn
    rw [Category.id_comp] at hn
    rw [Category.assoc, ← Category.assoc ((extendFromOpenUnit U R).app M'), ← Category.assoc]
    exact (congrArg (· ≫ r.r) hn).trans r.retract

end Fixed

/-- An endomorphism of the identity fixes the image of a finite sum when it fixes those of the
summands. -/
theorem app_obj_biproduct_eq_id {D : Type*} [Category D] [HasZeroMorphisms D] {A : Type*}
    [Category A] [HasZeroMorphisms A] (H : D ⥤ A) [H.PreservesZeroMorphisms] {κ : Type*}
    (M : κ → D) [HasBiproduct M] [PreservesBiproduct M H] (p : 𝟭 A ⟶ 𝟭 A)
    (h : ∀ a, p.app (H.obj (M a)) = 𝟙 _) : p.app (H.obj (⨁ M)) = 𝟙 _ := by
  refine (cancel_epi (H.mapBiproduct M).inv).1 (biproduct.hom_ext' _ _ fun a => ?_)
  have e := p.naturality (biproduct.ι (fun a => H.obj (M a)) a ≫ (H.mapBiproduct M).inv)
  simp only [Functor.id_map, Category.assoc] at e
  exact e.trans (by rw [h a, Category.id_comp]; exact (congrArg (_ ≫ ·) (Category.comp_id _)).symm)

section Derived

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]

/-- An endomorphism of the identity that fixes the cohomology of the images of modules fixes that
of the image of a finite sum of shifts of them. -/
theorem app_homology_biproduct_eq_id (R : DerivedCategory A ⥤ DerivedCategory B) [R.Additive]
    [R.CommShift ℤ] (p : 𝟭 B ⟶ 𝟭 B) {κ : Type} [Finite κ] {N : κ → A} {j : κ → ℤ}
    {_ : HasBiproduct fun a => ((singleFunctor A 0).obj (N a))⟦j a⟧}
    (h : ∀ a q, p.app ((homologyFunctor B q).obj (R.obj ((singleFunctor A 0).obj (N a)))) = 𝟙 _)
    (q : ℤ) : p.app ((homologyFunctor B q).obj
      (R.obj (⨁ fun a => ((singleFunctor A 0).obj (N a))⟦j a⟧))) = 𝟙 _ := by
  refine app_obj_biproduct_eq_id (R ⋙ homologyFunctor B q) _ p fun a => ?_
  let e := (homologyFunctor B q).mapIso ((R.commShiftIso (j a)).app ((singleFunctor A 0).obj
    (N a))) ≪≫ ((homologyFunctor B 0).shiftIso (j a) q (q + j a) (by omega)).app _
  refine (cancel_mono e.hom).1 ?_
  exact (p.naturality e.hom).symm.trans ((congrArg (e.hom ≫ ·) (h a (q + j a))).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- A cohomology object fixed by an endomorphism of the identity is so for another construction of
the same functor. -/
theorem app_homology_eq_id_of_eq {A B : Type*} [Category* A] [Category* B] {a a' : Abelian A}
    {b b' : Abelian B} {dA : @HasDerivedCategory.{w₁} A _ a} {dA' : @HasDerivedCategory.{w₁} A _ a'}
    {dB : @HasDerivedCategory.{w₂} B _ b} {dB' : @HasDerivedCategory.{w₂} B _ b'}
    {R : @DerivedCategory B _ b dB ⥤ @DerivedCategory A _ a dA}
    {R' : @DerivedCategory B _ b' dB' ⥤ @DerivedCategory A _ a' dA'} {ε : 𝟭 A ⟶ 𝟭 A} {N : B}
    {q : ℤ} (h : ε.app ((@homologyFunctor A _ a dA q).obj
      (R.obj ((@singleFunctor B _ b dB 0).obj N))) = 𝟙 _)
    (ha : a = a') (hb : b = b') (hdA : HEq dA dA') (hdB : HEq dB dB') (hR : HEq R R') :
    ε.app ((@homologyFunctor A _ a' dA' q).obj
      (R'.obj ((@singleFunctor B _ b' dB' 0).obj N))) = 𝟙 _ := by
  subst ha hb
  obtain rfl := eq_of_heq hdA
  obtain rfl := eq_of_heq hdB
  obtain rfl := eq_of_heq hR
  exact h

/-- A functor takes a summand to degrees at least `n` when it takes the module there. -/
theorem isGE_obj_single_of_retract (R : DerivedCategory A ⥤ DerivedCategory B) {M M' : A}
    (r : Retract M M') (n : ℤ) [(R.obj ((singleFunctor A 0).obj M')).IsGE n] :
    (R.obj ((singleFunctor A 0).obj M)).IsGE n :=
  Triangulated.CompactThick.isGE_of_retract TStructure.t ((r.map (singleFunctor A 0)).map R) n

/-- Let `S` take the extension from a part of the cohomology of the image of a sum of shifted
modules to degrees at least `n`. If the images of some of them have cohomology on that part, `S`
takes the cohomology of the image of their sum to degrees at least `n`. -/
theorem isGE_obj_homology_partTarget {T : TopCat.{u}}
    {P : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
    [HasDerivedCategory (SheafOfModules.{u} P)]
    (R : DerivedCategory A ⥤ DerivedCategory (SheafOfModules.{u} P)) [R.Additive] [R.CommShift ℤ]
    (S : DerivedCategory (SheafOfModules.{u} P) ⥤ DerivedCategory C) {U : Opens T}
    (hU : IsClosed (U : Set T)) {κ ι : Type} [Fintype κ] [DecidableEq ι] (N : κ → A) (j : κ → ℤ)
    (over : κ → ι) (i : ι) {q n : ℤ}
    (h : ∀ (a : {a // over a = i}) q, (clopenProjection P hU).app ((homologyFunctor _ q).obj
      (R.obj ((singleFunctor A 0).obj (N a.1)))) = 𝟙 _)
    (h' : (S.obj ((singleFunctor _ 0).obj ((extendFromOpen U P).obj ((homologyFunctor _ q).obj
      (R.obj (⨁ fun a => ((singleFunctor A 0).obj (N a))⟦j a⟧)))))).IsGE n) :
    (S.obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
      (R.obj (partTarget j over N i))))).IsGE n :=
  isGE_obj_single_of_retract S (retractExtendFromOpenOfFixed hU
    (((partTargetRetract N j over i).map R).map (homologyFunctor _ q))
    (app_homology_biproduct_eq_id R (clopenProjection P hU) h q)) n

end Derived

section Scheme

variable {Z W : Scheme.{u}} {O : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  {P : Sheaf (Opens.grothendieckTopology W) RingCat.{u}}
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} O)] [HasDerivedCategory.{w₂} (SheafOfModules.{u} P)]
  (R : DerivedCategory
      (SheafOfModules.{u} (J := @Opens.grothendieckTopology _ (TopCat.str _)) O) ⥤
    DerivedCategory (SheafOfModules.{u} (J := @Opens.grothendieckTopology _ (TopCat.str _)) P))
  (F : DerivedCategory (SheafOfModules.{u} O) ⥤ DerivedCategory (SheafOfModules.{u} P))

/-- A functor that agrees with a shift of another one on the extensions from a part does so on
those from a smaller part. -/
theorem nonempty_obj_subpart_iso {U V : Z.Opens} (hU : IsClosed (U : Set Z))
    (hV : IsClosed (V : Set Z)) (h : V ≤ U) {r : ℤ}
    (π : Nonempty (extendFromOpen U O ⋙ singleFunctor _ 0 ⋙ R ≅
      extendFromOpen U O ⋙ singleFunctor _ 0 ⋙ F ⋙
        shiftFunctor (DerivedCategory (SheafOfModules.{u} P)) (-r)))
    (N : SheafOfModules.{u} O) :
    Nonempty (R.obj ((singleFunctor _ 0).obj ((extendFromOpen V O).obj N)) ≅
      (F.obj ((singleFunctor _ 0).obj ((extendFromOpen V O).obj N)))⟦-r⟧) := by
  obtain ⟨π⟩ := π
  let e := (singleFunctor (SheafOfModules.{u} O) 0).mapIso
    (isoExtendFromOpenOfFixed hU (clopenProjection_app_extendFromOpen hU hV h N))
  exact ⟨R.mapIso e ≪≫ π.app ((extendFromOpen V O).obj N) ≪≫
    (shiftFunctor _ (-r)).mapIso (F.mapIso e.symm)⟩

variable [R.Additive] [R.CommShift ℤ] [F.Additive] {κ : Type} [Finite κ] (δ : ℤ)
  (N : SheafOfModules.{u} O)

/-- A functor that agrees with the shift of another one by `-r a` on each of the extensions from
disjoint parts covering the space takes their sum with the shifts `r a - δ` to the shift by `-δ` of
the value of the other functor. -/
theorem nonempty_obj_subparts_iso {V : κ → Z.Opens} (hV : ∀ a, IsClosed (V a : Set Z)) {r : κ → ℤ}
    (hd : Pairwise fun a b => V a ⊓ V b = ⊥) (hc : ⨆ a, V a = ⊤)
    (E : ∀ a, Nonempty (R.obj ((singleFunctor _ 0).obj ((extendFromOpen (V a) O).obj N)) ≅
      (F.obj ((singleFunctor _ 0).obj ((extendFromOpen (V a) O).obj N)))⟦-r a⟧)) :
    Nonempty (R.obj (⨁ fun a => ((singleFunctor _ 0).obj
        ((extendFromOpen (V a) O).obj N))⟦r a - δ⟧) ≅
      (F.obj ((singleFunctor _ 0).obj N))⟦-δ⟧) := by
  let G := singleFunctor (SheafOfModules.{u} O) 0 ⋙ F ⋙ shiftFunctor _ (-δ)
  obtain ⟨e⟩ := nonempty_parts_biproduct_iso hV hd hc N
  exact ⟨R.mapBiproduct _ ≪≫ biproduct.mapIso (fun a => (R.commShiftIso (r a - δ)).app _ ≪≫
      (shiftFunctor _ (r a - δ)).mapIso (Classical.choice (E a)) ≪≫
      ((shiftFunctorAdd' _ (-r a) (r a - δ) (-δ) (by omega)).app _).symm) ≪≫
    (G.mapBiproduct _).symm ≪≫ G.mapIso e⟩

/-- The same for the parts with the indices `e a` of a family. -/
theorem nonempty_obj_indexed_subparts_iso {ι : Type} {V : ι → Z.Opens} {r : ι → ℤ} {e : κ → ι}
    (hV : ∀ a, IsClosed (V (e a) : Set Z)) (hd : Pairwise fun a b => V (e a) ⊓ V (e b) = ⊥)
    (hc : ⨆ a, V (e a) = ⊤)
    (E : ∀ a, Nonempty (R.obj ((singleFunctor _ 0).obj ((extendFromOpen (V (e a)) O).obj N)) ≅
      (F.obj ((singleFunctor _ 0).obj ((extendFromOpen (V (e a)) O).obj N)))⟦-r (e a)⟧)) :
    Nonempty (R.obj (⨁ fun a => ((singleFunctor _ 0).obj
        ((extendFromOpen (V (e a)) O).obj N))⟦r (e a) - δ⟧) ≅
      (F.obj ((singleFunctor _ 0).obj N))⟦-δ⟧) :=
  nonempty_obj_subparts_iso R F δ N hV hd hc E

/-- The statement above for extensions from parts with the indices `e a` of a family. -/
theorem isGE_obj_homology_indexed_partTarget {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {κ : Type} [Fintype κ]
    (S : DerivedCategory
      (SheafOfModules.{u} (J := @Opens.grothendieckTopology _ (TopCat.str _)) P) ⥤
        DerivedCategory C)
    {U : W.Opens} (hU : IsClosed (U : Set W)) {ι' ι : Type} [DecidableEq ι] {V : ι' → Z.Opens}
    {r : ι' → ℤ} {e : κ → ι'} {over : κ → ι} {i : ι} {q n : ℤ}
    (h : ∀ (a : {a // over a = i}) q, (clopenProjection P hU).app ((homologyFunctor _ q).obj
      (R.obj ((singleFunctor _ 0).obj ((extendFromOpen (V (e a.1)) O).obj N)))) = 𝟙 _)
    (h' : (S.obj ((singleFunctor _ 0).obj ((extendFromOpen U P).obj ((homologyFunctor _ q).obj
      (R.obj (⨁ fun a => ((singleFunctor _ 0).obj
        ((extendFromOpen (V (e a)) O).obj N))⟦r (e a) - δ⟧)))))).IsGE n) :
    (S.obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj (R.obj
      (partTarget (fun a => r (e a) - δ) over (fun a => (extendFromOpen (V (e a)) O).obj N)
        i))))).IsGE n :=
  isGE_obj_homology_partTarget (P := P) R S hU _ _ over i h h'

end Scheme

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]
  (g : X ⟶ Y) [Smooth g.left] (f : Y ⟶ Z) [Smooth f.left]
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf X))).IsLeftAdjoint]

/-- `RHom(D_{X→Y}, e_V N) ≅ g_*(e_V N)[-r]` for an open and closed `V` in the part of relative
dimension `r`. -/
theorem nonempty_kInjectiveDerived_subpart_iso {r : ℤ} {V : X.left.Opens}
    (hV : IsClosed (V : Set X.left)) (h : V ≤ relativeDimensionPart g r)
    (N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Nonempty ((kInjectiveDerived (transferBimodule g).sheafHom).obj ((singleFunctor _ 0).obj
        ((extendFromOpen V (differentialOperatorSheaf X)).obj N)) ≅
      ((directImage g).obj ((singleFunctor _ 0).obj
        ((extendFromOpen V (differentialOperatorSheaf X)).obj N)))⟦-r⟧) :=
  nonempty_obj_subpart_iso _ (directImage g) (isClosed_relativeDimensionPart g r) hV h
    (nonempty_kInjectiveDerived_part_iso g r) N

omit [IsAlgClosed k] [Smooth X.hom] in
/-- **The right adjoint of the inverse image takes a module on `g⁻¹W` to cohomology fixed by the
projection onto `W`.** -/
theorem clopenProjection_app_homology_eq_id {W : Y.left.Opens} (hW : IsClosed (W : Set Y.left))
    (hW' : IsClosed (g.left ⁻¹ᵁ W : Set X.left))
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hN : (clopenProjection (differentialOperatorSheaf X) hW').app N = 𝟙 N) (q : ℤ) :
    (clopenProjection (differentialOperatorSheaf Y) hW).app ((homologyFunctor _ q).obj
      ((kInjectiveDerived (transferBimodule g).sheafHom).obj ((singleFunctor _ 0).obj N))) =
        𝟙 _ :=
  have := (isStalkFlat_transferBimodule g).preservesFiniteLimits_sheafTensorOnSheaves
  have := (isStalkFlat_transferBimodule g).preservesFiniteColimits_sheafTensorOnSheaves
  app_homology_eq_id_of_eq
    (app_homology_rightAdjoint_eq_id (transferBimodule g).sheafTensorOnSheaves
      (fun M => sheafTensorOnSheaves_map_clopenProjection (transferBimodule g) hW hW' M)
      RelativeBimodule.derivedSheafTensorAdjunction hN q) rfl rfl HEq.rfl HEq.rfl HEq.rfl

variable (N : SheafOfModules.{u} (differentialOperatorSheaf X)) (δ δ' : ℤ)
  [Fintype (CompPartIndex g f)]

omit [Smooth f.left] in
/-- **The whole target of the parts of a composite goes to `g_* N[-δ']`.** -/
theorem nonempty_kInjectiveDerived_compParts_iso :
    Nonempty ((kInjectiveDerived (transferBimodule g).sheafHom).obj
        (⨁ fun p : CompPartIndex g f => ((singleFunctor _ 0).obj ((extendFromOpen (compPart g f p.1)
          (differentialOperatorSheaf X)).obj N))⟦p.1.1 - δ'⟧) ≅
      ((directImage g).obj ((singleFunctor _ 0).obj N))⟦-δ'⟧) :=
  nonempty_obj_indexed_subparts_iso _ (directImage g) δ' N
    (fun p : CompPartIndex g f => isClosed_compPart g f p.1) (pairwise_disjoint_compPart g f)
    (iSup_compPart g f) fun p =>
      nonempty_kInjectiveDerived_subpart_iso g (isClosed_compPart g f p.1) inf_le_left N

omit [Smooth f.left] in
/-- **The whole target of the parts of a composite goes to degrees at least `0`.** -/
theorem isGE_kInjectiveDerived_compParts
    [((directImage g).obj ((singleFunctor _ 0).obj N)).IsGE (-δ')] :
    ((kInjectiveDerived (transferBimodule g).sheafHom).obj (⨁ fun p : CompPartIndex g f =>
      ((singleFunctor _ 0).obj ((extendFromOpen (compPart g f p.1)
        (differentialOperatorSheaf X)).obj N))⟦p.1.1 - δ'⟧)).IsGE 0 := by
  obtain ⟨e⟩ := nonempty_kInjectiveDerived_compParts_iso g f N δ'
  have := TStructure.t.isGE_shift ((directImage g).obj ((singleFunctor _ 0).obj N))
    (-δ') (-δ') 0 (by omega)
  exact TStructure.t.isGE_of_iso e.symm _

omit [Smooth f.left] in
/-- The whole target of the parts of a composite goes to degrees at most `b + δ'`. -/
theorem isLE_kInjectiveDerived_compParts (b : ℤ)
    [((directImage g).obj ((singleFunctor _ 0).obj N)).IsLE b] :
    ((kInjectiveDerived (transferBimodule g).sheafHom).obj (⨁ fun p : CompPartIndex g f =>
      ((singleFunctor _ 0).obj ((extendFromOpen (compPart g f p.1)
        (differentialOperatorSheaf X)).obj N))⟦p.1.1 - δ'⟧)).IsLE (b + δ') := by
  obtain ⟨e⟩ := nonempty_kInjectiveDerived_compParts_iso g f N δ'
  have := TStructure.t.isLE_shift ((directImage g).obj ((singleFunctor _ 0).obj N))
    b (-δ') (b + δ') (by omega)
  exact TStructure.t.isLE_of_iso e.symm _

omit [Smooth f.left] in
/-- The cohomology of the whole target in degree `q` is that of `g_* N` in degree `q - δ'`. -/
theorem nonempty_homology_compParts_iso (q : ℤ) :
    Nonempty ((homologyFunctor _ q).obj
        ((kInjectiveDerived (transferBimodule g).sheafHom).obj (⨁ fun p : CompPartIndex g f =>
          ((singleFunctor _ 0).obj ((extendFromOpen (compPart g f p.1)
            (differentialOperatorSheaf X)).obj N))⟦p.1.1 - δ'⟧)) ≅
      (homologyFunctor _ (q - δ')).obj ((directImage g).obj ((singleFunctor _ 0).obj N))) := by
  obtain ⟨e⟩ := nonempty_kInjectiveDerived_compParts_iso g f N δ'
  exact ⟨(homologyFunctor _ q).mapIso e ≪≫
    ((homologyFunctor _ 0).shiftIso (-δ') q (q - δ') (by omega)).app _⟩

variable [HasDerivedCategory.{w₃} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).IsLeftAdjoint]

/-- **The cohomology of the parts over the part of relative dimension `s` of `f` goes to degrees
at least `s - δ`** when the direct image of that of the whole is in degrees at least `-δ`. -/
theorem isGE_kInjectiveDerived_homology_partTarget (s : PartIndex f) (q : ℤ)
    (hq : ((directImage f).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
      ((kInjectiveDerived (transferBimodule g).sheafHom).obj (⨁ fun p : CompPartIndex g f =>
        ((singleFunctor _ 0).obj ((extendFromOpen (compPart g f p.1)
          (differentialOperatorSheaf X)).obj N))⟦p.1.1 - δ'⟧))))).IsGE (-δ)) :
    ((kInjectiveDerived (transferBimodule f).sheafHom).obj ((singleFunctor _ 0).obj
      ((homologyFunctor _ q).obj ((kInjectiveDerived (transferBimodule g).sheafHom).obj
        (partTarget (fun p : CompPartIndex g f => p.1.1 - δ') (compPartOver g f)
          (fun p => (extendFromOpen (compPart g f p.1) (differentialOperatorSheaf X)).obj N)
          s))))).IsGE (s.1 - δ) := by
  have hW : IsClosed (g.left ⁻¹ᵁ relativeDimensionPart f s.1 : Set X.left) :=
    (isClosed_relativeDimensionPart f s.1).preimage g.left.continuous
  exact isGE_obj_homology_indexed_partTarget _ δ' N _ (isClosed_relativeDimensionPart f s.1)
    (fun p q => clopenProjection_app_homology_eq_id g (isClosed_relativeDimensionPart f s.1) hW
      (clopenProjection_app_extendFromOpen hW (isClosed_compPart g f p.1.1)
        ((congrArg (fun s => g.left ⁻¹ᵁ relativeDimensionPart f s.1) p.2) ▸ inf_le_right) N) q)
    (isGE_kInjectiveDerived_part f s.1 δ _)

end SatakePackage.LanglandsSatake

end
