import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.CompositeInjective
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ImageUniversalInstance
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.WindowUniversalConverse
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Convolution.LiftedWindows

/-!
# Universal classes on the graphs

For a connected reductive group the lifts of the windows of the Satake category to the graphs of
loops have, along the compositions of graphs, universal families of classes graded by codimension:
the images of the products of two lifts are bounded below by the dimension of the jets of the middle
level, and so are those along two compositions.

The classes and bounds are known for the varieties which underlie the graphs, and pass to the graphs
as smooth spaces.  There the varieties are variables, and objects spelled in two ways are exchanged
one functor after the other, so that nothing is compared by unfolding.

## Main results

* `SatakeTheory.nonempty_homology_parts_map_id`, `SatakeTheory.nonempty_homology_parts_id_map`
* `SatakeTheory.nonempty_universal_graph`
-/

noncomputable section

universe u v'' u''

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake LanglandsSatake.PullbackSystem

set_option linter.unusedSectionVars false

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

section Transfer

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- Holonomic modules are quasi-coherent. -/
private theorem isQuasicoherentDModule_of_holonomic {X : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (h : IsHolonomicDModule M) : isQuasicoherentDModule X M :=
  h.isQuasicoherent

/-- Modules equal to holonomic modules are quasi-coherent. -/
private theorem isQuasicoherentDModule_of_heq {X X' : Over (Spec (CommRingCat.of k))} (hX : X' = X)
    [Smooth X.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {M' : SheafOfModules.{u} (differentialOperatorSheaf X')} (hM : HEq M' M)
    (h : IsHolonomicDModule M) : isQuasicoherentDModule X' M' := by
  subst hX
  cases hM
  exact isQuasicoherentDModule_of_holonomic h

section Maps

variable {P U : SmoothSpace k} {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
  (hP : P.toOver = X) (hU : U.toOver = Y) {μ : P ⟶ U} {f : X ⟶ Y} (hf : HEq μ.map f) {δ : ℕ}

include hP hU hf

/-- Evenness of the families along a map, from varieties to smooth spaces. -/
private theorem areEvenAlong_of_eq (h : ∀ n, ∀ z ∈ codimensionLocus f δ n, Even n) (M : U.Modules)
    (N : P.Modules) : AreEvenAlong μ δ M N := by
  subst hP hU
  cases hf
  exact fun _ hx => isEven_of_mem_codimensionClasses h hx

/-- The bounds of an image, from varieties to smooth spaces. -/
private theorem isBoundedImage_of_eq [∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T))]
    {K : P.Modules} {K₀ : SheafOfModules.{u} (differentialOperatorSheaf X)} (hK : HEq K K₀)
    (h : ((directImage f).obj ((singleFunctor _ 0).obj K₀)).IsGE (-(δ : ℤ)))
    (h' : ∃ b : ℤ, ((directImage f).obj ((singleFunctor _ 0).obj K₀)).IsLE b) :
    IsBoundedImage μ K δ := by
  subst hP hU
  cases hf
  cases hK
  exact ⟨h, h'⟩

end Maps

section Families

variable {S : Type u''} [Category.{v''} S] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom]

/-- Among the families graded by codimension is one universal for the modules of a functor. -/
private def HasUniversal (f : X ⟶ Y) (δ : ℕ)
    (F : S ⥤ SheafOfModules.{u} (differentialOperatorSheaf Y))
    (K : SheafOfModules.{u} (differentialOperatorSheaf X)) : Prop :=
  ∃ T : S, ∃ ψ ∈ codimensionClasses f δ (F.obj T) K, ∀ W : S, Set.BijOn
    (fun g : W ⟶ T => gradedPre ((modulePullback f).map (F.map g)) ψ) Set.univ
      (codimensionClasses f δ (F.obj W) K : Set _)

/-- Families universal for the modules of a functor are universal for all modules. -/
private def ExtendsUniversal (f : X ⟶ Y) (δ : ℕ)
    (F : S ⥤ SheafOfModules.{u} (differentialOperatorSheaf Y))
    (K : SheafOfModules.{u} (differentialOperatorSheaf X)) : Prop :=
  ∀ (T : S) (ψ), ψ ∈ codimensionClasses f δ (F.obj T) K → (∀ W : S, Set.BijOn
      (fun g : W ⟶ T => gradedPre ((modulePullback f).map (F.map g)) ψ) Set.univ
        (codimensionClasses f δ (F.obj W) K : Set _)) →
    ∀ W, Set.BijOn (fun g : W ⟶ F.obj T => gradedPre ((modulePullback f).map g) ψ) Set.univ
      (codimensionClasses f δ W K : Set _)

variable {X' Y' : Over (Spec (CommRingCat.of k))} [Smooth X'.hom] [Smooth Y'.hom] (hX : X' = X)
  (hY : Y' = Y) {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : HEq f' f)
  {F : S ⥤ SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {F' : S ⥤ SheafOfModules.{u} (differentialOperatorSheaf Y')} (hF : HEq F' F)
  {K : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {K' : SheafOfModules.{u} (differentialOperatorSheaf X')} (hK : HEq K' K) {δ : ℕ}

include hX hY hf hF hK

private theorem hasUniversal_of_heq (h : HasUniversal f δ F K) : HasUniversal f' δ F' K' := by
  subst hX hY
  cases hf
  cases hF
  cases hK
  exact h

private theorem extendsUniversal_of_heq (h : ExtendsUniversal f δ F K) :
    ExtendsUniversal f' δ F' K' := by
  subst hX hY
  cases hf
  cases hF
  cases hK
  exact h

end Families

/-- The external product of smooth spaces is that of the varieties. -/
private theorem ext_heq {P Q : SmoothSpace k} {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [Smooth Y.hom] (hP : P.toOver = X) (hQ : Q.toOver = Y) {A : P.Modules} {B : Q.Modules}
    {A₀ : SheafOfModules.{u} (differentialOperatorSheaf X)} (hA : HEq A A₀)
    {B₀ : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hB : HEq B B₀) :
    HEq ((((smoothExternalSystem k).ext P Q).obj A).obj B)
      (((externalProduct X Y).obj A₀).obj B₀) := by
  subst hP hQ
  cases hA
  cases hB
  exact HEq.rfl

section Windows

variable {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] {O : ℕ → ℕ → SmoothSpace k}
  {L : ∀ a b, S a b ⥤ (O a b).Modules}
  {μ : ∀ a b c, ((smoothExternalSystem k).tensor.obj (O b c)).obj (O a b) ⟶ O a c} {d : ℕ → ℕ}
  {a b c : ℕ} {A : S b c} {B : S a b}

/-- A universal family of windows, from the modules on their spaces. -/
private theorem exists_isUniversalFamily
    (h : HasUniversal (μ a b c).map (d b) (L a c)
      ((((smoothExternalSystem k).ext (O b c) (O a b)).obj ((L b c).obj A)).obj
        ((L a b).obj B))) :
    ∃ T ψ, IsUniversalFamily (Φ := smoothPullbackSystem k) (E := smoothExternalSystem k) (O := O) L
      μ (codimensionKinds O L μ d) A B T ψ :=
  Exists.elim h fun T h => Exists.elim h fun ψ h => ⟨T, ψ, h⟩

/-- Universal families of windows are universal for all modules, from the modules on their
spaces. -/
private theorem isUniversalAlong_of_isUniversalFamily
    (h : ExtendsUniversal (μ a b c).map (d b) (L a c)
      ((((smoothExternalSystem k).ext (O b c) (O a b)).obj ((L b c).obj A)).obj
        ((L a b).obj B))) {T : S a c} {ψ}
    (hψ : IsUniversalFamily (Φ := smoothPullbackSystem k) (E := smoothExternalSystem k) (O := O) L μ
      (codimensionKinds O L μ d) A B T ψ) : IsUniversalAlong (μ a b c) (d b) ψ :=
  ⟨hψ.1, h T ψ hψ.1 hψ.2⟩

end Windows

attribute [local instance] smooth_prod

variable [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T))]

section Parts

/-- Isomorphisms of objects with a second spelling. -/
private theorem nonempty_iso_of_eq {C : Type*} [Category* C] {A A' B B' : C}
    (h : Nonempty (A ≅ B)) (hA : A' = A) (hB : B' = B) : Nonempty (A' ≅ B') := by
  subst hA hB
  exact h

variable [∀ T : Over (Spec (CommRingCat.of k)),
    (DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf T))).IsLeftAdjoint]
  {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]

/-- The cohomology on the parts along `g × 1`, from smooth spaces to varieties. -/
private theorem nonempty_homology_parts_map_id_of_eq {P U Q : SmoothSpace k} (hP : P.toOver = X)
    (hU : U.toOver = Y) (hQ : Q.toOver = Z) (μ : P ⟶ U) (g : X ⟶ Y) (hg : HEq μ.map g)
    (hX : smoothSeparated k X) (hY : smoothSeparated k Y) (hZ : smoothSeparated k Z)
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)} (hN : isQuasicoherentDModule X N)
    {C : SheafOfModules.{u} (differentialOperatorSheaf Z)} (hC : isQuasicoherentDModule Z C)
    (r j : ℤ) :
    Nonempty ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule (prod.map g (𝟙 Z))).sheafHom).obj
          ((singleFunctor _ 0).obj (((externalProduct X Z).obj ((extendFromOpen
            (relativeDimensionPart g r) (differentialOperatorSheaf X)).obj N)).obj C))) ≅
      ((externalProduct Y Z).obj ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule g).sheafHom).obj ((singleFunctor _ 0).obj
          ((extendFromOpen (relativeDimensionPart g r)
            (differentialOperatorSheaf X)).obj N))))).obj C) := by
  subst hP hU hQ
  cases hg
  have : QuasiCompact P.toOver.hom := hX.2.2
  have : IsSeparated P.toOver.hom := hX.2.1
  have : IsSeparated U.toOver.hom := hY.2.1
  have : IsSeparated Q.toOver.hom := hZ.2.1
  have h := nonempty_homology_parts_tmap_left μ hN hC r j
  exact nonempty_iso_of_eq h (congr rfl (congr rfl (congr rfl rfl)))
    (congr (congrArg (fun G => Functor.obj G) (congr rfl (congr rfl (congr rfl (congr rfl rfl)))))
      rfl)

/-- The cohomology on the parts along `1 × g`, from smooth spaces to varieties. -/
private theorem nonempty_homology_parts_id_map_of_eq {P U Q : SmoothSpace k} (hP : P.toOver = X)
    (hU : U.toOver = Y) (hQ : Q.toOver = Z) (μ : P ⟶ U) (g : X ⟶ Y) (hg : HEq μ.map g)
    (hX : smoothSeparated k X) (hY : smoothSeparated k Y) (hZ : smoothSeparated k Z)
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)} (hN : isQuasicoherentDModule X N)
    {A : SheafOfModules.{u} (differentialOperatorSheaf Z)} (hA : isQuasicoherentDModule Z A)
    (r j : ℤ) :
    Nonempty ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule (prod.map (𝟙 Z) g)).sheafHom).obj
          ((singleFunctor _ 0).obj (((externalProduct Z X).obj A).obj ((extendFromOpen
            (relativeDimensionPart g r) (differentialOperatorSheaf X)).obj N)))) ≅
      ((externalProduct Z Y).obj A).obj ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule g).sheafHom).obj ((singleFunctor _ 0).obj
          ((extendFromOpen (relativeDimensionPart g r)
            (differentialOperatorSheaf X)).obj N))))) := by
  subst hP hU hQ
  cases hg
  have : QuasiCompact P.toOver.hom := hX.2.2
  have : IsSeparated P.toOver.hom := hX.2.1
  have : IsSeparated U.toOver.hom := hY.2.1
  have : IsSeparated Q.toOver.hom := hZ.2.1
  have h := nonempty_homology_parts_tmap_right μ hN hA r j
  exact nonempty_iso_of_eq h (congr rfl (congr rfl (congr rfl rfl)))
    (congr rfl (congr rfl (congr rfl (congr rfl rfl))))

variable (hX : smoothSeparated k X) (hY : smoothSeparated k Y) (hZ : smoothSeparated k Z)
  (g : X ⟶ Y) [hg : Smooth g.left]
  {N : SheafOfModules.{u} (differentialOperatorSheaf X)} (hN : isQuasicoherentDModule X N)
  {C : SheafOfModules.{u} (differentialOperatorSheaf Z)} (hC : isQuasicoherentDModule Z C)
  (r j : ℤ)

include hX hY hZ hN hC

/-- **The cohomology on the parts along `g × 1`** is carried by the product with a fixed factor. -/
theorem nonempty_homology_parts_map_id :
    Nonempty ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule (prod.map g (𝟙 Z))).sheafHom).obj
          ((singleFunctor _ 0).obj (((externalProduct X Z).obj ((extendFromOpen
            (relativeDimensionPart g r) (differentialOperatorSheaf X)).obj N)).obj C))) ≅
      ((externalProduct Y Z).obj ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule g).sheafHom).obj ((singleFunctor _ 0).obj
          ((extendFromOpen (relativeDimensionPart g r)
            (differentialOperatorSheaf X)).obj N))))).obj C) :=
  nonempty_homology_parts_map_id_of_eq (X := X) (Y := Y) (Z := Z) (P := ⟨X, inferInstance⟩)
    (U := ⟨Y, inferInstance⟩) (Q := ⟨Z, inferInstance⟩) rfl rfl rfl ⟨g, hg⟩ g HEq.rfl hX hY hZ hN
    hC r j

/-- **The cohomology on the parts along `1 × g`** is carried by the product with a fixed factor. -/
theorem nonempty_homology_parts_id_map :
    Nonempty ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule (prod.map (𝟙 Z) g)).sheafHom).obj
          ((singleFunctor _ 0).obj (((externalProduct Z X).obj C).obj ((extendFromOpen
            (relativeDimensionPart g r) (differentialOperatorSheaf X)).obj N)))) ≅
      ((externalProduct Z Y).obj C).obj ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule g).sheafHom).obj ((singleFunctor _ 0).obj
          ((extendFromOpen (relativeDimensionPart g r)
            (differentialOperatorSheaf X)).obj N))))) :=
  nonempty_homology_parts_id_map_of_eq (X := X) (Y := Y) (Z := Z) (P := ⟨X, inferInstance⟩)
    (U := ⟨Y, inferInstance⟩) (Q := ⟨Z, inferInstance⟩) rfl rfl rfl ⟨g, hg⟩ g HEq.rfl hX hY hZ hN
    hC r j

end Parts

/-- Bounds of an object with a second spelling. -/
private theorem isGE_of_eq {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {A A' : DerivedCategory C} {n n' : ℤ} (h : A.IsGE n) (hA : A' = A) (hn : n' = n := by rfl) :
    A'.IsGE n' := by
  subst hA hn
  exact h

/-- The bounds along a composite, from varieties to smooth spaces. -/
private theorem isBoundedComposite_of_eq {P U D : SmoothSpace k}
    {X Y Z : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] (hP : P.toOver = X) (hU : U.toOver = Y)
    (hD : D.toOver = Z) (g : P ⟶ U) {g₀ : X ⟶ Y} (hg : HEq g.map g₀) (f : U ⟶ D) {f₀ : Y ⟶ Z}
    (hf : HEq f.map f₀) {K : P.Modules} {K₀ : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hK : HEq K K₀) {δ : ℕ}
    (h : ∀ q, ((directImage f₀).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
      ((directImage g₀).obj ((singleFunctor _ 0).obj K₀))))).IsGE (-(δ : ℤ))) :
    IsBoundedComposite g f K δ := by
  subst hP hU hD
  cases hg
  cases hf
  cases hK
  exact fun q => isGE_of_eq (h q) (congr rfl (congr rfl (congr rfl (congr rfl (congr rfl rfl)))))

variable {P Q R U D : SmoothSpace k} {X Y Z V W : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] [Smooth V.hom] [Smooth W.hom]
  (hP : P.toOver = X) (hQ : Q.toOver = Y) (hR : R.toOver = Z) (hU : U.toOver = V)
  (hD : D.toOver = W)
  {A : P.Modules} {B : Q.Modules} {C : R.Modules}
  {A₀ : SheafOfModules.{u} (differentialOperatorSheaf X)} (hA : HEq A A₀)
  {B₀ : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hB : HEq B B₀)
  {C₀ : SheafOfModules.{u} (differentialOperatorSheaf Z)} (hC : HEq C C₀) {δ : ℕ}

include hP hQ hR hU hD hA hB hC

/-- The bounds along `(μ × 1) ≫ f` for a product of three modules, from varieties to smooth
spaces. -/
private theorem isBoundedComposite_left_of_eq
    (μ : ((smoothExternalSystem k).tensor.obj P).obj Q ⟶ U) {μ₀ : X ⨯ Y ⟶ V} (hμ : HEq μ.map μ₀)
    (f : ((smoothExternalSystem k).tensor.obj U).obj R ⟶ D) {f₀ : V ⨯ Z ⟶ W} (hf : HEq f.map f₀)
    (h : ∀ q, ((directImage f₀).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
      ((directImage (prod.map μ₀ (𝟙 Z))).obj ((singleFunctor _ 0).obj
        (((externalProduct (X ⨯ Y) Z).obj (((externalProduct X Y).obj A₀).obj B₀)).obj
          C₀)))))).IsGE (-(δ : ℤ))) :
    IsBoundedComposite ((smoothExternalSystem k).tmap μ (𝟙 R)) f
      ((((smoothExternalSystem k).ext _ R).obj
        ((((smoothExternalSystem k).ext P Q).obj A).obj B)).obj C) δ := by
  subst hP hQ hR hU hD
  cases hμ
  cases hf
  cases hA
  cases hB
  cases hC
  exact isBoundedComposite_of_eq (X := (P.toOver ⨯ Q.toOver) ⨯ R.toOver) (Y := U.toOver ⨯ R.toOver)
    (Z := D.toOver) rfl rfl rfl _ (g₀ := prod.map μ.map (𝟙 R.toOver))
    (heq_of_eq (smoothExternalSystem_tmap_map μ (𝟙 R))) f (f₀ := f.map) HEq.rfl
    (ext_heq (P := ((smoothExternalSystem k).tensor.obj P).obj Q) (Q := R)
      (X := P.toOver ⨯ Q.toOver) (Y := R.toOver) rfl rfl
      (ext_heq (P := P) (Q := Q) (X := P.toOver) (Y := Q.toOver) rfl rfl HEq.rfl HEq.rfl)
      HEq.rfl) fun q => isGE_of_eq (h q)
        (congr rfl (congr rfl (congr rfl (congr rfl (congr rfl rfl)))))

/-- The bounds along `(1 × μ) ≫ f` for a product of three modules, from varieties to smooth
spaces. -/
private theorem isBoundedComposite_right_of_eq
    (μ : ((smoothExternalSystem k).tensor.obj Q).obj R ⟶ U) {μ₀ : Y ⨯ Z ⟶ V} (hμ : HEq μ.map μ₀)
    (f : ((smoothExternalSystem k).tensor.obj P).obj U ⟶ D) {f₀ : X ⨯ V ⟶ W} (hf : HEq f.map f₀)
    (h : ∀ q, ((directImage f₀).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
      ((directImage (prod.map (𝟙 X) μ₀)).obj ((singleFunctor _ 0).obj
        (((externalProduct X (Y ⨯ Z)).obj A₀).obj
          (((externalProduct Y Z).obj B₀).obj C₀))))))).IsGE (-(δ : ℤ))) :
    IsBoundedComposite ((smoothExternalSystem k).tmap (𝟙 P) μ) f
      ((((smoothExternalSystem k).ext P _).obj A).obj
        ((((smoothExternalSystem k).ext Q R).obj B).obj C)) δ := by
  subst hP hQ hR hU hD
  cases hμ
  cases hf
  cases hA
  cases hB
  cases hC
  exact isBoundedComposite_of_eq (X := P.toOver ⨯ (Q.toOver ⨯ R.toOver)) (Y := P.toOver ⨯ U.toOver)
    (Z := D.toOver) rfl rfl rfl _ (g₀ := prod.map (𝟙 P.toOver) μ.map)
    (heq_of_eq (smoothExternalSystem_tmap_map (𝟙 P) μ)) f (f₀ := f.map) HEq.rfl
    (ext_heq (P := P) (Q := ((smoothExternalSystem k).tensor.obj Q).obj R) (X := P.toOver)
      (Y := Q.toOver ⨯ R.toOver) rfl rfl HEq.rfl
      (ext_heq (P := Q) (Q := R) (X := Q.toOver) (Y := R.toOver) rfl rfl HEq.rfl HEq.rfl)) fun q =>
        isGE_of_eq (h q) (congr rfl (congr rfl (congr rfl (congr rfl (congr rfl rfl)))))

/-- The bounds along `(1 × μ) ≫ (ν × 1) ≫ f` for a product of two pairs of modules, from varieties
to smooth spaces. -/
private theorem isBoundedComposite_pairs_of_eq {P' U' : SmoothSpace k}
    {X' V' : Over (Spec (CommRingCat.of k))} [Smooth X'.hom] [Smooth V'.hom]
    (hP' : P'.toOver = X') (hU' : U'.toOver = V') {A' : P'.Modules}
    {A₀' : SheafOfModules.{u} (differentialOperatorSheaf X')} (hA' : HEq A' A₀')
    (μ : ((smoothExternalSystem k).tensor.obj Q).obj R ⟶ U) {μ₀ : Y ⨯ Z ⟶ V} (hμ : HEq μ.map μ₀)
    (ν : ((smoothExternalSystem k).tensor.obj P').obj P ⟶ U') {ν₀ : X' ⨯ X ⟶ V'}
    (hν : HEq ν.map ν₀)
    (f : ((smoothExternalSystem k).tensor.obj U').obj U ⟶ D) {f₀ : V' ⨯ V ⟶ W}
    (hf : HEq f.map f₀)
    (h : ∀ q, ((directImage (prod.map ν₀ (𝟙 V) ≫ f₀)).obj ((singleFunctor _ 0).obj
      ((homologyFunctor _ q).obj ((directImage (prod.map (𝟙 (X' ⨯ X)) μ₀)).obj
        ((singleFunctor _ 0).obj
          (((externalProduct (X' ⨯ X) (Y ⨯ Z)).obj (((externalProduct X' X).obj A₀').obj A₀)).obj
            (((externalProduct Y Z).obj B₀).obj C₀))))))).IsGE (-(δ : ℤ))) :
    IsBoundedComposite ((smoothExternalSystem k).tmap
        (𝟙 (((smoothExternalSystem k).tensor.obj P').obj P)) μ)
      ((smoothExternalSystem k).tmap ν (𝟙 U) ≫ f)
      ((((smoothExternalSystem k).ext _ _).obj
        ((((smoothExternalSystem k).ext P' P).obj A').obj A)).obj
        ((((smoothExternalSystem k).ext Q R).obj B).obj C)) δ := by
  subst hP hQ hR hU hD hP' hU'
  cases hμ
  cases hν
  cases hf
  cases hA
  cases hB
  cases hC
  cases hA'
  exact isBoundedComposite_of_eq (X := (P'.toOver ⨯ P.toOver) ⨯ (Q.toOver ⨯ R.toOver))
    (Y := (P'.toOver ⨯ P.toOver) ⨯ U.toOver) (Z := D.toOver) rfl rfl rfl _
    (g₀ := prod.map (𝟙 (P'.toOver ⨯ P.toOver)) μ.map)
    (heq_of_eq (smoothExternalSystem_tmap_map (𝟙 (((smoothExternalSystem k).tensor.obj P').obj P))
      μ)) _ (f₀ := prod.map ν.map (𝟙 U.toOver) ≫ f.map)
    (heq_of_eq (congrArg (· ≫ f.map) (smoothExternalSystem_tmap_map ν (𝟙 U))))
    (ext_heq (P := ((smoothExternalSystem k).tensor.obj P').obj P)
      (Q := ((smoothExternalSystem k).tensor.obj Q).obj R) (X := P'.toOver ⨯ P.toOver)
      (Y := Q.toOver ⨯ R.toOver) rfl rfl
      (ext_heq (P := P') (Q := P) (X := P'.toOver) (Y := P.toOver) rfl rfl HEq.rfl HEq.rfl)
      (ext_heq (P := Q) (Q := R) (X := Q.toOver) (Y := R.toOver) rfl rfl HEq.rfl HEq.rfl)) fun q =>
        isGE_of_eq (h q) (congr rfl (congr rfl (congr rfl (congr rfl (congr rfl rfl)))))

end Transfer

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod smooth_prod smooth_graphComp

section Graphs

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- The compositions of graphs are associative along the associativity of products. -/
private theorem graphMult_assocV (a b c e : ℕ) :
    (smoothAssociatorSystem k).assocV (graphSpace ρ c e) (graphSpace ρ b c) (graphSpace ρ a b) ≫
        (smoothExternalSystem k).tmap (𝟙 (graphSpace ρ c e)) (graphMult ρ a b c) ≫
          graphMult ρ a c e =
      (smoothExternalSystem k).tmap (graphMult ρ b c e) (𝟙 (graphSpace ρ a b)) ≫
        graphMult ρ a b e :=
  SmoothSpace.hom_ext <| by
    refine (congrArg₂ (fun u v => u ≫ v ≫ graphComp ρ a c e)
      (smoothAssociatorSystem_assocV _ _ _)
      (smoothExternalSystem_tmap_map (𝟙 _) (graphMult ρ a b c))).trans ?_
    refine (graphComp_assoc ρ a b c e).symm.trans ?_
    exact congrArg (fun v => v ≫ graphComp ρ a b e)
      (smoothExternalSystem_tmap_map (graphMult ρ b c e) (𝟙 (graphSpace ρ a b))).symm

/-- The codimensions of two middle levels along the composition of three graphs are even. -/
private theorem even_of_mem_codimensionLocus_threefold (a b c e : ℕ) {n : ℕ}
    {z : ((graphAmbient ρ c e ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b).left}
    (hz : z ∈ codimensionLocus (prod.map (graphComp ρ b c e) (𝟙 (graphAmbient ρ a b)) ≫
      graphComp ρ a b e) (jetsDimension k H (2 * c) + jetsDimension k H (2 * b)) n) : Even n := by
  rw [codimensionLocus_eq_relativeDimensionPart] at hz
  have h := even_partIndex_graphComp_map_id_comp ρ a b c e c b
    ⟨_, (TopologicalSpace.Opens.ne_bot_iff_nonempty _).2 ⟨z, hz⟩⟩
  simp only [add_sub_cancel_left, Int.even_coe_nat] at h
  exact h

/-- The classes of three windows are even. -/
private theorem areEvenAlong_threefoldMult (a b c e : ℕ) (Z : (graphSpace ρ a e).Modules)
    (N : (((smoothExternalSystem k).tensor.obj (((smoothExternalSystem k).tensor.obj
      (graphSpace ρ c e)).obj (graphSpace ρ b c))).obj (graphSpace ρ a b)).Modules) :
    AreEvenAlong ((smoothExternalSystem k).tmap (graphMult ρ b c e) (𝟙 (graphSpace ρ a b)) ≫
      graphMult ρ a b e) (jetsDimension k H (2 * c) + jetsDimension k H (2 * b)) Z N :=
  areEvenAlong_of_eq (X := (graphAmbient ρ c e ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b)
    (Y := graphAmbient ρ a e) rfl rfl
    (f := prod.map (graphComp ρ b c e) (𝟙 (graphAmbient ρ a b)) ≫ graphComp ρ a b e)
    (heq_of_eq (congrArg (· ≫ graphComp ρ a b e)
      (smoothExternalSystem_tmap_map (graphMult ρ b c e) (𝟙 (graphSpace ρ a b)))))
    (fun _ _ hz => even_of_mem_codimensionLocus_threefold ρ a b c e hz) Z N

/-- The classes of two windows are even. -/
private theorem areEvenAlong_graphMult (a b c : ℕ) (Z : (graphSpace ρ a c).Modules)
    (N : (((smoothExternalSystem k).tensor.obj (graphSpace ρ b c)).obj
      (graphSpace ρ a b)).Modules) :
    AreEvenAlong (graphMult ρ a b c) (jetsDimension k H (2 * b)) Z N :=
  areEvenAlong_of_eq (X := graphAmbient ρ b c ⨯ graphAmbient ρ a b) (Y := graphAmbient ρ a c) rfl
    rfl (μ := graphMult ρ a b c) (f := graphComp ρ a b c) HEq.rfl
    (fun n z hz => even_of_mem_codimensionLocus_graphComp ρ a b c (n := n)
      (even_jetsDimension_two_mul (k := k) (H := H) b) (x := z) hz) Z N

variable [IsAlgClosed k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}

/-- The lift of a window as a module on the underlying variety. -/
private theorem moduleWindowLift_heq {a b : ℕ} (Y : (windowModules ρ P a b).FullSubcategory) :
    HEq ((moduleWindowLift ρ P a b).obj Y) ((graphLift ρ a b).obj Y.obj) :=
  HEq.rfl

/-- The lift of a window is quasi-coherent. -/
private theorem isQuasicoherentDModule_moduleWindowLift (a b : ℕ)
    (Y : (windowModules ρ P a b).FullSubcategory) :
    isQuasicoherentDModule (graphSpace ρ a b).toOver ((moduleWindowLift ρ P a b).obj Y) :=
  isQuasicoherentDModule_of_heq (X := graphAmbient ρ a b) rfl (moduleWindowLift_heq ρ Y)
    (isHolonomicDModule_graphLift ρ Y.property.1.1)

end Graphs

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {ρ : MatrixRealisation k H}
  {P : HopfAlgebra.BorelTorus k H Λ} (hG : HopfAlgebra.IsReductive k H)
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [∀ Z : Over (Spec (CommRingCat.of k)),
    (DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Z))).IsLeftAdjoint]
  {a b c e : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e)
  (A : (windowModules ρ P c e).FullSubcategory) (B : (windowModules ρ P b c).FullSubcategory)
  (C : (windowModules ρ P a b).FullSubcategory)

include hG hab hbc hce

/-- The bound along the second composition, the first one taken on the left. -/
private theorem isGE_left (q : ℤ) :
    ((directImage (graphComp ρ a b e)).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
      ((directImage (prod.map (graphComp ρ b c e) (𝟙 (graphAmbient ρ a b)))).obj
        ((singleFunctor _ 0).obj
          (((externalProduct (graphAmbient ρ c e ⨯ graphAmbient ρ b c) (graphAmbient ρ a b)).obj
            (((externalProduct (graphAmbient ρ c e) (graphAmbient ρ b c)).obj
              ((graphLift ρ c e).obj A.obj)).obj ((graphLift ρ b c).obj B.obj))).obj
                ((graphLift ρ a b).obj C.obj))))))).IsGE (-(jetsDimension k H (2 * b) : ℤ)) :=
  isGE_of_eq (isGE_directImage_homology_windows_left hG hab hbc hce A.property B.property C.property
    (nonempty_homology_parts_map_id (smoothSeparated_prod (smoothSeparated_graphAmbient ρ c e)
      (smoothSeparated_graphAmbient ρ b c)) (smoothSeparated_graphAmbient ρ b e)
      (smoothSeparated_graphAmbient ρ a b) (graphComp ρ b c e)
      (isQuasicoherentDModule_of_holonomic
        (isHolonomicDModule_liftProduct ρ A.property.1.1 B.property.1.1))
      (isQuasicoherentDModule_of_holonomic
        (isHolonomicDModule_graphLift ρ C.property.1.1))) q)
    (congr rfl (congr rfl (congr rfl (congr rfl (congr rfl rfl)))))

/-- The bound for three windows, the first composition taken on the left. -/
private theorem isBoundedComposite_graphMult_left :
    IsBoundedComposite ((smoothExternalSystem k).tmap (graphMult ρ b c e) (𝟙 (graphSpace ρ a b)))
      (graphMult ρ a b e) ((((smoothExternalSystem k).ext _ (graphSpace ρ a b)).obj
        ((((smoothExternalSystem k).ext (graphSpace ρ c e) (graphSpace ρ b c)).obj
          ((moduleWindowLift ρ P c e).obj A)).obj ((moduleWindowLift ρ P b c).obj B))).obj
            ((moduleWindowLift ρ P a b).obj C)) (jetsDimension k H (2 * b)) :=
  isBoundedComposite_left_of_eq (X := graphAmbient ρ c e) (Y := graphAmbient ρ b c)
    (Z := graphAmbient ρ a b) (V := graphAmbient ρ b e) (W := graphAmbient ρ a e) rfl rfl rfl rfl
    rfl (moduleWindowLift_heq ρ A) (moduleWindowLift_heq ρ B) (moduleWindowLift_heq ρ C)
    (graphMult ρ b c e) (μ₀ := graphComp ρ b c e) HEq.rfl (graphMult ρ a b e)
    (f₀ := graphComp ρ a b e) HEq.rfl fun q => isGE_of_eq (isGE_left hG hab hbc hce A B C q)
      (congr rfl (congr rfl (congr rfl (congr rfl (congr rfl rfl)))))

/-- The bound along the second composition, the first one taken on the right. -/
private theorem isGE_right (q : ℤ) :
    ((directImage (graphComp ρ a c e)).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
      ((directImage (prod.map (𝟙 (graphAmbient ρ c e)) (graphComp ρ a b c))).obj
        ((singleFunctor _ 0).obj
          (((externalProduct (graphAmbient ρ c e) (graphAmbient ρ b c ⨯ graphAmbient ρ a b)).obj
            ((graphLift ρ c e).obj A.obj)).obj
              (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
                ((graphLift ρ b c).obj B.obj)).obj ((graphLift ρ a b).obj C.obj)))))))).IsGE
      (-(jetsDimension k H (2 * c) : ℤ)) :=
  isGE_of_eq (isGE_directImage_homology_windows_right hG hab hbc hce A.property B.property
    C.property (nonempty_homology_parts_id_map
      (smoothSeparated_prod (smoothSeparated_graphAmbient ρ b c)
        (smoothSeparated_graphAmbient ρ a b)) (smoothSeparated_graphAmbient ρ a c)
      (smoothSeparated_graphAmbient ρ c e) (graphComp ρ a b c)
      (isQuasicoherentDModule_of_holonomic
        (isHolonomicDModule_liftProduct ρ B.property.1.1 C.property.1.1))
      (isQuasicoherentDModule_of_holonomic
        (isHolonomicDModule_graphLift ρ A.property.1.1))) q)
    (congr rfl (congr rfl (congr rfl (congr rfl (congr rfl rfl)))))

/-- The bound for three windows, the first composition taken on the right. -/
private theorem isBoundedComposite_graphMult_right :
    IsBoundedComposite ((smoothExternalSystem k).tmap (𝟙 (graphSpace ρ c e)) (graphMult ρ a b c))
      (graphMult ρ a c e) ((((smoothExternalSystem k).ext (graphSpace ρ c e)
        (((smoothExternalSystem k).tensor.obj (graphSpace ρ b c)).obj (graphSpace ρ a b))).obj
        ((moduleWindowLift ρ P c e).obj A)).obj
          ((((smoothExternalSystem k).ext (graphSpace ρ b c) (graphSpace ρ a b)).obj
            ((moduleWindowLift ρ P b c).obj B)).obj ((moduleWindowLift ρ P a b).obj C)))
      (jetsDimension k H (2 * c)) :=
  isBoundedComposite_right_of_eq (P := graphSpace ρ c e) (Q := graphSpace ρ b c)
    (R := graphSpace ρ a b) (U := graphSpace ρ a c) (D := graphSpace ρ a e)
    (A := (moduleWindowLift ρ P c e).obj A) (B := (moduleWindowLift ρ P b c).obj B)
    (C := (moduleWindowLift ρ P a b).obj C) (X := graphAmbient ρ c e) (Y := graphAmbient ρ b c)
    (Z := graphAmbient ρ a b) (V := graphAmbient ρ a c) (W := graphAmbient ρ a e) rfl rfl rfl rfl
    rfl (moduleWindowLift_heq ρ A) (moduleWindowLift_heq ρ B) (moduleWindowLift_heq ρ C)
    (graphMult ρ a b c) (μ₀ := graphComp ρ a b c) HEq.rfl (graphMult ρ a c e)
    (f₀ := graphComp ρ a c e) HEq.rfl fun q => isGE_of_eq (isGE_right hG hab hbc hce A B C q)
      (congr rfl (congr rfl (congr rfl (congr rfl (congr rfl rfl)))))

/-- The bound along the composite for two pairs of windows. -/
private theorem isGE_pairs {e' : ℕ} (hee : e ≤ e') (A' : (windowModules ρ P e e').FullSubcategory)
    (q : ℤ) :
    ((directImage (prod.map (graphComp ρ c e e') (𝟙 (graphAmbient ρ a c)) ≫
      graphComp ρ a c e')).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
        ((directImage (prod.map (𝟙 (graphAmbient ρ e e' ⨯ graphAmbient ρ c e))
          (graphComp ρ a b c))).obj ((singleFunctor _ 0).obj
            (((externalProduct (graphAmbient ρ e e' ⨯ graphAmbient ρ c e)
              (graphAmbient ρ b c ⨯ graphAmbient ρ a b)).obj
              (((externalProduct (graphAmbient ρ e e') (graphAmbient ρ c e)).obj
                ((graphLift ρ e e').obj A'.obj)).obj ((graphLift ρ c e).obj A.obj))).obj
              (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
                ((graphLift ρ b c).obj B.obj)).obj ((graphLift ρ a b).obj C.obj)))))))).IsGE
      (-((jetsDimension k H (2 * e) + jetsDimension k H (2 * c) : ℕ) : ℤ)) := by
  have hA' := A'.property.1.1
  have hA := A.property.1.1
  have hBC := isQuasicoherentDModule_of_holonomic
    (isHolonomicDModule_liftProduct ρ (a := a) B.property.1.1 C.property.1.1)
  have hAA := isQuasicoherentDModule_of_holonomic
    (isHolonomicDModule_liftProduct ρ (a := c) hA' hA)
  exact isGE_of_eq (isGE_directImage_composite_homology_windows hG hab hbc hce hee A'.property
    A.property B.property C.property
    (nonempty_homology_parts_id_map (smoothSeparated_prod (smoothSeparated_graphAmbient ρ b c)
      (smoothSeparated_graphAmbient ρ a b)) (smoothSeparated_graphAmbient ρ a c)
      (smoothSeparated_prod (smoothSeparated_graphAmbient ρ e e')
        (smoothSeparated_graphAmbient ρ c e)) (graphComp ρ a b c) hBC hAA)
    (fun T hT => nonempty_homology_parts_map_id
      (smoothSeparated_prod (smoothSeparated_graphAmbient ρ e e')
        (smoothSeparated_graphAmbient ρ c e)) (smoothSeparated_graphAmbient ρ c e')
      (smoothSeparated_graphAmbient ρ a c) (graphComp ρ c e e') hAA
      (isQuasicoherentDModule_of_holonomic (isHolonomicDModule_graphLift ρ hT.1.1))) q)
    (congr rfl (congr rfl (congr rfl (congr rfl (congr rfl rfl)))))
    (by rw [Nat.cast_add, neg_add])

/-- The bound for two pairs of windows. -/
private theorem isBoundedComposite_graphMult_pairs {e' : ℕ} (hee : e ≤ e')
    (A' : (windowModules ρ P e e').FullSubcategory) :
    IsBoundedComposite ((smoothExternalSystem k).tmap
        (𝟙 (((smoothExternalSystem k).tensor.obj (graphSpace ρ e e')).obj (graphSpace ρ c e)))
        (graphMult ρ a b c))
      ((smoothExternalSystem k).tmap (graphMult ρ c e e') (𝟙 (graphSpace ρ a c)) ≫
        graphMult ρ a c e')
      ((((smoothExternalSystem k).ext
        (((smoothExternalSystem k).tensor.obj (graphSpace ρ e e')).obj (graphSpace ρ c e))
        (((smoothExternalSystem k).tensor.obj (graphSpace ρ b c)).obj (graphSpace ρ a b))).obj
        ((((smoothExternalSystem k).ext (graphSpace ρ e e') (graphSpace ρ c e)).obj
          ((moduleWindowLift ρ P e e').obj A')).obj ((moduleWindowLift ρ P c e).obj A))).obj
        ((((smoothExternalSystem k).ext (graphSpace ρ b c) (graphSpace ρ a b)).obj
          ((moduleWindowLift ρ P b c).obj B)).obj ((moduleWindowLift ρ P a b).obj C)))
      (jetsDimension k H (2 * e) + jetsDimension k H (2 * c)) :=
  isBoundedComposite_pairs_of_eq (X' := graphAmbient ρ e e') (X := graphAmbient ρ c e)
    (Y := graphAmbient ρ b c) (Z := graphAmbient ρ a b) (V := graphAmbient ρ a c)
    (V' := graphAmbient ρ c e') (W := graphAmbient ρ a e') rfl rfl rfl rfl rfl
    (moduleWindowLift_heq ρ A) (moduleWindowLift_heq ρ B) (moduleWindowLift_heq ρ C) rfl rfl
    (moduleWindowLift_heq ρ A') (graphMult ρ a b c) (μ₀ := graphComp ρ a b c) HEq.rfl
    (graphMult ρ c e e') (ν₀ := graphComp ρ c e e') HEq.rfl (graphMult ρ a c e')
    (f₀ := graphComp ρ a c e') HEq.rfl fun q =>
      isGE_of_eq (isGE_pairs hG hab hbc hce A B C hee A' q)
        (congr rfl (congr rfl (congr rfl (congr rfl (congr rfl rfl)))))

attribute [local instance 10000] hasExt_graphPairs

omit hab hbc hce
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [∀ Z : Over (Spec (CommRingCat.of k)),
    (DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Z))).IsLeftAdjoint] in
include hG in
/-- **The pairing of the windows on the graphs of loops has universal classes.** -/
theorem nonempty_universal_graph (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H Λ)
    (hpent : (smoothAssociatorSystem k).IsPentagon) :
    Nonempty (graphClassCategory ρ P (smoothAssociatorSystem k) hpent).pairing.Universal := by
  let _ := fun T : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf T))
  refine nonempty_universal_of_bounds (O := graphSpace ρ) (L := moduleWindowLift ρ P)
    (μ := graphMult ρ) (d := fun b => jetsDimension k H (2 * b)) hpent
    (fun a b => smoothSeparated_graphAmbient ρ a b) (isQuasicoherentDModule_moduleWindowLift ρ)
    (fun a b hab Y => isZero_moduleWindowLift_of_not_le ρ P hab Y)
    (fun {a b c} _ _ _ _ _ => areEvenAlong_graphMult ρ a b c _ _)
    (fun {a b c e} _ _ _ _ _ _ _ => areEvenAlong_threefoldMult ρ a b c e _ _) (graphMult_assocV ρ)
    ?_ ?_ ?_ (fun hab hbc hce A B C => isBoundedComposite_graphMult_left hG hab hbc hce A B C)
    (fun hab hbc hce A B C => isBoundedComposite_graphMult_right hG hab hbc hce A B C)
    (fun hab hbc hce hee A B C D => isBoundedComposite_graphMult_pairs hG hab hbc hce B C D hee A)
  · intro a b c hab hbc A B
    exact exists_isUniversalFamily (O := graphSpace ρ) (L := moduleWindowLift ρ P)
      (μ := graphMult ρ) (d := fun b => jetsDimension k H (2 * b))
      (hasUniversal_of_heq (X := graphAmbient ρ b c ⨯ graphAmbient ρ a b) (Y := graphAmbient ρ a c)
        rfl rfl (f := graphComp ρ a b c) HEq.rfl (F := moduleWindowLift ρ P a c) HEq.rfl
        (ext_heq (P := graphSpace ρ b c) (Q := graphSpace ρ a b) (X := graphAmbient ρ b c)
          (Y := graphAmbient ρ a b) rfl rfl HEq.rfl HEq.rfl)
        (exists_universal_windowKinds hG hab hbc A B))
  · intro a b c hab hbc A B T ψ h
    exact isUniversalAlong_of_isUniversalFamily (O := graphSpace ρ) (L := moduleWindowLift ρ P)
      (μ := graphMult ρ) (d := fun b => jetsDimension k H (2 * b))
      (extendsUniversal_of_heq (X := graphAmbient ρ b c ⨯ graphAmbient ρ a b)
        (Y := graphAmbient ρ a c) rfl rfl (f := graphComp ρ a b c) HEq.rfl
        (F := moduleWindowLift ρ P a c) HEq.rfl
        (ext_heq (P := graphSpace ρ b c) (Q := graphSpace ρ a b) (X := graphAmbient ρ b c)
          (Y := graphAmbient ρ a b) rfl rfl HEq.rfl HEq.rfl)
        fun T ψ h₁ h₂ W => bijOn_gradedPre_codimensionClasses_of_windows hG hab hbc A B T h₁ h₂ W) h
  · intro a b c hab hbc A B
    exact isBoundedImage_of_eq
      (P := ((smoothExternalSystem k).tensor.obj (graphSpace ρ b c)).obj (graphSpace ρ a b))
      (U := graphSpace ρ a c) (X := graphAmbient ρ b c ⨯ graphAmbient ρ a b)
      (Y := graphAmbient ρ a c) rfl rfl (μ := graphMult ρ a b c) (f := graphComp ρ a b c) HEq.rfl
      (ext_heq (P := graphSpace ρ b c) (Q := graphSpace ρ a b) (X := graphAmbient ρ b c)
        (Y := graphAmbient ρ a b) rfl rfl (A := (moduleWindowLift ρ P b c).obj A)
        (A₀ := (moduleWindowLift ρ P b c).obj A) HEq.rfl (B := (moduleWindowLift ρ P a b).obj B)
        (B₀ := (moduleWindowLift ρ P a b).obj B) HEq.rfl)
      (isGE_directImage_graphComp_windows hG hab hbc A.property B.property)
      (exists_isLE_directImage_liftProduct A.property.1.1 B.property.1.1)

end SatakePackage.SatakeTheory

end
