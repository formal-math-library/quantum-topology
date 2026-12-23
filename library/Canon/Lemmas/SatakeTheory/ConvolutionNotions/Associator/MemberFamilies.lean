import Canon.Lemmas.SatakeTheory.ConvolutionNotions.Associator.AssociatedFamilies
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.Associator.WindowFamilies

/-!
# The products of a convolution pairing at the windows

A convolution pairing gives families of classes over the field.  They are families of the system of
smooth spaces, in the other spelling of the modules, and as such natural, universal and associated.
So for universal classes of the windows on the graphs the product of the monoidal category is, at
windows far apart, the product of the windows.

## Main definitions

* `LanglandsSatake.MemberFamily`

## Main results

* `LanglandsSatake.exists_productLifts_memberFunctor`

## Implementation notes

As in `LanglandsSatake.exists_isConvolutionPairing_closure`, what holds over the field is carried to
the system along one equation of the data of a window, over variable systems.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

open CategoryTheory.Abelian (Ext)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage Window

section Lifts

variable {𝒟 𝒟₁ 𝒟₂ : Type (u + 1)} [Category.{u} 𝒟] [Category.{u} 𝒟₁] [Category.{u} 𝒟₂]
  {𝒲 𝒞 𝒜 ℬ 𝒲' 𝒞' 𝒜' ℬ' : Type (u + 1)} {_ : Category.{u} 𝒲} {_ : Category.{u} 𝒞}
  {_ : Category.{u} 𝒜} {_ : Category.{u} ℬ} {_ : Abelian 𝒞} {_ : HasExt.{u} 𝒞}
  {_ : Category.{u} 𝒲'} {_ : Category.{u} 𝒞'} {_ : Category.{u} 𝒜'} {_ : Category.{u} ℬ'}
  {_ : Abelian 𝒞'} {_ : HasExt.{u} 𝒞'} {p : 𝒲 ⥤ 𝒞} {G : 𝒟 ⥤ 𝒲} {F : 𝒜 ⥤ ℬ ⥤ 𝒞} {A : 𝒟₁ ⥤ 𝒜}
  {B : 𝒟₂ ⥤ ℬ} {p' : 𝒲' ⥤ 𝒞'} {G' : 𝒟 ⥤ 𝒲'} {F' : 𝒜' ⥤ ℬ' ⥤ 𝒞'} {A' : 𝒟₁ ⥤ 𝒜'} {B' : 𝒟₂ ⥤ ℬ'}
  {S S₁ S₂ : Type (u + 1)} [Category.{u} S] [Category.{u} S₁] [Category.{u} S₂]
  {J : S ⥤ 𝒟} {J₁ : S₁ ⥤ 𝒟₁} {J₂ : S₂ ⥤ 𝒟₂} {L : S ⥤ 𝒲} {L₁ : S₁ ⥤ 𝒜} {L₂ : S₂ ⥤ ℬ}

/-- A family in another spelling of the modules is a family of the system. -/
theorem exists_systemFamily_heq (e : LiftData.mk p G F A B = LiftData.mk p' G' F' A' B')
    (hL : L = J ⋙ G) (h₁ : L₁ = J₁ ⋙ A) (h₂ : L₂ = J₂ ⋙ B) {X : S} {Y : S₁} {Z : S₂}
    {X' : 𝒟} {Y' : 𝒟₁} {Z' : 𝒟₂} (hX : J.obj X = X') (hY : J₁.obj Y = Y') (hZ : J₂.obj Z = Z')
    (x' : ∀ n, Ext.{u} (p'.obj (G'.obj X')) ((F'.obj (A'.obj Y')).obj (B'.obj Z')) n) :
    ∃ x : ∀ n, Ext.{u} (p.obj (L.obj X)) ((F.obj (L₁.obj Y)).obj (L₂.obj Z)) n, HEq x x' := by
  subst hL h₁ h₂ hX hY hZ
  cases e
  exact ⟨x', HEq.rfl⟩

/-- Families of the system are natural when they are so in another spelling of the modules. -/
theorem IsNaturalFor.of_heq (e : LiftData.mk p G F A B = LiftData.mk p' G' F' A' B')
    (hL : L = J ⋙ G) (h₁ : L₁ = J₁ ⋙ A) (h₂ : L₂ = J₂ ⋙ B) {X₀ X : S} {Y₀ Y : S₁} {Z₀ Z : S₂}
    {t : X₀ ⟶ X} {s : Y₀ ⟶ Y} {r : Z₀ ⟶ Z}
    {x₀ : ∀ n, Ext.{u} (p.obj (L.obj X₀)) ((F.obj (L₁.obj Y₀)).obj (L₂.obj Z₀)) n}
    {x : ∀ n, Ext.{u} (p.obj (L.obj X)) ((F.obj (L₁.obj Y)).obj (L₂.obj Z)) n}
    {X₀' X' : 𝒟} {Y₀' Y' : 𝒟₁} {Z₀' Z' : 𝒟₂} (hX₀ : J.obj X₀ = X₀') (hY₀ : J₁.obj Y₀ = Y₀')
    (hZ₀ : J₂.obj Z₀ = Z₀') (hX : J.obj X = X') (hY : J₁.obj Y = Y') (hZ : J₂.obj Z = Z')
    {t' : X₀' ⟶ X'} {s' : Y₀' ⟶ Y'} {r' : Z₀' ⟶ Z'} (ht : HEq (J.map t) t')
    (hs : HEq (J₁.map s) s') (hr : HEq (J₂.map r) r')
    {x₀' : ∀ n, Ext.{u} (p'.obj (G'.obj X₀')) ((F'.obj (A'.obj Y₀')).obj (B'.obj Z₀')) n}
    {x' : ∀ n, Ext.{u} (p'.obj (G'.obj X')) ((F'.obj (A'.obj Y')).obj (B'.obj Z')) n}
    (hx₀ : HEq x₀ x₀') (hx : HEq x x') (h : IsNaturalFor p' F' G' A' B' t' s' r' x₀' x') :
    IsNaturalFor p F L L₁ L₂ t s r x₀ x := by
  subst hL h₁ h₂ hX₀ hY₀ hZ₀ hX hY hZ ht hs hr
  cases e
  cases hx₀
  cases hx
  exact h

end Lifts

attribute [local instance] SheafOfModules.hasExt

section Windows

variable {k : Type u} [Field k] {𝒟 𝒟₁ 𝒟₂ : Type (u + 1)} [Category.{u} 𝒟] [Category.{u} 𝒟₁]
  [Category.{u} 𝒟₂] [CharZero k] {P Q : SmoothSpace k} {f : P ⟶ Q} {𝒜 ℬ : Type (u + 1)}
  {_ : Category.{u} 𝒜} {_ : Category.{u} ℬ} {S₀ S₁ S₂ : Type (u + 1)} [Category.{u} S₀]
  [Category.{u} S₁] [Category.{u} S₂] {J : S₀ ⥤ 𝒟} {J₁ : S₁ ⥤ 𝒟₁} {J₂ : S₂ ⥤ 𝒟₂}
  {L : S₀ ⥤ Q.Modules} {L₁ : S₁ ⥤ 𝒜} {L₂ : S₂ ⥤ ℬ}
  {G : 𝒟 ⥤ Q.Modules} {E : 𝒜 ⥤ ℬ ⥤ P.Modules} {A : 𝒟₁ ⥤ 𝒜} {B : 𝒟₂ ⥤ ℬ}
  {S T : Over (Spec (CommRingCat.of k))} {f' : S ⟶ T} {𝒜' ℬ' : Type (u + 1)}
  {_ : Category.{u} 𝒜'} {_ : Category.{u} ℬ'}
  {G' : 𝒟 ⥤ SheafOfModules.{u} (differentialOperatorSheaf T)}
  {E' : 𝒜' ⥤ ℬ' ⥤ SheafOfModules.{u} (differentialOperatorSheaf S)} {A' : 𝒟₁ ⥤ 𝒜'} {B' : 𝒟₂ ⥤ ℬ'}

set_option maxHeartbeats 400000 in
-- the two spellings of the modules are unified
/-- Families of the system are universal when they are so over the field. -/
theorem isUniversalFor_smoothCodimensionClasses {δ : ℕ} {X V : S₀} {Y : S₁} {Z : S₂}
    {x : ∀ n, Ext (((smoothPullbackSystem k).pull f).obj (L.obj X))
      ((E.obj (L₁.obj Y)).obj (L₂.obj Z)) n}
    (hJ : J.FullyFaithful)
    (e : WindowData.mk f.map G E A B = WindowData.mk f' G' E' A' B')
    (hL : L = J ⋙ G) (h₁ : L₁ = J₁ ⋙ A) (h₂ : L₂ = J₂ ⋙ B)
    {X' V' : 𝒟} {Y' : 𝒟₁} {Z' : 𝒟₂} (hX : J.obj X = X') (hV : J.obj V = V')
    (hY : J₁.obj Y = Y') (hZ : J₂.obj Z = Z') [Smooth S.hom] [Smooth T.hom]
    {x' : ∀ n, Ext ((modulePullback f').obj (G'.obj X')) ((E'.obj (A'.obj Y')).obj (B'.obj Z')) n}
    (hx : HEq x x')
    (h : Set.BijOn (fun g : V' ⟶ X' => gradedPre ((modulePullback f').map (G'.map g)) x') Set.univ
      (codimensionClasses f' δ (G'.obj V') ((E'.obj (A'.obj Y')).obj (B'.obj Z')) : Set _)) :
    IsUniversalFor ((smoothPullbackSystem k).pull f) L x V
      (smoothCodimensionClasses f δ (L.obj V) ((E.obj (L₁.obj Y)).obj (L₂.obj Z))) := by
  subst hL h₁ h₂ hX hV hY hZ
  cases e
  cases hx
  exact h.comp (Set.bijOn_univ.2 (hJ.homEquiv (X := V) (Y := X)).bijective)

end Windows

attribute [local instance] smooth_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}

/-- The families of the system at a window for the members of objects. -/
abbrev MemberFamily {A B D : ρ.SatakeCategory P} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hA : satakeLevel ρ P A ≤ c - b) (hB : satakeLevel ρ P B ≤ b - a)
    (hD : satakeLevel ρ P D ≤ c - a) : Type u :=
  WindowFamily (smoothExternalSystem k) (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
    (liftObj (fun _ _ hab => memberFunctor ρ P hab) (hab.trans hbc) hD)
    (liftObj (fun _ _ hab => memberFunctor ρ P hab) hbc hA)
    (liftObj (fun _ _ hab => memberFunctor ρ P hab) hab hB)

section Members

variable {A A' B B' D D' : ρ.SatakeCategory P} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
  (hA : satakeLevel ρ P A ≤ c - b) (hA' : satakeLevel ρ P A' ≤ c - b)
  (hB : satakeLevel ρ P B ≤ b - a) (hB' : satakeLevel ρ P B' ≤ b - a)
  (hD : satakeLevel ρ P D ≤ c - a) (hD' : satakeLevel ρ P D' ≤ c - a)

/-- A family of classes over the field is a family of the system. -/
theorem exists_memberFamily_heq (ψ : ∀ n, Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj D.obj c))) (liftPair ρ P A B a b c) n) :
    ∃ x : MemberFamily hab hbc hA hB hD, HEq x ψ :=
  exists_systemFamily_heq
      (L := moduleWindowLift ρ P a c) (L₁ := moduleWindowLift ρ P b c)
      (L₂ := moduleWindowLift ρ P a b) (p' := modulePullback (graphComp ρ a b c))
      (G' := graphLift ρ a c) (F' := LanglandsSatake.externalProduct (graphAmbient ρ b c)
          (graphAmbient ρ a b))
      (A' := graphLift ρ b c) (B' := graphLift ρ a b) (liftData_eq ρ a b c) rfl rfl rfl
      (X' := StableSystem.obj D.obj c) (Y' := StableSystem.obj A.obj c)
      (Z' := StableSystem.obj B.obj b) rfl rfl rfl ψ

variable {hab hbc hA hB hD hA' hB' hD'}

/-- The families of natural classes over the field are natural. -/
theorem isNaturalAt_memberFunctor {ψ : ∀ n, Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj D.obj c))) (liftPair ρ P A B a b c) n}
    {ψ' : ∀ n, Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj D'.obj c))) (liftPair ρ P A' B' a b c) n}
    {x : MemberFamily hab hbc hA hB hD} {x' : MemberFamily hab hbc hA' hB' hD'} (hx : HEq x ψ)
    (hx' : HEq x' ψ') {f : A ⟶ A'} {g : B ⟶ B'} {t : D ⟶ D'}
    {fs : StableSystem.obj A.obj c ⟶ StableSystem.obj A'.obj c}
    {gs : StableSystem.obj B.obj b ⟶ StableSystem.obj B'.obj b}
    {ts : StableSystem.obj D.obj c ⟶ StableSystem.obj D'.obj c}
    (hf : (liftMap (fun _ _ hab => memberFunctor ρ P hab) hbc hA hA' f).hom = fs)
    (hg : (liftMap (fun _ _ hab => memberFunctor ρ P hab) hab hB hB' g).hom = gs)
    (ht : (liftMap (fun _ _ hab => memberFunctor ρ P hab) (hab.trans hbc) hD hD' t).hom = ts)
    (h : IsNaturalFor (modulePullback (graphComp ρ a b c))
      (externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)) (graphLift ρ a c)
      (graphLift ρ b c) (graphLift ρ a b) ts fs gs ψ ψ') :
    IsNaturalAt (smoothExternalSystem k) (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
      (liftMap (fun _ _ hab => memberFunctor ρ P hab) (hab.trans hbc) hD hD' t)
      (liftMap (fun _ _ hab => memberFunctor ρ P hab) hbc hA hA' f)
      (liftMap (fun _ _ hab => memberFunctor ρ P hab) hab hB hB' g) x x' :=
  IsNaturalFor.of_heq
    (L := moduleWindowLift ρ P a c) (L₁ := moduleWindowLift ρ P b c)
    (L₂ := moduleWindowLift ρ P a b) (p' := modulePullback (graphComp ρ a b c))
    (G' := graphLift ρ a c) (F' := LanglandsSatake.externalProduct (graphAmbient ρ b c)
      (graphAmbient ρ a b))
    (A' := graphLift ρ b c) (B' := graphLift ρ a b) (liftData_eq ρ a b c) rfl rfl rfl
    (X₀' := StableSystem.obj D.obj c) (X' := StableSystem.obj D'.obj c)
    (Y₀' := StableSystem.obj A.obj c) (Y' := StableSystem.obj A'.obj c)
    (Z₀' := StableSystem.obj B.obj b) (Z' := StableSystem.obj B'.obj b) rfl rfl rfl rfl rfl rfl
    (heq_of_eq ht) (heq_of_eq hf) (heq_of_eq hg) hx hx' h

/-- The family of a universal class over the field is universal. -/
theorem isUniversalAt_memberFunctor {ψ : ∀ n, Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj D.obj c))) (liftPair ρ P A B a b c) n}
    {x : MemberFamily hab hbc hA hB hD} (hx : HEq x ψ) (Z : (windowModules ρ P a c).FullSubcategory)
    (h : Set.BijOn (fun f : Z.obj ⟶ StableSystem.obj D.obj c =>
      gradedPre ((modulePullback (graphComp ρ a b c)).map ((graphLift ρ a c).map f)) ψ) Set.univ
      (codimensionClasses (graphComp ρ a b c) (jetsDimension k H (2 * b))
        ((graphLift ρ a c).obj Z.obj) (liftPair ρ P A B a b c) : Set _)) :
    IsUniversalAt (smoothExternalSystem k) (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
      (codimensionKinds (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
        fun b => jetsDimension k H (2 * b)) x Z :=
  isUniversalFor_smoothCodimensionClasses
    (windowModules ρ P a c).fullyFaithfulι (windowData_eq ρ a b c) rfl rfl rfl
    (X' := StableSystem.obj D.obj c) (V' := Z.obj) (Y' := StableSystem.obj A.obj c)
    (Z' := StableSystem.obj B.obj b) rfl rfl rfl rfl hx h

end Members

/-- The families of associated classes over the field are associated. -/
theorem areAssociated_memberFunctor {A B D T T' Z Z' : ρ.SatakeCategory P} {a b c e : ℕ}
    {hab : a ≤ b} {hbc : b ≤ c} {hce : c ≤ e} {hA : satakeLevel ρ P A ≤ e - c}
    {hB : satakeLevel ρ P B ≤ c - b} {hD : satakeLevel ρ P D ≤ b - a}
    {hT : satakeLevel ρ P T ≤ e - b} {hT' : satakeLevel ρ P T' ≤ c - a}
    {hZ : satakeLevel ρ P Z ≤ e - a} {hZ' : satakeLevel ρ P Z' ≤ e - a}
    {ψ : ∀ n, Ext ((modulePullback (graphComp ρ b c e)).obj
      ((graphLift ρ b e).obj (StableSystem.obj T.obj e))) (liftPair ρ P A B b c e) n}
    {φ : ∀ n, Ext ((modulePullback (graphComp ρ a b e)).obj
      ((graphLift ρ a e).obj (StableSystem.obj Z.obj e))) (liftPair ρ P T D a b e) n}
    {ψ' : ∀ n, Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj T'.obj c))) (liftPair ρ P B D a b c) n}
    {φ' : ∀ n, Ext ((modulePullback (graphComp ρ a c e)).obj
      ((graphLift ρ a e).obj (StableSystem.obj Z'.obj e))) (liftPair ρ P A T' a c e) n}
    {x : MemberFamily hbc hce hA hB hT} {y : MemberFamily hab (hbc.trans hce) hT hD hZ}
    {x' : MemberFamily hab hbc hB hD hT'} {y' : MemberFamily (hab.trans hbc) hce hA hT' hZ'}
    (hx : HEq x ψ) (hy : HEq y φ) (hx' : HEq x' ψ') (hy' : HEq y' φ') {α : Z ⟶ Z'}
    {αs : StableSystem.obj Z.obj e ⟶ StableSystem.obj Z'.obj e}
    (hα : (liftMap (fun _ _ hab => memberFunctor ρ P hab) (hab.trans (hbc.trans hce)) hZ hZ'
      α).hom = αs)
    (h : IsAssociatedPairings externalProduct (fun U V => externalPairing U V) (graphComp ρ b c e)
      (graphComp ρ a b e) (graphComp ρ a b c) (graphComp ρ a c e) (graphComp_assoc ρ a b c e).symm
      ψ φ ψ' φ' ((graphLift ρ a e).map αs)) :
    AreAssociated (smoothAssociatorSystem k) (graphMult ρ b c e) (graphMult ρ a b e)
      (graphMult ρ a b c) (graphMult ρ a c e) (assocV_comp_graphMult a b c e) x y x' y'
      ((moduleWindowLift ρ P a e).map
        (liftMap (fun _ _ hab => memberFunctor ρ P hab) (hab.trans (hbc.trans hce)) hZ hZ' α)) :=
  areAssociated_of_isAssociatedPairings (assocV_comp_graphMult a b c e) hx hy hx' hy'
    (memberLiftMap_heq (M := SmoothSpace.Modules (k := k)) (O := graphSpace ρ)
      (L := moduleWindowLift ρ P) (lev := satakeLevel ρ P)
      (L' := fun {_ _} hab => memberFunctor ρ P hab) (h := hab.trans (hbc.trans hce))
      (A := ⟨Z, hZ⟩) (B := ⟨Z', hZ'⟩) (f := ObjectProperty.homMk α)
      (functorData_eq ρ a e) rfl (X := StableSystem.obj Z.obj e)
          (Y := StableSystem.obj Z'.obj e)
          (G' := graphLift ρ a e) (g := αs) rfl rfl (heq_of_eq hα)) h
    rfl rfl rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    (memberLift_heq (M := SmoothSpace.Modules (k := k)) (O := graphSpace ρ)
      (L := moduleWindowLift ρ P) (lev := satakeLevel ρ P)
      (L' := fun {_ _} hab => memberFunctor ρ P hab) (h := hce) (functorData_eq ρ c e) rfl
      (A := ⟨A, hA⟩) rfl)
    (memberLift_heq (M := SmoothSpace.Modules (k := k)) (O := graphSpace ρ)
      (L := moduleWindowLift ρ P) (lev := satakeLevel ρ P)
      (L' := fun {_ _} hab => memberFunctor ρ P hab) (h := hbc) (functorData_eq ρ b c) rfl
      (A := ⟨B, hB⟩) rfl)
    (memberLift_heq (M := SmoothSpace.Modules (k := k)) (O := graphSpace ρ)
      (L := moduleWindowLift ρ P) (lev := satakeLevel ρ P)
      (L' := fun {_ _} hab => memberFunctor ρ P hab) (h := hab) (functorData_eq ρ a b) rfl
      (A := ⟨D, hD⟩) rfl)
    (memberLift_heq (M := SmoothSpace.Modules (k := k)) (O := graphSpace ρ)
      (L := moduleWindowLift ρ P) (lev := satakeLevel ρ P)
      (L' := fun {_ _} hab => memberFunctor ρ P hab) (h := hbc.trans hce) (functorData_eq ρ b e) rfl
      (A := ⟨T, hT⟩) rfl)
    (memberLift_heq (M := SmoothSpace.Modules (k := k)) (O := graphSpace ρ)
      (L := moduleWindowLift ρ P) (lev := satakeLevel ρ P)
      (L' := fun {_ _} hab => memberFunctor ρ P hab) (h := hab.trans hbc) (functorData_eq ρ a c) rfl
      (A := ⟨T', hT'⟩) rfl)
    (memberLift_heq (M := SmoothSpace.Modules (k := k)) (O := graphSpace ρ)
      (L := moduleWindowLift ρ P) (lev := satakeLevel ρ P)
      (L' := fun {_ _} hab => memberFunctor ρ P hab) (h := hab.trans (hbc.trans hce))
      (functorData_eq ρ a e) rfl (A := ⟨Z, hZ⟩) rfl)
    (memberLift_heq (M := SmoothSpace.Modules (k := k)) (O := graphSpace ρ)
      (L := moduleWindowLift ρ P) (lev := satakeLevel ρ P)
      (L' := fun {_ _} hab => memberFunctor ρ P hab) (h := hab.trans (hbc.trans hce))
      (functorData_eq ρ a e) rfl (A := ⟨Z', hZ'⟩) rfl)

variable {hpent : (smoothAssociatorSystem k).IsPentagon}
  (U : (graphClassCategory ρ P (smoothAssociatorSystem k) hpent).pairing.Universal)
  {M : MonoidalCategory (ρ.SatakeCategory P)}
  {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}

/-- The product of a convolution structure is that of universal classes at windows far apart, by
maps with the classes of the structure. -/
theorem exists_productLifts_memberFunctor (h : IsConvolutionPairing ρ P ψ) :
    ∃ R : ProductLifts U.product (lev := satakeLevel ρ P)
      (fun _ _ hab => memberFunctor ρ P hab) M, ∀ A B, ∃ n, ∀ {a b c : ℕ} (hab : a ≤ b)
        (hbc : b ≤ c) (hA : satakeLevel ρ P A ≤ c - b) (hB : satakeLevel ρ P B ≤ b - a)
        (hT : satakeLevel ρ P (A ⊗ B) ≤ c - a), a + n ≤ b → b + n ≤ c →
          HEq (liftFamily U (R.hom A B hab hbc hA hB hT)) (ψ A B a b c) := by
  choose φ hφ using fun (A B : ρ.SatakeCategory P) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
      (hA : satakeLevel ρ P A ≤ c - b) (hB : satakeLevel ρ P B ≤ b - a)
      (hT : satakeLevel ρ P (A ⊗ B) ≤ c - a) =>
    exists_memberFamily_heq hab hbc hA hB hT (ψ A B a b c)
  refine (exists_productLifts_of_codimension U φ
    (fun a b c n z hz => even_of_mem_codimensionLocus_graphComp ρ a b c
      (even_jetsDimension_two_mul (k := k) (H := H) b) hz)
    (fun A B => ?_) (fun {A A' B B'} f g => ?_) fun A B D => ?_).imp
      fun R hR A B => (hR A B).imp fun n h a b c hab hbc hA hB hT h₁ h₂ =>
        (heq_of_eq (h hab hbc hA hB hT h₁ h₂)).trans (hφ A B hab hbc hA hB hT)
  · obtain ⟨n, hn⟩ := SatakePackage.LanglandsSatake.IsUniversalPairing.exists_bijOn h.2.1 A B
    exact ⟨n, fun {a b c} hab hbc hA hB hT h₁ h₂ Z => isUniversalAt_memberFunctor
      (hφ A B hab hbc hA hB hT) Z (hn a b c h₁ h₂ Z.obj Z.property.1 Z.property.2.1)⟩
  · obtain ⟨fs, hfs⟩ := StableSystem.Hom.mk_surjective f.hom
    obtain ⟨gs, hgs⟩ := StableSystem.Hom.mk_surjective g.hom
    obtain ⟨ts, hts⟩ := StableSystem.Hom.mk_surjective (f ⊗ₘ g).hom
    obtain ⟨n, hn⟩ :=
      SatakePackage.LanglandsSatake.IsNaturalPairing.exists_eq h.1 hfs hgs hts
    obtain ⟨nf, hnf⟩ := exists_satakeMember_map_eq ρ P f fs hfs
    obtain ⟨ng, hng⟩ := exists_satakeMember_map_eq ρ P g gs hgs
    obtain ⟨nt, hnt⟩ := exists_satakeMember_map_eq ρ P (f ⊗ₘ g) ts hts
    exact ⟨n + nf + ng + nt, fun {a b c} hab hbc hA hA' hB hB' hT hT' h₁ h₂ =>
      isNaturalAt_memberFunctor (hφ A B hab hbc hA hB hT) (hφ A' B' hab hbc hA' hB' hT')
        (hnf b c hbc (by omega) hA hA') (hng a b hab (by omega) hB hB')
        (hnt a c (hab.trans hbc) (by omega) hT hT') (hn a b c (by omega) (by omega))⟩
  · obtain ⟨αs, hαs⟩ := StableSystem.Hom.mk_surjective (α_ A B D).hom.hom
    obtain ⟨n, hn⟩ := h.2.2 A B D αs hαs
    obtain ⟨nα, hnα⟩ := exists_satakeMember_map_eq ρ P (α_ A B D).hom αs hαs
    exact ⟨n + nα, fun {a b c e} hab hbc hce hA hB hD hAB hBD hT hT' h₁ h₂ h₃ =>
      ⟨assocV_comp_graphMult a b c e, areAssociated_memberFunctor (hφ A B hbc hce hA hB hAB)
        (hφ (A ⊗ B) D hab (hbc.trans hce) hAB hD hT) (hφ B D hab hbc hB hD hBD)
        (hφ A (B ⊗ D) (hab.trans hbc) hce hA hBD hT')
        (hnα a e (hab.trans (hbc.trans hce)) (by omega) hT hT')
        (hn a b c e (by omega) (by omega) (by omega))⟩⟩

end SatakePackage.LanglandsSatake

end
