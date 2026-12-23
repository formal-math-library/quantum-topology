import Canon.Lemmas.LanglandsSatake.Fibre.MovedRestriction
import Canon.Lemmas.LanglandsSatake.Fibre.PairingWindows
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjectionLift
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PartClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LocalisationPullback
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LocalisationUnit
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PushforwardParts

/-!
# The class of the fibre through which a family restricts is the cut

A class followed by a cut is the cut followed by a class between the targets of the cuts, as
localisation is exact.  So when following by the class of the fibre of the source is a cut, a
family of classes by codimension restricts through the cut of the module followed by an
endomorphism of the module of the fibre, which is invertible on classes of the functions.

## Main results

* `LanglandsSatake.exists_comp_cut_eq`: cuts commute with classes up to classes of their targets.
* `LanglandsSatake.exists_inverse_on_classes`: an endomorphism bijective on classes of finite
  dimension is inverted on them by an endomorphism.
* `LanglandsSatake.exists_fibreClass_of_factor`: the class of the fibre as a given one followed by
  an endomorphism.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory CategoryTheory.Abelian LanglandsStatement

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasFiniteBiproducts.of_hasFiniteProducts

variable {k : Type u} [Field k] [CharZero k]

/-- **A class followed by a cut is the cut followed by a class of the targets.** -/
theorem exists_comp_cut_eq {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf X))] (s : Γ(X.left, ⊤))
    {K K' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    [Mono ((localisationUnit s).app K)] {q : ℕ} (x : Ext K K' q) :
    ∃ y : Ext ((cutTarget s).obj K) ((cutTarget s).obj K') q,
      x.comp (cut s K') rfl = (cut s K).comp y (add_comm 1 q) := by
  have hη := ExtExternal.mapExactFunctor_naturality (localisationUnit s) x
  rw [mapExactFunctor_id_of_enoughInjectives] at hη
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₂ (shortExact_cutSequence (K := K) s)
    ((cutTarget s).obj K') ((x.mapExactFunctor (localisation s)).comp
      (Ext.mk₀ ((cutProjection s).app K')) (add_zero q)) (by
    change (Ext.mk₀ ((localisationUnit s).app K)).comp _ (zero_add q) = 0
    rw [← Ext.comp_assoc _ _ _ (zero_add q) (add_zero q) (by omega), ← hη,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, localisationUnit_comp_cutQuotient,
      Ext.mk₀_zero, Ext.comp_zero])
  refine ⟨((-1 : ℤ) ^ q) • y, ?_⟩
  rw [ExtExternal.comp_zsmul, cut_eq, cut_eq, Ext.comp_assoc_of_second_deg_zero]
  refine Eq.trans ?_ (congrArg (fun t => ((-1 : ℤ) ^ q) • (localCut s K).comp t (add_comm 1 q))
    hy.symm)
  rw [← Ext.comp_assoc _ _ _ (add_comm 1 q) (add_zero q) (by omega),
    localCut_comp_mapExactFunctor, ExtExternal.zsmul_comp, ← mul_smul, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_smul, Ext.comp_assoc_of_third_deg_zero]

/-- **An endomorphism bijective on classes of finite dimension** is inverted on them by another. -/
theorem exists_inverse_on_classes {R : Type*} [Field R] {C : Type*} [Category C] [Abelian C]
    [Linear R C] [HasExt.{u} C] {O N : C} [FiniteDimensional R (∀ n, Ext O N n)] (φ : N ⟶ N)
    (hφ : Function.Bijective fun z : ∀ n, Ext O N n => gradedPost z φ) :
    ∃ χ : N ⟶ N, ∀ z : ∀ n, Ext O N n, gradedPost (gradedPost z φ) χ = z := by
  let P : (N ⟶ N) →ₗ[R] (∀ n, Ext O N n) →ₗ[R] ∀ n, Ext O N n :=
    { toFun := gradedPostLinear R O
      map_add' := fun a b => LinearMap.ext fun z => funext fun n => by
        simp [gradedPostLinear, gradedPost, Ext.mk₀_add]
      map_smul' := fun r a => LinearMap.ext fun z => funext fun n => by
        simp [gradedPostLinear, gradedPost, Ext.mk₀_smul] }
  let V : Submodule R ((∀ n, Ext O N n) →ₗ[R] ∀ n, Ext O N n) := LinearMap.range P
  let m : V →ₗ[R] V :=
    ((LinearMap.lcomp R (∀ n, Ext O N n) (gradedPostLinear R O φ)).domRestrict
      V).codRestrict _ fun T => by
        obtain ⟨χ, hχ⟩ := T.2
        exact ⟨φ ≫ χ, LinearMap.ext fun z => (gradedPost_gradedPost z φ χ).symm.trans
          (LinearMap.congr_fun hχ _)⟩
  have hm : Function.Injective m := fun T T' h => Subtype.ext (LinearMap.ext fun z => by
    obtain ⟨w, rfl⟩ := hφ.2 z
    exact LinearMap.congr_fun (congrArg Subtype.val h) w)
  have : FiniteDimensional R V := inferInstance
  have hs : Function.Surjective m := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq (K := R) (V := V) (S := m.range) ?_
    exact LinearMap.finrank_range_of_inj hm
  obtain ⟨⟨T, χ, rfl⟩, hT⟩ := hs
    ⟨LinearMap.id, 𝟙 N, LinearMap.ext fun z => gradedPost_id z⟩
  exact ⟨χ, fun z => LinearMap.congr_fun (congrArg Subtype.val hT) z⟩

section Formal

variable {A : Type*} [Category A] [Abelian A] [HasExt.{u} A] {B : Type*} [Category B] [Abelian B]
  [HasExt.{u} B] {A' : Type*} [Category A'] [Abelian A'] [HasExt.{u} A'] {B' : Type*} [Category B']
  [Abelian B'] [HasExt.{u} B'] (i : A ⥤ B) [i.Additive] [PreservesFiniteLimits i]
  [PreservesFiniteColimits i] (j : A' ⥤ B') [j.Additive] [PreservesFiniteLimits j]
  [PreservesFiniteColimits j] (F : B ⥤ B') [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] (G : A ⥤ A') (τ : i ⋙ F ⟶ G ⋙ j)

omit [Abelian A] [HasExt.{u} A] [i.Additive] [PreservesFiniteLimits i]
  [PreservesFiniteColimits i] in
/-- A natural map carries an endomorphism of the fibre past the class. -/
theorem comp_mapExactFunctor_pre {L : B} {N : A} {K : A'} {d n m : ℕ} (c : Ext L (i.obj N) d)
    (φ : N ⟶ N) (ψ : Ext (G.obj N) K n) {h : d + n = m} :
    ((c.mapExactFunctor F).comp (Ext.mk₀ (τ.app N)) (add_zero d)).comp
        (((Ext.mk₀ (G.map φ)).comp ψ (zero_add n)).mapExactFunctor j) h =
      (((c.comp (Ext.mk₀ (i.map φ)) (add_zero d)).mapExactFunctor F).comp
        (Ext.mk₀ (τ.app N)) (add_zero d)).comp (ψ.mapExactFunctor j) h := by
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀_assoc]
  exact congrArg (fun t => (c.mapExactFunctor F).comp ((Ext.mk₀ t).comp (ψ.mapExactFunctor j)
    (zero_add n)) h) (τ.naturality φ).symm

/-- Following the class by an endomorphism follows the reading by it. -/
theorem comp_eq_gysinClass_post {O L : B} {O₀ N : A} {n d : ℕ} (γ : Ext O (i.obj O₀) d)
    (x : Ext O L n) (c : Ext L (i.obj N) d) (φ : N ⟶ N) (y : Ext O₀ N n)
    (h : gysinClass i γ (show d + n = d + n from rfl) y = x.comp c (add_comm n d)) :
    x.comp (c.comp (Ext.mk₀ (i.map φ)) (add_zero d)) (add_comm n d) =
      gysinClass i γ (show d + n = d + n from rfl) (y.comp (Ext.mk₀ φ) (add_zero n)) := by
  rw [← Ext.comp_assoc_of_third_deg_zero, ← h, gysinClass, gysinClass,
    Ext.comp_assoc_of_third_deg_zero, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]

/-- A class fixed by an endomorphism of the target followed by one that commutes with it is fixed
by that of the new target. -/
theorem comp_eq_of_commutes {P Q : A} {n d m : ℕ} {O : A} {x : Ext O P n} {p : P ⟶ P} {q : Q ⟶ Q}
    (hx : x.comp (Ext.mk₀ p) (add_zero n) = x) (e : Ext P Q d)
    (he : (Ext.mk₀ p).comp e (zero_add d) = e.comp (Ext.mk₀ q) (add_zero d)) {h : n + d = m} :
    x.comp e h = (x.comp e h).comp (Ext.mk₀ q) (add_zero m) := by
  rw [Ext.comp_assoc_of_third_deg_zero, ← he, ← Ext.comp_assoc_of_second_deg_zero, hx]

/-- A map after which a surjection is bijective is bijective. -/
theorem bijective_of_comp_surjective {α β γ : Type*} (r : α → β) (r' : α → γ) (f : β → γ)
    (h : ∀ x, r' x = f (r x)) (hr : Function.Surjective r) (hr' : Function.Bijective r') :
    Function.Bijective f := by
  refine ⟨fun z z' e => ?_, fun z => ?_⟩
  · obtain ⟨x, rfl⟩ := hr z
    obtain ⟨x', rfl⟩ := hr z'
    rw [hr'.1 ((h x).trans (e.trans (h x').symm))]
  · obtain ⟨x, rfl⟩ := hr'.2 z
    exact ⟨r x, (h x).symm⟩

/-- A class that factors through an exact image factors through that of an isomorphic target. -/
theorem comp_cut_factor {L C N : B} {M : B'} {P Q : B'} {n : ℕ} (c : Ext L C 1) (g : C ⟶ N)
    [IsIso g] (h : F.obj N ⟶ M) [IsIso h] (p : F.obj C ⟶ P) (r : M ⟶ P)
    (hr : r = inv h ≫ F.map (inv g) ≫ p) (y : Ext P Q n) {R : B'} (b : Q ⟶ R)
    {m : ℕ} {hm : 1 + n = m} (z : Ext (F.obj L) Q m)
    (hz : z = ((c.mapExactFunctor F).comp (Ext.mk₀ p) (add_zero 1)).comp y hm) :
    z.comp (Ext.mk₀ b) (add_zero m) =
      (((c.comp (Ext.mk₀ g) (add_zero 1)).mapExactFunctor F).comp (Ext.mk₀ h) (add_zero 1)).comp
        (((Ext.mk₀ r).comp y (zero_add n)).comp (Ext.mk₀ b) (add_zero n)) hm := by
  subst hr hz
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_second_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, IsIso.hom_inv_id_assoc,
    ← F.map_comp_assoc, IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

omit [Abelian A] [HasExt.{u} A] [i.Additive] [PreservesFiniteLimits i]
  [PreservesFiniteColimits i] in
/-- An equation between composites holds in every name of their degree. -/
theorem comp_cast {P Q Q' R : B'} {n l m m' : ℕ} (h : m = m') {a a' : ℕ} {x : Ext P Q n}
    {y : Ext Q R a} {z : Ext P Q' l} {w : Ext Q' R a'} (h₁ : n + a = m) (h₂ : l + a' = m)
    (h₁' : n + a = m') (h₂' : l + a' = m') (e : x.comp y h₁ = z.comp w h₂) :
    x.comp y h₁' = z.comp w h₂' := by
  subst h
  exact e

end Formal

omit [CharZero k] in
/-- A family fixed by the projection to a part stays so after following by a class. -/
theorem comp_eq_comp_clopenProjection {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    {W : X.left.Opens} {hW : IsClosed (W : Set X.left)}
    {O K K' : SheafOfModules.{u} (differentialOperatorSheaf X)} {n d m : ℕ} {x : Ext O K n}
    (hx : x.comp (Ext.mk₀ ((clopenProjection (differentialOperatorSheaf X) hW).app K))
      (add_zero n) = x) (e : Ext K K' d) {h : n + d = m} :
    x.comp e h = (x.comp e h).comp
      (Ext.mk₀ ((clopenProjection (differentialOperatorSheaf X) hW).app K')) (add_zero m) :=
  comp_eq_of_commutes hx e (mk₀_clopenProjection_comp hW e)

omit [CharZero k] in
/-- A family projected to the preimages of the parts of the codimensions is one by codimension. -/
theorem comp_clopenProjection_mem_codimensionClasses
    {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) (δ : ℕ)
    {W : ℕ → X.left.Opens} (hcl : ∀ n, IsClosed (W n : Set X.left))
    (hW : ∀ n, W n = codimensionLocus f δ n)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {K : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (Φ : ∀ n, Ext ((modulePullback f).obj M) K n) :
    (fun n => (Φ n).comp (Ext.mk₀ ((clopenProjection _ (hcl n)).app K)) (add_zero n)) ∈
      codimensionClasses f δ M K := by
  refine (mem_codimensionClasses_iff_post (f := f) (δ := δ) (M := M) (N := K)
    (x := fun n => (Φ n).comp (Ext.mk₀ ((clopenProjection _ (hcl n)).app K)) (add_zero n))).2
    fun n => ?_
  change ((Φ n).comp _ _).comp _ _ = _
  rw [← clopenProjection_congr (hW n) (hcl n) (isClosed_codimensionLocus f δ n),
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← NatTrans.comp_app,
    clopenProjection_comp, clopenProjection_congr (inf_idem _) _ (hcl n)]

/-- **The classes into the fibre factor through the cut**, when following by the class of the
fibre is a cut. -/
theorem exists_factor_of_cut {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
    [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf X))] (f : X ⟶ Y)
    [(modulePullback f).Additive] [PreservesFiniteLimits (modulePullback f)]
    [PreservesFiniteColimits (modulePullback f)] (s : Γ(Y.left, ⊤))
    [IsIso (cutTargetPullback f s)]
    {L : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    [Mono ((localisationUnit (f.left.appTop s)).app ((modulePullback f).obj L))]
    {K : SheafOfModules.{u} (differentialOperatorSheaf X)} {E₀ : Type*} [Category E₀] [Abelian E₀]
    [HasExt.{u} E₀] (j : E₀ ⥤ SheafOfModules.{u} (differentialOperatorSheaf X)) [j.Additive]
    [PreservesFiniteLimits j] [PreservesFiniteColimits j] {A B : E₀}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (θ₁ : (cutTarget s).obj L ≅ N)
    (θ : (modulePullback f).obj N ≅ j.obj A) {n : ℕ}
    (hj : Function.Surjective fun φ : Ext A B n => φ.mapExactFunctor j)
    (b : (cutTarget (f.left.appTop s)).obj K ⟶ j.obj B)
    (x : Ext ((modulePullback f).obj L) K n) :
    ∃ Φ : Ext A B n,
      x.comp ((cut (f.left.appTop s) K).comp (Ext.mk₀ b) (add_zero 1)) (add_comm n 1) =
        ((((cut s L).comp (Ext.mk₀ θ₁.hom) (add_zero 1)).mapExactFunctor (modulePullback f)).comp
          (Ext.mk₀ θ.hom) (add_zero 1)).comp (Φ.mapExactFunctor j) rfl := by
  refine (exists_comp_cut_eq (f.left.appTop s) x).elim fun y hy => ?_
  obtain ⟨Φ, hΦ⟩ := hj (((Ext.mk₀ (θ.inv ≫ (modulePullback f).map θ₁.inv ≫
    (cutTargetPullback f s).app L)).comp y (zero_add n)).comp (Ext.mk₀ b) (add_zero n))
  refine ⟨Φ, ?_⟩
  rw [show Φ.mapExactFunctor j = _ from hΦ, ← Ext.comp_assoc_of_third_deg_zero x]
  have hz : x.comp (cut (f.left.appTop s) K) (add_comm n 1) = (cut (f.left.appTop s)
      ((modulePullback f).obj L)).comp y rfl := comp_cast (add_comm 1 n).symm _ _ _ _ hy
  rw [← mapExactFunctor_cut f s L] at hz
  refine comp_cut_factor (F := modulePullback f) (C := (cutTarget s).obj L) (N := N)
    (M := j.obj A) (cut s L) θ₁.hom θ.hom
    ((cutTargetPullback f s).app L) (θ.inv ≫ (modulePullback f).map θ₁.inv ≫
      (cutTargetPullback f s).app L) ?_ y b
      (x.comp (cut (f.left.appTop s) K) (add_comm n 1)) ?_
  · rw [IsIso.Iso.inv_hom, IsIso.Iso.inv_hom]
  · exact hz

variable [IsAlgClosed k]
  {S S₀ T T₀ : SmoothVariety k} (f : S ⟶ T) (f₀ : S₀ ⟶ T₀) (γ : S₀ ⟶ S)
  [Smooth S.obj.hom] [Smooth S₀.obj.hom] [Smooth T.obj.hom] [Smooth T₀.obj.hom]
  [Smooth f.hom.left] [IsClosedImmersion (toSchemeHom γ)]
  [PreservesFiniteLimits (modulePullback f.hom)] [PreservesFiniteColimits (modulePullback f.hom)]
  [PreservesFiniteLimits (modulePullback f₀.hom)]
  [PreservesFiniteColimits (modulePullback f₀.hom)]
  [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf T₀.obj))]
  (i : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf T.obj))
  [i.Additive] [i.Linear k] [PreservesFiniteLimits i] [PreservesFiniteColimits i]
  (i' : SheafOfModules.{u} (differentialOperatorSheaf S₀.obj) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf S.obj))
  [i'.Additive] [i'.Linear k] [PreservesFiniteLimits i'] [PreservesFiniteColimits i']
  (θ : i ⋙ modulePullback f.hom ≅ modulePullback f₀.hom ⋙ i')
  (hi' : ∀ M, IsHolonomicDModule M →
    Nonempty (i'.obj M ≅ (pushforwardDModule γ.hom).obj M))
  (δ : ℕ) (hparts : ∀ n, γ.hom.left ⁻¹ᵁ codimensionLocus f.hom δ n = codimensionLocus f₀.hom δ n)
  {K₀ : SheafOfModules.{u} (differentialOperatorSheaf S₀.obj)} (hK₀ : IsHolonomicDModule K₀)
  {N : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)}
  {ψ : ∀ n, Ext ((modulePullback f₀.hom).obj N) K₀ n}
  (hψ : ∀ φ ∈ codimensionClasses f₀.hom δ N K₀,
    ∃ g : N ⟶ N, gradedPre ((modulePullback f₀.hom).map g) ψ = φ)
  {L : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
  {K : SheafOfModules.{u} (differentialOperatorSheaf S.obj)}
  {Ψ : ∀ n, Ext ((modulePullback f.hom).obj L) K n} (hΨ : Ψ ∈ codimensionClasses f.hom δ L K)
  (e : Ext K (i'.obj K₀) 1)
  {O : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
  {O₀ : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)} {c : Ext O (i.obj O₀) 1}
  (hc : ∀ n, Function.Bijective (gysinClass i c (N := N) (m := n) rfl))
  (hc' : ∀ n, Function.Bijective (gysinClass i'
    ((c.mapExactFunctor (modulePullback f.hom)).comp (Ext.mk₀ (θ.hom.app O₀)) (add_zero 1))
    (N := K₀) (m := n) rfl))
  (he : ∀ n, Function.Injective fun x : Ext ((modulePullback f.hom).obj O) K n =>
    x.comp e (add_comm n 1))
  (hmoved : Function.Injective fun x : ∀ n, Ext O L n =>
    gradedComp (LanglandsSatake.gradedMap (modulePullback f.hom) x) Ψ)
  [FiniteDimensional k (∀ n, Ext O₀ N n)] (c₁ : Ext L (i.obj N) 1)
  (hc₁ : ∀ n, Function.Bijective fun x : Ext O L n => x.comp c₁ (add_comm n 1))
  (hfac : ∀ n, ∃ Φ : Ext ((modulePullback f₀.hom).obj N) K₀ n,
    (Ψ n).comp e (add_comm n 1) = ((c₁.mapExactFunctor (modulePullback f.hom)).comp
      (Ext.mk₀ (θ.hom.app N)) (add_zero 1)).comp (Φ.mapExactFunctor i') rfl)

include hi' hparts hK₀ hΨ hfac in
omit [IsAlgClosed k] [Smooth f.hom.left] [PreservesFiniteLimits (modulePullback f₀.hom)]
  [PreservesFiniteColimits (modulePullback f₀.hom)]
  [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf T₀.obj))] [i.Additive]
  [i.Linear k] [PreservesFiniteLimits i] [PreservesFiniteColimits i] [i'.Linear k] in
/-- **A factor by codimension**: the factor may be projected to the parts of the codimensions. -/
theorem exists_codimension_factor :
    ∃ Φ ∈ codimensionClasses f₀.hom δ N K₀, ∀ n,
      (Ψ n).comp e (add_comm n 1) = ((c₁.mapExactFunctor (modulePullback f.hom)).comp
        (Ext.mk₀ (θ.hom.app N)) (add_zero 1)).comp ((Φ n).mapExactFunctor i') rfl := by
  have : IsClosedImmersion γ.hom.left := ‹IsClosedImmersion (toSchemeHom γ)›
  choose Φ hΦ using hfac
  have hcl : ∀ n, IsClosed ((γ.hom.left ⁻¹ᵁ codimensionLocus f.hom δ n : S₀.obj.left.Opens) :
      Set S₀.obj.left) := fun n =>
    (isClosed_codimensionLocus f.hom δ n).preimage γ.hom.left.continuous
  let Φ' := fun n => (Φ n).comp (Ext.mk₀ ((clopenProjection _ (hcl n)).app K₀)) (add_zero n)
  have hmem := comp_clopenProjection_mem_codimensionClasses f₀.hom δ hcl hparts Φ
  have hfix := (mem_codimensionClasses_iff_post (f := f.hom) (δ := δ) (M := L) (N := K)
    (x := Ψ)).1 hΨ
  refine Exists.intro Φ' (And.intro hmem fun n => ?_)
  · refine (comp_eq_comp_clopenProjection (hfix n) e).trans ?_
    rw [hΦ n, Ext.comp_assoc_of_third_deg_zero, ← map_clopenProjection_of_iso_pushforward γ.hom i'
      (isClosed_codimensionLocus f.hom δ n) (hcl n) fun W hW => hi' _ (by
        have : IsClosedImmersion W.ι := IsClosedImmersion.of_isPreimmersion W.ι (by
          rw [Scheme.Opens.range_ι]; exact hW)
        exact isHolonomicDModule_extendFromOpen W hK₀)]
    simp only [Φ', Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]

include hi' hparts hK₀ hψ hΨ hfac in
omit [IsAlgClosed k] [Smooth f.hom.left] [PreservesFiniteLimits (modulePullback f₀.hom)]
  [PreservesFiniteColimits (modulePullback f₀.hom)]
  [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf T₀.obj))] [i.Additive]
  [i.Linear k] [PreservesFiniteLimits i] [PreservesFiniteColimits i] [i'.Linear k] in
/-- **The family restricts through the given class followed by an endomorphism.** -/
theorem exists_endomorphism_of_factor :
    ∃ φ : N ⟶ N, ∀ n, (Ψ n).comp e (add_comm n 1) =
      (((c₁.comp (Ext.mk₀ (i.map φ)) (add_zero 1)).mapExactFunctor (modulePullback f.hom)).comp
        (Ext.mk₀ (θ.hom.app N)) (add_zero 1)).comp ((ψ n).mapExactFunctor i') rfl := by
  obtain ⟨Φ, hΦ, hn⟩ :=
    exists_codimension_factor f f₀ γ i i' θ hi' δ hparts hK₀ hΨ e c₁ hfac
  obtain ⟨φ, hφ⟩ := hψ Φ hΦ
  refine ⟨φ, fun n => (hn n).trans ?_⟩
  rw [← congrFun hφ n]
  exact comp_mapExactFunctor_pre i i' (modulePullback f.hom) (modulePullback f₀.hom) θ.hom c₁ φ
    (ψ n)

include hc' he hmoved hc₁ hi' hparts hK₀ hψ hΨ hfac in
omit [IsAlgClosed k] [Smooth f.hom.left] in
/-- **The class of the fibre as a given one followed by an endomorphism**, with bijective
restriction; the endomorphism is inverted on classes by another. -/
theorem exists_fibreClass_of_factor :
    ∃ φ χ : N ⟶ N, (∀ n, (Ψ n).comp e (add_comm n 1) =
      (((c₁.comp (Ext.mk₀ (i.map φ)) (add_zero 1)).mapExactFunctor (modulePullback f.hom)).comp
        (Ext.mk₀ (θ.hom.app N)) (add_zero 1)).comp ((ψ n).mapExactFunctor i') rfl) ∧
      Function.Bijective (fibreRestrict k i hc (c₁.comp (Ext.mk₀ (i.map φ)) (add_zero 1))) ∧
      (∀ x, fibreRestrict k i hc (c₁.comp (Ext.mk₀ (i.map φ)) (add_zero 1)) x =
        gradedPost (fibreRestrict k i hc c₁ x) φ) ∧
      ∀ z : ∀ n, Ext O₀ N n, gradedPost (gradedPost z φ) χ = z := by
  refine (exists_endomorphism_of_factor f f₀ γ i i' θ hi' δ hparts hK₀ hψ hΨ e c₁ hfac).elim
    fun φ hφ => ?_
  let g := c₁.comp (Ext.mk₀ (i.map φ)) (add_zero 1)
  have hb : Function.Bijective (fibreRestrict k i hc g) :=
    bijective_fibreRestrict_of_injective k i hc g c₁ hc₁
      (injective_fibreRestrict_of_moved k i hc i' (modulePullback f.hom) (modulePullback f₀.hom)
        θ.hom hc' Ψ ψ e g hφ he hmoved)
  have hpost : ∀ x, fibreRestrict k i hc g x = gradedPost (fibreRestrict k i hc c₁ x) φ :=
    fun x => funext fun n => (hc n).1 (by
      rw [gysinClass_fibreRestrict]
      exact comp_eq_gysinClass_post i c (x n) c₁ φ (fibreRestrict k i hc c₁ x n)
        (gysinClass_fibreRestrict k i hc c₁ x n))
  have hs : Function.Surjective (fibreRestrict k i hc c₁) :=
    surjective_fibreRestrict k i hc c₁ fun n => (hc₁ n).2
  have hbij : Function.Bijective fun z : ∀ n, Ext O₀ N n => gradedPost z φ :=
    bijective_of_comp_surjective (fibreRestrict k i hc c₁) (fibreRestrict k i hc g) _ hpost hs hb
  exact (exists_inverse_on_classes (R := k) φ hbij).elim fun χ hχ => ⟨φ, χ, hφ, hb, hpost, hχ⟩

end SatakePackage.LanglandsSatake

end
