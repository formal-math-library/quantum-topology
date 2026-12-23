import Canon.Lemmas.LanglandsSatake.Fibre.SwapParity
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.GenericProducts

/-!
# Moved classes at a generic fibre as products read by a Künneth equivalence

At a generic fibre a Gysin class moved by a family by codimension is a sum of products of classes
of the two factors.  The factors are read by the Künneth equivalence of the direct image after one
endomorphism, and the second classes may have any source isomorphic to the functions.

## Main results

* `SatakeTheory.exists_moved_eq_lift_productClasses`
* `SatakeTheory.exists_moved_eq_lift_productClasses_over`: on spaces underlying varieties.
-/

noncomputable section

universe u v v'

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison CategoryTheory.Abelian LanglandsSatake
  SatakePackage.LanglandsSatake

open scoped TensorProduct

namespace SatakePackage.SatakeTheory

section Source

universe t w v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w} C₁] [EnoughInjectives C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂]
  [HasExt.{w} C₂] {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  {X X' : C₁} {Z Y Y' : C₂} (f : Z ⟶ Y)

/-- Products of classes out of another source of the second classes. -/
theorem productClasses_gradedPre (x : ∀ n, Ext.{w} X X' n) (y : ∀ n, Ext.{w} Y Y' n) :
    productClasses k B X X' Z Y' x (gradedPre f y) =
      gradedPre ((B.obj X).map f) (productClasses k B X X' Y Y' x y) := by
  change gradedComp (gradedMap (B.flip.obj Z) x) (gradedMap (B.obj X') (gradedPre f y)) =
    gradedPre ((B.obj X).map f) (gradedComp (gradedMap (B.flip.obj Y) x) (gradedMap (B.obj X') y))
  have h := gradedMap_naturality (B.flip.map f) x
  rw [gradedMap_gradedPre, ← gradedPost_gradedComp, ← gradedPre_gradedComp]
  exact congrArg (gradedComp · _) h

variable {HA HB : Type*} [AddCommGroup HA] [Module k HA] [AddCommGroup HB] [Module k HB]
  (g : HB →ₗ[k] ∀ n, Ext.{w} Y Y' n) (g' : HB →ₗ[k] ∀ n, Ext.{w} Z Y' n)
  (hg : ∀ y, g' y = gradedPre f (g y))

include hg in
/-- Sums of products of classes out of another source of the second classes. -/
theorem lift_productClasses_gradedPre (τ : (∀ n, Ext.{w} X X' n) ⊗[k] HB) :
    TensorProduct.lift ((productClasses k B X X' Z Y').compl₂ g') τ =
      gradedPre ((B.obj X).map f)
        (TensorProduct.lift ((productClasses k B X X' Y Y').compl₂ g) τ) := by
  induction τ using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact funext fun n => by simp [gradedPre]
  | tmul x y =>
    simp only [TensorProduct.lift.tmul, LinearMap.compl₂_apply, hg]
    exact productClasses_gradedPre B f x (g y)
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    exact funext fun n => by simp [gradedPre]

include hg in
/-- A family that is a sum of products out of one source of the second classes is one out of an
isomorphic source. -/
theorem gradedPre_eq_lift_productClasses [IsIso f] {W : D} (v : (B.obj X).obj Z ⟶ W)
    (x : ∀ n, Ext.{w} W ((B.obj X').obj Y') n) (τ : (∀ n, Ext.{w} X X' n) ⊗[k] HB)
    (h : gradedPre ((B.obj X).map (inv f) ≫ v) x =
      TensorProduct.lift ((productClasses k B X X' Y Y').compl₂ g) τ) :
    gradedPre v x = TensorProduct.lift ((productClasses k B X X' Z Y').compl₂ g') τ := by
  rw [lift_productClasses_gradedPre B f g g' hg, ← h, gradedPre_gradedPre, ← Category.assoc,
    ← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

end Source

section Abstract

universe t w v₁ v₂ u₁ u₂

variable {k : Type t} [Field k] {D : Type u₁} [Category.{v₁} D] [Abelian D] [Linear k D]
  [HasExt.{w} D] {D₀ : Type u₂} [Category.{v₂} D₀] [Abelian D₀] [Linear k D₀] [HasExt.{w} D₀]
  (j : D₀ ⥤ D) [j.Additive] [j.Linear k] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  {O N : D₀} {A : D} (G : ∀ c, Ext.{w} A (j.obj O) c)
  (hG : Function.Bijective fun x : ∀ l, Ext.{w} O N l => gradedComp G (gradedMap j x))
  {V : Type*} [AddCommGroup V] [Module k V] (κ : V ≃ₗ[k] ∀ n, Ext.{w} A (j.obj N) n)

include hG in
/-- An equivalence with the classes of a direct image is one with the classes, when following a
family by images of classes is bijective. -/
theorem exists_linearEquiv_of_gysin :
    ∃ K : V ≃ₗ[k] ∀ l, Ext.{w} O N l, ∀ τ, gradedComp G (gradedMap j (K τ)) = κ τ := by
  let Γ : (∀ l, Ext.{w} O N l) →ₗ[k] ∀ n, Ext.{w} A (j.obj N) n :=
    { toFun := fun x => gradedComp G (gradedMap j x)
      map_add' := fun x y => by rw [gradedMap_add, gradedComp_add]
      map_smul' := fun r x => by rw [gradedMap_smul, gradedComp_smul]; rfl }
  exact ⟨κ.trans (LinearEquiv.ofBijective Γ hG).symm,
    fun τ => (LinearEquiv.ofBijective Γ hG).apply_symm_apply _⟩

omit [j.Linear k] in
/-- Maps periodic in the degree, read by the classes, are one endomorphism read by those of the
direct image. -/
theorem exists_symm_gradedPost_eq {K : V ≃ₗ[k] ∀ l, Ext.{w} O N l}
    (hK : ∀ τ, gradedComp G (gradedMap j (K τ)) = κ τ)
    (hodd : ∃ o : N ⟶ N, ∀ (p : ℕ) (z : Ext.{w} O N p),
      z.comp (Ext.mk₀ o) (add_zero p) = if Odd p then z else 0)
    (u : ℕ → (N ⟶ N)) (hu : ∀ l, u (l + 2) = u l) :
    ∃ w : j.obj N ⟶ j.obj N, ∀ z : ∀ l, Ext.{w} O N l,
      K.symm (fun l => (z l).comp (Ext.mk₀ (u l)) (add_zero l)) =
        κ.symm (gradedPost (gradedComp G (gradedMap j z)) w) := by
  obtain ⟨o, ho⟩ := hodd
  obtain ⟨w, hw⟩ := exists_gradedPost_eq_of_periodic ho u hu
  refine ⟨j.map w, fun z => ?_⟩
  rw [hw z, ← gradedComp_gradedPost, ← gradedMap_gradedPost, LinearEquiv.eq_symm_apply, ← hK,
    LinearEquiv.apply_symm_apply]

end Abstract

section Varieties

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {E T₁ Y T₀ T : SmoothVariety k} (s : E ⟶ T₁)
  [IsClosedImmersion (toSchemeHom s)] (ι : T₀ ⟶ T) [IsClosedImmersion (toSchemeHom ι)]
  (π : T₁.obj ⨯ Y.obj ⟶ T.obj) (h : E.obj ⨯ Y.obj ⟶ T₀.obj)
  (hcomm : prod.map s.hom (𝟙 Y.obj) ≫ π = h ≫ ι.hom)
  [Smooth E.obj.hom] [Smooth T₁.obj.hom] [Smooth Y.obj.hom] [Smooth T₀.obj.hom] [Smooth T.obj.hom]
  [Smooth (E.obj ⨯ Y.obj).hom] [Smooth (T₁.obj ⨯ Y.obj).hom]
  [Smooth π.left] {d : ℕ} [SmoothOfRelativeDimension d h.left]
  [PreservesFiniteLimits (pushforwardDModule s.hom)]
  [PreservesFiniteColimits (pushforwardDModule s.hom)]
  [PreservesFiniteLimits (pushforwardDModule ι.hom)]
  [PreservesFiniteColimits (pushforwardDModule ι.hom)]
  [PreservesFiniteLimits (modulePullback π)] [PreservesFiniteColimits (modulePullback π)]
  [PreservesFiniteLimits (modulePullback h)] [PreservesFiniteColimits (modulePullback h)]
  {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
  (q : (E.obj ⨯ Y.obj).left ⟶ Spec (CommRingCat.of K))
  (hq : IsPullback h.left q T₀.obj.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  {M : SheafOfModules.{u} (differentialOperatorSheaf E.obj)}
  {B : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)}
  (hM : IsHolonomicDModule M) (hB : IsHolonomicDModule B) (hN : IsHolonomicDModule N)
  {HA : Type v} {HB : Type v'} [AddCommGroup HA] [Module k HA] [AddCommGroup HB] [Module k HB]
  (f : HA →ₗ[k] ∀ n, Ext.{u} (structureModule E.obj) M n)
  (g : HB →ₗ[k] ∀ n, Ext.{u} (structureModule Y.obj) B n)
  -- the classes of the first factor at the fibre
  {Γs : ∀ c, Ext.{u} (structureModule T₁.obj)
    ((pushforwardDModule s.hom).obj (structureModule E.obj)) c}
  (hΓs : ∀ a : ∀ c, Ext.{u} (structureModule T₁.obj)
      ((pushforwardDModule s.hom).obj (structureModule E.obj)) c,
    ∃ x, gradedComp Γs (gradedMap (pushforwardDModule s.hom) x) = a)
  (hs : ∀ m : ℕ, gradedPost Γs ((pushforwardDModule s.hom).map (dimensionProjection E.obj m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule T₁.obj)
      ((pushforwardDModule s.hom).obj (structureModule E.obj)))
  (source : HA →ₗ[k] ∀ n, Ext.{u} (structureModule T₁.obj) ((pushforwardDModule s.hom).obj M) n)
  (hsource : ∀ a, source a = gradedComp Γs (gradedMap (pushforwardDModule s.hom) (f a)))
  -- the Gysin family of the target
  {G : ∀ c, Ext.{u} (structureModule T.obj)
    ((pushforwardDModule ι.hom).obj (structureModule T₀.obj)) c}
  (hG : ∀ m : ℕ, gradedPost G ((pushforwardDModule ι.hom).map (dimensionProjection T₀.obj m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule T.obj)
      ((pushforwardDModule ι.hom).obj (structureModule T₀.obj)))
  (hGb : Function.Bijective fun x : ∀ l, Ext.{u} (structureModule T₀.obj) N l =>
    gradedComp G (gradedMap (pushforwardDModule ι.hom) x))
  (κ : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext.{u} (structureModule T.obj) ((pushforwardDModule ι.hom).obj N) n)
  {F : HA → HB → ∀ n, Ext.{u} (structureModule T₀.obj) N n}
  (hκ : ∀ x y, κ (x ⊗ₜ y) = gradedComp G (gradedMap (pushforwardDModule ι.hom) (F x y)))
  (hF : ∃ (u₀ : ((externalProduct E.obj Y.obj).obj (structureModule E.obj)).obj
        (structureModule Y.obj) ⟶ (modulePullback h).obj (structureModule T₀.obj))
      (e : (modulePullback h).obj N ⟶ ((externalProduct E.obj Y.obj).obj M).obj B),
    IsIso u₀ ∧ IsIso e ∧ ∀ x y,
      gradedPre u₀ (gradedPost (gradedMap (modulePullback h) (F x y)) e) =
        productClasses k (externalProduct E.obj Y.obj) (structureModule E.obj) M
          (structureModule Y.obj) B (f x) (g y))
  (hodd : ∃ o : N ⟶ N, ∀ (p : ℕ) (z : Ext.{u} (structureModule T₀.obj) N p),
    z.comp (Ext.mk₀ o) (add_zero p) = if Odd p then z else 0)

set_option maxHeartbeats 1600000 in
set_option linter.unusedSectionVars false in
-- the linter does not finish on the proof term
include hcomm ε q hq hM hB hN hF hΓs hs hsource hG hGb hκ hodd in
/-- **Moved classes at a generic fibre are products**, read by the Künneth equivalence of the
fibre after one endomorphism. -/
theorem exists_moved_eq_lift_productClasses
    (v : ((externalProduct T₁.obj Y.obj).obj (structureModule T₁.obj)).obj
      (structureModule Y.obj) ⟶ (modulePullback π).obj (structureModule T.obj))
    {ψ : ∀ i, Ext.{u} ((modulePullback π).obj ((pushforwardDModule ι.hom).obj N))
      (((externalProduct T₁.obj Y.obj).obj ((pushforwardDModule s.hom).obj M)).obj B) i}
    (hψ : ψ ∈ codimensionClasses π d ((pushforwardDModule ι.hom).obj N)
      (((externalProduct T₁.obj Y.obj).obj ((pushforwardDModule s.hom).obj M)).obj B)) :
    ∃ w : (pushforwardDModule ι.hom).obj N ⟶ (pushforwardDModule ι.hom).obj N,
      ∀ ζ : ∀ i, Ext.{u} (structureModule T.obj) ((pushforwardDModule ι.hom).obj N) i,
        gradedPre v (gradedComp (gradedMap (modulePullback π) ζ) ψ) =
          TensorProduct.lift ((productClasses k (externalProduct T₁.obj Y.obj)
            (structureModule T₁.obj) ((pushforwardDModule s.hom).obj M)
              (structureModule Y.obj) B).compl₂ g)
              (source.rTensor HB (κ.symm (gradedPost ζ w))) := by
  refine hF.elim fun u₀ hF => hF.elim fun e hF => ?_
  have := hF.1
  have := hF.2.1
  refine (exists_linearEquiv_of_gysin (pushforwardDModule ι.hom) G hGb κ).elim fun Kmap hK => ?_
  have hKF : ∀ x y, Kmap (x ⊗ₜ y) = F x y := fun x y => hGb.1 ((hK _).trans (hκ x y))
  have hsource' : ∀ a, source a = gradedPost (gradedComp Γs (gradedMap (pushforwardDModule s.hom)
      (f a))) (inv (𝟙 ((pushforwardDModule s.hom).obj M))) := fun a =>
    (hsource a).trans (by rw [IsIso.inv_id]; exact (gradedPost_id _).symm)
  refine (exists_gradedMap_gysin_comp_eq_lift_productClasses s ι π h hcomm ε q hq
    hM hB hN f g Kmap u₀ e
    (fun x y => (congrArg (fun t => gradedPre u₀ (gradedPost (gradedMap (modulePullback h) t) e))
      (hKF x y)).trans (hF.2.2 x y)) hΓs hs
    (X' := (pushforwardDModule s.hom).obj M) (𝟙 _) source hsource' hG v hψ).elim fun u hu => ?_
  refine (exists_symm_gradedPost_eq (pushforwardDModule ι.hom) G κ hK hodd u hu.1).elim
    fun w hw => ⟨w, fun ζ => ?_⟩
  refine (hGb.2 ζ).elim fun z hz => ?_
  rw [← hz]
  exact (hu.2 z).trans (congrArg _ (congrArg _ (hw z)))

end Varieties

section Over

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {E T₁ Y T₀ T : Over (Spec (CommRingCat.of k))} (hE : ∃ V : SmoothVariety k, V.obj = E)
  (hT₁ : ∃ V : SmoothVariety k, V.obj = T₁) (hY : ∃ V : SmoothVariety k, V.obj = Y)
  (hT₀ : ∃ V : SmoothVariety k, V.obj = T₀) (hT : ∃ V : SmoothVariety k, V.obj = T)
  (s : E ⟶ T₁) [IsClosedImmersion s.left] (ι : T₀ ⟶ T) [IsClosedImmersion ι.left]
  (π : T₁ ⨯ Y ⟶ T) (h : E ⨯ Y ⟶ T₀) (hcomm : prod.map s (𝟙 Y) ≫ π = h ≫ ι)
  [Smooth E.hom] [Smooth T₁.hom] [Smooth Y.hom] [Smooth T₀.hom] [Smooth T.hom]
  [Smooth (E ⨯ Y).hom] [Smooth (T₁ ⨯ Y).hom]
  [Smooth π.left] {d : ℕ} [SmoothOfRelativeDimension d h.left]
  [PreservesFiniteLimits (pushforwardDModule s)] [PreservesFiniteColimits (pushforwardDModule s)]
  [PreservesFiniteLimits (pushforwardDModule ι)] [PreservesFiniteColimits (pushforwardDModule ι)]
  [PreservesFiniteLimits (modulePullback π)] [PreservesFiniteColimits (modulePullback π)]
  [PreservesFiniteLimits (modulePullback h)] [PreservesFiniteColimits (modulePullback h)]
  {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
  (q : (E ⨯ Y).left ⟶ Spec (CommRingCat.of K))
  (hq : IsPullback h.left q T₀.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  {M : SheafOfModules.{u} (differentialOperatorSheaf E)}
  {B Z : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf T₀)}
  (hM : IsHolonomicDModule M) (hB : IsHolonomicDModule B) (hN : IsHolonomicDModule N)
  {HA : Type v} {HB : Type v'} [AddCommGroup HA] [Module k HA] [AddCommGroup HB] [Module k HB]
  (f : HA →ₗ[k] ∀ n, Ext.{u} (structureModule E) M n)
  (g : HB →ₗ[k] ∀ n, Ext.{u} (structureModule Y) B n) (g' : HB →ₗ[k] ∀ n, Ext.{u} Z B n)
  (z₀ : Z ⟶ structureModule Y) [IsIso z₀] (hg : ∀ y, g' y = gradedPre z₀ (g y))
  -- the classes of the first factor at the fibre
  {Γs : ∀ c, Ext.{u} (structureModule T₁) ((pushforwardDModule s).obj (structureModule E)) c}
  (hΓs : ∀ a : ∀ c, Ext.{u} (structureModule T₁) ((pushforwardDModule s).obj (structureModule E)) c,
    ∃ x, gradedComp Γs (gradedMap (pushforwardDModule s) x) = a)
  (hs : ∀ m : ℕ, gradedPost Γs ((pushforwardDModule s).map (dimensionProjection E m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule T₁) ((pushforwardDModule s).obj (structureModule E)))
  (source : HA →ₗ[k] ∀ n, Ext.{u} (structureModule T₁) ((pushforwardDModule s).obj M) n)
  (hsource : ∀ a, source a = gradedComp Γs (gradedMap (pushforwardDModule s) (f a)))
  -- the Gysin family of the target
  {G : ∀ c, Ext.{u} (structureModule T) ((pushforwardDModule ι).obj (structureModule T₀)) c}
  (hG : ∀ m : ℕ, gradedPost G ((pushforwardDModule ι).map (dimensionProjection T₀ m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule T) ((pushforwardDModule ι).obj (structureModule T₀)))
  (hGb : Function.Bijective fun x : ∀ l, Ext.{u} (structureModule T₀) N l =>
    gradedComp G (gradedMap (pushforwardDModule ι) x))
  (κ : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext.{u} (structureModule T) ((pushforwardDModule ι).obj N) n)
  {F : HA → HB → ∀ n, Ext.{u} (structureModule T₀) N n}
  (hκ : ∀ x y, κ (x ⊗ₜ y) = gradedComp G (gradedMap (pushforwardDModule ι) (F x y)))
  (hF : ∃ (u₀ : ((externalProduct E Y).obj (structureModule E)).obj (structureModule Y) ⟶
        (modulePullback h).obj (structureModule T₀))
      (e : (modulePullback h).obj N ⟶ ((externalProduct E Y).obj M).obj B),
    IsIso u₀ ∧ IsIso e ∧ ∀ x y,
      gradedPre u₀ (gradedPost (gradedMap (modulePullback h) (F x y)) e) =
        productClasses k (externalProduct E Y) (structureModule E) M (structureModule Y) B
          (f x) (g y))
  (hodd : ∃ o : N ⟶ N, ∀ (p : ℕ) (z : Ext.{u} (structureModule T₀) N p),
    z.comp (Ext.mk₀ o) (add_zero p) = if Odd p then z else 0)

set_option maxHeartbeats 1600000 in
set_option linter.unusedSectionVars false in
-- the linter does not finish on the proof term
include hE hT₁ hY hT₀ hT hcomm ε q hq hM hB hN hg hF hΓs hs hsource hG hGb hκ hodd in
/-- **Moved classes at a generic fibre are products**, on spaces underlying varieties and with any
source of the second classes isomorphic to the functions. -/
theorem exists_moved_eq_lift_productClasses_over
    (v : ((externalProduct T₁ Y).obj (structureModule T₁)).obj Z ⟶
      (modulePullback π).obj (structureModule T))
    {ψ : ∀ i, Ext.{u} ((modulePullback π).obj ((pushforwardDModule ι).obj N))
      (((externalProduct T₁ Y).obj ((pushforwardDModule s).obj M)).obj B) i}
    (hψ : ψ ∈ codimensionClasses π d ((pushforwardDModule ι).obj N)
      (((externalProduct T₁ Y).obj ((pushforwardDModule s).obj M)).obj B)) :
    ∃ w : (pushforwardDModule ι).obj N ⟶ (pushforwardDModule ι).obj N,
      ∀ ζ : ∀ i, Ext.{u} (structureModule T) ((pushforwardDModule ι).obj N) i,
        gradedPre v (gradedComp (gradedMap (modulePullback π) ζ) ψ) =
          TensorProduct.lift ((productClasses k (externalProduct T₁ Y) (structureModule T₁)
            ((pushforwardDModule s).obj M) Z B).compl₂ g')
              (source.rTensor HB (κ.symm (gradedPost ζ w))) := by
  obtain ⟨E, rfl⟩ := hE
  obtain ⟨T₁, rfl⟩ := hT₁
  obtain ⟨Y, rfl⟩ := hY
  obtain ⟨T₀, rfl⟩ := hT₀
  obtain ⟨T, rfl⟩ := hT
  obtain ⟨s, rfl⟩ : ∃ s' : E ⟶ T₁, s'.hom = s := ⟨ObjectProperty.homMk s, rfl⟩
  obtain ⟨ι, rfl⟩ : ∃ ι' : T₀ ⟶ T, ι'.hom = ι := ⟨ObjectProperty.homMk ι, rfl⟩
  have : IsClosedImmersion (toSchemeHom s) := ‹IsClosedImmersion s.hom.left›
  have : IsClosedImmersion (toSchemeHom ι) := ‹IsClosedImmersion ι.hom.left›
  refine (exists_moved_eq_lift_productClasses s ι π h hcomm ε q hq hM hB hN f g hΓs hs source
    hsource hG hGb κ hκ hF hodd (((externalProduct T₁.obj Y.obj).obj (structureModule T₁.obj)).map
      (inv z₀) ≫ v) hψ).elim fun w hw => ⟨w, fun ζ => ?_⟩
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf T₁.obj)
  exact gradedPre_eq_lift_productClasses (externalProduct T₁.obj Y.obj) z₀ g g' hg v _ _ (hw ζ)

end Over

end SatakePackage.SatakeTheory

end
