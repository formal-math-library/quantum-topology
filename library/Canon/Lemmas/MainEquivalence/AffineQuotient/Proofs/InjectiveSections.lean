import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.RepresentationColours
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.SectionForms

/-!
# Linear functions on quotient stacks as sections

Let `Z` be the quotient stack of an affine scheme with functions `R` by a group, `V` a
representation and `N` its sheaf on the classifying stack.  An injective homomorphism from `V` to
`R`, unique up to endomorphisms of `V`, comes from a map from the pullback of `N` to the structure
sheaf of `Z`.  Over the trivial torsor this map takes the sections of `N`, which are the vectors of
`V`, to functions on the scheme.

## Main result

* `MainEquivalence.IsAffineQuotient.exists_linearSections`
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat DerivedGeometry.Prestack
  DerivedGeometry.TrivialTorsors HopfAlgebra SatakeTheory SatakeTheory.CoarseFunctor LanglandsTheory
  SatakeTheory.DerivedFoundations
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

/-- Equal functors have the same maps. -/
theorem map_comp_eqToHom_congr {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (h : F = G)
    {X Y : C} (φ : X ⟶ Y) : F.map φ ≫ eqToHom (Functor.congr_obj h Y) =
      eqToHom (Functor.congr_obj h X) ≫ G.map φ := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Maps with the same composite with a map that an isomorphism follows. -/
theorem comp_map_eq_zero {C D : Type*} [Category* C] [Category* D] [Preadditive D] (F : C ⥤ D)
    {X : D} {Y Y₁ Y₂ Y₃ : C} {a : Y ⟶ Y₁} {b : Y₁ ⟶ Y₂} (c : Y₂ ≅ Y₃) {t t' : X ⟶ F.obj Y}
    (h : t ≫ F.map (a ≫ b ≫ c.hom) = t' ≫ F.map (a ≫ b ≫ c.hom)) :
    ((t - t') ≫ F.map a) ≫ F.map b = 0 := by
  rw [← cancel_mono (F.map c.hom), Limits.zero_comp, Category.assoc, Category.assoc,
    ← F.map_comp, ← F.map_comp, Preadditive.sub_comp, h, sub_self]

/-- Isomorphisms are injective on maps. -/
theorem eq_zero_of_comp_map_inv {C D : Type*} [Category* C] [Category* D] [Preadditive D]
    (F : C ⥤ D) {X : D} {Y Y₁ : C} (i : Y ≅ Y₁) {t : X ⟶ F.obj Y₁} (h : t ≫ F.map i.inv = 0) :
    t = 0 :=
  (cancel_mono (F.map i.inv)).1 (h.trans Limits.zero_comp.symm)

variable {k : Type u} [Field k] [CharZero k]

section Squares

variable {X Y X' Y' : Prestack k} {f : X ⟶ Y} {N N' : StableHomotopy (isStableCategory_qcoh Y)}
  {W : StableHomotopy (isStableCategory_qcoh X)} {g : Y' ⟶ Y} {a : X' ⟶ X} {f' : X' ⟶ Y'}

/-- Images of sections under composites. -/
theorem sectionImage_comp (θ : (hoPull f).obj N' ⟶ W) (φ : N ⟶ N') (w : a ≫ f = f' ≫ g)
    (t : unitObject Y' ⟶ (hoPull g).obj N) :
    sectionImage ((hoPull f).map φ ≫ θ) w t = sectionImage θ w (t ≫ (hoPull g).map φ) := by
  have h := map_comp_eqToHom_congr (sheafPullback_square w).symm φ
  have h₁ : pullSection f' (t ≫ (hoPull g).map φ) =
      pullSection f' t ≫ (hoPull f').map ((hoPull g).map φ) :=
    (congrArg (_ ≫ ·) ((hoPull f').map_comp _ _)).trans (Category.assoc _ _ _).symm
  have key : ∀ {A B B' C C' D : StableHomotopy (isStableCategory_qcoh X')} (x : A ⟶ B)
      {m : B ⟶ B'} {e : B ⟶ C} {e' : B' ⟶ C'} {n : C ⟶ C'} (_ : m ≫ e' = e ≫ n) (y : C' ⟶ D),
      (x ≫ e) ≫ n ≫ y = ((x ≫ m) ≫ e') ≫ y := by
    intro A B B' C C' D x m e e' n h y
    simp only [Category.assoc, reassoc_of% h]
  refine (congrArg (_ ≫ ·) ((hoPull a).map_comp _ θ)).trans ((key _ h _).trans ?_)
  exact congrArg (fun x => (x ≫ eqToHom (Functor.congr_obj (sheafPullback_square w).symm N')) ≫
    (hoPull a).map θ) h₁.symm

end Squares

attribute [local instance] DivisionRing.toRatAlgebra commShiftHoPull

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj}

/-- The sheaf of a representation has no cohomology over the trivial torsor. -/
theorem subsingleton_unit_shift_of_isRepresentationClass {V : Comod.{u, u, u} k H}
    {M : (QCoh BG : SSet.{u + 1}) _⦋0⦌}
    (hM : IsRepresentationClass η (inDegreeZero V) (sheafClass M)) {q : ℤ} (hq : q ≠ 0) :
    Subsingleton (CoarseFunctor.unitObject _ ⟶
      (hoPull (trivialTorsorMap η)).obj ((hoObj M)⟦-q⟧)) := by
  obtain ⟨s, x, hs, hx, hx'⟩ := hM
  obtain ⟨i⟩ := sheafClass_eq_iff.1 hx
  obtain ⟨y, hy, hpy⟩ := exists_isStronglyInitial_origin hs
  have h := @Function.Injective.subsingleton _ _ _
    (bijective_pullbackValue _ ((hoObj x)⟦-q⟧) hpy hy).1
      ((DGModule.homologyVanishes_iff_subsingleton 0).1
        ((homologyVanishes_sheafPair_shift_iff (hoObj x) _ q).2
          (homologyVanishes_sheafPair_of_comodule hx' (origin k H) hq)))
  exact ((hoPull (trivialTorsorMap η)).mapIso
    ((shiftFunctor _ (-q)).mapIso i)).homToEquiv.symm.subsingleton

open Pretriangulated Limits in
/-- **Maps of representations that are injective** are injective on sections over the trivial
torsor. -/
theorem exists_injective_comp [Algebra.FiniteType k H] (hη : IsClassifyingStack k H η)
    {V W : Comod.{u, u, u} k H} {φ : V ⟶ W} (hφ : Function.Injective φ.1)
    {M E : (QCoh BG : SSet.{u + 1}) _⦋0⦌}
    (hM : IsRepresentationClass η (inDegreeZero V) (sheafClass M))
    (hE : IsRepresentationClass η (inDegreeZero W) (sheafClass E)) :
    ∃ ψ : hoObj M ⟶ hoObj E, Function.Injective
      fun t : CoarseFunctor.unitObject _ ⟶ (hoPull (trivialTorsorMap η)).obj (hoObj M) =>
        t ≫ (hoPull (trivialTorsorMap η)).map ψ := by
  let p := trivialTorsorMap η
  have := isTriangulated_hoPull p
  obtain ⟨Ψ, -, -, hΨ, -, hc⟩ := exists_representationSheaves hη
  obtain ⟨i⟩ := hc V M hM
  obtain ⟨j⟩ := hc W E hE
  obtain ⟨x, hx, -⟩ := exists_isRepresentationClass hη
  have : Mono φ := ⟨fun g h e => Comod.hom_ext (LinearMap.ext fun n => hφ
    (LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap e) n))⟩
  let S := ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel φ }
  obtain ⟨δ, hδ⟩ := hΨ S hS
  obtain ⟨K, hK⟩ := exists_sheafClass_eq (x (inDegreeZero (cokernel φ)))
  obtain ⟨l⟩ := hc (cokernel φ) K (hK ▸ hx _)
  have h₁ := subsingleton_unit_shift_of_isRepresentationClass (M := K) (hK ▸ hx _) one_ne_zero
  have h₂ : Subsingleton (CoarseFunctor.unitObject _ ⟶
      (hoPull p).obj ((Ψ.obj (cokernel φ))⟦(-1 : ℤ)⟧)) :=
    ((hoPull p).mapIso ((shiftFunctor _ (-1 : ℤ)).mapIso l)).homToEquiv.subsingleton
  refine ⟨i.inv ≫ Ψ.map φ ≫ j.hom, fun t t' h => ?_⟩
  have hd := (hoPull p).map_distinguished _ (inv_rot_of_distTriang _ hδ)
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hd ((t - t') ≫ (hoPull p).map i.inv)
    (comp_map_eq_zero (hoPull p) j h)
  exact sub_eq_zero.1 (eq_zero_of_comp_map_inv (hoPull p) i
    (hg.trans ((congrArg (· ≫ _) (h₂.elim g 0)).trans zero_comp)))

/-- The value of a sheaf in the triangulated category. -/
theorem as_as_hoObj (N : (QCoh BG : SSet.{u + 1}) _⦋0⦌) :
    (hoObj N : StableHomotopy (isStableCategory_qcoh BG)).as.as = N :=
  rfl

/-- The sheaf of a representation has the modules of the representation at lifts of the trivial
torsors. -/
theorem exists_hasComoduleValues {V : Comod.{u, u, u} k H} {N : (QCoh BG : SSet.{u + 1}) _⦋0⦌}
    (hN : IsRepresentationClass η (inDegreeZero V) (sheafClass N)) :
    ∃ s : nerve (TrivialTorsors k H) ⟶ (dgPoints BG : SSet.{u + 1}),
      IsResolvedLift (nerveMap (toBase k H)) η.left s ∧ HasComoduleValues V
        (nerveModules (hoObj N : StableHomotopy (isStableCategory_qcoh BG)).as.as s) := by
  obtain ⟨s, x, hs, hx, hx'⟩ := hN
  obtain ⟨i⟩ := sheafClass_eq_iff.1 hx
  have j : sheafPointHomology (hoObj x : StableHomotopy (isStableCategory_qcoh BG)).as.as ≅
      sheafPointHomology (hoObj N : StableHomotopy (isStableCategory_qcoh BG)).as.as :=
    (sheafValues BG).mapIso i
  rw [as_as_hoObj x] at j
  exact ⟨s, hs, (hasComoduleValues_nerveModules hx').of_iso (Functor.isoWhiskerLeft nerveToHo
    (Functor.isoWhiskerLeft (mapHomotopyCategory ((truncation 2).map s)) j))⟩

/-- Dg points over dg points over resolutions. -/
theorem isOverResolution_of_map {T Y : Prestack k} (g : T ⟶ Y)
    {x : (dgPoints T : SSet.{u + 1}) _⦋0⦌} {z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hz : (dgPointsMap g).app (op ⦋0⦌) x = z) {A : CommAlgCat.{u} k} (hA : IsOverResolution z A) :
    IsOverResolution x A := by
  subst hz
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra g) (op ⦋0⦌)) x
  exact h.symm.trans hA

/-- Values of functions at an initial point over an ordinary algebra. -/
theorem exists_algEquiv_functionAt {T : Prestack k} {x : (dgPoints T : SSet.{u + 1}) _⦋0⦌}
    (hx : IsStronglyInitial x) {A : CommAlgCat.{u} k} (hA : IsOverResolution x A) :
    ∃ χ : End (CoarseFunctor.unitObject T) ≃ₐ[k] A, ∀ a, χ a = functionAt hA a :=
  ⟨AlgEquiv.ofBijective (AlgHom.ofLinearMap
    { toFun := functionAt hA
      map_add' := map_add _
      map_smul' := functionAt_smul hA } (map_one (functionAt hA)) (map_mul (functionAt hA)))
    (bijective_functionAt hx hA), fun _ => rfl⟩

section Quotient

variable [Algebra.FiniteType k H] {R : Type u} [CommRing R] [Algebra k R] {Z : Prestack k}
  {c : AffineCoaction k H R}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ BG}
  (hη : IsClassifyingStack k H η) (h : IsAffineQuotient η c ζ f) {V : Comod.{u, u, u} k H}
  {N : (QCoh BG : SSet.{u + 1}) _⦋0⦌}
  (hN : IsRepresentationClass η (inDegreeZero V) (sheafClass N))

include hη hN

/-- **Sections of the sheaf of a representation over the trivial torsor** are its vectors, functions
on the fibre of the quotient stack there are functions on `Spec R`, and maps to the structure sheaf
of the quotient stack are maps of representations. -/
theorem IsAffineQuotient.exists_linearForms :
    ∃ (t : V.carrier ≃ₗ[k]
        (CoarseFunctor.unitObject _ ⟶ (hoPull (trivialTorsorMap η)).obj (hoObj N)))
      (χ : End (CoarseFunctor.unitObject
        (strictPullback (trivialTorsorMap η) f h.leftFibrations_points)) ≃ₐ[k] R),
      ∀ α : (hoPull f).obj (hoObj N) ⟶ CoarseFunctor.unitObject Z, ∃ l : V ⟶ functionComodule c,
        ∀ n, χ (sectionImage α (strictPullback.condition (trivialTorsorMap η) f
          h.leftFibrations_points).symm (t n) ≫ eqToHom (hoPull_obj_unitObject _)) = l.1 n := by
  obtain ⟨s, hs, hN'⟩ := exists_hasComoduleValues hN
  obtain ⟨σ, hσ, hσs, x, y, E, hx, hy, hax, hpy, hE⟩ := h.exists_torsorSquare hη hs
  have hxR : IsOverResolution x (CommAlgCat.of k R) :=
    isOverResolution_of_map _ hax (isOverResolution_of_resolved hσ.1 _)
  obtain ⟨t, ht⟩ := exists_linearForm (strictPullback.condition (trivialTorsorMap η) f
    h.leftFibrations_points).symm hs.1 hσ.1 hσs E hpy hax hE hy hxR hN'
  obtain ⟨χ, hχ⟩ := exists_algEquiv_functionAt hx hxR
  exact ⟨t, χ, fun α => (ht α).imp fun l hl n => (hχ _).trans (hl n)⟩

/-- A representation on functions on `Spec R` gives a map to the structure sheaf of the quotient
stack that is injective on sections over the trivial torsor. -/
theorem IsAffineQuotient.exists_injective_sectionImage {φ : V ⟶ functionComodule c}
    (hφ : Function.Injective φ.1) :
    ∃ α : (hoPull f).obj (hoObj N) ⟶ CoarseFunctor.unitObject Z,
      Function.Injective (sectionImage α
        (strictPullback.condition (trivialTorsorMap η) f h.leftFibrations_points).symm) := by
  obtain ⟨C, hC, -⟩ := exists_isRepresentationClass hη
  obtain ⟨F, hF⟩ := exists_sheafClass_eq (C (inDegreeZero (functionComodule c)))
  replace hF : IsRepresentationClass η (inDegreeZero (functionComodule c)) (sheafClass F) :=
    hF ▸ hC _
  obtain ⟨θ, hθ⟩ := h.exists_functions hη hF
  obtain ⟨ψ, hψ⟩ := exists_injective_comp hη hφ hN hF
  refine ⟨(hoPull f).map ψ ≫ θ, fun t t' e => hψ ?_⟩
  have hb := bijective_sectionImage θ
    (strictPullback.condition (trivialTorsorMap η) f h.leftFibrations_points).symm
    (h.hasPointwisePushforward hη) (leftFibrations_dgPointsMap (trivialTorsorMap η)
      (pointSlice.leftFibrations_points BG (η.left.app _ (trivialTorsor k H))))
    (strictPullback.isPullback_dgPointsMap (trivialTorsorMap η) f h.leftFibrations_points).flip hθ
  exact hb.1 ((sectionImage_comp θ ψ _ t).symm.trans (e.trans (sectionImage_comp θ ψ _ t')))

/-- **Linear coordinates as sections.**  Let `V` be a finite-dimensional representation on functions
on `Spec R` through which every map from `V` to the functions on `Spec R` factors.  Its elements are
the images of the sections of its sheaf over the trivial torsor under a map to the structure sheaf
of the quotient stack. -/
theorem IsAffineQuotient.exists_linearSections [Module.Finite k V.carrier]
    {φ : V ⟶ functionComodule c} (hφ : Function.Injective φ.1)
    (hφ' : ∀ l : V ⟶ functionComodule c, ∃ s : V ⟶ V, s ≫ φ = l) :
    ∃ (α : (hoPull f).obj (hoObj N) ⟶ CoarseFunctor.unitObject Z)
      (t : V.carrier ≃ₗ[k]
        (CoarseFunctor.unitObject _ ⟶ (hoPull (trivialTorsorMap η)).obj (hoObj N)))
      (χ : End (CoarseFunctor.unitObject
        (strictPullback (trivialTorsorMap η) f h.leftFibrations_points)) ≃ₐ[k] R),
      ∀ n, χ (sectionImage α (strictPullback.condition (trivialTorsorMap η) f
        h.leftFibrations_points).symm (t n) ≫ eqToHom (hoPull_obj_unitObject _)) = φ.1 n := by
  obtain ⟨t, χ, ht⟩ := h.exists_linearForms hη hN
  obtain ⟨α, hα⟩ := h.exists_injective_sectionImage hη hN hφ
  obtain ⟨l, hl⟩ := ht α
  obtain ⟨s, rfl⟩ := hφ' l
  have hs : Function.Injective s.1 := fun n n' e => t.injective (hα
    ((cancel_mono (eqToHom (hoPull_obj_unitObject _))).1
      (χ.injective ((hl n).trans ((congrArg φ.1 e).trans (hl n').symm)))))
  let b := LinearEquiv.ofInjectiveEndo s.1 hs
  exact ⟨α, b.symm.trans t, χ, fun n =>
    (hl (b.symm n)).trans (congrArg φ.1 (b.apply_symm_apply n))⟩

end Quotient

end MainEquivalence
