import Canon.Lemmas.Algebra.Homology.AcyclicAmplitude
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.Homology.ConeFunctor

/-!
# Derived functors that are kernels of maps of exact functors

Let `u : U ⟶ V` be a map of exact functors between abelian categories that is surjective on
injective objects. Then the derived functor of its kernel is the cone of `u`, moved by one degree.

## Main definitions and results

* `CochainComplex.kernelToCone`: the kernel of a map of complexes, moved by one degree, maps to
  the cone, by a quasi-isomorphism if the map is surjective.
* `DerivedCategory.coneDerived`: the cone of a map of exact functors.
* `DerivedCategory.nonempty_kInjectiveDerived_shift_iso`: the derived functor of the kernel.
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits

namespace CochainComplex

open HomComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The kernel of a map of complexes, moved by one degree, maps to the cone. -/
def kernelToCone (S : ShortComplex (CochainComplex C ℤ)) : S.X₁⟦(1 : ℤ)⟧ ⟶ mappingCone S.g :=
  mappingCone.lift S.g (-(Cocycle.ofHom S.f).leftShift 1 1 (zero_add 1)) 0 (by
    simp only [δ_zero, zero_add, Cocycle.coe_neg, Cocycle.leftShift_coe, Cocycle.ofHom_coe,
      Cochain.neg_comp, ← Cochain.leftShift_comp_zero_cochain, ← Cochain.ofHom_comp, S.zero,
      Cochain.ofHom_zero, Cochain.leftShift_zero, neg_zero])

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem kernelToCone_f (S : ShortComplex (CochainComplex C ℤ)) (n : ℤ) :
    (kernelToCone S).f n =
      S.f.f (n + 1) ≫ (mappingCone.inl S.g).v (n + 1) n (by lia) := by
  rw [kernelToCone, mappingCone.lift_f _ _ _ _ n (n + 1) rfl]
  simp [Cochain.leftShift_v _ 1 1 (zero_add 1) n (n + 1) rfl (n + 1) (by lia),
    shiftFunctorObjXIso]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- It is natural. -/
theorem kernelToCone_naturality {S S' : ShortComplex (CochainComplex C ℤ)} (φ : S ⟶ S') :
    φ.τ₁⟦(1 : ℤ)⟧' ≫ kernelToCone S' =
      kernelToCone S ≫ mappingCone.map S.g S'.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm := by
  ext n
  have h : φ.τ₁.f (n + 1) ≫ S'.f.f (n + 1) = S.f.f (n + 1) ≫ φ.τ₂.f (n + 1) := by
    simp only [← HomologicalComplex.comp_f, φ.comm₁₂]
  simp [kernelToCone_f, mappingCone.map, reassoc_of% h]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- **If the map is surjective, its kernel, moved by one degree, is the cone.** -/
theorem quasiIso_kernelToCone {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) :
    QuasiIso (kernelToCone S) := by
  have := mappingCone.quasiIso_descShortComplex hS
  have h : kernelToCone S = (mappingCone.rotateHomotopyEquiv S.f).hom ≫
      mappingCone.map (mappingCone.inr S.f) S.g (𝟙 _) (mappingCone.descShortComplex S)
        (by simp) := by
    ext n
    rw [kernelToCone_f]
    simp [mappingCone.rotateHomotopyEquiv, mappingCone.map,
      mappingCone.lift_f _ _ _ _ n (n + 1) rfl,
      Cochain.leftShift_v _ 1 1 (zero_add 1) n (n + 1) rfl (n + 1) (by lia),
      Cochain.leftShift_v _ 1 0 (neg_add_cancel 1) n n (add_zero n) (n + 1) (by lia),
      shiftFunctorObjXIso]
  have := DerivedCategory.quasiIso_mappingCone_map (mappingCone.inr S.f) S.g (𝟙 _)
    (mappingCone.descShortComplex S) (by simp)
  rw [h]
  infer_instance

end CochainComplex

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  {U V : B ⥤ A} [U.Additive] [V.Additive]

/-- The cone of a map of functors, on complexes. -/
abbrev coneComplexes (u : U ⟶ V) : CochainComplex B ℤ ⥤ CochainComplex A ℤ :=
  CochainComplex.coneFunctor (NatTrans.mapHomologicalComplex u (ComplexShape.up ℤ))

section Kernel

variable {u : U ⟶ V} {G : B ⥤ A} [G.Additive] {ι : G ⟶ U} (w : ι ≫ u = 0)

/-- The kernel and the map, on complexes. -/
def kernelComplexes (K : CochainComplex B ℤ) : ShortComplex (CochainComplex A ℤ) :=
  ShortComplex.mk ((NatTrans.mapHomologicalComplex ι (ComplexShape.up ℤ)).app K)
    ((NatTrans.mapHomologicalComplex u (ComplexShape.up ℤ)).app K)
    (HomologicalComplex.hom_ext _ _ fun n => NatTrans.congr_app w (K.X n))

/-- The kernel, moved by one degree, maps to the cone. -/
def kernelToConeComplexes :
    G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ shiftFunctor _ (1 : ℤ) ⟶ coneComplexes u where
  app K := CochainComplex.kernelToCone (kernelComplexes w K)
  naturality K L f := CochainComplex.kernelToCone_naturality
    (S := kernelComplexes w K) (S' := kernelComplexes w L)
    { τ₁ := (G.mapHomologicalComplex _).map f
      τ₂ := (U.mapHomologicalComplex _).map f
      τ₃ := (V.mapHomologicalComplex _).map f
      comm₁₂ := (NatTrans.mapHomologicalComplex ι _).naturality f
      comm₂₃ := (NatTrans.mapHomologicalComplex u _).naturality f }

/-- On complexes of objects where the map is surjective the kernel is the cone. -/
theorem quasiIso_kernelToConeComplexes_app {K : CochainComplex B ℤ} (hK : ∀ n, (ShortComplex.mk
    (ι.app (K.X n)) (u.app (K.X n)) (NatTrans.congr_app w (K.X n))).ShortExact) :
    QuasiIso ((kernelToConeComplexes w).app K) :=
  CochainComplex.quasiIso_kernelToCone
    (HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => hK n)

end Kernel

variable [PreservesFiniteLimits U] [PreservesFiniteColimits U] [PreservesFiniteLimits V]
  [PreservesFiniteColimits V] (u : U ⟶ V)

/-- The cone of a map of exact functors keeps quasi-isomorphisms. -/
theorem quasiIso_coneComplexes_map {K L : CochainComplex B ℤ} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso ((coneComplexes u).map f) :=
  have : QuasiIso ((U.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := inferInstance
  have : QuasiIso ((V.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := inferInstance
  quasiIso_mappingCone_map _ _ _ _ ((NatTrans.mapHomologicalComplex u _).naturality f).symm

variable [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B]

/-- **The cone of a map of exact functors**, on derived categories. -/
def coneDerived : DerivedCategory B ⥤ DerivedCategory A :=
  Localization.lift (W := HomologicalComplex.quasiIso B (ComplexShape.up ℤ))
    (coneComplexes u ⋙ Q) (fun _ _ f (_ : QuasiIso f) =>
      (isIso_Q_map_iff_quasiIso (C := A) _).2 (quasiIso_coneComplexes_map u f)) Q

/-- It is the cone on complexes. -/
def coneDerivedFactors : Q ⋙ coneDerived u ≅ coneComplexes u ⋙ Q :=
  Localization.fac _ _ _

variable {u} in
/-- **The derived functor of the kernel of a map of exact functors** that is surjective on injective
objects is the cone of this map, moved by one degree. -/
theorem nonempty_kInjectiveDerived_shift_iso [IsGrothendieckAbelian.{v'} B]
    [(Qh (C := B)).IsLeftAdjoint] {G : B ⥤ A} [G.Additive] {ι : G ⟶ U} (w : ι ≫ u = 0)
    (h : ∀ I : B, Injective I → (ShortComplex.mk (ι.app I) (u.app I)
      (NatTrans.congr_app w I)).ShortExact) :
    Nonempty (kInjectiveDerived G ⋙ shiftFunctor _ (1 : ℤ) ≅ coneDerived u) := by
  obtain ⟨R, η, hR⟩ := CochainComplex.exists_functorial_kInjective_resolution.{v'} B
  let ηQ : Q ⟶ R ⋙ Q := Functor.whiskerRight η Q
  have : ∀ K, IsIso (ηQ.app K) := fun K => (isIso_Q_map_iff_quasiIso (C := B) _).2 (hR K).2.1
  have : IsIso ηQ := NatIso.isIso_of_isIso_app _
  let t := Functor.whiskerLeft R (toKInjectiveDerived G)
  have : ∀ K, IsIso (t.app K) := fun K =>
    have := (hR K).2.2.1
    isIso_toKInjectiveDerived_app_of_isKInjective G (R.obj K)
  have : IsIso t := NatIso.isIso_of_isIso_app _
  let c : R ⋙ (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ shiftFunctor _ (1 : ℤ)) ⋙ Q ⟶
      R ⋙ coneComplexes u ⋙ Q :=
    Functor.whiskerLeft R (Functor.whiskerRight (kernelToConeComplexes w) Q)
  have : ∀ K, IsIso (c.app K) := fun K => (isIso_Q_map_iff_quasiIso (C := A) _).2
    (quasiIso_kernelToConeComplexes_app w fun n => h _ ((hR K).2.2.2 n))
  have : IsIso c := NatIso.isIso_of_isIso_app _
  let e : coneComplexes u ⋙ Q ⟶ R ⋙ coneComplexes u ⋙ Q :=
    Functor.whiskerRight η (coneComplexes u ⋙ Q)
  have : ∀ K, IsIso (e.app K) := fun K => (isIso_Q_map_iff_quasiIso (C := A) _).2
    (have := (hR K).2.1; quasiIso_coneComplexes_map u (η.app K))
  have : IsIso e := NatIso.isIso_of_isIso_app _
  let i : Q ⋙ kInjectiveDerived G ⋙ shiftFunctor _ (1 : ℤ) ≅ Q ⋙ coneDerived u :=
    Functor.isoWhiskerRight (asIso ηQ) (kInjectiveDerived G ⋙ shiftFunctor _ (1 : ℤ)) ≪≫
      Functor.isoWhiskerRight (asIso t).symm (shiftFunctor _ (1 : ℤ)) ≪≫
      Functor.isoWhiskerLeft (R ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ))
        (Q.commShiftIso (1 : ℤ)).symm ≪≫ asIso c ≪≫ (asIso e).symm ≪≫ (coneDerivedFactors u).symm
  exact ⟨Localization.liftNatIso Q (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)) _ _ _ _ i⟩

end DerivedCategory

end
