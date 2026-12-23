import Canon.Lemmas.ComplementaryLemmas.RelativeExt.HyperderivedFunctors
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.Criterion
import Canon.Lemmas.StatementNotions.WebsterWilliamson.RepresentedDerived
import Mathlib.CategoryTheory.ObjectProperty.Opposite
import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# Contravariant functors and distinguished triangles

A distinguished triangle of bounded below complexes is isomorphic to the triangle of a short exact
sequence. So a contravariant functor on the derived category keeps distinguished triangles, if it
takes short exact sequences of complexes to distinguished triangles. This holds for the right
derived functors of functors of two complexes that are exact on complexes of injective objects.

## Main results

* `WeightDuality.exists_op_distinguished`: the distinguished triangles of a contravariant functor.
* `WeightDuality.exists_rightDerived_distinguished`: the case of right derived functors.
* `WeightDuality.prop_of_triangEnvelope`: the values in a triangulated subcategory.
-/

open CategoryTheory DerivedCategory HomotopicalAlgebra Limits Opposite Pretriangulated ZeroObject
  WebsterWilliamson ComplementaryLemmas.CohomologicalFunctor

noncomputable section

namespace WeightDuality

section Triangulated

variable {T : Type*} [Category* T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- Two maps that are isomorphic to the first two maps of a distinguished triangle are the first two
maps of a distinguished triangle. -/
theorem exists_distinguished_of_iso {Δ : Triangle T} (hΔ : Δ ∈ distTriang T) {X Y Z : T} {f : X ⟶ Y}
    {g : Y ⟶ Z} (a : X ≅ Δ.obj₁) (b : Y ≅ Δ.obj₂) (c : Z ≅ Δ.obj₃)
    (hf : f ≫ b.hom = a.hom ≫ Δ.mor₁) (hg : g ≫ c.hom = b.hom ≫ Δ.mor₂) :
    ∃ δ, Triangle.mk f g δ ∈ distTriang T := by
  have h : (c.hom ≫ Δ.mor₃ ≫ a.inv⟦(1 : ℤ)⟧' ) ≫ a.hom⟦(1 : ℤ)⟧' = c.hom ≫ Δ.mor₃ := by simp
  exact ⟨_, isomorphic_distinguished _ hΔ _ (Triangle.isoMk _ _ a b c hf hg h)⟩

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {D : Cᵒᵖ ⥤ T}
  (hD : ∀ Δ ∈ distTriang C, ∃ δ,
    Triangle.mk (D.map Δ.mor₂.op) (D.map Δ.mor₁.op) δ ∈ distTriang T)
  (X : ObjectProperty T) [X.IsTriangulated] [X.IsClosedUnderIsomorphisms]

include hD

/-- Let a contravariant functor keep distinguished triangles. The objects with values in a
triangulated subcategory form a triangulated subcategory. -/
theorem isTriangulated_unop_inverseImage : (X.inverseImage D).unop.IsTriangulated := by
  have h₀ : IsZero (D.obj (op 0)) := by
    obtain ⟨δ, h⟩ := hD _ (contractible_distinguished (0 : C))
    exact (Triangle.isZero₁_iff_isIso₂ _ h).2 (inferInstanceAs (IsIso (D.map (𝟙 (0 : C)).op)))
  have h₁ (K : C) : X (D.obj (op (K⟦(1 : ℤ)⟧))) ↔ X (D.obj (op K)) := by
    obtain ⟨δ, h⟩ := hD _ (contractible_distinguished₂ K)
    exact ⟨fun h' ↦ X.ext_of_isTriangulatedClosed₃ _ h h' (X.prop_of_isZero h₀),
      X.ext_of_isTriangulatedClosed₁ _ h (X.prop_of_isZero h₀)⟩
  have h₂ (n : ℤ) (K : C) : X (D.obj (op (K⟦n⟧))) ↔ X (D.obj (op K)) := by
    have e (n : ℤ) : X (D.obj (op (K⟦n + 1⟧))) ↔ X (D.obj (op (K⟦n⟧))) :=
      (X.prop_iff_of_iso (D.mapIso ((shiftFunctorAdd C n 1).app K).symm.op)).trans (h₁ _)
    induction n with
    | zero => exact X.prop_iff_of_iso (D.mapIso ((shiftFunctorZero C ℤ).app K).symm.op)
    | succ n ih => exact (e n).trans ih
    | pred n ih => exact (e _).symm.trans (by rwa [sub_add_cancel])
  exact {
    exists_zero := ⟨0, isZero_zero C, X.prop_of_isZero h₀⟩
    isStableUnderShiftBy n := ⟨fun K ↦ (h₂ n K).2⟩
    toIsTriangulatedClosed₂ := .mk' fun Δ hΔ h₁ h₃ ↦
      let ⟨_, h⟩ := hD Δ hΔ
      X.ext_of_isTriangulatedClosed₂ _ h h₃ h₁ }

/-- If the values at some objects lie in a triangulated subcategory that is closed under direct
summands, so do the values at the objects that these objects generate. -/
theorem prop_of_triangEnvelope [X.IsStableUnderRetracts] {P : ObjectProperty C}
    (hP : ∀ K, P K → X (D.obj (op K))) {K : C} (hK : P.triangEnvelope K) : X (D.obj (op K)) :=
  have := isTriangulated_unop_inverseImage hD X
  have : (X.inverseImage D).unop.IsStableUnderRetracts := ⟨fun r ↦ X.prop_of_retract (r.op.map D)⟩
  (ObjectProperty.triangEnvelope_le_iff _ (Q := (X.inverseImage D).unop)).2 hP K hK

end Triangulated

section Derived

variable {A : Type*} [Category* A] [Abelian A]

/-- A short exact sequence of bounded below complexes with a given monomorphism. -/
theorem exists_shortExact_of_mono {K L : CochainComplex.Plus A} (i : K ⟶ L) [Mono i.hom] :
    ∃ (M : CochainComplex.Plus A) (p : L ⟶ M) (w : i ≫ p = 0),
      ((ShortComplex.mk i p w).map (CochainComplex.Plus.ι A)).ShortExact := by
  obtain ⟨n, hn⟩ := L.property
  have : (cokernel i.hom).IsStrictlyGE n := (CochainComplex.isStrictlyGE_iff _ _).2 fun j hj ↦
    .of_epi ((cokernel.π i.hom).f j) (L.obj.isZero_of_isStrictlyGE n j hj)
  exact ⟨⟨cokernel i.hom, n, this⟩, ObjectProperty.homMk (cokernel.π i.hom),
    ObjectProperty.hom_ext _ (cokernel.condition i.hom),
      { exact := ShortComplex.exact_cokernel i.hom
        mono_f := ‹_›
        epi_g := inferInstanceAs (Epi (cokernel.π i.hom)) }⟩

variable [HasDerivedCategory A]

/-- Let `P` be a class of bounded below complexes that is closed under direct summands. It is also
closed under direct summands in the derived category of all complexes. -/
instance (P : ObjectProperty (Plus A)) [P.IsStableUnderRetracts] :
    (P.map Plus.ι).IsStableUnderRetracts where
  of_retract {K _} r := by
    rintro ⟨L, hL, ⟨e⟩⟩
    let r' := r.trans (.ofIso e.symm)
    obtain ⟨n, hn⟩ := L.property
    have hK : K.IsGE n := (isGE_iff _ n).2 fun i hi ↦
      .of_mono (r'.map (homologyFunctor A i)).i ((isGE_iff _ n).1 hn i hi)
    exact ⟨⟨K, n, hK⟩, P.prop_of_retract ⟨ObjectProperty.homMk r'.i, ObjectProperty.homMk r'.r,
      ObjectProperty.hom_ext _ r'.retract⟩ hL, ⟨.refl _⟩⟩

variable [EnoughInjectives A]

open CochainComplex.Plus.modelCategoryQuillen in
/-- Every map in the derived category is a monomorphism of complexes, up to isomorphisms. -/
theorem exists_mono_iso {K L : Plus A} (f : K ⟶ L) :
    ∃ (K' L' : CochainComplex.Plus A) (i : K' ⟶ L') (a : Plus.Q.obj K' ≅ K) (b : Plus.Q.obj L' ≅ L),
      Mono i.hom ∧ Plus.Q.map i ≫ b.hom = a.hom ≫ f := by
  obtain ⟨⟨K₁, L₁, φ⟩, ⟨e⟩⟩ :=
    Functor.EssSurj.mem_essImage (F := (Plus.Qh (C := A)).mapArrow) (Arrow.mk f)
  obtain ⟨K₁, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective K₁
  obtain ⟨L₁, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective L₁
  obtain ⟨φ, rfl⟩ := (HomotopyCategory.Plus.quotient A).map_surjective φ
  let h := MorphismProperty.factorizationData (cofibrations (CochainComplex.Plus A))
    (trivialFibrations (CochainComplex.Plus A)) φ
  have : IsIso (Plus.Q.map h.p) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso A) h.p h.hp.2
  have h₁ : Plus.Q.map h.i ≫ Plus.Q.map h.p = Plus.Q.map φ := by
    rw [← Functor.map_comp, h.fac]
  exact ⟨K₁, h.Z, h.i, Arrow.leftFunc.mapIso e,
    asIso (Plus.Q.map h.p) ≪≫ Arrow.rightFunc.mapIso e, (CochainComplex.Plus.mono_iff _).1 h.hi,
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans e.hom.w.symm)⟩

/-- A contravariant functor that takes short exact sequences of bounded below complexes to
distinguished triangles keeps distinguished triangles. -/
theorem exists_op_distinguished {T : Type*} [Category* T] [HasZeroObject T] [HasShift T ℤ]
    [Preadditive T] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] {D : (Plus A)ᵒᵖ ⥤ T}
    (hD : ∀ S : ShortComplex (CochainComplex.Plus A),
      (S.map (CochainComplex.Plus.ι A)).ShortExact → ∃ δ,
        Triangle.mk (D.map (Plus.Q.map S.g).op) (D.map (Plus.Q.map S.f).op) δ ∈ distTriang T)
    {Δ : Triangle (Plus A)} (hΔ : Δ ∈ distTriang (Plus A)) :
    ∃ δ, Triangle.mk (D.map Δ.mor₂.op) (D.map Δ.mor₁.op) δ ∈ distTriang T := by
  obtain ⟨K, L, i, a, b, _, h⟩ := exists_mono_iso Δ.mor₁
  obtain ⟨M, p, w, hS⟩ := exists_shortExact_of_mono i
  obtain ⟨δ, hδ⟩ := hD _ hS
  let e := isoTriangleOfIso₁₂ _ _ (plusTriangle_distinguished hS) hΔ a b h
  exact exists_distinguished_of_iso hδ (D.mapIso (Triangle.π₃.mapIso e).op)
    (D.mapIso (Triangle.π₂.mapIso e).op) (D.mapIso (Triangle.π₁.mapIso e).op)
      ((D.map_comp _ _).symm.trans ((congrArg (fun f ↦ D.map f.op) e.hom.comm₂.symm).trans
        (D.map_comp _ _)))
      ((D.map_comp _ _).symm.trans ((congrArg (fun f ↦ D.map f.op) e.hom.comm₁.symm).trans
        (D.map_comp _ _)))

variable {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
  {H : (CochainComplex A ℤ)ᵒᵖ × CochainComplex A ℤ ⥤ CochainComplex B ℤ}
  {RF : (Plus A)ᵒᵖ × Plus A ⥤ DerivedCategory B}
  (α : (CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙ H ⋙ Q ⟶ derivedPairs A ⋙ RF)
  (hα : ∀ P, (∀ n, Injective (P.2.obj.X n)) → IsIso (α.app P))
  (hH : ∀ {S : ShortComplex (CochainComplex A ℤ)}, S.ShortExact → ∀ {I : CochainComplex A ℤ},
    (∀ n, Injective (I.X n)) → ∃ w, (ShortComplex.mk (H.map (Prod.mkHom S.g.op (𝟙 I)))
      (H.map (Prod.mkHom S.f.op (𝟙 I))) w).ShortExact)

include α hα hH

/-- Let `H` be a functor of two complexes that is exact in the first one, if the second one consists
of injective objects. Its right derived functor keeps distinguished triangles. -/
theorem exists_rightDerived_distinguished (L : Plus A) {Δ : Triangle (Plus A)}
    (hΔ : Δ ∈ distTriang (Plus A)) : ∃ δ, Triangle.mk (RF.map (Prod.mkHom Δ.mor₂.op (𝟙 L)))
      (RF.map (Prod.mkHom Δ.mor₁.op (𝟙 L))) δ ∈ distTriang _ := by
  refine exists_op_distinguished (D := (Functor.curry.obj RF).flip.obj L) (fun S hS ↦ ?_) hΔ
  obtain ⟨I, hI, ⟨e⟩⟩ := StatementNotions.WebsterWilliamson.exists_injective_iso A L
  obtain ⟨w, h⟩ := hH hS hI
  have (K : CochainComplex.Plus A) : IsIso (α.app (op K, I)) := hα (op K, I) hI
  let i (K : CochainComplex.Plus A) :
      RF.obj (op (Plus.Q.obj K), L) ≅ Q.obj (H.obj (op K.obj, I.obj)) :=
    RF.mapIso (Iso.prod (.refl _) e.symm) ≪≫ (asIso (α.app (op K, I))).symm
  have hi {K K' : CochainComplex.Plus A} (f : K ⟶ K') :
      RF.map (Prod.mkHom (Plus.Q.map f).op (𝟙 L)) ≫ (i K).hom =
        (i K').hom ≫ Q.map (H.map (Prod.mkHom f.hom.op (𝟙 I.obj))) := by
    have h₁ : Q.map (H.map (Prod.mkHom f.hom.op (𝟙 I.obj))) ≫ α.app (op K, I) =
        α.app (op K', I) ≫ RF.map (Prod.mkHom (Plus.Q.map f).op (Plus.Q.map (𝟙 I))) :=
      α.naturality (X := (op K', I)) (Y := (op K, I)) (Prod.mkHom f.op (𝟙 I))
    have h₂ : RF.map (Prod.mkHom (Plus.Q.map f).op (𝟙 L)) ≫ RF.map (Prod.mkHom (𝟙 _) e.inv) =
        RF.map (Prod.mkHom (𝟙 _) e.inv) ≫
          RF.map (Prod.mkHom (Plus.Q.map f).op (Plus.Q.map (𝟙 I))) := by
      rw [← RF.map_comp, ← RF.map_comp]
      congr 1
      ext <;> simp
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
      ((Category.assoc _ _ _).trans (Eq.trans (congrArg (RF.map (Prod.mkHom (𝟙 _) e.inv) ≫ ·) ?_)
        (Category.assoc _ _ _).symm)))
    exact (IsIso.comp_inv_eq _).2
      (((IsIso.eq_inv_comp _).2 h₁.symm).trans (Category.assoc _ _ _).symm)
  exact exists_distinguished_of_iso (triangleOfSES_distinguished h) (i S.X₃) (i S.X₂) (i S.X₁)
    (hi S.g) (hi S.f)

end Derived

end WeightDuality
