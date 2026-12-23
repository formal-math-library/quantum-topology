import Canon.Lemmas.LanglandsTheory.Hecke.CurveRootTarget
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ClassifiedAdjointable
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.Closed

/-!
# Universal left adjoints for morphisms with closed images

Let a morphism of prestacks in groupoids be fully faithful into points over reduced algebras.  Then
its de Rham map is universally left adjointable if finitely many functions decide which points are
images, and also if its slices are closed in ind-projective functors.

## Main definitions

* `MainEquivalence.HasClosedSlice U v`: the slice of `U` at `v` is closed in an ind-projective
  functor.

## Main results

* `MainEquivalence.isUniversallyLeftAdjointable_of_equations`
* `MainEquivalence.HasClosedSlice.isUniversallyLeftAdjointable_sliceMap`
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap toFunctor deRhamMap)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open LanglandsTheory.Kashiwara (cutOut_avoiding_of_isReduced)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {C D : ClassicalPrestack k}

/-- **Embeddings with equations for their images** are universally left adjointable. -/
theorem isUniversallyLeftAdjointable_of_equations (U : C.toBasedCategory ⥤ᵇ D.toBasedCategory)
    (hU : ∀ a b : C.obj, IsReduced (C.p.obj b) →
      Function.Bijective (U.map : (a ⟶ b) → (U.obj a ⟶ U.obj b)))
    (h : ∀ a : D.obj, IsReduced (D.p.obj a) → ∃ t : Finset (D.p.obj a), ∀ (b : D.obj) (φ : a ⟶ b),
      IsReduced (D.p.obj b) →
        ((∃ w, Nonempty (U.obj w ⟶ b)) ↔ ∀ r ∈ t, (D.p.map φ).hom r = 0)) :
    IsUniversallyLeftAdjointable (deRhamMap U) :=
  (cutOut_avoiding_of_isReduced (S := {b | ∃ w, Nonempty (U.obj w ⟶ b)})
    (fun φ ⟨w, ⟨m⟩⟩ => ⟨w, ⟨m ≫ φ⟩⟩) h).isUniversallyLeftAdjointable_deRhamMap U
      (fun w _ => ⟨w, ⟨𝟙 _⟩⟩) hU fun _ hb _ => hb

/-- The slice at a point maps to an ind-projective functor over the algebra of the point, and
finitely many functions decide which elements come from the slice. -/
def HasClosedSlice (U : C.toBasedCategory ⥤ᵇ D.toBasedCategory) (v : D.obj) : Prop :=
  ∃ (F : CommAlgCat.{u} k ⥤ Type (u + 1))
    (p : F ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj
      ((algSpec (CommRingCat.of k)).obj (op (D.p.obj v))) ⋙ uliftFunctor.{u + 1})
    (c : ∀ w : (sliceTotal U v).obj, F.obj ((sliceTotal U v).p.obj w)),
    IsIndProjectiveOnAlgebras.{u, u + 1} (k := CommRingCat.of k) (F := F) p ∧
      (∀ {w w' : (sliceTotal U v).obj} (φ : w ⟶ w'),
        F.map ((sliceTotal U v).p.map φ) (c w) = c w') ∧
      (∀ w : (sliceTotal U v).obj,
        (coyonedaIsoSchemePoints (D.p.obj v)).inv.app _ (p.app _ (c w)).down =
          D.p.map w.2 ≫ eqToHom (U.w_obj w.1)) ∧
      ∀ A : CommAlgCat.{u} k, IsReduced A → ∀ a : F.obj A, ∃ t : Finset A,
        ∀ (B : CommAlgCat.{u} k) (g : A ⟶ B), IsReduced B →
          ((∃ (w : (sliceTotal U v).obj) (m : (sliceTotal U v).p.obj w ⟶ B),
            F.map m (c w) = F.map g a) ↔ ∀ r ∈ t, g.hom r = 0)

/-- **Closed slices** are universally left adjointable. -/
theorem HasClosedSlice.isUniversallyLeftAdjointable_sliceMap
    {U : C.toBasedCategory ⥤ᵇ D.toBasedCategory} {v : D.obj} (h : HasClosedSlice U v)
    (hU : ∀ a b : C.obj, IsReduced (C.p.obj b) →
      Function.Bijective (U.map : (a ⟶ b) → (U.obj a ⟶ U.obj b)))
    (hv : Algebra.FiniteType k (D.p.obj v)) (hv' : IsReduced (D.p.obj v)) :
    IsUniversallyLeftAdjointable (deRhamMap (sliceMap U v)) := by
  obtain ⟨F, p, c, hp, hc, hcp, hF⟩ := h
  obtain ⟨G, π, θ, hnat, hπ, hG, -⟩ := exists_points_of_isIndProjectiveOnAlgebras hv hv' p hp
  have key {A B : CommAlgCat.{u} k} (g : A ⟶ B) (a : F.obj A) (b : F.obj B) :
      G.map g (θ A a) = θ B b ↔ F.map g a = b := by
    rw [← hnat, (θ B).injective.eq_iff]
  have hmap {a b : C.obj} (f : a ⟶ b) : D.p.map (U.map f) =
      eqToHom (U.w_obj a) ≫ C.p.map f ≫ eqToHom (U.w_obj b).symm := Functor.congr_hom U.w f
  have hcπ (w : (sliceTotal U v).obj) : π.app _ (θ _ (c w)) =
      D.p.map w.2 ≫ eqToHom (U.w_obj w.1) := (hπ _ _).trans (hcp w)
  let Φ : (sliceTotal U v).toBasedCategory ⥤ᵇ (ofFunctor G).toBasedCategory :=
    toFunctor (fun w => θ _ (c w)) fun φ => (key _ _ _).2 (hc φ)
  have hΦ : IsUniversallyLeftAdjointable (deRhamMap Φ) := by
    refine isUniversallyLeftAdjointable_of_equations Φ
      (fun w w' hw' => ⟨fun φ ψ h => ?_, fun η => ?_⟩) fun a ha => ?_
    · have h' : C.p.map φ.1 = C.p.map ψ.1 := congrArg Subtype.val h
      refine CategoryOfElements.ext _ _ _ ((hU w.1 w'.1 hw').1
        (LanglandsTheory.Hecke.point_ext_of_comp w.2 ?_ (φ.2.trans ψ.2.symm)))
      rw [hmap, hmap, h']
    · let m : C.p.obj w.1 ⟶ C.p.obj w'.1 := η.1
      have h₁ : (D.p.map w.2 ≫ eqToHom (U.w_obj w.1)) ≫ m =
          D.p.map w'.2 ≫ eqToHom (U.w_obj w'.1) :=
        (congrArg (· ≫ m) (hcπ w)).symm.trans ((NatTrans.naturality_apply π m _).symm.trans
          ((congrArg (π.app _) η.2).trans (hcπ w')))
      obtain ⟨χ, ⟨hχ, hχ'⟩, -⟩ := ClassicalPrestack.existsUnique_factor D w.2 w'.2
        (eqToHom (U.w_obj w.1) ≫ m ≫ eqToHom (U.w_obj w'.1).symm)
          (by simpa using congrArg (· ≫ eqToHom (U.w_obj w'.1).symm) h₁)
      obtain ⟨f, rfl⟩ := (hU w.1 w'.1 hw').2 χ
      have hc {A A' B B' : CommAlgCat.{u} k} {g g' : A ⟶ B} (e : A' = A) (e' : B = B')
          (h : eqToHom e ≫ g ≫ eqToHom e' = eqToHom e ≫ g' ≫ eqToHom e') : g = g' := by
        subst e e'
        simpa using h
      exact ⟨CategoryOfElements.homMk w w' f hχ', CategoryOfElements.ext _ _ _
        (hc _ _ ((hmap f).symm.trans hχ))⟩
    · obtain ⟨A, a⟩ := a
      obtain ⟨a, rfl⟩ := (θ A).surjective a
      obtain ⟨t, ht⟩ := hF A ha a
      refine ⟨t, fun ⟨B, b⟩ φ hb => Iff.trans ?_ (ht B φ.1 hb)⟩
      obtain ⟨b, rfl⟩ := (θ B).surjective b
      have hφ : F.map φ.1 a = b := (key _ _ _).1 φ.2
      refine exists_congr fun w => ⟨fun ⟨m⟩ => ⟨m.1, ((key _ _ _).1 m.2).trans hφ.symm⟩,
        fun ⟨m, hm⟩ => ⟨CategoryOfElements.homMk _ _ m ((key _ _ _).2 (hm.trans hφ))⟩⟩
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) :=
    (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have e : (sliceMap U v).comp (sliceToPoints v) = Φ.comp (ofFunctorMap π) := by
    refine ClassicalPrestack.ext_of_valueAt fun w => ?_
    refine (ClassicalPrestack.valueAt_comp _ _ w).trans ?_
    refine (congrArg _ (valueAt_sliceToPoints v _)).trans ((hcp w).symm.trans ?_)
    change _ = (coyoneda.obj (op (D.p.obj v))).map (𝟙 _) (π.app _ (θ _ (c w)))
    rw [CategoryTheory.Functor.map_id]
    exact (hπ _ _).symm
  have h : IsUniversallyLeftAdjointable (deRhamMap ((sliceMap U v).comp (sliceToPoints v))) := by
    rw [e, deRhamMap_comp']
    exact .comp (fun A t => hΦ.isLeftAdjointableAt_field _) hG
  rw [deRhamMap_comp'] at h
  exact h.of_square (Prestack.isPointwiseEquivalence_id _)
    (isPointwiseEquivalence_deRhamMap_sliceToPoints v) (Category.id_comp _).symm

end MainEquivalence

end
