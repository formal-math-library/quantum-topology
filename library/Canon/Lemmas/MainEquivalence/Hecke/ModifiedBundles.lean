import Canon.Lemmas.MainEquivalence.Hecke.LoopFamily
import Canon.Lemmas.MainEquivalence.Hecke.ModificationClass

/-!
# Prestacks of modifications of a bundle

Let the points of a prestack in groupoids over reduced algebras be the modifications of a bundle on
the curve at a moving point, and let the bundle have a section on the disc at this point.  Then the
points whose class is that of a loop are the pairs of a point of the parameters and a loop.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 1.4.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsModifications`: the points are the modifications.
* `SatakeTheory.MainEquivalence.IsModifications.naturalClass`: their classes.
* `SatakeTheory.MainEquivalence.IsModifications.isLoopFamily`: the pairs.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (valueAt valueAt_comp restrictPoints restrictPointsι)
open SatakeTheory.OpenWindow

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

section Points

variable [IsSeparated X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  (W : ClassicalPrestack k) (P : BunPoint X G) {I : Type u} [Fintype I]
  (y : I → (testScheme P.algebra ⟶ X))

/-- The points of a prestack in groupoids are the *modifications* of a bundle on the curve at some
points, over reduced algebras. -/
structure IsModifications (M : ∀ w : W.obj, Modification (W.p.obj w) y P.torsor) : Prop where
  isPush {w w' : W.obj} (f : w ⟶ w') : (M w).IsPush (W.p.map f).hom (M w')
  existsUnique_hom {w w' : W.obj} (g : W.p.obj w ⟶ W.p.obj w') (hg : (M w).IsPush g.hom (M w')) :
    ∃! f : w ⟶ w', W.p.map f = g
  exists_point {A : CommAlgCat.{u} k} (hA : IsReduced A) (N : Modification A y P.torsor) :
    ∃ (w : W.obj) (e : W.p.obj w = A), (M w).IsPush (eqToHom e).hom N

end Points

section Loops

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {W : ClassicalPrestack k} (c : NaturalClass H W)

/-- The class is that of a loop. -/
def hasLoop : ObjectProperty W.obj := fun a => ∃ g, loopTorsorClass k H (W.p.obj a) g = c.cls a

theorem hasLoop_of_hom {a b : W.obj} (f : a ⟶ b) : hasLoop c a → hasLoop c b := fun ⟨g, hg⟩ =>
  ⟨_, ((OneLabel.map_loopTorsorClass _ g).symm.trans (congrArg _ hg)).trans (c.map_cls f)⟩

/-- The points whose class is that of a loop. -/
abbrev loopPart : ClassicalPrestack k := restrictPoints W (hasLoop c) (hasLoop_of_hom c)

end Loops

namespace IsModifications

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {W : ClassicalPrestack k} {P : BunPoint X (hopfGroup k H)} {x : testScheme P.algebra ⟶ X}
  {I : Type u} [Fintype I] [Nonempty I] {y : I → (testScheme P.algebra ⟶ X)}
  {M : ∀ w : W.obj, Modification (W.p.obj w) y P.torsor} (h : IsModifications W P y M)
  (hy : ∀ i, y i = x) (σ : PointSection P x)
  {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V)

/-- **The classes of the modifications** in the affine Grassmannian. -/
def naturalClass : NaturalClass H W where
  cls w := σ.modificationClass hy hV hs hx (M w)
  map_cls f := σ.map_modificationClass hy hV hs hx (h.isPush f)

/-- The parameters of a modification. -/
abbrev param (M : ∀ w : W.obj, Modification (W.p.obj w) y P.torsor) (w : W.obj) :
    testScheme (W.p.obj w) ⟶ testScheme P.algebra :=
  testHom (CommAlgCat.ofHom (M w).map : P.algebra ⟶ W.p.obj w)

variable [Algebra.FinitePresentation k H]

/-- **Maps of points are the maps of algebras that take one pair to the other.** -/
theorem existsUnique_hom_of_class {a b : W.obj} (g : W.p.obj a ⟶ W.p.obj b)
    (h₁ : testHom g ≫ param M a = param M b)
    (h₂ : (torsorGrassmannian (hopfGroup k H)).map g ((h.naturalClass hy σ hV hs hx).cls a) =
      (h.naturalClass hy σ hV hs hx).cls b) : ∃! f : a ⟶ b, W.p.map f = g := by
  rw [param, ← PuncturedDiscData.testHom_comp] at h₁
  exact h.existsUnique_hom g ((σ.isPush_iff hy hV hs hx).2
    ⟨algHomEquivSpec.injective (Over.OverMorphism.ext (congrArg Over.Hom.left h₁)), h₂⟩)

/-- **Every pair of parameters and a class occurs.** -/
theorem exists_point_of_class {A : CommAlgCat.{u} k} (hA : IsReduced A)
    (z : testScheme A ⟶ testScheme P.algebra) (c : (torsorGrassmannian (hopfGroup k H)).obj A) :
    ∃ (w : W.obj) (g : A ⟶ W.p.obj w), IsIso g ∧ testHom g ≫ z = param M w ∧
      (torsorGrassmannian (hopfGroup k H)).map g c = (h.naturalClass hy σ hV hs hx).cls w := by
  obtain ⟨φ, rfl⟩ := algHomEquivSpec.surjective z
  obtain ⟨T, t, hT⟩ := σ.exists_modification hy hV hs hx φ c
  obtain ⟨w, rfl, hw⟩ := h.exists_point hA ⟨φ, T, t⟩
  obtain ⟨h₁, h₂⟩ := (σ.isPush_iff hy hV hs hx).1 hw
  refine ⟨w, 𝟙 _, inferInstance, ?_, ?_⟩
  · have h₃ : φ = (M w).map := h₁.symm.trans (AlgHom.id_comp _)
    refine (congrArg (testHom (𝟙 (W.p.obj w)) ≫ ·) ?_).trans
      ((PuncturedDiscData.testHom_comp _ _).symm.trans (congrArg testHom (Category.comp_id _)))
    exact Over.OverMorphism.ext (h₃ ▸ rfl)
  · rw [eqToHom_refl, Functor.map_id_apply] at h₂
    rw [Functor.map_id_apply]
    exact (h₂.trans hT).symm

variable {π : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor
    ((Scheme.schemePoints (.of k)).obj (testScheme P.algebra))).toBasedCategory}
  (hπ : ∀ w, valueAt π w = param M w)

include hπ in
/-- **The modifications whose class is that of a loop** are the pairs of a point of the parameters
and a loop. -/
theorem isLoopFamily : IsLoopFamily
    ((restrictPointsι W _ (hasLoop_of_hom (h.naturalClass hy σ hV hs hx))).comp π)
    ((h.naturalClass hy σ hV hs hx).restrict (hasLoop_of_hom _)) := by
  have hv (a : (loopPart (h.naturalClass hy σ hV hs hx)).obj) :
      valueAt ((restrictPointsι W _ (hasLoop_of_hom (h.naturalClass hy σ hV hs hx))).comp π) a =
        param M a.obj :=
    (valueAt_comp _ _ a).trans ((Functor.map_id_apply _ _ _).trans (hπ a.obj))
  refine ⟨fun a => a.property, fun {a b} g _ h₁ h₂ => ?_, fun {R} z g p hR => ?_⟩
  · obtain ⟨f, hf, hu⟩ := h.existsUnique_hom_of_class hy σ hV hs hx (a := a.obj) (b := b.obj) g
      ((congrArg (testHom g ≫ ·) (hv a)).symm.trans (h₁.trans (hv b))) h₂
    exact ⟨ObjectProperty.homMk f, hf, fun f' hf' => ObjectProperty.hom_ext _ (hu _ hf')⟩
  · obtain ⟨w, φ, hφ, h₁, h₂⟩ := h.exists_point_of_class hy σ hV hs hx hR z
      (loopTorsorClass k H R g)
    let b : (loopPart (h.naturalClass hy σ hV hs hx)).obj :=
      ⟨w, _, (OneLabel.map_loopTorsorClass φ g).symm.trans h₂⟩
    refine ⟨b, φ, .of_bijective (ConcreteCategory.bijective_of_isIso φ),
      ⟨PrimeSpectrum.comap (inv φ).hom.toRingHom p, ?_⟩, h₁.trans (hv b).symm, h₂⟩
    have e : (inv φ).hom.toRingHom.comp φ.hom.toRingHom = RingHom.id R :=
      congrArg (fun g : R ⟶ R => g.hom.toRingHom) (IsIso.hom_inv_id φ)
    exact congrArg (PrimeSpectrum.comap · p) e

end IsModifications

end SatakeTheory.MainEquivalence

end
