import Canon.ClassicalLanglands.BunStack
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting

/-!
# Reduced coproducts

The coproduct of two points of a prestack is the universal point under both of them. Its restriction
to its algebra modulo the nilradical is the universal such point over a reduced algebra.

## Main results

* `DerivedGeometry.ClassicalPrestack.existsUnique_comp_eq_of_ker_le`: closed immersions of points.
* `DerivedGeometry.ClassicalPrestack.exists_reduced_coproduct`
* `ClassicalLanglands.BunPoint.exists_reduced_coproduct`: bundles.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {a b y : X.obj}

/-- Maps of points that vanish where a surjection does factor uniquely through it. -/
theorem existsUnique_comp_eq_of_ker_le {m : a ⟶ b} (hm : Function.Surjective (X.p.map m).hom)
    {z : X.obj} {f : a ⟶ z} (hf : RingHom.ker (X.p.map m).hom ≤ RingHom.ker (X.p.map f).hom) :
    ∃! f' : b ⟶ z, m ≫ f' = f := by
  obtain ⟨f', -, hf'⟩ := X.exists_factor m f (CommAlgCat.ofHom (AlgHom.liftOfSurjective _ hm _ hf))
    (CommAlgCat.hom_ext (AlgHom.ext fun y ↦ (AlgHom.liftOfSurjective_apply _ hm _ hf y).symm))
  refine ⟨f', hf', fun g hg ↦ X.hom_ext_of_factor m (CommAlgCat.hom_ext (AlgHom.ext fun y ↦ ?_))
    (hg.trans hf'.symm)⟩
  obtain ⟨y, rfl⟩ := hm y
  simpa using congrArg (fun f ↦ (X.p.map f).hom y) (hg.trans hf'.symm)

/-- **Reduced coproducts**: the largest reduced part of a coproduct of points. -/
theorem exists_reduced_coproduct (u : a ⟶ y) (v : b ⟶ y)
    (hy : ∀ {z : X.obj} (f : a ⟶ z) (g : b ⟶ z), ∃! r, u ≫ r = f ∧ v ≫ r = g) :
    ∃ (y' : X.obj) (u' : a ⟶ y') (v' : b ⟶ y'), IsReduced (X.p.obj y') ∧
      (Algebra.FiniteType k (X.p.obj y) → Algebra.FiniteType k (X.p.obj y')) ∧
      ringKrullDim (X.p.obj y') ≤ ringKrullDim (X.p.obj y) ∧
      ∀ {z : X.obj} (f : a ⟶ z) (g : b ⟶ z), IsReduced (X.p.obj z) →
        ∃! r, u' ≫ r = f ∧ v' ≫ r = g := by
  let N := nilradical (X.p.obj y)
  obtain ⟨y', l, e, hl⟩ := X.exists_lift_iso y (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k N))
  let e' := CommAlgCat.algEquivOfIso e
  have hx (x) : (X.p.map l).hom x = e' (Ideal.Quotient.mk N x) := congrArg (fun f ↦ f.hom x) hl
  have hs : Function.Surjective (X.p.map l).hom := fun x ↦ by
    obtain ⟨x', h⟩ := Ideal.Quotient.mk_surjective (e'.symm x)
    exact ⟨x', (hx x').trans (h ▸ e'.apply_symm_apply x)⟩
  have hk (x) (h : (X.p.map l).hom x = 0) : IsNilpotent x :=
    mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1
      (e'.injective ((hx x).symm.trans (h.trans (map_zero e').symm))))
  have hred : IsReduced (X.p.obj y') :=
    have := (Ideal.isRadical_iff_quotient_reduced N).1 (Ideal.radical_isRadical _)
    isReduced_of_injective e'.symm e'.symm.injective
  refine ⟨y', u ≫ l, v ≫ l, hred, fun h ↦ .of_surjective (X.p.map l).hom hs,
    ringKrullDim_le_of_surjective _ hs, fun {z} f g hz ↦ ?_⟩
  obtain ⟨r, ⟨hr, hr'⟩, hu⟩ := hy f g
  obtain ⟨r', hr₁, hu'⟩ := existsUnique_comp_eq_of_ker_le (f := r) hs
    fun x hx ↦ ((hk x hx).map (X.p.map r).hom).eq_zero
  refine ⟨r', ⟨?_, ?_⟩, fun r'' ⟨h, h'⟩ ↦ hu' _ (hu _ ⟨?_, ?_⟩)⟩
  · rw [Category.assoc, hr₁, hr]
  · rw [Category.assoc, hr₁, hr']
  · rw [← Category.assoc, h]
  · rw [← Category.assoc, h']

end DerivedGeometry.ClassicalPrestack

namespace ClassicalLanglands

/-- **Reduced coproducts of bundles.** -/
theorem BunPoint.exists_reduced_coproduct {k : CommRingCat.{u}}
    {X G : Over (AlgebraicGeometry.Spec k)} [GrpObj G] {a b y : BunPoint X G} (u : a ⟶ y)
    (v : b ⟶ y)
    (hy : ∀ {z : BunPoint X G} (f : a ⟶ z) (g : b ⟶ z), ∃! r, u ≫ r = f ∧ v ≫ r = g) :
    ∃ (y' : BunPoint X G) (u' : a ⟶ y') (v' : b ⟶ y'), IsReduced y'.algebra ∧
      (Algebra.FiniteType k y.algebra → Algebra.FiniteType k y'.algebra) ∧
      ringKrullDim y'.algebra ≤ ringKrullDim y.algebra ∧
      ∀ {z : BunPoint X G} (f : a ⟶ z) (g : b ⟶ z), IsReduced z.algebra →
        ∃! r, u' ≫ r = f ∧ v' ≫ r = g :=
  DerivedGeometry.ClassicalPrestack.exists_reduced_coproduct (X := bunStack X G) u v hy

end ClassicalLanglands

end
