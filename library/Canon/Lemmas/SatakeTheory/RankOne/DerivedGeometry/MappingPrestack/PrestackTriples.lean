import Canon.DerivedGeometry.ClassicalPoints
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceElements
import Canon.Lemmas.InfinityCat.NerveAdjunctionLocality
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.MappingPrestack.DiscreteTriples

/-!
# Triples of the points of a prestack in groupoids

Let `X` be a prestack in groupoids and `A` an algebra.  Pushing a point over `R` forward to
`R ⊗ A` is left adjoint to forgetting, from a point and a map from `A` to its algebra, the map.
So when the algebras of the points are flat over the ground ring, maps out of the pairs of a point
of `X` over animated algebras and an arrow out of `A` are maps out of the triples.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_pushforward_adjunction`
* `DerivedGeometry.ClassicalPrestack.isWeakEquivalence_precomp_constTriple_animatedPoints`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

open SatakeTheory.RankOne _root_.DerivedGeometry

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k)

/-- A map of algebras out of the algebra of the target of a morphism of points gives a unique
morphism of points. -/
theorem existsUnique_hom_of_fac {a b c : X.obj} (φ : a ⟶ b) (v : X.p.obj b ⟶ X.p.obj c)
    (g : a ⟶ c) (h : X.p.map g = X.p.map φ ≫ v) : ∃! χ : b ⟶ c, X.p.map χ = v ∧ φ ≫ χ = g := by
  have := X.isStronglyCocartesian φ
  have : X.p.IsHomLift (X.p.map φ ≫ v) g := h ▸ IsHomLift.map X.p g
  obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ := Functor.IsStronglyCocartesian.universal_property' (p := X.p)
    (f := X.p.map φ) (φ := φ) v g
  refine ⟨χ, ⟨(IsHomLift.eq_of_isHomLift X.p v χ).symm, hc⟩, fun χ' ⟨hχ', hc'⟩ ↦ hu χ' ⟨?_, hc'⟩⟩
  exact hχ' ▸ IsHomLift.map X.p χ'

variable (A : CommAlgCat.{u} k)

/-- **Pushing forward to tensor products is left adjoint to forgetting maps from `A`.** -/
theorem exists_pushforward_adjunction :
    ∃ (L : X.obj ⥤ ArrowsUnder X.p A) (adj : L ⊣ arrowsUnderπ X.p A), ∀ x,
      ∃ e : CommAlgCat.of k (X.p.obj x ⊗[k] A) ≅ X.p.obj (L.obj x).1,
        CommAlgCat.ofHom Algebra.TensorProduct.includeLeft ≫ e.hom = X.p.map (adj.unit.app x) ∧
          CommAlgCat.ofHom Algebra.TensorProduct.includeRight ≫ e.hom = (L.obj x).2.down := by
  have hpush : ∀ x : X.obj, ∃ (y : X.obj) (φ : x ⟶ y)
      (e : CommAlgCat.of k (X.p.obj x ⊗[k] A) ≅ X.p.obj y),
      CommAlgCat.ofHom Algebra.TensorProduct.includeLeft ≫ e.hom = X.p.map φ := by
    intro x
    obtain ⟨y, φ, hφ⟩ := X.exists_lift x (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft :
      X.p.obj x ⟶ CommAlgCat.of k (X.p.obj x ⊗[k] A))
    refine ⟨y, φ, eqToIso (IsHomLift.codomain_eq X.p
      (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft :
        X.p.obj x ⟶ CommAlgCat.of k (X.p.obj x ⊗[k] A)) φ).symm, ?_⟩
    rw [IsHomLift.fac' X.p (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft :
      X.p.obj x ⟶ CommAlgCat.of k (X.p.obj x ⊗[k] A)) φ]
    simp
  choose y φ e he using hpush
  let ι : ∀ x, A ⟶ X.p.obj (y x) := fun x ↦
    CommAlgCat.ofHom Algebra.TensorProduct.includeRight ≫ (e x).hom
  let o : X.obj → ArrowsUnder X.p A := fun x ↦ ⟨y x, ⟨ι x⟩⟩
  have hbij : ∀ x z, Function.Bijective
      fun f : o x ⟶ z ↦ (φ x ≫ f.1 : x ⟶ (arrowsUnderπ X.p A).obj z) := by
    refine fun x z ↦ ⟨fun f f' h ↦ ?_, fun g ↦ ?_⟩
    · have hι : ∀ f : o x ⟶ z, ι x ≫ X.p.map f.1 = z.2.down := fun f ↦ congrArg ULift.down f.2
      have h₂ : (e x).hom ≫ X.p.map f.1 = (e x).hom ≫ X.p.map f'.1 := by
        refine CommAlgCat.hom_ext (Algebra.TensorProduct.ext ?_ ?_)
        · have h₁ : X.p.map (φ x) ≫ X.p.map f.1 = X.p.map (φ x) ≫ X.p.map f'.1 := by
            rw [← X.p.map_comp, ← X.p.map_comp]
            exact congrArg X.p.map h
          rw [← he, Category.assoc, Category.assoc] at h₁
          exact congrArg CommAlgCat.Hom.hom h₁
        · have h₁ : ι x ≫ X.p.map f.1 = ι x ≫ X.p.map f'.1 := (hι f).trans (hι f').symm
          simp only [ι, Category.assoc] at h₁
          exact congrArg CommAlgCat.Hom.hom h₁
      refine CategoryOfElements.ext _ _ _ ?_
      exact (X.existsUnique_hom_of_fac (φ x) _ (φ x ≫ f.1) (X.p.map_comp _ _)).unique
        ⟨rfl, rfl⟩ ⟨((cancel_epi (e x).hom).1 h₂).symm, h.symm⟩
    · let gl : X.p.obj x →ₐ[k] X.p.obj z.1 := (X.p.map g).hom
      let gr : A →ₐ[k] X.p.obj z.1 := z.2.down.hom
      let d : CommAlgCat.of k (X.p.obj x ⊗[k] A) ⟶ X.p.obj z.1 := CommAlgCat.ofHom
        (Algebra.TensorProduct.lift gl gr fun _ _ ↦ Commute.all _ _)
      have hd₁ : CommAlgCat.ofHom Algebra.TensorProduct.includeLeft ≫ d = X.p.map g :=
        CommAlgCat.hom_ext (Algebra.TensorProduct.lift_comp_includeLeft gl gr fun _ _ ↦ Commute.all
          _ _)
      have hd₂ : CommAlgCat.ofHom Algebra.TensorProduct.includeRight ≫ d = z.2.down :=
        CommAlgCat.hom_ext (Algebra.TensorProduct.lift_comp_includeRight gl gr fun _ _ ↦ Commute.all
          _ _)
      obtain ⟨χ, ⟨hχ, hc⟩, -⟩ := X.existsUnique_hom_of_fac (φ x) ((e x).inv ≫ d) g
        (by rw [← he, Category.assoc, Iso.hom_inv_id_assoc]; exact hd₁.symm)
      refine ⟨CategoryOfElements.homMk (o x) z χ (ULift.ext _ _ ?_), hc⟩
      change ι x ≫ X.p.map χ = z.2.down
      rw [hχ]
      simp only [ι, Category.assoc, Iso.hom_inv_id_assoc, hd₂]
  let E : ∀ x z, (o x ⟶ z) ≃ (x ⟶ (arrowsUnderπ X.p A).obj z) :=
    fun x z ↦ Equiv.ofBijective _ (hbij x z)
  have hE : ∀ x (z z' : ArrowsUnder X.p A) (g : z ⟶ z') (h : o x ⟶ z),
      E x z' (h ≫ g) = E x z h ≫ (arrowsUnderπ X.p A).map g :=
    fun x z z' g h ↦ (Category.assoc (φ x) h.1 g.1).symm
  refine ⟨_, Adjunction.adjunctionOfEquivLeft E hE, fun x ↦ ⟨e x, ?_, rfl⟩⟩
  rw [he]
  refine congrArg X.p.map ?_
  simp only [Adjunction.adjunctionOfEquivLeft, Adjunction.mkOfHomEquiv_unit_app]
  exact (Category.comp_id (φ x)).symm

variable [Algebra ℚ k]

/-- **Maps out of pairs of points of a prestack in groupoids are maps out of triples.** -/
theorem isWeakEquivalence_precomp_constTriple_animatedPoints
    (hE : InfinityCat.IsEquivalence (toAnimated k)) (hflat : ∀ x, Module.Flat k (X.p.obj x))
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : SSet.leftFibrations W.hom) :
    HigherCat.IsWeakEquivalence (mapOver.precomp (constTriple X.animatedPoints.hom
        (sliceEnd ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A))))
      (constTriple_hom _ _) W.hom) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨L, adj, hL⟩ := X.exists_pushforward_adjunction A
  let w := animatedAlgebras.ofAlgebraFunctor k
  let π := arrowsUnderπ X.p A
  let η : 𝟭 X.obj ⟶ L ⋙ π := adj.unit
  let ι : (Functor.const X.obj).obj A ⟶ (L ⋙ π) ⋙ X.p :=
    Functor.whiskerLeft L (arrowsUnderHom X.p A)
  refine isWeakEquivalence_precomp_constTriple_of_section X.p w η ι hW
    (isInitialOver_tripleOfNatTrans X.p η ι hE hflat hL) fun h ↦ ?_
  let z := sliceEnd (w.app (op ⦋0⦌) (nerveEquiv.symm A))
  let v := nerveMap (π ⋙ X.p) ≫ w
  have hpairs : slicePairs X.p w A ≫ pullback.snd _ z ≫ z = v :=
    (pullback.lift_snd_assoc _ _ _ _).trans (sliceOfNatTrans_end _ _ _)
  have hfac : nerveMap L ≫ slicePairs X.p w A = pairOfNatTrans X.p w ι := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, slicePairs_fst, pairOfNatTrans_fst]
      rfl
    · refine ((Category.assoc _ _ _).trans ((congrArg (nerveMap L ≫ ·)
        (pullback.lift_snd _ _ _)).trans ?_)).trans (pairOfNatTrans_snd X.p w ι).symm
      refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      rw [Category.assoc, sliceOfNatTrans, pullback.lift_snd, sliceOfNatTrans, pullback.lift_snd]
      refine toHomotopy_injective ?_
      rw [toHomotopy_comp, toHomotopy_toArrows, toHomotopy_toArrows, ← Category.assoc,
        whiskerRight_nerveMap_comp_nerveHomotopy]
  have hL' : HigherCat.IsWeakEquivalence (mapOver.precomp (nerveMap L)
      (rfl : nerveMap L ≫ v = _) W.hom) := by
    have := hW.kanComplex_mapOver v
    have := hW.kanComplex_mapOver (nerveMap L ≫ v)
    exact (SSet.isEquivalence_iff_isWeakEquivalence _).1
      ((SSet.isLocalAlong_iff_isEquivalence_precomp
        (Over.homMk (nerveMap L) rfl : Over.mk (nerveMap L ≫ v) ⟶ Over.mk v) W).1
          (isLocalAlong_nerveMap_of_adjunction adj v hW))
  have key := (isWeakEquivalence_precomp_slicePairs X.p w A (isFullyFaithful_ofAlgebraFunctor k)
    W hpairs).comp hL'
  rw [precomp_comp] at key
  have congr' : ∀ (f f' : nerve X.obj ⟶ _) {s s' : nerve X.obj ⟶ _}
      (hf : f ≫ pullback.snd (nerveMap X.p ≫ w) z ≫ z = s)
      (hf' : f' ≫ pullback.snd (nerveMap X.p ≫ w) z ≫ z = s'), f = f' →
      HigherCat.IsWeakEquivalence (mapOver.precomp f hf W.hom) →
      HigherCat.IsWeakEquivalence (mapOver.precomp f' hf' W.hom) := by
    rintro f f' s s' rfl rfl rfl
    exact id
  exact congr' _ _ _ _ hfac key

end SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack
