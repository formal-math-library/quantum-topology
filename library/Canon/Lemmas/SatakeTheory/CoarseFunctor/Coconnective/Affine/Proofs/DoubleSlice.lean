import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.HeckeClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ClassifiedStages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.HeckeAt

/-!
# Chains between two families of bundles

Let one Hecke colour act at constant points with affine complement.  The chains with roots whose
first and last bundle come from two given families over algebras of finite type are an increasing
union of affine parts.

## Main definitions

* `SatakeTheory.CoarseFunctor.doubleSlice`: the chains between two families.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_affineStages_doubleSlice`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke DerivedGeometry
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Morphisms over one map of algebras that agree after a morphism agree. -/
theorem hom_ext_of_comp {k : Type u} [CommRing k] {V : ClassicalPrestack k} {t a b : V.obj}
    (m : t ⟶ a) {f g : a ⟶ b} (h : m ≫ f = m ≫ g) (hp : V.p.map f = V.p.map g) : f = g :=
  (V.existsUnique_factor m (m ≫ f) (V.p.map f) (V.p.map_comp m f).symm).unique ⟨rfl, rfl⟩
    ⟨hp.symm, h.symm⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type u} [Fintype ι]
  {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {x : ULift.{u} (Fin ρ.tgt.size) → (testScheme (.of k k) ⟶ X)}

variable (x) in
/-- **The chains between two families of bundles** with roots at constant points. -/
abbrev doubleSlice (s t : (squareRootGerbe L).obj) : ClassicalPrestack k :=
  sliceTotal ((ClassicalPrestack.elementsProj (heckeAt L ρ x)
    ((firstBundle L ρ x).toFunctor ⋙ coyoneda.obj (op s))).comp (lastBundle L ρ x)) t

variable {s t : (squareRootGerbe L).obj}

/-- The chain of a chain between two families. -/
abbrev sliceChain (z : (doubleSlice x s t).obj) : (rootedCurveFibre L ρ).obj := z.1.1.1

/-- The map of the first bundle. -/
abbrev sliceFirst (z : (doubleSlice x s t).obj) :
    s ⟶ (rootFunctor L (GlobalCut.start ρ)).obj (sliceChain z) := z.1.2

/-- The map of the last bundle. -/
abbrev sliceLast (z : (doubleSlice x s t).obj) :
    t ⟶ (rootFunctor L (finish ρ)).obj (sliceChain z) := z.2

/-- The modification. -/
abbrev slicePoint (h : IsStep l) (z : (doubleSlice x s t).obj) :
    HeckePoint X (hopfGroup k H) ι :=
  (stepFunctor X H h).obj ((forgetCurveRoots L ρ).obj (sliceChain z))

omit [IsAlgClosed k] in
/-- The bundle with root at a cut lies over the algebra of the chain. -/
theorem map_rootFunctor (D : GlobalCut ρ) {a b : (rootedCurveFibre L ρ).obj} (χ : a ⟶ b) :
    (squareRootGerbe L).p.map ((rootFunctor L D).map χ) = (rootedCurveFibre L ρ).p.map χ :=
  congrArg (fun m => (bunStack X (hopfGroup k H)).p.map m) (rootHom_point χ D)

omit [Fintype ι] in
/-- Morphisms of chains by which one colour acts are determined by those of both bundles. -/
theorem hom_ext_rootFunctor (h : IsStep l) {a b : (rootedCurveFibre L ρ).obj} {χ χ' : a ⟶ b}
    (r₀ : rootHom χ (GlobalCut.start ρ) = rootHom χ' (GlobalCut.start ρ))
    (r₁ : rootHom χ (finish ρ) = rootHom χ' (finish ρ)) : χ = χ' := by
  have b : (cutFunctor (GlobalCut.start ρ)).map ((forgetCurveRoots L ρ).map χ) =
      (cutFunctor (GlobalCut.start ρ)).map ((forgetCurveRoots L ρ).map χ') :=
    (rootHom_point χ _).symm.trans ((congrArg SquareRootPoint.Hom.point r₀).trans
      (rootHom_point χ' _))
  refine hom_ext_rootHom (Subtype.ext (chainHom_ext_cut
    ((hom_operation _).trans (hom_operation _).symm)
    (congrArg Subtype.val (cutAt_lift ((forgetCurveRoots L ρ).map χ) (GlobalCut.start ρ))).le
    (congrArg Subtype.val (cutAt_lift ((forgetCurveRoots L ρ).map χ') (GlobalCut.start ρ))).le
    b)) fun D => ?_
  rcases h.eq_start_or_eq_finish D with rfl | rfl
  exacts [r₀, r₁]

omit [Fintype ι] in
/-- Morphisms of chains between two families are determined by their maps of algebras. -/
theorem hom_ext_doubleSlice (h : IsStep l) {z z' : (doubleSlice x s t).obj} {φ φ' : z ⟶ z'}
    (e : (doubleSlice x s t).p.map φ = (doubleSlice x s t).p.map φ') : φ = φ' := by
  have e' (D : GlobalCut ρ) :=
    (map_rootFunctor D φ.1.1.1).trans (Eq.trans e (map_rootFunctor D φ'.1.1.1).symm)
  exact CategoryOfElements.ext _ _ _ (CategoryOfElements.ext _ _ _ (CategoryOfElements.ext _ _ _
    (hom_ext_rootFunctor h
      (hom_ext_of_comp (sliceFirst z) (φ.1.2.trans φ'.1.2.symm) (e' _))
      (hom_ext_of_comp (sliceLast z) (φ.2.trans φ'.2.symm) (e' _)))))

omit [IsAlgClosed k] in
/-- The points of a chain at constant points are constant. -/
theorem points_heckeAt (a : (heckeAt L ρ x).obj) (j : Fin ρ.tgt.size) :
    a.1.1.chain.points (labelAt ((forgetCurveRoots L ρ).obj a.1) j) =
      groundTuple x a.1.1.chain.algebra ⟨j⟩ :=
  (congrFun a.2.2 ⟨j⟩).symm.trans (congrArg (· ≫ x ⟨j⟩) (hom_ground_ext _ _))

/-- A morphism of modifications with maps of roots over it is that of chains at constant points. -/
theorem exists_chain_hom (h : IsStep l) {a b : (heckeAt L ρ x).obj}
    (ψ : (stepFunctor X H h).obj ((forgetCurveRoots L ρ).obj a.1) ⟶
      (stepFunctor X H h).obj ((forgetCurveRoots L ρ).obj b.1))
    (m₀ : (rootFunctor L (GlobalCut.start ρ)).obj a.1 ⟶ (rootFunctor L (GlobalCut.start ρ)).obj b.1)
    (m₁ : (rootFunctor L (finish ρ)).obj a.1 ⟶ (rootFunctor L (finish ρ)).obj b.1)
    (h₀ : m₀.point = (heckeSource X (hopfGroup k H) ι).map ψ)
    (h₁ : m₁.point = (heckeModified X (hopfGroup k H) ι).map ψ) :
    ∃ χ : a ⟶ b, rootHom χ.1 (GlobalCut.start ρ) = m₀ ∧ rootHom χ.1 (finish ρ) = m₁ := by
  let τ : (tupleFunctor X (hopfGroup k H) ρ).obj ((forgetCurveRoots L ρ).obj a.1) ⟶
      (tupleFunctor X (hopfGroup k H) ρ).obj ((forgetCurveRoots L ρ).obj b.1) :=
    ⟨HeckePoint.Hom.map ψ, funext fun i => (congrArg (testHom (HeckePoint.Hom.map ψ) ≫ ·)
      (points_heckeAt a i.down)).trans ((testHom_groundTuple x _ _).trans
        (points_heckeAt b i.down).symm)⟩
  obtain ⟨χ, hχ⟩ := (full_chainRoots L h).map_surjective (X := a.1) (Y := b.1)
    ⟨⟨⟨ψ, m₁, (Category.comp_id _).trans (h₁.symm.trans (Category.id_comp _).symm)⟩, m₀,
      (Category.comp_id _).trans (h₀.symm.trans (Category.id_comp _).symm)⟩, τ,
      (Category.comp_id _).trans (Eq.trans (CategoryOfElements.ext _ _ _ (by exact rfl))
        (Category.id_comp _).symm)⟩
  have e := congrArg ClassicalPrestack.FiberProductPoint.Hom.fst hχ
  exact ⟨⟨χ, CategoryOfElements.ext _ _ _ (CommAlgCat.hom_ext (Subsingleton.elim _ _))⟩,
    congrArg ClassicalPrestack.FiberProductPoint.Hom.snd e,
    congrArg (fun m => ClassicalPrestack.FiberProductPoint.Hom.snd
      (ClassicalPrestack.FiberProductPoint.Hom.fst m)) e⟩

/-- **Maps of modifications between the families** are those of chains. -/
theorem exists_sliceHom (h : IsStep l) {z z' : (doubleSlice x s t).obj}
    (ψ : slicePoint h z ⟶ slicePoint h z')
    (h₀ : (sliceFirst z).point ≫ (heckeSource X (hopfGroup k H) ι).map ψ = (sliceFirst z').point)
    (h₁ : (sliceLast z).point ≫ (heckeModified X (hopfGroup k H) ι).map ψ = (sliceLast z').point) :
    ∃ φ : z ⟶ z', (doubleSlice x s t).p.map φ = HeckePoint.Hom.map ψ := by
  obtain ⟨m₀, ⟨hm₀, hm₀'⟩, -⟩ := ClassicalPrestack.existsUnique_factor _ (sliceFirst z)
    (sliceFirst z') (HeckePoint.Hom.map ψ) (congrArg (bunStack X (hopfGroup k H)).p.map h₀)
  obtain ⟨m₁, ⟨hm₁, hm₁'⟩, -⟩ := ClassicalPrestack.existsUnique_factor _ (sliceLast z)
    (sliceLast z') (HeckePoint.Hom.map ψ) (congrArg (bunStack X (hopfGroup k H)).p.map h₁)
  obtain ⟨χ, hχ₀, hχ₁⟩ := exists_chain_hom h ψ m₀ m₁
    (hom_ext_of_comp (V := bunStack X (hopfGroup k H)) (sliceFirst z).point
      ((congrArg SquareRootPoint.Hom.point hm₀').trans h₀.symm) hm₀)
    (hom_ext_of_comp (V := bunStack X (hopfGroup k H)) (sliceLast z).point
      ((congrArg SquareRootPoint.Hom.point hm₁').trans h₁.symm) hm₁)
  exact ⟨⟨⟨χ, (congrArg (sliceFirst z ≫ ·) hχ₀).trans hm₀'⟩,
    (congrArg (sliceLast z ≫ ·) hχ₁).trans hm₁'⟩, (map_rootFunctor _ χ.1).symm.trans
      ((congrArg (squareRootGerbe L).p.map hχ₀).trans hm₀)⟩

omit [IsAlgClosed k] in
/-- The bundles of the modification of a chain are those at its ends. -/
theorem map_stepFunctor (h : IsStep l) {a b : (curveFibre X (hopfGroup k H) ρ).obj} (χ : a ⟶ b) :
    (heckeSource X (hopfGroup k H) ι).map ((stepFunctor X H h).map χ) =
      (cutFunctor (GlobalCut.start ρ)).map χ ∧
    (heckeModified X (hopfGroup k H) ι).map ((stepFunctor X H h).map χ) =
      (cutFunctor (finish ρ)).map χ :=
  ⟨rfl, rfl⟩

omit [IsAlgClosed k] in
/-- Maps of chains between families keep the maps of the families. -/
theorem slicePoint_comp (h : IsStep l) {z z' : (doubleSlice x s t).obj} (φ : z ⟶ z') :
    (sliceFirst z).point ≫ (heckeSource X (hopfGroup k H) ι).map ((stepFunctor X H h).map
        ((forgetCurveRoots L ρ).map φ.1.1.1)) = (sliceFirst z').point ∧
      (sliceLast z).point ≫ (heckeModified X (hopfGroup k H) ι).map ((stepFunctor X H h).map
        ((forgetCurveRoots L ρ).map φ.1.1.1)) = (sliceLast z').point := by
  rw [(map_stepFunctor h _).1, (map_stepFunctor h _).2, ← rootHom_point φ.1.1.1,
    ← rootHom_point φ.1.1.1]
  exact ⟨congrArg SquareRootPoint.Hom.point φ.1.2, congrArg SquareRootPoint.Hom.point φ.2⟩

/-- **The chains between two families at constant points** with affine complement are an increasing
union of affine parts. -/
theorem nonempty_affineStages_doubleSlice [Algebra.FinitePresentation k H] (h : IsStep l)
    (x : ULift.{u} (Fin ρ.tgt.size) → (testScheme (.of k k) ⟶ X))
    [IsAffine (graphsComplement fun i => x ⟨l i⟩).left] (s t : (squareRootGerbe L).obj)
    [Algebra.FiniteType k ((squareRootGerbe L).p.obj s)]
    [Algebra.FiniteType k ((squareRootGerbe L).p.obj t)] :
    Nonempty (AffineStages (doubleSlice x s t)) := by
  have : Algebra.FiniteType k (BunPoint.algebra s.point) :=
    inferInstanceAs (Algebra.FiniteType k ((squareRootGerbe L).p.obj s))
  have : Algebra.FiniteType k (BunPoint.algebra t.point) :=
    inferInstanceAs (Algebra.FiniteType k ((squareRootGerbe L).p.obj t))
  obtain ⟨F, cl, hF, h₁, h₂, h₃⟩ := exists_heckeClasses (fun i => x ⟨l i⟩) s.point t.point
  have hw (z : (doubleSlice x s t).obj) (i : ι) : (slicePoint h z).points i = _ :=
    points_heckeAt z.1.1 (l i)
  refine nonempty_affineStages_of_classified (F := F) (c := fun z => cl (slicePoint h z) (hw z)
    (sliceFirst z).point (sliceLast z).point) ?_ ?_ hF ?_
  · intro z z' φ
    have q := slicePoint_comp h φ
    exact (h₁ _ (hw z) (hw z') _ _).trans (congrArg₂ (cl _ (hw z')) q.1 q.2)
  · intro z z' e _ hz
    obtain ⟨ψ, hψ, m, n⟩ := h₂ (eqToHom e) (hw z) (hw z') _ _ _ _ hz
    obtain ⟨φ, hφ⟩ := exists_sliceHom h ψ m n
    exact ⟨φ, hφ.trans hψ, fun φ' h' => hom_ext_doubleSlice h (h'.trans (hφ.trans hψ).symm)⟩
  · intro A _ a
    obtain ⟨S, T, β, m, n, ha⟩ := h₃ a
    obtain ⟨b, e, g, n₀, n₁, hg, hx, e₀, e₁⟩ := exists_rootedChain L h
      (fun j => groundTuple x A ⟨j⟩) β s t m n
    let b' : (heckeAt L ρ x).obj := ⟨b, ⟨CommAlgCat.ofHom (Algebra.ofId k _), funext fun j =>
      ((hx j.down).trans (testHom_groundTuple x _ _)).symm⟩⟩
    refine ⟨⟨⟨b', n₀⟩, n₁⟩, e.symm, ?_⟩
    have key := h₁ g (fun _ => rfl) (hw ⟨⟨b', n₀⟩, n₁⟩) m n
    have q : F.map (eqToHom e) a = _ := (congrArg₂ (fun g' a' => F.map g' a') hg.symm ha.symm).trans
      (key.trans (congrArg₂ (cl _ (hw ⟨⟨b', n₀⟩, n₁⟩)) e₀.symm e₁.symm))
    refine (congrArg (F.map (eqToHom e.symm)) q.symm).trans ?_
    rw [← Functor.map_comp_apply, eqToHom_trans, eqToHom_refl, Functor.map_id_apply]

end SatakeTheory.CoarseFunctor
