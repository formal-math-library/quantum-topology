import Canon.Lemmas.LanglandsTheory.Spherical.SectionMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.Proofs.ActionHoms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.Proofs.SliceReaches
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Inverses

/-!
# Maps of chains under a bundle with a section on the disc

Let one Hecke colour act at a rational point, and let a bundle have a section over the disc at this
point.  Two chains under the bundle give points of the affine Grassmannian at the point.  A map of
these points together with a map of the first bundles under the given one is that of one map of
chains.

## Main results

* `SatakeTheory.CoarseFunctor.DiscSection.comp_hom_eq_of_frame`: maps that keep the sections.
* `SatakeTheory.CoarseFunctor.existsUnique_map_prodLift`: maps of chains under the bundle.
* `SatakeTheory.CoarseFunctor.isPointEquivalence_slice`: the slice of the Hecke stack is the product
  of the slice of the stack of bundles and the affine Grassmannian.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral InfinityCat DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open AlgebraicGeometry.SchemeTorsor (MapOver)
open DerivedGeometry.ClassicalPrestack (prodLift)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori

namespace SatakeTheory.CoarseFunctor

namespace DiscSection

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {x : testScheme (CommAlgCat.of k k) ⟶ X} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {P : BunPoint X G} (σ : DiscSection x P)
  {D : PuncturedDiscData X}
  {φ : P.algebra ⟶ D.algebra} (h : ∀ q ∈ D.points, q = constPoint x D.algebra)
  {N : SchemeTorsor G (testScheme (functionsFunctor.obj D))}
  {b : testScheme (functionsFunctor.obj D) ⟶ X ⊗ testScheme P.algebra}
  (T : MapOver b N P.torsor) (hb : IsDiscToCurve D φ b)
  {D' : PuncturedDiscData X} {φ' : P.algebra ⟶ D'.algebra}
  (h' : ∀ q ∈ D'.points, q = constPoint x D'.algebra)
  {N' : SchemeTorsor G (testScheme (functionsFunctor.obj D'))}
  {b' : testScheme (functionsFunctor.obj D') ⟶ X ⊗ testScheme P.algebra}
  (T' : MapOver b' N' P.torsor) (hb' : IsDiscToCurve D' φ' b') {f : D ⟶ D'}
  (τ : MapOver (functionsTestHom X f) N' N)

/-- **A map of bundles on discs that keeps the sections** lies over the bundle on the curve. -/
theorem comp_hom_eq_of_frame (hφ : φ ≫ f.map = φ')
    (hτ : σ.frame h' T' hb' ≫ τ.hom = functionsTestHom X f ≫ σ.frame h T hb) :
    τ.hom ≫ T.hom = T'.hom := by
  have e : functionsTestHom X f ≫ b = b' :=
    discToCurve_eq (hφ ▸ hb.functionsTestHom_comp f) hb'
  refine congrArg MapOver.hom (mapOver_ext_of_section (m := τ.compOver T e) (m' := T')
    (σ.frame h' T' hb') (σ.frame_proj h' T' hb') ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.hom) hτ).trans ?_)
  rw [Category.assoc, frame_hom, frame_hom, ← Category.assoc,
    ChainPoint.functionsTestHom_comp _ _ (discAtHom φ' h') hφ]

end DiscSection

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {x : ULift.{u} (Fin (mapOperation (colourAction.{u + 1} 0 e)).tgt.size) →
    (testScheme (CommAlgCat.of k k) ⟶ X)}
  {b : (squareRootGerbe L).obj} (σ : DiscSection (x ⟨e 0⟩) ((squareRootGerbeProj L).obj b))
  {z z' : (sliceTotal (firstBundle L (mapOperation (colourAction.{u + 1} 0 e)) x) b).obj}

/-- A map of points of the Grassmannian over the given maps of algebras lies over the bundle. -/
theorem startMap_comp_startMapOver (γ : fibrePoint hG σ z ⟶ fibrePoint hG σ z')
    (hφ : (((squareRootGerbeProj L).map z.2).map ≫ (crossDisc hG z.1.1).chain.map) ≫
        ChainPoint.Hom.map (RootedChainPoint.Hom.chain γ.hom) =
      ((squareRootGerbeProj L).map z'.2).map ≫ (crossDisc hG z'.1.1).chain.map) :
    (RootedGrassmannianPoint.startMap γ.hom).hom ≫ (startMapOver hG z.2).hom =
      (startMapOver hG z'.2).hom :=
  σ.comp_hom_eq_of_frame (D := (colourDisc hG z.1.1).point.chain.discOn Set.univ)
    (fun _ hq => eq_constPoint_of_mem hG z.1 hq) (startMapOver hG z.2)
    (isDiscToCurve_startMapOver hG z.2)
    (D' := (colourDisc hG z'.1.1).point.chain.discOn Set.univ)
    (fun _ hq => eq_constPoint_of_mem hG z'.1 hq) (startMapOver hG z'.2)
    (isDiscToCurve_startMapOver hG z'.2) (RootedGrassmannianPoint.startMap γ.hom) hφ γ.frame_eq

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The algebra map of a map of first bundles. -/
theorem map_rootFunctor_map {a a' : (actionFibre L e).obj} (ψ : a ⟶ a') :
    ((squareRootGerbeProj L).map ((rootFunctor L (GlobalCut.start _)).map ψ)).map =
      GlobalChain.Hom.map (RootedGlobalChain.Hom.chain ψ.1) :=
  congrArg BunPoint.Hom.map (RootedGlobalChain.Hom.root_point ψ.1
    (cutAt_lift ((forgetCurveRoots L _).map ψ)
      (GlobalCut.start (mapOperation (colourAction.{u + 1} 0 e)))))

section Equivalence

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))

/-- **Maps of chains under a bundle** are maps of algebras with maps of points of the
Grassmannian. -/
theorem existsUnique_map_prodLift
    (M : (ClassicalPrestack.prodLift (sliceMap (firstBundle L _ x) b)
        (toGrassmannianFibre hG σ hH hL)).obj z ⟶
      (ClassicalPrestack.prodLift (sliceMap (firstBundle L _ x) b)
        (toGrassmannianFibre hG σ hH hL)).obj z') :
    ∃! φ : z ⟶ z', (ClassicalPrestack.prodLift (sliceMap (firstBundle L _ x) b)
      (toGrassmannianFibre hG σ hH hL)).map φ = M := by
  let p : (firstBundle L _ x).obj z.1 ⟶ (firstBundle L _ x).obj z'.1 := M.fst.1
  have hp : z.2 ≫ p = z'.2 := M.fst.2
  let γ : fibrePoint hG σ z ⟶ fibrePoint hG σ z' := M.snd.hom.hom
  let φ : z.1.1.1.chain.algebra ⟶ z'.1.1.1.chain.algebra := ((squareRootGerbeProj L).map p).map
  have hm : ((squareRootGerbeProj L).map z.2).map ≫ φ = ((squareRootGerbeProj L).map z'.2).map :=
    congrArg (fun q => ((squareRootGerbeProj L).map q).map) hp
  have hφ : φ ≫ (crossDisc hG z'.1.1).chain.map = (crossDisc hG z.1.1).chain.map ≫
      ChainPoint.Hom.map (RootedChainPoint.Hom.chain γ.hom) := by
    obtain ⟨h, hh⟩ := exists_map_crossDisc hG z.1.1
    obtain ⟨h', hh'⟩ := exists_map_crossDisc hG z'.1.1
    rw [hh, hh']
    exact M.w
  have hφ' : (((squareRootGerbeProj L).map z.2).map ≫ (crossDisc hG z.1.1).chain.map) ≫
        ChainPoint.Hom.map (RootedChainPoint.Hom.chain γ.hom) =
      ((squareRootGerbeProj L).map z'.2).map ≫ (crossDisc hG z'.1.1).chain.map :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hφ.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hm)))
  have hpts (i) : z'.1.1.1.chain.points (labelAt ((forgetCurveRoots L _).obj z'.1.1) i) =
      testHom φ ≫ z.1.1.1.chain.points (labelAt ((forgetCurveRoots L _).obj z.1.1) i) := by
    have h : testHom z.1.2.1 ≫ x ⟨i⟩ = z.1.1.1.chain.points
      (labelAt ((forgetCurveRoots L _).obj z.1.1) i) := congrFun z.1.2.2 ⟨i⟩
    have h' : testHom z'.1.2.1 ≫ x ⟨i⟩ = z'.1.1.1.chain.points
      (labelAt ((forgetCurveRoots L _).obj z'.1.1) i) := congrFun z'.1.2.2 ⟨i⟩
    refine h'.symm.trans (Eq.trans (Eq.trans ?_ (Category.assoc _ _ _))
      (congrArg (testHom φ ≫ ·) h))
    exact congrArg (· ≫ x ⟨i⟩) ((congrArg testHom (CommAlgCat.hom_ext
      (Subsingleton.elim _ _))).trans (PuncturedDiscData.testHom_comp _ _))
  obtain ⟨ψ, ⟨hψ, hψ'⟩, hu⟩ := existsUnique_actionHom hG z.2 z'.2 γ.hom γ.operation_eq φ hm hφ hpts
    _ (startMap_comp_startMapOver hG σ γ hφ')
  have hψφ : GlobalChain.Hom.map (RootedGlobalChain.Hom.chain ψ.1) = φ := by
    have h : GlobalChain.Hom.map (RootedGlobalChain.Hom.chain ψ.1) ≫
        (crossDisc hG z'.1.1).chain.map = (crossDisc hG z.1.1).chain.map ≫
          ChainPoint.Hom.map (RootedChainPoint.Hom.chain (discHom hG ψ)) :=
      congrArg (fun x => x.map) (crossDisc_chain_naturality hG ψ)
    obtain ⟨h', hh'⟩ := exists_map_crossDisc hG z'.1.1
    have hi : Mono (crossDisc hG z'.1.1).chain.map := hh' ▸ inferInstance
    exact hi.right_cancellation _ _ (h.trans ((congrArg (fun g : (colourDisc hG z.1.1).point ⟶ _ =>
      (crossDisc hG z.1.1).chain.map ≫ ChainPoint.Hom.map (RootedChainPoint.Hom.chain g))
        hψ').trans hφ.symm))
  have hψp : (rootFunctor L (GlobalCut.start _)).map ψ = p :=
    ((squareRootGerbe L).existsUnique_factor z.2 z'.2 φ hm).unique
      ⟨(map_rootFunctor_map ψ).trans hψφ, hψ⟩ ⟨rfl, hp⟩
  refine ⟨⟨⟨ψ, Subtype.ext (CommAlgCat.hom_ext (Subsingleton.elim _ _))⟩, hψ⟩,
    ClassicalPrestack.FiberProductPoint.Hom.ext (CategoryOfElements.ext _ _ _ hψp)
      (ObjectProperty.hom_ext _ <| ObjectProperty.hom_ext _ <|
        RootedGrassmannianPoint.Hom.ext hψ'), ?_⟩
  rintro φ' rfl
  exact CategoryOfElements.ext _ _ _ (CategoryOfElements.ext _ _ _ (hu φ'.1.1 ⟨φ'.2, rfl⟩))

/-- **The slice of the Hecke stack at a bundle with a section on the disc** is the product of the
slice of the stack of bundles and the affine Grassmannian. -/
theorem isPointEquivalence_slice : IsPointEquivalence
    (ClassicalPrestack.prodLift (sliceMap (firstBundle L _ x) b)
      (toGrassmannianFibre hG σ hH hL)) :=
  ⟨fun _ _ => Function.bijective_iff_existsUnique _ |>.2 (existsUnique_map_prodLift hG σ hH hL),
    reachesPoints_slice hG σ hH hL⟩

end Equivalence

end SatakeTheory.CoarseFunctor

end
