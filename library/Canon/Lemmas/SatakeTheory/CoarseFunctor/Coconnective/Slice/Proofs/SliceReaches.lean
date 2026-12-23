import Canon.Lemmas.LanglandsTheory.Spherical.SectionMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.DiscChain
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.SectionCovers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.Proofs.ActionRoots
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.Proofs.SlicePoint

/-!
# Chains on the curve from a bundle and a point of the Grassmannian

Let one Hecke colour act at a rational point, and let a bundle with a root have a section on the
disc at this point.  Then every base change of the bundle and every point of the affine Grassmannian
over the same algebra come from a chain on the curve that starts from this base change.

## Main results

* `SatakeTheory.CoarseFunctor.exists_fibreHom`: maps to a point of the Grassmannian.
* `SatakeTheory.CoarseFunctor.reachesPoints_slice`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral InfinityCat DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.HeckeActionOperad SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
  SatakeTheory.Tori

namespace SatakeTheory.CoarseFunctor

section Base

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}

/-- The chain on the disc of a point of the Grassmannian, over the colour beside a module. -/
abbrev pointColour (s : ℕ) (B : RootedGrassmannianPoint k H X 0) :
    RootedColourChain.{u, u + 1} k H X :=
  ⟨actingColour.{u} s, B.point, B.operation_eq⟩

/-- A map over the colour of an action. -/
theorem isMapOver_of_heq (a : (actionFibre L e).obj) {B : RootedGrassmannianPoint k H X 0}
    (y : RootedCrossChain χ a.1 (pointColour s B)) (hy : HEq y.chain.operation (toActing.{u} e))
    (h : a.1.chain.algebra = B.point.chain.algebra) (hm : y.chain.map = eqToHom h) :
    IsMapOver (HeckeChain.toBase χ hχ) (toActing.{u} e)
      (show ((chainInclusion hG (mapOperation (colourAction.{u + 1} 0 e))).obj a).1 ⟶
        (colourChainInclusion χ hχ).obj (pointColour s B) from y) :=
  ⟨((chainInclusion hG _).obj a).2, rfl, h, Prod.ext (eq_of_heq (hy.trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm)) hm⟩

/-- A map of chains on discs over the identity of a colour keeps the operation. -/
theorem operation_eq_of_isMapOver {B B' : RootedColourChain.{u, u + 1} k H X} (f : B ⟶ B')
    {τ : ColourOperation.{u + 1}} (hB : B.operation = τ) (hB' : B'.operation = τ)
    (hf : IsMapOver (HeckeChain.toBase χ hχ) (𝟙 τ.whole) ((colourChainInclusion χ hχ).map f))
    {ρ : FactorisationOperation.{u + 1}} (h : B.point.chain.operation = ρ)
    (h' : B'.point.chain.operation = ρ) :
    ChainPoint.Hom.operation (RootedChainPoint.Hom.chain f.point) = eqToHom (h.trans h'.symm) := by
  obtain ⟨ha, hb, _, hm⟩ := hf
  have key : ∀ {x y z : ColourOperation.{u + 1}} (hx : x = z) (hy : y = z) (f : x ⟶ y)
      (h : x.whole = z.whole) (h' : z.whole = y.whole),
        (KeptOperation.toWhole algebraEmbedding).map f = eqToHom h ≫ 𝟙 z.whole ≫ eqToHom h' →
        f = eqToHom (hx.trans hy.symm) := by
    rintro _ _ _ rfl rfl f h h' hf
    exact hf.trans (by simp; rfl)
  have h₁ := key hB hB' f.operation ha hb.symm (congrArg Prod.fst hm)
  have key' : ∀ {x y z w : FactorisationOperation.{u + 1}} (o : x ⟶ y) (e : x = z) (e' : y = w)
      (h : z = w), eqToHom e.symm ≫ o ≫ eqToHom e' = eqToHom h →
        o = eqToHom (e.trans (h.trans e'.symm)) := by
    intro x y z w o e e' h ho
    subst e e' h
    simpa using ho
  refine key' _ B.operation_eq B'.operation_eq
    (congrArg ColourOperation.toFactorisation.obj (hB.trans hB'.symm)) (f.operation_eq.trans ?_)
  rw [h₁, eqToHom_map]

end Base

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {x : ULift.{u} (Fin (mapOperation (colourAction.{u + 1} 0 e)).tgt.size) →
    (testScheme (CommAlgCat.of k k) ⟶ X)}
  {b : (squareRootGerbe L).obj} (σ : DiscSection (x ⟨e 0⟩) ((squareRootGerbeProj L).obj b))
  {B : RootedGrassmannianPoint k H X 0} (hB : ∀ q ∈ (B.point.chain.discOn Set.univ).points,
    q = constPoint (x ⟨e 0⟩) B.point.chain.algebra)

variable (z : (sliceTotal (firstBundle L (mapOperation (colourAction.{u + 1} 0 e)) x) b).obj)

omit [IsAlgClosed k] in
/-- The first bundle on the disc of a chain, along a map of discs. -/
theorem pushTorsor_startMapOver {ψ : colourDisc hG z.1.1 ⟶ pointColour s B}
    (hn : discStart hG z.1.1 ≤ ((ChainPoint.startNode B.isHecke).around Set.univ).lift
      (ChainPoint.Hom.operation (RootedChainPoint.Hom.chain ψ.point)))
    (hle : (cutAt ((forgetCurveRoots L _).obj z.1.1) (GlobalCut.start _)).1 ≤
      ((crossDisc hG z.1.1).chain.postcomp (RootedColourChain.Hom.colourChain ψ)).operation.lift
        ((pointColour s B).colourChain.node ((ChainPoint.startNode B.isHecke).around Set.univ))) :
    (ChainPoint.pushTorsor (RootedChainPoint.Hom.chain ψ.point) (L := Set.univ)
        (L' := Set.univ) (n := ChainPoint.startNode (colourDisc_isHecke hG z.1.1))
        (n' := ChainPoint.startNode B.isHecke) hn).hom ≫ (startMapOver hG z.2).hom =
      (discToCut ((crossDisc hG z.1.1).chain.postcomp (RootedColourChain.Hom.colourChain ψ))
        ((ChainPoint.startNode B.isHecke).around Set.univ) hle).hom ≫
          ((squareRootGerbeProj L).map z.2).torsor.hom :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (discToCut_postcomp (crossDisc hG z.1.1).chain
    (RootedColourChain.Hom.colourChain ψ) hn Set.univ_nonempty (lift_discStart hG z.1.1).ge
      hle).symm)

variable {y : CrossChain z.1.1.1.chain (pointColour s B).colourChain}
  (hle : (cutAt ((forgetCurveRoots L _).obj z.1.1) (GlobalCut.start _)).1 ≤
    y.operation.lift ((pointColour s B).colourChain.node
      ((ChainPoint.startNode B.isHecke).around Set.univ)))
  (hf : B.frame ≫ (discToCut y ((ChainPoint.startNode B.isHecke).around Set.univ) hle).hom ≫
    ((squareRootGerbeProj L).map z.2).torsor.hom = functionsTestHom X (discAtHom
      (D := B.point.chain.discOn Set.univ) (((squareRootGerbeProj L).map z.2).map ≫ y.map)
        hB) ≫ σ.hom)

include hB hf in
/-- Maps of the disc of a chain keep the section when the chain does. -/
theorem frame_comp_of_postcomp {ψ : colourDisc hG z.1.1 ⟶ pointColour s B}
    (hc : (crossDisc hG z.1.1).chain.postcomp (RootedColourChain.Hom.colourChain ψ) = y)
    (hn : discStart hG z.1.1 ≤ ((ChainPoint.startNode B.isHecke).around Set.univ).lift
      (ChainPoint.Hom.operation (RootedChainPoint.Hom.chain ψ.point))) :
    B.frame ≫ (ChainPoint.pushTorsor (RootedChainPoint.Hom.chain ψ.point) (L := Set.univ)
        (L' := Set.univ) (n := ChainPoint.startNode (colourDisc_isHecke hG z.1.1))
        (n' := ChainPoint.startNode B.isHecke) hn).hom =
      functionsTestHom X (ChainPoint.pushDiscHom (RootedChainPoint.Hom.chain ψ.point)
        (Set.subset_univ _)) ≫ sliceFrame hG σ z := by
  subst hc
  let y := (crossDisc hG z.1.1).chain.postcomp (RootedColourChain.Hom.colourChain ψ)
  let n : ChainNode (pointColour s B).colourChain.chain.operation :=
    (ChainPoint.startNode B.isHecke).around Set.univ
  let T : MapOver ((y.restriction n).base ≫ nodeι z.1.1.1.chain.points _ ≫
        X ◁ testHom ((squareRootGerbeProj L).map z.2).map) (B.point.chain.torsor n)
      ((squareRootGerbeProj L).obj b).torsor :=
    (discToCut y n hle).compOver ((squareRootGerbeProj L).map z.2).torsor
      (Category.assoc _ _ _)
  have hT : IsDiscToCurve (B.point.chain.discOn Set.univ)
      (((squareRootGerbeProj L).map z.2).map ≫ y.map) ((y.restriction n).base ≫
        nodeι z.1.1.1.chain.points _ ≫ X ◁ testHom ((squareRootGerbeProj L).map z.2).map) := by
    have h := (y.restriction n).isDiscToCurve.comp_testHom
      ((squareRootGerbeProj L).map z.2).map
    rw [Category.assoc] at h
    exact h
  have hF : B.frame = σ.frame hB T hT := σ.eq_frame hB T hT B.frame_proj hf
  rw [hF]
  exact σ.frame_naturality (D := (colourDisc hG z.1.1).point.chain.discOn Set.univ)
      (fun _ hq => eq_constPoint_of_mem hG z.1 hq) (startMapOver hG z.2)
      (isDiscToCurve_startMapOver hG z.2) (D' := B.point.chain.discOn Set.univ) hB T hT
      (ChainPoint.pushTorsor _ hn) (Category.assoc _ _ _) (pushTorsor_startMapOver hG z hn hle)

include hf in
/-- **A map of a chain to the disc of a point of the Grassmannian** that keeps the section is one of
points of the Grassmannian. -/
theorem exists_fibreHom (y' : RootedCrossChain χ z.1.1.1 (pointColour s B)) (h : y'.chain = y)
    (hy : IsMapOver (HeckeChain.toBase χ hχ) (toActing.{u} e)
      (show ((chainInclusion hG (mapOperation (colourAction.{u + 1} 0 e))).obj z.1.1).1 ⟶
        (colourChainInclusion χ hχ).obj (pointColour s B) from y')) :
    ∃ (φ : fibrePoint hG σ z ⟶ B) (h : _), (RootedGrassmannianPoint.toAlgebra k H X 0).map φ =
      eqToHom h := by
  obtain ⟨ψ', ⟨hψ, hψ'⟩, -⟩ := (isMapOver_toColourDisc hG z.1.1).existsUnique_factor
    (existsUnique_factor_of_leftFibrations hG) (hy.congr (Category.comp_id _).symm)
  let ψ : colourDisc hG z.1.1 ⟶ pointColour s B := ψ'.down
  have hψc : (crossDisc hG z.1.1).postcomp hχ ψ = y' := hψ'
  have hc : (crossDisc hG z.1.1).chain.postcomp (RootedColourChain.Hom.colourChain ψ) = y :=
    (congrArg (fun x => x.chain) hψc).trans h
  have ho := operation_eq_of_isMapOver ψ (operation_crossDisc hG z.1.1).1 rfl hψ
    (colourDisc_operation hG z.1.1) B.operation_eq
  obtain ⟨ha, hb, h, hm⟩ := hψ
  exact ⟨⟨ψ.point, ho, frame_comp_of_postcomp hG σ hB z hle hf hc _⟩, h, congrArg Prod.snd hm⟩

/-- **A chain over the action of a colour that maps to the disc of a point of the Grassmannian**
gives this point when it keeps the section. -/
theorem exists_sliceObject {c : (squareRootGerbe L).obj} (f : b ⟶ c)
    (a : (curveFibre X (hopfGroup k H) (mapOperation (colourAction.{u + 1} 0 e))).obj)
    (y : CrossChain a.1 (pointColour s B).colourChain) [IsIso y.map]
    (hy : HEq y.operation (toActing.{u} e)) (hR : ∃ h, y.map = eqToHom h)
    {ψ : (squareRootGerbe L).p.obj c ⟶ a.1.algebra} (hψ : ∃ h, ψ = eqToHom h)
    (hp : ∀ i, a.1.points (labelAt a i) = constPoint (x ⟨i⟩) a.1.algebra)
    {d : GlobalCut a.1.operation} (hd : d = cutAt a (GlobalCut.start _))
    (g : MapOver (X ◁ testHom ψ) (cutWhole a.1 d) ((squareRootGerbeProj L).obj c).torsor)
    (hs : ∀ hle : d.1 ≤ y.operation.lift
        ((pointColour s B).colourChain.node ((ChainPoint.startNode B.isHecke).around Set.univ)),
      B.frame ≫ (discToCut y ((ChainPoint.startNode B.isHecke).around Set.univ) hle).hom ≫
        g.hom = functionsTestHom X (discAtHom (D := B.point.chain.discOn Set.univ)
          (ψ ≫ y.map) hB) ≫ (σ.map ((squareRootGerbeProj L).map f)).hom) :
    ∃ (z : (sliceTotal (firstBundle L (mapOperation (colourAction.{u + 1} 0 e)) x) b).obj)
      (m : c ⟶ (firstBundle L _ x).obj z.1) (φ : fibrePoint hG σ z ⟶ B),
        z.2 = f ≫ m ∧ (∃ h, (squareRootGerbe L).p.map m = eqToHom h) ∧
          ∃ h, (RootedGrassmannianPoint.toAlgebra k H X 0).map φ = eqToHom h := by
  subst hd
  obtain ⟨w, y, m, hy, ⟨h, hR⟩, hR', hp, hs⟩ := exists_rooted_action hχ a
    (F := pointColour s B) rfl y hy c ⟨ψ, g⟩ (P := fun a y g =>
      HEq y.operation (toActing.{u} e) ∧ (∃ h, y.map = eqToHom h) ∧ (∃ h, g.map = eqToHom h) ∧
        (∀ i, a.1.points (labelAt a i) = constPoint (x ⟨i⟩) a.1.algebra) ∧
          ∀ hle : (cutAt a (GlobalCut.start _)).1 ≤ y.operation.lift
            ((pointColour s B).colourChain.node ((ChainPoint.startNode B.isHecke).around Set.univ)),
          B.frame ≫ (discToCut y ((ChainPoint.startNode B.isHecke).around Set.univ) hle).hom ≫
            g.torsor.hom = functionsTestHom X (discAtHom (D := B.point.chain.discOn Set.univ)
              (g.map ≫ y.map) hB) ≫ (σ.map ((squareRootGerbeProj L).map f)).hom)
    ⟨hy, hR, hψ, hp, hs⟩
  let z : (sliceTotal (firstBundle L (mapOperation (colourAction.{u + 1} 0 e)) x) b).obj :=
    ⟨⟨w, CommAlgCat.ofHom (Algebra.ofId k _), funext fun i => (hp i.down).symm⟩, f ≫ m⟩
  have hle := (lift_colourNodes ((forgetCurveRoots L _).obj w) y.chain rfl hy B.isHecke).1.ge
  obtain ⟨φ, hφ⟩ := exists_fibreHom hG σ hB z hle (by
    have h₁ := congrArg (· ≫ ((squareRootGerbeProj L).map f).torsor.hom) (hs hle)
    refine Eq.trans ?_ (h₁.trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (σ.map_hom ((squareRootGerbeProj L).map f))).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ σ.hom)
          (ChainPoint.functionsTestHom_comp _ _ _ (Category.assoc _ _ _).symm))))))
    exact ((Category.assoc _ _ _).trans (congrArg (B.frame ≫ ·) (Category.assoc _ _ _))).symm)
    y rfl (isMapOver_of_heq hG w y hy h hR)
  exact ⟨z, m, φ, rfl, hR', hφ⟩

omit hB in
/-- **Every bundle with a root under the given one and every point of the Grassmannian** over the
same algebra come from a chain. -/
theorem exists_sliceObject_of_point {c : (squareRootGerbe L).obj} (f : b ⟶ c)
    (hq : ∀ i, B.point.chain.points i = constPoint (x ⟨e 0⟩) B.point.chain.algebra)
    (hR : B.point.chain.algebra = (squareRootGerbe L).p.obj c) :
    ∃ (z : (sliceTotal (firstBundle L (mapOperation (colourAction.{u + 1} 0 e)) x) b).obj)
      (m : c ⟶ (firstBundle L _ x).obj z.1) (φ : fibrePoint hG σ z ⟶ B),
        z.2 = f ≫ m ∧ (∃ h, (squareRootGerbe L).p.map m = eqToHom h) ∧
          ∃ h, (RootedGrassmannianPoint.toAlgebra k H X 0).map φ = eqToHom h := by
  let R := (squareRootGerbe L).p.obj c
  let D := B.point.chain.discOn Set.univ
  let φ : R ⟶ D.algebra := eqToHom hR.symm
  have hB : ∀ q ∈ D.points, q = constPoint (x ⟨e 0⟩) D.algebra := fun q h => by
    obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 h
    exact hq i
  obtain ⟨i₀, hi₀⟩ := exists_isDiscToCurve D
  have hi := hi₀.comp_testHom φ
  rw [Category.comp_id] at hi
  let σ' := σ.map ((squareRootGerbeProj L).map f)
  obtain ⟨s₀, hs₀⟩ := exists_mapOver_of_section B.frame B.frame_proj
    (functionsTestHom X (discAtHom φ hB) ≫ σ'.hom) (σ'.comp_proj hB hi)
  obtain ⟨hn₀, hn₁, hn₂⟩ := lift_actionNodes (B := (pointColour s B).colourChain)
    (o := toActing.{u} e) rfl HEq.rfl B.isHecke
  obtain ⟨T, r, hr, y, m, ho, hφ, hm⟩ := exists_chain_of_disc (isStep_colourAction e)
    (F := (pointColour s B).colourChain) B.isHecke (toActing.{u} e)
    (x := fun i => constPoint (x ⟨i⟩) R) (φ := φ) (fun i => by
      have he : CrossMap.labelMap (toActing.{u} e) i = e 0 :=
        (congrFun labelMap_toActing i).trans (congrArg e (Subsingleton.elim (α := Fin 1) _ _))
      rw [he, testHom_constPoint]
      exact hq _)
    (aroundAll_eq_or_eq (s := s) B.operation_eq B.isHecke) hn₀ hn₁ hn₂ hi s₀
  have : IsIso y.map := hφ ▸ inferInstanceAs (IsIso (eqToHom hR.symm))
  have hl : ∀ i, ModuleOperation.labelMap
      (eqToHom (rfl : mapOperation (colourAction.{u + 1} 0 e) = _)) i = i := fun i =>
    congrArg (fun f => ModuleOperation.labelMap f i) (eqToHom_refl _ rfl)
  exact exists_sliceObject hG σ hB f ⟨T.chainOf @r hr, rfl⟩ y (heq_of_eq ho) ⟨_, hφ⟩ (ψ := 𝟙 _)
    ⟨rfl, rfl⟩ (fun i => congrArg (fun j => constPoint (x ⟨j⟩) R) (hl i)) (Hecke.lift_id _).symm m
    fun hle => (congrArg (B.frame ≫ ·) (hm hle)).trans (hs₀.trans (congrArg
      (fun ψ => functionsTestHom X (discAtHom (D := D) ψ hB) ≫ σ'.hom)
        ((Category.id_comp _).trans hφ).symm))

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))

/-- **The slice of the Hecke stack at a bundle with a section on the disc** reaches every pair of a
base change of the bundle and a point of the affine Grassmannian. -/
theorem reachesPoints_slice : BunPicard.ReachesPoints (ClassicalPrestack.prodLift
    (sliceMap (firstBundle L (mapOperation (colourAction.{u + 1} 0 e)) x) b)
      (toGrassmannianFibre hG σ hH hL)) := fun P => by
  let p := (squareRootGerbe L).p
  obtain ⟨z, m, φ, hz, ⟨h₁, hm⟩, h₂, hφ⟩ := exists_sliceObject_of_point hG σ P.fst.2
    (B := P.snd.obj.obj) P.snd.property P.base_eq
  have hl : p.IsHomLift (𝟙 (p.obj P.fst.1)) m := IsHomLift.of_fac' _ _ _ rfl h₁.symm
    (hm.trans ((Category.id_comp _).trans (Category.id_comp _)).symm)
  have := BunPicard.isIso_of_isHomLift_id (squareRootGerbe L) m (R := p.obj P.fst.1)
  let n := @inv _ _ _ _ m this
  have hn : p.IsHomLift (𝟙 (p.obj P.fst.1)) n := IsHomLift.lift_id_inv_isIso p (p.obj P.fst.1) m
  obtain ⟨μ, hμ, -⟩ := BunPicard.exists_prod_hom (P := (ClassicalPrestack.prodLift
    (sliceMap (firstBundle L (mapOperation (colourAction.{u + 1} 0 e)) x) b)
      (toGrassmannianFibre hG σ hH hL)).obj z) (Q := P) (R := p.obj P.fst.1)
    ⟨n, (congrArg (· ≫ n) hz).trans ((Category.assoc _ _ _).trans
      ((congrArg (P.fst.2 ≫ ·) (IsIso.hom_inv_id m)).trans (Category.comp_id P.fst.2)))⟩
    (ObjectProperty.homMk (ObjectProperty.homMk φ))
    (hφ := IsHomLift.of_fac' _ _ _ h₁.symm rfl (IsHomLift.fac' p _ n))
    (hψ := IsHomLift.of_fac' _ _ _ (h₂.trans P.base_eq) P.base_eq (hφ.trans
      ((eqToHom_trans _ _).symm.trans (congrArg (eqToHom (h₂.trans P.base_eq) ≫ ·)
        (Category.id_comp _).symm))))
  exact ⟨z, μ, hμ⟩

end SatakeTheory.CoarseFunctor

end
