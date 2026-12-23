import Canon.Lemmas.MainEquivalence.Kernels.Proofs.StepCrystals
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.StepLoops
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedRestriction

/-!
# Loops of families of chains with frames off the point

The bundles at two nodes of a family of chains at a rational point, with frames off the point that
maps keep, have classes in the affine Grassmannian.  The loops of the chosen charts of the family
are those of any framed chains with these classes, up to changes of the coordinate and the frames.

## Main definitions and results

* `SatakeTheory.MainEquivalence.familyLoops`: the loops of the charts with the frames off the point.
* `SatakeTheory.MainEquivalence.nonempty_loopsOf_hom`: the loops of a family of chains.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory.ChainMoves LanglandsTheory.LoopFamilies
open LanglandsStatement.FactorisationOperation (colour)
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsTheory (aroundAll)
open SatakeTheory.CoarseFunctor (constPoint)
open SatakeTheory.LocalHecke (localFibre)
open SatakeTheory.OneLabel SatakeTheory.PointFibre

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {ρ : FactorisationOperation.{u + 1}} (hρ : HasOneLabel ρ)
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))} {Z : ClassicalPrestack k}
  (c : Fin 2 → ChainNode ρ) {K : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory}
  (hK : ∀ z, hasSpinorChart 𝒜 F (K.obj z).1.chain)
  {x : testScheme (CommAlgCat.of k k) ⟶ X}
  (hx : ∀ z i, (K.obj z).1.chain.points i = constPoint x (K.obj z).1.chain.algebra)
  {o : ∀ z, Disc (K.obj z).1.chain (topNode (isHecke_of_eq (K.obj z).2 hρ.isHecke)) ⟶
    ((K.obj z).1.chain.torsor (topNode (isHecke_of_eq (K.obj z).2 hρ.isHecke))).tot}
  (ho : ∀ z, o z ≫ ((K.obj z).1.chain.torsor
    (topNode (isHecke_of_eq (K.obj z).2 hρ.isHecke))).proj = 𝟙 _)

/-- The chains of a family with frames off the point. -/
abbrev familyChain (z : Z.obj) : OuterChain H x :=
  ⟨(K.obj z).1.chain, isHecke_of_eq (K.obj z).2 hρ.isHecke, hx z, o z, ho z⟩

variable (hL K) in
include hH hρ hK in
/-- The bundles of the family have frames. -/
theorem hasFrame_family (z : Z.obj) (i : Fin 2) :
    HasFrame (K.obj z).1.chain (aroundAll (nodeAt (K.obj z).2.symm (c i)) ∅) :=
  (isCharted_of_hasSpinorChart c
    (b := ((chainsOf hL (hasSpinorChart_of_hom hH hρ) K hK).obj z).obj) (hK z)).2 i

variable [Algebra.FinitePresentation k H]
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)
  (hf : ∀ {z z' : Z.obj} (f : z ⟶ z'), OuterChain.IsOuterHom
    (familyChain hρ hx ho z) (familyChain hρ hx ho z') (RootedChainPoint.Hom.chain (K.map f).1))

/-- The charts of the chains of a family. -/
def familyCharts : Z.obj ⥤ ChartedChain.{u, 0, u + 1} X H (Fin 2) where
  obj z := (familyChain hρ hx ho z).chart ht _ (hasFrame_family hH 𝒜 F hρ hL c K hK z)
  map f := OuterChain.chartHom ht (hf f) fun i =>
    (lift_cutAt (c i) ((chainsOf hL (hasSpinorChart_of_hom hH hρ) K hK).map f).hom).ge
  map_id z := ChartedChain.Hom.ext (congrArg (fun φ => RootedChainPoint.Hom.chain φ.1) (K.map_id z))
  map_comp f g := ChartedChain.Hom.ext
    (congrArg (fun φ => RootedChainPoint.Hom.chain φ.1) (K.map_comp f g))

/-- Their loops. -/
def familyLoops : Z.toBasedCategory ⥤ᵇ (loopPrestack k H (Fin 2)).toBasedCategory where
  toFunctor := familyCharts hH 𝒜 F hρ c hK hx ho ht hf ⋙ ChartedChain.toLoops
  w := K.w

/-- The identity of a chain as a map of charts. -/
def toFamilyChart (z : Z.obj) :
    have := hρ.subsingleton
    (toCharted c hρ.isHecke).obj ⟨((chainsOf hL (hasSpinorChart_of_hom hH hρ) K hK).obj z).obj,
      isCharted_of_hasSpinorChart c (hK z)⟩ ⟶
    (familyCharts hH 𝒜 F hρ c hK hx ho ht hf).obj z where
  chain := 𝟙 (K.obj z).1.chain
  cut_le _ := (ChainNode.lift_id _).ge
  top_le := (ChainNode.lift_id _).ge

/-- The loops of a family are those of the charts with the frames off the point. -/
def loopsOfHom : loopsOf hH 𝒜 F hρ hL c K hK ⟶ familyLoops hH 𝒜 F hρ c hK hx ho ht hf where
  toNatTrans :=
    { app z := ChartedChain.toLoops.map (toFamilyChart hH 𝒜 F hρ c hK hx ho ht hf z)
      naturality _ _ _ := (ChartedChain.toLoops.map_comp _ _).symm.trans
        ((congrArg ChartedChain.toLoops.map (ChartedChain.Hom.ext
          ((Category.comp_id _).trans (Category.id_comp _).symm))).trans
            (ChartedChain.toLoops.map_comp _ _)) }
  isHomLift' z := IsHomLift.of_fac' _ _ _ (K.w_obj z) (K.w_obj z) (by
    rw [Category.id_comp]
    exact (eqToHom_trans (K.w_obj z) (K.w_obj z).symm).symm)

variable {G : Z.toBasedCategory ⥤ᵇ (framedChains k H 2).toBasedCategory}
  (hG : ∀ z i hn, (torsorGrassmannian (hopfGroup k H)).map (eqToHom (K.w_obj z))
      ((familyChain hρ hx ho z).loopClass ht (nodeAt (K.obj z).2.symm (c i)) hn) =
    (torsorGrassmannian (hopfGroup k H)).map (eqToHom (G.w_obj z))
      (loopTorsorClass k H _ (FramedChain.loop (G.obj z) i)))

/-- The classes of the loops of a family. -/
theorem loopTorsorClass_familyCharts (z : Z.obj) (i : Fin 2) :
    loopTorsorClass k H _ (((familyCharts hH 𝒜 F hρ c hK hx ho ht hf).obj z).loop i) =
      (familyChain hρ hx ho z).loopClass ht _ (hasFrame_family hH 𝒜 F hρ hL c K hK z i) :=
  OuterChain.loopTorsorClass_chart (P := familyChain hρ hx ho z) ht
    (n := fun i => nodeAt (K.obj z).2.symm (c i)) (hn := hasFrame_family hH 𝒜 F hρ hL c K hK z) i

include hG in
/-- The loops of a family have the classes of the framed chains. -/
theorem map_loopTorsorClass_familyLoops (z : Z.obj) (i : Fin 2) :
    (torsorGrassmannian (hopfGroup k H)).map (eqToHom ((K.w_obj z).trans (G.w_obj z).symm))
      (loopTorsorClass k H _ (((familyCharts hH 𝒜 F hρ c hK hx ho ht hf).obj z).loop i)) =
        loopTorsorClass k H _ (FramedChain.loop (G.obj z) i) := by
  have key (Φ : CommAlgCat.{u} k ⥤ Type (u + 1)) {A B C : CommAlgCat.{u} k} (e : A = C)
      (e' : B = C) {a : Φ.obj A} {b : Φ.obj B} (h : Φ.map (eqToHom e) a = Φ.map (eqToHom e') b) :
      Φ.map (eqToHom (e.trans e'.symm)) a = b := by
    subst e'
    rwa [eqToHom_refl, Functor.map_id_apply] at h
  exact key _ (K.w_obj z) (G.w_obj z) ((congrArg ((torsorGrassmannian (hopfGroup k H)).map
    (eqToHom (K.w_obj z))) (loopTorsorClass_familyCharts hH 𝒜 F hρ c hK hx ho ht hf z i)).trans
      (hG z i (hasFrame_family hH 𝒜 F hρ hL c K hK z i)))

/-- The map of a family of loops to framed chains with the same classes. -/
def toFramedLoops (z : Z.obj) :
    LoopChain.Hom ((familyLoops hH 𝒜 F hρ c hK hx ho ht hf).obj z)
      ((G.comp (lastPair k H)).obj z) where
  change := DiscChange.ofUnit (eqToHom ((K.w_obj z).trans (G.w_obj z).symm)) 1
  shift := 1
  isArc := Fin.forall_fin_two.2 ⟨OpenWindow.NaturalClass.mem_range_of_map_loopTorsorClass
      (map_loopTorsorClass_familyLoops hH 𝒜 F hρ c hK hx ho ht hf hG z 0),
    OpenWindow.NaturalClass.mem_range_of_map_loopTorsorClass
      (map_loopTorsorClass_familyLoops hH 𝒜 F hρ c hK hx ho ht hf hG z 1)⟩

include ht hf hG in
/-- **The loops of a family of chains** are given by the classes of its bundles. -/
theorem nonempty_loopsOf_hom :
    Nonempty (loopsOf hH 𝒜 F hρ hL c K hK ⟶ G.comp (lastPair k H)) := by
  refine ⟨loopsOfHom hH 𝒜 F hρ c hK hx ho ht hf ≫
    { toNatTrans :=
        { app z := toFramedLoops hH 𝒜 F hρ c hK hx ho ht hf hG z
          naturality z z' f := LoopChain.Hom.ext ?_ ?_ }
      isHomLift' z := IsHomLift.of_fac' _ _ _ (K.w_obj z) (G.w_obj z) ?_ }⟩
  · have key {F G : Z.obj ⥤ CommAlgCat.{u} k} (w : F = G) :
        F.map f ≫ eqToHom (congrArg (·.obj z') w) = eqToHom (congrArg (·.obj z) w) ≫ G.map f := by
      subst w
      simp
    exact (congrArg (DiscChange.comp · _) (OuterChain.change_chartHom ht (hf f) _)).trans
      ((DiscChange.ofUnit_comp_one _ _).symm.trans ((congrArg (DiscChange.ofUnit · 1)
        (key (K.w.trans G.w.symm))).trans (DiscChange.ofUnit_comp_one _ _)))
  · refine (congrArg (_ * ·) ((congrArg _ (OuterChain.shift_chartHom ht (hf f) _)).trans
      (map_one _))).trans ?_
    exact (congrArg (_ * ·) (map_one _)).symm
  · rw [Category.id_comp]
    exact (eqToHom_trans (K.w_obj z) (G.w_obj z).symm).symm

end SatakeTheory.MainEquivalence

end
