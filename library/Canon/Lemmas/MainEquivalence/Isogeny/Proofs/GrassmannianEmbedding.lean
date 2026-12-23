import Canon.Lemmas.MainEquivalence.Isogeny.GrassmannianMap
import Canon.Lemmas.MainEquivalence.Isogeny.InducedChainMaps
import Canon.Lemmas.MainEquivalence.Isogeny.InducedRootedMaps
import Canon.Lemmas.SatakeTheory.OpenWindow.MovingChains

/-!
# The Grassmannian along an integral map of groups embeds on reduced points

An integral map of reductive groups, such as an isogeny or a closed immersion, gives a map of the
Grassmannians with square roots that is fully faithful into reduced points: the bundles on the discs
are trivialised and integral over their images, and the discs of reduced algebras are normal.

## Main results

* `MainEquivalence.bijective_grassmannianMap_map`
* `MainEquivalence.bijective_grassmannianFibreMap_map`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry
open AlgebraicGeometry.SchemeTorsor
open SatakeTheory.MainEquivalence (isogenyHom)
open SatakeTheory.PointFibre (lift_eqToHom)

namespace MainEquivalence

section

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {Y Y' : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y}
  {P' : SchemeTorsor (hopfGroup k H₁) Y} {P : SchemeTorsor (hopfGroup k H₂) Y}
  {Q' : SchemeTorsor (hopfGroup k H₁) Y'} {Q : SchemeTorsor (hopfGroup k H₂) Y'}

/-- A map of torsors induces one of the induced torsors if it does so on a section. -/
theorem comp_hom_eq_of_section (v : TorsorMapAlong φ Q' Q) (w : TorsorMapAlong φ P' P)
    {m : MapOver f Q' P'} {n : MapOver f Q P} {t : Y' ⟶ Q'.tot} (ht : t ≫ Q'.proj = 𝟙 Y')
    (h : (t ≫ v.hom) ≫ n.hom = (t ≫ m.hom) ≫ w.hom) : m.hom ≫ w.hom = v.hom ≫ n.hom := by
  rw [← hom_mapAlong v w m, LanglandsTheory.mapOver_ext_of_section (m := mapAlong v w m) (m' := n)
    (t ≫ v.hom) (by rw [Category.assoc, v.hom_proj, ht])
    (by rw [h, Category.assoc, hom_mapAlong, Category.assoc])]

end

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  (hφ : DetTransfer.{u, u + 1} φ) {X : Over (Spec (CommRingCat.of k))} {n : ℕ}
  [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

variable {A B : RootedGrassmannianPoint k H₁ X n}

/-- Maps of the points along an isogeny come from the points, over a reduced algebra. -/
theorem exists_grassmannianPoint_map_eq [Algebra.Smooth k H₁]
    (hi : IsIntegralHom (isogenyHom φ).left) [_root_.IsReduced B.point.chain.algebra]
    (g : (grassmannianPoint hφ X n).obj A ⟶ (grassmannianPoint hφ X n).obj B) :
    ∃ f : A ⟶ B, (grassmannianPoint hφ X n).map f = g := by
  let T := induced φ A.point.chain
  let S := induced φ B.point.chain
  let c : ChainPoint.Hom T.chain S.chain := g.hom.chain
  let a := (ChainPoint.startNode A.isHecke).around Set.univ
  let b := (ChainPoint.startNode B.isHecke).around Set.univ
  have h : a ≤ b.lift c.operation := start_le_lift A.isHecke B.isHecke A.not_precedes _
  let d := functionsTestHom X (ChainPoint.pushDiscHom c h.1)
  have hd : functionsTestHom X (ChainPoint.liftDiscHom (A := A.point.chain) (B := B.point.chain)
      c.operation c.map c.points_eq b) ≫
        functionsTestHom X (ChainNode.discHom A.point.chain.disjoint h) = d :=
    ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _)
  obtain ⟨m, hm⟩ := LanglandsTheory.exists_mapOver_of_section (Q := B.point.chain.torsor b)
    (P := A.point.chain.torsor a) (f := d) B.frame B.frame_proj (d ≫ A.frame)
    ((Category.assoc _ _ _).trans ((congrArg (d ≫ ·) A.frame_proj).trans (Category.comp_id d)))
  let m₀ : InducedBundles.NodeMap T S c b := (A.point.chain.restrict h).lift m _ hd
  have h₀ : m₀.hom ≫ (A.point.chain.restrict h).hom = m.hom := MapOver.lift_hom_fst _ _ _ _
  have ho : InducedBundles.IsOver T S c m₀ := by
    refine InducedBundles.isOver_of_comp_restrict h ((congrArg (· ≫ _) h₀).trans ?_)
    refine comp_hom_eq_of_section (S.along b) (T.along a) (m := m)
      (n := ChainPoint.pushTorsor c h) B.frame_proj ?_
    refine g.frame_eq.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hm.symm))
  obtain ⟨f, hf, hfm⟩ := InducedBundles.exists_map_eq hi (c := ChainPoint.startNode B.isHecke) ho
  obtain ⟨F, rfl, hF⟩ := exists_rootedMap_eq hφ hf
  have hc : F.chain.operation = c.operation := congrArg ChainPoint.Hom.operation hf
  refine ⟨⟨F, hc.trans g.operation_eq, ?_⟩, RootedGrassmannianPoint.Hom.ext hF⟩
  have hl : b.lift c.operation ≤ b.lift F.chain.operation := by rw [hc]
  have e : (RootedGrassmannianPoint.startMap F).hom = m.hom :=
    (congrArg ((F.chain.torsor b).hom ≫ ·) (A.point.chain.restrict_trans h hl).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hfm hl)).trans h₀))
  exact (congrArg (B.frame ≫ ·) e).trans (hm.trans (congrArg (· ≫ A.frame)
    (ChainPoint.functionsTestHom_congr (congrArg ChainPoint.Hom.map hf).symm)))

/-- Maps of points of the Grassmannian have equal maps of chains if those of the algebras agree. -/
theorem chain_eq_of_map_eq {f f' : A ⟶ B} (h : f.hom.chain.map = f'.hom.chain.map) :
    f.hom.chain = f'.hom.chain := by
  have e := A.operation_eq.trans B.operation_eq.symm
  have e₀ := lift_eqToHom (fun _ h => (ChainPoint.startNode h).around Set.univ) e A.isHecke
    B.isHecke
  have key (g : A ⟶ B) (hn : (ChainPoint.startNode A.isHecke).around Set.univ ≤
      ((ChainPoint.startNode B.isHecke).around Set.univ).lift g.hom.chain.operation) :
      LanglandsTheory.LoopFamilies.imageSection g.hom.chain hn A.frame A.frame_proj = B.frame := by
    refine (LanglandsTheory.LoopFamilies.eq_imageSection g.hom.chain (h := hn) (hs := A.frame_proj)
      B.frame_proj (g.frame_eq.trans (congrArg (· ≫ A.frame) ?_))).symm
    exact ChainPoint.functionsTestHom_congr
      (LanglandsTheory.LoopFamilies.imageHom_map g.hom.chain hn).symm
  rw [← f'.operation_eq] at e₀
  exact LanglandsTheory.LoopFamilies.chainHom_eq_of_imageSection
    (f.operation_eq.trans f'.operation_eq.symm) h B.isHecke (c := ChainPoint.startNode B.isHecke) e₀
    (start_le_lift A.isHecke B.isHecke A.not_precedes _) ((key f _).trans (key f' e₀.ge).symm)

/-- Maps of points are determined by those of the points along an isogeny. -/
theorem grassmannianPoint_map_injective :
    Function.Injective ((grassmannianPoint hφ X n).map : (A ⟶ B) → _) := by
  intro f f' h
  have h' : rootedMap hφ (induced φ A.point.chain) (induced φ B.point.chain) f.hom =
    rootedMap hφ (induced φ A.point.chain) (induced φ B.point.chain) f'.hom :=
      congrArg RootedGrassmannianPoint.Hom.hom h
  exact RootedGrassmannianPoint.Hom.ext (rootedHom_eq_of_map hφ
    (chain_eq_of_map_eq (congrArg (fun m => m.chain.map) h')) h')

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H₂)]

/-- **The Grassmannian along an integral map of groups is fully faithful into reduced points.** -/
theorem bijective_grassmannianMap_map (hi : IsIntegralHom (isogenyHom φ).left)
    (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) (n : ℕ)
    (a b : (grassmannianGerbe k H₁ X n).obj)
    (hb : _root_.IsReduced ((grassmannianGerbe k H₁ X n).p.obj b)) :
    Function.Bijective ((grassmannianMap hφ n hH₂).map : (a ⟶ b) → _) := by
  have := hH₁.1
  have : _root_.IsReduced b.obj.point.chain.algebra := hb
  refine ⟨fun m m' hm => ObjectProperty.hom_ext _ (grassmannianPoint_map_injective hφ
    (congrArg (fun m => m.hom) hm)), fun g => ?_⟩
  obtain ⟨m, hm⟩ := exists_grassmannianPoint_map_eq hφ (B := b.obj) hi g.hom
  exact ⟨ObjectProperty.homMk m, ObjectProperty.hom_ext _ hm⟩

/-- **The same for the affine Grassmannians** at a point of the curve. -/
theorem bijective_grassmannianFibreMap_map (x : testScheme (CommAlgCat.of k k) ⟶ X)
    (hi : IsIntegralHom (isogenyHom φ).left) (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
    (a b : (grassmannianGerbeAt (H := H₁) x).obj)
    (hb : _root_.IsReduced ((grassmannianGerbeAt (H := H₁) x).p.obj b)) :
    Function.Bijective ((grassmannianFibreMap hφ hH₂ x).map : (a ⟶ b) → _) := by
  obtain ⟨h₁, h₂⟩ := bijective_grassmannianMap_map hφ hi hH₁ hH₂ 0 a.obj b.obj hb
  refine ⟨fun m m' hm => ObjectProperty.hom_ext _ (h₁ (congrArg (fun m => m.hom) hm)), fun g => ?_⟩
  obtain ⟨m, hm⟩ := h₂ g.hom
  exact ⟨ObjectProperty.homMk m, ObjectProperty.hom_ext _ hm⟩

end MainEquivalence
