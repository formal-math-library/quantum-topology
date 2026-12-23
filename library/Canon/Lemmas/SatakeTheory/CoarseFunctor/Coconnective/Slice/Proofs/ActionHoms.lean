import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.DiscMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.Proofs.SlicePoint
import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ActionGerbe
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourDetection

/-!
# Maps of the Hecke stack from maps of discs

Let one Hecke colour act, and let two chains receive a bundle with a root at their start.  A map of
the discs of the colour that carries the bundle to itself is that of one map of the chains under the
bundle.

## Main results

* `SatakeTheory.CoarseFunctor.existsUnique_actionHom`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement MonoidalCategory
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral SSet Opposite
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.HeckeActionOperad SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open SatakeTheory.Tori

namespace SatakeTheory.CoarseFunctor

/-- Maps to a part that are equal up to equalities agree along these. -/
theorem postcomp_eq_precomp {ρ ρ₁ ρ₂ : ModuleOperation.{u + 1}} {τ τ₁ τ₂ : ColourOperation.{u + 1}}
    (h₁ : ρ₁ = ρ) (h₂ : ρ₂ = ρ) (k₁ : τ₁ = τ) (k₂ : τ₂ = τ) {c : CrossMap ρ τ} {c₁ : CrossMap ρ₁ τ₁}
    {c₂ : CrossMap ρ₂ τ₂} (e₁ : HEq c₁ c) (e₂ : HEq c₂ c) :
    c₁.postcomp (eqToHom (k₁.trans k₂.symm)) = c₂.precomp (eqToHom (h₁.trans h₂.symm)) := by
  subst h₁ h₂ k₁ k₂
  obtain rfl := eq_of_heq e₁
  obtain rfl := eq_of_heq e₂
  exact (Category.comp_id (obj := InfinityCat.Operation HeckeActionOperad.toFinPtd.{u + 1}) _).trans
    (Category.id_comp (obj := InfinityCat.Operation HeckeActionOperad.toFinPtd.{u + 1}) _).symm

/-- Cuts of equal operations. -/
theorem lift_eqToHom {ρ ρ₁ ρ₂ : ModuleOperation.{u + 1}} (h₁ : ρ₁ = ρ) (h₂ : ρ₂ = ρ)
    (D : GlobalCut ρ) : D.lift (eqToHom h₁) =
      (D.lift (eqToHom h₂)).lift (eqToHom (h₁.trans h₂.symm)) := by
  rw [lift_lift, eqToHom_trans]

/-- Labels of equal operations. -/
theorem labelMap_eqToHom {ρ ρ₁ ρ₂ : ModuleOperation.{u + 1}} (h₁ : ρ₁ = ρ) (h₂ : ρ₂ = ρ) (i) :
    ModuleOperation.labelMap (eqToHom h₁) i = ModuleOperation.labelMap
      (eqToHom (h₁.trans h₂.symm)) (ModuleOperation.labelMap (eqToHom h₂) i) := by
  subst h₁ h₂
  have key : ∀ {ρ : ModuleOperation.{u + 1}} (i : Fin ρ.tgt.size),
      ModuleOperation.labelMap (𝟙 ρ) i = i := fun _ => rfl
  rw [eqToHom_refl, key, key]

/-- Every label of an equal operation is that of one. -/
theorem exists_labelMap_eqToHom {ρ ρ₁ : ModuleOperation.{u + 1}} (h₁ : ρ₁ = ρ)
    (i : Fin ρ₁.tgt.size) : ∃ j, ModuleOperation.labelMap (eqToHom h₁) j = i := by
  subst h₁
  exact ⟨i, rfl⟩

section Chains

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {s : ℕ} {e : Fin 1 → Fin s}

/-- The map of the operations of two actions. -/
def actionHom (a a' : (actionFibre L e).obj) : a.1.chain.operation ⟶ a'.1.chain.operation :=
  eqToHom ((operation_eq ((forgetCurveRoots L _).obj a)).trans
    (operation_eq ((forgetCurveRoots L _).obj a')).symm)

variable {a a' : (actionFibre L e).obj}

/-- It keeps the labels. -/
theorem labelMap_actionHom (i : Fin s) :
    labelAt ((forgetCurveRoots L _).obj a) i =
      ModuleOperation.labelMap (actionHom a a') (labelAt ((forgetCurveRoots L _).obj a') i) :=
  labelMap_eqToHom (operation_eq ((forgetCurveRoots L _).obj a))
    (operation_eq ((forgetCurveRoots L _).obj a')) i

/-- Points that agree at the labels of the action agree. -/
theorem points_eq_of_labelAt {φ : a.1.chain.algebra ⟶ a'.1.chain.algebra}
    (h : ∀ j : Fin s, a'.1.chain.points (labelAt ((forgetCurveRoots L _).obj a') j) =
      testHom φ ≫ a.1.chain.points (labelAt ((forgetCurveRoots L _).obj a) j)) (i) :
    a'.1.chain.points i =
      testHom φ ≫ a.1.chain.points (ModuleOperation.labelMap (actionHom a a') i) := by
  obtain ⟨j, hj⟩ := exists_labelMap_eqToHom (operation_eq ((forgetCurveRoots L _).obj a')) i
  exact ((congrArg a'.1.chain.points hj).symm.trans (h j)).trans
    (congrArg (testHom φ ≫ a.1.chain.points ·) ((labelMap_actionHom (a' := a') j).trans
      (congrArg (ModuleOperation.labelMap (actionHom a a')) hj)))

/-- It keeps the cuts. -/
theorem cutAt_eq_lift (D : GlobalCut (mapOperation (colourAction.{u + 1} 0 e))) :
    cutAt ((forgetCurveRoots L _).obj a) D =
      (cutAt ((forgetCurveRoots L _).obj a') D).lift (actionHom a a') :=
  lift_eqToHom (operation_eq ((forgetCurveRoots L _).obj a))
    (operation_eq ((forgetCurveRoots L _).obj a')) D

end Chains

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {a a' : (actionFibre L e).obj}

/-- A map of the discs of two actions, over their colour. -/
def colourDiscHom (g : (colourDisc hG a).point ⟶ (colourDisc hG a').point)
    (hg : ChainPoint.Hom.operation (RootedChainPoint.Hom.chain g) =
      eqToHom ((colourDisc_operation hG a).trans (colourDisc_operation hG a').symm)) :
    colourDisc hG a ⟶ colourDisc hG a' where
  operation := eqToHom ((discPoint_obj_operation hG s _).trans
    (discPoint_obj_operation hG s _).symm)
  point := g
  operation_eq := by
    rw [hg, eqToHom_trans, eqToHom_trans, eqToHom_map]

/-- The map of algebras to the disc of the colour is invertible. -/
instance isIso_map_crossDisc (a : (actionFibre L e).obj) : IsIso (crossDisc hG a).chain.map := by
  obtain ⟨h, hm⟩ := exists_map_crossDisc hG a
  exact hm ▸ inferInstance

/-- The node of the disc after the modification. -/
abbrev discEnd (a : (actionFibre L e).obj) :
    ChainNode (colourDisc hG a).colourChain.chain.operation :=
  (ChainPoint.endNode (colourDisc_isHecke hG a)).around Set.univ

/-- It sees the last bundle. -/
theorem lift_discEnd (a : (actionFibre L e).obj) :
    (crossDisc hG a).chain.operation.lift ((colourDisc hG a).colourChain.node (discEnd hG a)) =
      (cutAt ((forgetCurveRoots L _).obj a) (finish _)).1 :=
  (lift_colourNodes ((forgetCurveRoots L _).obj a) (crossDisc hG a).chain
    (operation_crossDisc hG a).1 (operation_crossDisc hG a).2 (colourDisc_isHecke hG a)).2


omit [Algebra.FiniteType k H] in
/-- A chain of one colour has two bundles. -/
theorem eq_start_or_eq_finish_cutAt (a : (actionFibre L e).obj)
    (c : GlobalCut a.1.chain.operation) :
    c = cutAt ((forgetCurveRoots L _).obj a) (GlobalCut.start _) ∨
      c = cutAt ((forgetCurveRoots L _).obj a) (finish _) := by
  obtain ⟨D, rfl⟩ := exists_cutAt_eq ((forgetCurveRoots L _).obj a) c
  exact ((isStep_colourAction e).eq_start_or_eq_finish D).imp (congrArg _) (congrArg _)

/-- There is one step on the disc. -/
theorem heckeInputs_colourDisc (a : (actionFibre L e).obj) :
    (FactorisationOperation.heckeInputs (colourDisc hG a).point.chain.operation).Subsingleton := by
  rw [colourDisc_operation]
  exact fun i _ j _ => Subsingleton.elim (α := Fin 1) i j

/-- It has a run. -/
theorem nonempty_rootSet_colourDisc (a : (actionFibre L e).obj) :
    Nonempty (RootSet (colourDisc hG a).point.chain.operation) := by
  rw [colourDisc_operation]
  exact ⟨⟨{(0 : Fin 1)}, fun _ ha => ⟨rfl, congrArg some ha⟩, Set.singleton_nonempty _,
    fun _ _ h _ => by
      obtain ⟨_, ⟨_, hd⟩, -⟩ := Relation.TransGen.head'_iff.1 h
      exact hd.elim⟩⟩

variable {b : (squareRootGerbe L).obj}

section Point

variable {A A' : RootedGlobalChain.{u, u + 1} L} {c : GlobalCut A.chain.operation}
    {c' : GlobalCut A'.chain.operation}

/-- The map of algebras under one to a root of a chain. -/
def pointBase (m : b ⟶ A.rootPoint c) :
    ((squareRootGerbeProj L).obj b).algebra ⟶ A.chain.algebra :=
  ((squareRootGerbeProj L).map m).map

/-- The map of bundles under one to a root of a chain. -/
def pointTorsor (m : b ⟶ A.rootPoint c) :
    MapOver (X ◁ testHom (pointBase m)) (cutWhole A.chain c)
      ((squareRootGerbeProj L).obj b).torsor :=
  ((squareRootGerbeProj L).map m).torsor

omit [Algebra.FiniteType k H] in
/-- The map of bundles of a composite with one of roots of chains. -/
theorem pointTorsor_comp {m : b ⟶ A.rootPoint c} {m' : b ⟶ A'.rootPoint c'}
    {w : A.rootPoint c ⟶ A'.rootPoint c'} (h : m ≫ w = m') :
    (pointTorsor m').hom = (rootTorsor w).hom ≫ (pointTorsor m).hom := by
  subst h
  rfl

end Point

/-- The first bundle on the disc, in the given bundle, by way of that on the curve. -/
theorem startMapOver_hom (m : b ⟶ (rootFunctor L (GlobalCut.start _)).obj a) :
    (startMapOver hG m).hom = (discToCut (crossDisc hG a).chain (discStart hG a)
      (lift_discStart hG a).ge).hom ≫ (pointTorsor (A := a.1)
        (c := cutAt ((forgetCurveRoots L _).obj a) (GlobalCut.start _)) m).hom :=
  rfl

/-- Maps from the disc of the colour are determined by those from the chain. -/
theorem eq_of_postcomp_crossDisc {F : RootedColourChain.{u, u + 1} k H X}
    {g g' : colourDisc hG a ⟶ F}
    (ho : RootedColourChain.Hom.operation g = RootedColourChain.Hom.operation g')
    (h : (crossDisc hG a).postcomp hχ g = (crossDisc hG a).postcomp hχ g') : g = g' := by
  have hm : (crossDisc hG a).chain.map ≫ ChainPoint.Hom.map (RootedChainPoint.Hom.chain g.point) =
      (crossDisc hG a).chain.map ≫ ChainPoint.Hom.map (RootedChainPoint.Hom.chain g'.point) :=
    congrArg (fun x => x.chain.map) h
  refine (colourChainInclusion χ hχ).map_injective ?_
  have hb : (HeckeChain.toBase χ hχ).map ((colourChainInclusion χ hχ).map g) =
      (HeckeChain.toBase χ hχ).map ((colourChainInclusion χ hχ).map g') :=
    Prod.ext (congrArg (InfinityCat.KeptOperation.toWhole algebraEmbedding).map ho)
      ((cancel_epi (crossDisc hG a).chain.map).1 hm)
  exact (existsUnique_factor_of_leftFibrations hG (toColourDisc hG a) _ _
    ((HeckeChain.toBase χ hχ).map_comp _ _).symm).unique ⟨rfl, rfl⟩ ⟨hb.symm, h.symm⟩

variable [IsAlgClosed k]

/-- **Maps of chains from a bundle are maps of their discs that carry it along.** -/
theorem existsUnique_actionHom (m : b ⟶ (rootFunctor L (GlobalCut.start _)).obj a)
    (m' : b ⟶ (rootFunctor L (GlobalCut.start _)).obj a')
    (g : (colourDisc hG a).point ⟶ (colourDisc hG a').point)
    (hg : ChainPoint.Hom.operation (RootedChainPoint.Hom.chain g) =
      eqToHom ((colourDisc_operation hG a).trans (colourDisc_operation hG a').symm))
    (φ : a.1.chain.algebra ⟶ a'.1.chain.algebra)
    (hm : ((squareRootGerbeProj L).map m).map ≫ φ = ((squareRootGerbeProj L).map m').map)
    (hφ : φ ≫ (crossDisc hG a').chain.map =
      (crossDisc hG a).chain.map ≫ ChainPoint.Hom.map (RootedChainPoint.Hom.chain g))
    (hp : ∀ i, a'.1.chain.points (labelAt ((forgetCurveRoots L _).obj a') i) =
      testHom φ ≫ a.1.chain.points (labelAt ((forgetCurveRoots L _).obj a) i))
    (hn : discStart hG a ≤ (discStart hG a').lift
      (ChainPoint.Hom.operation (RootedChainPoint.Hom.chain g)))
    (hs : (ChainPoint.pushTorsor (RootedChainPoint.Hom.chain g) (L := Set.univ)
        (L' := Set.univ) (n := ChainPoint.startNode (colourDisc_isHecke hG a))
        (n' := ChainPoint.startNode (colourDisc_isHecke hG a')) hn).hom ≫
      (startMapOver hG m).hom = (startMapOver hG m').hom) :
    ∃! ψ : a ⟶ a', m ≫ (rootFunctor L (GlobalCut.start _)).map ψ = m' ∧ discHom hG ψ = g := by
  obtain ⟨w, hw, hmw, hwu⟩ : ∃ w : a.1.rootPoint (cutAt ((forgetCurveRoots L _).obj a)
      (GlobalCut.start _)) ⟶ a'.1.rootPoint (cutAt ((forgetCurveRoots L _).obj a')
        (GlobalCut.start _)), rootBase w = φ ∧ m ≫ w = m' ∧
          ∀ w', rootBase w' = φ → m ≫ w' = m' → w' = w := by
    obtain ⟨w, ⟨hw, hmw⟩, hwu⟩ := (squareRootGerbe L).existsUnique_factor m m' φ hm
    exact ⟨w, hw, hmw, fun w' h h' => hwu w' ⟨h, h'⟩⟩
  subst hw
  have hr := pushTorsor_eq_of_comp (crossDisc hG a).chain (crossDisc hG a').chain g
    (n := ChainPoint.startNode (colourDisc_isHecke hG a))
    (n' := ChainPoint.startNode (colourDisc_isHecke hG a')) hn (lift_discStart hG a).ge
    (lift_discStart hG a').ge hφ.symm (rootTorsor w) (pointTorsor (A := a.1)
      (c := cutAt ((forgetCurveRoots L _).obj a) (GlobalCut.start _)) m)
    (eq_of_heq ((heq_comp rfl rfl rfl HEq.rfl ((heq_comp rfl rfl rfl HEq.rfl HEq.rfl).trans
      (heq_of_eq (startMapOver_hom hG m).symm))).trans ((heq_of_eq hs).trans
        ((heq_of_eq (startMapOver_hom hG m')).trans (heq_comp rfl rfl rfl HEq.rfl
          ((heq_of_eq (pointTorsor_comp hmw)).trans (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)))))))
  obtain ⟨D⟩ := nonempty_rootSet_colourDisc hG a'
  obtain ⟨ψ, ⟨h₁, h₂, h₃⟩, hψ⟩ := existsUnique_rootedHom_of_disc hχ (crossDisc hG a)
    (crossDisc hG a') (colourDiscHom hG g hg) rfl (colourDisc_isHecke hG a)
    (colourDisc_isHecke hG a') (heckeInputs_colourDisc hG a') D (o := actionHom a a')
    (postcomp_eq_precomp (operation_eq ((forgetCurveRoots L _).obj a))
      (operation_eq ((forgetCurveRoots L _).obj a')) (operation_crossDisc hG a).1
      (operation_crossDisc hG a').1 (operation_crossDisc hG a).2 (operation_crossDisc hG a').2)
    (lift_discStart hG a) (lift_discStart hG a') (cutAt_eq_lift _)
    (d := cutAt ((forgetCurveRoots L _).obj a') (finish _))
    (fun h => (isStep_colourAction e).finish_ne_start (cutAt_injective _ h)) (lift_discEnd hG a')
    (eq_start_or_eq_finish_cutAt a') w (points_eq_of_labelAt hp) hφ.symm hn
    (eq_of_heq ((heq_comp rfl rfl rfl HEq.rfl HEq.rfl).trans
      ((heq_of_eq hr).trans (heq_comp rfl rfl rfl HEq.rfl HEq.rfl))))
  let ψ' : a ⟶ a' :=
    ⟨ψ, IsHomLift.of_fac' _ _ _ a.2 a'.2 (h₁.trans (by simp [actionHom]; rfl))⟩
  have hd : ∀ θ : a ⟶ a', discHom hG θ = g → (discPoint hG s).map ((chainColour hG e).map θ) =
      colourDiscHom hG g hg := fun θ hθ =>
    RootedColourChain.Hom.ext' (discPoint_map_operation hG s _) hθ
  refine ⟨ψ', ⟨(congrArg (m ≫ ·) (h₂ _)).trans hmw, ?_⟩, fun θ ⟨hθ, hθ'⟩ => Subtype.ext
    (hψ θ.1 ⟨hom_operation ((forgetCurveRoots L _).map θ), ?_, ?_⟩)⟩
  · exact congrArg RootedColourChain.Hom.point (eq_of_postcomp_crossDisc hG
      (g := (discPoint hG s).map ((chainColour hG e).map ψ')) (g' := colourDiscHom hG g hg)
      (discPoint_map_operation hG s _) ((crossDisc_naturality hG ψ').symm.trans h₃))
  · have e₁ : (crossDisc hG a).chain.map ≫
        ChainPoint.Hom.map (RootedChainPoint.Hom.chain (discHom hG θ)) =
          rootBase (rootHom θ (GlobalCut.start _)) ≫ (crossDisc hG a').chain.map :=
      (congrArg CrossChain.map (crossDisc_chain_naturality hG θ)).symm.trans
        (congrArg (· ≫ (crossDisc hG a').chain.map)
          (congrArg BunPoint.Hom.map (rootHom_point θ (GlobalCut.start _))).symm)
    rw [hθ', ← hφ] at e₁
    exact fun _ => hwu (rootHom θ (GlobalCut.start _)) ((cancel_mono _).1 e₁.symm) hθ
  · exact (crossDisc_naturality hG θ).trans (congrArg _ (hd θ hθ'))

end SatakeTheory.CoarseFunctor
end
