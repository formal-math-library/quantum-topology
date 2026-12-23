import Canon.Lemmas.MainEquivalence.Isogeny.CurveLifts
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LiftedOuterChains

/-!
# Lifting a chain on the curve with a lift of a part

A chain of modifications on the curve with a lift of a part along a map of groups is seen by the map
to the image of the lift.  When this map factors over the chain induced by a chain of the first
group, over the same operation and an isomorphism of algebras, the chain of the first group is a
lift of the whole: it gets the square roots of the given chain.

## Main results

* `MainEquivalence.exists_rootedGlobalChain_over`: square roots for a chain of the first group.
* `MainEquivalence.exists_rootedGlobalMap_eq`: maps of induced chains with roots.
* `MainEquivalence.exists_hom_toCurveLifts_of_curveChain`: chains with such a factorisation lift.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory.Tori
  SatakeTheory.HeckeKernel

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ)))

/-- **A chain on the curve has roots** if a chain with roots maps to the chain that it induces. -/
theorem exists_rootedGlobalChain_over {E : RootedGlobalChain.{u, w} L₂}
    {P : GlobalChain.{u, w} X (hopfGroup k H₁)} (χ : E.chain ⟶ (globalChainFunctor φ X).obj P) :
    ∃ (A : RootedGlobalChain.{u, w} L₁) (h : A.chain = P)
      (n : E ⟶ (rootedGlobalFunctor X i).obj A),
        RootedGlobalChain.Hom.chain n ≫ (globalChainFunctor φ X).map (eqToHom h) = χ := by
  let T := inducedGlobal φ P
  let o := GlobalChain.Hom.operation χ
  have key (c : GlobalCut P.operation) : ∃ (N : ModuleCat.{u} P.algebra)
      (hN : Module.Invertible P.algebra N)
      (sq : N →ₗ[P.algebra] N →ₗ[P.algebra] bunLine L₂ (T.chain.cutBundle c.1 c.2))
      (hs : Function.Surjective (TensorProduct.lift sq)),
      ∃ m : E.rootPoint (c.lift o) ⟶
        (⟨T.chain.cutBundle c.1 c.2, N, hN, sq, hs⟩ : SquareRootPoint L₂),
        m.point = GlobalChain.cutMap χ (le_refl (c.1.lift o)) :=
    exists_squareRootPoint_push (E.rootPoint (c.lift o))
      (GlobalChain.cutMap χ (le_refl (c.1.lift o)))
  choose N hN sq hs m hm using key
  let sq' (c : GlobalCut P.operation) :
      N c →ₗ[P.algebra] N c →ₗ[P.algebra] bunLine L₁ (P.cutBundle c.1 c.2) :=
    (sq c).compr₂ (T.cutLine i c).symm.toLinearMap
  have hc (c) (x y : N c) : T.square i (sq' c) x y = sq c x y :=
    (T.cutLine i c).apply_symm_apply _
  have hs' (c) : Function.Surjective (TensorProduct.lift (sq' c)) := by
    rw [TensorProduct.lift_compr₂]
    exact (T.cutLine i c).symm.surjective.comp (hs c)
  let A : RootedGlobalChain.{u, w} L₁ := ⟨P, N, hN, sq', hs'⟩
  let r (c : GlobalCut P.operation) :
      E.rootPoint (c.lift o) ⟶ ((rootedGlobalFunctor X i).obj A).rootPoint c :=
    { point := (m c).point
      root := (m c).root
      root_smul := (m c).root_smul
      span_range_root := (m c).span_range_root
      map_square := fun x y => ((m c).map_square x y).trans (hc c _ _).symm }
  refine ⟨A, rfl, ⟨χ, fun {D c} h => RootedGlobalChain.castPoint h ≫ r c, ?_⟩, ?_⟩
  · rintro D c rfl
    exact (Category.id_comp _).trans (hm c)
  · exact (congrArg (χ ≫ ·) ((globalChainFunctor φ X).map_id P)).trans (Category.comp_id χ)

/-- **A map of induced chains with roots comes from the chains** if the map without roots does. -/
theorem exists_rootedGlobalMap_eq {A B : RootedGlobalChain.{u, w} L₁} {c : A.chain ⟶ B.chain}
    {g : (rootedGlobalFunctor X i).obj A ⟶ (rootedGlobalFunctor X i).obj B}
    (h : RootedGlobalChain.Hom.chain g = (globalChainFunctor φ X).map c) :
    ∃ ν : A ⟶ B, RootedGlobalChain.Hom.chain ν = c ∧ (rootedGlobalFunctor X i).map ν = g := by
  obtain ⟨gc, r, hr⟩ := g
  dsimp only at h
  subst h
  let T := inducedGlobal φ A.chain
  let S := inducedGlobal φ B.chain
  let q {D : GlobalCut A.chain.operation} {d : GlobalCut B.chain.operation}
      (e : D = d.lift (GlobalChain.Hom.operation c)) : A.rootModule D →+ B.rootModule d :=
    (r e).root
  have hs {D : GlobalCut A.chain.operation} {d : GlobalCut B.chain.operation}
      (e : D = d.lift (GlobalChain.Hom.operation c)) (x y : A.rootModule D) :
      L₁.map (GlobalChain.cutMap c (congrArg Subtype.val e).le) (A.square D x y) =
        B.square d (q e x) (q e y) := by
    refine (S.cutLine i d).injective ((T.map_cutLine S i c (congrArg Subtype.val e).le _).symm.trans
      (Eq.trans ?_ ((r e).map_square x y)))
    rw [hr e]
    rfl
  have hq {D : GlobalCut A.chain.operation} {d : GlobalCut B.chain.operation}
      (e : D = d.lift (GlobalChain.Hom.operation c)) (a : A.chain.algebra) (x : A.rootModule D) :
      q e (a • x) = (GlobalChain.Hom.map c).hom a • q e x := by
    refine ((r e).root_smul a x).trans ?_
    rw [hr e]
    rfl
  exact ⟨⟨c, fun e => ⟨GlobalChain.cutMap c (congrArg Subtype.val e).le, q e, hq e,
    (r e).span_range_root, hs e⟩, fun _ => rfl⟩, rfl, RootedGlobalChain.Hom.ext' rfl
      fun _ _ => rfl⟩

section Lifts

variable {ρ σ : ModuleOperation.{u + 1}} {o : ρ ⟶ σ}

variable {i} in
/-- The map from a chain to the image of the lift of its part. -/
abbrev curveOuterMap (b : (curveLifts i o).obj) :
    b.fst.1 ⟶ (rootedGlobalFunctor X i).obj b.snd.1 :=
  transportHom (rootedCurveBase L₂) (rootedCurveBase_exists_lift L₂) o b.fst ≫ b.iso.hom.1

/-- A chain maps to the image of a lift that is compatible with the lift of its part. -/
theorem nonempty_hom_toCurveLifts {b : (curveLifts i o).obj} {a : (rootedCurveFibre L₁ ρ).obj}
    (m : b.fst ⟶ (curveFibreMap i ρ).obj a) (hm : IsIso ((rootedCurveBase L₂).map m.1).2)
    (ν : a.1 ⟶ b.snd.1) (h : m.1 ≫ (rootedGlobalFunctor X i).map ν = curveOuterMap b) :
    Nonempty (b ⟶ (toCurveLifts i o).obj a) := by
  obtain ⟨n, hn⟩ := exists_hom_to_transportObj (p := rootedCurveBase L₁)
    (p' := rootedCurveBase L₂) (G := rootedGlobalFunctor X i) (hG := rfl)
    (hlift := rootedCurveBase_exists_lift L₁)
    (hfac := rootedCurveBase_existsUnique_factor L₁)
    (hlift' := rootedCurveBase_exists_lift L₂)
    (hfac' := rootedCurveBase_existsUnique_factor L₂) (x := b.fst) (y := b.snd) b.iso m hm ν h
  exact ⟨⟨m, n, hn⟩⟩

/-- The operations under the map to the image of the lift. -/
theorem operation_curveOuterMap (b : (curveLifts i o).obj) :
    GlobalChain.Hom.operation (RootedGlobalChain.Hom.chain (curveOuterMap b)) =
      eqToHom b.fst.2 ≫ o ≫ eqToHom b.snd.2.symm :=
  let p := rootedCurveBase L₂
  let t := transportHom p (rootedCurveBase_exists_lift L₂) o b.fst
  (congrArg Prod.fst (p.map_comp t b.iso.hom.1)).trans ((congrArg₂ (· ≫ ·) (congrArg Prod.fst
    (map_transportHom p (rootedCurveBase_exists_lift L₂) o b.fst))
      (fiber_map_fst p b.iso.hom)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (o ≫ ·) (eqToHom_trans _ _))))))

/-- The algebras under the map to the image of the lift are isomorphic. -/
theorem isIso_map_curveOuterMap (b : (curveLifts i o).obj) :
    IsIso (GlobalChain.Hom.map (RootedGlobalChain.Hom.chain (curveOuterMap b))) := by
  let p := rootedCurveBase L₂
  have hR := rootedCurveBase_exists_lift L₂
  have i₁ : IsIso (p.map b.iso.hom.1).2 := by
    have : IsIso b.iso.hom.1 := ⟨b.iso.inv.1, congrArg Subtype.val b.iso.hom_inv_id,
      congrArg Subtype.val b.iso.inv_hom_id⟩
    exact inferInstanceAs (IsIso ((p ⋙ CategoryTheory.Prod.snd _ _).map b.iso.hom.1))
  refine (congrArg IsIso ((congrArg Prod.snd (p.map_comp (transportHom p hR o b.fst)
    b.iso.hom.1)).trans (congrArg (· ≫ (p.map b.iso.hom.1).2) (congrArg Prod.snd
      (map_transportHom p hR o b.fst))))).mpr ?_
  exact @IsIso.comp_isIso _ _ _ _ _ (eqToHom (transportObj_snd p hR o b.fst)) _ inferInstance i₁

/-- **A chain on the curve with a lift of its part lifts** if its map to the image factors over a
chain of the first group with its operation and its algebra. -/
theorem exists_hom_toCurveLifts_of_curveChain {b : (curveLifts i o).obj}
    {P : GlobalChain.{u, u + 1} X (hopfGroup k H₁)} (eP : P.operation = ρ) (c : P ⟶ b.snd.1.chain)
    (χ : b.fst.1.chain ⟶ (globalChainFunctor φ X).obj P)
    (ho : GlobalChain.Hom.operation χ = eqToHom (b.fst.2.trans eP.symm))
    (hm : IsIso (GlobalChain.Hom.map χ))
    (h : χ ≫ (globalChainFunctor φ X).map c = RootedGlobalChain.Hom.chain (curveOuterMap b)) :
    ∃ a : (rootedCurveFibre L₁ ρ).obj, a.1.chain = P ∧ Nonempty (b ⟶ (toCurveLifts i o).obj a) := by
  obtain ⟨A, hA, n, hn⟩ := exists_rootedGlobalChain_over i χ
  subst hA
  obtain rfl : RootedGlobalChain.Hom.chain n = χ :=
    (Category.comp_id _).symm.trans ((congrArg (RootedGlobalChain.Hom.chain n ≫ ·)
      ((globalChainFunctor φ X).map_id A.chain).symm).trans hn)
  let a : (rootedCurveFibre L₁ ρ).obj := ⟨A, eP⟩
  let m : b.fst ⟶ (curveFibreMap i ρ).obj a :=
    ⟨n, IsHomLift.of_fac' _ _ _ b.fst.2 eP (ho.trans ((eqToHom_trans b.fst.2
      eP.symm).symm.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)))⟩
  let w : (rootedCurveBase L₂).obj ((rootedGlobalFunctor X i).obj A) ⟶
      (rootedCurveBase L₂).obj ((rootedGlobalFunctor X i).obj b.snd.1) :=
    Prod.mkHom (GlobalChain.Hom.operation ((globalChainFunctor φ X).map c))
      (GlobalChain.Hom.map ((globalChainFunctor φ X).map c))
  obtain ⟨g, ⟨hg, hng⟩, -⟩ := rootedCurveBase_existsUnique_factor L₂ n (curveOuterMap b) w
    (Prod.ext (congrArg GlobalChain.Hom.operation h) (congrArg GlobalChain.Hom.map h))
  have hc : (globalChainFunctor φ X).map c = RootedGlobalChain.Hom.chain g :=
    (LanglandsSpectral.GlobalChain.existsUnique_factor (RootedGlobalChain.Hom.chain n)
      (RootedGlobalChain.Hom.chain (curveOuterMap b)) (GlobalChain.Hom.operation
        ((globalChainFunctor φ X).map c)) (GlobalChain.Hom.map ((globalChainFunctor φ X).map c))
          (congrArg GlobalChain.Hom.operation h) (congrArg GlobalChain.Hom.map h)).unique
            ⟨rfl, rfl, h⟩ ⟨congrArg Prod.fst hg, congrArg Prod.snd hg,
              congrArg RootedGlobalChain.Hom.chain hng⟩
  obtain ⟨ν, -, hν⟩ := exists_rootedGlobalMap_eq i hc.symm
  exact ⟨a, rfl, nonempty_hom_toCurveLifts i m hm ν ((congrArg (n ≫ ·) hν).trans hng)⟩

/-- Chains with such a factorisation have a point in the image of the chains of the first group. -/
theorem not_mem_pointsOff_of_curveChain {b : (curveLifts i o).obj}
    {P : GlobalChain.{u, u + 1} X (hopfGroup k H₁)} (hP : Nontrivial P.algebra)
    (eP : P.operation = ρ) (c : P ⟶ b.snd.1.chain)
    (χ : b.fst.1.chain ⟶ (globalChainFunctor φ X).obj P)
    (ho : GlobalChain.Hom.operation χ = eqToHom (b.fst.2.trans eP.symm))
    (hm : IsIso (GlobalChain.Hom.map χ))
    (h : χ ≫ (globalChainFunctor φ X).map c = RootedGlobalChain.Hom.chain (curveOuterMap b)) :
    b ∉ pointsOff (toCurveLifts i o) := by
  obtain ⟨a, rfl, ⟨l⟩⟩ := exists_hom_toCurveLifts_of_curveChain i eP c χ ho hm h
  exact not_mem_pointsOff_of_hom l hP

end Lifts

end MainEquivalence
