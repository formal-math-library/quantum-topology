import Canon.Lemmas.DerivedGeometry.Postnikov.SplitAugmentation
import Canon.Lemmas.LanglandsSpectral.LS.Chart.SplitCospanFamily
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.Proofs.SurjectiveSquare
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.SplitTrivialPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Proofs.PostnikovLocal

/-!
# Classifying stacks are local along the squares of split sequences

For a smooth affine group `H` over a field of characteristic zero the classifying stack is local
along the square of a split sequence `M → M₁ → M₀` over `R → R'` in every nonzero degree, and in
degree zero when `M₀ = 0`: the square is a member of a family over semifree algebras, on whose
self-intersection of the atlas it is a pullback along a surjection.

## Main results

* `LanglandsSpectral.exists_edge_to_of_section`: edges to a given end over a map with a section.
* `LanglandsSpectral.mem_range_of_splitAugment`: points over `T ⊕ N[m]` in the image of an atlas.
* `LanglandsSpectral.exists_lift_cospanDiagram_of_inl`: lifts of cospans, back along the left leg.
* `LanglandsSpectral.SplitSemilinearSequence.isLocalAlong_cone_of_isClassifyingStack`,
  `LanglandsSpectral.SplitSemilinearSequence.isLocalAlong_cone_classifyingStack`: the locality.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet InfinityCat InfinityCat.LeftLocalization InfinityCat.mappingFibration
open CommDGAlgCat

noncomputable section

open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne _root_.LanglandsSpectral

section Atlas

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {E W : Over (animatedAlgebras k : SSet.{u + 1})} {p : E ⟶ W}

/-- **Along a map with a section every point over the target is the end of an edge.** -/
theorem exists_edge_to_of_section {X : SSet.{u + 1}} {q : X ⟶ animatedAlgebras k}
    (hq : leftFibrations q) {P P' : CommDGAlgCat.{u} k} {f : P ⟶ P'} {s : P' ⟶ P}
    (hs : s ≫ f = 𝟙 P') (y : X _⦋0⦌) (hy : q.app _ y = resolvedPoint P') :
    ∃ d : X _⦋1⦌, X.δ 0 d = y ∧ q.app _ d = (resolutionEdge f).edge := by
  obtain ⟨a, ha₁, ha⟩ := hq.exists_lift_edge y (resolutionEdge s).edge
    ((resolutionEdge s).src_eq.trans hy.symm)
  obtain ⟨σ⟩ := nonempty_compStruct_resolutionEdge s f hs
  have hid : (resolutionEdge (𝟙 P')).edge = (Edge.id (q.app _ y)).edge := by
    rw [resolutionEdge_id, hy]
  have hid' : ((Edge.id y).map q).edge = (Edge.id (q.app _ y)).edge := by rw [Edge.map_id]
  obtain ⟨d, hd, -⟩ := hq.exists_comparison (Edge.mk a ha₁ rfl) (Edge.id y)
    (b := Edge.mk (resolutionEdge f).edge
      ((resolutionEdge f).src_eq.trans (by
        rw [SSet.δ_naturality_apply, ha, (resolutionEdge s).tgt_eq]))
      ((resolutionEdge f).tgt_eq.trans hy.symm))
    (Edge.CompStruct.mk σ.simplex (σ.d₂.trans ha.symm) σ.d₀ (σ.d₁.trans (hid.trans hid'.symm)))
  exact ⟨d.edge, d.tgt_eq, hd⟩

/-- **A cospan of points in the image lifts**, when the self-intersection lifts backwards along
the left leg. -/
theorem exists_lift_cospanDiagram_of_inl (hW : leftFibrations W.hom) (hp : leftFibrations p.left)
    (hE : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp E.hom)
    (D : WalkingCospan ⥤ CommDGAlgCat.{u} k)
    (hl : ∀ r : (pullback p.left p.left) _⦋0⦌,
      (pullback.snd p.left p.left ≫ p.left ≫ W.hom).app _ r =
          resolvedPoint (D.obj WalkingCospan.one) →
        ∃ d : (pullback p.left p.left) _⦋1⦌, (pullback p.left p.left).δ 0 d = r ∧
          (pullback.snd p.left p.left ≫ p.left ≫ W.hom).app _ d =
            (resolutionEdge (D.map WalkingCospan.Hom.inl)).edge)
    (y : Over.mk (resolvedDiagram D) ⟶ W)
    (hy : ∀ j, y.left.app _ j ∈ Set.range (p.left.app (op ⦋0⦌))) : ∃ e, e ≫ p = y := by
  have := animatedAlgebras.quasicategory k
  let bl := y.left.app _ (cospanInl.{u + 1})
  let br := y.left.app _ (cospanInr.{u + 1})
  have hbl : W.hom.app _ bl = (resolutionEdge (D.map WalkingCospan.Hom.inl)).edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w y) _) _).trans
      (resolvedDiagram_edge D _)
  obtain ⟨er, her⟩ : W.left.δ 1 br ∈ Set.range (p.left.app (op ⦋0⦌)) := by
    rw [← SSet.δ_naturality_apply]
    exact hy _
  obtain ⟨dr, -, hdr⟩ := hp.exists_lift_edge er br her.symm
  obtain ⟨dl, hdl₀, hdl⟩ := hW.exists_edge_to_of_backLift hp (by rwa [Over.w p]) bl
    (by rw [← SSet.δ_naturality_apply]; exact hy _) (E.left.δ 0 dr)
    (by
      rw [SSet.δ_naturality_apply, hdr]
      exact (SSet.δ_naturality_apply y.left 0 _).symm.trans
        ((congrArg (y.left.app _)
          ((nerve.edgeMk (AsSmall.up.map WalkingCospan.Hom.inr)).tgt_eq.trans
          (nerve.edgeMk (AsSmall.up.map WalkingCospan.Hom.inl)).tgt_eq.symm)).trans
          (SSet.δ_naturality_apply y.left 0 _)))
    fun r hr => by
      obtain ⟨d, hd, hd'⟩ := hl r (hr.trans (by
        rw [SSet.δ_naturality_apply, hbl,
          (resolutionEdge (D.map WalkingCospan.Hom.inl)).tgt_eq]))
      exact ⟨d, hd, hd'.trans hbl.symm⟩
  obtain ⟨F, hF, -, -⟩ := exists_lift_cospan p.left y.left dl dr hdl hdr hdl₀
  exact ⟨Over.homMk F (by rw [← Over.w p, ← Category.assoc, hF]; exact Over.w y),
    Over.OverMorphism.ext hF⟩

/-- **Points over `T ⊕ N[m]` are in the image when their projections are**, for a stack local
along the square of the split extension. -/
theorem mem_range_of_splitAugment (hback : HasBackLifts p) (hW : leftFibrations W.hom)
    (hp : leftFibrations p.left) (hE : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp E.hom)
    (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
    [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (m : ℕ)
    (hloc : SSet.IsLocalAlong (coneInclusion (splitSquareZero k T N (m : ℤ)).squareCone) W)
    {x z : W.left _⦋0⦌} (d : Edge x z)
    (hd : W.hom.app _ d.edge = (resolutionEdge (splitAugment k T N (m : ℤ))).edge)
    (hz : z ∈ Set.range (p.left.app (op ⦋0⦌))) : x ∈ Set.range (p.left.app (op ⦋0⦌)) :=
  mem_range_apex_of_square hback hW hp hE (squareZeroShift_connective k T N (Int.natCast_nonneg m))
    (fun _ hi => (Submodule.eq_bot_iff _).2 fun _ hx => eq_zero_of_mem_degreeZeroDeg hi.ne hx)
    (splitSquareZero k T N (m : ℤ)) (bijective_homologyZeroMap_splitBottom T N m) hloc
    (c := cornerAugment k T N m (WithInitial.of WalkingCospan.left))
    (map_cornerAugment k T N m WithInitial.star (WithInitial.of WalkingCospan.left)
      (WithInitial.starInitial.to _))
    (isHomologyBijective_cornerAugment k T N m).1 d hd hz

end Atlas

namespace ExtendedRing

open _root_.LanglandsSpectral.ExtendedRing

variable {k : Type u} [CommRing k] {R R' A : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] [CommRing A] [Algebra k A] {φ : R →ₐ[k] A}

/-- Along a bijection nothing changes. -/
theorem bijective_inr (hφ : Function.Bijective φ) (ψ : R →ₐ[k] R') :
    Function.Bijective (inr φ ψ) := by
  let e := AlgEquiv.ofBijective φ hφ
  have h : ∀ r, ψ.comp e.symm.toAlgHom (φ r) = AlgHom.id k R' (ψ r) := fun r =>
    congrArg ψ (e.symm_apply_apply r)
  let L := ExtendedRing.lift (ψ.comp e.symm.toAlgHom) (AlgHom.id k R') h
  refine ⟨Function.LeftInverse.injective (g := L) (lift_inr _ _ h), fun x => ⟨L x, ?_⟩⟩
  refine algHom_ext (f := (inr φ ψ).comp L) (g := AlgHom.id k _) (fun a => ?_) (fun b => ?_) x
  · obtain ⟨r, rfl⟩ := hφ.2 a
    show inr φ ψ (L (inl φ ψ (φ r))) = inl φ ψ (φ r)
    rw [lift_inl, inl_apply_eq_inr]
    exact congrArg (inr φ ψ) (h r)
  · exact congrArg (inr φ ψ) (lift_inr _ _ h b)

end ExtendedRing

namespace SplitSemilinearSequence

open _root_.LanglandsSpectral.SplitSemilinearSequence

variable {k : Type u} [Field k] [CharZero k] {R R' : Type u} [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {ψ : R →ₐ[k] R'} {M M₁ M₀ : Type u}
  [AddCommGroup M] [Module R M] [Module k M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
  [IsScalarTower k R M]
  [AddCommGroup M₁] [Module R' M₁] [Module k M₁] [Module R'ᵐᵒᵖ M₁] [IsCentralScalar R' M₁]
  [IsScalarTower k R' M₁]
  [AddCommGroup M₀] [Module R' M₀] [Module k M₀] [Module R'ᵐᵒᵖ M₀] [IsCentralScalar R' M₀]
  [IsScalarTower k R' M₀]
  (Q : SplitSemilinearSequence ψ M M₁ M₀) (m : ℕ)

/-- **The square of a split sequence is a member of a family**, up to maps bijective on
homology. -/
theorem exists_family_comparison :
    ∃ (S₀ : StrictSemifree k) (e : S₀.obj.zeroHomology ≃ₐ[k] R)
      (α : coneFunctor (Q.cone (m : ℤ)) ⟶ (Q.family e m).obj (Under.mk (𝟙 S₀))),
      ∀ l, IsHomologyBijective (α.app l) := by
  let A₀ := CommAlgCat.of k R
  let S₀ : StrictSemifree k := ⟨(resolvedObj k A₀).1, (resolvedObj k A₀).2⟩
  let e : S₀.obj.zeroHomology ≃ₐ[k] R :=
    AlgEquiv.ofBijective (resolvedZeroProj A₀) (bijective_resolvedZeroProj A₀)
  let c : Under S₀ := Under.mk (𝟙 S₀)
  let φ := underZeroMap e c
  have hφ : Function.Bijective φ :=
    (show Function.Bijective (zeroHomologyMap (𝟙 S₀.obj)) by
      rw [zeroHomologyMap_id]; exact Function.bijective_id).comp e.symm.bijective
  have hr : Function.Bijective (ExtendedRing.inr φ ψ) := ExtendedRing.bijective_inr hφ ψ
  let ν := (ExtendedModule.oneTmul φ M).toAddMonoidHom
  let ν₁ := (ExtendedModule.oneTmul (ExtendedRing.inr φ ψ) M₁).toAddMonoidHom
  let ν₀ := (ExtendedModule.oneTmul (ExtendedRing.inr φ ψ) M₀).toAddMonoidHom
  have hν : ∀ t x, ν (t • x) = φ t • ν x :=
    fun t x => (ExtendedModule.oneTmul φ M).map_smulₛₗ t x
  have hν₁ : ∀ t x, ν₁ (t • x) = ExtendedRing.inr φ ψ t • ν₁ x :=
    fun t x => (ExtendedModule.oneTmul (ExtendedRing.inr φ ψ) M₁).map_smulₛₗ t x
  have hν₀ : ∀ t x, ν₀ (t • x) = ExtendedRing.inr φ ψ t • ν₀ x :=
    fun t x => (ExtendedModule.oneTmul (ExtendedRing.inr φ ψ) M₀).map_smulₛₗ t x
  refine ⟨S₀, e, coneNatOfMaps Q (Q.underExtend e c) φ (ExtendedRing.inr φ ψ)
    (fun r => (ExtendedRing.inl_apply_eq_inr r).symm) ν hν ν₁ hν₁ ν₀ hν₀ (fun x => ?_)
    (fun x => (Q.extendProj_tmul φ 1 x).symm) m, ?_⟩
  · refine Eq.symm ((Q.extendIncl_tmul φ 1 x).trans ?_)
    exact congrArg (fun a => ExtendedModule.tmul (ExtendedRing.inr φ ψ) a (Q.incl x))
      (map_one (ExtendedRing.inl φ ψ))
  · have hs : ∀ {T T' N N' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
        [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
        [IsScalarTower k T N] [AddCommGroup N'] [Module k N'] [Module T' N'] [Module T'ᵐᵒᵖ N']
        [IsCentralScalar T' N'] [IsScalarTower k T' N'] (g : T →ₐ[k] T') (μ : N →+ N')
        (hμ : ∀ t x, μ (t • x) = g t • μ x), Function.Bijective g → Function.Bijective μ →
          IsHomologyBijective (shiftNat g μ hμ (m : ℤ)) :=
      fun g μ hμ hg hμb => isHomologyBijective_of_surjective _
        (bijective_shiftNat g μ hμ hg hμb _).2 fun a ha _ => ⟨0, map_zero _, by
          rw [(bijective_shiftNat g μ hμ hg hμb _).1 (ha.trans (map_zero _).symm), map_zero]⟩
    intro l
    match l with
    | WithInitial.star => exact hs φ ν hν hφ (ExtendedModule.bijective_oneTmul hφ M)
    | WithInitial.of WalkingCospan.left =>
      exact hs _ ν₁ hν₁ hr (ExtendedModule.bijective_oneTmul hr M₁)
    | WithInitial.of WalkingCospan.one =>
      exact hs _ ν₀ hν₀ hr (ExtendedModule.bijective_oneTmul hr M₀)
    | WithInitial.of WalkingCospan.right =>
      exact isHomologyBijective_of_surjective (CommDGAlgCat.ofAlgebraMap φ) hφ.2
        fun a ha _ => ⟨0, map_zero _, by rw [hφ.1 (ha.trans (map_zero φ).symm), map_zero]⟩

omit [CharZero k] [Module k M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [IsScalarTower k R M] in
/-- The left leg is bijective on `H₀` in nonzero degree. -/
theorem bijective_homologyZeroMap_leftLeg {j : ℤ} (hj : j ≠ 0) :
    Function.Bijective (homologyZeroMap (Q.leftLeg j)) := by
  let r₁ := RingEquiv.ofBijective _ (bijective_shiftZeroClass (k := k) (T := R') (N := M₁) hj)
  let r₀ := RingEquiv.ofBijective _ (bijective_shiftZeroClass (k := k) (T := R') (N := M₀) hj)
  have h : ⇑(homologyZeroMap (Q.leftLeg j)) = r₀ ∘ r₁.symm := funext fun x => by
    obtain ⟨t, rfl⟩ := r₁.surjective x
    exact (shiftZeroClass_natural j (AlgHom.id k R') Q.proj Q.proj_smul t).trans
      (congrArg r₀ (r₁.symm_apply_apply t).symm)
  rw [h]
  exact r₀.bijective.comp r₁.symm.bijective

section Atlas

variable {E W : Over (animatedAlgebras k : SSet.{u + 1})} {p : E ⟶ W}
  (hback : HasBackLifts p) (hW : leftFibrations W.hom) (hp : leftFibrations p.left)
  (hE : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp E.hom)
  (y : Over.mk (resolvedDiagram (cospan (Q.leftLeg (m : ℤ))
    (SplitSemilinearSequence.rightLeg ψ M₀ (m : ℤ)))) ⟶ W)

include hback hW hp hE in
omit [Module k M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [IsScalarTower k R M] in
/-- Points on the cospan in the image of an atlas lift. -/
theorem exists_lift_cone (hm : m ≠ 0 ∨ Subsingleton M₀)
    (hy : ∀ j, y.left.app _ j ∈ Set.range (p.left.app (op ⦋0⦌))) : ∃ e, e ≫ p = y := by
  refine exists_lift_cospanDiagram_of_inl hW hp hE
    (cospan (Q.leftLeg (m : ℤ)) (SplitSemilinearSequence.rightLeg ψ M₀ (m : ℤ))) (fun r hr => ?_) y
    hy
  rcases hm with hm | hm
  · exact hback (squareZeroShift_connective k R' M₁ (Int.natCast_nonneg m))
      (squareZeroShift_connective k R' M₀ (Int.natCast_nonneg m))
      (Q.bijective_homologyZeroMap_leftLeg (Int.natCast_ne_zero.2 hm)) r hr
  · let s := shiftNat (AlgHom.id k R') (0 : M₀ →+ M₁) (fun _ _ => (smul_zero _).symm) (m : ℤ)
    have hs : s ≫ Q.leftLeg (m : ℤ) = 𝟙 _ :=
      hom_ext_apply fun x => TrivSqZeroExt.ext
        ((fst_extensionMap (AlgHom.id k R') Q.proj Q.proj_smul _).trans
          (fst_extensionMap (AlgHom.id k R') (0 : M₀ →+ M₁) (fun _ _ => (smul_zero _).symm) x))
        (Subsingleton.elim (α := M₀) _ _)
    have hI : leftFibrations
        (pullback.snd p.left p.left ≫ p.left ≫ W.hom) :=
      MorphismProperty.comp_mem leftHornInclusions.rlp _ _
        (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hp)
        (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hp hW)
    exact exists_edge_to_of_section hI hs r hr

include hback hW hp hE in
omit [Module k M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [IsScalarTower k R M] in
/-- All points on the cospan are in the image when the one on the discrete corner is. -/
theorem mem_range_cone
    (hloc : SSet.IsLocalAlong (coneInclusion (splitSquareZero k R' M₁ (m : ℤ)).squareCone) W)
    (hy : y.left.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.right) :
      (nerve (AsSmall.{u + 1} WalkingCospan)) _⦋0⦌) ∈ Set.range (p.left.app (op ⦋0⦌)))
    (v : (nerve (AsSmall.{u + 1} WalkingCospan)) _⦋0⦌) :
    y.left.app (op ⦋0⦌) v ∈ Set.range (p.left.app (op ⦋0⦌)) := by
  obtain ⟨⟨j⟩, rfl⟩ := ComposableArrows.mk₀_surjective v
  let D := cospan (Q.leftLeg (m : ℤ)) (SplitSemilinearSequence.rightLeg ψ M₀ (m : ℤ))
  have hedge : ∀ {i j : WalkingCospan} (g : i ⟶ j),
      W.hom.app _ ((nerve.edgeMk (AsSmall.up.map g)).map y.left).edge =
        (resolutionEdge (D.map g)).edge := fun g =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w y) _) _).trans
      (resolvedDiagram_edge D g)
  have ho := hp.range_edge
    ((nerve.edgeMk (AsSmall.up.map WalkingCospan.Hom.inr)).map y.left) hy
  match j with
  | WalkingCospan.right => exact hy
  | WalkingCospan.one => exact ho
  | WalkingCospan.left =>
    -- follow the point to the algebra of the left corner
    let d₁ := (nerve.edgeMk (AsSmall.up.map WalkingCospan.Hom.inl)).map y.left
    let a₀ := splitAugment k R' M₀ (m : ℤ)
    let a₁ := splitAugment k R' M₁ (m : ℤ)
    have hd₁ : W.hom.app _ d₁.edge = (resolutionEdge (Q.leftLeg (m : ℤ))).edge :=
      hedge WalkingCospan.Hom.inl
    obtain ⟨b, hb₁, hb⟩ := hW.exists_lift_edge (W.left.δ 0 d₁.edge) (resolutionEdge a₀).edge
      ((resolutionEdge a₀).src_eq.trans (by
        rw [SSet.δ_naturality_apply, hd₁, (resolutionEdge (Q.leftLeg (m : ℤ))).tgt_eq]))
    let d₂ := Edge.mk b (hb₁.trans d₁.tgt_eq) rfl
    have hcomp : Q.leftLeg (m : ℤ) ≫ a₀ = a₁ :=
      hom_ext_apply fun x => fst_extensionMap (AlgHom.id k R') Q.proj Q.proj_smul x
    obtain ⟨s⟩ := nonempty_compStruct_resolutionEdge (Q.leftLeg (m : ℤ)) a₀ hcomp
    obtain ⟨d, hd, -⟩ := hW.exists_composite d₁ d₂
      (b := Edge.mk (resolutionEdge a₁).edge
        ((resolutionEdge a₁).src_eq.trans (by
          rw [← d₁.src_eq, SSet.δ_naturality_apply, hd₁,
            (resolutionEdge (Q.leftLeg (m : ℤ))).src_eq]))
        ((resolutionEdge a₁).tgt_eq.trans (by
          rw [SSet.δ_naturality_apply, hb, (resolutionEdge a₀).tgt_eq])))
      (Edge.CompStruct.mk s.simplex (s.d₂.trans hd₁.symm) (s.d₀.trans hb.symm) s.d₁)
    exact mem_range_of_splitAugment hback hW hp hE R' M₁ m hloc d hd (hp.range_edge d₂ ho)

end Atlas

/-- **A classifying stack is local along the square of a split sequence.** -/
theorem isLocalAlong_cone_of_isClassifyingStack {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.Smooth k H] (hT : InfinityCat.IsEquivalence (toAnimated k))
    {S : Over (animatedAlgebras k : SSet.{u + 1})} {η : classifyingPoints k H ⟶ S}
    (hη : IsUniversalMapTo IsDerivedStack η)
    (hloop : IsInitialOver (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget S.left) ≫
        arrowSource S.left)
      ((torsorArrows η).app _ (universalPair (Translation.torsor (CommAlgCat.of k k)))))
    (hm : m ≠ 0 ∨ Subsingleton M₀) : SSet.IsLocalAlong (coneInclusion (Q.cone (m : ℤ))) S := by
  have := animatedAlgebras.quasicategory k
  have hS := hη.1
  have hpost := isPostnikovLocal_of_isClassifyingStack hT hη hloop
  have hback : HasBackLifts (torsorAtlas η) := hasBackLifts_torsorAtlas η hT hη.1 hloop
  have hE := rlp_slice_torsorVertex _ η hη.1 (isStronglyInitial_ofAlgebraFunctor_ground k)
  have hp : leftFibrations (torsorAtlas η).left :=
    have := hη.1.innerFibration
    have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
    leftFibrations_sliceEnd _
  obtain ⟨S₀, e, α, hα⟩ := Q.exists_family_comparison m
  have hdeg : ∀ (T : Type u) [CommRing T] [Algebra k T], ∀ i < 0,
      (CommDGAlgCat.ofAlgebra k T).obj.deg i = ⊥ := fun T _ _ i hi =>
    (Submodule.eq_bot_iff _).2 fun _ hx => eq_zero_of_mem_degreeZeroDeg hi.ne hx
  refine (isLocalAlong_resolvedDiagram_iff α (fun l => ?_)
    (fun l => Q.family_connective e m l _) hα hS).2 ?_
  · match l with
    | WithInitial.star => exact squareZeroShift_connective k _ _ (Int.natCast_nonneg m)
    | WithInitial.of WalkingCospan.left =>
      exact squareZeroShift_connective k _ _ (Int.natCast_nonneg m)
    | WithInitial.of WalkingCospan.one =>
      exact squareZeroShift_connective k _ _ (Int.natCast_nonneg m)
    | WithInitial.of WalkingCospan.right => exact hdeg R
  refine isLocalAlong_member_of_atlas hT (Q.family e m) (Q.familyUnit e m)
    (Q.family_connective e m) (fun l _ _ f _ => Q.isPushout_familyUnit e m l f)
    (fun l _ _ f hf => Q.isFlatMap_family e m l f hf) WalkingCospan.right (fun T l hl => ?_)
    (torsorAtlas η) hη.2.1 hp hE (mem_locallyIn_range_torsorAtlas hT hη) (fun T => ?_)
    (fun T y hy => ?_) (fun T y hy v => ?_) (Under.mk (𝟙 S₀))
  · exact Q.exists_retraction_familyUnit e m l hl T
  · obtain ⟨w, hw, -⟩ := exists_isStronglyInitial_torsorIntersection η hS hloop
    let P := Q.underExtend e T
    exact isLocalAlong_surjectiveSquare_of_isStronglyInitial (P.shiftNat_leftLeg (m : ℤ))
      (P.existsUnique_cone m) (squareZeroShift_connective k _ _ (Int.natCast_nonneg m))
      (squareZeroShift_connective k _ _ (Int.natCast_nonneg m)) (hdeg _)
      (squareZeroShift_connective k _ _ (Int.natCast_nonneg m)) (P.surjective_leftLeg m) hT
      (leftFibrations_torsorIntersection η hS) hw
  · obtain ⟨z, hz⟩ := (Q.underExtend e T).exists_lift_cone m hback hS hp hE
      (Over.homMk y.left (Over.w y)) (hm.imp id fun h => subsingleton_underCorner e h T) hy
    exact ⟨Over.homMk z.left (Over.w z), Over.OverMorphism.ext (congrArg CommaMorphism.left hz :)⟩
  · exact (Q.underExtend e T).mem_range_cone m hback hS hp hE
      (Over.homMk y.left (Over.w y)) (hpost.split _ _ m) hy v

/-- **The classifying stack of an affine group of finite type is local along the square of a split
sequence.** -/
theorem isLocalAlong_cone_classifyingStack {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
    (hη : IsClassifyingStack k H η) (hm : m ≠ 0 ∨ Subsingleton M₀) :
    SSet.IsLocalAlong (coneInclusion (Q.cone (m : ℤ))) Z.obj :=
  have := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  Q.isLocalAlong_cone_of_isClassifyingStack m (isEquivalence_toAnimated k) hη
    (isInitialOver_torsorArrows_of_finiteType hη _) hm

end SplitSemilinearSequence

end SatakeTheory.RankOne.LanglandsSpectral

end
