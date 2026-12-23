import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.LeafValues

/-!
# Values of members of a section over steps

An edge of the family on correspondences over the convolution of steps and one over the inert map
to a step may have one start.  Then the value of the first at that step of a point is the value of
the end of the second on the Grassmannian.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `SatakeTheory.app_point_eq_of_map_eq`: values of faces of simplices;
* `SatakeTheory.iff_of_isStep_of_member`: the values at a step.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsStatement.FactorisationOperation LanglandsTheory
  LanglandsTheory.UnitAssociative

namespace SatakeTheory

section Faces

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {B E : SSet.{u + 1}} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{u + 1}}
  {n m : ℕ} {σ : ComposableArrows O n} {τ : ComposableArrows O m} {θ : Fin (m + 1) →o Fin (n + 1)}
  {s : partPoints ω σ ⟶ E} {hs : IsCorrespondenceSection ω β p σ s} {t : partPoints ω τ ⟶ E}
  {ht : IsCorrespondenceSection ω β p τ t}

/-- **The values of a simplex of the family on correspondences at the parts of a face are those of
the face.** -/
theorem app_point_eq_of_map_eq
    (h : (correspondenceFamily ω β p).map (SimplexCategory.mkHom θ).op ⟨σ, s, hs⟩ = ⟨τ, t, ht⟩)
    {x : SubOperation π τ} {x' : SubOperation π σ} (h₁ : x'.first = θ x.first)
    (h₂ : x'.level = θ x.level) (h₃ : x'.last = θ x.last) (hr : x'.root ≍ x.root)
    (P : PartPoint ω τ x) (P' : PartPoint ω σ x') (hv : P'.val = P.val) :
    s.app _ P'.point = t.app _ P.point := by
  obtain ⟨h, h'⟩ := Sigma.mk.inj_iff.1 h
  subst h
  obtain rfl : partPoints.restrict ω σ θ ≫ s = t := congrArg Subtype.val (eq_of_heq h')
  obtain rfl := eq_restrict_obj x x' h₁ h₂ h₃ hr
  refine congrArg (s.app (op ⦋0⦌)) (app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_)
  · refine P'.fst_point.trans ((ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _
      _ _ : partPoints.restrict ω σ θ ≫ _ = _) (op ⦋0⦌)) P.point).trans ?_).symm
    exact (congrArg ((nerveMap (SubOperation.restrict σ θ)).app (op ⦋0⦌)) P.fst_point).trans
      (ComposableArrows.ext₀ rfl)
  · exact hv.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_snd _ _ _ : partPoints.restrict ω σ θ ≫ _ = _) (op ⦋0⦌)) P.point).symm

end Faces

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {p : ℕ}
  (i : Fin (p + 1))
  {s : partPoints (spaceOperations k H X) (stepsChain.{u} (p := p)) ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k)
    stepsChain s)
  {t : partPoints (spaceOperations k H X) (inertChain.{u} i) ⟶ moduleFamily k}
  {ht : IsCorrespondenceSection (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k)
    (inertChain i) t}
  (hst : (localHeckeSheaves k H X).δ 1 ⟨stepsChain, s, hs⟩ =
    (localHeckeSheaves k H X).δ 1 ⟨inertChain i, t, ht⟩)
  {M : (localHeckeSheaves k H X) _⦋0⦌}
  (htM : (localHeckeSheaves k H X).δ 0 ⟨inertChain i, t, ht⟩ = M)
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
  (hinert : ∀ (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))),
    ∀ c j, Koszul.fibre (levelEdgeMap ((inertMove i a ha).map t)).indexHom j = {c} →
      ((levelEdgeMap ((inertMove i a ha).map t)).maps j).IsQuasiIsoAt c)
  {Pr : ∀ v : (moduleFamily k) _⦋0⦌, Fin (vertexTuple v).index.card → Prop}
  (hPr : ∀ {v w : (moduleFamily k) _⦋0⦌} (e : SSet.Edge v w) {i j},
    Koszul.fibre (levelEdgeMap e).indexHom j = {i} → ((levelEdgeMap e).maps j).IsQuasiIsoAt i →
      (moduleFamilyToAlgebra k).app _ e.edge =
        (DGAlgebra k).σ 0 ((moduleFamilyToAlgebra k).app _ v) → (Pr v i ↔ Pr w j))

include hst htM hinert hPr in
/-- **The value at a step has the properties of the value of the member on the Grassmannian** that
quasi-isomorphisms over a constant algebra keep. -/
theorem iff_of_isStep_of_member
    (P : PartPoint (spaceOperations k H X) (stepsChain.{u} (p := p)) stepsWhole)
    {Y : RootedChainPoint.{u, u + 1} k H X} (hY : chainsOf P.val = ComposableArrows.mk₀ Y)
    {y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebrasOf P.val)
    (hstep : IsStep i Y (deRhamPointObject _ y).obj.point)
    (c : Fin (stepsWhole.{u} (p := p)).leaves.card)
    (hc : (stepsWhole.{u} (p := p)).leaves.orderEmbOfFin rfl c = i)
    (j : Fin (vertexTuple (Prestack.sectionValue _ (grassmannianRestriction M hM) y)).index.card) :
    Pr (s.app _ P.point) (leafPosition hs P c) ↔
      Pr (Prestack.sectionValue _ (grassmannianRestriction M hM) y) j := by
  classical
  let τ : ComposableArrows FactorisationOperad.{u + 1} 0 :=
    ComposableArrows.mk₀ (steps.{u + 1} (p + 1))
  let τ' : ComposableArrows FactorisationOperad.{u + 1} 0 :=
    ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} 0))
  let stepAt : SubOperation FactorisationOperad.toFinPtd τ := ⟨0, 0, 0, le_rfl, le_rfl, i⟩
  obtain ⟨Q, S, l, q, g, ⟨hY₀, hQ₀, hl, el⟩, ⟨hS₀, hQ₀', hq, eq⟩, hS₁, hG₀, hg, eg⟩ := hstep
  let R := algebrasOf P.val
  obtain ⟨A, hA, hA', -⟩ := exists_chain_of_spacePoint P.val
  obtain rfl : A = Y := congrArg (fun c : ComposableArrows _ 0 => c.obj 0) (hA.symm.trans hY)
  have hQR : Q.chain.algebra = reducedAlgebraOf R := hl.symm.trans hA'
  have hSR : S.chain.algebra = reducedAlgebraOf R := hq.trans hQR
  obtain ⟨vQ, hvQ, hvQR, hvQω⟩ := exists_spacePoint R Q hQR
  obtain ⟨vS, hvS, hvSR, hvSω⟩ := exists_spacePoint R S hSR
  obtain ⟨hvG, hvGR⟩ := chainsOf_grassmannianParts y
  -- the points over the parts
  have hQω := hvQω.trans (ComposableArrows.ext₀ hQ₀ : ComposableArrows.mk₀ Q.chain.operation =
    ComposableArrows.mk₀ (stepPart i))
  obtain ⟨PQ, hPQ⟩ := exists_partPoint (ω := spaceOperations k H X) (stepAtStart i) vQ hQω
  obtain ⟨PQ', hPQ'⟩ := exists_partPoint (ω := spaceOperations k H X) (inertStart i) vQ hQω
  obtain ⟨PQ₀, hPQ₀⟩ := exists_partPoint (ω := spaceOperations k H X) stepAt vQ hQω
  have hSω : (spaceOperations k H X).app _ vS = ComposableArrows.mk₀
      ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0)) :=
    hvSω.trans (ComposableArrows.ext₀ hS₀)
  let PG₀ : PartPoint (spaceOperations k H X) τ' (singlePart (heckeColour 0)) :=
    ⟨(grassmannianParts k H X 0).app _ y, by
      have h : grassmannianParts k H X 0 ≫ pullback.fst _ _ =
          SSet.const (ComposableArrows.mk₀ (singlePart (heckeColour 0))) := by
        rw [grassmannianParts]
        exact pullback.lift_fst _ _ _
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) y).trans
        (const_app_zero _ _)⟩
  obtain ⟨PG, hPG⟩ := exists_partPoint (ω := spaceOperations k H X) (inertEnd i) PG₀.val
    (PG₀.ω_val.trans (ComposableArrows.ext₀ rfl))
  -- the edges over the parts
  obtain ⟨r₁, -, hr₁β, hr₁ω⟩ := exists_spaceEdge R hA' hQR l (congrArg Prod.snd el) hY rfl hvQ hvQR
  obtain ⟨r₂, -, hr₂β, hr₂ω⟩ :=
    exists_spaceEdge R hSR hQR q (congrArg Prod.snd eq) hvS hvSR hvQ hvQR
  obtain ⟨r₃, -, hr₃β, hr₃ω⟩ := exists_spaceEdge R hSR (hg.symm.trans hSR) g
    (congrArg Prod.snd eg) hvS hvSR hvG (hvGR.trans hy)
  obtain ⟨e₁, he₁, he₁r⟩ := exists_edge (ω := spaceOperations k H X) (wholeToStep i) r₁.edge
    (hr₁ω.trans ((congrArg ComposableArrows.mk₁ (congrArg Prod.fst el)).trans
      ((mk₁_conj hY₀ (toStepPart i) hQ₀.symm).trans
        (congrArg ComposableArrows.mk₁ (toOperation_wholeToStep i).symm))))
    P PQ r₁.src_eq (r₁.tgt_eq.trans hPQ.symm)
  obtain ⟨e₂, he₂, he₂r⟩ := exists_edge (ω := spaceOperations k H X) (inertToStep i) r₂.edge
    (hr₂ω.trans ((congrArg ComposableArrows.mk₁ (congrArg Prod.fst eq)).trans
      ((mk₁_conj hS₀ (spanToPart i) hQ₀'.symm).trans
        (congrArg ComposableArrows.mk₁ (toOperation_inertToStep i).symm))))
    (pointOf (inertPart i 0) vS hSω) PQ' (r₂.src_eq.trans (val_pointOf _ vS hSω).symm)
    (r₂.tgt_eq.trans hPQ'.symm)
  obtain ⟨e₃, he₃, he₃r⟩ := exists_edge (ω := spaceOperations k H X) (inertToIdentity i) r₃.edge
    (hr₃ω.trans ((congrArg ComposableArrows.mk₁ (congrArg Prod.fst eg)).trans
      ((mk₁_conj hS₁ (spanToIdentity i) hG₀.symm).trans
        (congrArg ComposableArrows.mk₁ (toOperation_inertToIdentity i).symm))))
    (pointOf (inertPart i 1) vS hSω) PG (r₃.src_eq.trans (val_pointOf (inertPart i 1) vS hSω).symm)
    (r₃.tgt_eq.trans hPG.symm)
  -- the leaves
  obtain ⟨d, hd⟩ := exists_leaf_eq (s := (stepAtStart i).leaves) (SubOperation.mem_leaves.2
    ((positionMap_levelEq (wholeToStep i) i).trans rfl) : i ∈ (stepAtStart i).leaves)
  obtain ⟨c₂, hc₂⟩ := exists_leaf_eq (s := (inertPart i 0).leaves) (SubOperation.mem_leaves.2
    ((stepInert_index_eq_some.{u} i).2 rfl) : i ∈ (inertPart i 0).leaves)
  obtain ⟨d₂, hd₂⟩ := exists_leaf_eq (s := (inertStart i).leaves) (SubOperation.mem_leaves.2
    ((positionMap_levelEq (inertToStep i) i).trans rfl) : i ∈ (inertStart i).leaves)
  obtain ⟨d₃, hd₃⟩ := exists_leaf_eq (s := (inertPart i 1).leaves) (a := (0 : Fin 1))
    (SubOperation.mem_leaves.2 ((positionMap_levelEq (inertToIdentity i) _).trans rfl))
  obtain ⟨d₄, hd₄⟩ := exists_leaf_eq (s := (inertEnd i).leaves) (a := (0 : Fin 1))
    (SubOperation.mem_leaves.2 ((positionMap_levelEq (inertToIdentity i) _).trans rfl))
  have hmove : ({c' | SubOperation.leavesMap
      (moveHom (π := FactorisationOperad.toFinPtd) (inertChain.{u} i) (i := 0) (l := 0) (l' := 1)
        (j := 1) le_rfl (Fin.zero_le 1) le_rfl (0 : Fin 1)) c' = some d₃} : Finset _) = {c₂} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun c' _ => ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (leavesMap_eq_some_iff _).2 ?_⟩
      rw [hc₂, hd₃]
      exact (stepInert_index_eq_some.{u} i).2 rfl
    · refine ((inertPart i 0).leaves.orderEmbOfFin rfl).injective (Eq.trans ?_ hc₂.symm)
      exact (stepInert_index_eq_some.{u} i).1
        (SubOperation.mem_leaves.1 ((inertPart i 0).leaves.orderEmbOfFin_mem rfl c'))
  -- the same values on restricted chains
  have same : ∀ {v v' : (moduleFamily k) _⦋0⦌} (_ : v = v') (a : Fin (vertexTuple v).index.card)
      (a' : Fin (vertexTuple v').index.card), (a : ℕ) = a' → (Pr v a ↔ Pr v' a') := by
    rintro v _ rfl a a' h
    rw [Fin.ext h]
  obtain ⟨⟨ν, r, hr⟩, hN⟩ : ∃ N, (localHeckeSheaves k H X).δ 1 ⟨inertChain.{u} i, t, ht⟩ = N :=
    ⟨_, rfl⟩
  obtain rfl : ν = τ := (congrArg Sigma.fst hN).symm.trans (ComposableArrows.ext₀ rfl)
  have hQQ : s.app _ PQ.point = t.app _ PQ'.point :=
    (app_point_eq_of_map_eq (hst.trans hN) (x := stepAt) (x' := stepAtStart i) rfl rfl rfl HEq.rfl
      PQ₀ PQ (hPQ.trans hPQ₀.symm)).trans (app_point_eq_of_map_eq hN (x := stepAt)
        (x' := inertStart i) rfl rfl rfl HEq.rfl PQ₀ PQ' (hPQ'.trans hPQ₀.symm)).symm
  obtain ⟨μ, m, hm⟩ := M
  obtain rfl : τ' = μ := hM.symm
  have hGG : t.app _ PG.point = m.app _ PG₀.point :=
    app_point_eq_of_map_eq htM (x := singlePart (heckeColour 0)) (x' := inertEnd i) rfl rfl rfl
      HEq.rfl PG₀ PG hPG
  have hval : Prestack.sectionValue _ (grassmannianRestriction ⟨τ', m, hm⟩ hM) y =
      m.app _ PG₀.point := sectionValue_grassmannianRestriction hm y
  have hone : ∀ a : Fin (vertexTuple (m.app _ PG₀.point)).index.card, (a : ℕ) = 0 := fun a => by
    have h := card_section_point hm PG₀
    rw [leaves_singlePart] at h
    omega
  have hlow : ∀ d : Fin (inertEnd i).leaves.card, (d : ℕ) = 0 :=
    val_eq_zero_of_subset_singleton fun a _ =>
      Finset.mem_singleton.2 (Subsingleton.elim (α := Fin 1) a 0)
  refine (iff_of_levelEdge hs hPr he₁ rfl (by rw [he₁r]; exact hr₁β)
    (leaves_single_of_eq (wholeToStep i) (hc.trans hd.symm))).trans ?_
  refine (same hQQ _ (leafPosition ht PQ' d₂) ?_).trans ?_
  · exact (val_eq_zero_of_subset_singleton (fun a ha => Finset.mem_singleton.2
      (Option.some_injective _ ((positionMap_levelEq (wholeToStep i) a).symm.trans
        (SubOperation.mem_leaves.1 ha)))) d).trans
      (val_eq_zero_of_subset_singleton (fun a ha => Finset.mem_singleton.2
      (Option.some_injective _ ((positionMap_levelEq (inertToStep i) a).symm.trans
        (SubOperation.mem_leaves.1 ha)))) d₂).symm
  refine (iff_of_levelEdge ht hPr he₂ rfl (by
    rw [he₂r, val_pointOf]
    exact hr₂β.trans (congrArg _ hvSR).symm)
    (leaves_single_of_eq (inertToStep i) (hc₂.trans hd₂.symm))).symm.trans ?_
  refine (iff_of_edge ht hPr (e := inertMove i vS hSω) (fst_inertMove ..) ?_ hmove
    (hinert vS hSω _ _ ?_)).trans ?_
  · rw [snd_inertMove, val_pointOf, SSet.σ_naturality_apply]
  · rw [fibre_eq_leaves ht (fst_inertMove ..), hmove, Finset.map_singleton]
    rfl
  refine (iff_of_levelEdge ht hPr he₃ rfl (by
    rw [he₃r]
    exact hr₃β.trans (congrArg _ (hvSR.symm.trans
      (congrArg algebrasOf (val_pointOf (inertPart i 1) vS hSω).symm))))
    (leaves_single_of_eq (inertToIdentity i) (hd₃.trans hd₄.symm))).trans ?_
  refine (same (hGG.trans hval.symm) _ j ?_)
  exact (hlow d₄).trans
    (hone (Fin.cast (congrArg (fun v => (vertexTuple v).index.card) hval) j)).symm

end SatakeTheory

end
