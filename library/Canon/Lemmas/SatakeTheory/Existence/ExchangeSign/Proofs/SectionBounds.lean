import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceValueBounds

/-!
# Bounds for the product of two steps

A section over the points of two steps has bounded leaves when its values at points over a field
with a step of shape `l` vanish above `-⟨2ρ, l⟩`.  Then the product of its values at the steps
vanishes above `-⟨2ρ, l₀ + l₁⟩` at points with steps of shapes `l₀` and `l₁`.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main definitions

* `SatakeTheory.HasLeafBound`: the bound at the steps.

## Main results

* `SatakeTheory.forall_homologyVanishes_of_steps`: the bound at points with roots;
* `SatakeTheory.forall_homologyVanishes_of_sliceSteps`: the bound on the slice of chains.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory CommDGAlgCat
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsStatement.FactorisationOperation LanglandsTheory LanglandsTheory.UnitAssociative
open LanglandsTheory.Translations (stepsOperation stepSlice)
open LanglandsTheory.Hecke (RootedFibre forgetObj sliceForget outputPart toOutputPart
  chainBase_exists_lift chainBase_existsUnique_factor)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : HopfAlgebra.BorelTorus k H Λ)
  {s : partPoints (spaceOperations k H X) pairSteps.{u + 1} ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k)
    pairSteps.{u + 1} s)

/-- The values of a section at the two steps vanish above `-⟨2ρ, l⟩` at points over a field with a
step of shape `l`. -/
def HasLeafBound : Prop :=
  ∀ (P : PartPoint (spaceOperations k H X) pairSteps.{u + 1} (stepsWhole (p := 1)))
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (_ : IsFieldAlgebra R)
    (_ : algebrasOf P.val = algebraVertex R)
    {Y Y' : RootedChainPoint.{u, u + 1} k H X} (_ : chainsOf P.val = ComposableArrows.mk₀ Y)
    (y : Y' ⟶ Y) (_ : (RootedChainPoint.toBase k H X).IsHomLift
      (Prod.mkHom (𝟙 (stepsOperation.{u} 1)) (RootedChainPoint.Hom.chain y).map) y)
    (_ : IsIso (RootedChainPoint.Hom.chain y).map) (i : Fin 2)
    {G : (grassmannianGerbe k H X 0).obj} (_ : IsStep i Y' G.obj.point)
    {l : Λ →+ ℤ} (_ : T.IsDominant l) (_ : HasPositionShape G.obj T l)
    (c : Fin (stepsWhole.{u} (p := 1)).leaves.card)
    (_ : (stepsWhole.{u} (p := 1)).leaves.orderEmbOfFin rfl c = i)
    {n : ℤ} (_ : -(l T.twoRho) < n),
    ((vertexTuple (s.app _ P.point)).obj (leafPosition hs P c)).HomologyVanishes n

variable {T hs} (hbound : HasLeafBound T hs)
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hc : IsPullback (automorphicPoints.toChains k H X)
    (lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
    (lift (smallNerveMap (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve FactorisationOperation.{u + 1} ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations
    (lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
  {m : (Prestack.QCoh (operationFibre (RootedChainPoint.toBase k H X) hR hR'
    (stepsOperation.{u} 1)).deRham : SSet.{u + 1}) _⦋0⦌}
  (θ : SSet.Edge ((sectionsPullback (moduleFamilyProj k)
      (Hecke.fibreSpaceIso hR hR' hc hW _).hom
      (Hecke.fibreSpaceIso_hom_base hR hR' hc hW _)).app _
        (SSet.yonedaEquiv (partValue (σ := pairSteps.{u + 1}) (stepsWhole.{u} (p := 1)) hs))) m.1)
  (hθp : (Prestack.qcohProj _).app _ θ.edge = ComposableArrows.mk₁
    ((SubOperation.toFinPtd pairSteps.{u + 1}).map
      (pushHom (π := FactorisationOperad.toFinPtd) (σ := pairSteps.{u + 1}) (0 : Fin 1))))
  (hθ : IsCoCartesianEdge (Prestack.qcohProj _) θ.edge)

include hbound hθp hθ

/-- **A product over two steps with bounded leaves has at a field point with steps of shapes `l`
nothing above `-⟨2ρ, l₀ + l₁⟩`**: an arrow out of the value at the steps that is coCartesian over
their convolution, read at a point of the fibre with a chain isomorphic to one with those steps. -/
theorem forall_homologyVanishes_of_steps
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hRf : IsFieldAlgebra R)
    {v : (Prestack.dgPoints (operationFibre (RootedChainPoint.toBase k H X) hR hR'
      (stepsOperation.{u} 1)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hv : (Prestack.dgPoints.algebra _).app _ v = algebraVertex R)
    {Y' : RootedChainPoint.{u, u + 1} k H X}
    (y : Y' ⟶ (ClassicalPrestack.classicalPointAt v).1)
    (hy : (RootedChainPoint.toBase k H X).IsHomLift
      (Prod.mkHom (𝟙 (stepsOperation.{u} 1)) (RootedChainPoint.Hom.chain y).map) y)
    (hiso : IsIso (RootedChainPoint.Hom.chain y).map)
    {l : Fin 2 → (Λ →+ ℤ)} (hl : ∀ i, T.IsDominant (l i))
    (hsteps : ∀ i, ∃ G : (grassmannianGerbe k H X 0).obj,
      IsStep i Y' G.obj.point ∧ HasPositionShape G.obj T (l i))
    {n : ℤ} (hn : -((∑ i, l i) T.twoRho) < n) :
    ∀ j, ((Prestack.valueTuple _ m v).obj j).toDGModule.HomologyVanishes n := by
  classical
  intro j
  obtain ⟨P, hPc, hPR, hPv⟩ := exists_partPoint_of_fibrePoint hR @hR' hc hW hs
    (stepsWhole.{u} (p := 1)) v
  let e := evalEdge θ v
  have he : (moduleFamilyToNFin k).app _ e.edge = ComposableArrows.mk₁
      ((SubOperation.toFinPtd pairSteps.{u + 1}).map
        (pushHom (π := FactorisationOperad.toFinPtd) (σ := pairSteps.{u + 1}) (0 : Fin 1))) :=
    (toNFin_evalEdge θ v).trans hθp
  obtain ⟨ha, hb, hidx⟩ := indexHom_levelEdgeMap_eq e he
  -- every position of the start goes to the only position of the end
  have hfib : ∀ c, c ∈ Koszul.fibre (levelEdgeMap e).indexHom j := fun c => by
    obtain ⟨c', rfl⟩ := (finCongr ha).surjective c
    obtain ⟨d, hd⟩ := leavesMap_pushHom (p := 1) c'
    refine mem_fibre.2 ((hidx c').trans ?_)
    refine (congrArg (fun o : Option (Fin _) => o.map (Fin.cast hb)) (hd :
      ((SubOperation.toFinPtd pairSteps.{u + 1}).map (pushHom (π := FactorisationOperad.toFinPtd)
        (σ := pairSteps.{u + 1}) (0 : Fin 1))) c' = some d)).trans ?_
    refine congrArg some (Fin.ext ?_)
    have hd0 : (d : ℕ) = 0 := val_eq_zero_of_subset_singleton (a := (0 : Fin 1))
      (fun b _ => Finset.mem_singleton.2 (Subsingleton.elim (α := Fin 1) b 0)) d
    have hj0 : (j : ℕ) = 0 := val_eq_zero_of_subset_singleton (a := (0 : Fin 1))
      (fun b _ => Finset.mem_singleton.2 (Subsingleton.elim (α := Fin 1) b 0))
      (Fin.cast hb.symm j)
    simp [hd0, hj0]
  let σc := (stepsWhole.{u} (p := 1)).leaves.orderEmbOfFin rfl
  let b : Fin (vertexTuple _).index.card → ℤ :=
    fun c => -(l (σc (Fin.cast ha.symm c)) T.twoRho)
  have hsum : ∑ c ∈ Koszul.fibre (levelEdgeMap e).indexHom j, b c = -((∑ i, l i) T.twoRho) := by
    rw [Finset.eq_univ_iff_forall.2 hfib, AddMonoidHom.finsetSum_apply, ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv ((finCongr ha.symm).trans (Equiv.ofBijective σc
      ⟨σc.injective, fun i => exists_leaf_eq (mem_leaves_stepsWhole i)⟩)) _ _ fun c => rfl
  refine homologyVanishes_eval θ hθ v hv hRf j ⟨Fin.cast ha ⟨0, ?_⟩, hfib _⟩ b
    (fun c _ i hi => ?_) (hsum ▸ hn)
  · exact Finset.card_pos.2 ⟨_, mem_leaves_stepsWhole (0 : Fin 2)⟩
  obtain ⟨G, hstep, hshape⟩ := hsteps (σc (Fin.cast ha.symm c))
  have hleaf := hbound P hRf (hPR.trans hv) hPc y hy hiso _ hstep (hl _) hshape
    (Fin.cast ha.symm c) rfl hi
  have key : ∀ {w w' : (moduleFamily k) _⦋0⦌} (_ : w = w') (d : Fin (vertexTuple w).index.card)
      (d' : Fin (vertexTuple w').index.card), (d : ℕ) = d' →
      ((vertexTuple w').obj d').HomologyVanishes i →
      ((tupleOf w).obj d).toDGModule.HomologyVanishes i := by
    rintro w _ rfl d d' h hv
    obtain rfl : d = d' := Fin.ext h
    exact LanglandsTheory.homologyVanishes_level_iff.1 hv
  exact key hPv c (leafPosition hs P (Fin.cast ha.symm c)) rfl hleaf

/-- **On the slice of steps the values at the field points with steps of shapes `l` vanish above
`-⟨2ρ, l₀ + l₁⟩`**, for a crystal with the pullback to the chains with roots of a product over the
steps with bounded leaves. -/
theorem forall_homologyVanishes_of_sliceSteps
    (w : RootedFibre k H X (outputPart (stepsOperation.{u} 1)))
    {M₀ : Prestack.qcohHo.obj (op (stepSlice 1 (forgetObj w)).deRham)}
    (j₀ : (Prestack.sheafPullback (ClassicalPrestack.deRhamMap (ClassicalPrestack.elementsProj
        (operationFibre (RootedChainPoint.toBase k H X) hR hR' (stepsOperation.{u} 1))
        ((operationTransport (RootedChainPoint.toBase k H X) hR hR'
          (toOutputPart (stepsOperation.{u} 1))).toFunctor ⋙ coyoneda.obj (op w))))).obj
          (SSet.hoObj m) ≅
      (Prestack.sheafPullback (ClassicalPrestack.deRhamMap (sliceForget hR hR' chainBase_exists_lift
        chainBase_existsUnique_factor (toOutputPart (stepsOperation.{u} 1)) w))).obj M₀)
    {l : Fin 2 → (Λ →+ ℤ)} (hl : ∀ i, T.IsDominant (l i))
    {z : (stepSlice 1 (forgetObj w)).obj}
    {z' : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR'
      (toOutputPart (stepsOperation.{u} 1))) w).obj}
    (j : z ⟶ (sliceForget hR hR' chainBase_exists_lift chainBase_existsUnique_factor
      (toOutputPart (stepsOperation.{u} 1)) w).obj z')
    (hz' : IsField z'.1.1.chain.algebra)
    (hsteps : ∀ i, ∃ G : (grassmannianGerbe k H X 0).obj,
      IsStep i z'.1.1 G.obj.point ∧ HasPositionShape G.obj T (l i))
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hRf : IsFieldAlgebra R)
    {y : (Prestack.dgPoints (stepSlice 1 (forgetObj w)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra (stepSlice 1 (forgetObj w)).deRham).app _ y = algebraVertex R)
    (hyz : ClassicalPrestack.classicalPointAt y = z)
    {n : ℤ} (hn : -((l 0 + l 1) T.twoRho) < n) :
    ∀ i, ((Prestack.valueTuple (stepSlice 1 (forgetObj w)).deRham M₀.as.as y).obj
      i).toDGModule.HomologyVanishes n := by
  let TR := operationTransport (RootedChainPoint.toBase k H X) hR hR'
    (toOutputPart (stepsOperation.{u} 1))
  let WR := sliceTotal TR w
  let φ := sliceForget hR hR' chainBase_exists_lift chainBase_existsUnique_factor
    (toOutputPart (stepsOperation.{u} 1)) w
  let t := ClassicalPrestack.elementsProj
    (operationFibre (RootedChainPoint.toBase k H X) hR hR' (stepsOperation.{u} 1))
    (TR.toFunctor ⋙ coyoneda.obj (op w))
  -- a dg point over `z'` with isomorphic algebras
  have hK : IsField (WR.p.obj z') := hz'
  have : IsDomain (WR.p.obj z') := hK.isDomain
  obtain ⟨ε, -⟩ := exists_resolution_reducedComponents (WR.p.obj z')
  obtain ⟨q, ψ, h, hq, hψ⟩ := exists_dgPoint_of_classicalPoint (X := WR) ε
  have hS : IsFieldAlgebra (resolvedAlgebra (ofAlgebra k (WR.p.obj z' : Type u))) := by
    let _ : Field (WR.p.obj z') := hK.toField
    exact isFieldAlgebra_resolvedAlgebra _
  -- its images among the chains of steps and the chains with roots over the steps
  let x := (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap φ)).app _ q
  have hx := (algebra_dgPointsMap (ClassicalPrestack.deRhamMap φ) q).trans hq
  let v := (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap t)).app _ q
  have hv := (algebra_dgPointsMap (ClassicalPrestack.deRhamMap t) q).trans hq
  refine (forall_homologyVanishes_iff_of_classicalHom M₀.as.as hRf hS hy hx
    (eqToHom hyz ≫ j ≫ φ.map ψ ≫ eqToHom (classicalPointAt_dgPointsMap φ q).symm) n).2 ?_
  refine (forall_homologyVanishes_iff_of_pullbackIso _ _ j₀ hq n).1 ?_
  -- the chain of the image
  have hcl : ClassicalPrestack.classicalPointAt v = t.obj (ClassicalPrestack.classicalPointAt q) :=
    classicalPointAt_dgPointsMap t q
  let y' : z'.1.1 ⟶ (ClassicalPrestack.classicalPointAt v).1 :=
    (t.map ψ ≫ eqToHom hcl.symm).1
  refine forall_homologyVanishes_of_steps hbound hR @hR' hc hW θ hθp hθ hS hv y' ?_ ?_ hl hsteps
    ((Fin.sum_univ_two l).symm ▸ hn)
  · refine IsHomLift.of_fac' _ _ _ (Prod.ext z'.1.2 rfl)
      (Prod.ext (ClassicalPrestack.classicalPointAt v).2 rfl) (Prod.ext ?_ ?_)
    · exact (fiber_map_fst (RootedChainPoint.toBase k H X) (t.map ψ ≫ eqToHom hcl.symm)).trans
        (by simp; rfl)
    · rw [prod_comp, prod_comp, eqToHom_snd, eqToHom_snd]
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · let V := operationFibre (RootedChainPoint.toBase k H X) hR hR' (stepsOperation.{u} 1)
    have hmap : V.p.map (t.map ψ ≫ eqToHom hcl.symm) =
        eqToHom (t.w_obj z') ≫ (ε.hom ≫ eqToHom h) ≫
          eqToHom ((t.w_obj _).symm.trans (congrArg V.p.obj hcl.symm)) := by
      rw [Functor.map_comp, eqToHom_map,
        show V.p.map (t.map ψ) = _ from Functor.congr_hom t.w ψ, hψ]
      simp
    change IsIso (V.p.map (t.map ψ ≫ eqToHom hcl.symm))
    rw [hmap]
    infer_instance

end SatakeTheory

end
