import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyClasses
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.InfinityCat.PathFibreProduct.LoopsOfPoint
import Canon.Lemmas.InfinityCat.PathReplacementFibration
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseChange.DiscreteFibreProduct

/-!
# The algebra of the self-intersection of a point

Let `V` be a left fibration over animated algebras corepresented by the image of a semifree
algebra `R`, and `o` a point of `V`.  Factor the map from `R` to the ground ring that `o`
classifies through a cell extension `E` with a quasi-isomorphism to the ground ring.  Then the
fibre product by paths of `o` with itself is corepresented by the image of the pushout of `E` with
itself over `R`: the points of the ground ring form a slice, along which strict fibre products
compute.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 1.1.

## Main results

* `DerivedGeometry.exists_cellExtension_isStronglyInitial_selfIntersection`.
-/

universe u

open CategoryTheory SSet Simplicial SimplicialCategory Opposite Limits CoherentNerve InfinityCat
  MonoidalCategory CartesianMonoidalCategory CommDGAlgCat
open DerivedGeometry.CellExtension
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Edges between images of semifree algebras are images of maps, up to homotopy. -/
theorem exists_resolvedEdge_class_eq (hT : InfinityCat.IsEquivalence (toAnimated k))
    {R S : (semifreeAlgebras k).Obj}
    (e : SSet.Edge ((toAnimated k).app _ (CoherentNerve.vertexOf R))
      ((toAnimated k).app _ (CoherentNerve.vertexOf S))) :
    ∃ f : R.1 ⟶ S.1, HomotopyCategory.homMk e.toTruncated =
      HomotopyCategory.homMk (resolvedEdge f).toTruncated := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  let F := (hoFunctor.map (toAnimated k)).toFunctor
  have : F.IsEquivalence := isEquivalence_hoFunctor_map hT
  let X₁ : hoFunctor.obj (DGAlgebra k) := HomotopyCategory.mk (CoherentNerve.vertexOf R)
  let Y₁ : hoFunctor.obj (DGAlgebra k) := HomotopyCategory.mk (CoherentNerve.vertexOf S)
  obtain ⟨m, hm⟩ := F.map_surjective (X := X₁) (Y := Y₁) (HomotopyCategory.homMk e.toTruncated)
  obtain ⟨φ, rfl⟩ := exists_classOfHom_eq m
  obtain ⟨f, rfl⟩ := exists_homOfMap_eq φ
  refine ⟨f, hm.symm.trans ?_⟩
  have h : DerivedGeometry.edgeOfHom R S (homOfMap f) = morphismEdge (homOfMap f) :=
    SSet.Edge.ext rfl
  show F.map (HomotopyCategory.homMk (DerivedGeometry.edgeOfHom R S (homOfMap f)).toTruncated) = _
  rw [h]
  rfl

/-- **The self-intersection of a point of a corepresented left fibration is corepresented by the
pushout with itself of a cell extension resolving the ground ring.** -/
theorem exists_cellExtension_isStronglyInitial_selfIntersection
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {V : CategoryTheory.Over (animatedAlgebras k : SSet.{u + 1})} (hV : SSet.leftFibrations V.hom)
    {x : V.left _⦋0⦌} (hx : IsStronglyInitial x) {R : (semifreeAlgebras k).Obj}
    (hxR : V.hom.app _ x = (toAnimated k).app _ (CoherentNerve.vertexOf R))
    (o : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ V) :
    ∃ (E : CellExtension R.1) (q : E.total ⟶ (groundSemifree k).1), IsHomologyBijective q ∧
      ∃ z : (InfinityCat.pathFibreProduct o o).left _⦋0⦌, IsStronglyInitial z ∧
        (InfinityCat.pathFibreProduct o o).hom.app _ z =
          (toAnimated k).app _ (CoherentNerve.vertexOf (semifreePushout E E)) := by
  have := animatedAlgebras.quasicategory k
  have hDG : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k) := hDG
  have := hV.innerFibration
  have : Quasicategory V.left := quasicategory_of_innerFibration V.hom
  have hU : SSet.leftFibrations (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
    MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp _
  -- the point, replaced by a left fibration out of a trivial fibration over algebras
  let T := InfinityCat.pathFibreProduct (𝟙 V) o
  let π : T ⟶ V := InfinityCat.pathFibreProduct.fst (𝟙 V) o
  let τ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ T :=
    InfinityCat.pathFibreProduct.lift o (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
  have hτ : τ ≫ π = o := Over.OverMorphism.ext
    (InfinityCat.pathFibreProduct.lift_projections o (𝟙 _) _).1
  have hπ : SSet.leftFibrations π.left :=
    InfinityCat.pathFibreProduct.leftFibrations_fst (𝟙 V) o hU hV
  have hTr : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp T.hom := by
    rw [← Over.w (InfinityCat.pathFibreProduct.snd (𝟙 V) o)]
    exact MorphismProperty.comp_mem _ _ _
      (InfinityCat.pathFibreProduct.trivialFibrations_snd_id o hV)
      (MorphismProperty.rlp_of_isIso _ (𝟙 _))
  have hTl := SSet.leftFibrations.of_rlp_monomorphisms hTr
  -- a corepresenting point over the ground ring
  let K : (semifreeAlgebras k).Obj := groundSemifree k
  let v := (toAnimated k).app _ (CoherentNerve.vertexOf K)
  have hv : IsStronglyInitial v :=
    hT.isStronglyInitial_app (isStronglyInitial_groundSemifree k)
  obtain ⟨l, -, hl⟩ := exists_lift_of_rlp_mono hTr (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to _) (SSet.const v) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  let y := l.app _ (stdSimplex.obj₀Equiv.symm 0)
  have hyv : T.hom.app _ y = v :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) _).trans
      (SSet.const_app_vertex _ _)
  have hy : IsStronglyInitial y :=
    (leftFibrations.isStronglyInitial_app_iff_of_rlp hTr y).1 (hyv.symm ▸ hv)
  -- the map to the ground ring and its factorisation
  obtain ⟨α₀⟩ := hx.nonempty_edge (π.left.app _ y)
  have hπy : V.hom.app _ (π.left.app _ y) = (toAnimated k).app _ (CoherentNerve.vertexOf K) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w π) (op ⦋0⦌)) y).trans hyv
  obtain ⟨f, hf⟩ := exists_resolvedEdge_class_eq hT (R := R) (S := K)
    ((α₀.map V.hom).ofEq hxR hπy)
  obtain ⟨E, q, hqf, -, hq, -⟩ := exists_semifree_factorization (B := R) (C := K) f
  let ι := resolvedEdge (R := R) (R' := semifreeTotal E) E.incl
  let κ := resolvedEdge (R := semifreeTotal E) (R' := K) q
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff (homOfMap (X := R) (Y := semifreeTotal E) E.incl)
    (homOfMap (X := semifreeTotal E) (Y := K) q) (homOfMap (X := R) (Y := K) f)).2
    ((homOfMap_comp _ _).symm.trans (congrArg homOfMap hqf))
  let τ₀ : SSet.Edge.CompStruct ι κ (resolvedEdge (R := R) (R' := K) f) :=
    (t.map (ofNerve (semifreeAlgebras k).Obj)).map (toAnimated k)
  obtain ⟨σ₀⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff ι κ
    ((α₀.map V.hom).ofEq hxR hπy)).2
      ((HomotopyCategory.homMk_comp_homMk τ₀.toTruncated).trans hf.symm)
  obtain ⟨γ, hγx, hγp⟩ := SSet.leftFibrations.exists_lift_edge hV x ι.edge
    (ι.src_eq.trans hxR.symm)
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hV.exists_triangle γ α₀.edge σ₀.simplex
    (hγx.trans α₀.src_eq.symm) (σ₀.d₂.trans hγp.symm) σ₀.d₁
  let e₂ : SSet.Edge (V.left.δ 0 γ) (π.left.app _ y) := SSet.Edge.mk (V.left.δ 0 σ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm.trans
      (congrArg (V.left.δ 0) hσ₂))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).symm.trans
      ((congrArg (V.left.δ 0) hσ₁).trans α₀.tgt_eq))
  have he₂ : V.hom.app _ e₂.edge = κ.edge :=
    (δ_naturality_apply V.hom 0 σ).trans ((congrArg _ hσ).trans σ₀.d₀)
  have hκ : InfinityCat.IsInvertibleEdge κ :=
    isInvertibleEdge_of_edge_eq rfl
      ((IsHomologyBijective.isInvertibleEdge (X := semifreeTotal E) (Y := K) hq).map
        (toAnimated k))
  obtain ⟨I⟩ := ((isInvertibleEdge_iff_edge e₂).2 (hV.isInvertibleEdge_of_map
    (he₂ ▸ (isInvertibleEdge_iff_edge κ).1 hκ))).nonempty_invStruct
  have hI : Nonempty I.inv.InvStruct := ⟨⟨e₂, I.invHomId, I.homInvId⟩⟩
  obtain ⟨y', -, hy', hy'e, -⟩ := SSet.leftFibrations.exists_isStronglyInitial_of_invertible
    hπ hy rfl I.inv hI
  let γ' : SSet.Edge x (π.left.app _ y') := (SSet.Edge.mk γ hγx rfl).ofEq rfl hy'e.symm
  -- the pushout
  obtain ⟨w, hw, hwa, -⟩ := CellExtension.exists_isStronglyInitial_pullback_restrictSlice E E
  obtain ⟨z₀, fa, fb, hz₀, hfa, -, hza, -, -, -, -⟩ :=
    SSet.leftFibrations.exists_maps_isStronglyInitial_pullback_of_arrows hT hV hx hxR hπ hπ
      (leftFibrations_restrictSlice_incl E) (leftFibrations_restrictSlice_incl E) hy' hy'
      (HomInitial.isStronglyInitial_identity _) (HomInitial.isStronglyInitial_identity _)
      (morphismEdge (homOfMap (X := R) (Y := semifreeTotal E) E.incl))
      (morphismEdge (homOfMap (X := R) (Y := semifreeTotal E) E.incl))
      (restrictSlice_identity _) (restrictSlice_identity _) γ' hγp γ' hγp hw
  obtain ⟨z, hz, hzT⟩ :=
    InfinityCat.pathFibreProduct.exists_isStronglyInitial_loops_of_section π τ hV hπ hTr hz₀
  refine ⟨E, q, hq, ?_⟩
  rw [← hτ]
  refine ⟨z, hz, hzT.trans ?_⟩
  rw [hza]
  refine Eq.trans (congrArg (fun a => T.hom.app (op ⦋0⦌) (fa.app (op ⦋0⦌) a)) hwa) ?_
  rw [← Over.w π]
  let a := altSlice.edgeVertex (CoherentNerve.vertexOf (semifreeTotal E)) (morphismEdge
    (homOfMap (X := semifreeTotal E) (Y := semifreePushout E E) (E.push E.incl).incl))
  change (fa ≫ π.left ≫ V.hom).app (op ⦋0⦌) a = _
  rw [hfa]
  refine congrArg ((toAnimated k).app (op ⦋0⦌)) ?_
  change (restrictSlice _ ≫ altSlice.forget _).app (op ⦋0⦌) a = _
  rw [restrictSlice_forget]
  exact yonedaEquiv_const _

end SatakeTheory.RankOne.DerivedGeometry

end
