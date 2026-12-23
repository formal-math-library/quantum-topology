import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictDGPoints
import Canon.Lemmas.InfinityCat.PathFibreProduct.SliceBase
import Canon.Lemmas.LanglandsTheory.Hecke.FibreSpaces
import Canon.Lemmas.SatakeTheory.DisjointAction.EquivalentPrestacks
import Canon.Lemmas.SatakeTheory.DisjointAction.RestrictedPoints
import Canon.SatakeTheory.OperatorChange

/-!
# Transport onto the points that satisfy a condition

Let a condition on the points over operations be one on the objects under them.  Then the restricted
points over an operation are the dg points of a sub-prestack.  If all points over the source of a
map of operations satisfy the condition and transport of objects is an equivalence onto the
sub-prestack over its target, then transport of restricted points is an equivalence over the dg
algebras.

## Main results

* `SatakeTheory.DisjointAction.exists_restrictedSpaceIso`: restricted points as dg points of a
  sub-prestack.
* `SatakeTheory.DisjointAction.exists_restrictedPartTransport`: transports that are equivalences.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι restrictPointsLift
  classicalPointAt)

noncomputable section

namespace SatakeTheory.DisjointAction

/-- Monomorphisms with one image have isomorphic sources. -/
theorem exists_iso_of_range_eq {A B X : SSet.{u}} (i : A ⟶ X) (j : B ⟶ X) [Mono i] [Mono j]
    (h : Subcomplex.range i = Subcomplex.range j) : ∃ e : A ≅ B, e.hom ≫ j = i := by
  have hi : inv (Subcomplex.toRange i) ≫ i = (Subcomplex.range i).ι :=
    (IsIso.inv_comp_eq _).2 (Subcomplex.toRange_ι i).symm
  have hj : inv (Subcomplex.toRange j) ≫ j = (Subcomplex.range j).ι :=
    (IsIso.inv_comp_eq _).2 (Subcomplex.toRange_ι j).symm
  refine ⟨⟨Subcomplex.lift i h.le ≫ inv (Subcomplex.toRange j),
    Subcomplex.lift j h.ge ≫ inv (Subcomplex.toRange i), ?_, ?_⟩, ?_⟩
  · rw [← cancel_mono i]
    simp only [Category.assoc, hi, hj, Subcomplex.lift_ι, Category.id_comp]
  · rw [← cancel_mono j]
    simp only [Category.assoc, hi, hj, Subcomplex.lift_ι, Category.id_comp]
  · rw [Category.assoc, hj, Subcomplex.lift_ι]

variable {k : Type u} [CommRing k] {O K : Type (u + 1)} [Category.{0} O] [Category.{0} K]
  {π : O ⥤ FinPtd.{u + 1}} {π' : K ⥤ FinPtd.{u + 1}} {F : Operation π' ⥤ Operation π}

section Inclusion

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {P : Set ((pullback (nerveMap F) ω : SSet.{u + 1}) _⦋0⦌)} {κ : Operation π'}

/-- All points over an operation are restricted when all satisfy the condition. -/
theorem isIso_restrictedInclusion (h : ∀ v, (operationInclusion (F := F) κ).app _ v ∈ P) :
    IsIso (restrictedInclusion (F := F) (ω := ω) (P := P) κ) := by
  have sq := isPullback_restrictedInclusion (F := F) (ω := ω) (P := P) κ
  have hr : Subcomplex.range (operationInclusion (F := F) (ω := ω) κ) ≤
      InfinityCat.fullSubcomplex _ P := range_le_fullSubcomplex _ h
  have h₁ := sq.lift_snd (Subcomplex.lift _ hr) (𝟙 _) ((Subcomplex.lift_ι _ _).trans
    (Category.id_comp _).symm)
  refine ⟨_, (cancel_mono (restrictedInclusion κ)).1 ?_, h₁⟩
  rw [Category.assoc, h₁, Category.id_comp, Category.comp_id]

/-- Every point over the image of an operation is one over the operation. -/
theorem exists_operationInclusion {v : (pullback (nerveMap F) ω : SSet.{u + 1}) _⦋0⦌}
    (h : (pullback.fst (nerveMap F) ω).app _ v = nerveEquiv.symm κ) :
    ∃ w, (operationInclusion (F := F) κ).app _ w = v := by
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := nerveMap F) (g := ω)) (op ⦋0⦌)) v
  simp only [NatTrans.comp_app_apply, h] at h'
  obtain ⟨w, -, hw⟩ := Types.exists_of_isPullback ((IsPullback.of_hasPullback
    (SSet.const (nerveEquiv.symm (F.obj κ)) : Δ[0] ⟶ _) ω).map ((evaluation _ _).obj (op ⦋0⦌)))
      (stdSimplex.obj₀Equiv.symm 0) ((pullback.snd (nerveMap F) ω).app _ v) (by
        exact (ComposableArrows.ext₀ rfl : nerveEquiv.symm (F.obj κ) =
          (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm κ)).trans h')
  refine ⟨w, Types.ext_of_isPullback ((IsPullback.of_hasPullback (nerveMap F) ω).map
    ((evaluation _ _).obj (op ⦋0⦌))) ?_ ?_⟩
  · refine Eq.trans ?_ h.symm
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
      operationInclusion (F := F) (ω := ω) κ ≫ _ = _) (op ⦋0⦌)) w)
  · refine Eq.trans ?_ hw
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
      operationInclusion (F := F) (ω := ω) κ ≫ _ = _) (op ⦋0⦌)) w)

end Inclusion

variable {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a))
  {P : Set ((pullback (nerveMap F) (pullback.fst a (toAnimated k) ≫ ω) : SSet.{u + 1}) _⦋0⦌)}

section SpaceIso

variable {κ : Operation π'} (Q : ObjectProperty (operationFibre p hlift hfac (F.obj κ)).obj)
  (hQ : ∀ {x y : (operationFibre p hlift hfac (F.obj κ)).obj}, (x ⟶ y) → Q x → Q y)
  (hPQ : ∀ x, (operationInclusion (F := F) κ).app _ x ∈ P ↔
    Q (classicalPointAt ((fibreSpaceIso hlift hfac hc hW (F.obj κ)).inv.app _ x)))

include hPQ in
/-- **The restricted points over an operation are the dg points of a sub-prestack** if the condition
is one on the objects under them. -/
theorem exists_restrictedSpaceIso :
    ∃ e : (Prestack.dgPoints (restrictPoints _ Q hQ).deRham : SSet.{u + 1}) ≅
        operationPoints (restrictedPoints.toOperation F (pullback.fst a (toAnimated k) ≫ ω) P) κ,
      e.hom ≫ restrictedInclusion κ =
        Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (restrictPointsι _ Q hQ)) ≫
          (fibreSpaceIso hlift hfac hc hW (F.obj κ)).hom := by
  have := ClassicalPrestack.mono_dgPointsMap_restrictPointsι Q hQ
  let I := fibreSpaceIso hlift hfac hc hW (F.obj κ)
  have sq := isPullback_restrictedInclusion (F := F) (ω := pullback.fst a (toAnimated k) ≫ ω)
    (P := P) κ
  refine exists_iso_of_range_eq
    (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (restrictPointsι _ Q hQ)) ≫ I.hom)
    (restrictedInclusion (F := F) (ω := pullback.fst a (toAnimated k) ≫ ω) (P := P) κ) ?_
  have h₁ : ∀ (d : SimplexCategoryᵒᵖ) z, z ∈ (Subcomplex.range (restrictedInclusion (F := F)
      (ω := pullback.fst a (toAnimated k) ≫ ω) (P := P) κ)).obj d ↔
        (operationInclusion κ).app d z ∈ (InfinityCat.fullSubcomplex _ P).obj d := fun d z => by
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨x, rfl⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w d) x) ▸
        ((pullback.snd _ _ : operationPoints (restrictedPoints.toOperation F
          (pullback.fst a (toAnimated k) ≫ ω) P) κ ⟶ _).app d x).2
    · obtain ⟨x, -, hx⟩ :=
        Types.exists_of_isPullback (sq.map ((evaluation _ _).obj d)) ⟨_, hz⟩ z rfl
      exact ⟨x, hx⟩
  have h₂ : ∀ (d : SimplexCategoryᵒᵖ) z, z ∈ (Subcomplex.range (Prestack.dgPointsMap
      (ClassicalPrestack.deRhamMap (restrictPointsι _ Q hQ)) ≫ I.hom)).obj d ↔
        I.inv.app d z ∈ (InfinityCat.fullSubcomplex _ {x | Q (classicalPointAt x)}).obj d :=
    fun d z => by
      rw [← ClassicalPrestack.range_dgPointsMap_restrictPointsι Q hQ]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x, (ConcreteCategory.congr_hom (NatTrans.congr_app I.hom_inv_id d) _).symm⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, (congrArg (I.hom.app d) hx).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app I.inv_hom_id d) z)⟩
  ext d z
  rw [h₁, h₂, mem_fullSubcomplex_iff, mem_fullSubcomplex_iff]
  refine forall_congr' fun v => ?_
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  exact (hPQ _).symm

end SpaceIso

include hc in
/-- **Transport to the points that satisfy a condition is an equivalence** when all points over the
first operation satisfy it and transport of objects is an equivalence onto those that do. -/
theorem exists_restrictedEquivalence [SSet.Quasicategory (DGAlgebra k)]
    (hP : ∀ x y, Edge x y → x ∈ P → y ∈ P) {κ κ' : Operation π'} (f : κ ⟶ κ')
    (hκ : ∀ v, (operationInclusion (F := F) κ).app _ v ∈ P)
    {Q : ObjectProperty (operationFibre p hlift hfac (F.obj κ')).obj}
    {hQ : ∀ {x y : (operationFibre p hlift hfac (F.obj κ')).obj}, (x ⟶ y) → Q x → Q y}
    (hPQ : ∀ v, (operationInclusion (F := F) κ').app _ v ∈ P ↔
      Q (classicalPointAt ((fibreSpaceIso hlift hfac hc hW _).inv.app _ v)))
    (hT : ∀ z, Q ((operationTransport p hlift hfac (F.map f)).obj z))
    (hE : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (ClassicalPrestack.fiberInclusion_comp_eq (restrictPointsLift (hP := hQ)
        (operationTransport p hlift hfac (F.map f)) hT) R)).IsEquivalence)
    {h : operationPoints (pullback.fst a (toAnimated k) ≫ ω) (F.obj κ) ⟶
      operationPoints _ (F.obj κ')}
    {L : operationPoints (pullback.fst a (toAnimated k) ≫ ω) (F.obj κ) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      pullback a (toAnimated k)}
    (hω : L ≫ pullback.fst a (toAnimated k) ≫ ω =
      snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk (F.map f)).edge)
    (hβ : L ≫ pullback.snd a (toAnimated k) = fst _ _ ≫ pullback.snd _ _ ≫ pullback.snd _ _)
    (h₀ : ι₀ ≫ L = pullback.snd _ _) (h₁ : ι₁ ≫ L = h ≫ pullback.snd _ _)
    (hh : (fibreSpaceIso hlift hfac hc hW _).hom ≫ h =
      Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
        (operationTransport p hlift hfac (F.map f))) ≫ (fibreSpaceIso hlift hfac hc hW _).hom) :
    ∃ (h' : operationPoints (restrictedPoints.toOperation F _ P) κ ⟶
        operationPoints (restrictedPoints.toOperation F _ P) κ')
      (L' : operationPoints (restrictedPoints.toOperation F _ P) κ ⊗ (Δ[1] : SSet.{u + 1}) ⟶
        restrictedPoints F (pullback.fst a (toAnimated k) ≫ ω) P),
      L' ≫ restrictedPoints.toOperation F _ P =
          snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge ∧
        L' ≫ restrictedPoints.toWhole F _ P ≫ pullback.snd _ _ =
          fst _ _ ≫ operationPoints.base _ (restrictedPoints.toWhole F _ P ≫ pullback.snd _ _) κ ∧
        ι₀ ≫ L' = pullback.snd _ _ ∧ ι₁ ≫ L' = h' ≫ pullback.snd _ _ ∧
        IsEquivalenceOver
          (operationPoints.base _ (restrictedPoints.toWhole F _ P ≫ pullback.snd _ _) κ)
          (operationPoints.base _ (restrictedPoints.toWhole F _ P ≫ pullback.snd _ _) κ') h' := by
  obtain ⟨h', L', hL, hLW, hL₀, hL₁, sq⟩ := exists_restrictedMap (P := P) hP f
    (fun e he _ _ => by
      have h₁ : (pullback.fst (nerveMap F) (pullback.fst a (toAnimated k) ≫ ω)).app _
          ((pullback (nerveMap F) (pullback.fst a (toAnimated k) ≫ ω) : SSet.{u + 1}).δ 1 e) =
            nerveEquiv.symm κ := by
        refine (SSet.δ_naturality_apply _ _ _).trans ?_
        rw [he]
        exact ComposableArrows.ext₀ rfl
      obtain ⟨w, hw⟩ := exists_operationInclusion h₁
      exact hw ▸ hκ w) hω hβ h₀ h₁
  obtain ⟨e, he⟩ := exists_restrictedSpaceIso hlift hfac hc hW Q hQ hPQ
  have hi := isIso_restrictedInclusion (P := P) hκ
  let b := operationPoints.base (restrictedPoints.toOperation F _ P)
    (restrictedPoints.toWhole F _ P ≫ pullback.snd a (toAnimated k))
  have hj : ∀ τ, restrictedInclusion τ ≫ _ = b τ := fun τ => restrictedInclusion_base τ
  refine ⟨h', L', hL, ?_, hL₀, hL₁, ?_⟩
  · rw [← Category.assoc, hLW, Category.assoc, hβ, whiskerRight_fst_assoc]
    exact congrArg (fst _ _ ≫ ·) (hj κ)
  · let I := fibreSpaceIso hlift hfac hc hW
    let T := restrictPointsLift (hP := hQ) (operationTransport p hlift hfac (F.map f)) hT
    have key : h' = restrictedInclusion κ ≫ (I _).inv ≫ Prestack.dgPointsMap
        (ClassicalPrestack.deRhamMap T) ≫ e.hom := by
      refine (cancel_mono (restrictedInclusion κ')).1 ?_
      rw [← sq.w, (Iso.eq_inv_comp _).2 hh]
      simp only [Category.assoc, he]
      exact congrArg (restrictedInclusion κ ≫ (I _).inv ≫ ·) ((congrArg (· ≫ (I _).hom)
        (Prestack.dgPointsMap_comp (ClassicalPrestack.deRhamMap T)
          (ClassicalPrestack.deRhamMap (restrictPointsι _ Q hQ)))).trans (Category.assoc _ _ _))
    have hl : ∀ Y : Prestack k, leftFibrations (Prestack.dgPoints.algebra Y) := fun Y =>
      MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (Prestack.isPullback_dgPoints Y) Y.2
    have hκb : (asIso (restrictedInclusion (F := F) (P := P) κ) ≪≫ (I (F.obj κ)).symm).hom ≫
        Prestack.dgPoints.algebra _ = b κ := by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Iso.inv_comp_eq _).2
        (fibreSpaceIso_hom_base hlift hfac hc hW _).symm)).trans (hj κ))
    have heb : e.hom ≫ b κ' = Prestack.dgPoints.algebra _ := by
      rw [← hj κ', reassoc_of% he, fibreSpaceIso_hom_base]
      exact Prestack.dgPointsMap_algebra _
    have hb : ∀ {X Y : SSet.{u + 1}} {x : X ⟶ DGAlgebra k} {y : Y ⟶ DGAlgebra k} (i : X ≅ Y),
        leftFibrations x → leftFibrations y → i.hom ≫ y = x → IsEquivalenceOver x y i.hom :=
      fun {X Y x y} i hx hy w => isEquivalenceOver_of_overIso (X := Over.mk x) (Y := Over.mk y)
        hx hy (Over.isoMk i w)
    have hlκ : leftFibrations (b κ) := hκb ▸
      (MorphismProperty.cancel_left_of_respectsIso leftHornInclusions.rlp _ _).2 (hl _)
    have hlκ' : leftFibrations (b κ') :=
      (MorphismProperty.cancel_left_of_respectsIso leftHornInclusions.rlp e.hom _).1
        (heb.symm ▸ hl _)
    rw [key]
    have h₁ := hb _ hlκ (hl _) hκb
    have h₂ := hb e (hl _) hlκ' heb
    have h₃ := isEquivalenceOver_dgPointsMap (ClassicalPrestack.deRhamMap T)
      (ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap T hE)
    exact Category.assoc (restrictedInclusion κ) (I _).inv _ ▸
      h₁.trans hlκ hlκ' (h₃.trans (hl _) hlκ' h₂)

include hc in
/-- **Transports of parts between restricted points that are equivalences.** -/
theorem exists_restrictedPartTransport [SSet.Quasicategory (DGAlgebra k)] {G : K ⥤ O}
    {P : Set ((pullback (nerveMap (operationImage G π)) (pullback.fst a (toAnimated k) ≫ ω) :
      SSet.{u + 1}) _⦋0⦌)} (hP : ∀ x y, Edge x y → x ∈ P → y ∈ P) {n : ℕ}
    {σ : ComposableArrows K n} {x y : SubOperation (G ⋙ π) σ} (f : x ⟶ y)
    (hx : ∀ v, (operationInclusion (F := operationImage G π)
      ((SubOperation.toOperation σ).obj x)).app _ v ∈ P)
    {Q : ObjectProperty (operationFibre p hlift hfac
      ((operationImage G π).obj ((SubOperation.toOperation σ).obj y))).obj}
    {hQ : ∀ {x y : (operationFibre p hlift hfac
      ((operationImage G π).obj ((SubOperation.toOperation σ).obj y))).obj}, (x ⟶ y) → Q x → Q y}
    (hPQ : ∀ v, (operationInclusion (F := operationImage G π)
        ((SubOperation.toOperation σ).obj y)).app _ v ∈ P ↔
      Q (classicalPointAt ((fibreSpaceIso hlift hfac hc hW _).inv.app _ v)))
    (hT : ∀ z, Q ((operationTransport p hlift hfac
      ((operationImage G π).map ((SubOperation.toOperation σ).map f))).obj z))
    (hE : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (ClassicalPrestack.fiberInclusion_comp_eq (restrictPointsLift (hP := hQ)
        (operationTransport p hlift hfac
          ((operationImage G π).map ((SubOperation.toOperation σ).map f))) hT) R)).IsEquivalence) :
    ∃ t : PartTransport (restrictedPoints.toOperation (operationImage G π) _ P)
        (restrictedPoints.toWhole (operationImage G π) _ P ≫ pullback.snd a (toAnimated k)) f,
      IsEquivalenceOver
        (partSpace.base _ (restrictedPoints.toWhole _ _ P ≫ pullback.snd a (toAnimated k)) x)
        (partSpace.base _ (restrictedPoints.toWhole _ _ P ≫ pullback.snd a (toAnimated k)) y)
        t.target := by
  obtain ⟨T, hh⟩ := exists_partTransport_transport hlift hfac hc hW ((partImage σ).map f)
  obtain ⟨h', L', h₁, h₂, h₃, h₄, h₅⟩ := exists_restrictedEquivalence hlift hfac hc hW hP
    ((SubOperation.toOperation σ).map f) hx hPQ hT hE (h := T.target) (L := T.path)
    (T.path_toOperation.trans (congrArg (snd _ _ ≫ ·) (partEdge_toOperation _))) T.path_base
    T.ι₀_path T.ι₁_path hh
  exact ⟨⟨h', L', h₁.trans (congrArg (snd _ _ ≫ ·) (partEdge_toOperation f).symm), h₂, h₃, h₄⟩, h₅⟩

end SatakeTheory.DisjointAction

end
