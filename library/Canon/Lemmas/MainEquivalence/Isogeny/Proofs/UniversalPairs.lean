import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.SubgroupLoops
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.UniversalLoops
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ChartCoverEdges
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductDetection
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ClassifyingCriterion

/-!
# Universal pairs of fibre products of classifying stacks

For a point `x` of a simplicial set the pairs of arrows out of `x` with a common end keep pullbacks.
So when a derived stack is a fibre product of classifying stacks, and the functions on the groups
form a pushout, the universal pair of the fibre product is corepresented by the universal point of
the group.

## Main definitions and results

* `SatakeTheory.MainEquivalence.isPullback_pullbackMap`: pairs of arrows keep pullbacks.
* `SatakeTheory.MainEquivalence.groupFunctionMap`: the map of functions over the ground ring.
* `SatakeTheory.MainEquivalence.exists_edge_relationPoint`: universal pairs along a homomorphism.
* `SatakeTheory.MainEquivalence.isStronglyInitial_relationPoint_of_isPullback`: fibre products.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open MonoidalCategory CartesianMonoidalCategory InfinityCat.LeftLocalization LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

section Pullbacks

variable {K P X Y Z : SSet.{u}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- Slices keep pullbacks. -/
theorem isPullback_postcomp (sq : IsPullback a b f g) {p : K ⟶ P} {x : K ⟶ X} {y : K ⟶ Y}
    {z : K ⟶ Z} (hx : p ≫ a = x) (hy : p ≫ b = y) (hxz : x ≫ f = z) (hyz : y ≫ g = z) :
    IsPullback (altSlice.postcomp a hx) (altSlice.postcomp b hy) (altSlice.postcomp f hxz)
      (altSlice.postcomp g hyz) := by
  refine IsPullback.mk' ?_ (fun T s t h₁ h₂ => ?_) fun T s t h => ?_
  · ext n s
    refine altSlice.obj_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq.w).trans (Category.assoc _ _ _).symm)
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq.w).trans (Category.assoc _ _ _).symm)
  · obtain ⟨G, v, h₀, h₁', rfl⟩ := altSlice.exists_lift_eq s
    obtain ⟨G', v', h₀', h₁'', rfl⟩ := altSlice.exists_lift_eq t
    rw [altSlice.lift_postcomp, altSlice.lift_postcomp] at h₁ h₂
    obtain ⟨e₁, e₂⟩ := altSlice.eq_of_lift_eq h₁
    obtain ⟨e₃, e₄⟩ := altSlice.eq_of_lift_eq h₂
    obtain rfl := sq.hom_ext e₁ e₃
    obtain rfl := sq.hom_ext e₂ e₄
    rfl
  · obtain ⟨G, v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq s
    obtain ⟨G', v', h₀', h₁', rfl⟩ := altSlice.exists_lift_eq t
    rw [altSlice.lift_postcomp, altSlice.lift_postcomp] at h
    obtain ⟨e₁, e₂⟩ := altSlice.eq_of_lift_eq h
    obtain ⟨F, hF, hF'⟩ := sq.exists_lift G G' e₁
    obtain ⟨w, hw, hw'⟩ := sq.exists_lift v v' e₂
    refine ⟨altSlice.lift F w (sq.hom_ext ?_ ?_) (sq.hom_ext ?_ ?_), ?_, ?_⟩
    · rw [Category.assoc, hF, h₀, Category.assoc, hx]
    · rw [Category.assoc, hF', h₀', Category.assoc, hy]
    · rw [Category.assoc, hF, h₁, Category.assoc, hw]
    · rw [Category.assoc, hF', h₁', Category.assoc, hw']
    · rw [altSlice.lift_postcomp]
      congr 1
    · rw [altSlice.lift_postcomp]
      congr 1

/-- **The pairs of arrows out of a point, with a common end, keep pullbacks.** -/
theorem isPullback_pullbackMap (sq : IsPullback a b f g) {p : Δ[0] ⟶ P} {x : Δ[0] ⟶ X}
    {y : Δ[0] ⟶ Y} {z : Δ[0] ⟶ Z} (hx : p ≫ a = x) (hy : p ≫ b = y) (hxz : x ≫ f = z)
    (hyz : y ≫ g = z) :
    IsPullback (AltSlices.pullbackMap a hx) (AltSlices.pullbackMap b hy)
      (AltSlices.pullbackMap f hxz) (AltSlices.pullbackMap g hyz) := by
  have h := isPullback_postcomp sq hx hy hxz hyz
  refine IsPullback.mk' ?_ (fun T s t h₁ h₂ => ?_) fun T s t e => ?_
  · refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, h.w]
    · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, h.w]
  · refine pullback.hom_ext (h.hom_ext ?_ ?_) (h.hom_ext ?_ ?_)
    · have := congrArg (· ≫ pullback.fst _ _) h₁
      simpa only [Category.assoc, pullback.lift_fst] using this
    · have := congrArg (· ≫ pullback.fst _ _) h₂
      simpa only [Category.assoc, pullback.lift_fst] using this
    · have := congrArg (· ≫ pullback.snd _ _) h₁
      simpa only [Category.assoc, pullback.lift_snd] using this
    · have := congrArg (· ≫ pullback.snd _ _) h₂
      simpa only [Category.assoc, pullback.lift_snd] using this
  · obtain ⟨l₀, h₀, h₀'⟩ := h.exists_lift (s ≫ pullback.fst _ _) (t ≫ pullback.fst _ _) (by
      have := congrArg (· ≫ pullback.fst _ _) e
      simpa only [Category.assoc, pullback.lift_fst] using this)
    obtain ⟨l₁, h₁, h₁'⟩ := h.exists_lift (s ≫ pullback.snd _ _) (t ≫ pullback.snd _ _) (by
      have := congrArg (· ≫ pullback.snd _ _) e
      simpa only [Category.assoc, pullback.lift_snd] using this)
    refine ⟨pullback.lift l₀ l₁ (sq.hom_ext ?_ ?_), pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, Category.assoc, ← altSlice.postcomp_forget a hx, reassoc_of% h₀,
        reassoc_of% h₁, pullback.condition]
    · rw [Category.assoc, Category.assoc, ← altSlice.postcomp_forget b hy, reassoc_of% h₀',
        reassoc_of% h₁', pullback.condition]
    all_goals simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
      pullback.lift_snd, pullback.lift_snd_assoc, h₀, h₁, h₀', h₁']

/-- The first arrow of the image of a pair of arrows. -/
theorem fst_pullbackMap (F : P ⟶ X) {p : Δ[0] ⟶ P} {x : Δ[0] ⟶ X} (hp : p ≫ F = x)
    (r : (pullback (altSlice.forget p) (altSlice.forget p) : SSet.{u}) _⦋0⦌) :
    (pullback.fst (altSlice.forget x) (altSlice.forget x)).app _
        ((AltSlices.pullbackMap F hp).app _ r) = (altSlice.postcomp F hp).app _
          ((pullback.fst (altSlice.forget p) (altSlice.forget p)).app _ r) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst (f := altSlice.forget x)
    (g := altSlice.forget x) _ _ _) (op ⦋0⦌)) r

/-- The second arrow of the image of a pair of arrows. -/
theorem snd_pullbackMap (F : P ⟶ X) {p : Δ[0] ⟶ P} {x : Δ[0] ⟶ X} (hp : p ≫ F = x)
    (r : (pullback (altSlice.forget p) (altSlice.forget p) : SSet.{u}) _⦋0⦌) :
    (pullback.snd (altSlice.forget x) (altSlice.forget x)).app _
        ((AltSlices.pullbackMap F hp).app _ r) = (altSlice.postcomp F hp).app _
          ((pullback.snd (altSlice.forget p) (altSlice.forget p)).app _ r) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd (f := altSlice.forget x)
    (g := altSlice.forget x) _ _ _) (op ⦋0⦌)) r

end Pullbacks

section Points

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {S W : Over (animatedAlgebras k : SSet.{u + 1})} (η : classifyingPoints k H ⟶ S)

/-- The first arrow is that of the universal point. -/
theorem slicePointEdge_fst_relationPoint :
    (slicePointEdge ((pullback.fst (torsorForget η) (torsorForget η)).app _
      (relationPoint η))).edge = η.left.app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((Translation.originArrow H).app
          (Translation.universalObj k H (groundTorsor k H)))) := by
  have h₁ : (pullback.fst (torsorForget η) (torsorForget η)).app _ (relationPoint η) =
      (altSliceOfSlice (torsorVertex H η)).app _ ((pullback.fst (sliceEnd (torsorVertex H η))
        (sliceEnd (torsorVertex H η))).app _ (universalTorsorPair η)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst (f := torsorForget η)
      (g := torsorForget η) _ _ _) (op ⦋0⦌)) (universalTorsorPair η)
  have h₂ : (pullback.fst (sliceEnd (torsorVertex H η))
      (sliceEnd (torsorVertex H η))).app _ (universalTorsorPair η) =
      (originSlice η.left).app (op ⦋0⦌)
        (nerveEquiv.symm (Translation.universalObj k H (groundTorsor k H))) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (torsorPairs_fst η (groundTorsor k H))
      (op ⦋0⦌)) (universalArrow (groundTorsor k H))).trans
        (congrArg ((originSlice η.left).app _) (ComposableArrows.ext₀ rfl))
  refine (congrArg (fun z => (slicePointEdge z).edge) (h₁.trans (altSliceOfSlice_app _))).trans ?_
  refine (slicePointEdge_edgeVertex _).trans ?_
  exact (congrArg (fun z => (LeftLocalization.sliceEdge z).edge) h₂).trans
    (sliceEdge_originSlice η.left _)

/-- The second arrow is the inclusion of the ground ring. -/
theorem slicePointEdge_snd_relationPoint :
    (slicePointEdge ((pullback.snd (torsorForget η) (torsorForget η)).app _
      (relationPoint η))).edge =
        η.left.app (op ⦋1⦌) (ComposableArrows.mk₁ (Translation.unitHom (groundTorsor k H))) := by
  have h₁ : (pullback.snd (torsorForget η) (torsorForget η)).app _ (relationPoint η) =
      (altSliceOfSlice (torsorVertex H η)).app _ ((pullback.snd (sliceEnd (torsorVertex H η))
        (sliceEnd (torsorVertex H η))).app _ (universalTorsorPair η)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd (f := torsorForget η)
      (g := torsorForget η) _ _ _) (op ⦋0⦌)) (universalTorsorPair η)
  refine (congrArg (fun z => (slicePointEdge z).edge) (h₁.trans (altSliceOfSlice_app _))).trans ?_
  refine (slicePointEdge_edgeVertex _).trans ?_
  refine Eq.trans ?_ (sliceEdge_fst_pullbackSymmetry_torsorPairs η (groundTorsor k H))
  refine congrArg (fun z => (LeftLocalization.sliceEdge z).edge) ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullbackSymmetry_hom_comp_fst
    (sliceEnd (torsorVertex H η)) (sliceEnd (torsorVertex H η))) (op ⦋0⦌))
      (universalTorsorPair η)).symm

/-- A triangle starting with the arrows of two objects of a slice gives an edge between them. -/
theorem exists_edge_of_slicePointEdge {X : SSet.{u}} [Quasicategory X] {a : X _⦋0⦌}
    {x x' : (altSlice (SSet.const a : Δ[0] ⟶ X)) _⦋0⦌} (σ : X _⦋2⦌)
    (h₂ : X.δ 2 σ = (slicePointEdge x).edge) (h₁ : X.δ 1 σ = (slicePointEdge x').edge) :
    ∃ l : SSet.Edge x x', (altSlice.forget (SSet.const a : Δ[0] ⟶ X)).app _ l.edge = X.δ 0 σ := by
  let d : SSet.Edge ((altSlice.forget (SSet.const a : Δ[0] ⟶ X)).app _ x)
      ((altSlice.forget (SSet.const a : Δ[0] ⟶ X)).app _ x') :=
    SSet.Edge.mk (X.δ 0 σ)
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm.trans
        ((congrArg (X.δ 0) h₂).trans (slicePointEdge x).tgt_eq))
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).symm.trans
        ((congrArg (X.δ 0) h₁).trans (slicePointEdge x').tgt_eq))
  exact exists_edge_of_compStruct_slicePointEdge (d := d) (SSet.Edge.CompStruct.mk σ h₂ rfl h₁)

end Points

section Functions

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {S W : Over (animatedAlgebras k : SSet.{u + 1})} (π : H →ₐc[k] H')

/-- The map of functions over the ground ring. -/
abbrev groupFunctionMap :
    CommAlgCat.of k (TensorProduct k k H) ⟶ CommAlgCat.of k (TensorProduct k k H') :=
  groundTensorMap (CommAlgCat.of k k) (CommAlgCat.ofHom (π : H →ₐ[k] H'))

/-- The map of functions as a map of trivial torsors. -/
abbrev functionArrow : (Translation.torsor (CommAlgCat.of k (TensorProduct k k H)) :
    TrivialTorsors k H) ⟶ Translation.torsor (CommAlgCat.of k (TensorProduct k k H')) :=
  ⟨groupFunctionMap π, 1, rfl⟩

/-- The universal point goes to the image of the universal point. -/
theorem originArrow_comp_functionArrow :
    (Translation.originArrow H).app (Translation.universalObj k H (groundTorsor k H)) ≫
        functionArrow π = (classifyingFunctor π).toFunctor.map ((Translation.originArrow H').app
          (Translation.universalObj k H' (groundTorsor k H'))) := by
  refine ActedFunctor.QuotientPoint.Hom.ext
    (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] _) _ _)) ?_
  refine (one_mul _).trans (Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => ?_)))
  exact Algebra.TensorProduct.map_tmul _ _ _ _

/-- The inclusion of the ground ring goes to that of the ground ring. -/
theorem unitHom_comp_functionArrow :
    Translation.unitHom (groundTorsor k H) ≫ functionArrow π =
      (classifyingFunctor π).toFunctor.map (Translation.unitHom (groundTorsor k H')) := by
  refine ActedFunctor.QuotientPoint.Hom.ext
    (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] _) _ _)) ?_
  refine ((one_mul _).trans (map_one _)).trans (map_one _).symm

/-- It lies over the map of functions. -/
theorem hom_app_functionArrow (η : classifyingPoints k H ⟶ S) :
    S.hom.app (op ⦋1⦌) (η.left.app (op ⦋1⦌) (ComposableArrows.mk₁ (functionArrow π))) =
      (ofAlgebraEdge k (groupFunctionMap π)).edge := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋1⦌))
    (ComposableArrows.mk₁ (functionArrow π))).trans ?_
  exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

variable {π} {η : classifyingPoints k H ⟶ S} {η' : classifyingPoints k H' ⟶ W} {F : W ⟶ S}
  (h : η' ≫ F = classifyingPointsMap π ≫ η)

include h

/-- Along a homomorphism the trivial torsor goes to the trivial torsor. -/
theorem app_torsorVertex : F.left.app _ (torsorVertex H' η') = torsorVertex H η := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Over.Hom.left h)
    (op ⦋0⦌)) (trivialTorsor k H')).trans ?_
  exact congrArg (η.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- Along a homomorphism the trivial torsor goes to the trivial torsor. -/
theorem const_torsorVertex_comp : (SSet.const (torsorVertex H' η') : Δ[0] ⟶ W.left) ≫ F.left =
    SSet.const (torsorVertex H η) :=
  (SSet.const_comp _ _).trans (congrArg SSet.const (app_torsorVertex h))

/-- **Along a homomorphism the universal pair goes to the pair of images**, which receives the map
of functions. -/
theorem exists_edge_relationPoint [Quasicategory S.left]
    (hx : (SSet.const (torsorVertex H' η') : Δ[0] ⟶ W.left) ≫ F.left =
      SSet.const (torsorVertex H η)) :
    ∃ e : SSet.Edge (relationPoint η) ((AltSlices.pullbackMap F.left hx).app _ (relationPoint η')),
      (pullback.fst (torsorForget η) (torsorForget η) ≫ torsorForget η).app _ e.edge =
        η.left.app (op ⦋1⦌) (ComposableArrows.mk₁ (functionArrow π)) := by
  have key : ∀ (u : (⟨CommAlgCat.of k k, PUnit.unit⟩ : TrivialTorsors k H) ⟶
      Translation.torsor (CommAlgCat.of k (TensorProduct k k H)))
      (u' : (⟨CommAlgCat.of k k, PUnit.unit⟩ : TrivialTorsors k H') ⟶
        Translation.torsor (CommAlgCat.of k (TensorProduct k k H')))
      (_ : u ≫ functionArrow π = (classifyingFunctor π).toFunctor.map u')
      (x : (altSlice (SSet.const (torsorVertex H η) : Δ[0] ⟶ S.left)) _⦋0⦌)
      (x' : (altSlice (SSet.const (torsorVertex H' η') : Δ[0] ⟶ W.left)) _⦋0⦌)
      (_ : (slicePointEdge x).edge = η.left.app (op ⦋1⦌) (ComposableArrows.mk₁ u))
      (_ : (slicePointEdge x').edge = η'.left.app (op ⦋1⦌) (ComposableArrows.mk₁ u')),
      ∃ l : SSet.Edge x ((altSlice.postcomp F.left hx).app _ x'),
        (torsorForget η).app _ l.edge =
          η.left.app (op ⦋1⦌) (ComposableArrows.mk₁ (functionArrow π)) := by
    intro u u' hu x x' e e'
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff u (functionArrow π) _).2 hu
    have e'' : η.left.app (op ⦋1⦌)
          (ComposableArrows.mk₁ ((classifyingFunctor π).toFunctor.map u')) =
        (slicePointEdge ((altSlice.postcomp F.left hx).app _ x')).edge := by
      refine Eq.trans ?_ ((slicePointEdge_postcomp F.left hx x').trans
        (congrArg (F.left.app _) e')).symm
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Over.Hom.left h)
        (op ⦋1⦌)) (ComposableArrows.mk₁ u')).symm
      exact congrArg (η.left.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
    obtain ⟨l, hl⟩ := exists_edge_of_slicePointEdge (x := x)
      (x' := (altSlice.postcomp F.left hx).app _ x') (t.map η.left).simplex
      ((t.map η.left).d₂.trans e.symm) ((t.map η.left).d₁.trans e'')
    exact ⟨l, hl.trans (t.map η.left).d₀⟩
  obtain ⟨a, ha⟩ := key _ _ (originArrow_comp_functionArrow π) _ _
    (slicePointEdge_fst_relationPoint η) (slicePointEdge_fst_relationPoint η')
  obtain ⟨b, hb⟩ := key _ _ (unitHom_comp_functionArrow π) _ _
    (slicePointEdge_snd_relationPoint η) (slicePointEdge_snd_relationPoint η')
  obtain ⟨E, hE, -⟩ := SSet.exists_pullback_edge_components (torsorForget η) (torsorForget η)
    (v := relationPoint η) (a.ofEq rfl (fst_pullbackMap F.left hx _).symm)
      (b.ofEq rfl (snd_pullbackMap F.left hx _).symm) (ha.trans hb.symm)
  exact ⟨E, (congrArg ((torsorForget η).app _) hE).trans ha⟩

attribute [local instance] DivisionRing.toRatAlgebra

omit h in
/-- **The loops of a fibre product of classifying stacks.** -/
theorem isStronglyInitial_relationPoint_of_isPullback [CharZero k] {D : Type u} [CommRing D]
    [HopfAlgebra k D] {P : Over (animatedAlgebras k : SSet.{u + 1})} {pr₁ pr₂ : P ⟶ W} {φ' : W ⟶ S}
    (sq : IsPullback pr₁.left pr₂.left φ'.left φ'.left) (hS : leftFibrations S.hom)
    (hφ' : leftFibrations φ'.left) {φ : H →ₐc[k] H'} {m j : H' →ₐc[k] D}
    (hD : IsPushout (groupFunctionMap φ) (groupFunctionMap φ) (groupFunctionMap m)
      (groupFunctionMap j))
    (hφ : (groupFunctionMap φ).hom.toRingHom.Flat) {η : classifyingPoints k H ⟶ S}
    {η' : classifyingPoints k H' ⟶ W} {θ : classifyingPoints k D ⟶ P}
    (h : η' ≫ φ' = classifyingPointsMap φ ≫ η) (h₁ : θ ≫ pr₁ = classifyingPointsMap m ≫ η')
    (h₂ : θ ≫ pr₂ = classifyingPointsMap j ≫ η') (hη : IsStronglyInitial (relationPoint η))
    (hη' : IsStronglyInitial (relationPoint η')) : IsStronglyInitial (relationPoint θ) := by
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated (k := k)
  have : Quasicategory S.left := quasicategory_of_leftFibrations hS
  have : Quasicategory W.left := quasicategory_of_leftFibrations hφ'
  have hx := const_torsorVertex_comp h
  have hx₁ := const_torsorVertex_comp h₁
  have hx₂ := const_torsorVertex_comp h₂
  let g := AltSlices.pullbackMap φ'.left hx
  let p := pullback.fst (torsorForget η) (torsorForget η) ≫ torsorForget η ≫ S.hom
  obtain ⟨α, hα⟩ := exists_edge_relationPoint h hx
  obtain ⟨a, ha⟩ := exists_edge_relationPoint h₁ hx₁
  obtain ⟨b, hb⟩ := exists_edge_relationPoint h₂ hx₂
  have sq' := isPullback_pullbackMap sq hx₁ hx₂ hx hx
  have hp : leftFibrations p := MorphismProperty.comp_mem leftHornInclusions.rlp _ _
    (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _
      (altSlice.leftFibrations_forget _))
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (altSlice.leftFibrations_forget _) hS)
  have hg : leftFibrations g := AltSlices.leftFibrations_pullbackMap hx hφ'
  have hα' : p.app _ α.edge = (ofAlgebraEdge k (groupFunctionMap φ)).edge :=
    (congrArg (S.hom.app _) hα).trans (hom_app_functionArrow φ η)
  have hgp : g ≫ p =
      pullback.fst (torsorForget η') (torsorForget η') ≫ torsorForget η' ≫ W.hom := by
    rw [pullback.lift_fst_assoc, Category.assoc, reassoc_of% (altSlice.postcomp_forget φ'.left hx),
      Over.w φ']
  have ha' : (g ≫ p).app _ a.edge = (ofAlgebraEdge k (groupFunctionMap m)).edge := by
    rw [hgp]
    exact (congrArg (W.hom.app _) ha).trans (hom_app_functionArrow m η')
  have hb' : (g ≫ p).app _ b.edge = (ofAlgebraEdge k (groupFunctionMap j)).edge := by
    rw [hgp]
    exact (congrArg (W.hom.app _) hb).trans (hom_app_functionArrow j η')
  let z := sq'.isoPullback.hom.app _ (relationPoint θ)
  have e₁ : (AltSlices.pullbackMap pr₁.left hx₁).app _ (relationPoint θ) =
      (pullback.fst g g).app _ z :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app sq'.isoPullback_hom_fst (op ⦋0⦌)) _).symm
  have e₂ : (AltSlices.pullbackMap pr₂.left hx₂).app _ (relationPoint θ) =
      (pullback.snd g g).app _ z :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app sq'.isoPullback_hom_snd (op ⦋0⦌)) _).symm
  have hz : (g ≫ p).app _ ((pullback.fst g g).app _ z) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (nerveEquiv.symm (CommAlgCat.of k (TensorProduct k k D))) := by
    rw [← e₁, ← a.tgt_eq, δ_naturality_apply, ha']
    exact (ofAlgebraEdge k (groupFunctionMap m)).tgt_eq
  refine (isStronglyInitial_app_iff_of_isIso sq'.isoPullback.hom _).1
    ((exists_isStronglyInitial_pullback_ofAlgebra hT hp hg hg hη hη' hη' hD hφ α hα' α hα').2 z hz
      (a.ofEq rfl e₁) (b.ofEq rfl e₂) ?_ ?_)
  · exact congrArg ((animatedAlgebras.piZero k).app _) ha'
  · exact congrArg ((animatedAlgebras.piZero k).app _) hb'

end Functions

end SatakeTheory.MainEquivalence
