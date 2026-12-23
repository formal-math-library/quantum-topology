import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.EtaleLift.UnderPiZeroInitial
import Canon.Lemmas.InfinityCat.CatTransfer.SectionSpace
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.Proofs.SectionsUnderVertex
import Canon.Lemmas.LanglandsSpectral.SL.EtaleNilLift
import Canon.Lemmas.MainEquivalence.EtaleSections.DiscreteFibres

/-!
# Transport in an étale affine family

A map of prestacks that is étale and affine has discrete fibres, and transport in it is injective
along nil-thickenings: an étale algebra has at most one map to an algebra over a given map to a
quotient by a nil ideal.

## Main definitions

* `MainEquivalence.IsNilThickening`

## Main results

* `MainEquivalence.hasDiscreteFibres_of_isEtale`
* `MainEquivalence.isTransportInjective_of_isEtale`
-/

universe v w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open DerivedGeometry InfinityCat

noncomputable section

namespace MainEquivalence

/-- Two triangles of a nerve with the same last side and the same long side agree when the last side
cancels. -/
theorem δ_two_eq_of_cancel {D : Type w} [Category.{v} D] {Y Z : D} {g : Y ⟶ Z}
    {θ θ' : (nerve D) _⦋2⦌} (h₀ : (nerve D).δ 0 θ = ComposableArrows.mk₁ g)
    (h₀' : (nerve D).δ 0 θ' = ComposableArrows.mk₁ g) (h₁ : (nerve D).δ 1 θ = (nerve D).δ 1 θ')
    (hg : ∀ {X : D} (f f' : X ⟶ Y), (nerve D).δ 1 ((nerve D).δ 2 θ) = ComposableArrows.mk₀ X →
      f ≫ g = f' ≫ g → f = f') : (nerve D).δ 2 θ = (nerve D).δ 2 θ' := by
  obtain ⟨X₁, Y₁, Z₁, f₁, g₁, rfl⟩ := ComposableArrows.mk₂_surjective θ
  obtain ⟨X₂, Y₂, Z₂, f₂, g₂, rfl⟩ := ComposableArrows.mk₂_surjective θ'
  rw [nerve.δ₀_mk₂_eq] at h₀ h₀'
  obtain rfl : Y₁ = Y := Functor.congr_obj h₀ 0
  obtain rfl : Z₁ = Z := Functor.congr_obj h₀ 1
  obtain rfl : Y₂ = Y₁ := Functor.congr_obj h₀' 0
  obtain rfl : Z₂ = Z₁ := Functor.congr_obj h₀' 1
  rw [nerve.δ₁_mk₂_eq, nerve.δ₁_mk₂_eq] at h₁
  obtain rfl : X₁ = X₂ := Functor.congr_obj h₁ 0
  obtain rfl := mk₁_injective h₀
  obtain rfl := mk₁_injective h₀'
  rw [nerve.δ₂_mk₂_eq, nerve.δ₂_mk₂_eq]
  rw [nerve.δ₂_mk₂_eq] at hg
  exact congrArg _ (hg f₁ f₂ (ComposableArrows.ext₀ rfl) (mk₁_injective h₁))

/-- A map of rings is a nil-thickening when it is onto and its kernel is nil. -/
def IsNilThickening {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  Function.Surjective f ∧ ∀ x, f x = 0 → IsNilpotent x

/-- Isomorphisms respect nil-thickenings. -/
theorem respectsIso_isNilThickening : RingHom.RespectsIso IsNilThickening :=
  ⟨fun _ i h => ⟨i.surjective.comp h.1, fun x hx =>
      h.2 x (i.injective (hx.trans (map_zero i).symm))⟩,
    fun _ i h => ⟨h.1.comp i.surjective, fun x hx => by
      simpa using (h.2 (i x) hx).map i.symm⟩⟩

/-- An étale algebra has at most one map to an algebra over one to its quotient by a nil ideal. -/
theorem under_hom_eq_of_comp_eq {k : Type u} [CommRing k] {R : CommAlgCat.{u} k} {X Y Z : Under R}
    (hX : X.hom.hom.toRingHom.Etale) {f f' : X ⟶ Y} {g : Y ⟶ Z}
    (hg : IsNilThickening g.right.hom.toRingHom) (h : f ≫ g = f' ≫ g) : f = f' := by
  have := animatedAlgebras.etale_underToAlgebra X hX
  let F := animatedAlgebras.underToAlgebra R
  have hF : (F.map g).hom.comp (F.map f).hom = (F.map g).hom.comp (F.map f').hom :=
    congrArg (fun j => (F.map j).hom) h
  obtain ⟨_, _, hu⟩ := LanglandsSpectral.existsUnique_etaleLift_of_ker_le_nilradical (F.map g).hom
    hg.1 hg.2 ((F.map g).hom.comp (F.map f).hom)
  exact F.map_injective (CommAlgCat.hom_ext ((hu _ rfl).trans (hu _ hF.symm).symm))

/-- The map that a point of the fibre product carries, as a component of the cylinder. -/
theorem homotopyEdge_pointCylinder_eq_edge {X Y : SSet.{u}} {f : X ⟶ Y} {y : Y _⦋0⦌}
    (c : (pointFibreProduct f y : SSet.{u}) _⦋0⦌) :
    (homotopyEdge (altSlice.pointCylinder y) c.1.2).edge = pointFibreProduct.edge c := by
  refine congrArg (c.1.2.1.1.app _) (Prod.ext (Prod.ext ?_ ?_) rfl)
  · exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  · exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _

open animatedAlgebras

variable {k : Type u} [CommRing k]

/-- Nil-thickenings under an algebra. -/
theorem isNilThickening_underMap {A : (animatedAlgebras k) _⦋0⦌} {x y : (algebrasUnder A) _⦋0⦌}
    (e : Edge x y) (he : IsNilThickening (piZeroMap ((altSlice.forget _).app _ e.edge))) :
    IsNilThickening (underMap A e).right.hom.toRingHom :=
  (homEquiv_map_piZero_iff respectsIso_isNilThickening (e.map (altSlice.forget _))).2 he

variable [Algebra ℚ k] {Z W : SSet.{u + 1}} {q : W ⟶ animatedAlgebras k}
  (hT : InfinityCat.IsEquivalence (toAnimated k)) (hq : leftFibrations q)

include hT hq

/-- The points under a point of a prestack, seen under `π₀`. -/
theorem exists_isInitialOver_altSlice (y : W _⦋0⦌) :
    ∃ t : altSlice (SSet.const y : Δ[0] ⟶ W) ⟶ algebrasUnder (q.app _ y),
      t ≫ altSlice.forget _ = altSlice.forget _ ≫ q ∧
      (∀ s, structureEdge _ (t.app _ s) =
        q.app _ (homotopyEdge (altSlice.pointCylinder y) s).edge) ∧
      ∀ s, IsEtale (structureEdge _ (t.app _ s)) → IsInitialOver (t ≫ underPiZero _) s := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hq
  obtain ⟨t, ht⟩ := altSlice.exists_map_of_cylinder (q.app _ y) (altSlice.pointCylinder y ≫ q)
    (by rw [← Category.assoc, altSlice.ι₀_pointCylinder, const_comp])
  have he : ∀ s, structureEdge _ (t.app _ s) =
      q.app _ (homotopyEdge (altSlice.pointCylinder y) s).edge := fun s => by
    let x : (altSlice (SSet.const y : Δ[0] ⟶ W) ⊗ Δ[1]) _⦋1⦌ :=
      ((altSlice _).σ 0 s, SSet.yonedaEquiv (𝟙 Δ[1]))
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app ht (op ⦋1⦌)) x)
    exact congrArg ((altSlice.pointCylinder _).app _) (Prod.ext (σ_naturality_apply t 0 s).symm rfl)
  refine ⟨t, ?_, he, fun s hs => ?_⟩
  · have h := congrArg (ι₁ ≫ ·) ht
    dsimp only at h
    rwa [ι₁_comp_assoc, ← Category.assoc ι₁, altSlice.ι₁_pointCylinder,
      altSlice.ι₁_pointCylinder] at h
  · refine altSlice.isInitialOver_of_isCoCartesianEdge (p := q ≫ piZero k) _ _
      (underForgetHom _) ?_ ?_
    · rw [comp_whiskerRight, Category.assoc, underPiZero_cylinder, reassoc_of% ht]
    · refine (CatTransfer.isCoCartesianEdge_of_leftFibrations hq _).comp_of_app ?_
      rw [he] at hs
      exact isCoCartesianEdge_of_isEtale hT (e := Edge.mk _ rfl rfl) hs

variable {f : Z ⟶ W} (hf : leftFibrations f) (ha : IsAffineMorphismWith q {e | IsEtale e} f)

include hf ha

/-- **The fibres of an étale affine map** are discrete. -/
theorem hasDiscreteFibres_of_isEtale : HasDiscreteFibres f := by
  intro y n u hu
  obtain ⟨c, hc, he⟩ := ha.exists_initial y
  obtain ⟨t, -, ht, hi⟩ := exists_isInitialOver_altSlice hT hq y
  have hπ := hi c.1.2 (by rwa [ht, homotopyEdge_pointCylinder_eq_edge])
  have sq := isPullback_fibreProduct f (altSlice.forget (SSet.const y : Δ[0] ⟶ W))
  have hy : (altSlice.forget (SSet.const y : Δ[0] ⟶ W)).app _ (sliceIdentity y) = y :=
    SSet.yonedaEquiv_const y
  have h := exists_fill_of_isPullback sq (sliceIdentity y) (hasDiscreteFibres_of_isInitialOver
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hf) hc hπ) n u
  rw [hy] at h
  exact h hu

/-- **Transport in an étale affine map** is injective along nil-thickenings. -/
theorem isTransportInjective_of_isEtale {e : W _⦋1⦌}
    (he : IsNilThickening (piZeroMap (q.app _ e))) : IsTransportInjective f e := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hq
  let y := W.δ 1 e
  obtain ⟨c, hc, hce⟩ := ha.exists_initial y
  obtain ⟨t, htf, ht, hi⟩ := exists_isInitialOver_altSlice hT hq y
  have hce' : IsEtale (structureEdge _ (t.app _ c.1.2)) := by
    rwa [ht, homotopyEdge_pointCylinder_eq_edge]
  have sq := isPullback_fibreProduct f (altSlice.forget (SSet.const y : Δ[0] ⟶ W))
  obtain ⟨z, l, -, hl⟩ :=
    (altSlice.leftFibrations_forget (SSet.const y : Δ[0] ⟶ W)).exists_edge_lift
      (sliceIdentity y) ((Edge.mk e rfl rfl).ofEq (SSet.yonedaEquiv_const y).symm rfl)
  have hl' : (altSlice.forget (SSet.const y : Δ[0] ⟶ W)).app _ l.edge = e := hl
  rw [← hl']
  have hg : (t ≫ underPiZero _).app _ l.edge = ComposableArrows.mk₁ (underMap _ (l.map t)) :=
    nerveLift_app_edge _ (underMap _) (underMap_id _) (underMap_comp _) (l.map t)
  refine (isTransportInjective_of_isInitialOver (MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) sq hf) hc (hi c.1.2 hce') fun θ θ' h₀ h₀' h₁ hX =>
      δ_two_eq_of_cancel (h₀.trans hg) (h₀'.trans hg) h₁ fun {X} a b hXX hab => ?_).of_pullback sq
  have hv : (t ≫ underPiZero _).app _ c.1.2 = ComposableArrows.mk₀ (underObj _ (t.app _ c.1.2)) :=
    nerveLift_app_zero _ (underMap _) (underMap_id _) (underMap_comp _) (t.app _ c.1.2)
  obtain rfl : underObj _ (t.app _ c.1.2) = X :=
    Functor.congr_obj (hv.symm.trans (hX.symm.trans hXX)) 0
  refine under_hom_eq_of_comp_eq (underStructure_of_piZeroMap _ _ hce'.2)
    (isNilThickening_underMap (l.map t) ?_) hab
  have hle : (altSlice.forget _).app _ (l.map t).edge = q.app _ e :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app htf (op ⦋1⦌)) l.edge).trans
      (congrArg (q.app _) hl')
  rwa [hle]

end MainEquivalence
