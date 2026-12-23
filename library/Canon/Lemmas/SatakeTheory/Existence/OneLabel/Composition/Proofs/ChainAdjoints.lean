import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.SliceCriterion
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.FramedAdjoints
import Canon.Lemmas.SatakeTheory.HeckeAssembly.Proofs.TargetBaseChange

/-!
# Universal left adjoints for crystals on chains

A chain of two bundles is a bundle with a modification.  Every bundle on a disc comes from the
trivial one over the ground field, whose modifications are framed chains.  So pullback of crystals
along the map that forgets the modification has left adjoints, kept by base change.

## Main definitions and results

* `SatakeTheory.OneLabel.firstBundle`: the map that forgets the modification.
* `SatakeTheory.OneLabel.framedToSlice`: the modifications of the trivial bundle.
* `SatakeTheory.OneLabel.isUniversallyLeftAdjointable_firstBundle`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra Opposite DerivedGeometry
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open LanglandsSpectral (sliceTotal sliceBase sliceMap sliceToPoints)

namespace SatakeTheory.OneLabel

section Slice

variable (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The first bundle of a modification. -/
@[reducible] def firstBundle : (loopPrestack k H (Fin 2)).toBasedCategory ⥤ᵇ
    (loopPrestack k H (Fin 1)).toBasedCategory :=
  LoopChain.restrict fun _ => 0

/-- The trivial bundle over the ground ring. -/
def trivialBundle : LoopChain k H (Fin 1) := ⟨CommAlgCat.of k k, 1⟩

variable {k H}

/-- The map from the trivial bundle to a framed one. -/
def trivialToFramed {R : CommAlgCat.{u} k} (l : Fin 1 → LoopGroup k H R) (hl : l 0 = 1) :
    trivialBundle k H ⟶ ⟨R, l⟩ :=
  ⟨DiscChange.ofUnit (CommAlgCat.ofHom (Algebra.ofId k R)) 1, 1, fun i => by
    obtain rfl := Subsingleton.elim i 0
    change (l 0)⁻¹ * 1 * (DiscChange.ofUnit _ 1).loops H 1 ∈ _
    rw [hl, map_one, inv_one, one_mul, one_mul]
    exact one_mem _⟩

/-- The maps from the trivial bundle are natural. -/
theorem trivialToFramed_comp {R S : CommAlgCat.{u} k} {l : Fin 1 → LoopGroup k H R}
    {l' : Fin 1 → LoopGroup k H S} (hl : l 0 = 1) (hl' : l' 0 = 1) (φ : R ⟶ S)
    (f : (⟨R, l⟩ : LoopChain k H (Fin 1)) ⟶ ⟨S, l'⟩)
    (hf : LoopChain.Hom.change f = DiscChange.ofUnit φ 1) (hf' : LoopChain.Hom.shift f = 1) :
    trivialToFramed l hl ≫ f = trivialToFramed l' hl' := by
  refine LoopChain.Hom.ext ?_ ?_
  · refine (congrArg (DiscChange.comp _) hf).trans ((DiscChange.ofUnit_comp_one _ _).symm.trans ?_)
    exact congrArg (DiscChange.ofUnit · 1)
      (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] S) _ _))
  · change LoopChain.Hom.shift f * (LoopChain.Hom.change f).loops H 1 = 1
    rw [hf', map_one, one_mul]

/-- Framed chains are modifications under the trivial bundle. -/
def framedToSlice : (framedChains k H 1).toBasedCategory ⥤ᵇ
    (sliceTotal (V := loopPrestack k H (Fin 1)) (firstBundle k H)
      (trivialBundle k H)).toBasedCategory where
  toFunctor :=
    { obj := fun P : FramedChain k H 1 => ⟨(FramedChain.chain k H 1).obj P, trivialToFramed _ rfl⟩
      map := fun f => CategoryOfElements.homMk _ _ ((FramedChain.chain k H 1).map f)
        (trivialToFramed_comp rfl rfl (FramedChain.Hom.base f) _ rfl rfl)
      map_id := fun _ => CategoryOfElements.ext _ _ _ ((FramedChain.chain k H 1).map_id _)
      map_comp := fun f g => CategoryOfElements.ext _ _ _ ((FramedChain.chain k H 1).map_comp f g) }
  w := rfl

instance faithful_framedToSlice : (framedToSlice (k := k) (H := H)).toFunctor.Faithful :=
  ⟨fun h => FramedChain.Hom.ext
    (congrArg (fun f => (LoopChain.Hom.change (Subtype.val f)).base) h)⟩

instance full_framedToSlice : (framedToSlice (k := k) (H := H)).toFunctor.Full := ⟨fun {P Q} χ => by
  let P' : FramedChain k H 1 := P
  let Q' : FramedChain k H 1 := Q
  obtain ⟨χ, hχ⟩ := χ
  let d : DiscChange P'.base Q'.base := LoopChain.Hom.change χ
  let t : LoopGroup k H Q'.base := LoopChain.Hom.shift χ
  have ht : t = 1 := (mul_one t).symm.trans ((congrArg (t * ·) (map_one (d.loops H)).symm).trans
    (congrArg LoopChain.Hom.shift hχ))
  have hb {R : CommAlgCat.{u} k} (f g : CommAlgCat.of k k ⟶ R) : f = g :=
    CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] R) _ _)
  have hd : d = DiscChange.ofUnit d.base 1 :=
    (DiscChange.existsUnique_comp _ d.base _ (hb _ _)).unique
      ⟨rfl, congrArg LoopChain.Hom.change hχ⟩ ⟨rfl, (DiscChange.ofUnit_comp_one _ _).symm.trans
        (congrArg (DiscChange.ofUnit · 1) (hb _ _))⟩
  refine ⟨(⟨d.base, fun i => ?_⟩ : FramedChain.Hom P' Q'), CategoryOfElements.ext _ _ _
    (LoopChain.Hom.ext hd.symm ht.symm)⟩
  have h : (Q'.loop i)⁻¹ * t * d.loops H (P'.loop i) ∈ _ := LoopChain.Hom.isArc χ i.succ
  rwa [ht, mul_one, hd] at h⟩

/-- Every modification under the trivial bundle is a framed chain. -/
theorem reachesPoints_framedToSlice :
    LanglandsTheory.BunPicard.ReachesPoints (framedToSlice (k := k) (H := H)) := by
  rintro ⟨w, m⟩
  let w' : LoopChain k H (Fin 2) := w
  let m' : LoopChain.Hom (trivialBundle k H) ⟨w'.base, fun _ => w'.loop 0⟩ := m
  let c : DiscChange (CommAlgCat.of k k) w'.base := m'.change
  let t : LoopGroup k H w'.base := m'.shift
  obtain ⟨d, ⟨hd, hdc⟩, -⟩ := DiscChange.existsUnique_comp
    (DiscChange.ofUnit (CommAlgCat.ofHom (Algebra.ofId k w'.base)) 1) (𝟙 _) c
      (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] w'.base) _ _))
  obtain ⟨d', -, -, hdd⟩ := DiscChange.exists_inverse hd
  have hl (x : LoopGroup k H w'.base) : d.loops H (d'.loops H x) = x := by
    rw [← DiscChange.loops_comp, hdd, DiscChange.loops_id]
  let P : FramedChain k H 1 := ⟨w'.base, fun _ => d'.loops H (t⁻¹ * w'.loop 1)⟩
  let χ : (FramedChain.chain k H 1).obj P ⟶ w := ⟨d, t, fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · change (w'.loop 0)⁻¹ * t * d.loops H 1 ∈ _
      have h : (w'.loop 0)⁻¹ * t * c.loops H 1 ∈ _ := m'.isArc 0
      rwa [map_one] at h ⊢
    · obtain rfl := Subsingleton.elim i 0
      change (w'.loop 1)⁻¹ * t * d.loops H (d'.loops H (t⁻¹ * w'.loop 1)) ∈ _
      rw [hl, mul_assoc, mul_inv_cancel_left, inv_mul_cancel]
      exact one_mem _⟩
  refine ⟨P, CategoryOfElements.homMk _ _ χ (LoopChain.Hom.ext hdc ?_),
    IsHomLift.of_fac' _ _ _ rfl rfl (hd.trans ?_)⟩
  · exact (congrArg (t * ·) (map_one (d.loops H))).trans (mul_one t)
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end Slice

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH

/-- **Universal left adjoints for crystals on modifications** of a bundle. -/
theorem isUniversallyLeftAdjointable_firstBundle :
    IsUniversallyLeftAdjointable (deRhamMap (firstBundle k H)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let v : (loopPrestack k H (Fin 1)).obj := trivialBundle k H
  refine LanglandsSpectral.isUniversallyLeftAdjointable_deRhamMap_of_slices _ fun x _ =>
    ⟨v, ⟨?_⟩, ?_⟩
  · let x' : LoopChain k H (Fin 1) := x
    refine ⟨DiscChange.ofUnit (CommAlgCat.ofHom (Algebra.ofId k x'.base)) 1, x'.loop 0, fun i => ?_⟩
    obtain rfl := Subsingleton.elim i 0
    change (x'.loop 0)⁻¹ * x'.loop 0 * (DiscChange.ofUnit _ 1).loops H 1 ∈ _
    rw [map_one, mul_one, inv_mul_cancel]
    exact one_mem _
  let G := (sliceMap (firstBundle k H) v).comp (sliceToPoints v)
  have he : Prestack.IsPointwiseEquivalence (deRhamMap (framedToSlice (k := k) (H := H))) :=
    isWeakEquivalence_fibre_deRhamMap _ fun R _ =>
      LanglandsTheory.BunPicard.isEquivalence_fibre_of_fullyFaithful _ reachesPoints_framedToSlice R
  have hG : IsUniversallyLeftAdjointable (deRhamMap G) := by
    have h : IsUniversallyLeftAdjointable (deRhamMap framedToSlice ≫ deRhamMap G) := by
      rw [← LanglandsSpectral.deRhamMap_comp']
      exact isUniversallyLeftAdjointable_framedToPoint hH _
    exact Prestack.isUniversallyLeftAdjointable_iff_forall.2 fun A t =>
      (Prestack.hasKeptUniversalArrows_comp_iff he _ t).1
        (Prestack.isUniversallyLeftAdjointable_iff_forall.1 h A t)
  exact hG.of_square (Prestack.isPointwiseEquivalence_id _)
    (LanglandsSpectral.isPointwiseEquivalence_deRhamMap_sliceToPoints v)
    ((Category.id_comp _).trans (LanglandsSpectral.deRhamMap_comp' _ _))

end SatakeTheory.OneLabel

end
