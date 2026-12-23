import Canon.Lemmas.SatakeTheory.GivenTransport.Proofs.TensorCarries
import Canon.Lemmas.SatakeTheory.GivenTransport.WholeFamily
import Canon.Lemmas.SatakeTheory.TupleFibre.OnePosition
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.CrystalPoints

/-!
# Fusion of representations

Quasi-coherent sheaves on the prestack spread over a power of the curve are the fibre of the family
of representations over a Hecke colour with one cluster of labels, and crystals on the power are
that over a base colour.  An operation with such a colour as output takes colours to the tensor
product of the pullbacks of their values, along the maps from the spread prestack, or from the
power, to the spaces of these values.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.carries_sectionsToFibre`: fusion at a colour whose points are those of a prestack.
* `SatakeTheory.carries_fromSpreadSheaves`: fusion at a Hecke colour.
* `SatakeTheory.carries_crystalColour`: fusion at a base colour.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
open LanglandsTheory.Sections (toParts)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsSpectral (operationPoints vertexSections toFibre toFamily sectionsOn sectionsPullback)

noncomputable section

namespace SatakeTheory

/-- The points at the only position of a tuple are those over its identity. -/
theorem toParts_toIdentity {O : Type u} [Category.{0} O] {π : O ⥤ FinPtd.{u}} {X : O}
    {r : Fin (π.obj X).card} (hr : ∀ s, s = r) {W : SSet.{u}} (ω : W ⟶ nerve (Operation π)) :
    toParts ω (ComposableArrows.mk₀ X) r ≫ partPoints.toIdentity hr ω 0 = 𝟙 _ := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  exact (Category.assoc _ _ _).trans ((congrArg (toParts _ _ _ ≫ ·)
    (pullback.lift_snd _ _ _)).trans ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm))

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {n : ℕ}
  {b : Bool} {Y : FactorisationOperad.{u + 1}}

/-- The operation of a map to a colour. -/
abbrev outputOperation (f : Y ⟶ oneColour.{u} n b) : FactorisationOperation.{u + 1} :=
  (SubOperation.toOperation (π := FactorisationOperad.toFinPtd) (ComposableArrows.mk₁ f)).obj
    (LanglandsTheory.startPart (0 : Fin 1))

section Output

variable {P : Prestack k}
  {m : operationPoints (colourOperations X W) (oneOperation.{u} n b) ⟶ Prestack.dgPoints P}
  (hm : m ≫ Prestack.dgPoints.algebra P =
    operationPoints.base (colourOperations X W) (colourAlgebras X W) _)
  {f : Y ⟶ oneColour.{u} n b}
  {J : operationPoints (colourOperations X W) (outputOperation f) ⟶ Prestack.dgPoints P}
  (hJ : IsTransportedMap (colourAlgebras X W) (LanglandsTheory.pushHom
    (π := FactorisationOperad.toFinPtd) (σ := ComposableArrows.mk₁ f) (0 : Fin 1))
    (Prestack.dgPoints.algebra P) J m)

include hJ

/-- The points over a map to a colour keep their dg algebras. -/
theorem output_algebra : J ≫ Prestack.dgPoints.algebra P =
    operationPoints.base (colourOperations X W) (colourAlgebras X W) (outputOperation f) := by
  obtain ⟨-, h, hb, rfl, -⟩ := hJ
  rw [Category.assoc, hb, ι₀_fst_assoc]

include hm

/-- **Sections descend from the points over a map to a colour** when they do over its identity. -/
theorem descends_output {E S : SSet.{u + 1}} [Quasicategory S] {q : E ⟶ S}
    (hq : InnerFibration q) (v : DGAlgebra k ⟶ S)
    (hd : MarkedPair.Descends q (Prestack.dgPoints.algebra P ≫ v) m) :
    MarkedPair.Descends q (Prestack.dgPoints.algebra P ≫ v) J := by
  have hJA := output_algebra hJ
  obtain ⟨t, h, hb, h₀, h₁⟩ := hJ
  let A := Prestack.dgPoints.algebra P
  have hl : m ≫ A ≫ v = operationPoints.base (colourOperations X W) (colourAlgebras X W) _ ≫ v :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) hm)
  have ht : (t.target ≫ m) ≫ A ≫ v =
      operationPoints.base (colourOperations X W) (colourAlgebras X W) (outputOperation f) ≫ v :=
    (Category.assoc _ _ _).trans ((congrArg (t.target ≫ ·) hl).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) t.target_base)))
  refine (MarkedPair.descends_iff_of_homotopy hq h
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v) hb).trans (Category.assoc _ _ _))) h₀ h₁
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) hJA)) ht).2 (hd.comp ?_)
  rw [hl]
  let g := (SubOperation.toOperation (ComposableArrows.mk₁ f)).map
    (LanglandsTheory.pushHom (π := FactorisationOperad.toFinPtd) (σ := ComposableArrows.mk₁ f)
      (0 : Fin 1))
  refine LanglandsTheory.Sections.descends_transport hq v
    (LanglandsSpectral.leftFibrations_dgPointsOver X W) g
    (fun C θ hθ => LanglandsSpectral.liftsAlongOutputs_representationPoints X W θ fun c => ?_)
    t.target t.target_base t.path
    (t.path_toOperation.trans (congrArg (snd _ _ ≫ ·)
      (LanglandsTheory.Hecke.partEdge_toOperation _))) t.path_base t.ι₀_path t.ι₁_path
  obtain h | h := hθ c <;> rw [h]
  exacts [⟨rfl, rfl⟩, ⟨rfl, rfl⟩]

variable [CharZero k]
  (hd : MarkedPair.Descends (moduleFamilyProj k)
    (lift (Prestack.dgPoints.algebra P) (SSet.const (NFin.pt 1))) m) {K : SSet.{u + 1}}
  {a : K ⟶ (fibre (representationFamily.proj X W) (nerveEquiv.symm Y) : SSet.{u + 1})}
  {a' : K ⟶ (vertexSections (colourOperations X W) (colourAlgebras X W) (moduleFamilyProj k)
    (ComposableArrows.mk₀ Y) : SSet.{u + 1})}
  (ha : a ≫ (fibre _ _).ι = a' ≫ toFamily _ _ _ _) {r : ℕ}
  {i₀ : Fin r → Fin (FactorisationOperad.toFinPtd.obj Y).card} (hi₀ : StrictMono i₀)
  (hi : ∀ i, positionMap FactorisationOperad.toFinPtd f i = some (0 : Fin 1) ↔ i ∈ Set.range i₀)
  (v : ∀ j, PositionValue a' (i₀ j)) {g : ∀ j, (Prestack.dgPoints P : SSet.{u + 1}) ⟶ (v j).space}
  (hg : ∀ j, g j ≫ (v j).base = Prestack.dgPoints.algebra P)
  (hgv : ∀ j, IsTransportedMap (colourAlgebras X W) (toInput ((hi (i₀ j)).2 ⟨j, rfl⟩)) (v j).base
    (J ≫ g j) (v j).map)
  {N : K ⟶ (Prestack.QCoh P : SSet.{u + 1})}
  {x : K ⟶ sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra P)}
  {pr : Fin r → (K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra P))}
  {t : K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra P)}

include hd hi₀ hi ha hgv

/-- **Fusion at a colour whose points are those of a prestack**: the universal sheaf with a
transformation from the pullbacks of the values at the inputs. -/
theorem carries_sectionsToFibre
    (h : IsUniversalTransformation (fun j => ((v j).sections ≫ (underlying _).ι) ≫
        sectionsPullback (moduleFamilyProj k) (g j) (hg j)) (N ≫ (underlying _).ι) (𝟙 _)
      (Category.id_comp _) x pr t) :
    Carries (representationFamily.proj X W) f a
      (N ≫ correspondenceFamily.sectionsToFibre (π := FactorisationOperad.toFinPtd)
        (X := oneColour.{u} n b) (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _)
        (colourOperations X W) (colourAlgebras X W) (moduleFamilyProj k)
        (Prestack.dgPoints.algebra P) m hm) := by
  obtain ⟨R, hR, hRv⟩ := exists_vertexSections_of_one (π := FactorisationOperad.toFinPtd)
    (X := oneColour.{u} n b) (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _)
    (colourOperations X W) (colourAlgebras X W) (moduleFamilyProj k) (Prestack.dgPoints.algebra P)
    m hm (j' := m) hm ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m)
      (toParts_toIdentity _ _)).trans (Category.id_comp _)))
  have := LanglandsSpectral.quasicategory_moduleBase k
  have hq := LanglandsSpectral.isCoCartesianFibration_representationFamily X W
  obtain ⟨a₁, ha₁⟩ := exists_allObjects a
  obtain ⟨b₁, hb₁⟩ := exists_allObjects
    (N ≫ correspondenceFamily.sectionsToFibre (π := FactorisationOperad.toFinPtd)
        (X := oneColour.{u} n b) (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _)
        (colourOperations X W) (colourAlgebras X W) (moduleFamilyProj k)
        (Prestack.dgPoints.algebra P) m hm)
  refine carries_of_all hq ha₁ hb₁ (carries_of_spaces (ω := colourOperations X W)
    (β := colourAlgebras X W) (LanglandsSpectral.leftFibrations_dgPointsOver X W) (P := Set.univ)
    rfl (isCoCartesianFibration_allObjects hq) (c := (0 : Fin 1))
    (fun i => Subsingleton.elim (α := Fin 1) _ _)
    (card_leaves_startPart hi₀ hi) hi₀ (fun j => toInput ((hi (i₀ j)).2 ⟨j, rfl⟩)) (ha₁.trans ha) v
    (b' := N ≫ R) ?_
    { space := _
      base := Prestack.dgPoints.algebra P
      map := m
      map_base := hm
      sections := N
      valueAt_eq := (Category.assoc _ _ _).trans (congrArg (N ≫ ·) hRv) } hd
    (J := J) (output_algebra hJ) ?_ hg hgv (g' := 𝟙 _)
    (Category.id_comp _) (by rw [Category.comp_id]; exact hJ) h)
  · refine hb₁.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    rw [← hR]
    exact (Category.assoc _ _ _).trans (congrArg (N ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (R ≫ ·) (Subcomplex.lift_ι _ _))))
  · have h₁ := descends_output hm hJ (isCoCartesianFibration_moduleFamilyProj k).1
      (lift (𝟙 (DGAlgebra k)) (SSet.const (NFin.pt 1)))
    rw [comp_lift, Category.comp_id, SSet.comp_const] at h₁
    exact h₁ hd

end Output

section Hecke

variable (f : Y ⟶ oneColour.{u} n true)

variable (X W) in
/-- The points of representations over a map to a Hecke colour, as points of the spread prestack. -/
def outputSpread : operationPoints (colourOperations X W) (outputOperation f) ⟶
    Prestack.dgPoints (spreadPrestack X W (Labels.{u} n)) :=
  colourSpread X W (cluster_oneOperation n true) rfl (oneLabels n true)

/-- **Transport to the identity of the Hecke colour** keeps the points of the spread prestack. -/
theorem isTransportedMap_outputSpread :
    IsTransportedMap (colourAlgebras X W)
      (LanglandsTheory.pushHom (π := FactorisationOperad.toFinPtd) (σ := ComposableArrows.mk₁ f)
        (0 : Fin 1))
      (Prestack.dgPoints.algebra (spreadPrestack X W (Labels.{u} n)))
      (outputSpread X W f) (colourPoints.toDgPoints X W n) := by
  rw [← colourSpread_oneOperation]
  exact isTransportedMap_colourSpread (f := LanglandsTheory.pushHom
    (π := FactorisationOperad.toFinPtd) (σ := ComposableArrows.mk₁ f) (0 : Fin 1))
    (cluster_oneOperation n true) (cluster_oneOperation n true) rfl rfl (oneLabels n true)
    (oneLabels n true) fun _ => rfl

variable {f} [CharZero k] {K : SSet.{u + 1}}
  {a : K ⟶ (fibre (representationFamily.proj X W) (nerveEquiv.symm Y) : SSet.{u + 1})}
  {a' : K ⟶ (vertexSections (colourOperations X W) (colourAlgebras X W) (moduleFamilyProj k)
    (ComposableArrows.mk₀ Y) : SSet.{u + 1})}
  (ha : a ≫ (fibre _ _).ι = a' ≫ toFamily _ _ _ _) {r : ℕ}
  {i₀ : Fin r → Fin (FactorisationOperad.toFinPtd.obj Y).card} (hi₀ : StrictMono i₀)
  (hi : ∀ i, positionMap FactorisationOperad.toFinPtd f i = some (0 : Fin 1) ↔ i ∈ Set.range i₀)
  (v : ∀ j, PositionValue a' (i₀ j))
  {g : ∀ j, (Prestack.dgPoints (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶ (v j).space}
  (hg : ∀ j, g j ≫ (v j).base = Prestack.dgPoints.algebra (spreadPrestack X W (Labels.{u} n)))
  (hgv : ∀ j, IsTransportedMap (colourAlgebras X W) (toInput ((hi (i₀ j)).2 ⟨j, rfl⟩)) (v j).base
    (outputSpread X W f ≫ g j) (v j).map)
  {N : K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1})}
  {x : K ⟶ sectionsOn (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (spreadPrestack X W (Labels.{u} n)))}
  {pr : Fin r → (K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (spreadPrestack X W (Labels.{u} n))))}
  {t : K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (spreadPrestack X W (Labels.{u} n)))}

include hi₀ hi ha hgv

/-- **Fusion at a Hecke colour**: the universal sheaf with a transformation from the pullbacks of
the values at the inputs. -/
theorem carries_fromSpreadSheaves
    (h : IsUniversalTransformation (fun j => ((v j).sections ≫ (underlying _).ι) ≫
        sectionsPullback (moduleFamilyProj k) (g j) (hg j)) (N ≫ (underlying _).ι) (𝟙 _)
      (Category.id_comp _) x pr t) :
    Carries (representationFamily.proj X W) f a (N ≫ fromSpreadSheaves X W n) := by
  have := LanglandsSpectral.quasicategory_moduleBase k
  have hd := colourPoints.descends_toDgPoints X W n (isCoCartesianFibration_moduleFamilyProj k).1
    (lift (𝟙 (DGAlgebra k)) (SSet.const (NFin.pt 1)))
  rw [comp_lift, Category.comp_id, SSet.comp_const] at hd
  exact carries_sectionsToFibre (colourPoints.toDgPoints_algebra X W n)
    (isTransportedMap_outputSpread f) hd ha hi₀ hi v hg hgv h

end Hecke

section Base

variable (f : Y ⟶ oneColour.{u} n false)

variable (X W) in
/-- The points of representations over a map to a base colour, as tuples of points. -/
def outputTuples : operationPoints (colourOperations X W) (outputOperation f) ⟶
    Prestack.dgPoints (tuplesDeRham X (Labels.{u} n)) :=
  colourPoint X W (cluster_oneOperation n false) (oneLabels n false)

/-- **Transport to the identity of the base colour** keeps the tuples. -/
theorem isTransportedMap_outputTuples :
    IsTransportedMap (colourAlgebras X W)
      (LanglandsTheory.pushHom (π := FactorisationOperad.toFinPtd) (σ := ComposableArrows.mk₁ f)
        (0 : Fin 1))
      (Prestack.dgPoints.algebra (tuplesDeRham X (Labels.{u} n)))
      (outputTuples X W f) (colourPoint X W (cluster_oneOperation n false) (oneLabels n false)) :=
  isTransportedMap_colourPoint (f := LanglandsTheory.pushHom
    (π := FactorisationOperad.toFinPtd) (σ := ComposableArrows.mk₁ f) (0 : Fin 1))
    (cluster_oneOperation n false) (cluster_oneOperation n false) (oneLabels n false)
    (oneLabels n false) fun _ => rfl

variable [CharZero k]

/-- Crystals as a base colour are given by their values at the tuples. -/
theorem crystalColour_eq :
    crystalColour X W n = correspondenceFamily.sectionsToFibre (π := FactorisationOperad.toFinPtd)
      (X := oneColour.{u} n false) (r := (0 : Fin 1))
      (fun _ => Subsingleton.elim (α := Fin 1) _ _) (colourOperations X W) (colourAlgebras X W)
      (moduleFamilyProj k) (Prestack.dgPoints.algebra (tuplesDeRham X (Labels.{u} n)))
      (colourPoint X W (cluster_oneOperation n false) (oneLabels n false))
      (colourPoint_algebra X W _ _) := by
  have e : pulledTuples X n false (representationPoints X W).hom rfl rfl =
      colourPoint X W (cluster_oneOperation n false) (oneLabels n false) := by
    refine dgPoints_hom_ext ?_ ?_
    · refine Eq.trans ?_ (dgPointFamily_points _ _ _).symm
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (dgPointFamily_points _ _ _))).trans
        (colourTuple_oneOperation ?_).symm
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (colourTuplePoints.toTuples_oneColourTuples X n false)).trans
          ((pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _).symm))))
    · refine Eq.trans ?_ (colourPoint_algebra X W _ _).symm
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (colourTuplePoints.toDGPoints_algebra X n false)).trans
          ((pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)))))
  refine (cancel_mono (fibre _ _).ι).1 ((crystalColour_ι X W n).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sheafFamily.pullback _ _ _)
    (crystalTuples_ι X n)).trans ((crystalObjects_pullback X n false (representationPoints X W).hom
      rfl rfl ((congrArg (· ≫ _) e).trans (colourPoint_algebra X W _ _))).trans ?_))
  refine Eq.trans ?_ (Subcomplex.lift_ι _ _).symm
  simp only [e]
  rfl

variable {f} {K : SSet.{u + 1}}
  {a : K ⟶ (fibre (representationFamily.proj X W) (nerveEquiv.symm Y) : SSet.{u + 1})}
  {a' : K ⟶ (vertexSections (colourOperations X W) (colourAlgebras X W) (moduleFamilyProj k)
    (ComposableArrows.mk₀ Y) : SSet.{u + 1})}
  (ha : a ≫ (fibre _ _).ι = a' ≫ toFamily _ _ _ _) {r : ℕ}
  {i₀ : Fin r → Fin (FactorisationOperad.toFinPtd.obj Y).card} (hi₀ : StrictMono i₀)
  (hi : ∀ i, positionMap FactorisationOperad.toFinPtd f i = some (0 : Fin 1) ↔ i ∈ Set.range i₀)
  (v : ∀ j, PositionValue a' (i₀ j))
  {g : ∀ j, (Prestack.dgPoints (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) ⟶ (v j).space}
  (hg : ∀ j, g j ≫ (v j).base = Prestack.dgPoints.algebra (tuplesDeRham X (Labels.{u} n)))
  (hgv : ∀ j, IsTransportedMap (colourAlgebras X W) (toInput ((hi (i₀ j)).2 ⟨j, rfl⟩)) (v j).base
    (outputTuples X W f ≫ g j) (v j).map)
  {N : K ⟶ (Prestack.QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1})}
  {x : K ⟶ sectionsOn (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (tuplesDeRham X (Labels.{u} n)))}
  {pr : Fin r → (K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (tuplesDeRham X (Labels.{u} n))))}
  {t : K ⊗ Δ[1] ⟶ sectionsOn (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (tuplesDeRham X (Labels.{u} n)))}

include hi₀ hi ha hgv

/-- **Fusion at a base colour**: the universal crystal with a transformation from the pullbacks of
the values at the inputs. -/
theorem carries_crystalColour
    (h : IsUniversalTransformation (fun j => ((v j).sections ≫ (underlying _).ι) ≫
        sectionsPullback (moduleFamilyProj k) (g j) (hg j)) (N ≫ (underlying _).ι) (𝟙 _)
      (Category.id_comp _) x pr t) :
    Carries (representationFamily.proj X W) f a (N ≫ crystalColour X W n) := by
  have := LanglandsSpectral.quasicategory_moduleBase k
  rw [crystalColour_eq]
  exact carries_sectionsToFibre (colourPoint_algebra X W _ _) (isTransportedMap_outputTuples f)
    (MarkedPair.descends_of_isIso (isCoCartesianFibration_moduleFamilyProj k).1 _) ha hi₀ hi v hg
    hgv h

end Base

end SatakeTheory

end
