import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.ReductionPoints
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.PowerStack
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.MappingValues
import Canon.Lemmas.SatakeTheory.Tori.Characters.Entries
import Canon.Lemmas.SatakeTheory.Tori.Fibres.DGPointFamilies
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.RepresentationGraphs

/-!
# The values of a local system at the entries of a tuple are those at the marked points

Over the tuple with one Hecke colour of `n + 1` labels in one cluster, a point of the spaces of
representations gives a point of the power `Wⁿ⁺¹`, its values at the marked points.  It is the image
of the point of the prestack spread over the power of the curve under the values at the entries.

## Main definitions

* `SatakeTheory.spreadValues X W n`: the values at the entries of a tuple.

## Main results

* `SatakeTheory.markedEvaluation_eq`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet SSet.ArrowRetraction
open LanglandsTheory.RanTuples (Labels powerSection powerIncidenceMap spreadRestriction)

noncomputable section

namespace SatakeTheory

section Comap

variable {S S' K : SSet.{u}} (s : S' ⟶ S) {N W : Over S} {N₁ : Over S'}
  (g : (Over.map s).obj N₁ ⟶ N)

/-- Constant triples go to constant triples. -/
theorem constTriple_alongTriples (τ : K ⟶ S') (z : K ⟶ N₁.left) (h : 𝟙 K ≫ τ = z ≫ N₁.hom)
    (h' : 𝟙 K ≫ τ ≫ s = (z ≫ g.left) ≫ N.hom) :
    pullback.lift (𝟙 K) z h ≫ constTriple τ N₁.hom ≫
        mappingFibration.alongTriples s g τ (τ ≫ s) rfl =
      pullback.lift (𝟙 K) (z ≫ g.left) h' ≫ constTriple (τ ≫ s) N.hom := by
  have hc : ArrowRetraction.constArrow S' ≫ (ihom (Δ[1] : SSet.{u})).map s =
      s ≫ ArrowRetraction.constArrow S := by
    rw [ArrowRetraction.constArrow, ArrowRetraction.constArrow, toArrows, toArrows,
      ← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left]
    rfl
  have h₁ := congrArg (pullback.lift (𝟙 K) (z ≫ g.left) h' ≫ ·)
    (mappingFibration.constTriple_arrow (τ ≫ s) N.hom)
  have h₂ := congrArg (pullback.lift (𝟙 K) z h ≫ · ≫ (ihom Δ[1]).map s)
    (mappingFibration.constTriple_arrow τ N₁.hom)
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, LanglandsSpectral.alongTriples_point,
      mappingFibration.constTriple_point, pullback.lift_fst, Category.assoc,
      mappingFibration.constTriple_point, pullback.lift_fst]
  · rw [Category.assoc, Category.assoc, LanglandsSpectral.alongTriples_arrow]
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (h₂.trans
      (Eq.trans ?_ (h₁.symm.trans (Category.assoc _ _ _).symm)))
    simp only [Category.assoc, pullback.lift_fst_assoc, hc]
  · rw [Category.assoc, Category.assoc, LanglandsSpectral.alongTriples_end,
      reassoc_of% mappingFibration.constTriple_end τ N₁.hom, pullback.lift_snd_assoc,
      Category.assoc, mappingFibration.constTriple_end, pullback.lift_snd]

end Comap

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {n : ℕ}
  {K : SSet.{u + 1}}

/-- **The value at an entry** of the restriction of a point of representations to the power is its
value at the incidence of this entry. -/
theorem spreadRestriction_entryValue (b : K ⟶ (representationPoints X W).left)
    (τ : K ⟶ (tuplesDeRham X (Labels.{u} n)).points)
    (hb : b ≫ (representationPoints X W).hom = τ ≫ powerSection X n) (i : Labels.{u} n)
    (h : b ≫ (representationPoints X W).hom =
      ((τ ≫ LanglandsSpectral.entrySection X i) ≫ (powerIncidenceMap X n).left) ≫
        (operationIncidence X).hom) :
    (pullback.lift b τ hb ≫ (spreadRestriction X W n).left) ≫
        Prestack.Hom.points (Tori.entryValue X W i) =
      pullback.lift b ((τ ≫ LanglandsSpectral.entrySection X i) ≫ (powerIncidenceMap X n).left) h ≫
        (mappingFibration.eval (operationIncidence X)
          ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)).left ≫ pullback.fst _ _ := by
  let A : Over.mk τ ⟶ (Over.pullback (powerSection X n)).obj (representationPoints X W) :=
    Over.homMk (pullback.lift b τ hb) (pullback.lift_snd _ _ _)
  let F := A ≫ spreadRestriction X W n
  let z := τ ≫ LanglandsSpectral.entrySection X i
  have hz : 𝟙 K ≫ τ = z ≫ (incidenceDeRham X (Labels.{u} n)).hom :=
    (Category.id_comp _).trans (Tori.comp_entrySection_hom X τ i).symm
  have h' : 𝟙 K ≫ τ ≫ powerSection X n =
      (z ≫ (powerIncidenceMap X n).left) ≫ (operationIncidence X).hom :=
    (Category.id_comp _).trans (hb.symm.trans h)
  let B : Over.mk (τ ≫ powerSection X n) ⟶ representationPoints X W := Over.homMk b hb
  have hF : (𝟙 K ≫ F.left) ≫ (mappingFibration _ _).hom =
      z ≫ (incidenceDeRham X (Labels.{u} n)).hom :=
    (Category.assoc _ _ _).trans ((congrArg (𝟙 K ≫ ·) (Over.w F)).trans hz)
  have hB : (𝟙 K ≫ B.left) ≫ (representationPoints X W).hom =
      (z ≫ (powerIncidenceMap X n).left) ≫ (operationIncidence X).hom :=
    (congrArg (· ≫ _) (Category.id_comp _)).trans h
  have e₁ : pullback.lift (𝟙 K) z hz ≫ constTriple τ (incidenceDeRham X (Labels.{u} n)).hom ≫
      mappingFibration.adjunctMap F = F.left ≫ Tori.entryPair X W i ≫
        (mappingFibration.eval (incidenceDeRham X _) (targetOverTuples X W _)).left := by
    refine (congrArg (_ ≫ ·) (mappingFibration.constTriple_adjunctMap F)).trans
      ((lift_uncurry F (𝟙 K) z hz hF).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)
    · exact (pullback.lift_fst _ _ _).trans ((Category.id_comp _).trans
        ((Category.comp_id _).symm.trans
          ((congrArg (F.left ≫ ·) (pullback.lift_fst _ _ _)).symm.trans
            (Category.assoc _ _ _).symm)))
    · refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine Eq.trans ?_ (congrArg (F.left ≫ ·) (pullback.lift_snd _ _ _)).symm
      exact (congrArg (· ≫ _) (Over.w F).symm).trans (Category.assoc _ _ _)
  have e₂ : pullback.lift (𝟙 K) (z ≫ (powerIncidenceMap X n).left) h' ≫
      constTriple (τ ≫ powerSection X n) (operationIncidence X).hom ≫
        mappingFibration.adjunctMap B = pullback.lift b (z ≫ (powerIncidenceMap X n).left) h ≫
          (mappingFibration.eval (operationIncidence X) _).left := by
    refine (congrArg (_ ≫ ·) (mappingFibration.constTriple_adjunctMap B)).trans
      ((lift_uncurry B (𝟙 K) _ h' hB).trans ?_)
    refine congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)
    · exact (pullback.lift_fst _ _ _).trans
        ((Category.id_comp _).trans (pullback.lift_fst _ _ _).symm)
    · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  have e₃ := congrArg (fun t => pullback.lift (𝟙 K) z hz ≫ constTriple τ _ ≫ t)
    (adjunctMap_spreadRestriction b hb)
  have e₄ := congrArg (· ≫ mappingFibration.adjunctMap B ≫ pullback.fst _ _)
    (constTriple_alongTriples (powerSection X n) (powerIncidenceMap X n) τ z hz h')
  refine Eq.trans ?_ ((congrArg (· ≫ pullback.fst _ _) e₁).symm.trans ?_)
  · simp only [Category.assoc]
    rfl
  · refine Eq.trans ?_ (e₃.trans ?_)
    · simp only [Category.assoc]
      rfl
    · refine Eq.trans ?_ (e₄.trans ?_)
      · simp only [Category.assoc]
        rfl
      · refine Eq.trans ?_ ((congrArg (· ≫ pullback.fst _ _) e₂).trans (Category.assoc _ _ _))
        simp only [Category.assoc]

/-- The point at a label of a tuple over the only part of the one-colour tuple. -/
theorem markedIncidence_point (i : Fin (n + 1))
    {e : (wholePartOperation k n ⋙ operationTupleFunctor X).Elements}
    {e' : (tupleFunctor X (Labels.{u} n)).Elements}
    (h : (elementsPrecomp (wholePartOperation k n) (operationTupleFunctor X)).obj e =
      (LanglandsTheory.RanTuples.powerTupleFunctor X n).obj e') :
    (LanglandsSpectral.pairPointFunctor X).obj ((operationIncidenceProperty X).ι.obj
        ((markedIncidenceFunctor X n i).obj e)) =
      (LanglandsSpectral.pairPointFunctor X).obj ((operationIncidenceProperty X).ι.obj
        ((LanglandsTheory.RanTuples.powerIncidenceFunctor X n).obj
          ((NatTrans.mapElements (LanglandsSpectral.entryIncidence X ⟨i⟩)).obj e'))) := by
  obtain ⟨⟨s, R⟩, ⟨x⟩⟩ := e
  obtain ⟨R', ⟨y⟩⟩ := e'
  obtain rfl : s = ⟨0, 0, 0, le_rfl, le_rfl, (0 : Fin 1)⟩ := by
    obtain ⟨a, b, c, h₁, h₂, r⟩ := s
    obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  obtain rfl : R = R' := congrArg (fun e : (operationTupleFunctor X).Elements => e.1.2) h
  have h' := eq_of_heq (Sigma.mk.inj h).2
  exact congrArg (Sigma.mk R) (congrFun (congrArg (fun z => z.down.1) h') i)

/-- The points at a label of a chain of tuples over the only part of the one-colour tuple. -/
theorem markedIncidence_chain (i : Fin (n + 1)) {m : ℕ}
    {c : ComposableArrows (wholePartOperation k n ⋙ operationTupleFunctor X).Elements m}
    {c' : ComposableArrows (tupleFunctor X (Labels.{u} n)).Elements m}
    (h : c ⋙ elementsPrecomp (wholePartOperation k n) (operationTupleFunctor X) =
      c' ⋙ LanglandsTheory.RanTuples.powerTupleFunctor X n) :
    c ⋙ markedIncidenceFunctor X n i ⋙ (operationIncidenceProperty X).ι ⋙
        LanglandsSpectral.pairPointFunctor X =
      c' ⋙ NatTrans.mapElements (LanglandsSpectral.entryIncidence X ⟨i⟩) ⋙
        LanglandsTheory.RanTuples.powerIncidenceFunctor X n ⋙ (operationIncidenceProperty X).ι ⋙
          LanglandsSpectral.pairPointFunctor X :=
  LanglandsSpectral.elements_chain_ext
    (congrArg (· ⋙ CategoryOfElements.π (operationTupleFunctor X) ⋙ CategoryTheory.Prod.snd _ _) h)
    (markedIncidence_point i (congrArg
      (fun c : ComposableArrows (operationTupleFunctor X).Elements m => c.obj 0) h))

/-- The points of incidences given by a functor. -/
theorem comp_incidencePoints {C : Type (u + 1)} [Category.{u} C]
    {f : K ⟶ (operationIncidence X).left} {g : K ⟶ nerve C}
    {G : C ⥤ (operationIncidenceProperty X).FullSubcategory}
    (h : f ≫ pullback.snd _ _ = g ≫ nerveMap G) : f ≫ LanglandsSpectral.incidencePoints X = g ≫
      nerveMap (G ⋙ (operationIncidenceProperty X).ι ⋙ LanglandsSpectral.pairPointFunctor X) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap _)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap _) h))).trans ?_)
  exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

variable (X W n) in
/-- The points over the tuple with one colour, over its identity. -/
abbrev wholeIdentity : wholePartPoints X W n ⟶ colourPoints X W n :=
  partPoints.toIdentity (π := FactorisationOperad.toFinPtd)
    (X := LanglandsTheory.RanTuples.wholeObj.{u} n) (r := (0 : Fin 1))
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) _ 0

variable (X W n) in
/-- They keep the points. -/
theorem wholeIdentity_toPoints :
    wholeIdentity X W n ≫ colourPoints.toPoints X W n = wholePartPoints.point X W n :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst _ _) (pullback.lift_snd _ _ _))

/-- **The marked point with a label** is that of the entry of the tuple. -/
theorem markedPoint_eq_entry (i : Fin (n + 1)) : pointMark X W n i =
    wholeIdentity X W n ≫ (colourPoints.toTuples X W n ≫ LanglandsSpectral.entrySection X ⟨i⟩) ≫
      (powerIncidenceMap X n).left := by
  let c₁ := wholePartTuple X W n ≫ pullback.snd _ _
  let c₂ := wholeIdentity X W n ≫ colourPoints.toTuples X W n ≫ pullback.snd _ _
  have ht := congrArg (wholeIdentity X W n ≫ ·) (colourPoints.toTuples_powerSection X W n)
  rw [← Category.assoc _ _ (representationPoints X W).hom, wholeIdentity_toPoints] at ht
  refine LanglandsSpectral.incidence_hom_ext ?_ ?_
  · refine (pointMark_hom X W n i).trans (ht.symm.trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (wholeIdentity X W n ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Over.w (powerIncidenceMap X n)))))).symm
    exact (congrArg (wholeIdentity X W n ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ powerSection X n) (Tori.comp_entrySection_hom X _ _)))).symm
  · have hc : c₁ ≫ nerveMap (elementsPrecomp (wholePartOperation k n) (operationTupleFunctor X)) =
        c₂ ≫ nerveMap (LanglandsTheory.RanTuples.powerTupleFunctor X n) := by
      have e : powerSection X n ≫ pullback.snd _ _ =
          pullback.snd _ _ ≫ nerveMap (LanglandsTheory.RanTuples.powerTupleFunctor X n) :=
        pullback.lift_snd _ _ _
      refine ((Category.assoc _ _ _).trans (wholePartTuple_snd X W n)).trans ?_
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.snd _ _) ht.symm)).trans ?_
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (wholeIdentity X W n ≫ ·)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans (Category.assoc _ _ _).symm))
    have h₁ := comp_incidencePoints (f := pointMark X W n i) (g := c₁)
      (G := markedIncidenceFunctor X n i) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _).symm))
    have h₂ := comp_incidencePoints (f := wholeIdentity X W n ≫ (colourPoints.toTuples X W n ≫
      LanglandsSpectral.entrySection X ⟨i⟩) ≫ (powerIncidenceMap X n).left) (g := c₂)
      (G := NatTrans.mapElements (LanglandsSpectral.entryIncidence X ⟨i⟩) ⋙
        LanglandsTheory.RanTuples.powerIncidenceFunctor X n) (by
        have e₁ : LanglandsSpectral.entrySection X (⟨i⟩ : Labels.{u} n) ≫ pullback.snd _ _ =
            pullback.snd _ _ ≫ nerveMap (NatTrans.mapElements
              (LanglandsSpectral.entryIncidence X ⟨i⟩)) := pullback.lift_snd _ _ _
        have e₂ : (powerIncidenceMap X n).left ≫ pullback.snd _ _ =
            pullback.snd _ _ ≫ nerveMap (LanglandsTheory.RanTuples.powerIncidenceFunctor X n) :=
          pullback.lift_snd _ _ _
        refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        refine congrArg (wholeIdentity X W n ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) e₂).trans ((Category.assoc _ _ _).symm.trans ?_)))
        refine (congrArg (· ≫ nerveMap _) ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) e₁).trans (Category.assoc _ _ _).symm))).trans ?_
        exact Category.assoc _ _ _)
    rw [h₁, h₂]
    ext d z
    exact markedIncidence_chain i (ConcreteCategory.congr_hom (NatTrans.congr_app hc d) z)

/-- **The value at a marked point** is that at the entry of the tuple. -/
theorem markedValue_eq_entryValue (i : Fin (n + 1)) : markedValue X W n i =
    wholeIdentity X W n ≫ colourPoints.toSpread X W n ≫
      Prestack.Hom.points (Tori.entryValue X W ⟨i⟩) := by
  have h : colourPoints.toPoints X W n ≫ (representationPoints X W).hom =
      ((colourPoints.toTuples X W n ≫ LanglandsSpectral.entrySection X ⟨i⟩) ≫
        (powerIncidenceMap X n).left) ≫ (operationIncidence X).hom := by
    refine (colourPoints.toTuples_powerSection X W n).symm.trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w (powerIncidenceMap X n)))).symm)
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ powerSection X n) (Tori.comp_entrySection_hom X _ _))).symm
  have e := spreadRestriction_entryValue (colourPoints.toPoints X W n) (colourPoints.toTuples X W n)
    (colourPoints.toTuples_powerSection X W n).symm ⟨i⟩ h
  refine Eq.trans ?_ (congrArg (wholeIdentity X W n ≫ ·) e.symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)
  · exact (pullback.lift_fst _ _ _).trans ((wholeIdentity_toPoints X W n).symm.trans
      ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _).symm))
  · exact (pullback.lift_snd _ _ _).trans ((markedPoint_eq_entry i).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm.trans (Category.assoc _ _ _).symm))

variable (X W n) in
/-- The values at the entries of a tuple. -/
def spreadValues : spreadPrestack X W (Labels.{u} n) ⟶ prestackPower W (n + 1) :=
  ObjectProperty.homMk (LanglandsTheory.powerLift fun i => (Tori.entryValue X W ⟨i⟩).hom)

variable (X W n) in
/-- **The values at the marked points** are those at the entries of the tuple. -/
theorem markedEvaluation_eq : markedEvaluation X W n =
    wholeIdentity X W n ≫ colourPoints.toDgPoints X W n ≫
      Prestack.dgPointsMap (spreadValues X W n) := by
  let T := Over.mk (wholePartPoints.algebra X W n ≫ toAnimated k)
  have ha : wholeIdentity X W n ≫ colourPoints.toDGAlgebra X W n = wholePartPoints.algebra X W n :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.snd _ _) (pullback.lift_snd _ _ _))
  let s : T ⟶ (spreadPrestack X W (Labels.{u} n)).obj :=
    Over.homMk (wholeIdentity X W n ≫ colourPoints.toSpread X W n) (by
      refine (Category.assoc _ _ _).trans ((congrArg (wholeIdentity X W n ≫ ·)
        (colourPoints.toSpread_proj X W n)).trans ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ toAnimated k) ha))
  have h : LanglandsTheory.powerLift (fun i => (Over.homMk (markedValue X W n i)
      (markedValue_proj X W n i) : T ⟶ W.obj)) = s ≫ (spreadValues X W n).hom := by
    refine LanglandsTheory.powerEval_hom_ext fun i => ?_
    rw [LanglandsTheory.powerLift_powerEval, Category.assoc]
    refine Eq.trans ?_ (congrArg (s ≫ ·) (LanglandsTheory.powerLift_powerEval _ i)).symm
    exact Over.OverMorphism.ext ((markedValue_eq_entryValue i).trans (Category.assoc _ _ _).symm)
  refine dgPoints_hom_ext ?_ ?_
  · refine Eq.trans (b := (s ≫ (spreadValues X W n).hom).left) ?_ ?_
    · rw [← h]
      rfl
    · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine congrArg (wholeIdentity X W n ≫ ·) ?_
      have e : Prestack.dgPointsMap (spreadValues X W n) ≫ (Prestack.dgPoints _).ι ≫ fst _ _ =
          ((Prestack.dgPoints _).ι ≫ fst _ _) ≫ Prestack.Hom.points (spreadValues X W n) := by
        rw [Prestack.dgPointsMap, SSet.Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst,
          Category.assoc]
      refine Eq.trans ?_ (((congrArg (_ ≫ ·) e).symm.trans (Category.assoc _ _ _).symm))
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (colourPoints.toDgPoints_point X W n))).symm
  · refine Eq.trans (b := wholePartPoints.algebra X W n) rfl ?_
    rw [Category.assoc, Category.assoc, Prestack.dgPointsMap_algebra,
      colourPoints.toDgPoints_algebra, ha]

end SatakeTheory
