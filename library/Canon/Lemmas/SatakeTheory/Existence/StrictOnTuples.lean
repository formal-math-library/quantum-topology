import Canon.LanglandsStatement.SatakeFunctor.SatakeMap
import Canon.Lemmas.FurtherTheory.SetCentres.ActionTransport
import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.LocallyCoCartesianSections
import Canon.Lemmas.InfinityCat.MappingFibrationEmpty
import Canon.Lemmas.LanglandsTheory.TuplePullback

/-!
# Maps that keep the crystals on tuples up to equivalence

A Satake functor is the identity on the crystals on tuples, as an equation of maps of families.  A
map for which this holds up to natural equivalence over the operators is naturally equivalent to
one for which it holds on the nose: over colours of base kind there is no formal neighbourhood, so
the crystals on tuples are a part of the categories of representations, and natural equivalences
extend from a part.

See more: Lurie, *Higher topos theory*, Corollary 2.4.6.5.

## Main results

* `SatakeTheory.mono_representationPullback`: the crystals on tuples are a part of the categories of
  representations.
* `SatakeTheory.preservesValuesAndColimits_of_areNaturallyEquivalentOver`: naturally equivalent maps
  preserve values and colimits together.
* `SatakeTheory.exists_isIdentityOnTuples`: the map that keeps the crystals on tuples.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory

/-- The map of points over parts of a map of spaces has a section when the points lift. -/
theorem exists_section_map {O : Type u} [Category.{0} O] {π : O ⥤ FinPtd.{u}} {n : ℕ}
    {W W' : SSet.{u}} {ω : W ⟶ nerve (Operation π)} {ω' : W' ⟶ nerve (Operation π)} (g : W' ⟶ W)
    (hω : g ≫ ω = ω') {σ : ComposableArrows O n} (r : partPoints ω σ ⟶ W')
    (hr : r ≫ g = pullback.snd _ _) : ∃ s, s ≫ partPoints.map g hω σ = 𝟙 _ := by
  refine ⟨pullback.lift (pullback.fst _ _) r
    (by rw [← hω, reassoc_of% hr]; exact pullback.condition), pullback.hom_ext ?_ ?_⟩
  · rw [partPoints.map, Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
  · rw [partPoints.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hr,
      Category.id_comp]

section Part

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- No part of an operation with output of base kind has an incidence. -/
theorem not_incidence_of_base (e : (operationTuples X).left _⦋1⦌)
    (z : (operationIncidence X).left _⦋0⦌)
    (h₀ : (FactorisationOperation.colour (((operationTuples.toOperation X).app _
      (vertexOf e (0 : Fin 2)) :
        ComposableArrows FactorisationOperation.{u + 1} 0).obj 0)).isHecke = false)
    (h₁ : vertexOf e (1 : Fin 2) = (operationIncidence X).hom.app _ z) :
    False := by
  let o := operationTuples.toOperation X
  let c : ComposableArrows FactorisationOperation.{u + 1} 1 := o.app _ e
  have hv : ∀ i : Fin 2, c.obj i = ((o.app _ (vertexOf e i) :
      ComposableArrows FactorisationOperation.{u + 1} 0).obj 0) := fun i =>
    (congrArg (fun q : ComposableArrows FactorisationOperation.{u + 1} 0 => q.obj 0)
      (NatTrans.naturality_apply o (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e)).symm
  let w : ComposableArrows (operationIncidenceProperty X).FullSubcategory 0 :=
    (pullback.snd _ _ : (operationIncidence X).left ⟶ _).app _ z
  have e₁ : (operationIncidence X).hom ≫ (operationTuples X).hom = pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  have c₁ : c.obj 1 = (w.obj 0).obj.1.1 :=
    ((hv 1).trans (congrArg (fun s => (o.app _ s : ComposableArrows _ 0).obj 0) h₁)).trans
      ((congrArg (fun q => (Prod.fst (q : (nerve FactorisationOperation.{u + 1} ⊗
        animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) : ComposableArrows _ 0).obj 0)
          (ConcreteCategory.congr_hom (NatTrans.congr_app e₁ _) z)).trans
        (congrArg (fun r : ComposableArrows (OperationWithAlgebra k) 0 => (r.obj 0).1)
          (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
            (f := reducedChains (k := k)) (g := nerveMap ((operationIncidenceProperty X).ι ⋙
              CategoryOfElements.π (operationPairFunctor X)))) _) z)))
  have f₀ : c.obj 0 ⟶ c.obj 1 := c.hom
  rw [c₁] at f₀
  have hh := f₀.post.hecke_of_meets f₀.map_root (w.obj 0).property.1
  exact Bool.false_ne_true (((congrArg (fun ρ => (FactorisationOperation.colour ρ).isHecke)
    (hv 0)).trans h₀).symm.trans hh)

variable {n : ℕ} {σ : ComposableArrows FactorisationOperad.{u + 1} n}

/-- The tuple of a dg point over a part. -/
abbrev partTuple [CharZero k] (σ : ComposableArrows FactorisationOperad.{u + 1} n) :
    partPoints (pullback.fst (operationTuples.toAlgebras X) (toAnimated k) ≫
      operationTuples.toOperation X) σ ⟶ (operationTuples X).left :=
  pullback.snd _ _ ≫ pullback.fst _ _

/-- The parts of a tuple of colours of base kind see no incidence. -/
theorem not_incidence_part [CharZero k] (hσ : ∀ i a, ((σ.obj i).colour a).isHecke = false)
    (e : (operationTuples X).left _⦋1⦌) (t) (z : (operationIncidence X).left _⦋0⦌)
    (h₀ : vertexOf e (0 : Fin 2) = (partTuple X σ).app _ t)
    (h₁ : vertexOf e (1 : Fin 2) = (operationIncidence X).hom.app _ z) : False := by
  refine not_incidence_of_base X e z ?_ h₁
  rw [h₀]
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := nerveMap (SubOperation.toOperation σ))
    (g := pullback.fst (operationTuples.toAlgebras X) (toAnimated k) ≫
      operationTuples.toOperation X)) (op ⦋0⦌)) t
  refine (congrArg (fun c : ComposableArrows FactorisationOperation.{u + 1} 0 =>
    (FactorisationOperation.colour (c.obj 0)).isHecke) h).symm.trans ?_
  exact hσ _ _

variable [CharZero k] (W : Prestack k)

/-- The points over the parts of a tuple of colours of base kind, with the only map from the
empty neighbourhood. -/
def emptyNeighbourhood (hσ : ∀ i a, ((σ.obj i).colour a).isHecke = false) :
    Over.mk (partTuple X σ) ⟶ representationPoints X W :=
  mappingFibration.ofNoSupport (partTuple X σ) (not_incidence_part X hσ) _

/-- Over colours of base kind the tuple of a point has a section. -/
theorem exists_section_partPoints_map (hσ : ∀ i a, ((σ.obj i).colour a).isHecke = false)
    (hω : dgPointsOverMap (representationPoints X W).hom rfl ≫
        pullback.fst (operationTuples.toAlgebras X) (toAnimated k) ≫
          operationTuples.toOperation X =
      pullback.fst (representationPoints.toAlgebras X W) (toAnimated k) ≫
        representationPoints.toOperation X W) :
    ∃ r, r ≫ partPoints.map (dgPointsOverMap (representationPoints X W).hom rfl) hω σ = 𝟙 _ := by
  let E := emptyNeighbourhood X W hσ
  have hE : E.left ≫ (representationPoints X W).hom = partTuple X σ := Over.w E
  have h₁ : E.left ≫ representationPoints.toAlgebras X W =
      (pullback.snd _ _ ≫ pullback.snd _ _) ≫ toAnimated k :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ operationTuples.toAlgebras X) hE).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans
        (Category.assoc _ _ _).symm)))
  refine exists_section_map _ hω (pullback.lift _ _ h₁) (pullback.hom_ext ?_ ?_)
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst_assoc _ _ _ _).trans hE))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (pullback.lift_snd _ _ _))

omit [CharZero k] in
/-- The colours of a simplex of sheaves on tuples are of base kind. -/
theorem colour_isHecke_eq_false_of_simplex {Δ : SimplexCategoryᵒᵖ}
    (x : (tupleSheaves X : SSet.{u + 1}).obj Δ) (i : Fin (Δ.unop.len + 1)) (a) :
    ((x.1.1.obj i).colour a).isHecke = false :=
  x.2 (SimplexCategory.const ⦋0⦌ Δ.unop i) a

/-- **The crystals on tuples are a part of the categories of representations.** -/
instance mono_representationPullback : Mono (representationPullback X W) := by
  rw [NatTrans.mono_iff_mono_app]
  refine fun Δ => (mono_iff_injective _).2 fun x y h => Subtype.ext ?_
  have hσ := colour_isHecke_eq_false_of_simplex X x
  obtain ⟨⟨σ, s, hs⟩, hx⟩ := x
  obtain ⟨⟨σ', s', hs'⟩, hy⟩ := y
  obtain rfl : σ = σ' := congrArg Sigma.fst h
  obtain ⟨r, hr⟩ := exists_section_partPoints_map X W hσ
    ((pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _))
  have h' := congrArg (r ≫ Subtype.val ·) (eq_of_heq (Sigma.mk.inj h).2)
  refine congrArg (Sigma.mk σ) (Subtype.ext ?_)
  refine (Category.id_comp s).symm.trans (Eq.trans ?_ (Category.id_comp s'))
  rw [← hr]
  exact (Category.assoc _ _ _).trans (h'.trans (Category.assoc _ _ _).symm)

end Part

/-- **Naturally equivalent maps preserve values and colimits together**, into a coCartesian
fibration. -/
theorem preservesValuesAndColimits_of_areNaturallyEquivalentOver {A B S : SSet.{u + 1}} {p : A ⟶ S}
    {q : B ⟶ S} (hq : IsCoCartesianFibration q) {Φ Ψ : A ⟶ B}
    (h : AreNaturallyEquivalentOver q Φ Ψ) (hΦ : PreservesValuesAndColimits p q Φ) :
    PreservesValuesAndColimits p q Ψ := by
  obtain ⟨hΦq, hval, hcol⟩ := hΦ
  have hΨq : Ψ ≫ q = p := (CatTransfer.comp_eq_of_areNaturallyEquivalentOver h).trans hΦq
  refine ⟨hΨq, fun e he => ?_, fun s => ?_⟩
  · rw [← isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq, ← h.isCoCartesianEdge_app_iff hq,
      isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq]
    exact hval e he
  · have := hq.1
    have := quasicategory_fibre q s
    exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
      (h.fibreMap (hF := hΦq) (hG := hΨq) s)).1 (hcol s)

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {BG : Prestack k}

/-- **A map that keeps the crystals on tuples up to natural equivalence is naturally equivalent to
one that keeps them.** -/
theorem exists_isIdentityOnTuples
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {t : (tupleSheaves X : SSet.{u + 1}) ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (ht : t ≫ (automorphicFamily k H X).ι = automorphicPullback H X)
    (h : AreNaturallyEquivalentOver (automorphicFamily.proj k H X)
      (representationPullback X BG ≫ S) t) :
    ∃ S' : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}),
      IsIdentityOnTuples S' ∧ AreNaturallyEquivalentOver (automorphicFamily.proj k H X) S S' := by
  obtain ⟨S', hS', hSS'⟩ :=
    FurtherTheory.SetCentres.exists_extension_of_areNaturallyEquivalentOver
      (representationPullback X BG) S h
  exact ⟨S', by rw [IsIdentityOnTuples, ← Category.assoc, hS', ht], hSS'⟩

end SatakeTheory

end
