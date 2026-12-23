import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.SatakeTheory.Existence.Proofs.SheafTuples
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.DistinctPoints
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.CrystalBounds
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.IdleLocus
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.RestrictedTuples
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.TrivialCrystals
import Canon.Lemmas.SatakeTheory.Existence.Strata.Coaisles
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LabelledStrata
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusBounds
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Devissage

/-!
# Sheaves with a bound at the trivial chains

Pull the crystals of a sheaf over a tuple of colours back to the trivial chains, that is to the
tuples of points of its colours, and ask that they live in non-negative cohomological degrees there,
as seen at smooth charts.  This class of sheaves is determined by the strata and closed under small
coproducts.  It contains the sheaves whose crystals have the bound on all chains.

## Main definitions and results

* `SatakeTheory.trivialCoaisle`: the class.
* `SatakeTheory.isCoaisle_trivialCoaisle`: it is determined by the strata.
* `SatakeTheory.trivialCoaisle_of_isColimit`: coproducts.
* `SatakeTheory.trivialCoaisle_of_hasChartBound`: bounds on all chains.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement HopfAlgebra SSet
  LanglandsTheory LanglandsTheory.Hecke DerivedGeometry InfinityCat LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap dmodPullback)
open LanglandsTheory.CrystalPoint
open SatakeTheory.LocalHecke
open scoped Simplicial

namespace SatakeTheory

/-- The algebra under the point of an algebra that is a field is a field. -/
theorem isField_pt {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k}
    {w : CrystalPoint P} (hw : IsField w.alg) : IsField (P.p.obj w.pt) :=
  let _ := hw.toField
  (CommAlgCat.algEquivOfIso (eqToIso w.p_pt ≪≫
    resolvedReductionOfReduced (k := k) w.alg)).toMulEquiv.isField hw

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

/-- Crystals at the trivial chains, on homotopy categories. -/
@[reducible] def trivialCrystalHo (Y : FactorisationOperad.{u + 1}) (r : Fin Y.index.card) :
    StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y) ⥤
    StableHomotopy (Prestack.isStableCategory_qcoh
      (ofFunctor (colourTuples X (Y.colour r))).deRham) :=
  StableHomotopy.map _ _ (trivialCrystal hL hH Y r)

/-- **The sheaves with a bound at the trivial chains**: their crystals on the tuples of points of a
colour with `s` labels have, at smooth charts of dimension `d`, no homology above `s - d`. -/
def trivialCoaisle (Y : FactorisationOperad.{u + 1}) : ObjectProperty
    (StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y)) :=
  fun A => ∀ r, chartBounded (ofFunctor (colourTuples X (Y.colour r))) ((Y.colour r).size + 1 : ℤ)
    ((trivialCrystalHo hL hH Y r).obj A)

/-- Crystals at the trivial chains are exact in the sheaf. -/
theorem isExactFunctor_trivialCrystalHo (Y : FactorisationOperad.{u + 1}) (r : Fin Y.index.card) :
    IsExactFunctor (trivialCrystalHo hL hH Y r) :=
  StableHomotopy.isExactFunctor_map.{u, u + 1} (preservesSmallColimits_trivialCrystal hL hH Y r)

variable {hL hH} {Y W : FactorisationOperad.{u + 1}} {f : Y ⟶ W} {r : Fin Y.index.card}
  (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))

variable (hL hH) in
/-- The crystal of a restriction is the restriction of the crystal. -/
theorem nonempty_trivialCrystalHo_iso {s : Fin W.index.card} (hs : f.index r = some s)
    (hsu : ∀ s', s' = s) (hf : IsUnaryMap f)
    (A : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y)) :
    Nonempty ((trivialCrystalHo hL hH W s).obj ((sheafTransport hq f).obj A) ≅
      hoObj ((dmodPullback (ofFunctorMap (restrictTuples X (toInputIdentity hs)))).app _
        ((trivialCrystal hL hH Y r).app _ A.as.as))) := by
  have h := areNaturallyEquivalent_trivialCrystal hL hH (fun s' => (hsu s').symm)
    (fun i => ⟨fun h => (hf.existsUnique s).unique h hs, fun e => e ▸ hs⟩)
    (carries_chosenTransport hq f)
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_fibreQCat _ _ Y)
    (hD := Prestack.isStableCategory_qcoh _) h
  exact ⟨i.app A⟩

/-- A sheaf that restricts to zero on a locus has no homology at the trivial chains there. -/
theorem homologyVanishes_of_isZero_restrict {R C : Setoid (Y.colour r).Label}
    (hf : RestrictsTo f r R C)
    {A : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y)} (hA : IsZero ((sheafTransport hq f).obj A))
    (w : CrystalPoint (ofFunctor (colourTuples X (Y.colour r))))
    (h₁ : ∀ i j, R i j → w.pt.2.1 i = w.pt.2.1 j) (h₂ : ∀ i j, ¬ C i j →
      LiesOffGraphs (fun _ : PUnit.{1} => (w.pt.2.1 i).left) (𝟙 _) (w.pt.2.1 j).left) (n : ℤ) :
    ∀ i, ((Prestack.valueTuple _ ((trivialCrystal hL hH Y r).app _ A.as.as) (dgPoint w)).obj
      i).toDGModule.HomologyVanishes n := by
  obtain ⟨s, hs, hsu, -, -, -, hlift⟩ := hf.exists_tuple X
  obtain ⟨alg, ⟨B, x⟩, hB⟩ := w
  obtain ⟨y, rfl⟩ := hlift x h₁ h₂
  let w' : CrystalPoint (ofFunctor (colourTuples X (W.colour s))) := ⟨alg, ⟨B, y⟩, hB⟩
  obtain ⟨i⟩ := nonempty_trivialCrystalHo_iso hL hH hq hs hsu hf.toIsUnaryMap A
  have h₀ := ((isExactFunctor_trivialCrystalHo hL hH W s).isZero hA).of_iso i.symm
  have h := (Tori.isZero_iff_forall_homologyVanishes _).1 h₀ (dgPoint w') n
  have e := valueTuple_pullback_deRhamMap (ofFunctorMap (restrictTuples X (toInputIdentity hs)))
    ((trivialCrystal hL hH Y r).app _ A.as.as) w'
  exact e ▸ h

/-- Sheaves supported where two labels agree have no homology at the trivial chains over fields
where they differ. -/
theorem homologyVanishes_of_isSupportedOnDiagonal {i j : (Y.colour r).Label}
    {A : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y)}
    (hA : IsSupportedOnDiagonal (fun {Y Z} => sheafTransport hq (Y := Y) (Z := Z)) i j A)
    {w : CrystalPoint (ofFunctor (colourTuples X (Y.colour r)))} (hw : IsField w.alg)
    (hij : w.pt.2.1 i ≠ w.pt.2.1 j) (n : ℤ) :
    ∀ a, ((Prestack.valueTuple _ ((trivialCrystal hL hH Y r).app _ A.as.as) (dgPoint w)).obj
      a).toDGModule.HomologyVanishes n := by
  let R := (Y.colour r).cluster ⊓ Setoid.ker w.pt.2.1
  obtain ⟨U, g, hg⟩ := exists_restrictsTo Y r (le_refl R) inf_le_left
  refine homologyVanishes_of_isZero_restrict hq hg (hA hg fun h => hij h.2) w (fun _ _ h => h.2)
    (fun l l' h => ?_) n
  by_cases hl : (Y.colour r).cluster l l'
  · exact liesOffGraphs_of_ne (isField_pt hw) fun e => h ⟨hl, e⟩
  · exact w.pt.2.2 l l' hl

/-- Sheaves supported where two labels agree have the bound of their restriction. -/
theorem chartBounded_of_isSupportedOnDiagonal {i j : (Y.colour r).Label}
    (he : RestrictsTo f r (pairSetoid i j) (Y.colour r).cluster)
    {A : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y)}
    (hA : IsSupportedOnDiagonal (fun {Y Z} => sheafTransport hq (Y := Y) (Z := Z)) i j A)
    {s : Fin W.index.card} (hs : f.index r = some s) {n : ℤ}
    (h : chartBounded _ n ((trivialCrystalHo hL hH W s).obj ((sheafTransport hq f).obj A))) :
    chartBounded _ n ((trivialCrystalHo hL hH Y r).obj A) := by
  obtain ⟨s', hs', hsu, -, -, -, hlift⟩ := he.exists_tuple X
  obtain rfl := hsu s
  obtain ⟨e⟩ := nonempty_trivialCrystalHo_iso hL hH hq hs hsu he.toIsUnaryMap A
  have h' := h.of_iso e
  refine fun d z hz m hm => valueVanishes_of_lifts _ n (fun a hdom hft hfin => ?_) hz hm
  obtain ⟨B, x⟩ := a
  by_cases hx : x.1 i = x.1 j
  · obtain ⟨y, rfl⟩ := hlift x (by
      rintro _ _ (rfl | ⟨rfl | rfl, rfl | rfl⟩)
      exacts [rfl, rfl, hx, hx.symm, rfl]) x.2
    let Φ := ofFunctorMap (restrictTuples X (toInputIdentity hs))
    exact .inr ⟨_, Φ, ⟨B, y⟩, 𝟙 _, hdom, hft, hasFiniteRationalFibres_of_obj Φ (a := ⟨B, y⟩) hfin,
      rfl, Function.injective_id, h'⟩
  · refine .inl fun w φ hw hφ => homologyVanishes_of_isSupportedOnDiagonal hq hA hw fun h => ?_
    have : IsDomain B := hdom
    have := (isField_pt hw).isDomain
    exact hx (testPoint_eq_of_injective inferInstance inferInstance hφ
      (((congrFun (congrArg Subtype.val φ.2) i).trans h).trans
        (congrFun (congrArg Subtype.val φ.2) j).symm))

/-- Sheaves without values where labels agree have the bound of their restriction to the tuples of
disjoint points. -/
theorem chartBounded_of_isSeparate (ho : RestrictsTo f r ⊥ ⊥)
    {A : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y)}
    (hA : ∀ {V : FactorisationOperad.{u + 1}} {g : Y ⟶ V} {i j : (Y.colour r).Label},
      (Y.colour r).cluster i j → i ≠ j → RestrictsTo g r (pairSetoid i j) (Y.colour r).cluster →
        IsZero ((sheafTransport hq g).obj A))
    {s : Fin W.index.card} (hs : f.index r = some s) {n : ℤ}
    (h : chartBounded _ n ((trivialCrystalHo hL hH W s).obj ((sheafTransport hq f).obj A))) :
    chartBounded _ n ((trivialCrystalHo hL hH Y r).obj A) := by
  obtain ⟨s', hs', hsu, -, -, -, hlift⟩ := ho.exists_tuple X
  obtain rfl := hsu s
  obtain ⟨e⟩ := nonempty_trivialCrystalHo_iso hL hH hq hs hsu ho.toIsUnaryMap A
  have h' := h.of_iso e
  refine fun d z hz m hm => valueVanishes_of_lifts _ n (fun a hdom hft hfin => ?_) hz hm
  obtain ⟨B, x⟩ := a
  by_cases hx : ∃ i j, (Y.colour r).cluster i j ∧ i ≠ j ∧ x.1 i = x.1 j
  · obtain ⟨i, j, hij, hne, hx⟩ := hx
    refine .inl fun w φ hw hφ m => ?_
    obtain ⟨V, g, hg⟩ := exists_restrictsTo Y r (pairSetoid_le.2 hij) le_rfl
    have hw : w.pt.2.1 i = w.pt.2.1 j := (congrFun (congrArg Subtype.val φ.2) i).symm.trans
      ((congrArg (testHom φ.1 ≫ ·) hx).trans (congrFun (congrArg Subtype.val φ.2) j))
    refine homologyVanishes_of_isZero_restrict hq hg (hA hij hne hg) w ?_ w.pt.2.2 m
    rintro _ _ (rfl | ⟨rfl | rfl, rfl | rfl⟩)
    exacts [rfl, rfl, hw, hw.symm, rfl]
  · push Not at hx
    have : IsDomain B := hdom
    have key (p : (Y.colour r).Label × (Y.colour r).Label) : ∃ a : B, a ≠ 0 ∧ (p.1 ≠ p.2 →
        ∀ (C : CommAlgCat.{u} k) (φ : B ⟶ C), _root_.IsReduced C → IsUnit (φ.hom a) →
          LiesOffGraphs (fun _ : PUnit.{1} => (testHom φ ≫ x.1 p.1).left) (𝟙 _)
            (testHom φ ≫ x.1 p.2).left) := by
      by_cases hp : p.1 ≠ p.2 ∧ (Y.colour r).cluster p.1 p.2
      · obtain ⟨a, ha, h⟩ := exists_liesOffGraphs_of_ne (hx _ _ hp.2 hp.1)
        exact ⟨a, ha, fun _ => h⟩
      · exact ⟨1, one_ne_zero, fun hne C φ _ _ =>
          ((colourTuples X (Y.colour r)).map φ x).2 _ _ fun h => hp ⟨hne, h⟩⟩
    choose a ha hdis using key
    let b : B := ∏ p, a p
    have hb : b ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => ha p
    have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hb
    have : IsDomain (Localization.Away b) := IsLocalization.isDomain_localization hle
    let C : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away b)
    let φ : B ⟶ C := CommAlgCat.ofHom (IsScalarTower.toAlgHom k B (Localization.Away b))
    obtain ⟨y, hy⟩ := hlift ((colourTuples X (Y.colour r)).map φ x) (fun _ _ h => congrArg _ h)
      fun i j hij => hdis (i, j) hij C φ inferInstance (isUnit_of_dvd_unit
        (map_dvd _ (Finset.dvd_prod_of_mem a (Finset.mem_univ (i, j))))
          (IsLocalization.Away.algebraMap_isUnit b))
    let Φ := ofFunctorMap (restrictTuples X (toInputIdentity hs))
    let c : (ofFunctor (colourTuples X (W.colour s))).obj := ⟨C, y⟩
    let c₀ : (ofFunctor (colourTuples X (Y.colour r))).obj := ⟨B, x⟩
    let m : c₀ ⟶ Φ.obj c := CategoryOfElements.homMk _ _ φ hy.symm
    have : Algebra.FiniteType B (Localization.Away b) := inferInstance
    have hm : φ.hom.toRingHom.FiniteType := RingHom.finiteType_algebraMap.2 this
    let q : PrimeSpectrum C := ⟨⊥, Ideal.isPrime_bot⟩
    have hq : (PrimeSpectrum.comap φ.hom.toRingHom q).asIdeal = ⊥ :=
      Ideal.comap_bot_of_injective _ (IsLocalization.injective (Localization.Away b) hle)
    obtain ⟨a', m', h₁, h₂, h₃, h₄, h₅⟩ :=
      exists_quasiFinite_lift Φ hdom hft hfin (b := c) (a := c₀) m hm (q := q) hq
    exact .inr ⟨_, Φ, a', m', h₁, h₂, h₃, h₄, h₅, h'⟩

/-- **The sheaves with a bound at the trivial chains** are determined by the strata. -/
theorem isCoaisle_trivialCoaisle : IsCoaisle (fun {Y Z} => sheafTransport hq (Y := Y) (Z := Z))
    (trivialCoaisle hL hH) where
  of_isZero hA r := .of_isZero ((isExactFunctor_trivialCrystalHo hL hH _ r).isZero hA)
  of_triangle hT hA hD r := by
    obtain ⟨δ, h⟩ := isExactFunctor_trivialCrystalHo hL hH _ r _ hT
    exact .of_triangle h (hA r) (hD r)
  shift {Y A} hA r := by
    obtain ⟨i⟩ := (isExactFunctor_trivialCrystalHo hL hH Y r).nonempty_negShiftIso A
    exact .of_iso i.symm (((chartBounded.shift_iff (-1)).2 (hA r)).mono (by lia))
  of_diagonal {Y W a} ha {i j} _ hne {e} he {G} hG h r := by
    obtain rfl := ha r
    obtain ⟨s, hs, hsu, -, hlt, -⟩ := he.exists_tuple X
    obtain ⟨i'⟩ := (isExactFunctor_trivialCrystalHo hL hH Y r).nonempty_shiftIso G
    have h' := chartBounded_of_isSupportedOnDiagonal hq he hG hs (h s)
    have := hlt i j (.inr ⟨.inl rfl, .inr rfl⟩) hne
    exact .of_iso i'.symm (((chartBounded.shift_iff 1).2 h').mono (by lia))
  of_open {Y W a} ha {o} ho {G} hG h r := by
    obtain rfl := ha r
    obtain ⟨s, hs, hsu, hle, -⟩ := ho.exists_tuple X
    exact (chartBounded_of_isSeparate hq ho hG hs (h s)).mono (by lia)

omit hq in
/-- Small coproducts have the bound. -/
theorem trivialCoaisle_of_isColimit {J : Type u} {B : Discrete J ⥤ StableHomotopy
    (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y)} {c : Cocone B} (hc : IsColimit c)
    (h : ∀ j, trivialCoaisle hL hH Y (B.obj j)) : trivialCoaisle hL hH Y c.pt := fun r => by
  have := quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y)
  have := (Prestack.isStableCategory_qcoh
    (ofFunctor (colourTuples X (Y.colour r))).deRham).quasicategory
  have : PreservesColimitsOfShape (Discrete J) (trivialCrystalHo hL hH Y r) :=
    DiscreteDiagram.preservesCoproducts.{u, u + 1} _
      (isCocomplete_fibre_sheafFamily (leftFibrations_localPoints hL) _) (fun _ hS =>
        (preservesSmallColimits_iff _).1 (preservesSmallColimits_trivialCrystal hL hH Y r) _
          fun _ => hS) J
  exact .of_isColimit _ hc fun j => h j r

omit hq in
/-- **Sheaves with a bound at smooth charts of the chains** have it at the trivial chains. -/
theorem trivialCoaisle_of_hasChartBound {A : StableHomotopy
    (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y)} (h : ∀ r, HasChartBound
        (localFibre hL (colourIdentity Y r)) ((Y.colour r).size + 1 : ℤ)
          ((colourCrystal hL hH Y r).app _ A.as.as)) : trivialCoaisle hL hH Y A := fun r =>
  (h r).pullback (trivialFibre hL hH (colourIdentity Y r)) fun _ _ _ ⟨i⟩ =>
    ⟨(chainTuples hL (colourIdentity Y r)).mapIso i⟩

end SatakeTheory

end
