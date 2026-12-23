import Canon.Lemmas.LanglandsSatake.Exact.InvariantChart
import Canon.Lemmas.LanglandsSatake.Exact.RelativeDimension
import Canon.Lemmas.SatakeTheory.CasselmanShalika.CostalkFactor
import Canon.Lemmas.SatakeTheory.CasselmanShalika.LoopPairs
import Canon.Lemmas.SatakeTheory.PinningPart2.FibreInstance.ClosedProduct

/-!
# Twisted products along pairs of lattices of loops

Over a chart of the pairs of lattices a twisted product is an external product.  So it restricts to
a family of pairs of lattices like the external product of its factors: if the first factor is
constant along the first lattices, it is the second factor, moved by the jets; and at a fixed first
lattice lower bounds for the two factors add up.

## Main results

* `SatakeTheory.PairChart.nonempty_holPull_twistedProduct_iso`: families of first lattices.
* `SatakeTheory.PairChart.isGE_obj_twistedProduct`: a fixed first lattice.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison DerivedCategory LanglandsSatake LanglandsStatement Opposite
open HopfAlgebra (BorelTorus IsReductive)
open SatakeTheory.OneLabel

namespace SatakeTheory

attribute [local instance] smooth_prod smooth_prodVariety quasiCompact_prodVariety
  MatrixRealisation.smooth_latticeAmbient

section Invariant

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k)

/-- An invariant module has one extraordinary inverse image along the two maps, if these are smooth
of one relative dimension. -/
theorem nonempty_holPull_iso_of_isInvariantAlong {Z X : SmoothVariety k} (a p : Z ⟶ X) (m : ℕ)
    [SmoothOfRelativeDimension m (toSchemeHom a)] [SmoothOfRelativeDimension m (toSchemeHom p)]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : IsHolonomicDModule M)
    (h : IsInvariantAlong a.hom p.hom M) :
    Nonempty ((P.holPull a).obj (moduleComplex X hM) ≅ (P.holPull p).obj (moduleComplex X hM)) := by
  have := X.property.1
  have := Z.property.1
  obtain ⟨e⟩ := nonempty_transferPullback_iso_of_isInvariantAlong a.hom p.hom hM.1.1 h
  obtain ⟨x⟩ := nonempty_shriekPullback_single_shift_iso a m M
  obtain ⟨y⟩ := nonempty_shriekPullback_single_shift_iso p m M
  exact ⟨(holonomicComplexes _).ι.preimageIso (x ≪≫
    (shiftFunctor _ (m : ℤ)).mapIso ((singleFunctor _ 0).mapIso e) ≪≫ y.symm)⟩

end Invariant

section Chart

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [IsDomain H] [Algebra.Smooth k H]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {Q : HolonomicPreservation.{w} k} (I : HolonomicInputs Q) {ρ : MatrixRealisation k H}
  {a N : ℕ} {c : PairChart ρ a N} (hc : c.IsProductChart)
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
  (hA : IsHolonomicDModule A)
  (hA₀ : IsZeroOn A ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
    isClosed_closure.isOpen_compl⟩)
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
  (hB : IsHolonomicDModule B)
  (hinv : IsInvariantAlong (ρ.ambientAction a) (ρ.ambientProjection a (JetAlgebra k H (2 * a))) B)
  (hE : IsHolonomicDModule (((twistedProduct ρ a (a + N)).obj A).obj B))

/-- The base of a chart as a variety. -/
abbrev PairChart.baseVariety (c : PairChart ρ a N) : SmoothVariety k := ⟨c.base, c.property⟩

include I hc hA hA₀ hinv in
/-- Over a chart the twisted product restricts like the external product of its factors. -/
theorem PairChart.exists_externalProduct {T : SmoothVariety k} (l : T ⟶ c.baseVariety)
    (v : T.obj ⟶ familySource ρ (JetAlgebra k H (2 * a)) a)
    {x : T ⟶ ambientPair ρ (a + N) (a + N)}
    (hx : x.hom = prod.lift l.hom ((v ≫ ρ.ambientAction a) ≫ c.fibre) ≫ c.pairs)
    {y : T ⟶ ambientVariety ρ a}
    (hy : v ≫ ρ.ambientProjection a (JetAlgebra k H (2 * a)) = y.hom) :
    ∃ (hA' : IsHolonomicDModule ((restrictDModules c.lattice).obj A))
      (hγ : IsHolonomicDModule ((pushforwardDModule c.fibre).obj B))
      (hbox : IsHolonomicDModule (((externalProduct c.base (ρ.latticeAmbient (a + N) k)).obj
        ((restrictDModules c.lattice).obj A)).obj ((pushforwardDModule c.fibre).obj B)))
      (z : T ⟶ prodVariety c.baseVariety (ambientVariety ρ (a + N))),
      z ≫ prodVarietyFst _ _ = l ∧
      Nonempty ((Q.holPull (ObjectProperty.homMk c.lattice : c.baseVariety ⟶
        ambientVariety ρ (a + N))).obj (moduleComplex _ hA) ≅ moduleComplex c.baseVariety hA') ∧
      Nonempty ((Q.holPull x).obj (moduleComplex (ambientPair ρ (a + N) (a + N)) hE) ≅
        (Q.holPull z).obj (moduleComplex (prodVariety _ (ambientVariety ρ (a + N))) hbox)) ∧
      Nonempty ((Q.holPull (z ≫ prodVarietySnd _ _)).obj
        (moduleComplex (ambientVariety ρ (a + N)) hγ) ≅
          (Q.holPull y).obj (moduleComplex (ambientVariety ρ a) hB)) := by
  have := JetAlgebra.smooth k H (2 * a)
  let C := c.baseVariety
  let Y := ambientVariety ρ (a + N)
  let J : SmoothVariety k := ⟨_, smoothSeparated_familySource ρ (JetAlgebra k H (2 * a)) a⟩
  let γ : ambientVariety ρ a ⟶ Y := ObjectProperty.homMk c.fibre
  have : IsClosedImmersion (toSchemeHom γ) := c.isClosedImmersion_fibre
  let j : prodVariety C Y ⟶ ambientPair ρ (a + N) (a + N) := ObjectProperty.homMk c.pairs
  have : IsOpenImmersion j.hom.left := c.isOpenImmersion_pairs
  let i : C ⟶ Y := ObjectProperty.homMk c.lattice
  have : IsOpenImmersion i.hom.left := c.isOpenImmersion_lattice
  let v' : T ⟶ J := ObjectProperty.homMk v
  let act : J ⟶ ambientVariety ρ a := ObjectProperty.homMk (ρ.ambientAction a)
  let proj : J ⟶ ambientVariety ρ a :=
    ObjectProperty.homMk (ρ.ambientProjection a (JetAlgebra k H (2 * a)))
  have hγ : IsHolonomicDModule ((pushforwardDModule c.fibre).obj B) :=
    isHolonomicDModule_pushforward γ hB
  have hA' : IsHolonomicDModule ((restrictDModules c.lattice).obj A) :=
    isHolonomicDModule_restrictDModules_hom i hA
  have hbox := isHolonomicDModule_externalProduct (prodVariety C Y).property.1 hA' hγ
  let z : T ⟶ prodVariety C Y :=
    ObjectProperty.homMk (prod.lift l.hom ((v ≫ ρ.ambientAction a) ≫ c.fibre))
  have hz₂ : z ≫ prodVarietySnd C Y = (v' ≫ act) ≫ γ :=
    ObjectProperty.hom_ext _ (prod.lift_snd _ _)
  refine ⟨hA', hγ, hbox, z, ObjectProperty.hom_ext _ (prod.lift_fst _ _), ?_, ?_, ?_⟩
  · obtain ⟨f⟩ := nonempty_holPull_single_iso (P := Q) i hA
    exact ⟨(holonomicComplexes _).ι.preimageIso f⟩
  · obtain ⟨E⟩ := hc A B hA hA₀ hB hinv
    obtain ⟨e⟩ := nonempty_holPull_single_iso (P := Q) j hE
    let e' : (Q.holPull j).obj (moduleComplex _ hE) ≅ moduleComplex (prodVariety C Y) hbox :=
      (holonomicComplexes _).ι.preimageIso (e ≪≫ (singleFunctor _ 0).mapIso E)
    obtain ⟨g⟩ := Q.nonempty_holPullComp z j
    rw [show z ≫ j = x from ObjectProperty.hom_ext _ hx.symm] at g
    exact ⟨(g.app _).symm ≪≫ (Q.holPull z).mapIso e'⟩
  · obtain ⟨adj, hadj⟩ := I.closedAdj γ c.isClosedImmersion_fibre
    obtain ⟨p⟩ := nonempty_directImage_singleObj_iso γ.hom B
    let p' : (Q.holPush γ).obj (moduleComplex _ hB) ≅ moduleComplex Y hγ :=
      (holonomicComplexes _).ι.preimageIso p
    obtain ⟨m, hm₁, hm₂⟩ := exists_smoothOfRelativeDimension_ambientAction (H := H) ρ a
    have : SmoothOfRelativeDimension m (toSchemeHom act) := hm₁
    have : SmoothOfRelativeDimension m (toSchemeHom proj) := hm₂
    obtain ⟨q⟩ := nonempty_holPull_iso_of_isInvariantAlong Q act proj m hB hinv
    obtain ⟨g₁⟩ := Q.nonempty_holPullComp (v' ≫ act) γ
    obtain ⟨g₂⟩ := Q.nonempty_holPullComp v' act
    obtain ⟨g₃⟩ := Q.nonempty_holPullComp v' proj
    rw [show v' ≫ proj = y from ObjectProperty.hom_ext _ hy] at g₃
    rw [hz₂]
    exact ⟨(g₁.app _).symm ≪≫ (Q.holPull (v' ≫ act)).mapIso ((Q.holPull γ).mapIso p'.symm ≪≫
      (asIso (adj.unit.app (moduleComplex _ hB))).symm) ≪≫ (g₂.app _).symm ≪≫
      (Q.holPull v').mapIso q ≪≫ g₃.app _⟩

include I hc hA₀ hinv in
/-- **Twisted products along pairs of lattices over a chart.** If the first factor is constant along
the first lattices, the twisted product is the second factor, moved by the jets. -/
theorem PairChart.nonempty_holPull_twistedProduct_iso {T : SmoothVariety k} (l : T ⟶ c.baseVariety)
    (v : T.obj ⟶ familySource ρ (JetAlgebra k H (2 * a)) a)
    {x : T ⟶ ambientPair ρ (a + N) (a + N)}
    (hx : x.hom = prod.lift l.hom ((v ≫ ρ.ambientAction a) ≫ c.fibre) ≫ c.pairs)
    {y : T ⟶ ambientVariety ρ a} (hy : v ≫ ρ.ambientProjection a (JetAlgebra k H (2 * a)) = y.hom)
    {r : ℤ} {d : ℕ} [SmoothOfRelativeDimension d (toSchemeHom (toPoint T))]
    (e : ((Q.holPull (l ≫ ObjectProperty.homMk c.lattice : T ⟶ ambientVariety ρ (a + N))).obj
      (moduleComplex (ambientVariety ρ (a + N)) hA)).obj ≅
        (singleFunctor _ r).obj (structureModule T.obj)) :
    Nonempty ((Q.holPull x).obj (moduleComplex (ambientPair ρ (a + N) (a + N)) hE) ≅
      ((Q.holPull y).obj (moduleComplex (ambientVariety ρ a) hB))⟦-(r + d)⟧) := by
  obtain ⟨hA', hγ, hbox, z, hz, ⟨f₁⟩, ⟨f₂⟩, ⟨f₃⟩⟩ :=
    PairChart.exists_externalProduct I hc hA hA₀ hB hinv hE l v hx hy
  obtain ⟨g⟩ := Q.nonempty_holPullComp l
    (ObjectProperty.homMk c.lattice : c.baseVariety ⟶ ambientVariety ρ (a + N))
  obtain ⟨e₂⟩ := nonempty_holPull_externalProduct_iso Q z hγ hbox (r := r) (d := d) (by
    rw [hz]
    exact (holonomicComplexes _).ι.mapIso ((Q.holPull l).mapIso f₁.symm ≪≫
      g.app (moduleComplex (ambientVariety ρ (a + N)) hA)) ≪≫ e)
  exact ⟨f₂ ≪≫ e₂ ≪≫ (shiftFunctor _ _).mapIso f₃⟩

include I hc hA₀ hinv in
/-- **Twisted products at a fixed first lattice over a chart.** Lower bounds for the costalk of the
first factor and for the image of the second factor add up. -/
theorem PairChart.isGE_obj_twistedProduct {T Z : SmoothVariety k} (p : point ⟶ c.baseVariety)
    (v : T.obj ⟶ familySource ρ (JetAlgebra k H (2 * a)) a)
    {x : T ⟶ ambientPair ρ (a + N) (a + N)}
    (hx : x.hom = prod.lift (toPoint T ≫ p).hom ((v ≫ ρ.ambientAction a) ≫ c.fibre) ≫ c.pairs)
    {y : T ⟶ ambientVariety ρ a} (hy : v ≫ ρ.ambientProjection a (JetAlgebra k H (2 * a)) = y.hom)
    {m β : ℤ} (hm : ((Q.holPull (p ≫ ObjectProperty.homMk c.lattice : point ⟶
      ambientVariety ρ (a + N))).obj (moduleComplex (ambientVariety ρ (a + N)) hA)).obj.IsGE m)
    (Φ : Hol.{w} T ⥤ Hol.{w} Z) [Φ.CommShift ℤ] [Φ.IsTriangulated]
    (hΦ : (Φ.obj ((Q.holPull y).obj (moduleComplex (ambientVariety ρ a) hB))).obj.IsGE β) :
    (Φ.obj ((Q.holPull x).obj
      (moduleComplex (ambientPair ρ (a + N) (a + N)) hE))).obj.IsGE (m + β) := by
  obtain ⟨hA', hγ, hbox, z, hz, ⟨f₁⟩, ⟨f₂⟩, ⟨f₃⟩⟩ :=
    PairChart.exists_externalProduct I hc hA hA₀ hB hinv hE (toPoint T ≫ p) v hx hy
  obtain ⟨g⟩ := Q.nonempty_holPullComp p
    (ObjectProperty.homMk c.lattice : c.baseVariety ⟶ ambientVariety ρ (a + N))
  exact isGE_of_hol_iso (Φ.mapIso f₂.symm) (isGE_obj_externalProduct_of_costalk Q z p hz hA' hγ hbox
    (isGE_of_hol_iso ((g.app _).symm ≪≫ (Q.holPull p).mapIso f₁) hm) Φ
    (isGE_of_hol_iso (Φ.mapIso f₃.symm) hΦ))

end Chart

end SatakeTheory

end
