import Canon.Lemmas.MainEquivalence.DegreeParts.TrivialActions
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.FixedPoints
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.UniversalSectionZeros

/-!
# Sections of a line with one repeated zero

A section of a line over a geometric point that has one repeated zero is a point of the scheme of
ordered zeros of the universal section.  It is the only point of this scheme over its image.

## Main results

* `MainEquivalence.SectionOfLine.IsOrderedZeros.eq_of_forall`: points with one repeated zero.
* `MainEquivalence.SectionOfLine.IsOrderedZeros.exists_point`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry
open DerivedGeometry.ClassicalPrestack ClassicalLanglands LanglandsTheory LanglandsTheory.BunPicard
open LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (schemeDeRham)

namespace MainEquivalence

/-- The tuple of points at the points of another scheme. -/
theorem schemeDeRham_map_comp_tupleMap {k : Type u} [Field k]
    {X T Q : Over (Spec (CommRingCat.of k))} {ι : Type u} (z : Q ⟶ T) (y : ι → (T ⟶ X)) :
    (schemeDeRham k).map z ≫ tupleMap y = tupleMap fun i => z ≫ y i := by
  have h₀ : (Scheme.schemePoints (CommRingCat.of k)).map z ≫ schemeTupleMap y =
      schemeTupleMap fun i => z ≫ y i := by
    ext A t
    exact funext fun i => Category.assoc _ _ _
  have h : (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map z)).comp (schemeTuple y) =
      schemeTuple fun i => z ≫ y i :=
    congrArg ofFunctorMap h₀
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ stackTuples X ι)
    ((deRhamMap_comp' _ _).symm.trans (congrArg deRhamMap h)))

namespace SectionOfLine.IsOrderedZeros

variable {K : Type u} [Field K] {ι : Type*} [Fintype ι]

/-- **A point with one repeated zero** is the only order of these zeros. -/
theorem eq_of_forall {k : Type u} [CommRing k] [IsAlgClosed K] [Algebra k K]
    {X S T : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
    {L : SchemeTorsor (lineUnits k) (X ⊗ S)} {s : SectionOfLine L} {p : T ⟶ S} {y : ι → (T ⟶ X)}
    {a : Equiv.Perm ι → (T ⟶ T)} (o : s.IsOrderedZeros p y a)
    {z z' : (algSpec (.of k)).obj (op (.of k K)) ⟶ T}
    {x₀ : (algSpec (.of k)).obj (op (.of k K)) ⟶ X} (hz : ∀ i, z ≫ y i = x₀)
    (h : z' ≫ p = z ≫ p) : z' = z := by
  have ha (w : Equiv.Perm ι) : z ≫ a w = z :=
    (o.existsUnique (z ≫ p) (fun i => z ≫ y i)
      (hasZeros_pullback_comp.1 (o.hasZeros.pullback z))).unique
      ⟨(Category.assoc _ _ _).trans (congrArg (z ≫ ·) (o.comp_proj w)), fun i => by
        rw [Category.assoc, o.comp_zero, hz, hz]⟩ ⟨rfl, fun i => rfl⟩
  obtain ⟨x, -, hx⟩ := o.exists_perm K (z ≫ p)
  obtain ⟨v, hv⟩ := hx z rfl
  obtain ⟨w, hw⟩ := hx z' h
  rw [← hw, ← mul_inv_cancel_left v w, ← o.comp_mul, reassoc_of% hv, ha]

/-- **A section with one repeated zero** is the image of a point of the scheme of ordered zeros. -/
theorem exists_point {k : Type u} [Field k] [IsAlgClosed k] [Algebra k K]
    {X T : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {ℓ v : BunPoint X (lineUnits k)} {m : ℓ ⟶ v} {s : SectionOfLine v.torsor}
    (hs : IsUniversalSection m s) {n : ℕ} {x : Fin n → v.algebra} (hx : IsSectionCoordinates m s x)
    {p : T ⟶ (algSpec (.of k)).obj (op (.of k (UnimodularCover x)))} {y : ι → (T ⟶ X)}
    {a : Equiv.Perm ι → (T ⟶ T)} (o : (s.pullback (X ◁ unimodularMap x)).IsOrderedZeros p y a)
    {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op (.of k K)))} (f : ℓ ⟶ ⟨_, L⟩)
    {t : SectionOfLine L} {x₀ : (algSpec (.of k)).obj (op (.of k K)) ⟶ X}
    (ht : t.HasZeros fun _ : ι => x₀) :
    ∃ z : (algSpec (.of k)).obj (op (.of k K)) ⟶ T, (∀ i, z ≫ y i = x₀) ∧
      z ≫ p ≫ unimodularMap x ≫ (algSpec (.of k)).map m.map.op =
        (algSpec (.of k)).map f.map.op := by
  obtain ⟨g, ⟨rfl, hg⟩, -⟩ := hs f t
  have h := hx.span_eq_top hs hg ht
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (h ▸ Submodule.mem_top : (1 : K) ∈ _)
  have hc : ∑ i, g.map.hom (x i) * c i = 1 :=
    (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans hc
  let φ : CommAlgCat.of k (UnimodularCover x) ⟶ .of k K :=
    CommAlgCat.ofHom (UnimodularCover.lift g.map.hom c hc)
  have hφ : CommAlgCat.ofHom (IsScalarTower.toAlgHom k v.algebra _) ≫ φ = g.map :=
    CommAlgCat.hom_ext (AlgHom.ext fun a => UnimodularCover.lift_algebraMap _ _ hc a)
  have hq : (algSpec (.of k)).map φ.op ≫ unimodularMap x = (algSpec (.of k)).map g.map.op := by
    rw [← hφ, op_comp, Functor.map_comp]
  obtain ⟨z, ⟨hz, hy⟩, -⟩ := o.existsUnique ((algSpec (.of k)).map φ.op) (fun _ => x₀)
    (hasZeros_pullback_comp.2 (ht.of_mapOver (congrArg (X ◁ ·) hq.symm) g.torsor (.ofPullback _ _)
      hg rfl))
  refine ⟨z, hy, ?_⟩
  rw [reassoc_of% hz, reassoc_of% hq, ← Functor.map_comp]
  rfl

/-- **The universal invariant arrow** at a point with one repeated zero is an isomorphism if the
permutations act trivially there. -/
theorem isIso_map {k : Type u} [Field k] [CharZero k] [IsAlgClosed K] [Algebra k K]
    {X S T : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] (hS : IsSeparatedFiniteType S)
    {L : SchemeTorsor (lineUnits k) (X ⊗ S)} {ι : Type u} [Fintype ι] {s : SectionOfLine L}
    {p : T ⟶ S} {y : ι → (T ⟶ X)} {a : Equiv.Perm ι → (T ⟶ T)} (o : s.IsOrderedZeros p y a)
    {z : (algSpec (.of k)).obj (op (.of k K)) ⟶ T}
    {x₀ : (algSpec (.of k)).obj (op (.of k K)) ⟶ X} (hz : ∀ i, z ≫ y i = x₀) {N : TupleSheaf X ι}
    (hN : ∀ w, ∃ h, (colourPullback (tupleMap fun _ => x₀)).map (N.move w).hom = eqToHom h)
    {M : SchemeCrystals S} {e : (N.restrict o.comp_mul o.comp_zero).obj ⟶
      (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map p)).obj M}
    (he : IsUniversalInvariant (fun _ : Unit =>
      quotientArrows o.comp_proj (N.restrict o.comp_mul o.comp_zero)) fun _ => e) :
    IsIso ((colourPullback ((schemeDeRham k).map z)).map e) := by
  have := o.isFinite
  refine isIso_colourPullback_map_of_fixed hS (fun z' => o.eq_of_forall hz) o.comp_proj
    (M := N.restrict o.comp_mul o.comp_zero) (fun w => N.exists_map_move_eq
      (fun σ => (colourPullback_of_comp (deRhamMap_tupleMap (o.comp_zero σ)).symm).trans
        (colourPullback_comp rfl)) (colourPullback_of_comp ?_) (hN w)) he
  exact (schemeDeRham_map_comp_tupleMap z y).trans (congrArg tupleMap (funext hz))

end SectionOfLine.IsOrderedZeros

end MainEquivalence

end
