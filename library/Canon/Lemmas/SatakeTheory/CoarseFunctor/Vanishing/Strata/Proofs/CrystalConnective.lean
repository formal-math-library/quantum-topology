import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.ConnectiveCover
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.ConnectiveModules

/-!
# Connective crystals are seen at smooth charts

A crystal on a smooth separated scheme of finite type is connective as soon as its values at the
smooth open charts are: each point lies locally in a chart, and then receives an arrow from it.

## Main results

* `SatakeTheory.CoarseFunctor.isConnectiveSheaf_of_chartsVanish`: the statement.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint LanglandsStatement

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]

/-- A chart has maps to all points that land in its image. -/
theorem nonempty_chart_hom_of_range_subset {X : Over (Spec (CommRingCat.of k))}
    (c : ReductionPoint X) [IsOpenImmersion c.2.left] {R : CommAlgCat.{u} k}
    (y : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X)
    (hy : Set.range y.left ⊆ Set.range c.2.left) :
    Nonempty (((ofReductionPoint X).obj c).pt ⟶ (⟨R, y⟩ : (schemePrestack X).obj)) := by
  let e := (algSpec (.of k)).map ((resolvedReductionIso k).inv.app c.1.obj).op
  let i : (algSpec (.of k)).obj (op ((resolvedReduction k).obj c.1.obj)) ⟶ X := e ≫ c.2
  have : IsIso e.left := inferInstanceAs (IsIso ((Over.forget _).map e))
  have : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion (e.left ≫ c.2.left))
  obtain ⟨g, hg, -⟩ := Scheme.existsUnique_algSpec_lift i y (hy.trans_eq (by
    change _ = Set.range (e.left ≫ c.2.left)
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.2 (Surjective.surj (f := e.left)), Set.image_univ]))
  exact ⟨CategoryOfElements.homMk _ _ g hg⟩

omit [CharZero k] in
/-- A point with values in a field lies in an open of each cover. -/
theorem exists_mem_deRhamImage_openι {X : Over (Spec (CommRingCat.of k))} {ι : Type*}
    {W : ι → X.left.Opens} (hW : ∀ x, ∃ i, x ∈ W i) (v : (schemeDeRham X).points _⦋0⦌)
    (hv : IsField (pointRing (animatedAlgebras.piZero k) (schemeDeRham X).obj.hom v)) :
    ∃ i, v ∈ deRhamImage ((Scheme.schemePoints (CommRingCat.of k)).map (openι (W i))) := by
  let F := (Scheme.schemePoints (CommRingCat.of k)).obj X
  let A := pointRing (animatedAlgebras.piZero k) (schemeDeRham X).obj.hom v
  let R := (deRhamPointAt F v).1
  let p : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X := (deRhamPointAt F v).2
  have hR : R = (CommAlgCat.nilradicalReduction k).obj A := deRhamPointAt_fst F v
  have hb : Function.Bijective (Ideal.Quotient.mk (nilradical A)) := by
    let := hv.toField
    exact ⟨(RingHom.injective_iff_ker_eq_bot _).2
      (by rw [Ideal.mk_ker]; exact nilradical_eq_zero A), Ideal.Quotient.mk_surjective⟩
  have hfield : IsField R := hR ▸ (RingEquiv.ofBijective _ hb).toMulEquiv.symm.isField hv
  let := hfield.toField
  obtain ⟨i, hi⟩ := hW (p.left (default : PrimeSpectrum R))
  obtain ⟨q, hq, -⟩ := openOver_lift (W i) p (by
    rintro _ ⟨q', rfl⟩
    rwa [Subsingleton.elim (α := PrimeSpectrum R) q' default])
  exact ⟨i, q, hq⟩

variable (X : (smoothSeparatedFiniteType k).FullSubcategory)
  {F : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌}

/-- **A crystal is connective if its values at the smooth charts are.** -/
theorem isConnectiveSheaf_of_chartsVanish (h : ∀ n < 0, ChartsVanish F n) :
    IsConnectiveSheaf _ F := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  choose W hW hx using fun x : X.obj.left =>
    exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  choose c hs hc hr using fun x => exists_chart_of_isAffineOpen X (hW x)
  have hι : ∀ x, IsOpenImmersion (openι (W x)).left := fun x =>
    inferInstanceAs (IsOpenImmersion (W x).ι)
  intro y a n hn
  refine homologyVanishes_of_cover (P := fun x =>
    deRhamImage ((Scheme.schemePoints (CommRingCat.of k)).map (openι (W x))))
      (fun _ => isZariskiOpen_chart _)
      (exists_mem_deRhamImage_openι fun x => ⟨x, (hx x).1⟩) F n (fun z ⟨x, q, hq⟩ => ?_) y a
  let p : (algSpec (CommRingCat.of k)).obj (op (ClassicalPrestack.classicalPointAt z).1) ⟶ X.obj :=
    (ClassicalPrestack.classicalPointAt z).2
  have hp : q ≫ openι (W x) = p := hq
  obtain ⟨m⟩ := nonempty_chart_hom_of_range_subset (c x) p (by
    rw [hr x, ← hp]
    rintro _ ⟨s, rfl⟩
    exact (q.left s).2)
  have hred : IsReduced (c x).1.obj := Algebra.Smooth.isReduced_of_field k
  obtain ⟨y₁, ⟨e₁⟩, ⟨e₂⟩⟩ := Tori.exists_edges_of_smooth (c x).1.obj
    (z := dgPoint ((ofReductionPoint X.obj).obj (c x))) (y := z)
    (algebra_dgPoint ((ofReductionPoint X.obj).obj (c x)))
    (eqToHom (congrArg nerveEquiv
      (classicalPoints_dgPoint ((ofReductionPoint X.obj).obj (c x)))) ≫ m)
  exact fun a => connective_valueTuple_of_edge F hM e₂ (connective_valueTuple_of_edge F hM e₁
    fun a n hn => h n hn (c x) (hs x) (hc x) a) a n hn

end SatakeTheory.CoarseFunctor

end
