import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfScheme
import Canon.Lemmas.LanglandsStatement.Proofs.TuplesAdjointable
import Canon.Lemmas.LanglandsStatement.RestrictionSquares
import Canon.Lemmas.SatakeTheory.Tori.Characters.Entries
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Strata

/-!
# The diagonals of a power of a curve as strata

For an equivalence relation `r` on a finite set of labels `ι` the tuples of points of a proper
scheme that are constant on the classes of `r` are cut out in the points of `X^ι`.  Those that are
constant on the classes of no larger relation are the tuples of distinct points indexed by the
classes, and `W_{X^ι}` is over them the part of the prestack for the classes over distinct points.

## Main definitions

* `SatakeTheory.Tori.constantOn X r`: the tuples constant on the classes;
* `SatakeTheory.Tori.avoidingOn X ι r`: the complementary locus.

## Main results

* `SatakeTheory.Tori.cutOut_constantOn`: they are cut out;
* `SatakeTheory.Tori.exists_distinctSpread_of_mem_exactPart`: points over a stratum.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet AlgebraicGeometry
  AlgebraicGeometry.BeilinsonDrinfeld DerivedGeometry InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory.Tori

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {ι : Type u} [Finite ι]

/-- The points of a power that are constant on the classes of an equivalence relation. -/
def constantOn (r : Setoid ι) : Set (ofFunctor (powerPoints X ι)).obj :=
  {a | r ≤ Setoid.ker (coord (I := ι) a.2)}

variable {X}

/-- They are closed under maps of points. -/
theorem constantOn_of_hom {r : Setoid ι} {a b : (ofFunctor (powerPoints X ι)).obj} (φ : a ⟶ b)
    (ha : a ∈ constantOn X r) : b ∈ constantOn X r := fun {i j} hij => by
  show coord (I := ι) b.2 i = coord b.2 j
  rw [← φ.property]
  exact (coord_comp _ _ _).trans ((congrArg _ (ha hij)).trans (coord_comp _ _ _).symm)

/-- Tuples constant on the classes of two relations are constant on those of the join. -/
theorem constantOn_sup (r s : Setoid ι) :
    constantOn X (r ⊔ s) = constantOn X r ∩ constantOn X s :=
  Set.ext fun a => (sup_le_iff : r ⊔ s ≤ Setoid.ker (coord (I := ι) a.2) ↔ _)

/-- A point over a reduced algebra is constant on the classes exactly when it lands in the
diagonal. -/
theorem mem_constantOn_iff [IsProper X.hom] (r : Setoid ι)
    {a : (ofFunctor (powerPoints X ι)).obj} (ha : _root_.IsReduced a.1) :
    a ∈ constantOn X r ↔ ClosedSupport.pointRange a ⊆
      Set.range (powerMap X (Quotient.mk r : ι → Quotient r)).left := by
  have := isClosedImmersion_powerMap X (Quotient.mk_surjective (s := r))
  let x : _ ⟶ power X ι := a.2
  constructor
  · intro h
    have e : x = tuple (Quotient.lift (coord x) fun _ _ hij => h hij) ≫
        powerMap X (Quotient.mk r) := power_hom_ext fun i => by
      rw [coord_comp_powerMap, coord_tuple]
      rfl
    rintro _ ⟨y, rfl⟩
    exact ⟨_, (congrArg (fun f : _ ⟶ power X ι => f.left y) e).symm⟩
  · intro h
    have hred : IsReduced (((algSpec (CommRingCat.of k)).rightOp.obj a.1).unop).left :=
      inferInstanceAs (IsReduced (Spec (CommRingCat.of a.1)))
    obtain ⟨y, hy⟩ := exists_lift_over_of_range_subset (powerMap X (Quotient.mk r)) x h
    intro i j hij
    show coord x i = coord x j
    rw [← hy, coord_comp_powerMap, coord_comp_powerMap, Quotient.sound hij]

/-- **The diagonals of the power of a proper scheme are cut out.** -/
theorem cutOut_constantOn [IsProper X.hom] (r : Setoid ι) :
    CutOut (ofFunctor (powerPoints X ι)) (constantOn X r) (avoiding _ (constantOn X r)) := by
  have := isClosedImmersion_powerMap X (Quotient.mk_surjective (s := r))
  obtain ⟨_, _, _⟩ := isSeparatedFiniteType_power X ι
  refine cutOut_avoiding_of_isReduced constantOn_of_hom fun a ha => ?_
  obtain ⟨t, ht⟩ := cutOut_pointRange (power X ι).hom
    (U := (Set.range (powerMap X (Quotient.mk r : ι → Quotient r)).left)ᶜ)
    (powerMap X (Quotient.mk r : ι → Quotient r)).left.isClosedEmbedding.isClosed_range.isOpen_compl
    a ha
  refine ⟨t, fun b φ hb => (mem_constantOn_iff r hb).trans (Iff.trans ?_ (ht b φ hb).1)⟩
  rw [compl_compl]
  rfl

variable (X ι) in
/-- The complementary locus of a diagonal. -/
abbrev avoidingOn (r : Setoid ι) : Set (ofFunctor (powerPoints X ι)).obj :=
  avoiding _ (constantOn X r)

/-- The point of the power under the vertex of a tuple. -/
theorem nerveEquiv_tuplesToPower (s : (animatedAlgebras k) _⦋0⦌)
    (x : (tupleFunctor X ι).obj (baseObject (animatedAlgebras.reducedPiZero k) s)) :
    nerveEquiv ((deRhamPoints (ofFunctor (powerPoints X ι))).app _
      ((Hom.points (tuplesToPower X ι)).app _
        (elementsOverVertex (animatedAlgebras.reducedPiZero k) (tupleFunctor X ι) s x))) =
      (⟨baseObject (animatedAlgebras.reducedPiZero k) s, tuple x.down⟩ :
        (powerPoints X ι).Elements) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (IsPullback.lift_fst (isPullback_fibreProduct _ _) _ _ (range_condition X ι)) (op ⦋0⦌))
      (elementsOverVertex (animatedAlgebras.reducedPiZero k) (tupleFunctor X ι) s x)
  refine (congrArg nerveEquiv h).trans ?_
  exact congrArg (tuplesElements X ι).obj (nerveEquiv_snd_elementsOverVertex _ _ s x)

/-- **The stratum of a diagonal consists of the tuples of distinct points** indexed by the
classes. -/
theorem exists_distinct_of_mem_exactPart (r : Setoid ι) {v : (tuplesDeRham X ι).points _⦋0⦌}
    (hv : (Hom.points (tuplesToPower X ι)).app _ v ∈
      deRhamSet _ (exactPart (constantOn X) (avoidingOn X ι) r)) :
    ∃ v' ∈ distinctPoints X (Quotient r),
      (Hom.points (tuplesDiagonal X (Quotient.mk r : ι → Quotient r))).app _ v' = v := by
  let p := animatedAlgebras.reducedPiZero k
  obtain ⟨s, x, rfl⟩ : ∃ s x, v = elementsOverVertex p (tupleFunctor X ι) s x :=
    ⟨_, exists_eq_elementsOverVertex p (tupleFunctor X ι) v rfl⟩
  obtain ⟨h₁, h₂⟩ := (congrArg (· ∈ exactPart (constantOn X) (avoidingOn X ι) r)
    (nerveEquiv_tuplesToPower _ x)).mp hv
  have hx : r ≤ Setoid.ker x.down := (funext (coord_tuple x.down) :
    coord (tuple x.down) = x.down) ▸ (h₁ : r ≤ Setoid.ker (coord (tuple x.down)))
  let x' : (tupleFunctor X (Quotient r)).obj _ := ⟨Quotient.lift x.down fun _ _ h => hx h⟩
  refine ⟨elementsOverVertex p (tupleFunctor X (Quotient r)) s x',
    elementsOverVertex_mem_distinctPoints.2 fun K φ hK => ?_, ?_⟩
  · have : Nontrivial K := hK.nontrivial
    refine fun c c' => Quotient.inductionOn₂ c c' fun i j hij => Quotient.sound ?_
    let y := (powerPoints X ι).map φ (tuple x.down)
    by_contra hr
    refine Set.mem_iInter₂.1 h₂ (Setoid.ker (coord (I := ι) y)) (fun hle => hr (hle ?_)) ⟨K, y⟩
      (CategoryOfElements.homMk _ _ φ rfl) this (le_refl (Setoid.ker (coord (I := ι) y)))
    have hy : ∀ l, coord (I := ι) y l = ((algSpec (CommRingCat.of k)).rightOp.map φ).unop ≫
        x.down l := fun l => (coord_comp _ _ l).trans (congrArg (_ ≫ ·) (coord_tuple x.down l))
    exact (hy i).trans (hij.trans (hy j).symm)
  · exact elementsOverMap_mk p (tupleDiagonal X (Quotient.mk r)) s x'

/-- **Points over the stratum of a diagonal** come from the part over distinct points of the
prestack for the classes. -/
theorem exists_distinctSpread_of_mem_exactPart (B : Prestack k) (r : Setoid ι)
    {y : (dgPoints (spreadPrestack X B ι) : SSet.{u + 1}) _⦋0⦌}
    (hy : y ∈ dgPointsIn ((Hom.points (spreadProj X B ι ≫ tuplesToPower X ι)).app _ ⁻¹'
      deRhamSet _ (exactPart (constantOn X) (avoidingOn X ι) r))) :
    ∃ z, (dgPointsMap (distinctSpreadInclusion X B (Quotient r) ≫
      spreadDiagonal X B (Quotient.mk r : ι → Quotient r))).app _ z = y := by
  obtain ⟨v, hv, hvy⟩ := exists_distinct_of_mem_exactPart r hy
  obtain ⟨w, hw, hwv⟩ := Types.exists_of_isPullback ((isPullback_spreadDiagonal X B
    (Quotient.mk_surjective (s := r))).map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))
    y.1.1 v hvy.symm
  let w' : (distinctSpread X B (Quotient r)).points _⦋0⦌ :=
    ⟨w, (vertex_mem_fullSubcomplex_iff _).2
      (Set.mem_preimage.2 (Set.mem_of_eq_of_mem hwv hv))⟩
  obtain ⟨z, -, hz⟩ := Types.exists_of_isPullback ((isPullback_dgPointsMap
    (distinctSpreadInclusion X B (Quotient r) ≫ spreadDiagonal X B (Quotient.mk r))).map
      ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))) w' y hw
  exact ⟨z, hz⟩

end SatakeTheory.Tori

end
