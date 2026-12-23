import Canon.Lemmas.CategoryTheory.Triangulated.SparseFamilies
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartPushforward
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.BoundedCohomology
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.LineFunctor

/-!
# Quotients of crystals on charts that leave every family

A crystal is *slender* if it has maps other than zero to finitely many members only of every family
of crystals in nonnegative degrees of which each point sees finitely many members. Compact crystals
are slender, and so are values of left adjoints at objects that are nearly compact.

Let a family of smooth charts have ideals such that each family of points meets finitely many of
their zero loci. Then the top cohomology of a slender crystal has quotients supported on these loci
on finitely many charts only: the direct images of the quotients are a family of which each point
sees finitely many members.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Joint.IsSlender`
* `SatakeTheory.CoarseFunctor.Joint.isSlender_of_factorsFiniteSums`
* `SatakeTheory.CoarseFunctor.Joint.isSlender_obj`
* `SatakeTheory.CoarseFunctor.Joint.IsSlender.finite_setOf_ne_top`
-/

noncomputable section

universe v u u'

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Limits Opposite Simplicial
  Triangulated
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
  (t : TStructure (StableHomotopy (isStableCategory_qcoh X.deRham)))

/-- Out of the crystal there are maps other than zero to finitely many members only of every family
of crystals in nonnegative degrees of which each point sees finitely many members. -/
def IsSlender (F : StableHomotopy (isStableCategory_qcoh X.deRham)) : Prop :=
  ∀ ⦃J : Type u⦄ (N : J → StableHomotopy (isStableCategory_qcoh X.deRham)), (∀ j, t.ge 0 (N j)) →
    (∀ x : X.obj, {j | ¬ IsZero ((chartRestriction x).obj (N j))}.Finite) →
      {j | ∃ f : F ⟶ N j, f ≠ 0}.Finite

/-- A crystal that is zero at a point has no homology at the derived points over it. -/
theorem homologyVanishes_of_isZero_chartRestriction
    {N : StableHomotopy (isStableCategory_qcoh X.deRham)}
    {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    (h : IsZero ((chartRestriction (classicalPointAt y)).obj N)) (m : ℤ) :
    ∀ a, ((Prestack.valueTuple X.deRham N.as.as y).obj a).toDGModule.HomologyVanishes m := by
  obtain ⟨q, -, hq⟩ := Types.exists_of_isPullback ((isPullback_dgPointsMap_classicalPoints
    (elementsProj X (coyoneda.obj (op (classicalPointAt y))))).map
      ((evaluation _ _).obj (op ⦋0⦌))) (nerveEquiv.symm (⟨classicalPointAt y, 𝟙 _⟩ :
        (elementsPrestack X (coyoneda.obj (op (classicalPointAt y)))).obj)) y
          (nerveEquiv.injective rfl)
  exact hq ▸ (Tori.homologyVanishes_sheafPullback_iff _ N q m).1
    ((Tori.isZero_iff_forall_homologyVanishes _).1 (isZero_toChart_iff.2 h) q m)

/-- **Compact crystals are slender.** -/
theorem isSlender_of_factorsFiniteSums {F : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hF : factorsFiniteSums.{u} _ F) : IsSlender t F := by
  intro J N _ hN
  by_contra h
  let e := Set.Infinite.natEmbedding _ h
  have hP (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) (m : ℤ) : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∀ F ∈ ({(N (e n)).as.as} : Set ((QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)), ∀ a,
        ((Prestack.valueTuple X.deRham F y).obj a).toDGModule.HomologyVanishes m := by
    obtain ⟨n₀, hn₀⟩ := ((hN (classicalPointAt y)).preimage
      (Subtype.val_injective.comp e.injective).injOn).bddAbove
    refine ⟨n₀ + 1, fun n hn F hF => ?_⟩
    obtain rfl := hF
    refine homologyVanishes_of_isZero_chartRestriction (not_not.1 fun h => ?_) m
    exact absurd (hn₀ h) (by lia)
  obtain ⟨n, hn⟩ := exists_forall_subsingleton_hom_of_sparse
    ((Vanishing.factorsFiniteSums_iff_isCardinalCompact (Prestack.isCocomplete_qcoh _) F).1 hF) hP
  obtain ⟨f, hf⟩ := (e n).2
  exact hf ((hn _ rfl).elim _ _)

variable {t}

/-- **Values of a left adjoint are slender** if they are so at the shifted generators, at all
objects that are compact for the coproducts of values of the right adjoint. -/
theorem isSlender_obj {C : Type u'} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    [HasCoproducts.{u} C] [LocallySmall.{u} C] {ι : Type u} {G : ι → C}
    (hG : ∀ i, factorsFiniteSums.{u} C (G i))
    (hdetect : ∀ Z : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z)
    {Φ : C ⥤ StableHomotopy (isStableCategory_qcoh X.deRham)}
    {Ψ : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤ C} [Φ.Additive] (adj : Φ ⊣ Ψ)
    (hΦ : ∀ i (n : ℤ), IsSlender t (Φ.obj ((G i)⟦n⟧))) {B : ObjectProperty C}
    (hB : ∀ ⦃J : Type u⦄ (N : J → StableHomotopy (isStableCategory_qcoh X.deRham)),
      (∀ j, t.ge 0 (N j)) → B (∐ fun j => Ψ.obj (N j)))
    {E : C} (hE : factorsSumsIn.{u} B E) : IsSlender t (Φ.obj E) := fun _ N hN hx =>
  finite_setOf_obj_ne_zero hG hdetect adj (fun i n => hΦ i n N hN hx) hE (hB N hN)

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (ht : ∀ n F, t.le n F ↔ ∀ (w : X.obj) [Algebra.Smooth k (X.p.obj w)],
    X.HasInfinitesimalLifting w → ∀ m > n, IsZero ((chartCohomology w m).obj F))
  {F : StableHomotopy (isStableCategory_qcoh X.deRham)}

include ht in
/-- A quotient of the top cohomology on a chart, supported on the zeros of an ideal, gives a map to
a crystal that is zero at the points that do not meet the zeros. -/
theorem exists_map_of_ne_top (hF : t.le 0 F) {b : X.obj} [Algebra.Smooth k (X.p.obj b)]
    (hb : X.HasInfinitesimalLifting b)
    (hc : ∀ x : X.obj, ∃ (c : X.obj) (m : x ⟶ c) (n : b ⟶ c), (X.p.map m).hom.toRingHom.Smooth ∧
      ∀ {y : X.obj} (f : x ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {I : Ideal (X.p.obj b)} {K : Submodule (differentialOperators k (X.p.obj b))
      ((chartCohomology b 0).obj F)} (hK : K ≠ ⊤)
    (hI : ∀ m : (chartCohomology b 0).obj F, ∃ r : ℕ, ∀ f ∈ I ^ r,
      (mulOperator f : differentialOperators k (X.p.obj b)) • m ∈ K) :
    ∃ (G : StableHomotopy (isStableCategory_qcoh X.deRham)) (φ : F ⟶ G), φ ≠ 0 ∧ t.ge 0 G ∧
      ∀ x : X.obj, ¬ IsZero ((chartRestriction x).obj G) → ∃ (y : X.obj) (_ : x ⟶ y) (g : b ⟶ y),
        I.map (X.p.map g).hom ≠ ⊤ := by
  have hr : ModuleCat.ofHom K.mkQ ≠ 0 := fun h =>
    hK (K.ker_mkQ.symm.trans (LinearMap.ker_eq_top.2 (congrArg ModuleCat.Hom.hom h)))
  have hQ (q : (chartCohomology b 0).obj F ⧸ K) : ∃ r : ℕ, ∀ f ∈ I ^ r,
      (mulOperator f : differentialOperators k (X.p.obj b)) • q = 0 := by
    obtain ⟨m, rfl⟩ := K.mkQ_surjective q
    exact (hI m).imp fun r hr f hf => (K.mkQ.map_smul _ m).symm.trans
      ((Submodule.Quotient.mk_eq_zero _).2 (hr f hf))
  obtain ⟨G, φ, hφ, hG, h⟩ := exists_map_ne_zero_of_chartCohomology hc hb ht hF hr hQ
  refine ⟨G, φ, hφ, hG, fun x hx => ?_⟩
  obtain ⟨c, m, n, -, hmn⟩ := hc x
  refine ⟨c, m, n, fun hn => hx (isZero_toChart_iff.1 (h (m := m) (fun f g => ?_) hn))⟩
  obtain ⟨s, ⟨h₁, h₂⟩, h₃⟩ := hmn g f
  exact ⟨s, ⟨h₂, h₁⟩, fun s' hs => h₃ s' ⟨hs.2, hs.1⟩⟩

include ht in
/-- **Quotients supported on loci that leave every family.** -/
theorem IsSlender.finite_setOf_ne_top (hF : IsSlender t F) (hF₀ : t.le 0 F) {J : Type u}
    {w : J → X.obj} [∀ j, Algebra.Smooth k (X.p.obj (w j))]
    (hw : ∀ j, X.HasInfinitesimalLifting (w j))
    (hc : ∀ j (x : X.obj), ∃ (c : X.obj) (m : x ⟶ c) (n : w j ⟶ c),
      (X.p.map m).hom.toRingHom.Smooth ∧
        ∀ {y : X.obj} (f : x ⟶ y) (g : w j ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {I : ∀ j, Ideal (X.p.obj (w j))}
    (hI : ∀ x : X.obj, {j | ∃ (y : X.obj) (_ : x ⟶ y) (g : w j ⟶ y),
      (I j).map (X.p.map g).hom ≠ ⊤}.Finite) :
    {j | ∃ K : Submodule (differentialOperators k (X.p.obj (w j)))
      ((chartCohomology (w j) 0).obj F), K ≠ ⊤ ∧ ∀ m : (chartCohomology (w j) 0).obj F,
        ∃ r : ℕ, ∀ f ∈ I j ^ r,
          (mulOperator f : differentialOperators k (X.p.obj (w j))) • m ∈ K}.Finite := by
  suffices H : ∀ S : Set J, (∀ j ∈ S, ∃ (G : StableHomotopy (isStableCategory_qcoh X.deRham))
      (φ : F ⟶ G), φ ≠ 0 ∧ t.ge 0 G ∧ ∀ x : X.obj, ¬ IsZero ((chartRestriction x).obj G) →
        ∃ (y : X.obj) (_ : x ⟶ y) (g : w j ⟶ y), (I j).map (X.p.map g).hom ≠ ⊤) → S.Finite from
    H _ fun j ⟨K, hK, h⟩ => exists_map_of_ne_top ht hF₀ (hw j) (hc j) hK h
  intro S hS
  choose G φ hφ hG h using fun j : S => hS j j.2
  refine Set.finite_coe_iff.1 (Set.finite_univ_iff.1 ((hF G hG fun x => ?_).subset fun j _ =>
    ⟨φ j, hφ j⟩))
  exact ((hI x).preimage Subtype.val_injective.injOn).subset fun j => h j x

end SatakeTheory.CoarseFunctor.Joint

end
