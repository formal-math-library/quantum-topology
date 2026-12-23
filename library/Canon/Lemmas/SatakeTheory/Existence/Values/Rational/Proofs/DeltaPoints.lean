import Canon.Lemmas.DerivedGeometry.ProperPushforward.UnitClass
import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfScheme
import Canon.Lemmas.LanglandsTheory.PerverseCrystal.StructureLine
import Canon.Lemmas.LanglandsTheory.Spherical.Values
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceDGPoints
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalRetracts
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusBounds
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.GerbeSection

/-!
# Crystals that are delta crystals at a rational point

A crystal that vanishes off a closed locus is supported at the rational points of the locus.  If it
is the structure sheaf on the morphisms out of a point, its values at the charts at this point are
lines, and this is seen after pullback.  So a crystal is a delta crystal as soon as it vanishes off
a closed locus with one rational point and is the structure sheaf there.

## Main results

* `SatakeTheory.isSupportedIn_pullback_of_cutOut`: supports.
* `SatakeTheory.valueIsLine_of_elements`: values at a point.
* `SatakeTheory.valueIsLine_of_section`: values along a second map.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsStatement LanglandsTheory
open LanglandsTheory.Kashiwara (CutOut zeroCrystals)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {E X : ClassicalPrestack k}
  (G : E.toBasedCategory ⥤ᵇ X.toBasedCategory) {F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}

/-- **Crystals that vanish off a closed locus** are supported at its rational points. -/
theorem isSupportedIn_pullback_of_cutOut [IsAlgClosed k] {S O : Set X.obj} (hS : CutOut X S O)
    (hF : F ∈ zeroCrystals X O) {Z : Set E.obj}
    (hZ : ∀ c, G.obj c ∈ S → Nonempty (E.p.obj c ≅ CommAlgCat.of k k) → c ∈ Z) :
    IsSupportedIn E ((dmodPullback G).app _ F) Z := by
  refine (isSupportedIn_iff _ Z).2 fun z hs hd hfin hz n =>
    CrystalPoint.homologyVanishes_pullback_deRhamMap G
      (homologyVanishes_of_mem_zeroCrystals hF ?_ n)
  rw [classicalPointAt_dgPoint]
  let A : CommAlgCat.{u} k := E.p.obj z.pt
  let e : A ≃ₐ[k] z.alg := CommAlgCat.algEquivOfIso
    (eqToIso z.p_pt ≪≫ resolvedReductionOfReduced (k := k) z.alg)
  have : Algebra.FiniteType k A := Algebra.FiniteType.equiv inferInstance e.symm
  have hA : IsReduced A := isReduced_of_injective e.toRingEquiv e.injective
  obtain ⟨t, ht⟩ := hS.preimage G z.pt hA
  refine (ht z.pt (𝟙 _) hA).2.2 ?_
  rw [E.p.map_id]
  -- otherwise the functions that cut out the locus vanish at a rational point
  by_contra hne
  let I : Ideal A := Ideal.span ((𝟙 A : A ⟶ A).hom '' (t : Set A))
  have := Ideal.Quotient.nontrivial_iff.2 hne
  have : Algebra.FiniteType k (A ⧸ I) :=
    .of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  obtain ⟨χ⟩ := exists_algHom_of_finiteType (k := k) (B := A ⧸ I)
  obtain ⟨c, m, ε, hm⟩ := exists_pushforward z.pt
    (CommAlgCat.ofHom (χ.comp (Ideal.Quotient.mkₐ k I)) : A ⟶ CommAlgCat.of k k)
  let ε' := CommAlgCat.algEquivOfIso ε
  have hc : IsReduced (E.p.obj c) := isReduced_of_injective ε'.toRingEquiv ε'.injective
  refine (hz c (hZ c ((ht c m hc).1.2 fun x hx => ε'.injective ?_) ⟨ε⟩) ⟨ε⟩).false m
  have h := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hm) x
  exact h.trans ((congrArg χ (Ideal.Quotient.eq_zero_iff_mem.2
    (Ideal.subset_span ⟨x, hx, rfl⟩))).trans ((map_zero χ).trans (map_zero ε').symm))

/-- Lines as values of pullbacks. -/
theorem valueIsLine_dmodPullback {y : (Prestack.dgPoints E.deRham : SSet.{u + 1}) _⦋0⦌} :
    ValueIsLine E ((dmodPullback G).app _ F) y ↔
      ValueIsLine X F ((Prestack.dgPointsMap (deRhamMap G)).app _ y) := by
  unfold ValueIsLine ValueVanishes
  rw [sectionValue_dmodPullback]

/-- **A crystal that is the structure sheaf on the morphisms out of a point** has lines as values at
the charts at this point. -/
theorem valueIsLine_of_elements [IsAlgClosed k] {b : X.obj}
    (h : Nonempty ((hoPullback (elementsProj X (coyoneda.obj (op b)))).obj (hoObj F) ≅
      hoObj (Prestack.structureSheaf (elementsPrestack X (coyoneda.obj (op b))).deRham)))
    {d : ℕ} {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : IsSmoothQuasiFiniteChart X d y) (φ : b ⟶ deRhamPointObject X y) : ValueIsLine X F y := by
  let q := elementsProj X (coyoneda.obj (op b))
  obtain ⟨e⟩ := h
  obtain ⟨y, rfl, -⟩ := exists_dgPoint_lift q y (w := ⟨_, φ⟩) rfl
  refine (valueIsLine_dmodPullback q).1 (valueIsLine_of_iso (F := (dmodPullback q).app _ F) e
    (valueIsLine_structureSheaf _ (d := d) ⟨algebra_dgPointsMap (deRhamMap q) y ▸ hy.1,
      fun c hc => ?_⟩))
  have := hy.2 c.1 hc
  exact Finite.of_injective (fun f => (⟨f.1, f.2.imp' q.map fun _ h => h⟩ :
    {f : X.p.obj (deRhamPointObject X ((Prestack.dgPointsMap (deRhamMap q)).app _ y)) ⟶
      X.p.obj c.1 // ∃ φ, X.p.map φ = f})) fun _ _ h => Subtype.ext (Subtype.mk.inj h)

/-- **A pullback is the structure sheaf at a point** exactly when the crystal is at its image. -/
theorem nonempty_elements_iso_iff (v : E.obj) {M : Prestack.qcohHo.obj (op (deRham X))} :
    Nonempty ((hoPullback (elementsProj E (coyoneda.obj (op v)))).obj ((hoPullback G).obj M) ≅
        hoObj (Prestack.structureSheaf (elementsPrestack E (coyoneda.obj (op v))).deRham)) ↔
      Nonempty ((hoPullback (elementsProj X (coyoneda.obj (op (G.obj v))))).obj M ≅ hoObj
        (Prestack.structureSheaf (elementsPrestack X (coyoneda.obj (op (G.obj v)))).deRham)) := by
  let K := Prestack.sheafPullback (deRhamMap (Tori.elementsImage G v))
  have : K.IsEquivalence :=
    InfinityCat.isEquivalence_hoFunctor_map (Tori.isEquivalence_dmodPullback_sliceSection G v)
  have e := CategoryTheory.Functor.congr_obj (Tori.sheafPullback_elementsProj_comp G v) M
  have e' := Prestack.mapHomotopyCategory_structureSheaf (deRhamMap (Tori.elementsImage G v))
  exact ⟨fun ⟨i⟩ => ⟨K.preimageIso (eqToIso e.symm ≪≫ i ≪≫ eqToIso e'.symm)⟩,
    fun ⟨i⟩ => ⟨eqToIso e ≪≫ K.mapIso i ≪≫ eqToIso e'⟩⟩

/-- **A crystal that is the structure sheaf along a second map** has lines as values at the charts
at the points in its image. -/
theorem valueIsLine_of_section [IsAlgClosed k] {V : ClassicalPrestack k}
    (s : V.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (h : Nonempty ((hoPullback s).obj (hoObj F) ≅ hoObj (Prestack.structureSheaf V.deRham)))
    {v : V.obj} {b : E.obj} (hb : G.obj b = s.obj v) {d : ℕ}
    {y : (Prestack.dgPoints E.deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : IsSmoothQuasiFiniteChart E d y) (φ : b ⟶ deRhamPointObject E y) :
    ValueIsLine E ((dmodPullback G).app _ F) y := by
  let q := elementsProj V (coyoneda.obj (op v))
  obtain ⟨e⟩ := h
  have h₁ := (nonempty_elements_iso_iff s v (M := hoObj F)).1 ⟨(hoPullback q).mapIso e ≪≫
    eqToIso (Prestack.mapHomotopyCategory_structureSheaf (deRhamMap q))⟩
  rw [← hb] at h₁
  exact valueIsLine_of_elements ((nonempty_elements_iso_iff G b (M := hoObj F)).2 h₁) hy φ

end SatakeTheory

end
