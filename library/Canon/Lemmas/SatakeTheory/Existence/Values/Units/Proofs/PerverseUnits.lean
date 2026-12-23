import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.FaithfulCovers
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredComposites
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.JoinConnectivity
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.Proofs.PureUnits

/-!
# Units are perverse on the Grassmannians

A crystal on the Grassmannian that vanishes off the unit locus and pulls back to the structure sheaf
of the tuples of points is perverse up to shift: the unit section covers the unit locus, pullback
along it is faithful on maps out of the crystal, and the tuples are a power of the curve.

## Main results

* `SatakeTheory.coversLocus_unitSection`: the unit section covers the unit locus.
* `SatakeTheory.exists_isPerverse_unit`: units are perverse up to shift.
-/

universe u w

open CategoryTheory Simplicial Opposite SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement LanglandsTheory AlgebraicGeometry HopfAlgebra
open ClassicalLanglands hiding schemePrestack
open AlgebraicGeometry.BeilinsonDrinfeld (power coord coord_comp coord_tuple power_hom_ext tuple)
open LanglandsTheory.CrystalPoint (schemePrestack)
open LanglandsSpectral (exists_smooth_reach_hasTrivialisingRoot)

attribute [local instance 10000] instHasWeakSheafifyOfHasSheafify

noncomputable section

namespace SatakeTheory

/-- A functor followed by a faithful one is injective on the same morphisms. -/
theorem injective_map_of_comp_faithful {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞]
    {F : 𝒜 ⥤ ℬ} {G : ℬ ⥤ 𝒞} [G.Faithful] {S : 𝒜 ⥤ 𝒞} (h : F ⋙ G = S) {M N : 𝒜}
    (hF : Function.Injective (F.map : (M ⟶ N) → _)) :
    Function.Injective (S.map : (M ⟶ N) → _) := by
  subst h
  exact G.map_injective.comp hF

/-- Isomorphisms to images under the first of two functors. -/
theorem nonempty_obj_iso_of_comp_eq {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞]
    {F : 𝒜 ⥤ ℬ} {G : ℬ ⥤ 𝒞} {S : 𝒜 ⥤ 𝒞} (h : F ⋙ G = S) {M : 𝒜} {N : ℬ} {K : 𝒞}
    (e : Nonempty (F.obj M ≅ N)) (hN : G.obj N = K) : Nonempty (S.obj M ≅ K) := by
  subst h hN
  exact e.map G.mapIso

/-- Points that are reached smooth locally by maps from images are covered. -/
theorem coversLocus_of_exists_hom {k : Type u} [Field k] {E P : ClassicalPrestack k}
    {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory} {S : Set P.obj} (hS : ∀ b, Φ.obj b ∈ S)
    (h : ∀ a ∈ S, ∀ p : PrimeSpectrum (P.p.obj a), ∃ (c : E.obj) (b : P.obj) (m : a ⟶ b),
      Nonempty (Φ.obj c ⟶ b) ∧ (P.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (P.p.map m).hom.toRingHom)) : CoversLocus Φ S where
  mem b _ := hS b
  exists_smooth a ha _ p := by
    obtain ⟨c, b, m, ⟨n⟩, hm, hp⟩ := h a ha p
    obtain ⟨c', -, θ, hθ, -⟩ := Kashiwara.CutOut.exists_hom_map_lift Φ n
    have := BunPicard.isIso_of_isHomLift_id P θ (R := P.p.obj b)
    have e := IsHomLift.domain_eq P.p (𝟙 (P.p.obj b)) θ
    have hθ' : P.p.map (inv θ) = eqToHom e.symm := by
      rw [Functor.map_inv, IsIso.inv_eq_of_hom_inv_id]
      rw [IsHomLift.fac' P.p (𝟙 (P.p.obj b)) θ]
      simp
    have key := smooth_eqToHom_comp rfl e.symm hm (q := p) hp
    rw [eqToHom_refl, Category.id_comp, ← hθ', ← P.p.map_comp] at key
    exact ⟨c', m ≫ inv θ, key⟩

section

attribute [local instance] DerivedGeometry.sectionsAlgebra in
/-- A D-module on a smooth scheme of one dimension has bounds at charts as its cohomology. -/
theorem IsCrystalComparison.hasChartBound_iff_isGE {k : Type u} [Field k] [CharZero k]
    [IsAlgClosed k] {W : (smoothSeparatedFiniteType k).FullSubcategory}
    [HasDerivedCategory.{w} (DModule W.obj)]
    {E : DerivedCategory (DModule W.obj) ⥤ HoCrystals (schemePrestack W.obj)}
    (hE : IsCrystalComparison W E) {d : ℕ} (hW : dimensionLocus W.obj d = ⊤)
    {K : DerivedCategory (DModule W.obj)}
    {F : (QCoh (schemePrestack W.obj).deRham : SSet.{u + 1}) _⦋0⦌} (e : E.obj K ≅ hoObj F)
    (s : ℤ) : HasChartBound (schemePrestack W.obj) s F ↔ K.IsGE (d - s) :=
  hE.hasChartBound_iff e (U := ⊥) (hW ▸ fun _ _ => trivial) (fun n V hV h => by
    obtain rfl := le_bot_iff.1 h
    have : Subsingleton (differentialOperators k Γ(W.obj.left, ⊥)) := inferInstance
    have := Module.subsingleton (differentialOperators k Γ(W.obj.left, ⊥))
      ((SmoothCrystals.openSections hV).obj ((DerivedCategory.homologyFunctor _ n).obj K))
    exact ModuleCat.isZero_of_subsingleton _) s

end

section

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {n : ℕ}

/-- **The unit section covers the unit locus.** -/
theorem coversLocus_unitSection : CoversLocus (UnitSection.unitSection (X := X) (n := n) hH)
    (UnitLocus.unitLocus k H X n) := by
  let e := UnitSection.selfTrivialisation (pointsStack X (ULift.{u} (Fin (n + 1))))
  have h₁ : CoversLocus (UnitSection.gerbeToGrassmannian (X := X) (n := n) hH)
      (UnitLocus.unitLocus k H X n) :=
    coversLocus_of_exists_hom (UnitSection.gerbeToGrassmannian_mem_unitLocus hH) fun a ha p =>
      have ⟨P, ⟨f⟩⟩ := UnitSection.exists_gerbePoint_hom hH a.obj ha
      ⟨P, a, 𝟙 a, ⟨ObjectProperty.homMk f⟩, by
        rw [CategoryTheory.Functor.map_id]
        exact ⟨RingHom.Smooth.id _, p, rfl⟩⟩
  have h₂ : CoversLocus (sqrtSection e) Set.univ := coversLocus_of_exists_hom (fun _ => trivial)
    fun P _ q => exists_smooth_reach_hasTrivialisingRoot e (isUnit_iff_ne_zero.2 two_ne_zero) P q
  have key {A B : BasedCategory (CommAlgCat.{u} k)} {F G : A ⥤ᵇ B}
      (h : F.toFunctor = G.toFunctor) : F = G := by
    cases F
    cases G
    cases h
    rfl
  exact key (UnitSection.sqrtSection_comp_gerbeToGrassmannian (X := X) (n := n) hH) ▸ h₁.comp h₂

/-- **Pullback along the unit section is faithful** on maps out of crystals that vanish off the unit
locus. -/
theorem injective_hoPullback_unitSection {M : HoCrystals (grassmannianGerbe k H X n)}
    (hM : M.as.as ∈ Kashiwara.zeroCrystals _ (Kashiwara.avoiding _ (UnitLocus.unitLocus k H X n)))
    (N : HoCrystals (grassmannianGerbe k H X n)) : Function.Injective
      ((hoPullback (UnitSection.unitSection (X := X) (n := n) hH)).map : (M ⟶ N) → _) := by
  let e := UnitSection.selfTrivialisation (pointsStack X (ULift.{u} (Fin (n + 1))))
  let G := UnitSection.gerbeToGrassmannian (X := X) (n := n) hH
  have := faithful_hoPullback_sqrtSection e
  have h : hoPullback G ⋙ hoPullback (sqrtSection e) = hoPullback (UnitSection.unitSection hH) :=
    (hoPullback_comp _ G).trans
      (hoPullback_eq_of_toFunctor_eq (UnitSection.sqrtSection_comp_gerbeToGrassmannian hH))
  exact injective_map_of_comp_faithful h
    ((UnitLocus.cutOut_unitLocus k H X n).bijective_map_sheafPullback G
      (fun P _ => UnitSection.gerbeToGrassmannian_mem_unitLocus hH P)
      (fun P P' _ => UnitSection.bijective_map_gerbeToGrassmannian hH P P')
      (fun b hb _ =>
        let ⟨P, ⟨f⟩⟩ := UnitSection.exists_gerbePoint_hom hH b.obj hb
        ⟨P, ⟨ObjectProperty.homMk f⟩⟩) hM N).1

/-- Tuples with isomorphic units are isomorphic. -/
theorem nonempty_iso_of_unitSection
    (b b' : (schemePrestack (power X (ULift.{u} (Fin (n + 1))))).obj)
    (h : Nonempty (((powerTuples X (ULift.{u} (Fin (n + 1)))).comp
      (UnitSection.unitSection (n := n) hH)).obj b ≅ ((powerTuples X (ULift.{u} (Fin (n + 1)))).comp
        (UnitSection.unitSection (n := n) hH)).obj b')) : Nonempty (b ≅ b') := by
  obtain ⟨i⟩ := h
  let φ : b.1 ≅ b'.1 := (grassmannianGerbe k H X n).p.mapIso i
  refine ⟨CategoryOfElements.isoMk b b' φ (power_hom_ext fun l => ?_)⟩
  have h := (grassmannianLabels k H X n).map_point l.down i.hom
  have hb (b : (schemePrestack (power X (ULift.{u} (Fin (n + 1))))).obj) :
      (grassmannianLabels k H X n).point l.down (((powerTuples X (ULift.{u} (Fin (n + 1)))).comp
        (UnitSection.unitSection (n := n) hH)).obj b) = coord b.2 l :=
    point_unitSection hH ((powerTuples X _).obj b) l.down
  rw [hb, hb] at h
  exact (coord_comp (testHom φ.hom) b.2 l).trans h

/-- **Units are perverse up to shift.** -/
theorem exists_isPerverse_unit {J : HoCrystals (grassmannianGerbe k H X n)}
    (hJ : J.as.as ∈ Kashiwara.zeroCrystals _ (Kashiwara.avoiding _ (UnitLocus.unitLocus k H X n)))
    (hJ' : Nonempty ((hoPullback (UnitSection.unitSection (X := X) (n := n) hH)).obj J ≅
      hoObj (structureSheaf (pointsStack X (ULift.{u} (Fin (n + 1)))).deRham))) :
    ∃ T, IsShift _ (-((n + 1 : ℕ) : ℤ)) J.as.as T ∧ IsPerverse (grassmannianGerbe k H X n) T := by
  let I := ULift.{u} (Fin (n + 1))
  let p := powerTuples X I
  let s := p.comp (UnitSection.unitSection (X := X) (n := n) hH)
  have := isEquivalence_hoPullback_powerTuples X I
  have hs : hoPullback (UnitSection.unitSection hH) ⋙ hoPullback p = hoPullback s :=
    hoPullback_comp _ _
  have hW : dimensionLocus (smoothPower X I).obj (n + 1) = ⊤ := by
    have h := dimensionLocus_power (X := X) (I := I)
    rwa [Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_fin] at h
  obtain ⟨e'⟩ : Nonempty ((hoPullback s).obj J ≅ hoObj (structureSheaf _)) :=
    nonempty_obj_iso_of_comp_eq hs hJ'
      (congrArg hoObj (underlyingPullback_structureSheaf (ClassicalPrestack.deRhamMap p)))
  let := HasDerivedCategory.standard (DModule (smoothPower X I).obj)
  obtain ⟨E, hE, ⟨u⟩⟩ := exists_isCrystalComparison_unit (smoothPower X I)
  have := hE.isEquivalence
  refine exists_isShift_isPerverse_iff.2 ⟨?_, fun K hK => ?_⟩
  · refine hasChartBound_of_pullback s (UnitLocus.cutOut_unitLocus k H X n)
      ((coversLocus_unitSection hH).comp ?_) hJ ?_
    · exact coversLocus_of_iso (fun _ => trivial) fun a _ =>
        ⟨⟨a.1, tuple a.2⟩, ⟨eqToIso (Sigma.ext rfl (heq_of_eq (funext fun i =>
          (coord_tuple a.2 i).symm)))⟩⟩
    · refine (hE.hasChartBound_iff_isGE hW (u ≪≫ e'.symm) _).2 ?_
      rw [sub_self]
      infer_instance
  · let j := E.objObjPreimageIso ((hoPullback s).obj (hoObj K))
    have hK' := hK.pullback s fun b b' _ => nonempty_iso_of_unitSection hH b b'
    have : (E.objPreimage ((hoPullback s).obj (hoObj K))).IsGE (0 + 1) := by
      have h := (hE.hasChartBound_iff_isGE hW j _).1 hK'
      rwa [sub_sub_cancel] at h
    refine subsingleton_hom_of_counterparts (hoPullback s) E 0 (e' ≪≫ u.symm) j.symm ?_
      E.map_surjective
    exact injective_map_of_comp_faithful hs (injective_hoPullback_unitSection hH hJ _)

end

end SatakeTheory

end
