import Canon.Lemmas.LanglandsTheory.ChartDetect.Proofs.Detection
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.RationalPoints
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.SmoothDetection

/-!
# Supports in rational points and supports in cut-out loci

Whether a crystal on a prestack in groupoids is supported in a set of rational points is asked on
smooth quasi-finite charts alone.  For a prestack with isomorphism algebras whose points over
reduced algebras come from points of finite type, as an ind-scheme, a crystal is supported in the
rational points of the closed part of a cut-out locus exactly when it vanishes on the open part.

## Main results

* `SatakeTheory.MainEquivalence.zeroOver_of_isSupportedIn`: such a crystal vanishes on the open part.
* `SatakeTheory.MainEquivalence.isSupportedIn_iff_mem_zeroCrystals`: the two kinds of supports agree.
-/

universe u

open CategoryTheory Opposite Simplicial SSet DerivedGeometry LanglandsTheory LanglandsSpectral
  LanglandsStatement SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (classicalPointAt)
open LanglandsTheory.Kashiwara (CutOut zeroCrystals)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {W : ClassicalPrestack k} {S O Z : Set W.obj} (h : CutOut W S O)

include h

/-- The points in the open part of a cut-out locus avoid the rational points in the closed part. -/
theorem avoidsPoints_of_cutOut
    (hZ : ∀ b ∈ Z, Nonempty (W.p.obj b ≅ CommAlgCat.of k k) → b ∈ S) {a : W.obj}
    (ha : IsReduced (W.p.obj a)) (haO : a ∈ O) : AvoidsPoints W a Z := by
  rintro b hb ⟨e⟩
  refine ⟨fun ψ => ?_⟩
  let ε := CommAlgCat.algEquivOfIso e
  obtain ⟨t, ht⟩ := h a ha
  have hS := (ht b ψ (isReduced_of_injective ε ε.injective)).1.1 (hZ b hb ⟨e⟩)
  have hO := (ht a (𝟙 a) ha).2.1 haO
  have hle : Ideal.span ((W.p.map (𝟙 a)).hom '' (t : Set (W.p.obj a))) ≤
      RingHom.ker (W.p.map ψ).hom := Ideal.span_le.2 (by
    rintro _ ⟨x, hx, rfl⟩
    rw [W.p.map_id]
    exact hS x hx)
  rw [hO, top_le_iff, Ideal.eq_top_iff_one, RingHom.mem_ker, map_one] at hle
  exact one_ne_zero ((map_one ε).symm.trans ((congrArg ε hle).trans (map_zero ε)))

/-- Over an algebraically closed field a point of finite type that avoids the rational points in the
closed part of a cut-out locus lies in the open part. -/
theorem mem_of_avoidsPoints [IsAlgClosed k]
    (hS : ∀ b ∈ S, Nonempty (W.p.obj b ≅ CommAlgCat.of k k) → ∃ c ∈ Z, Nonempty (b ≅ c))
    {a : W.obj} [Algebra.FiniteType k (W.p.obj a)] (ha : IsReduced (W.p.obj a))
    (haZ : AvoidsPoints W a Z) : a ∈ O := by
  obtain ⟨t, ht⟩ := h a ha
  refine (ht a (𝟙 a) ha).2.2 (by_contra fun hne => ?_)
  have : Nontrivial ((W.p.obj a : Type u) ⧸
      Ideal.span ((W.p.map (𝟙 a)).hom '' (t : Set (W.p.obj a)))) :=
    Ideal.Quotient.nontrivial_iff.2 hne
  obtain ⟨f⟩ := exists_algHom_of_isAlgClosed (k := k) (R := (W.p.obj a : Type u) ⧸
    Ideal.span ((W.p.map (𝟙 a)).hom '' (t : Set (W.p.obj a))))
  obtain ⟨b, m, ⟨e⟩, hm⟩ := exists_hom_of_map (a := a)
    (P := fun {R} g => Nonempty (R ≅ CommAlgCat.of k k) ∧ ∀ x ∈ t, g.hom x = 0)
    (g := CommAlgCat.ofHom (f.comp (Ideal.Quotient.mkₐ k _))) ⟨⟨Iso.refl _⟩, fun x hx => by
      refine (congrArg f (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨x, hx, ?_⟩))).trans
        (map_zero f)
      rw [W.p.map_id]
      rfl⟩
  let ε := CommAlgCat.algEquivOfIso e
  obtain ⟨c, hc, ⟨i⟩⟩ := hS b ((ht b m (isReduced_of_injective ε ε.injective)).1.2 hm) ⟨e⟩
  exact (haZ c hc ⟨W.p.mapIso i.symm ≪≫ e⟩).false (m ≫ i.hom)

variable [CharZero k] [IsAlgClosed k]

/-- **A crystal supported in a set of rational points vanishes off each cut-out locus** that
contains them. -/
theorem zeroOver_of_isSupportedIn
    (hW : ∀ a : W.obj, IsReduced (W.p.obj a) →
      ∃ x : W.obj, Algebra.FiniteType k (W.p.obj x) ∧ Nonempty (x ⟶ a))
    (hX : HasIsomorphismAlgebras W)
    (hZ : ∀ b ∈ Z, Nonempty (W.p.obj b ≅ CommAlgCat.of k k) → b ∈ S) {M : Crystals W}
    (hM : IsSupportedIn W M.as.as Z) : ZeroOver O M := by
  have h₁ : CutOut W Set.univ {b | Subsingleton (W.p.obj b)} := fun a _ =>
    ⟨∅, fun b φ _ => ⟨by simp, by
      simp [Ideal.eq_top_iff_one, subsingleton_iff_zero_eq_one, eq_comm]⟩⟩
  rw [← Set.univ_inter O]
  refine zeroOver_of_smoothPoints hW h₁ h fun a ha _ hd => ?_
  obtain ⟨L, _, _, g, hg⟩ := exists_extension_forall_homologyVanishes hX M.as.as hM a
    (avoidsPoints_of_cutOut h hZ inferInstance ha.2) (FractionRing (W.p.obj a))
    (IsScalarTower.toAlgHom k (W.p.obj a) (FractionRing (W.p.obj a)))
  obtain ⟨b, m, hb, hm, hv⟩ := exists_hom_of_map (a := a)
    (P := fun {R} f => Nontrivial R ∧ Function.Injective f.hom ∧ ∀ y
      (φ : a ⟶ classicalPointAt y) (ι : R ⟶ W.p.obj (classicalPointAt y)), W.p.map φ = f ≫ ι →
        ∀ n i, ((Prestack.valueTuple W.deRham M.as.as y).obj i).toDGModule.HomologyVanishes n)
    ⟨inferInstance, g.toRingHom.injective.comp (IsFractionRing.injective _ _), hg⟩
  refine ⟨b, m, hb, hm, (isZero_iff_forall_homologyVanishes _).2 fun y n =>
    (homologyVanishes_crystalPullback_iff (pointsTo b) M y n).2 (hv _ (m ≫ pointLiftHom b _ ≫
      eqToHom (classicalPointAt_dgPointsMap (pointsTo b) y).symm) _ (W.p.map_comp _ _) n)⟩

/-- A crystal that vanishes on the open part of a cut-out locus is supported in the rational points
of the closed part. -/
theorem isSupportedIn_of_zeroOver
    (hS : ∀ b ∈ S, Nonempty (W.p.obj b ≅ CommAlgCat.of k k) → ∃ c ∈ Z, Nonempty (b ≅ c))
    {F : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌} (hF : ∀ y, classicalPointAt y ∈ O →
      ∀ (n : ℤ) i, ((Prestack.valueTuple W.deRham F y).obj i).toDGModule.HomologyVanishes n) :
    IsSupportedIn W F Z := by
  intro d y hy hav n
  have := hy.1.isDomain
  have := hy.1.smooth
  have : Algebra.FiniteType k (W.p.obj (classicalPointAt y)) :=
    Algebra.FiniteType.equiv inferInstance (pointAlgebraEquiv W y)
  unfold ValueVanishes
  rw [tupleOf_sectionValue]
  exact hF y (mem_of_avoidsPoints h hS (Kashiwara.isReduced_obj_classicalPointAt y) hav) n

/-- **Supports in rational points are supports in cut-out loci.** -/
theorem isSupportedIn_iff_mem_zeroCrystals
    (hW : ∀ a : W.obj, IsReduced (W.p.obj a) →
      ∃ x : W.obj, Algebra.FiniteType k (W.p.obj x) ∧ Nonempty (x ⟶ a))
    (hX : HasIsomorphismAlgebras W)
    (hZ : ∀ b ∈ Z, Nonempty (W.p.obj b ≅ CommAlgCat.of k k) → b ∈ S)
    (hS : ∀ b ∈ S, Nonempty (W.p.obj b ≅ CommAlgCat.of k k) → ∃ c ∈ Z, Nonempty (b ≅ c))
    {F : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌} :
    IsSupportedIn W F Z ↔ F ∈ zeroCrystals W O :=
  Iff.trans ⟨zeroOver_of_isSupportedIn (M := hoObj F) h hW hX hZ, isSupportedIn_of_zeroOver h hS⟩
    mem_zeroCrystals_iff.symm

end SatakeTheory.MainEquivalence

end
