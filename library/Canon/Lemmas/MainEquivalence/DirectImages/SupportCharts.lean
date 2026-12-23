import Canon.Lemmas.AlgebraicGeometry.ReducedPointLocus
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.PointClosure
import Canon.Lemmas.DerivedGeometry.SchemeStackCover.OpenPoints
import Canon.Lemmas.LanglandsTheory.UnitLocus.Extension

/-!
# Charts near closed subsets

Let `V` be closed in `C`, and let a closed subset of `C` lie in `V`.  Near each point it is the
spectrum of a reduced algebra, closed in an affine chart of `C`.  If an open part of the subset is
immersed, for example as a smooth scheme, then there are such charts for this part.  They restrict
to principal open parts.

## Main results

* `SatakeTheory.MainEquivalence.exists_reducedChart`: reduced algebras.
* `SatakeTheory.MainEquivalence.exists_immersedChart`: immersed parts.
* `SatakeTheory.MainEquivalence.exists_awayChart`: principal open parts.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open LanglandsStatement (testScheme testHom)
open LanglandsTheory

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- The algebra of functions on a principal open part of an affine scheme. -/
abbrev awayAlgebra {B : CommAlgCat.{u} k} (f : B) : CommAlgCat.{u} k := .of k (Localization.Away f)

/-- Restriction of functions to a principal open part. -/
abbrev toAway {B : CommAlgCat.{u} k} (f : B) : B ⟶ awayAlgebra f :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k B (Localization.Away f))

/-- Closed immersions of affine schemes are surjective on functions. -/
theorem surjective_of_isClosedImmersion {P B : CommAlgCat.{u} k} {q : P ⟶ B}
    (h : IsClosedImmersion (testHom q).left) : Function.Surjective q.hom := by
  let f : CommRingCat.of P ⟶ CommRingCat.of B := CommRingCat.ofHom q.hom.toRingHom
  have hf : IsClosedImmersion (Spec.map f) := h
  have h₁ : f = (Scheme.ΓSpecIso _).inv ≫ (Spec.map f).appTop ≫ (Scheme.ΓSpecIso _).hom := by
    simp
  change Function.Surjective f.hom
  rw [h₁]
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).surjective.comp
    ((IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map f)).2.comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).surjective)

variable {T C V Y : Over (Spec (CommRingCat.of k))}

/-- **Charts restrict to principal open parts** of the closed subset. -/
theorem exists_awayChart {P B : CommAlgCat.{u} k} {q : P ⟶ B} (hq : Function.Surjective q.hom)
    (j : testScheme P ⟶ C) [IsOpenImmersion j.left] {M : Set C.left}
    (hM : j.left ⁻¹' M ⊆ Set.range (testHom q).left) (f : B) :
    ∃ (P' : CommAlgCat.{u} k) (q' : P' ⟶ awayAlgebra f) (j' : testScheme P' ⟶ C),
      IsOpenImmersion j'.left ∧ Function.Surjective q'.hom ∧
        testHom q' ≫ j' = testHom (toAway f) ≫ testHom q ≫ j ∧
          j'.left ⁻¹' M ⊆ Set.range (testHom q').left := by
  obtain ⟨g, rfl⟩ := hq f
  let q' : awayAlgebra g ⟶ awayAlgebra (q.hom g) :=
    CommAlgCat.ofHom (Localization.awayMapₐ q.hom g)
  have hg : IsOpenImmersion (testHom (toAway g)).left := inferInstanceAs (IsOpenImmersion
    (Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away g)))))
  have h : toAway g ≫ q' = q ≫ toAway (q.hom g) :=
    CommAlgCat.hom_ext (AlgHom.ext fun r => by simp [q', IsLocalization.Away.map])
  have h' : testHom q' ≫ testHom (toAway g) = testHom (toAway (q.hom g)) ≫ testHom q :=
    ((algSpec (CommRingCat.of k)).map_comp _ _).symm.trans ((congrArg testHom h).trans
      ((algSpec (CommRingCat.of k)).map_comp _ _))
  refine ⟨awayAlgebra g, q', testHom (toAway g) ≫ j, ?_,
    IsLocalization.Away.mapₐ_surjective_of_surjective _ hq, ?_, ?_⟩
  · rw [Over.comp_left]
    infer_instance
  · rw [reassoc_of% h']
  rintro (x : PrimeSpectrum (Localization.Away g)) hx
  obtain ⟨(y : PrimeSpectrum B), hy⟩ := hM (a := (testHom (toAway g)).left x) hx
  have hy' : PrimeSpectrum.comap q.hom.toRingHom y =
    PrimeSpectrum.comap (algebraMap P (Localization.Away g)) x := hy
  have h₁ : y ∈ Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away (q.hom g)))) := by
    rw [PrimeSpectrum.localization_away_comap_range _ (q.hom g)]
    have h₂ : PrimeSpectrum.comap (algebraMap P (Localization.Away g)) x ∈
        PrimeSpectrum.basicOpen g := by
      rw [← SetLike.mem_coe, ← PrimeSpectrum.localization_away_comap_range (Localization.Away g) g]
      exact ⟨x, rfl⟩
    exact (congrArg (· ∈ PrimeSpectrum.basicOpen g) hy').mpr h₂
  obtain ⟨y', rfl⟩ := h₁
  refine ⟨y', PrimeSpectrum.localization_comap_injective (Localization.Away g)
    (Submonoid.powers g) (Eq.trans ?_ hy')⟩
  exact congrArg (fun m : P ⟶ awayAlgebra (q.hom g) => PrimeSpectrum.comap m.hom.toRingHom y') h

variable {a : V ⟶ T} {i : V ⟶ C} [IsClosedImmersion i.left] {K : CommAlgCat.{u} k}

/-- **Closed subsets are locally reduced algebras.** -/
theorem exists_reducedChart [IsAffine C.left] {S : Set V.left} (hS : IsClosed S) [IsDomain K]
    {v : testScheme K ⟶ V} (hv : Set.range v.left ⊆ S) :
    ∃ (P B : CommAlgCat.{u} k) (q : P ⟶ B) (j : testScheme P ⟶ C) (m : testScheme B ⟶ V)
      (t : B ⟶ K), IsOpenImmersion j.left ∧ Function.Surjective q.hom ∧ testHom q ≫ j = m ≫ i ∧
        testHom t ≫ m = v ∧ j.left ⁻¹' (i.left '' S) ⊆ Set.range (testHom q).left ∧
          _root_.IsReduced B ∧ Set.range m.left ⊆ S := by
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).full
  let I := Scheme.IdealSheafData.vanishingIdeal (X := V.left) ⟨S, hS⟩
  let V' : Over (Spec (CommRingCat.of k)) := Over.mk (I.subschemeι ≫ V.hom)
  let b : V' ⟶ V := Over.homMk I.subschemeι rfl
  have hb : IsClosedImmersion b.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have hr : Set.range b.left = S := by
    change Set.range I.subschemeι = S
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hbi : IsClosedImmersion (b ≫ i).left := by
    rw [Over.comp_left]
    infer_instance
  have : IsAffine V'.left := isAffine_of_isAffineHom (b ≫ i).left
  have : AlgebraicGeometry.IsReduced V'.left := Scheme.isReduced_subscheme_vanishingIdeal _
  obtain ⟨P, ⟨e⟩⟩ := UnitLocus.exists_iso_testScheme C
  obtain ⟨B, ⟨e'⟩⟩ := UnitLocus.exists_iso_testScheme V'
  have he : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
  have he' : IsIso e'.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e'.inv))
  obtain ⟨q, hq⟩ := (algSpec (CommRingCat.of k)).map_surjective (e'.inv ≫ b ≫ i ≫ e.hom)
  have : AlgebraicGeometry.IsReduced (testScheme K).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of K)))
  obtain ⟨t, rfl⟩ := exists_lift_over_of_range_subset b v (hv.trans hr.ge)
  obtain ⟨y, hy⟩ := (algSpec (CommRingCat.of k)).map_surjective (t ≫ e'.hom)
  refine ⟨P, B, q.unop, e.inv, e'.inv ≫ b, y.unop, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have he : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
    refine surjective_of_isClosedImmersion ?_
    change IsClosedImmersion ((algSpec (CommRingCat.of k)).map q).left
    rw [hq, Over.comp_left, ← Category.assoc b, Over.comp_left]
    infer_instance
  · change (algSpec (CommRingCat.of k)).map q ≫ _ = _
    simp [hq]
  · change (algSpec (CommRingCat.of k)).map y ≫ _ = _
    simp [hy]
  · rintro c ⟨s, hs, hc⟩
    obtain ⟨s, rfl⟩ := hr.ge hs
    have h₁ : (testHom q.unop).left (e'.hom.left s) = e.hom.left (i.left (b.left s)) :=
      congrArg (fun f : V' ⟶ testScheme P => f.left s)
        (show e'.hom ≫ (algSpec (CommRingCat.of k)).map q = b ≫ i ≫ e.hom by
          rw [hq, e'.hom_inv_id_assoc])
    have h₂ : e.hom.left (e.inv.left c) = c :=
      congrArg (fun f : testScheme P ⟶ testScheme P => f.left c) e.inv_hom_id
    exact ⟨_, h₁.trans ((congrArg e.hom.left hc).trans h₂)⟩
  · have hB : AlgebraicGeometry.IsReduced (testScheme B).left :=
      isReduced_of_isOpenImmersion e'.inv.left
    exact (affine_isReduced_iff (CommRingCat.of B)).1 hB
  · rintro _ ⟨c, rfl⟩
    exact hr.le ⟨e'.inv.left c, rfl⟩

variable {b : Y ⟶ T} {S O : Set T.left}

/-- **Charts near an immersed part of a closed subset.** -/
theorem exists_immersedChart [IsOpenImmersion a.left] [IsImmersion b.left] (hS : IsClosed S)
    (hO : IsOpen O) (hb : Set.range b.left = S ∩ O) (hK : IsField K) {v : testScheme K ⟶ V}
    {y : testScheme K ⟶ Y} (h : v ≫ a = y ≫ b) :
    ∃ (P B : CommAlgCat.{u} k) (q : P ⟶ B) (j : testScheme P ⟶ C) (m : testScheme B ⟶ V)
      (t : B ⟶ K) (l : testScheme B ⟶ Y), IsOpenImmersion j.left ∧ Function.Surjective q.hom ∧
        testHom q ≫ j = m ≫ i ∧ testHom t ≫ m = v ∧
          j.left ⁻¹' (i.left '' (a.left ⁻¹' S)) ⊆ Set.range (testHom q).left ∧
            IsOpenImmersion l.left ∧ m ≫ a = l ≫ b ∧ testHom t ≫ l = y := by
  have := (algSpec.fullyFaithful (R := CommRingCat.of k)).full
  let := hK.toField
  let p : (testScheme K).left := (default : PrimeSpectrum K)
  have hp (p' : (testScheme K).left) : p' = p := Subsingleton.elim (α := PrimeSpectrum K) p' p
  -- the part of the subset in `V`
  have sq := (IsPullback.of_hasPullback a b).map (Over.forget _)
  have h₁ : IsImmersion (pullback.fst a b).left := MorphismProperty.of_isPullback sq.flip ‹_›
  have h₂ : IsOpenImmersion (pullback.snd a b).left := MorphismProperty.of_isPullback sq ‹_›
  -- an affine open part of `C` whose points in `V` lie over `O`
  obtain ⟨W, hW, hWO⟩ := i.left.isClosedEmbedding.isInducing.isOpen_iff.1
    (hO.preimage a.left.continuous)
  have hc : i.left (v.left p) ∈ W := by
    have h₃ : v.left p ∈ a.left ⁻¹' O := by
      have h₄ : a.left (v.left p) = b.left (y.left p) :=
        congrArg (fun f : testScheme K ⟶ T => f.left p) h
      exact (congrArg (· ∈ O) h₄).mpr (hb.le ⟨_, rfl⟩).2
    exact hWO.ge h₃
  obtain ⟨U, hU, hcU, hUW⟩ := exists_isAffineOpen_mem_and_subset (X := C.left) (U := ⟨W, hW⟩) hc
  obtain ⟨P, j, hj, hr⟩ := Scheme.exists_algSpec_range_eq (S := C) hU
  -- the part of the subset in it
  let κ : pullback a b ⟶ C := pullback.fst a b ≫ i
  have hκ : IsImmersion κ.left := by
    rw [Over.comp_left]
    infer_instance
  have sq' := (IsPullback.of_hasPullback κ j).map (Over.forget _)
  have h₃ : IsOpenImmersion (pullback.fst κ j).left := MorphismProperty.of_isPullback sq'.flip hj
  have h₄ : IsImmersion (pullback.snd κ j).left := MorphismProperty.of_isPullback sq' hκ
  have h₅ : Set.range (pullback.snd κ j).left = j.left ⁻¹' (i.left '' (a.left ⁻¹' S)) := by
    ext c
    constructor
    · rintro ⟨c, rfl⟩
      have h₆ : a.left ((pullback.fst a b).left ((pullback.fst κ j).left c)) =
          b.left ((pullback.snd a b).left ((pullback.fst κ j).left c)) :=
        congrArg (fun f : pullback a b ⟶ T => f.left _) pullback.condition
      exact ⟨_, (congrArg (· ∈ S) h₆).mpr (hb.le ⟨_, rfl⟩).1,
        congrArg (fun f : pullback κ j ⟶ C => f.left c) pullback.condition⟩
    · rintro ⟨v', hv', hc'⟩
      have h₆ : v' ∈ a.left ⁻¹' O :=
        hWO.le ((congrArg (· ∈ W) hc').mpr (hUW (hr.le ⟨c, rfl⟩)))
      obtain ⟨y', hy'⟩ := hb.ge ⟨hv', h₆⟩
      obtain ⟨t, ht, -⟩ := Scheme.exists_preimage_of_isPullback sq v' y' hy'.symm
      obtain ⟨t', -, ht'⟩ := Scheme.exists_preimage_of_isPullback sq' t c
        ((congrArg i.left ht).trans hc')
      exact ⟨t', ht'⟩
  have h₆ : IsClosedImmersion (pullback.snd κ j).left := .of_isPreimmersion _ (h₅ ▸
    (i.left.isClosedEmbedding.isClosedMap _ (hS.preimage a.left.continuous)).preimage
      j.left.continuous)
  have : IsAffine (pullback κ j).left := isAffine_of_isAffineHom (pullback.snd κ j).left
  obtain ⟨B, ⟨e⟩⟩ := UnitLocus.exists_iso_testScheme (pullback κ j)
  have he : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
  obtain ⟨q, hq⟩ := (algSpec (CommRingCat.of k)).map_surjective (e.inv ≫ pullback.snd κ j)
  obtain ⟨c, hc, -⟩ := Scheme.existsUnique_algSpec_lift j (v ≫ i) (by
    rintro _ ⟨p', rfl⟩
    exact hr.ge (hp p' ▸ hcU))
  obtain ⟨t, ht⟩ := (algSpec (CommRingCat.of k)).map_surjective
    (pullback.lift (pullback.lift v y h) (testHom c) (by rw [pullback.lift_fst_assoc, hc]) ≫ e.hom)
  refine ⟨P, B, q.unop, j, e.inv ≫ pullback.fst κ j ≫ pullback.fst a b, t.unop,
    e.inv ≫ pullback.fst κ j ≫ pullback.snd a b, hj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine surjective_of_isClosedImmersion ?_
    change IsClosedImmersion ((algSpec (CommRingCat.of k)).map q).left
    rw [hq, Over.comp_left]
    infer_instance
  · change (algSpec (CommRingCat.of k)).map q ≫ j = _
    rw [hq, Category.assoc, Category.assoc, Category.assoc, ← pullback.condition]
  · change (algSpec (CommRingCat.of k)).map t ≫ _ = _
    rw [reassoc_of% ht, e.hom_inv_id_assoc, pullback.lift_fst_assoc, pullback.lift_fst]
  · rw [← h₅]
    rintro _ ⟨c, rfl⟩
    have h₇ : (testHom q.unop).left (e.hom.left c) = (pullback.snd κ j).left c :=
      congrArg (fun f : pullback κ j ⟶ testScheme P => f.left c)
        (show e.hom ≫ (algSpec (CommRingCat.of k)).map q = _ by rw [hq, e.hom_inv_id_assoc])
    exact ⟨_, h₇⟩
  · rw [Over.comp_left, Over.comp_left]
    infer_instance
  · simp [pullback.condition]
  · change (algSpec (CommRingCat.of k)).map t ≫ _ = _
    rw [reassoc_of% ht, e.hom_inv_id_assoc, pullback.lift_fst_assoc, pullback.lift_snd]

end SatakeTheory.MainEquivalence

end
