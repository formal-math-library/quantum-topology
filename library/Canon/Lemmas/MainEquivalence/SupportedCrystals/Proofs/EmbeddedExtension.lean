import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PushSupport
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.DetectedUniversal
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.DiagonalPoints
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.LiftedPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ClopenCrystals
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.PointDetection

/-!
# Extension of crystals along embeddings

The push of a crystal along a universally left adjointable morphism of prestacks in groupoids is
zero over a set of points if the crystal is zero over the inverse image.  So along a morphism that
is fully faithful over reduced algebras every crystal is the pullback of a crystal without values at
the points that do not lift.

## Main results

* `MainEquivalence.zeroOver_of_isUniversalArrowTo`: the support of a push.
* `MainEquivalence.mem_zeroCrystals_pointsOff_of_isUniversalArrowTo`: points that do not lift.
* `MainEquivalence.exists_hoPullback_iso_of_pointsOff`: extension.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement LanglandsTheory
open DerivedGeometry.ClassicalPrestack (deRhamMap restrictPoints restrictPointsι classicalPointAt)
open LanglandsTheory.Kashiwara (zeroCrystals)
open SatakeTheory (HoCrystals)
open SatakeTheory.OneLabel (ZeroOver crystalPullback)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {E P : ClassicalPrestack k}
  {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory}

/-- **The push of a crystal** is zero over the points whose inverse images have only zero values. -/
theorem zeroOver_of_isUniversalArrowTo (hΦ : IsUniversallyLeftAdjointable (deRhamMap Φ))
    {O : Set P.obj} (hO : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ O → b ∈ O) {K : HoCrystals E}
    (hK : ZeroOver (Φ.obj ⁻¹' O) K) {N : HoCrystals P} {η : K ⟶ (crystalPullback Φ).obj N}
    (hη : (crystalPullback Φ).IsUniversalArrowTo η) : ZeroOver O N := by
  let Ψ := restrictPointsι P O hO
  let c := deRhamMap Ψ
  have h₀ : IsZero ((sheafPullback (fibreProduct.fst (deRhamMap Φ) c)).obj K) := by
    refine (isZero_iff_forall_homologyVanishes _).2 fun y n =>
      forall_homologyVanishes_pullback _ K.as.as y n (hK _ ?_ n)
    let q := (dgPointsMap (fibreProduct.toPathReplacement (deRhamMap Φ) c)).app _ y
    have he : (dgPointsMap (deRhamMap Φ)).app _
        ((dgPointsMap (fibreProduct.fst (deRhamMap Φ) c)).app _ y) =
          (dgPointsMap (pathReplacement.proj c)).app _ q := by
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← dgPointsMap_comp,
        ← dgPointsMap_comp, fibreProduct.toPathReplacement_proj]
    obtain ⟨e⟩ := nonempty_edge_pathReplacement_proj c q.1.1
    have h : classicalPointAt ((dgPointsMap (pathReplacement.proj c)).app _ q) ∈ O :=
      hO (nerve.homEquiv (e.map (ClassicalPrestack.deRhamPoints P)))
        (classicalPointAt ((dgPointsMap (fibreProduct.snd (𝟙 _) c)).app _ q)).property
    rw [← he, classicalPointAt_dgPointsMap] at h
    exact h
  have hN : IsZero ((sheafPullback (pathReplacement.proj c)).obj N) := by
    obtain ⟨o, ho⟩ := (isStableCategory_qcoh (pathReplacement c)).exists_zero
    have := (isStableCategory_qcoh (pathReplacement c)).quasicategory
    exact isZero_of_isUniversalArrowTo (hΦ.isKeptUniversal_proj η hη c) h₀
      (InfinityCat.isZero_hoObj ho)
  have hN' : IsZero ((crystalPullback Ψ).obj N) := by
    have e : sheafPullback (pathReplacement.proj c) ⋙ sheafPullback (pathReplacement.incl c) =
        crystalPullback Ψ := by
      rw [← sheafPullback_comp, pathReplacement.incl_proj]
    exact Functor.congr_obj e N ▸
      SatakeTheory.Tori.isZero_obj_sheafPullback (pathReplacement.incl c) hN
  exact fun y hy => SatakeTheory.OneLabel.zeroOver_of_isZero_crystalPullback hN' y ⟨⟨_, hy⟩, rfl⟩

/-- **The push of a crystal is zero at the points that do not lift.** -/
theorem mem_zeroCrystals_pointsOff_of_isUniversalArrowTo
    (hΦ : IsUniversallyLeftAdjointable (deRhamMap Φ)) {K : HoCrystals E} {N : HoCrystals P}
    {η : K ⟶ (crystalPullback Φ).obj N} (hη : (crystalPullback Φ).IsUniversalArrowTo η) :
    N.as.as ∈ zeroCrystals P (pointsOff Φ) := by
  have hO : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ pointsOff Φ → b ∈ pointsOff Φ :=
    fun f ha c hc => ⟨fun g => (ha c hc).false (f ≫ g)⟩
  refine SatakeTheory.OneLabel.mem_zeroCrystals_iff.2 (zeroOver_of_isUniversalArrowTo hΦ hO ?_ hη)
  -- points whose images do not lift lie over the zero algebra
  let Ψ := restrictPointsι E (Φ.obj ⁻¹' pointsOff Φ) fun f => hO (Φ.map f)
  have hV (v : (restrictPoints E (Φ.obj ⁻¹' pointsOff Φ) fun f => hO (Φ.map f)).obj)
      (p : PrimeSpectrum (E.p.obj v.obj)) : False := by
    obtain ⟨b, φ, hφ⟩ := E.exists_lift v.obj
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (E.p.obj v.obj) p.asIdeal.ResidueField))
    have hb : IsField (E.p.obj b) := by
      rw [IsHomLift.codomain_eq E.p (CommAlgCat.ofHom
        (IsScalarTower.toAlgHom k (E.p.obj v.obj) p.asIdeal.ResidueField)) φ]
      exact Field.toIsField _
    exact (v.property b hb).false (Φ.map φ)
  have h : IsZero ((crystalPullback Ψ).obj K) :=
    SatakeTheory.Tori.isZero_obj_of_holdsSmoothLocally Ψ (D := fun _ => True)
      (fun v p => (hV v p).elim) fun v _ hv =>
        have : Nontrivial (E.p.obj v.obj) := hv
        (hV v (Classical.arbitrary _)).elim
  exact fun y hy => SatakeTheory.OneLabel.zeroOver_of_isZero_crystalPullback h y ⟨⟨_, hy⟩, rfl⟩

/-- **Every crystal extends by zero** along an embedding. -/
theorem exists_hoPullback_iso_of_pointsOff
    (hff : ∀ a b : E.obj, IsReduced (E.p.obj b) →
      Function.Bijective (Φ.map : (a ⟶ b) → (Φ.obj a ⟶ Φ.obj b)))
    (hΦ : IsUniversallyLeftAdjointable (deRhamMap Φ)) (K : HoCrystals E) : ∃ M : HoCrystals P,
      M.as.as ∈ zeroCrystals P (pointsOff Φ) ∧ Nonempty ((hoPullback Φ).obj M ≅ K) := by
  obtain ⟨N, η, hη, -⟩ := hΦ.exists_isKeptUniversal (isEquivalence_toAnimated k) K
  have : IsIso η := by
    have := isIso_of_isUniversalArrowTo_id (G := sheafPullback (𝟙 E.deRham)) (sheafPullback_id _)
      (SatakeTheory.isKeptUniversal_of_lift hΦ rfl (isPointwiseEquivalence_diagonal hff) hη)
    have : IsIso ((sheafPullback (𝟙 E.deRham)).map η) := IsIso.of_isIso_comp_right _ (eqToHom
      (Functor.congr_obj (sheafPullback_square (rfl : 𝟙 _ ≫ deRhamMap Φ = 𝟙 _ ≫ deRhamMap Φ)) N))
    exact (NatIso.isIso_map_iff (eqToIso (sheafPullback_id E.deRham)) η).1 this
  exact ⟨N, mem_zeroCrystals_pointsOff_of_isUniversalArrowTo hΦ hη, ⟨(asIso η).symm⟩⟩

end MainEquivalence

end
