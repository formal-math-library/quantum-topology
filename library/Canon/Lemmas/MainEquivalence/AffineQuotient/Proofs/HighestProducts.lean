import Canon.ClassicalLanglands.Representation.HighestWeight.Proofs
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.NonzeroSteps
import Canon.Lemmas.MainEquivalence.CasselmanShalika.DualRepresentations
import Canon.Lemmas.MainEquivalence.HighestParts.ExchangeFlip
import Canon.Lemmas.FurtherProofs.MooreTachikawa.HighestSummand
import Canon.Lemmas.SatakeCategory.Semisimple

/-!
# The highest part of a product of irreducible representations

The product of irreducible representations of highest weights `l` and `l'` is the sum of the
irreducible representation of highest weight `l + l'` and irreducible representations of smaller
highest weights. So the projection to the first summand is bijective on maps to an object without
maps from the others, after any additive functor.

## Main results

* `MainEquivalence.bijective_map_comp_of_additive`: functors on representations.
* `MainEquivalence.bijective_map_comp_of_isHighestWeight`: functors on sheaves on the classifying
  stack.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory SSet InfinityCat DerivedGeometry HopfAlgebra
  LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor FurtherProofs.MooreTachikawa

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H Hd Λ : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing Hd] [HopfAlgebra k Hd]
  [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}

section Representations

variable (hH : IsReductive k H) (hHd : IsReductive k Hd) (hdual : P.IsDual Pd)
  {U U' W : FDComod.{u, u} k Hd} [Simple U] [Simple U'] {l l' : Module.Dual ℤ Λ}
  (hl : Pd.IsHighestWeight U l) (hl' : Pd.IsHighestWeight U' l')
  (hW : Pd.IsHighestWeight W (l + l')) {p : U ⊗ U' ⟶ W}

include hH hHd hdual hl hl' hW

/-- The irreducible representations in a product that the projection to the highest part kills have
smaller highest weights. -/
theorem dominanceLE_of_comp_eq_zero {s : W ⟶ U ⊗ U'} (hs : s ≫ p = 𝟙 W) {V : FDComod.{u, u} k Hd}
    [Simple V] {ν : Module.Dual ℤ Λ} (hV : Pd.IsHighestWeight V ν) {i : V ⟶ U ⊗ U'} (hi : i ≠ 0)
    (hip : i ≫ p = 0) :
    P.DominanceLE ν.toAddMonoidHom (l + l').toAddMonoidHom ∧ ν ≠ l + l' := by
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨_, _, _, _, -, -, hRd⟩ := id hdual
  obtain ⟨-, _, _, _, _, ⟨F⟩⟩ := SatakeCategory.exists_rootDecomposition_pinning hHd hRd
  obtain ⟨_, T, -, -, hT⟩ := F.exists_triangularFrame_borelLie (P := Pd.toBorelTorus)
  obtain ⟨_, _, _, _, -, -, -, -, _, hev, -, -, -, hb, hpos⟩ := P.toBorelTorus.exists_cellDatum hH
  obtain ⟨u, hu, hu0⟩ := (BorelTorus.isHighestWeight_iff hT).1 hl
  obtain ⟨u', hu', hu0'⟩ := (BorelTorus.isHighestWeight_iff hT).1 hl'
  obtain ⟨w, hw, hw0⟩ := (BorelTorus.isHighestWeight_iff hT).1 hW
  obtain ⟨v, hv, hv0⟩ := (BorelTorus.isHighestWeight_iff hT).1 hV
  have := mono_of_nonzero_from_simple hi
  have hiv := SatakeCategory.map_mem_weightSpace Pd.torus i hv.mem
  have hiv0 : FDComod.Hom.toLinearMap i v ≠ 0 := fun h ↦
    hv0 (FDComod.injective_of_mono i (h.trans (map_zero _).symm))
  constructor
  · obtain ⟨χ, χ', hχ, hχ', rfl⟩ := SatakeCategory.exists_add_eq_of_weightSpace_tensorObj Pd.torus
      ((Submodule.ne_bot_iff _).2 ⟨_, hiv, hiv0⟩)
    have h := add_mem (hdual.sub_mem_corootCone hH hev hb hHd hl hχ)
      (hdual.sub_mem_corootCone hH hev hb hHd hl' hχ')
    rw [← add_sub_add_comm] at h
    exact (BorelTorus.dominanceLE_iff hev hb hpos).2 h
  · rintro rfl
    -- both vectors lie on the line of highest weight
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (weightSpace_tensorObj_le_span hu hu0 hu' hu0' hiv)
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 (weightSpace_tensorObj_le_span hu hu0 hu' hu0'
      (SatakeCategory.map_mem_weightSpace Pd.torus s hw.mem))
    have h₁ := congrArg (FDComod.Hom.toLinearMap p) hc
    have h₂ := congrArg (FDComod.Hom.toLinearMap p) hd
    rw [map_smul, ← LinearMap.comp_apply, ← FDComod.toLinearMap_comp] at h₁ h₂
    rw [hip] at h₁
    rw [hs] at h₂
    have hc0 : c ≠ 0 := fun h ↦ hiv0 (by rw [← hc, h, zero_smul])
    rw [(smul_eq_zero.1 h₁).resolve_left hc0, smul_zero] at h₂
    exact hw0 h₂.symm

/-- **The projection to the highest part of a product.** An additive functor takes it to a map that
is bijective on maps to an object without maps from the smaller parts. -/
theorem bijective_map_comp_of_additive [Simple W] (hp : p ≠ 0) {𝒞 : Type*} [Category* 𝒞]
    [Preadditive 𝒞] (F : FDComod.{u, u} k Hd ⥤ 𝒞) [F.Additive] {T : 𝒞}
    (hT : ∀ (V : FDComod.{u, u} k Hd) [Simple V] (ν : Module.Dual ℤ Λ), Pd.IsHighestWeight V ν →
      P.DominanceLE ν.toAddMonoidHom (l + l').toAddMonoidHom → ν ≠ l + l' →
        ∀ f : F.obj V ⟶ T, f = 0) :
    Function.Bijective fun f : F.obj W ⟶ T ↦ F.map p ≫ f := by
  have := epi_of_nonzero_to_simple hp
  obtain ⟨r, hr⟩ := SatakeCategory.exists_retraction_of_isActSemisimple (hHd.isActSemisimple _)
    (kernel.ι p)
  let s := Abelian.epiDesc p (𝟙 _ - r ≫ kernel.ι p) (by simp [reassoc_of% hr])
  have hs : p ≫ s = 𝟙 _ - r ≫ kernel.ι p := Abelian.comp_epiDesc p _ _
  have hsp : s ≫ p = 𝟙 _ := by
    rw [← cancel_epi p, reassoc_of% hs]
    simp
  have hk (h : F.obj (U ⊗ U') ⟶ T) : F.map (kernel.ι p) ≫ h = 0 := by
    obtain ⟨n, S, g, f, hS, hgf⟩ := (hHd.isActSemisimple (kernel p)).exists_sum_eq_id
    have hid : ∑ j, g j ≫ f j = 𝟙 _ := FDComod.hom_ext (LinearMap.ext fun v ↦ by
      rw [FDComod.toLinearMap_sum, LinearMap.sum_apply]
      exact hgf v)
    rw [← Category.id_comp (kernel.ι p), ← hid, Preadditive.sum_comp, F.map_sum,
      Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have := hS j
    by_cases h₀ : f j ≫ kernel.ι p = 0
    · rw [Category.assoc, h₀, comp_zero, F.map_zero, zero_comp]
    · obtain ⟨ν, hν, -⟩ := ((representationsOfReductiveGroups_proved k Hd _ hHd
        Pd.toBorelTorus).2.1 (S j) this).2.1
      obtain ⟨h₁, h₂⟩ :=
        dominanceLE_of_comp_eq_zero hH hHd hdual hl hl' hW hsp hν h₀ (by simp)
      rw [Category.assoc, F.map_comp, Category.assoc, hT (S j) ν hν h₁ h₂ (_ ≫ h), comp_zero]
  refine ⟨fun f f' h ↦ ?_, fun h ↦ ⟨F.map s ≫ h, ?_⟩⟩
  · simpa [← F.map_comp_assoc, hsp] using congr(F.map s ≫ $h)
  · simp [← F.map_comp_assoc, hs, hk]

end Representations

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] preadditiveColours hasZeroObjectColours

/-- **The projection to the highest part of a product.** An additive functor takes it to a map that
is bijective on maps to an object without maps from the smaller parts. -/
theorem bijective_map_comp_of_isHighestWeight (hH : IsReductive k H) (hHd : IsReductive k Hd)
    (hdual : P.IsDual Pd) {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
    (hη : IsClassifyingStack k Hd η) {U U' W : FDComod.{u, u} k Hd} [Simple U] [Simple U']
    [Simple W] {l l' : Module.Dual ℤ Λ} (hl : Pd.IsHighestWeight U l)
    (hl' : Pd.IsHighestWeight U' l') (hW : Pd.IsHighestWeight W (l + l'))
    {A A' B : ColoursQCoh hm BG} (hA : IsRepresentationClass η (degreeZero U) (toSkeleton A))
    (hA' : IsRepresentationClass η (degreeZero U') (toSkeleton A'))
    (hB : IsRepresentationClass η (degreeZero W) (toSkeleton B)) {p : A ⊗ A' ⟶ B} (hp : p ≠ 0)
    {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] (G : ColoursQCoh hm BG ⥤ 𝒞) [G.Additive] {T : 𝒞}
    (hT : ∀ (V : FDComod.{u, u} k Hd) [Simple V] (ν : Module.Dual ℤ Λ), Pd.IsHighestWeight V ν →
      P.DominanceLE ν.toAddMonoidHom (l + l').toAddMonoidHom → ν ≠ l + l' → ∀ C : ColoursQCoh hm BG,
        IsRepresentationClass η (degreeZero V) (toSkeleton C) → ∀ f : G.obj C ⟶ T, f = 0) :
    Function.Bijective fun f : G.obj B ⟶ T ↦ G.map p ≫ f := by
  obtain ⟨Φ, _, _, hΦ⟩ : ∃ Φ : FDComod.{u, u} k Hd ⥤ ColoursQCoh hm BG, Φ.Full ∧ Φ.Additive ∧
      ∀ V E, IsRepresentationClass η (degreeZero V) (toSkeleton E) → Nonempty (Φ.obj V ≅ E) := by
    obtain ⟨Ψ, _, _, -, _, hΨ⟩ := exists_representationColours (hm := hm) hη
    have : Ψ.Additive := additive_of_preservesCoproducts.{u}
    have : (toComod k Hd).Additive := ⟨rfl⟩
    have : (toComod k Hd).Full := ⟨fun g ↦ ⟨FDComod.ofHom g.1 g.2, rfl⟩⟩
    exact ⟨toComod k Hd ⋙ Ψ, inferInstance, inferInstance, fun V ↦ hΨ V.toComod⟩
  obtain ⟨c, hc, -, hmul⟩ := exists_isRepresentationClass hη
  obtain ⟨e⟩ := hΦ (U ⊗ U') (A ⊗ A') (by
    rw [Skeleton.toSkeleton_tensorObj, hA.unique hη (hc _), hA'.unique hη (hc _),
      ← hmul _ _ (degreeZero (U ⊗ U'))
        (nonempty_tensorPoint_iso rfl rfl rfl (LinearEquiv.refl k _) fun _ _ ↦ rfl)]
    exact hc _)
  obtain ⟨e'⟩ := hΦ W B hB
  obtain ⟨g, hg⟩ := Φ.map_surjective (e.hom ≫ p ≫ e'.inv)
  have hg₀ : g ≠ 0 := fun h ↦ hp (by
    rw [h, Φ.map_zero] at hg
    simpa using congr(e.inv ≫ $hg ≫ e'.hom).symm)
  have h := bijective_map_comp_of_additive hH hHd hdual hl hl' hW hg₀ (Φ ⋙ G) (T := T)
    fun V _ ν hν h₁ h₂ ↦ hT V ν hν h₁ h₂ (Φ.obj V) (by
      obtain ⟨C, hC⟩ : ∃ C : ColoursQCoh hm BG, toSkeleton C = c (degreeZero V) :=
        Quotient.exists_rep _
      obtain ⟨i⟩ := hΦ V C (hC ▸ hc _)
      rw [toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩, hC]
      exact hc _)
  convert (G.mapIso e).homFromEquiv.bijective.comp
    (h.comp (G.mapIso e').symm.homFromEquiv.bijective) using 1
  funext f
  simp [hg]

end MainEquivalence

end
