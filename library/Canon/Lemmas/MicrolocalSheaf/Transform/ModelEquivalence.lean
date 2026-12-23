/-
The slice equivalence for a fragment on the model space.
-/
import Canon.Lemmas.MicrolocalSheaf.Assembly.PropagationTimeGraph
import Canon.Lemmas.MicrolocalSheaf.Transform.ClassRelation
import Canon.Lemmas.MicrolocalSheaf.Transform.ParameterChange
import Canon.Lemmas.MicrolocalSheaf.Transform.UnitComposite

/-!
# The slice equivalence of a fragment on the model space

Let `A` be a fragment on `E` that is the identity at time zero and `σ` a linear time on the
parameters. The two quantisations at the time `σ` are inverse equivalences up to shift between the
class of an admissible set and that of its image: a composite of the two with the time as a
parameter commutes with inverse image along graphs of times, which are equivalences by
propagation, and is a shift at time zero, the quantisation of the unit profile being one. Hence
inverse image along the graph of `σ` is an equivalence from the class of a lift to the class of the
slice.

## Main statements

* `MicrolocalSheaf.Transform.isEquivalenceOn_timeGraph_fragment`.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Set TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace CategoryTheory.Functor

variable {C D T : Type*} [Category C] [Category D] [Category T] [HasShift C ℤ] [HasShift D ℤ]
  {F : C ⥤ D} [F.CommShift ℤ] {P : ObjectProperty C} {Q : ObjectProperty D} {W : ObjectProperty T}

/-- Two functors between classes whose composites both ways are equivalences of the classes are
equivalences. -/
theorem IsEquivalenceOn.of_compositions {G : D ⥤ C} [G.CommShift ℤ]
    (hF : ∀ X, P X → Q (F.obj X)) (hG : ∀ Y, Q Y → P (G.obj Y))
    (h₁ : (F ⋙ G).IsEquivalenceOn P P) (h₂ : (G ⋙ F).IsEquivalenceOn Q Q) :
    F.IsEquivalenceOn P Q where
  mapsTo := hF
  isHomBijective X Y hX hY m := by
    have hb := h₁.isHomBijective X Y hX hY m
    have hb' : Function.Bijective
        ((G ⋙ F).map : (F.obj (X⟦m⟧) ⟶ F.obj Y) → _) :=
      ((G ⋙ F).map_bijective_iff_of_iso ((F.commShiftIso m).app X).symm (Iso.refl _)).1
        (h₂.isHomBijective _ _ (hF X hX) (hF Y hY) m)
    refine ⟨fun f f' e => hb.1 (congrArg G.map e), fun g => ?_⟩
    obtain ⟨f, hf⟩ := hb.2 (G.map g)
    exact ⟨f, hb'.1 (congrArg F.map hf)⟩
  exists_obj Y hY := by
    obtain ⟨Y', hY', ⟨e⟩⟩ := h₂.exists_obj Y hY
    exact ⟨G.obj Y', hG Y' hY', ⟨e⟩⟩

/-- The first factor of an equivalence is one if the second is. -/
theorem IsEquivalenceOn.of_comp_left {H : D ⥤ T} (hF : ∀ X, P X → Q (F.obj X))
    (h : (F ⋙ H).IsEquivalenceOn P W) (h' : H.IsEquivalenceOn Q W) : F.IsEquivalenceOn P Q where
  mapsTo := hF
  isHomBijective X Y hX hY :=
    (h.isHomBijective X Y hX hY).of_comp (h'.isHomBijective _ _ (hF X hX) (hF Y hY))
  exists_obj Y hY := by
    obtain ⟨X, hX, ⟨e⟩⟩ := h.exists_obj _ (h'.mapsTo Y hY)
    have hXY := (h'.isHomBijective _ _ (hF X hX) hY).map_bijective
    have hYX := (h'.isHomBijective _ _ hY (hF X hX)).map_bijective
    obtain ⟨f, hf⟩ := hXY.2 e.hom
    obtain ⟨g, hg⟩ := hYX.2 e.inv
    refine ⟨X, hX, ⟨⟨f, g, ?_, ?_⟩⟩⟩
    · refine (h'.isHomBijective _ _ (hF X hX) (hF X hX)).map_bijective.1 ?_
      rw [H.map_comp, hf, hg, H.map_id]
      exact e.hom_inv_id
    · refine (h'.isHomBijective _ _ hY hY).map_bijective.1 ?_
      rw [H.map_comp, hf, hg, H.map_id]
      exact e.inv_hom_id

end CategoryTheory.Functor

namespace MicrolocalSheaf

section Shift

variable {k : Type u} [Ring k] {X : TopCat.{u}}
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- A shift keeps stalks bounded. -/
theorem HasBoundedStalks.shift {F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)}
    (h : HasBoundedStalks F) (n : ℤ) : HasBoundedStalks (F⟦n⟧) := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨a - n, b - n, fun y i hi => (hab y (n + i) (by omega)).of_iso
    ((moduleStalk k y).mapIso
      (((DerivedCategory.homologyFunctor _ 0).shiftIso n i (n + i) rfl).app F))⟩

end Shift

section Plus

variable {k : Type u} [Ring k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The bounded below objects in a class. -/
abbrev plusClass (Γ : Set (Manifold.CotangentBundle I M)) :
    ObjectProperty (DPlus k (TopCat.of M)) :=
  fun F => microClass I Γ (DerivedCategory.Plus.ι.obj F)

instance (Γ : Set (Manifold.CotangentBundle I M)) :
    (plusClass (k := k) I Γ).IsClosedUnderIsomorphisms where
  of_iso e h := (microClass I Γ).prop_of_iso (DerivedCategory.Plus.ι.mapIso e) h

/-- A class is closed under shifts. -/
theorem plusClass_shift {Γ : Set (Manifold.CotangentBundle I M)} {F : DPlus k (TopCat.of M)}
    (h : plusClass I Γ F) (n : ℤ) : plusClass I Γ (F⟦n⟧) :=
  (microClass I Γ).prop_of_iso ((DerivedCategory.Plus.ι.commShiftIso n).app F).symm
    ⟨h.1.shift n, (microSupport_shift (I := I) (F := DerivedCategory.Plus.ι.obj F) n).subset.trans h.2⟩

/-- A shift is an equivalence of a class with itself. -/
theorem isEquivalenceOn_shiftFunctor (Γ : Set (Manifold.CotangentBundle I M)) (n : ℤ) :
    (shiftFunctor (DPlus k (TopCat.of M)) n).IsEquivalenceOn (plusClass I Γ) (plusClass I Γ) where
  mapsTo _ h := plusClass_shift I h n
  isHomBijective _ _ _ _ _ := ⟨Functor.map_injective _, Functor.map_surjective _⟩
  exists_obj Y hY := ⟨Y⟦-n⟧, plusClass_shift I hY (-n),
    ⟨(shiftEquiv (DPlus k (TopCat.of M)) n).counitIso.app Y⟩⟩

/-- The bounded below objects in a class are all of them. -/
theorem isEquivalenceOn_plusι (Γ : Set (Manifold.CotangentBundle I M)) :
    DerivedCategory.Plus.ι.IsEquivalenceOn (plusClass (k := k) I Γ) (microClass I Γ) where
  mapsTo _ h := h
  isHomBijective _ _ _ _ _ := ⟨Functor.map_injective _, Functor.map_surjective _⟩
  exists_obj Y hY := by
    obtain ⟨G, ⟨e⟩⟩ := hY.1.exists_plus
    exact ⟨G, (microClass I Γ).prop_of_iso e.symm hY, ⟨e⟩⟩

/-- Bounded below inverse image followed by the inclusion is inverse image. -/
def inverseImagePlusιIso {X Y : TopCat.{u}} (f : X ⟶ Y) :
    inverseImagePlus k f ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ derivedPullback k f :=
  Iso.refl _

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]
  {N : Type u} [TopologicalSpace N] [ChartedSpace H₂ N] [IsManifold I₂ 1 N]
  {f : TopCat.of M ⟶ TopCat.of N} {Γ : Set (Manifold.CotangentBundle I M)}
  {Δ : Set (Manifold.CotangentBundle I₂ N)}

/-- An equivalence of classes by inverse image restricts to bounded below objects. -/
theorem isEquivalenceOn_inverseImagePlus
    (h : (derivedPullback k f).IsEquivalenceOn (microClass I₂ Δ) (microClass I Γ)) :
    (inverseImagePlus k f).IsEquivalenceOn (plusClass I₂ Δ) (plusClass I Γ) :=
  Functor.IsEquivalenceOn.of_comp_left (fun _ hX => h.mapsTo _ hX)
    (((isEquivalenceOn_plusι I₂ Δ).comp h).congr (inverseImagePlusιIso f).symm)
    (isEquivalenceOn_plusι I Γ)

/-- An equivalence of bounded below classes by inverse image is one of classes. -/
theorem isEquivalenceOn_derivedPullback
    (h : (inverseImagePlus k f).IsEquivalenceOn (plusClass I₂ Δ) (plusClass I Γ)) :
    (derivedPullback k f).IsEquivalenceOn (microClass I₂ Δ) (microClass I Γ) :=
  (isEquivalenceOn_plusι I₂ Δ).of_comp_right
    ((h.comp (isEquivalenceOn_plusι I Γ)).congr (inverseImagePlusιIso f))

end Plus

section Families

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {A A' : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M}
  {B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P))}

omit [FiniteDimensional ℝ E] in
/-- Lifts of an admissible set only depend on the family at non-zero covectors. -/
theorem familyLift_congr (hB : IsAdmissible B)
    (h : ∀ t, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), A (t, q) = A' (t, q)) :
    familyLift A B = familyLift A' B := by
  have hA : ∀ q ∈ B, ∀ t, A (t, basePart q) = A' (t, basePart q) := fun q hq t =>
    h t _ (hB q hq)
  have hc : ∀ q ∈ B, ∀ t, timeCovariable A (t, basePart q) = timeCovariable A' (t, basePart q) :=
    fun q hq t => timeCovariable_congr (Filter.Eventually.of_forall fun s => hA q hq s)
  ext Q
  constructor <;> rintro ⟨q, hq, t, h₁, h₂⟩ <;> refine ⟨q, hq, t, ?_, ?_⟩
  · rwa [hA q hq t] at h₁
  · rwa [hA q hq t, hc q hq t] at h₂
  · rwa [← hA q hq t] at h₁
  · rwa [← hA q hq t, ← hc q hq t] at h₂

end Families

namespace Transform

variable {R : Type u} [Ring R]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The projection and its graphs, as changes of parameters. -/
abbrev graphParam (σ : P →L[ℝ] ℝ) : C(P, P × ℝ) :=
  ⟨fun p => (p, σ p), by fun_prop⟩

/-- The profile of a fragment read at a linear time. -/
abbrev timeProfile (a : ChartFragment ℝ E E) (σ : P →L[ℝ] ℝ) : C(P × E × E, ℝ) :=
  ⟨fun v => a.profile (σ v.1, v.2), a.isSmallProfile.smooth.continuous.comp (by fun_prop)⟩

omit [FiniteDimensional ℝ P] in
/-- The profile at a time is at most one. -/
theorem timeProfile_le_one (a : ChartFragment ℝ E E) (σ : P →L[ℝ] ℝ) (v : P × E × E) :
    timeProfile a σ v ≤ 1 :=
  ((le_abs_self _).trans (a.isSmallProfile.abs_le _)).trans (by norm_num)

variable {a : ChartFragment ℝ E E} (ha : a.chart = .refl E)
  (h0 : ∀ x w, a.profile (0, x, w) = 0)

section AnyModel

variable {n : ℤ}
  (hunit : Nonempty (quantization R (0 : C(P × E × E, ℝ)) ≅ shiftFunctor (DPlus R (base E P)) n))

variable {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ P H'} [I'.Boundaryless]
  [ChartedSpace H' P] [IsManifold I' 1 P]
  (hI : ∀ G : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} R) (base E P)),
    microSupport (𝓘(ℝ, E).prod I') G = microSupport 𝓘(ℝ, E × P) G)
  (hI₁ : ∀ G : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} R) (base E (P × ℝ))),
    microSupport (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) G = microSupport 𝓘(ℝ, E × P × ℝ) G)

/-- Propagation: inverse image along the graph of a linear time is an equivalence from the class of
a constant lift. -/
theorem isEquivalenceOn_graph (σ : P →L[ℝ] ℝ)
    (B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (E × P))) :
    (inverseImagePlus R (paramMap (E := E) (graphParam σ))).IsEquivalenceOn
      (plusClass (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (familyLift Prod.snd B))
      (plusClass (𝓘(ℝ, E).prod I') B) := by
  refine isEquivalenceOn_inverseImagePlus _ _ ?_
  have h₁ := (isSmoothOpenEmbedding_lineAssoc (E := E) (M := E) (I' := I') (P := P)).isEquivalenceOn
    (k := R) (fun z => ⟨((z.1, z.2.1), z.2.2), rfl⟩) (familyLift Prod.snd B)
  rw [restrictCovectors_lineAssoc] at h₁
  exact (h₁.comp (isEquivalenceOn_lineGraph (k := R)
    (⟨fun z => σ z.2, by fun_prop⟩ : C(E × P, ℝ)) B)).congr (derivedPullbackCompIso _ _)

include ha hI₁ in
omit [HasDerivedCategory.{w'} (ModuleCat.{u} R)] in
/-- The quantisations with the time as a parameter between the classes of constant lifts and
lifts. -/
theorem plusClass_lift {B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (E × P))}
    (hB : IsAdmissible B) {F : DPlus R (base E (P × ℝ))} :
    (plusClass (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (familyLift Prod.snd B) F →
      plusClass (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (familyLift a.toMap B)
        ((quantization R (timeProfile a (ContinuousLinearMap.snd ℝ P ℝ))).obj F)) ∧
    (plusClass (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (familyLift a.toMap B) F →
      plusClass (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (familyLift Prod.snd B)
        ((inverseQuantization R (timeProfile a (ContinuousLinearMap.snd ℝ P ℝ))).obj F)) ∧
    (plusClass (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (familyLift Prod.snd B) F →
      plusClass (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (familyLift a.invMap B)
        ((inverseQuantization R (timeProfile a (ContinuousLinearMap.snd ℝ P ℝ))).obj F)) ∧
    (plusClass (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (familyLift a.invMap B) F →
      plusClass (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (familyLift Prod.snd B)
        ((quantization R (timeProfile a (ContinuousLinearMap.snd ℝ P ℝ))).obj F)) := by
  have e : familySlice a.toMap (Prod.snd : P × ℝ → ℝ) (familyLift Prod.snd B) =
      familyLift a.toMap B :=
    familySlice_familyLift a.isCotangentFamily_toMap (isCotangentFamily_snd ℝ E E) hB
  have e' : familySlice a.toMap (Prod.snd : P × ℝ → ℝ) (familyLift a.invMap B) =
      familyLift Prod.snd B :=
    (familySlice_familyLift a.isCotangentFamily_toMap a.isCotangentFamily_invMap hB).trans
      (familyLift_congr hB fun _ _ hq => a.toMap_invMap hq)
  have hψ : ∀ v, timeProfile a (ContinuousLinearMap.snd ℝ P ℝ) v =
      a.profile ((ContinuousLinearMap.snd ℝ P ℝ) v.1, v.2) := fun _ => rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [← e]
    exact microClass_quantization_of_model (P := P × ℝ) ha hI₁ (hB.familyLift fun _ _ h => h)
      (σ := ContinuousLinearMap.snd ℝ P ℝ) (fun _ => mfderiv_snd) hψ h
  · rw [← e] at h
    exact microClass_inverseQuantization_of_model (P := P × ℝ) ha hI₁
      (hB.familyLift fun _ _ h => h) (σ := ContinuousLinearMap.snd ℝ P ℝ)
      (fun _ => mfderiv_snd) hψ h
  · rw [← e'] at h
    exact microClass_inverseQuantization_of_model (P := P × ℝ) ha hI₁
      (hB.familyLift fun t q hq => a.isCotangentFamily_invMap.mapsTo t (mem_univ t) q hq)
      (σ := ContinuousLinearMap.snd ℝ P ℝ) (fun _ => mfderiv_snd) hψ h
  · rw [← e']
    exact microClass_quantization_of_model (P := P × ℝ) ha hI₁
      (hB.familyLift fun t q hq => a.isCotangentFamily_invMap.mapsTo t (mem_univ t) q hq)
      (σ := ContinuousLinearMap.snd ℝ P ℝ) (fun _ => mfderiv_snd) hψ h

include h0 hunit in
/-- A composite of the two quantisations with the time as a parameter that maps the class of a
constant lift to itself gives an equivalence at each time. -/
theorem isEquivalenceOn_atTime_of_mapsTo
    (B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (E × P))) (σ : P →L[ℝ] ℝ)
    (Φ : DPlus R (base E (P × ℝ)) ⥤ DPlus R (base E (P × ℝ))) [Φ.CommShift ℤ]
    (φ : C(P × E × E, ℝ) → (DPlus R (base E P) ⥤ DPlus R (base E P)))
    (hφ : φ 0 = quantization R 0 ⋙ quantization R 0)
    (hΦ : ∀ τ : P →L[ℝ] ℝ, Nonempty (Φ ⋙ inverseImagePlus R (paramMap (E := E) (graphParam τ)) ≅
      inverseImagePlus R (paramMap (E := E) (graphParam τ)) ⋙ φ (timeProfile a τ)))
    (hmaps : ∀ F, plusClass (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (familyLift Prod.snd B) F →
      plusClass (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (familyLift Prod.snd B) (Φ.obj F)) :
    (φ (timeProfile a σ)).IsEquivalenceOn (plusClass (𝓘(ℝ, E).prod I') B)
      (plusClass (𝓘(ℝ, E).prod I') B) := by
  obtain ⟨u⟩ := hunit
  have h₀ : timeProfile a (0 : P →L[ℝ] ℝ) = 0 := ContinuousMap.ext fun v => h0 _ _
  have hshift : (φ (timeProfile a (0 : P →L[ℝ] ℝ))).IsEquivalenceOn (plusClass (𝓘(ℝ, E).prod I') B)
      (plusClass (𝓘(ℝ, E).prod I') B) := by
    rw [h₀, hφ]
    exact (isEquivalenceOn_shiftFunctor _ B n).congr u.symm |>.comp
      ((isEquivalenceOn_shiftFunctor _ B n).congr u.symm)
  obtain ⟨e₀⟩ := hΦ 0
  obtain ⟨e⟩ := hΦ σ
  have hΦeq := Functor.IsEquivalenceOn.of_comp_left hmaps
    (((isEquivalenceOn_graph (0 : P →L[ℝ] ℝ) B).comp hshift).congr e₀.symm)
    (isEquivalenceOn_graph (0 : P →L[ℝ] ℝ) B)
  exact (isEquivalenceOn_graph σ B).of_comp_right ((hΦeq.comp (isEquivalenceOn_graph σ B)).congr e)

include ha h0 hunit hI hI₁

/-- The quantisation at the time `σ` is an equivalence from the class of an admissible set to that
of its image. -/
theorem isEquivalenceOn_quantization (σ : P →L[ℝ] ℝ) (hσ : ∀ p, timeDifferential I' σ p = σ)
    {B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (E × P))} (hB : IsAdmissible B) :
    (quantization R (timeProfile a σ)).IsEquivalenceOn (plusClass (𝓘(ℝ, E).prod I') B)
      (plusClass (𝓘(ℝ, E).prod I') (familySlice a.toMap σ B)) := by
  have hψ : ∀ v, timeProfile a σ v = a.profile (σ v.1, v.2) := fun _ => rfl
  have hC := a.isAdmissible_familySlice σ hB
  refine Functor.IsEquivalenceOn.of_compositions (G := inverseQuantization R (timeProfile a σ))
    (fun F hF => microClass_quantization_of_model ha hI hB hσ hψ hF)
    (fun F hF => microClass_inverseQuantization_of_model ha hI hB hσ hψ hF) ?_ ?_
  · exact isEquivalenceOn_atTime_of_mapsTo h0 hunit B σ
      (quantization R (timeProfile a (ContinuousLinearMap.snd ℝ P ℝ)) ⋙
        inverseQuantization R (timeProfile a (ContinuousLinearMap.snd ℝ P ℝ)))
      (fun ψ => quantization R ψ ⋙ inverseQuantization R ψ) rfl
      (fun τ => ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
          (inverseQuantizationParamIso (graphParam τ) _ (timeProfile_le_one a _)) ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
          (quantizationParamIso (graphParam τ) _ (timeProfile_le_one a _)) _ ≪≫
        Functor.associator _ _ _⟩)
      fun F hF => (plusClass_lift ha hI₁ hB).2.1 ((plusClass_lift ha hI₁ hB).1 hF)
  · exact isEquivalenceOn_atTime_of_mapsTo h0 hunit _ σ
      (inverseQuantization R (timeProfile a (ContinuousLinearMap.snd ℝ P ℝ)) ⋙
        quantization R (timeProfile a (ContinuousLinearMap.snd ℝ P ℝ)))
      (fun ψ => inverseQuantization R ψ ⋙ quantization R ψ) rfl
      (fun τ => ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
          (quantizationParamIso (graphParam τ) _ (timeProfile_le_one a _)) ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
          (inverseQuantizationParamIso (graphParam τ) _ (timeProfile_le_one a _)) _ ≪≫
        Functor.associator _ _ _⟩)
      fun F hF => (plusClass_lift ha hI₁ hC).2.2.2 ((plusClass_lift ha hI₁ hC).2.2.1 hF)

end AnyModel

omit [HasDerivedCategory.{w'} (ModuleCat.{u} R)] in
/-- On a product with two lines the product model gives the same micro-support. -/
theorem microSupport_modelProd_line_line
    (G : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} R) (base E ((P × ℝ) × ℝ)))) :
    microSupport (𝓘(ℝ, E).prod ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) G =
      microSupport 𝓘(ℝ, E × (P × ℝ) × ℝ) G := by
  rw [← microSupport_modelProd_prod (V := E) (W := P × ℝ)]
  congr 1 <;> first
    | exact congrArg (fun J : ModelWithCorners ℝ (P × ℝ) (P × ℝ) =>
        ModelWithCorners.prod 𝓘(ℝ, E) (J.prod 𝓘(ℝ, ℝ))) modelWithCornersSelf_prod.symm
    | exact congrArg (fun c => @prodChartedSpace E _ E _ (chartedSpaceSelf E) ((P × ℝ) × ℝ) _
        ((P × ℝ) × ℝ) _ (@prodChartedSpace (P × ℝ) _ (P × ℝ) _ c ℝ _ ℝ _ (chartedSpaceSelf ℝ)))
        chartedSpaceSelf_prod
    | exact proof_irrel_heq _ _

include ha h0 in
/-- **The slice equivalence of a fragment on the model space.** Inverse image along the graph of a
linear time is an equivalence from the class of the lift to that of the slice. -/
theorem isEquivalenceOn_timeGraph_fragment
    (σ : P →L[ℝ] ℝ) {B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ, P)) (E × P))}
    (hB : IsAdmissible B) :
    (derivedPullback R (timeGraph (M := E) (σ : C(P, ℝ)))).IsEquivalenceOn
      (microClass (𝓘(ℝ, E).prod (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ))) (familyLift a.toMap B))
      (microClass (𝓘(ℝ, E).prod 𝓘(ℝ, P)) (familySlice a.toMap σ B)) := by
  have hlift : familySlice a.toMap (Prod.snd : P × ℝ → ℝ) (familyLift Prod.snd B) =
      familyLift a.toMap B :=
    familySlice_familyLift a.isCotangentFamily_toMap (isCotangentFamily_snd ℝ E E) hB
  have h₁ := isEquivalenceOn_quantization (P := P × ℝ) (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) ha h0
    (nonempty_unitCompositeIso R E (P × ℝ)) (fun G => microSupport_modelProd_prod (V := E) (W := P) G)
    microSupport_modelProd_line_line (ContinuousLinearMap.snd ℝ P ℝ) (fun _ => mfderiv_snd)
    (B := familyLift Prod.snd B) (hB.familyLift fun _ _ h => h)
  change (quantization R (timeProfile a (ContinuousLinearMap.snd ℝ P ℝ))).IsEquivalenceOn _
    (plusClass _ (familySlice a.toMap (Prod.snd : P × ℝ → ℝ) _)) at h₁
  rw [hlift] at h₁
  have h₂ := isEquivalenceOn_quantization (R := R) ha h0 (nonempty_unitCompositeIso R E P) microSupport_modelProd
    (fun G => microSupport_modelProd_prod (V := E) (W := P) G) σ (timeDifferential_linear σ) hB
  refine isEquivalenceOn_derivedPullback _ _ ?_
  have hp : pullProfile (graphParam σ) (timeProfile a (ContinuousLinearMap.snd ℝ P ℝ)) =
      timeProfile a σ := rfl
  have e := quantizationParamIso (R := R) (graphParam σ) (timeProfile a (ContinuousLinearMap.snd ℝ P ℝ))
    (timeProfile_le_one a _)
  rw [hp] at e
  have h₃ := ((isEquivalenceOn_graph (R := R) σ B).comp h₂).congr e.symm
  exact h₁.of_comp_right h₃

end Transform

end MicrolocalSheaf
