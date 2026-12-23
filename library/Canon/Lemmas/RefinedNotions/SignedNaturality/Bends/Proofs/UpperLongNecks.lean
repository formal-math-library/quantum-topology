/-
Long necks of triples of families that begin with the second family.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.LowerLongNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.CarriedModels
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TurnedFaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TurnedPlaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TurnedSurface

/-!
# Long necks for changes of the upper circles

On a marked surface that keeps a disc, the disc may be moved to almost every point near it, and then
all small necks there are long necks of the triple that begins with the second family.  Read on one
surface they are short necks for the two changes of the upper circles.

## Main definitions

* `RefinedNotions.SignedNaturality.turnedOver`: the generators of the stabilised triple.
* `RefinedNotions.SignedNaturality.IsTurnedNeck`: the long necks, read on one surface.

## Main results

* `RefinedNotions.SignedNaturality.frequently_exists_upperLongNecks`: they exist.
-/

open Set Function Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab Topology
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles FurtherProofs.FloerNaturality
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : MultiDiagram 3} (N : MultiPlace D) {c : BoundaryCoordinates D.Surface 1}
  (hc : IsShrunkCoordinate c N.coord (1 / 2))

/-- Data of the triple that begins with the second family are data of the triple. -/
theorem exists_face_eq {M : MultiDiagram 3} (Δ : MultiAnalyticData (turnedTriple M)) :
    ∃ Δ' : MultiAnalyticData M, Δ'.face ![1, 2, 0] (by decide) M.two_le = Δ := by
  have hs : Surjective ![(1 : Fin 3), 2, 0] := by decide
  have e : (⋃ i, ⋃ k, range ((turnedTriple M).curve i k)) = ⋃ i, ⋃ k, range (M.curve i k) :=
    hs.iUnion_comp fun i => ⋃ k, range (M.curve i k)
  refine ⟨⟨Δ.marked, Δ.nearDiagonal, Δ.metric, Δ.exists_isNearlySymmetric.imp fun J h i j => ?_,
    e ▸ Δ.meetsEveryRegion, Δ.w_mem, fun i => ?_⟩, rfl⟩
  · obtain ⟨i, rfl⟩ := hs i
    obtain ⟨j, rfl⟩ := hs j
    exact h i j
  · obtain ⟨i, rfl⟩ := hs i
    exact Δ.disjoint_closure i

/-- Data and paths of a triple that is equal to one on a marked surface, in another order. -/
theorem exists_turnedData_heq {M W : MultiDiagram 3} {X : MarkedSurface M.Surface}
    (e : turnedTriple (markedMulti M X) = W) {Δ₁ : MultiAnalyticData W}
    {J₁ : Fin 3 → Fin 3 → W.PathOn}
    (hJ : ∀ i j (hij : i < j), (Δ₁.pairData i j hij.ne).IsPath (J₁ i j)) :
    ∃ (Δ : MultiAnalyticData M) (J : Fin 3 → Fin 3 → MarkedPath (M := M) X),
      HEq ((markedMultiData X Δ).face ![1, 2, 0] (by decide) M.two_le) Δ₁ ∧
      (∀ i j, HEq (J i j) (J₁ i j)) ∧ ∀ i j, i ≠ j →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData X Δ).nearDiagonal
          (markedMultiData X Δ).metric (orderedPath (D := markedMulti M X) J i j) := by
  subst e
  obtain ⟨Δ₂, rfl⟩ := exists_face_eq Δ₁
  obtain ⟨Δ, rfl⟩ := exists_markedMultiData_eq X Δ₂
  refine ⟨Δ, J₁, HEq.rfl, fun _ _ => HEq.rfl, fun i j hij => ?_⟩
  unfold orderedPath
  rcases hij.lt_or_gt with h | h
  · rw [if_pos h]
    exact hJ i j h
  · rw [if_neg h.not_gt]
    exact isNearlySymmetricPathFor_comp (hJ j i h) (.inr rfl)

/-- The generators of the stabilised triple over a marked surface, for the triples that begin with
the second family and the images `δ'` of the circles of the torus. -/
def turnedOver (Z : MarkedSurface D.Surface) {δ δ' : Fin 3 → Circle → AngleTorus}
    (hδ : IsTorusSystem δ) (X : MarkedSurface (N.model hc hδ).Surface) {ρ : AngleTorus ≃ AngleTorus}
    (hρ : ∀ i, δ' i = ρ ∘ δ (![1, 2, 0] i)) (i j : Fin 3)
    (y : (turnedTriple (markedMulti D Z)).Generator i j) (p : AngleTorus)
    (hp : p ∈ range (δ' i) ∩ range (δ' j)) :
    (turnedTriple (markedMulti (N.model hc hδ) X)).Generator i j :=
  markedOver N hc Z hδ X (![1, 2, 0] i) (![1, 2, 0] j) y (ρ.symm p)
    ⟨(hρ i ▸ hp.1 : p ∈ range (ρ ∘ δ _)).imp fun _ h => ρ.eq_symm_apply.2 h,
      (hρ j ▸ hp.2 : p ∈ range (ρ ∘ δ _)).imp fun _ h => ρ.eq_symm_apply.2 h⟩

variable {N hc} in
/-- The generator `x × {ρ p}`. -/
theorem turnedOver_apply {Z : MarkedSurface D.Surface} {δ δ' : Fin 3 → Circle → AngleTorus}
    {hδ : IsTorusSystem δ} {X : MarkedSurface (N.model hc hδ).Surface} {ρ : AngleTorus ≃ AngleTorus}
    (hρ : ∀ i, δ' i = ρ ∘ δ (![1, 2, 0] i)) {i j : Fin 3}
    (y : (turnedTriple (markedMulti D Z)).Generator i j) {p : AngleTorus}
    (hp : p ∈ range (δ (![1, 2, 0] i)) ∩ range (δ (![1, 2, 0] j)))
    (hp' : ρ p ∈ range (δ' i) ∩ range (δ' j)) : turnedOver N hc Z hδ X hρ i j y (ρ p) hp' =
      markedOver N hc Z hδ X (![1, 2, 0] i) (![1, 2, 0] j) y p hp := by
  simp only [turnedOver, Equiv.symm_apply_apply]

/-- The stabilised triple over a marked surface is a long neck of the triple that begins with the
second family, with the two paths for changes of the upper circles. -/
def IsTurnedNeck {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ)
    (V : ∀ i j, Set (D.Generator i j)) {Z : MarkedSurface D.Surface}
    (Δ : MultiAnalyticData (markedMulti D Z)) (P Q : MarkedPath (M := D) Z)
    (Δ' : MultiAnalyticData (N.model hc hδ)) {X : MarkedSurface (N.model hc hδ).Surface}
    (P' Q' : MarkedPath (M := N.model hc hδ) X) : Prop :=
  ∃ (ρ : AngleTorus ≃ AngleTorus) (δ' : Fin 3 → Circle → AngleTorus)
    (hρ : ∀ i, δ' i = ρ ∘ δ (![1, 2, 0] i))
    (J : Fin 3 → Fin 3 → (turnedTriple (markedMulti D Z)).PathOn)
    (K : (turnedTriple (markedMulti D Z)).FamilyOn)
    (J' : Fin 3 → Fin 3 → (turnedTriple (markedMulti (N.model hc hδ) X)).PathOn),
    orderedPath J 2 0 = P ∧ orderedPath J 2 1 = Q ∧ orderedPath J' 2 0 = P' ∧
    orderedPath J' 2 1 = Q' ∧
    IsLongNeck (turnedSets fun i j => markedPoint D Z i j '' V i j)
      (Δ.face ![1, 2, 0] (by decide) D.two_le) J K δ' (turnedTriple (markedMulti (N.model hc hδ) X))
      ((markedMultiData X Δ').face ![1, 2, 0] (by decide) D.two_le) J' (turnedOver N hc Z hδ X hρ)

section Model

variable {N} {hc} {δ δ' : Fin 3 → Circle → AngleTorus} {hδ : IsTorusSystem δ}
  {hδ' : IsTorusSystem δ'} {Z : MarkedSurface D.Surface}
  {N₁ : MultiPlace (turnedTriple (markedMulti D Z))} {c' : BoundaryCoordinates Z.Carrier 1} {l : ℝ}
  {hc' : IsShrunkCoordinate c' N₁.coord l}
  {Φ : (N.model hc hδ).Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface c'}
  (hΦ : IsOrientationPreservingOn Φ univ) {ρ : AngleTorus ≃ AngleTorus}
  (hold : ∀ x ∈ circleUnion D ∪ range D.w, Φ (oldMap c x) = oldMap c' (Z.map x))
  (hnew : ∀ i t, Φ (newMap c (δ i t)) = newMap c' (ρ (δ i t)))
  (hρ : ∀ i, δ' i = ρ ∘ δ (![1, 2, 0] i))
include hold hnew

include hρ in
/-- **The model of the triple that begins with the second family** is the model in that order. -/
theorem turnedTriple_model :
    turnedTriple (markedMulti (N.model hc hδ) ⟨ModelSurface c', Φ, hΦ⟩) = N₁.model hc' hδ' := by
  have e1 : (fun i m => Φ ∘ (Fin.snoc (fun m => oldMap c ∘ D.curve (![1, 2, 0] i) m)
      (newMap c ∘ δ (![1, 2, 0] i)) : Fin (D.d + 1) → Circle → ModelSurface c) m) = fun i =>
      (Fin.snoc (fun m => oldMap c' ∘ Z.map ∘ D.curve (![1, 2, 0] i) m) (newMap c' ∘ δ' i) :
        Fin (D.d + 1) → Circle → ModelSurface c') := by
    refine funext fun i => funext fun m => ?_
    refine Fin.lastCases ?_ (fun m => ?_) m
    · rw [Fin.snoc_last, Fin.snoc_last, hρ]
      exact funext (hnew _)
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact funext fun t => hold _ (.inl (mem_iUnion₂.2 ⟨_, m, t, rfl⟩))
  have e2 : Φ ∘ oldMap c ∘ D.w = oldMap c' ∘ Z.map ∘ D.w := funext fun m => hold _ (.inr ⟨m, rfl⟩)
  simp only [turnedTriple, MultiDiagram.face, MultiPlace.model, markedMulti, imageDiagram,
    modelMultiDiagram]
  congr 1

/-- The generators of the model. -/
theorem turnedOver_eq (i j : Fin 3) (y : (turnedTriple (markedMulti D Z)).Generator i j)
    {p : AngleTorus} (hp : p ∈ range (δ' i) ∩ range (δ' j)) :
    (turnedOver N hc Z hδ ⟨ModelSurface c', Φ, hΦ⟩ hρ i j y p hp).1 =
      (overGenerator hc'.target (disjoint_source_of_shrunk hc' N₁.disjoint) hδ' y hp).1 := by
  have h := carries_markedPoint Z ((markedPoint D Z (![1, 2, 0] i) (![1, 2, 0] j)).symm y)
  rw [Equiv.apply_symm_apply] at h
  have e : ρ (ρ.symm p) = p := ρ.apply_symm_apply p
  have hp₀ : ρ.symm p ∈ range (δ (![1, 2, 0] i)) ∩ range (δ (![1, 2, 0] j)) :=
    ⟨(hρ i ▸ hp.1 : p ∈ range (ρ ∘ δ _)).imp fun _ h => ρ.eq_symm_apply.2 h,
      (hρ j ▸ hp.2 : p ∈ range (ρ ∘ δ _)).imp fun _ h => ρ.eq_symm_apply.2 h⟩
  have key : Carries Φ (overGenerator hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ
      ((markedPoint D Z (![1, 2, 0] i) (![1, 2, 0] j)).symm y) hp₀).1
      (overGenerator hc'.target (disjoint_source_of_shrunk hc' N₁.disjoint) hδ' y
        (p := ρ (ρ.symm p)) (e.symm ▸ hp)).1 :=
    carries_overGenerator (D' := turnedTriple (markedMulti D Z)) (i' := i) (j' := j)
      (g := Z.map) (ρ := ρ) hold hnew h hp₀ (e.symm ▸ hp)
  refine ((carries_markedPoint (D := N.model hc hδ) ⟨ModelSurface c', Φ, hΦ⟩ _).unique key).trans ?_
  exact congrArg (fun p => gluePoint (oldMap c') (y.1, newMap c' p)) e

end Model

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {V : ∀ i j, Set (D.Generator i j)}

/-- **Long necks for changes of the upper circles.** -/
theorem frequently_exists_upperLongNecks (hk : D.k = 1) {n : ℕ} (hn : HasLowTriangleBound D V n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) n)
    {M : MultiPlace D} (hM : IsShrunkCoordinate N.coord M.coord (1 / 2))
    {Δ : MultiAnalyticData D}
    (hΔ : (M.pair (show (0 : Fin 3) ≠ 1 by decide)).IsQuiet (Δ.pairData 0 1 (by decide)))
    {Z : MarkedSurface D.Surface} (hZ : (M.pair (show (0 : Fin 3) ≠ 1 by decide)).IsKeptBy Z)
    {P Q : MarkedPath (M := D) Z} (hP : (markedMultiData Z Δ).IsRegularPath 3 0 1 (by decide) P)
    (hQ : (markedMultiData Z Δ).IsRegularPath 3 0 2 (by decide) Q) :
    ∃ᶠ p in 𝓝 (0 : ℂ), ∃ (σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus)
      (hσ : IsTorusMotion σ) (δ : Fin 3 → Circle → AngleTorus) (hδ : IsTorusSystem δ),
      σ '' range torusLower = range torusLower ∧
      range ∘ δ = range ∘ ![torusLower, torusUpper, σ ∘ torusUpper] ∧ IsThinSystem δ ![1, 2, 0] ∧
      ∀ (τ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) (hτ : IsDiscTranslation M.coord p τ),
        ∃ S₁ S₀, IsTorusStructure S₁ ∧ IsTorusStructure S₀ ∧
        ∃ U ∈ 𝓝 (AngleTorus.mk 1 1), ∃ K : ℝ≥0, ∃ l ∈ Ioc (0 : ℝ) 1, ∀ᶠ b in 𝓝[>] (0 : ℝ),
          ∃ (X : MarkedSurface (N.model hc hδ).Surface) (Δ' : MultiAnalyticData (N.model hc hδ))
            (P' Q' : MarkedPath (M := N.model hc hδ) X),
            IsMultiNeck N hc hδ (show (0 : Fin 3) ≠ 1 by decide) Δ
              (Z := markedThrough ⟨D.Surface, τ, hτ.1⟩ Z) P U K l S₁ b (σ := .refl _ _ _)
                (fun _ _ => rfl) X P' ∧
            IsMultiNeck N hc hδ (show (0 : Fin 3) ≠ 2 by decide) Δ
              (Z := markedThrough ⟨D.Surface, τ, hτ.1⟩ Z) Q U K l S₀ b hσ.eq_self X Q' ∧
            IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData X Δ').nearDiagonal
              (markedMultiData X Δ').metric P' ∧
            IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData X Δ').nearDiagonal
              (markedMultiData X Δ').metric Q' ∧
            ∃ Δ₂ : MultiAnalyticData (markedMulti D Z), IsSameOff (markedMultiData Z Δ) Δ₂ ∧
              IsTurnedNeck N hc hδ V Δ₂ P Q Δ' P' Q' := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have he : Injective ![(1 : Fin 3), 2, 0] := by decide
  obtain ⟨F, hF, hkey⟩ := exists_finite_longNecks (D := turnedTriple (markedMulti D Z))
    (V := turnedSets fun i j => markedPoint D Z i j '' V i j)
    (Δ := (markedMultiData Z Δ).face _ he D.two_le) hk (hasLowTriangleBound_marked hk hn Z).turn
    (hasLowDomainBound_turnedSets fun i j hij => hasLowDomainBound_marked Z (hn' i j hij))
    (isRegularPath_reverse ((isRegularPath_face he _ (a := 2) (b := 1) (by decide)).2 hQ))
    (isRegularPath_reverse ((isRegularPath_face he _ (a := 2) (b := 0) (by decide)).2 hP))
  refine ((eventually_centre_notMem M Z hF).frequently.filter_mono nhdsWithin_le_nhds).mono
    fun p ⟨hp1, hpF⟩ => ?_
  obtain ⟨N', hp', hsrc, hN'⟩ := exists_movedPlace hM hZ hp1
  obtain ⟨T, N₁, J, K, hT, ⟨r, hr, hr₁⟩, hJQ, hJP, key⟩ := hkey N'.turn (isQuiet_moved hΔ hsrc)
    (hp' ▸ hpF)
  obtain ⟨σ, ρ, hσ, -, hσl, hρ, h0, h1, h2⟩ := exists_upperMotion hT
  let δ : Fin 3 → Circle → AngleTorus := fun i => ρ.symm ∘ T.circle (![2, 0, 1] i)
  have hρδ : ∀ i, T.circle i = ρ ∘ δ (![1, 2, 0] i) := fun i => funext fun t =>
    (congrFun (congrArg T.circle (show i = ![2, 0, 1] (![1, 2, 0] i) by decide +revert)) t).trans
      (ρ.apply_symm_apply _).symm
  have hδr : range ∘ δ = range ∘ ![torusLower, torusUpper, σ ∘ torusUpper] := by
    have e {A : Set AngleTorus} {i : Fin 3} (h : ρ '' A = range (T.circle i)) :
        range (ρ.symm ∘ T.circle i) = A := by
      rw [range_comp, ← h, image_image]
      simp
    refine funext fun i => ?_
    fin_cases i
    exacts [e h2, e h0, e h1]
  have hδ : IsTorusSystem δ := isTorusSystem_of_image T.isTorusSystem hρ
    (e := ![2, 0, 1]) (fun i => (Grid.isSmoothEmbedding_of_velocity' (T.isTorusSystem.injective _)
      (T.isTorusSystem.contMDiff _) (T.isTorusSystem.velocity_ne_zero _)).diffeomorph_comp ρ.symm)
    (by decide) fun i => by
      rw [range_comp, image_image]
      simp
  have hρσ : ∀ y ∈ (torusCoordinates.coord 0).source, σ.trans ρ y = y := fun y hy =>
    (congrArg ρ (hσ.eq_self y hy)).trans (hρ y hy)
  refine ⟨σ, hσ, δ, hδ, hσl, hδr, ⟨T, ρ, hT, hρ, fun i =>
    (range_comp ρ _).symm.trans (congrArg range (hρδ i)).symm⟩, fun τ hτ => ?_⟩
  have hfix : ∀ x ∈ circleUnion D ∪ range D.w, τ x = x := fun x hx =>
    hτ.eq_self x (.inl fun h => disjoint_left.1 M.disjoint h hx)
  obtain ⟨Δ₂, hΔ₂, hΔ₂'⟩ := exists_movedData hΔ hτ Z
  obtain rfl : orderedPath J 2 0 = P := (if_neg (by decide)).trans (funext fun s =>
    (congrFun hJP _).trans (congrArg P (sub_sub_cancel 1 s)))
  obtain rfl : orderedPath J 2 1 = Q := (if_neg (by decide)).trans (funext fun s =>
    (congrFun hJQ _).trans (congrArg Q (sub_sub_cancel 1 s)))
  obtain ⟨U, hU, C, key⟩ := key (Δ₂.face _ he D.two_le) (hΔ₂.face he _) ![2, 2] ![0, 1] (by decide)
    ![ρ, σ.trans ρ] (Fin.forall_fin_two.2 ⟨hρ, hρσ⟩)
    (Fin.forall_fin_two.2 ⟨h2, (image_comp ρ σ _).trans (hσl.symm ▸ h2)⟩)
    (Fin.forall_fin_two.2 ⟨h0, (image_comp ρ σ _).trans (range_comp σ torusUpper ▸ h1)⟩)
  refine ⟨_, _, isTorusStructure_pulledStructure hρ, isTorusStructure_pulledStructure hρσ, U, hU, C,
    r, hr, ?_⟩
  filter_upwards [key, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with b ⟨l, hl, c', hc₁,
    Δ₁, J₁, hshort, hpath, hlong⟩ hb
  obtain ⟨Φ, hΦ, hold, hnew, hX⟩ := exists_turnedSurface N hc hδ hτ.1 hfix (hN' τ hτ)
    (N₁ := N₁.unturn) hr₁ hc₁ (hl.trans hb.2) hρ
  have e := turnedTriple_model (hc' := hc₁) (hδ' := T.isTorusSystem) (ρ := ρ.toEquiv) hΦ hold hnew
    hρδ
  obtain ⟨Δ', J', hΔ', hJ', hp⟩ := exists_turnedData_heq e hpath
  obtain rfl : J' = J₁ := funext fun i => funext fun j => eq_of_heq (hJ' i j)
  obtain ⟨A₁, h₁⟩ := hshort 0
  obtain ⟨A₀, h₀⟩ := hshort 1
  exact ⟨⟨ModelSurface c', Φ, hΦ⟩, Δ', _, _,
    hX h01 _ hρ h₁ (fun _ => rfl) hl (hΔ₂' 0 1 _).1 (hΔ₂' 0 1 _).2,
    hX h02 _ hρσ h₀ (fun _ => rfl) hl (hΔ₂' 0 2 _).1 (hΔ₂' 0 2 _).2,
    hp 2 0 (by decide), hp 2 1 (by decide), Δ₂, hΔ₂, ρ.toEquiv, T.circle, hρδ, J, K, J', rfl, rfl,
    rfl, rfl, hlong.of_eq e hΔ' hJ' fun i j y p hp =>
      heq_of_eq (turnedOver_eq (hc' := hc₁) hΦ hold hnew hρδ i j y hp).symm⟩

end RefinedNotions.SignedNaturality
