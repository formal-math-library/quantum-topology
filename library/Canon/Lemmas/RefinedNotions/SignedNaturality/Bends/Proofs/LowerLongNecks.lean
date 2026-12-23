/-
Long necks of triples of families, read on one surface.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.LongNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MarkedBounds
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MovedDiscs
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MovingNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ReadSquares
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ReadSurface
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ThinMotions

/-!
# Long necks over a marked surface

On a marked surface that keeps a disc, the disc may be moved to almost every point near it, and then
all small necks there are long necks of the triple.  Read on one surface they are short necks for
the two changes of the lower circles.

## Main definitions

* `RefinedNotions.SignedNaturality.markedOver`: the generators over those of a marked multi-diagram.

## Main results

* `RefinedNotions.SignedNaturality.frequently_exists_lowerLongNecks`: the necks.
-/

open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab Topology
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles FurtherProofs.FloerNaturality
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Paths of a multi-diagram that is equal to one on a marked surface are paths over it. -/
theorem exists_markedPaths_heq {n : ℕ} {M W : MultiDiagram n} {X : MarkedSurface M.Surface}
    (e : markedMulti M X = W) {Δ : MultiAnalyticData M} {Δ₁ : MultiAnalyticData W}
    (hΔ : HEq (markedMultiData X Δ) Δ₁) {J₁ : Fin n → Fin n → W.PathOn}
    (hJ : ∀ i j (hij : i < j), (Δ₁.pairData i j hij.ne).IsPath (J₁ i j)) :
    ∃ J : Fin n → Fin n → MarkedPath (M := M) X, (∀ i j, HEq (J i j) (J₁ i j)) ∧
      ∀ i j, i < j → IsNearlySymmetricPathFor SymmetricProductSpace.mk
        (markedMultiData X Δ).nearDiagonal (markedMultiData X Δ).metric (J i j) := by
  subst e
  obtain rfl := eq_of_heq hΔ
  exact ⟨J₁, fun _ _ => HEq.rfl, hJ⟩

variable {D : MultiDiagram 3} {V : ∀ i j, Set (D.Generator i j)} (N : MultiPlace D)
  {c : BoundaryCoordinates D.Surface 1} (hc : IsShrunkCoordinate c N.coord (1 / 2))

/-- The generators of the stabilised multi-diagram over the marked surface `X`, over those of the
multi-diagram over the marked surface `Z`. -/
def markedOver (Z : MarkedSurface D.Surface) {δ : Fin 3 → Circle → AngleTorus}
    (hδ : IsTorusSystem δ) (X : MarkedSurface (N.model hc hδ).Surface) (i j : Fin 3)
    (y : (markedMulti D Z).Generator i j) (p : AngleTorus)
    (hp : p ∈ range (δ i) ∩ range (δ j)) : (markedMulti (N.model hc hδ) X).Generator i j :=
  markedPoint (N.model hc hδ) X i j (overGenerator hc.target (disjoint_source_of_shrunk hc
    N.disjoint) hδ ((markedPoint D Z i j).symm y) hp)

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Long necks for changes of the lower circles.** -/
theorem frequently_exists_lowerLongNecks (hk : D.k = 1) {n : ℕ} (hn : HasLowTriangleBound D V n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) n)
    {M : MultiPlace D} (hM : IsShrunkCoordinate N.coord M.coord (1 / 2))
    {Δ : MultiAnalyticData D}
    (hΔ : (M.pair (show (0 : Fin 3) ≠ 1 by decide)).IsQuiet (Δ.pairData 0 1 (by decide)))
    {Z : MarkedSurface D.Surface} (hZ : (M.pair (show (0 : Fin 3) ≠ 1 by decide)).IsKeptBy Z)
    {P Q : MarkedPath (M := D) Z} (hP : (markedMultiData Z Δ).IsRegularPath 3 1 2 (by decide) P)
    (hQ : (markedMultiData Z Δ).IsRegularPath 3 0 2 (by decide) Q) :
    ∃ᶠ p in 𝓝 (0 : ℂ), ∃ (σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus)
      (hσ : ∀ y ∈ (torusCoordinates.coord 0).source, σ y = y)
      (hδ : IsTorusSystem ![torusLower, σ ∘ torusLower, torusUpper]),
      IsTorusMotion σ ∧ σ '' range torusUpper = range torusUpper ∧
      IsThinSystem ![torusLower, σ ∘ torusLower, torusUpper] id ∧
      ∀ (τ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) (hτ : IsDiscTranslation M.coord p τ),
        ∃ S₁ S₀, IsTorusStructure S₁ ∧ IsTorusStructure S₀ ∧
        ∃ U ∈ 𝓝 (AngleTorus.mk 1 1), ∃ C : ℝ≥0, ∃ l ∈ Ioc (0 : ℝ) 1, ∀ᶠ b in 𝓝[>] (0 : ℝ),
          ∃ (X : MarkedSurface (N.model hc hδ).Surface) (Δ' : MultiAnalyticData (N.model hc hδ))
            (J' : Fin 3 → Fin 3 → MarkedPath (M := N.model hc hδ) X),
            IsMultiNeck N hc hδ (show (1 : Fin 3) ≠ 2 by decide) Δ
              (Z := markedThrough ⟨D.Surface, τ, hτ.1⟩ Z) P U C l S₁ b hσ X (J' 1 2) ∧
            IsMultiNeck N hc hδ (show (0 : Fin 3) ≠ 2 by decide) Δ
              (Z := markedThrough ⟨D.Surface, τ, hτ.1⟩ Z) Q U C l S₀ b (σ := .refl _ _ _)
                (fun _ _ => rfl) X (J' 0 2) ∧
            (∀ i j, i < j → IsNearlySymmetricPathFor SymmetricProductSpace.mk
              (markedMultiData X Δ').nearDiagonal (markedMultiData X Δ').metric (J' i j)) ∧
            ∃ (Δ₂ : MultiAnalyticData (markedMulti D Z))
              (J : Fin 3 → Fin 3 → (markedMulti D Z).PathOn) (K : (markedMulti D Z).FamilyOn),
              IsSameOff (markedMultiData Z Δ) Δ₂ ∧ J 1 2 = P ∧ J 0 2 = Q ∧
              IsLongNeck (fun i j => markedPoint D Z i j '' V i j) Δ₂ J K
                ![torusLower, σ ∘ torusLower, torusUpper] (markedMulti (N.model hc hδ) X)
                (markedMultiData X Δ') J' (markedOver N hc Z hδ X) := by
  obtain ⟨F, hF, hkey⟩ := exists_finite_longNecks (D := markedMulti D Z)
    (V := fun i j => markedPoint D Z i j '' V i j) hk (hasLowTriangleBound_marked hk hn Z)
    (fun i j hij => hasLowDomainBound_marked (D := D.pair i j hij.ne) Z (hn' i j hij)) hP hQ
  refine ((eventually_centre_notMem M Z hF).frequently.filter_mono nhdsWithin_le_nhds).mono
    fun p ⟨hp1, hpF⟩ => ?_
  obtain ⟨N', hp', hsrc, hN'⟩ := exists_movedPlace hM hZ hp1
  obtain ⟨T, N₁, J, K, hT, ⟨r, hr, hr₁⟩, rfl, rfl, key⟩ := hkey N' (isQuiet_moved hΔ hsrc)
    (hp' ▸ hpF)
  obtain ⟨h, R, q, h0, h1, hq, hTh⟩ := hT.exists_eq
  obtain ⟨σ, hσ, hσl, hσu⟩ := exists_lowerMotion (h := h) (by rw [abs_of_pos h0]; linarith)
  have hδT : ![torusLower, σ ∘ torusLower, torusUpper] = T.circle := by
    rw [hTh, hσl]
    rfl
  have hδ : IsTorusSystem ![torusLower, σ ∘ torusLower, torusUpper] := hδT ▸ T.isTorusSystem
  refine ⟨σ, hσ.eq_self, hδ, hσ, hσu, ⟨T, .refl _ _ _, hT, fun _ _ => rfl,
    fun i => hδT ▸ image_id _⟩, fun τ hτ => ?_⟩
  have hfix : ∀ x ∈ circleUnion D ∪ range D.w, τ x = x := fun x hx =>
    hτ.eq_self x (.inl fun h => disjoint_left.1 M.disjoint h hx)
  obtain ⟨Δ₂, hΔ₂, hΔ₂'⟩ := exists_movedData hΔ hτ Z
  obtain ⟨U, hU, C, key⟩ := key Δ₂ hΔ₂ ![1, 0] ![2, 2] (by decide) ![σ, .refl _ _ _]
    (Fin.forall_fin_two.2 ⟨hσ.eq_self, fun _ _ => rfl⟩)
    (Fin.forall_fin_two.2 ⟨by rw [← hδT]; exact (range_comp σ torusLower).symm,
      by rw [← hδT]; exact image_id _⟩)
    (Fin.forall_fin_two.2 ⟨by rw [← hδT]; exact hσu, by rw [← hδT]; exact image_id _⟩)
  refine ⟨pulledStructure σ, pulledStructure (.refl _ _ _),
    isTorusStructure_pulledStructure hσ.eq_self, isTorusStructure_pulledStructure fun _ _ => rfl,
      U, hU, C, r, hr, ?_⟩
  revert hδ hδT
  generalize (![torusLower, σ ∘ torusLower, torusUpper] : Fin 3 → Circle → AngleTorus) = δ
  rintro rfl hδ
  filter_upwards [key, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with b ⟨l, hl, c', hc₁,
    Δ₁, J₁, hshort, hpath, hlong⟩ hb
  obtain ⟨X, e, ho, hX⟩ := exists_readSurface N hc hδ hτ.1 hfix (hN' τ hτ) hr₁ hc₁ (hl.trans hb.2)
  obtain ⟨Δ', hΔ'⟩ := exists_markedMultiData_heq e Δ₁
  obtain ⟨J', hJ', hpath'⟩ := exists_markedPaths_heq e hΔ' hpath
  obtain ⟨A₁, h₁⟩ := hshort 0
  obtain ⟨A₀, h₀⟩ := hshort 1
  refine ⟨X, Δ', J', hX (show (1 : Fin 3) ≠ 2 by decide) hσ.eq_self h₁ hl (hΔ₂' 1 2 _).1
      (hΔ₂' 1 2 _).2 _ (hJ' 1 2), hX (show (0 : Fin 3) ≠ 2 by decide) (σ := .refl _ _ _)
      (fun _ _ => rfl) h₀ hl (hΔ₂' 0 2 _).1 (hΔ₂' 0 2 _).2 _ (hJ' 0 2),
    hpath', Δ₂, J, K, hΔ₂, rfl, rfl, hlong.of_eq e hΔ' hJ' fun i j y p hp => ?_⟩
  have h := ho i j ((markedPoint D Z i j).symm y) p hp
  rwa [Equiv.apply_symm_apply] at h

end RefinedNotions.SignedNaturality
