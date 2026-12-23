/-
Crossings integrated over the seam against the fibre integrals of the pieces.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossingExpansion
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossingPair
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.GluedPieces
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.IteratedPieces
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.JointIntegrable

/-!
# Crossings against fibre integrals along the seam

A form on configurations over two pieces, whose factors across are integrated over a point of the
seam each, has as integral, up to an explicit sign, the integral over the tuples of seam points of
the product of the fibre integrals of the pieces.  For `n = 0` at most one crossing is admitted,
since two of them may meet at a seam point.

## Main definitions

* `QuantisationTheory.BVBFV.boundaryPieces`: the boundaries of the pieces in their disjoint union.
* `QuantisationTheory.BVBFV.seamPullback`: a fibre integral pulled back to the seam.
* `QuantisationTheory.BVBFV.bigFst`, `QuantisationTheory.BVBFV.bigSnd`: the coordinates of a piece.
* `QuantisationTheory.BVBFV.tripleValue`: the weighted product in all coordinates.

## Main results

* `QuantisationTheory.BVBFV.configurationIntegral_crossing`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function Filter
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {k K₁ K₂ K m₁ m₂ m : ℕ}

/-- The boundaries of the pieces off the seam, in their disjoint union. -/
def boundaryPieces : PieceMaps (𝓡 n) P₁.boundaryOrientation P₂.boundaryOrientation
    (P₁.boundaryOrientation.sum P₂.boundaryOrientation) where
  fst := Sum.inl
  snd := Sum.inr
  domFst := (range G.seam₁)ᶜ
  domSnd := (range G.seam₂)ᶜ
  isPointMap_fst := isPointMap_inl _ _
    (isCompact_range G.seam₁_spec.1.continuous).isClosed.isOpen_compl
  isPointMap_snd := isPointMap_inr _ _
    (isCompact_range G.seam₂_spec.1.continuous).isClosed.isOpen_compl
  ne _ _ _ _ := Sum.inl_ne_inr

section Seam

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

/-- A form on tuples of boundary points pulled back to tuples of seam points. -/
def seamPullback (f : G.S → N) {D : ℕ} (a : (Fin k → N) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (s : Fin k → G.S) : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ :=
  (a (f ∘ s)).compContinuousLinearMap (powerDeriv f s)

/-- The coordinates of the first piece among those of both pieces and of seam points. -/
def bigFst (s : Fin k → G.S) :
    (ConfigurationVector n K₁ m₁ × ConfigurationVector n K₂ m₂) × PowerVector n k →L[ℝ]
      ConfigurationVector n K₁ (k + m₁) :=
  seamJoin.comp (((powerDeriv G.seam₁ s).comp (ContinuousLinearMap.snd ℝ _ _)).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))

/-- The coordinates of the second piece among those of both pieces and of seam points. -/
def bigSnd (s : Fin k → G.S) :
    (ConfigurationVector n K₁ m₁ × ConfigurationVector n K₂ m₂) × PowerVector n k →L[ℝ]
      ConfigurationVector n K₂ (k + m₂) :=
  seamJoin.comp (((powerDeriv G.seam₂ s).comp (ContinuousLinearMap.snd ℝ _ _)).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))

/-- The standard vectors of a product of charts on tuples are the frames of the points. -/
theorem powerTangent_comp_seamBasis {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] [IsManifold (𝓡 n) ∞ S] (e : Fin k → S)
    (v : PowerVector n k) :
    powerTangent e v ∘ seamBasis n k =
      powerFrame (fun r => seamPointFrame (e r) ((extChartAt (𝓡 n) (e r)).symm (v r))) ∘
        Fin.cast (by simp) := by
  funext i
  obtain ⟨j, rfl⟩ : ∃ j : Fin (k * n), i = Fin.cast (by simp) j := ⟨Fin.cast (by simp) i, by simp⟩
  obtain ⟨⟨r, a⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hidx : coordinateIndex n 0 k (Fin.cast (by simp) (finProdFinEquiv (r, a))) =
      Sum.inr (r, a) := by
    rw [← Equiv.eq_symm_apply]
    exact Fin.ext (by simp [coordinateIndex])
  simp only [comp_apply, Fin.cast_cast, Fin.cast_eq_self, powerFrame_finProdFinEquiv, seamBasis,
    Basis.reindex_apply, Equiv.symm_symm, Equiv.trans_apply, hidx, Equiv.emptySum_apply_inr,
    Equiv.sigmaEquivProd_symm_apply, blockBasis_apply]
  funext s
  by_cases hs : s = r
  · subst hs
    simp [powerTangent, seamPointFrame]
  · simp [powerTangent, Pi.single_eq_of_ne hs]

/-- Almost all tuples of coordinates give distinct seam points, unless two points meet in
dimension zero. -/
theorem ae_mem_powerTarget {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] [IsManifold (𝓡 n) ∞ S] [T2Space S] [CompactSpace S]
    (hnk : n = 0 → k ≤ 1) (e : Fin k → S) :
    ∀ᵐ v : PowerVector n k, v ∈ univ.pi (fun r => (extChartAt (𝓡 n) (e r)).target) →
      v ∈ powerTarget e := by
  rcases eq_or_ne n 0 with hn | hn
  · have := hnk hn
    refine Eventually.of_forall fun v hv => ⟨fun r => hv r (mem_univ r), fun r r' _ => ?_⟩
    exact Fin.ext (by have := r.isLt; have := r'.isLt; omega)
  · let c : Fin 0 → EuclideanHalfSpace (n + 1) := fun i => i.elim0
    have h := ae_injective_boundaryPoint (n := n) c e
    rw [Measure.volume_eq_prod] at h
    have := sigmaFinite_volume_tuple k n
    have hP : IsProbabilityMeasure
        (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))) := ⟨by simp [volume_pi]⟩
    obtain ⟨u, hu⟩ := (Measure.ae_ae_of_ae_prod h).exists
    filter_upwards [hu] with v hv hbox
    exact ⟨fun r => hbox r (mem_univ r),
      hv hn ⟨fun i => i.elim0, fun r => hbox r (mem_univ r)⟩⟩

end Seam

/-- Almost all configurations have their bulk points inside. -/
theorem ae_isInteriorPoint_configurationBulkPoint {Q : PolarisedManifold n} {K m : ℕ}
    (c : Fin K → Q.M) :
    ∀ᵐ u : ConfigurationVector n K m, (∀ v, u.1 v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).target) →
      ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (configurationBulkPoint c u v) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null (μ := volume)
    fun v : Fin K => volume_height_eq_zero (n := n) (m := m) v)] with u hu ht v
  have hnn := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) (c v) (ht v)
  rw [range_modelWithCornersEuclideanHalfSpace] at hnn
  exact isInteriorPoint_symm_of_pos (ht v)
    (lt_of_le_of_ne hnn fun h0 => hu (mem_iUnion.2 ⟨v, h0.symm⟩))

/-- A bilinear map of two integrals is the iterated integral. -/
theorem apply_setIntegral_setIntegral {X Y A C : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] [NormedAddCommGroup C]
    [NormedSpace ℝ C] [CompleteSpace C] {μ : Measure X} {ν : Measure Y} {s : Set X} {t : Set Y}
    (B : A →L[ℝ] C →L[ℝ] ℝ) {f : X → A} {g : Y → C} (hf : IntegrableOn f s μ)
    (hg : IntegrableOn g t ν) :
    B (∫ x in s, f x ∂μ) (∫ y in t, g y ∂ν) = ∫ x in s, ∫ y in t, B (f x) (g y) ∂ν ∂μ := by
  refine ((B.flip (∫ y in t, g y ∂ν)).integral_comp_comm hf).symm.trans ?_
  exact integral_congr_ae (Eventually.of_forall fun x => ((B (f x)).integral_comp_comm hg).symm)

variable (R₁ : (Fin K₁ → P₁.M) → (Fin (k + m₁) → P₁.N) →
    List (HomForm (ConfigurationVector n K₁ (k + m₁))))
  (R₂ : (Fin K₂ → P₂.M) → (Fin (k + m₂) → P₂.N) →
    List (HomForm (ConfigurationVector n K₂ (k + m₂))))

/-- The product of both pieces on the frame of charts in all coordinates, with all weights. -/
def tripleValue (a : ((Fin K₁ → P₁.M) × (Fin m₁ → P₁.N)) × ((Fin K₂ → P₂.M) × (Fin m₂ → P₂.N)))
    (e : Fin k → G.S)
    (z : (ConfigurationVector n K₁ m₁ × ConfigurationVector n K₂ m₂) × PowerVector n k) : ℝ :=
  let x₁ := configurationBulkPoint a.1.1 z.1.1
  let y₁ := configurationBoundaryPoint a.1.2 z.1.1
  let x₂ := configurationBulkPoint a.2.1 z.1.2
  let y₂ := configurationBoundaryPoint a.2.2 z.1.2
  let s := fun r => (extChartAt (𝓡 n) (e r)).symm (z.2 r)
  (partitionWeight (n := n) a.1 x₁ y₁ *
      configurationSign P₁.orientation P₁.boundaryOrientation a.1.1 x₁ a.1.2 y₁) *
    (partitionWeight (n := n) a.2 x₂ y₂ *
      configurationSign P₂.orientation P₂.boundaryOrientation a.2.1 x₂ a.2.2 y₂) *
    seamWeight G.seamOrientation e s *
    wedgeValue ((R₁ x₁ (Fin.append (G.seam₁ ∘ s) y₁)).map (·.comp (bigFst G s)) ++
        (R₂ x₂ (Fin.append (G.seam₂ ∘ s) y₂)).map (·.comp (bigSnd G s)))
      (pairFrame
        (pairFrame (configurationFrame a.1.1 x₁ a.1.2 y₁) (configurationFrame a.2.1 x₂ a.2.2 y₂))
        (powerFrame fun r => seamPointFrame (e r) (s r)))

variable {R₁ R₂} {D₁ D₂ : ℕ}
  {a : ((Fin K₁ → P₁.M) × (Fin m₁ → P₁.N)) × ((Fin K₂ → P₂.M) × (Fin m₂ → P₂.N))}
  {e : Fin k → G.S}
  (hR₁ : ∀ x y, degreeSum (R₁ x y) = D₁ + (K₁ * (n + 1) + m₁ * n))
  (hR₂ : ∀ x y, degreeSum (R₂ x y) = D₂ + (K₂ * (n + 1) + m₂ * n))
  (hD : D₁ + D₂ = k * n)
include hR₁ hR₂ hD

/-- The product vanishes where the forms of either piece do. -/
theorem tripleValue_eq_zero {u : ConfigurationVector n K₁ m₁ × ConfigurationVector n K₂ m₂}
    {v : PowerVector n k}
    (h : wedgeForm (D₁ + (K₁ * (n + 1) + m₁ * n)) (R₁ (configurationBulkPoint a.1.1 u.1)
        (Fin.append (G.seam₁ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r))
          (configurationBoundaryPoint a.1.2 u.1))) = 0 ∨
      wedgeForm (D₂ + (K₂ * (n + 1) + m₂ * n)) (R₂ (configurationBulkPoint a.2.1 u.2)
        (Fin.append (G.seam₂ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r))
          (configurationBoundaryPoint a.2.2 u.2))) = 0) :
    tripleValue G R₁ R₂ a e (u, v) = 0 := by
  simp only [tripleValue]
  refine mul_eq_zero_of_right _ ?_
  set s : Fin k → G.S := fun r => (extChartAt (𝓡 n) (e r)).symm (v r)
  set l₁ := R₁ (configurationBulkPoint a.1.1 u.1)
    (Fin.append (G.seam₁ ∘ s) (configurationBoundaryPoint a.1.2 u.1)) with hl₁
  set l₂ := R₂ (configurationBulkPoint a.2.1 u.2)
    (Fin.append (G.seam₂ ∘ s) (configurationBoundaryPoint a.2.2 u.2)) with hl₂
  rw [wedgeValue_congr_cast _ (show D₁ + (K₁ * (n + 1) + m₁ * n) + (D₂ + (K₂ * (n + 1) + m₂ * n)) =
      K₁ * (n + 1) + m₁ * n + (K₂ * (n + 1) + m₂ * n) + k * n by omega),
    ← wedgeForm_apply, _root_.BVBFV.wedgeForm_append (l₁.map (·.comp (bigFst G s)))
      (l₂.map (·.comp (bigSnd G s)))
      ((degreeSum_map_compContinuousLinearMap _ _).trans (hR₁ _ _))
      ((degreeSum_map_compContinuousLinearMap _ _).trans (hR₂ _ _)),
    wedgeForm_map_compContinuousLinearMap, wedgeForm_map_compContinuousLinearMap,
    Manifold.WedgeAlgebra.wedgeAt_apply]
  rcases h with h | h <;> simp [h, Manifold.WedgeAlgebra.altSum]

/-- **The product of the fibre values of both pieces** is the product in all coordinates, up to a
sign. -/
theorem seamWeight_mul_fibreValue_pair (u₁ : ConfigurationVector n K₁ m₁)
    (u₂ : ConfigurationVector n K₂ m₂) (v : PowerVector n k) :
    (let s := fun r => (extChartAt (𝓡 n) (e r)).symm (v r)
    seamWeight G.seamOrientation e s *
      wedgeValue [(⟨D₁, (fibreValue P₁.orientation P₁.boundaryOrientation R₁ D₁ a.1.1 a.1.2
            (G.seam₁ ∘ s) u₁).compContinuousLinearMap (powerDeriv G.seam₁ s)⟩ :
              HomForm (PowerVector n k)),
          ⟨D₂, (fibreValue P₂.orientation P₂.boundaryOrientation R₂ D₂ a.2.1 a.2.2
            (G.seam₂ ∘ s) u₂).compContinuousLinearMap (powerDeriv G.seam₂ s)⟩]
        (powerTangent e v ∘ seamBasis n k)) =
      (-1) ^ ((K₁ * (n + 1) + m₁ * n) * D₂ +
          k * n * ((K₁ * (n + 1) + m₁ * n) + (K₂ * (n + 1) + m₂ * n))) *
        tripleValue G R₁ R₂ a e ((u₁, u₂), v) := by
  dsimp only
  set s : Fin k → G.S := fun r => (extChartAt (𝓡 n) (e r)).symm (v r)
  have hfib : ∀ {K m D : ℕ} {Q : PolarisedManifold n} (f : G.S → Q.N)
      (l : List (HomForm (ConfigurationVector n K (k + m))))
      (cf : Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) (w : ℝ),
      (w • secondSlot (wedgeForm (D + (K * (n + 1) + m * n)) (l.map (·.comp seamJoin)))
          cf).compContinuousLinearMap (powerDeriv f s) =
        w • secondSlot (wedgeForm (D + (K * (n + 1) + m * n)) (l.map (·.comp (seamJoin.comp
          ((powerDeriv f s).prodMap (ContinuousLinearMap.id ℝ _)))))) cf := by
    intro K m D Q f l cf w
    rw [show l.map (·.comp (seamJoin.comp ((powerDeriv f s).prodMap
        (ContinuousLinearMap.id ℝ (ConfigurationVector n K m))))) = (l.map (·.comp seamJoin)).map
          (·.comp ((powerDeriv f s).prodMap (ContinuousLinearMap.id ℝ _))) from by
        rw [List.map_map]; rfl]
    set l' := l.map (·.comp (seamJoin (n := n) (k := k) (K := K) (m := m)))
    set Θ := wedgeForm (D + (K * (n + 1) + m * n)) l' with hΘ
    rw [wedgeForm_map_compContinuousLinearMap _ _ l', ← hΘ, secondSlot_compContinuousLinearMap]
    rfl
  rw [fibreValue, fibreValue, hfib, hfib,
    show ∀ (A : PowerVector n k [⋀^Fin D₁]→L[ℝ] ℝ) (B : PowerVector n k [⋀^Fin D₂]→L[ℝ] ℝ)
        (p q : ℝ) (w : Fin (0 * (n + 1) + k * n) → PowerVector n k),
        wedgeValue [(⟨D₁, p • A⟩ : HomForm (PowerVector n k)), ⟨D₂, q • B⟩] w =
          p * (q * wedgeValue [(⟨D₁, A⟩ : HomForm (PowerVector n k)), ⟨D₂, B⟩] w) from
      fun A B p q w => (_root_.BVBFV.wedgeValue_smul [] [⟨D₂, q • B⟩] p A w).trans
        (congrArg (p * ·) (_root_.BVBFV.wedgeValue_smul [⟨D₁, A⟩] [] q B w)),
    powerTangent_comp_seamBasis, ← _root_.BVBFV.wedgeValue_congr_cast,
    wedgeValue_secondSlot_pair _ _ (hR₁ _ _) (hR₂ _ _) _ _ hD]
  simp only [tripleValue]
  rw [mul_left_comm ((-1 : ℝ) ^ _)]
  have h₁ : (seamJoin.comp ((powerDeriv G.seam₁ s).prodMap
      (ContinuousLinearMap.id ℝ (ConfigurationVector n K₁ m₁)))).comp
        ((ContinuousLinearMap.snd ℝ _ _).prod ((ContinuousLinearMap.fst ℝ _
          (ConfigurationVector n K₂ m₂)).comp (ContinuousLinearMap.fst ℝ _ _))) = bigFst G s := rfl
  have h₂ : (seamJoin.comp ((powerDeriv G.seam₂ s).prodMap
      (ContinuousLinearMap.id ℝ (ConfigurationVector n K₂ m₂)))).comp
        ((ContinuousLinearMap.snd ℝ _ _).prod ((ContinuousLinearMap.snd ℝ
          (ConfigurationVector n K₁ m₁) _).comp (ContinuousLinearMap.fst ℝ _ _))) = bigSnd G s :=
    rfl
  rw [h₁, h₂]
  simp only [s]
  ring

variable
  (hseam₁ : ∀ x (s : Fin k → G.S) y, (∃ v, y v ∈ range G.seam₁) →
    wedgeForm (D₁ + (K₁ * (n + 1) + m₁ * n)) (R₁ x (Fin.append (G.seam₁ ∘ s) y)) = 0)
  (hseam₂ : ∀ x (s : Fin k → G.S) y, (∃ v, y v ∈ range G.seam₂) →
    wedgeForm (D₂ + (K₂ * (n + 1) + m₂ * n)) (R₂ x (Fin.append (G.seam₂ ∘ s) y)) = 0)
include hseam₁ hseam₂

/-- **The product of the fibre integrals of both pieces** in one pair of products of charts. -/
theorem seamWeight_mul_fibreIntegral_pair {v : PowerVector n k} (hv : v ∈ powerTarget e)
    (hI : IntegrableOn (fun u => tripleValue G R₁ R₂ a e (u, v))
      (configurationTarget a.1.1 a.1.2 ×ˢ configurationTarget a.2.1 a.2.2) (volume.prod volume))
    (hf₁ : seamWeight G.seamOrientation e (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) ≠ 0 →
      IntegrableOn (fibreValue P₁.orientation P₁.boundaryOrientation R₁ D₁ a.1.1 a.1.2
          (G.seam₁ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r)))
        (fibreTarget a.1.1 a.1.2 (G.seam₁ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r))))
    (hf₂ : seamWeight G.seamOrientation e (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) ≠ 0 →
      IntegrableOn (fibreValue P₂.orientation P₂.boundaryOrientation R₂ D₂ a.2.1 a.2.2
          (G.seam₂ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r)))
        (fibreTarget a.2.1 a.2.2 (G.seam₂ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r)))) :
    (let s := fun r => (extChartAt (𝓡 n) (e r)).symm (v r)
    seamWeight G.seamOrientation e s *
      wedgeValue [(⟨D₁, (∫ u in fibreTarget a.1.1 a.1.2 (G.seam₁ ∘ s),
            fibreValue P₁.orientation P₁.boundaryOrientation R₁ D₁ a.1.1 a.1.2
              (G.seam₁ ∘ s) u).compContinuousLinearMap (powerDeriv G.seam₁ s)⟩ :
              HomForm (PowerVector n k)),
          ⟨D₂, (∫ u in fibreTarget a.2.1 a.2.2 (G.seam₂ ∘ s),
            fibreValue P₂.orientation P₂.boundaryOrientation R₂ D₂ a.2.1 a.2.2
              (G.seam₂ ∘ s) u).compContinuousLinearMap (powerDeriv G.seam₂ s)⟩]
        (powerTangent e v ∘ seamBasis n k)) =
      (-1) ^ ((K₁ * (n + 1) + m₁ * n) * D₂ +
          k * n * ((K₁ * (n + 1) + m₁ * n) + (K₂ * (n + 1) + m₂ * n))) *
        ∫ u in configurationTarget a.1.1 a.1.2 ×ˢ configurationTarget a.2.1 a.2.2,
          tripleValue G R₁ R₂ a e (u, v) ∂(volume.prod volume) := by
  dsimp only
  set s : Fin k → G.S := fun r => (extChartAt (𝓡 n) (e r)).symm (v r)
  have := sigmaFinite_volume_configuration (n := n) (K := K₁) (m := m₁)
  have := sigmaFinite_volume_configuration (n := n) (K := K₂) (m := m₂)
  by_cases hw : seamWeight G.seamOrientation e s = 0
  · have h0 : ∀ u, tripleValue G R₁ R₂ a e (u, v) = 0 := fun u => by
      simp only [tripleValue]
      exact mul_eq_zero_of_left (mul_eq_zero_of_right _ hw) _
    simp [hw, h0]
  have := finiteDimensional_blockForms (n := n) (k := k) (D := D₁)
  have := finiteDimensional_blockForms (n := n) (k := k) (D := D₂)
  set sign : ℝ := (-1) ^ ((K₁ * (n + 1) + m₁ * n) * D₂ +
    k * n * ((K₁ * (n + 1) + m₁ * n) + (K₂ * (n + 1) + m₂ * n)))
  set B := seamWeight G.seamOrientation e s •
    (wedgePair [] (powerTangent e v ∘ seamBasis n k) D₁ D₂).bilinearComp
      (ContinuousAlternatingMap.compContinuousLinearMapCLM (powerDeriv G.seam₁ s))
      (ContinuousAlternatingMap.compContinuousLinearMapCLM (powerDeriv G.seam₂ s))
  have hB : ∀ A C, B A C = seamWeight G.seamOrientation e s *
      wedgeValue [(⟨D₁, A.compContinuousLinearMap (powerDeriv G.seam₁ s)⟩ :
          HomForm (PowerVector n k)),
          ⟨D₂, C.compContinuousLinearMap (powerDeriv G.seam₂ s)⟩]
        (powerTangent e v ∘ seamBasis n k) := fun A C => rfl
  have hinj : Injective s := hv.2
  rw [← hB, apply_setIntegral_setIntegral B (hf₁ hw) (hf₂ hw), setIntegral_prod _ hI,
    ← integral_const_mul]
  have hval : ∀ u₁ u₂, B (fibreValue P₁.orientation P₁.boundaryOrientation R₁ D₁ a.1.1 a.1.2
        (G.seam₁ ∘ s) u₁)
      (fibreValue P₂.orientation P₂.boundaryOrientation R₂ D₂ a.2.1 a.2.2 (G.seam₂ ∘ s) u₂) =
        sign * tripleValue G R₁ R₂ a e ((u₁, u₂), v) := fun u₁ u₂ =>
    (hB _ _).trans (seamWeight_mul_fibreValue_pair G hR₁ hR₂ hD (a := a) (e := e) u₁ u₂ v)
  simp only [← integral_const_mul, hval]
  have hsub : ∀ {K m : ℕ} {Q : PolarisedManifold n} (f : G.S → Q.N) (_ : Injective f)
      (c : Fin K → Q.M) (e' : Fin m → Q.N) (u : ConfigurationVector n K m),
      u ∈ configurationTarget c e' \ fibreTarget c e' (f ∘ s) →
        ∃ j, configurationBoundaryPoint e' u j ∈ range f := by
    intro K m Q f hf c e' u hu
    by_contra hno
    push Not at hno
    exact hu.2 ⟨hu.1, Fin.append_injective_iff.2 ⟨hf.comp hinj, hu.1.2.2.2,
      fun i j h => hno j ⟨_, h⟩⟩⟩
  have hin : ∀ u₁, ∫ u₂ in fibreTarget a.2.1 a.2.2 (G.seam₂ ∘ s),
        sign * tripleValue G R₁ R₂ a e ((u₁, u₂), v) =
      ∫ u₂ in configurationTarget a.2.1 a.2.2,
        sign * tripleValue G R₁ R₂ a e ((u₁, u₂), v) := fun u₁ =>
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_target (fun u hu => hu.1)
      fun u₂ hu => by
        rw [tripleValue_eq_zero G hR₁ hR₂ hD
          (Or.inr (hseam₂ _ _ _ (hsub G.seam₂ G.seam₂_spec.2.1.injective _ _ _ hu))),
          mul_zero]).symm
  simp only [hin]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_target (fun u hu => hu.1)
    fun u₁ hu => ?_).symm
  refine setIntegral_eq_zero_of_forall_eq_zero fun u₂ _ => ?_
  rw [tripleValue_eq_zero G hR₁ hR₂ hD
    (Or.inl (hseam₁ _ _ _ (hsub G.seam₁ G.seam₁_spec.2.1.injective _ _ _ hu))), mul_zero]

omit hR₁ hR₂ hD hseam₁ hseam₂

variable (R₁ R₂) (σ : Fin K₁ ⊕ Fin K₂ ≃ Fin K) (ρ : Fin m₁ ⊕ Fin m₂ ≃ Fin m) (d : Fin k → ℕ)
  (D₁ D₂)
  (L : (Fin K₁ → P₁.M) → (Fin m₁ → P₁.N) → (Fin K₂ → P₂.M) → (Fin m₂ → P₂.N) →
    List (HomForm (ConfigurationVector n K₁ m₁ × ConfigurationVector n K₂ m₂)))
  (C : (Fin K₁ → P₁.M) → (Fin m₁ → P₁.N) → (Fin K₂ → P₂.M) → (Fin m₂ → P₂.N) → Fin k → G.S →
    List (HomForm ((ConfigurationVector n K₁ m₁ × ConfigurationVector n K₂ m₂) ×
      EuclideanSpace ℝ (Fin n))))
  (B : (Fin K → P.M) → (Fin m → P₁.N ⊕ P₂.N) →
    (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ)

/-- **Crossings against the fibre integrals.**  The densities of the crossings and the fibre
values of both pieces are assumed integrable, as both sides are Bochner integrals of them. -/
theorem configurationIntegral_crossing (c : ℝ) (hB : IsTopForm B)
    (hsupp : PieceMaps.IsOverPieces (gluedBulk G) (boundaryPieces G) σ ρ B)
    (hjoin : PieceMaps.JoinsOverPieces (gluedBulk G) (boundaryPieces G) σ ρ B
      fun x₁ y₁ x₂ y₂ w₁ w₂ => (wedgeValue (L x₁ y₁ x₂ y₂ ++ List.ofFn fun j =>
        ⟨d j, seamFibre G.seamOrientation (d j) (C x₁ y₁ x₂ y₂ j)⟩) (pairFrame w₁ w₂) : ℂ))
    (hC : ∀ x₁ y₁ x₂ y₂ j s, degreeSum (C x₁ y₁ x₂ y₂ j s) = d j + n)
    (hCint : ∀ x₁ y₁ x₂ y₂, (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x₁ v)) →
      (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x₂ v)) → (∀ v, y₁ v ∉ range G.seam₁) →
      (∀ v, y₂ v ∉ range G.seam₂) →
        ∀ j c, Integrable (seamDensity G.seamOrientation (d j) (C x₁ y₁ x₂ y₂ j) c))
    (hL : ∀ x₁ y₁ x₂ y₂, degreeSum (L x₁ y₁ x₂ y₂) + ∑ j, d j =
      (K₁ * (n + 1) + m₁ * n) + (K₂ * (n + 1) + m₂ * n))
    (hR₁ : ∀ x y, degreeSum (R₁ x y) = D₁ + (K₁ * (n + 1) + m₁ * n))
    (hR₂ : ∀ x y, degreeSum (R₂ x y) = D₂ + (K₂ * (n + 1) + m₂ * n))
    (hD : D₁ + D₂ = k * n) (hnk : n = 0 → k ≤ 1)
    (hseam₁ : ∀ x (s : Fin k → G.S) y, (∃ v, y v ∈ range G.seam₁) →
      wedgeForm (D₁ + (K₁ * (n + 1) + m₁ * n)) (R₁ x (Fin.append (G.seam₁ ∘ s) y)) = 0)
    (hseam₂ : ∀ x (s : Fin k → G.S) y, (∃ v, y v ∈ range G.seam₂) →
      wedgeForm (D₂ + (K₂ * (n + 1) + m₂ * n)) (R₂ x (Fin.append (G.seam₂ ∘ s) y)) = 0)
    (hbig : ∀ x₁ y₁ x₂ y₂, (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x₁ v)) →
      (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x₂ v)) → (∀ v, y₁ v ∉ range G.seam₁) →
      (∀ v, y₂ v ∉ range G.seam₂) → ∀ (s : Fin k → G.S) w,
        wedgeValue ((L x₁ y₁ x₂ y₂).map (·.comp (ContinuousLinearMap.fst ℝ _ (PowerVector n k))) ++
            crossingForms fun j => C x₁ y₁ x₂ y₂ j (s j))
          (w : Fin ((K₁ * (n + 1) + m₁ * n) + (K₂ * (n + 1) + m₂ * n) + k * n) → _) =
        c * wedgeValue ((R₁ x₁ (Fin.append (G.seam₁ ∘ s) y₁)).map (·.comp (bigFst G s)) ++
          (R₂ x₂ (Fin.append (G.seam₂ ∘ s) y₂)).map (·.comp (bigSnd G s))) w)
    (hint : ∀ a e, IntegrableOn (tripleValue G R₁ R₂ a e)
      ((configurationTarget a.1.1 a.1.2 ×ˢ configurationTarget a.2.1 a.2.2) ×ˢ
        (univ.pi fun r => (extChartAt (𝓡 n) (e r)).target))
      ((volume.prod volume).prod volume))
    (hfib₁ : ∀ (b : (Fin K₁ → P₁.M) × (Fin m₁ → P₁.N)) (e : Fin k → G.S),
      ∀ᵐ v : PowerVector n k, v ∈ powerTarget e →
        seamWeight G.seamOrientation e (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) ≠ 0 →
        IntegrableOn (fibreValue P₁.orientation P₁.boundaryOrientation R₁ D₁ b.1 b.2
            (G.seam₁ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r)))
          (fibreTarget b.1 b.2 (G.seam₁ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r))))
    (hfib₂ : ∀ (b : (Fin K₂ → P₂.M) × (Fin m₂ → P₂.N)) (e : Fin k → G.S),
      ∀ᵐ v : PowerVector n k, v ∈ powerTarget e →
        seamWeight G.seamOrientation e (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) ≠ 0 →
        IntegrableOn (fibreValue P₂.orientation P₂.boundaryOrientation R₂ D₂ b.1 b.2
            (G.seam₂ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r)))
          (fibreTarget b.1 b.2 (G.seam₂ ∘ fun r => (extChartAt (𝓡 n) (e r)).symm (v r)))) :
    IsConfigurationIntegrable P.orientation (P₁.boundaryOrientation.sum P₂.boundaryOrientation) B ∧
      configurationIntegral P.orientation (P₁.boundaryOrientation.sum P₂.boundaryOrientation) B =
        (splitSign n σ ρ * c * (-1) ^ (n * ∑ j : Fin k, (j : ℕ) * d j +
            (K₁ * (n + 1) + m₁ * n) * D₂ +
            k * n * ((K₁ * (n + 1) + m₁ * n) + (K₂ * (n + 1) + m₂ * n))) : ℝ) *
          configurationIntegral P.orientation G.seamOrientation
            fun (_ : Fin 0 → P.M) (s : Fin k → G.S)
              (w : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) =>
            (wedgeValue
              [⟨D₁, seamPullback G G.seam₁
                  (fibreForm P₁.orientation P₁.boundaryOrientation R₁ D₁) s⟩,
                ⟨D₂, seamPullback G G.seam₂
                  (fibreForm P₂.orientation P₂.boundaryOrientation R₂ D₂) s⟩]
              (fun i => (w i).2) : ℂ) := by
  classical
  have := sigmaFinite_volume_configuration (n := n) (K := K₁) (m := m₁)
  have := sigmaFinite_volume_configuration (n := n) (K := K₂) (m := m₂)
  have := sigmaFinite_volume_tuple k n
  obtain ⟨S₁, hS₁, hS₁'⟩ := exists_finset_partitionWeight n K₁ m₁ P₁.M P₁.N
  obtain ⟨S₂, hS₂, hS₂'⟩ := exists_finset_partitionWeight n K₂ m₂ P₂.M P₂.N
  set Se := Fintype.piFinset fun _ : Fin k => seamCharts (n := n) (S := G.S)
  set t := fun a : ((Fin K₁ → P₁.M) × (Fin m₁ → P₁.N)) × ((Fin K₂ → P₂.M) × (Fin m₂ → P₂.N)) =>
    configurationTarget (n := n) a.1.1 a.1.2 ×ˢ configurationTarget (n := n) a.2.1 a.2.2
  set box := fun e : Fin k → G.S =>
    univ.pi fun r => (extChartAt (𝓡 n) (e r)).target
  set T := tripleValue G R₁ R₂
  set μ := (volume : Measure (ConfigurationVector n K₁ m₁)).prod
    (volume : Measure (ConfigurationVector n K₂ m₂))
  set sB : ℝ := (-1) ^ (n * ∑ j : Fin k, (j : ℕ) * d j)
  set sS : ℝ := (-1) ^ ((K₁ * (n + 1) + m₁ * n) * D₂ +
    k * n * ((K₁ * (n + 1) + m₁ * n) + (K₂ * (n + 1) + m₂ * n))) with hsS
  have hI : ∀ a e, Integrable (T a e) ((μ.restrict (t a)).prod (volume.restrict (box e))) :=
    fun a e => by rw [Measure.prod_restrict]; exact hint a e
  set J := fun a e u => ∫ v in box e, T a e (u, v)
  have hJ : ∀ a e, IntegrableOn (J a e) (t a) μ := fun a e => (hI a e).integral_prod_left
  have hmeas : ∀ a, MeasurableSet (PieceMaps.piecesTarget (gluedBulk G) (boundaryPieces G)
      (K₁ := K₁) (K₂ := K₂) (m₁ := m₁) (m₂ := m₂) a) := fun a => by
    have h := (measurableEmbedding_splitVector (n := n) σ ρ).measurable
      (PieceMaps.measurableSet_mixedTarget (Φ := gluedBulk G) (Ψ := boundaryPieces G)
        (c := (PieceMaps.splitChart σ ρ a).1) (e := (PieceMaps.splitChart σ ρ a).2))
    rwa [PieceMaps.preimage_mixedTarget] at h
  have hsubT : ∀ a, PieceMaps.piecesTarget (gluedBulk G) (boundaryPieces G) a ⊆ t a :=
    fun a u hu => ⟨hu.1.1, hu.2.1⟩
  -- The integrand over the pieces.
  set H : (Fin K₁ → P₁.M) → (Fin m₁ → P₁.N) → (Fin K₂ → P₂.M) → (Fin m₂ → P₂.N) →
      (Fin (K₁ * (n + 1) + m₁ * n) → ConfigurationVector n K₁ m₁) →
      (Fin (K₂ * (n + 1) + m₂ * n) → ConfigurationVector n K₂ m₂) → ℂ :=
    fun x₁ y₁ x₂ y₂ w₁ w₂ => (wedgeValue (L x₁ y₁ x₂ y₂ ++ List.ofFn fun j =>
      ⟨d j, seamFibre G.seamOrientation (d j) (C x₁ y₁ x₂ y₂ j)⟩) (pairFrame w₁ w₂) : ℂ)
  have hpv : ∀ a, EqOn (PieceMaps.piecesValue P₁.orientation P₂.orientation P₁.boundaryOrientation
        P₂.boundaryOrientation H a) (fun u => ((sB * c * ∑ e ∈ Se, J a e u : ℝ) : ℂ))
      (PieceMaps.piecesTarget (gluedBulk G) (boundaryPieces G) a) := by
    intro a u hu
    obtain ⟨⟨-, hx₁, hy₁⟩, ⟨-, hx₂, hy₂⟩⟩ := hu
    simp only [PieceMaps.piecesValue, H]
    rw [← Complex.ofReal_mul, Complex.ofReal_inj,
      wedgeValue_seamFibre_eq_sum _ d _ (fun j s => hC _ _ _ _ j s) (hL _ _ _ _)
        (fun j cc => hCint _ _ _ _ hx₁ hx₂ hy₁ hy₂ j cc), Finset.mul_sum Se, Finset.mul_sum Se]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [J]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [T, tripleValue, sB]
    rw [hbig _ _ _ _ hx₁ hx₂ hy₁ hy₂]
    ring
  have hintB : ∀ a, IntegrableOn (PieceMaps.piecesValue P₁.orientation P₂.orientation
      P₁.boundaryOrientation P₂.boundaryOrientation H a)
      (PieceMaps.piecesTarget (gluedBulk G) (boundaryPieces G) a) (volume.prod volume) := fun a =>
    IntegrableOn.congr_fun (Integrable.ofReal ((integrable_finsetSum Se fun e _ =>
      (hJ a e).mono_set (hsubT a)).const_mul (sB * c))) (hpv a).symm (hmeas a)
  obtain ⟨hBint, hBval⟩ := PieceMaps.configurationIntegral_joinedPieces hB hsupp hjoin hS₁' hS₂'
    fun a _ => hintB a
  refine ⟨hBint, ?_⟩
  -- Configurations off the pieces do not count.
  have hpieces : ∀ a e, ∫ u in PieceMaps.piecesTarget (gluedBulk G) (boundaryPieces G) a,
      J a e u ∂μ = ∫ u in t a, J a e u ∂μ := fun a e => by
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_target.prod measurableSet_target).nullMeasurableSet (hsubT a) ?_).symm
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_isInteriorPoint_configurationBulkPoint (m := m₁) a.1.1),
      Measure.quasiMeasurePreserving_snd.ae
        (ae_isInteriorPoint_configurationBulkPoint (m := m₂) a.2.1)] with u hi₁ hi₂ hu
    obtain ⟨⟨ht₁, ht₂⟩, hno⟩ := hu
    refine setIntegral_eq_zero_of_forall_eq_zero fun v _ => ?_
    by_cases h₁ : ∃ j, configurationBoundaryPoint a.1.2 u.1 j ∈ range G.seam₁
    · exact tripleValue_eq_zero G hR₁ hR₂ hD (Or.inl (hseam₁ _ _ _ h₁))
    by_cases h₂ : ∃ j, configurationBoundaryPoint a.2.2 u.2 j ∈ range G.seam₂
    · exact tripleValue_eq_zero G hR₁ hR₂ hD (Or.inr (hseam₂ _ _ _ h₂))
    exact absurd ⟨⟨ht₁, hi₁ ht₁.1, fun j hj => h₁ ⟨j, hj⟩⟩,
      ht₂, hi₂ ht₂.1, fun j hj => h₂ ⟨j, hj⟩⟩ hno
  -- The side of the seam.
  have hseam : ∀ e : Fin k → G.S, IntegrableOn (fun v : PowerVector n k =>
      seamWeight G.seamOrientation e (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) *
        wedgeValue [(⟨D₁, seamPullback G G.seam₁ (fibreForm P₁.orientation P₁.boundaryOrientation
            R₁ D₁) fun r => (extChartAt (𝓡 n) (e r)).symm (v r)⟩ : HomForm (PowerVector n k)),
          ⟨D₂, seamPullback G G.seam₂ (fibreForm P₂.orientation P₂.boundaryOrientation
            R₂ D₂) fun r => (extChartAt (𝓡 n) (e r)).symm (v r)⟩]
          (powerTangent e v ∘ seamBasis n k)) (powerTarget e) ∧
      ∫ v in powerTarget e,
      seamWeight G.seamOrientation e (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) *
        wedgeValue [(⟨D₁, seamPullback G G.seam₁ (fibreForm P₁.orientation P₁.boundaryOrientation
            R₁ D₁) fun r => (extChartAt (𝓡 n) (e r)).symm (v r)⟩ : HomForm (PowerVector n k)),
          ⟨D₂, seamPullback G G.seam₂ (fibreForm P₂.orientation P₂.boundaryOrientation
            R₂ D₂) fun r => (extChartAt (𝓡 n) (e r)).symm (v r)⟩]
          (powerTangent e v ∘ seamBasis n k) =
      sS * ∑ a ∈ S₁ ×ˢ S₂, ∫ u in t a, J a e u ∂μ := fun e => by
    have hset : powerTarget (n := n) e =ᵐ[volume] box e := by
      filter_upwards [ae_mem_powerTarget hnk e] with v hv
      exact propext ⟨fun h r _ => h.1 r, hv⟩
    have hK : ∀ a, IntegrableOn (fun v => ∫ u in t a, T a e (u, v) ∂μ) (box e) :=
      fun a => (hI a e).integral_prod_right
    have hsec : ∀ᵐ v, v ∈ powerTarget e → ∀ a ∈ S₁ ×ˢ S₂,
        Integrable (fun u => T a e (u, v)) (μ.restrict (t a)) := by
      have h : ∀ᵐ v, v ∈ box e → ∀ a ∈ S₁ ×ˢ S₂,
          Integrable (fun u => T a e (u, v)) (μ.restrict (t a)) :=
        (ae_restrict_iff' (MeasurableSet.univ_pi fun r =>
          (isOpen_extChartAt_target (e r)).measurableSet)).1
            ((eventually_all_finset _).2 fun a _ => (hI a e).prod_left_ae)
      filter_upwards [h] with v hv hmem
      exact hv fun r _ => hmem.1 r
    have key : ∀ g : PowerVector n k → ℝ, (∀ᵐ v, v ∈ powerTarget e →
        g v = sS * ∑ a ∈ S₁ ×ˢ S₂, ∫ u in t a, T a e (u, v) ∂μ) →
        IntegrableOn g (powerTarget e) ∧ ∫ v in powerTarget e, g v =
          sS * ∑ a ∈ S₁ ×ˢ S₂, ∫ u in t a, J a e u ∂μ := fun g hg => by
      refine ⟨?_, ?_⟩
      · have hsub : powerTarget (n := n) e ⊆ box e := fun v hv r _ => hv.1 r
        have hs : IntegrableOn (fun v => sS * ∑ a ∈ S₁ ×ˢ S₂, ∫ u in t a, T a e (u, v) ∂μ)
            (powerTarget e) :=
          (integrable_finsetSum (S₁ ×ˢ S₂) fun a _ => (hK a).mono_set hsub).const_mul sS
        refine Integrable.congr hs ?_
        filter_upwards [ae_restrict_mem measurableSet_powerTarget, ae_restrict_of_ae hg]
          with v hm hv
        exact (hv hm).symm
      · rw [setIntegral_congr_ae measurableSet_powerTarget hg, setIntegral_congr_set hset,
          integral_const_mul, integral_finsetSum _ fun a _ => hK a]
        exact congrArg _ (Finset.sum_congr rfl fun a _ =>
          (integral_integral_swap (f := fun u v => T a e (u, v)) (hI a e)).symm)
    refine key _ ?_
    filter_upwards [hsec, (eventually_all_finset S₁).2 fun b _ => hfib₁ b e,
      (eventually_all_finset S₂).2 fun b _ => hfib₂ b e] with v hv h₁ h₂ hmem
    rw [Finset.mul_sum, Finset.sum_product]
    have hterm := fun b₁ (hb₁ : b₁ ∈ S₁) b₂ (hb₂ : b₂ ∈ S₂) =>
      seamWeight_mul_fibreIntegral_pair G hR₁ hR₂ hD hseam₁ hseam₂ (a := (b₁, b₂)) hmem
        (hv hmem _ (Finset.mem_product.2 ⟨hb₁, hb₂⟩)) (h₁ b₁ hb₁ hmem) (h₂ b₂ hb₂ hmem)
    rw [← Finset.sum_congr rfl fun b₁ hb₁ => Finset.sum_congr rfl (hterm b₁ hb₁)]
    set s : Fin k → G.S := fun r => (extChartAt (𝓡 n) (e r)).symm (v r)
    set B' := seamWeight G.seamOrientation e s •
      (wedgePair [] (powerTangent e v ∘ seamBasis n k) D₁ D₂).bilinearComp
        (ContinuousAlternatingMap.compContinuousLinearMapCLM (powerDeriv G.seam₁ s))
        (ContinuousAlternatingMap.compContinuousLinearMapCLM (powerDeriv G.seam₂ s))
    show B' (fibreForm _ _ R₁ D₁ (G.seam₁ ∘ s)) (fibreForm _ _ R₂ D₂ (G.seam₂ ∘ s)) =
      ∑ b₁ ∈ S₁, ∑ b₂ ∈ S₂, B' (∫ u in fibreTarget b₁.1 b₁.2 (G.seam₁ ∘ s), _)
        (∫ u in fibreTarget b₂.1 b₂.2 (G.seam₂ ∘ s), _)
    simp only [fibreForm_eq_sum hS₁, fibreForm_eq_sum hS₂, map_sum, sum_apply]
    exact Finset.sum_comm
  -- The integral over tuples of seam points.
  let c₀ : Fin 0 → P.M := fun i => i.elim0
  set F : (Fin 0 → P.M) → (Fin k → G.S) →
      (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ :=
    fun _ s w => (wedgeValue
      [⟨D₁, seamPullback G G.seam₁ (fibreForm P₁.orientation P₁.boundaryOrientation R₁ D₁) s⟩,
        ⟨D₂, seamPullback G G.seam₂ (fibreForm P₂.orientation P₂.boundaryOrientation R₂ D₂) s⟩]
      (fun i => (w i).2) : ℂ)
  have hFS : configurationIntegral P.orientation G.seamOrientation F =
      ((∑ e ∈ Se, sS * ∑ a ∈ S₁ ×ˢ S₂, ∫ u in t a, J a e u ∂μ : ℝ) : ℂ) := by
    have hker : ∀ (c₁ : Fin 0 → P.M) (e : Fin k → G.S),
        configurationIntegrand P.orientation G.seamOrientation F c₁ e = fun u =>
          ((seamWeight G.seamOrientation e (fun r => (extChartAt (𝓡 n) (e r)).symm (u.2 r)) *
            wedgeValue [(⟨D₁, seamPullback G G.seam₁ (fibreForm P₁.orientation
                P₁.boundaryOrientation R₁ D₁) fun r => (extChartAt (𝓡 n) (e r)).symm (u.2 r)⟩ :
                  HomForm (PowerVector n k)),
              ⟨D₂, seamPullback G G.seam₂ (fibreForm P₂.orientation P₂.boundaryOrientation
                R₂ D₂) fun r => (extChartAt (𝓡 n) (e r)).symm (u.2 r)⟩]
              (powerTangent e u.2 ∘ seamBasis n k) : ℝ) : ℂ) := fun c₁ e => by
      funext u
      simp only [configurationIntegrand, F, snd_configurationFrame_eq, Finset.univ_eq_empty,
        Finset.prod_empty, one_mul, seamWeight, configurationSign]
      push_cast
      ring
    have hFint : IsConfigurationIntegrable P.orientation G.seamOrientation F := by
      constructor
      · exact (Supplements.isTopForm_wedgeValue_snd _).isConfigurationForm
      · intro c₁ e
        rw [hker]
        have hP : IsProbabilityMeasure
            (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))) := ⟨by simp [volume_pi]⟩
        have hmp : MeasurePreserving (Prod.snd : ConfigurationVector n 0 k → PowerVector n k)
            volume volume := ⟨measurable_snd, by
          rw [Measure.volume_eq_prod, Measure.map_snd_prod, measure_univ, one_smul]⟩
        have hsub : configurationTarget (n := n) c₁ e ⊆
            (Prod.snd : ConfigurationVector n 0 k → PowerVector n k) ⁻¹' powerTarget e :=
          fun u hu => ⟨hu.2.1, hu.2.2.2⟩
        refine IntegrableOn.mono_set ?_ hsub
        have hg := Complex.ofRealCLM.integrable_comp (hseam e).1
        exact ((hmp.restrict_preimage measurableSet_powerTarget).integrable_comp
          hg.aestronglyMeasurable).2 hg
    rw [configurationIntegral, if_pos hFint,
      finsum_eq_sum_of_support_subset _ (s := {c₀} ×ˢ Se)]
    · rw [Finset.sum_product, Finset.sum_singleton, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hker, configurationTarget_eq_powerTarget, _root_.BVBFV.setIntegral_snd (powerTarget e)
        fun v => ((seamWeight G.seamOrientation e (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) *
            wedgeValue [(⟨D₁, seamPullback G G.seam₁ (fibreForm P₁.orientation
                P₁.boundaryOrientation R₁ D₁) fun r => (extChartAt (𝓡 n) (e r)).symm (v r)⟩ :
                  HomForm (PowerVector n k)),
              ⟨D₂, seamPullback G G.seam₂ (fibreForm P₂.orientation P₂.boundaryOrientation
                R₂ D₂) fun r => (extChartAt (𝓡 n) (e r)).symm (v r)⟩]
              (powerTangent e v ∘ seamBasis n k) : ℝ) : ℂ), integral_complex_ofReal, (hseam e).2]
    · rintro ⟨c₁, e⟩ hce
      by_contra hnot
      obtain ⟨r, hr⟩ : ∃ r, e r ∉ seamCharts (n := n) (S := G.S) := by
        by_contra hall
        push Not at hall
        exact hnot (Finset.mem_coe.2 (Finset.mem_product.2
          ⟨Finset.mem_singleton.2 (funext fun i => i.elim0), Fintype.mem_piFinset.2 hall⟩))
      refine hce (setIntegral_eq_zero_of_forall_eq_zero fun u _ => ?_)
      have h0 : (Manifold.chartPartition (𝓡 n) G.S).1 (e r)
          ((extChartAt (𝓡 n) (e r)).symm (u.2 r)) = 0 := by
        by_contra h
        exact hr ((Set.Finite.mem_toFinset _).2 fun h0 => h (congrFun h0 _))
      rw [hker, Complex.ofReal_eq_zero, seamWeight,
        Finset.prod_eq_zero (Finset.mem_univ r) h0, zero_mul, zero_mul]
  have hleft : ∀ a, ∫ u in PieceMaps.piecesTarget (gluedBulk G) (boundaryPieces G) a,
      PieceMaps.piecesValue P₁.orientation P₂.orientation P₁.boundaryOrientation
        P₂.boundaryOrientation H a u ∂μ =
      ((sB * c * ∑ e ∈ Se, ∫ u in t a, J a e u ∂μ : ℝ) : ℂ) := fun a => by
    rw [setIntegral_congr_fun (hmeas a) (hpv a), integral_complex_ofReal, integral_const_mul,
      integral_finsetSum _ fun e _ => (hJ a e).mono_set (hsubT a)]
    simp only [hpieces]
  rw [hBval, Finset.sum_congr rfl fun a _ => hleft a, hFS, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm, add_assoc, pow_add, ← hsS]
  have hsq : sS * sS = 1 := by rw [hsS, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  linear_combination (-(splitSign n σ ρ * c * sB *
    ∑ e ∈ Se, ∑ a ∈ S₁ ×ˢ S₂, ∫ u in t a, J a e u ∂μ)) * hsq

end QuantisationTheory.BVBFV
