/-
A gauge along the image of a pair of triangles under a map of a product.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.SplitTurning
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.JoinedSystem
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.OverTriangle
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Turn

/-!
# Gauges of split triangles

Along the image under a map `Φ` of a pair of triangles, scaled to the family `i` in the turned
frame, the gauges of the two triangles together are a gauge for the frames that the derivative of
`Φ` makes of the frames of the two.

## Main definitions

* `RefinedNotions.SignedNecks.IsSplitFrame`: frames that the derivative of `Φ` makes.

## Main results

* `RefinedNotions.SignedNecks.isTriangleGauge_split`: the gauge.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FarFloer.Signs
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FloerAnalysis.Scaling (scaleToI mulI)
open FloerAnalysis.Orientation (EndLimit endRegion shiftEnd endLimit_of_convergesAtEnd)
open FarFloer.ContactIndependence (IsOverTriangle triangleStrip frameStructure cornerPoint
  cornerRep)
open Supplements.ContactIndependence (withAngle endRotation_withAngle)

noncomputable section

namespace RefinedNotions.SignedNecks

section Block

variable {d n m : ℕ} (e : FibreSplitting d n m)

/-- Blocks are invertible together. -/
theorem isUnit_blockMap {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {C : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
    (hA : IsUnit A) (hC : IsUnit C) : IsUnit (blockMap e A C) ∧
      Ring.inverse (blockMap e A C) = blockMap e (Ring.inverse A) (Ring.inverse C) := by
  let u : ((Fin m → ℂ) →L[ℝ] (Fin m → ℂ))ˣ :=
    ⟨blockMap e A C, blockMap e (Ring.inverse A) (Ring.inverse C),
      by rw [blockMap_mul, Ring.mul_inverse_cancel _ hA, Ring.mul_inverse_cancel _ hC,
        blockMap_one],
      by rw [blockMap_mul, Ring.inverse_mul_cancel _ hA, Ring.inverse_mul_cancel _ hC,
        blockMap_one]⟩
  exact ⟨u.isUnit, Ring.inverse_unit u⟩

end Block

variable {d m : ℕ} {e : FibreSplitting d 1 m}
  {X X₂ Y : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [TopologicalSpace X₂]
  [ChartedSpace (Fin 1 → ℂ) X₂] [TopologicalSpace Y] [ChartedSpace (Fin m → ℂ) Y]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ X₂]
  [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Y] {Φ : X × X₂ → Y}

section Ends

variable {r : StripRep d X} {r₂ : StripRep 1 X₂} {r' : StripRep m Y} {z : X} {z₂ : X₂} {σ : ℤˣ}
  {N N₂ T : ℝ}

/-- The map of a representative converges at an end in the chart. -/
theorem exists_map_endLimit (hr : IsFramedOn r (endRegion σ N)) (he : r.HasEnd z σ) :
    ∃ R : ℝ, (∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
        r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) ∧
      EndLimit (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p))
        (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z) σ := by
  obtain ⟨-, -, -, -, ⟨R, hR⟩, hm, -⟩ := he
  have hmem : ∀ p ∈ endRegion σ (max N R), p ∈ endRegion σ N ∧
      r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := fun p hp => by
    have h : max N R < ((σ : ℤ) : ℝ) * p.2 := hp.2
    simp only [max_lt_iff] at h
    exact ⟨⟨hp.1, h.1⟩, hR p hp.1 h.2.le⟩
  exact ⟨R, hR, endLimit_of_convergesAtEnd (R := max N R) (fun p hp =>
    (FloerTheory.RectangleSigns.contDiffWithinAt_chart_map_of_isFramedOn hr (hmem p hp).1
      (hmem p hp).2).mono fun q hq => (hmem q hq).1) contDiffOn_const hm⟩

/-- A representative over a triangle has a frame beyond the time one. -/
theorem isFramedOn_endRegion {Tα Tβ Tγ : Set X} {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} (hr : IsOverTriangle r K ψ) (σ : ℤˣ) :
    IsFramedOn r (endRegion σ 1) :=
  ⟨fun p hp => hr.2.1 p (endRegion_one_subset_triangleStrip σ hp), hr.2.2.1.mono
    (prod_mono (endRegion_one_subset_triangleStrip σ) Subset.rfl)⟩

/-- **The ends of a gauge of blocks.** -/
theorem endLimit_split (hr : IsFramedOn r (endRegion σ N)) (he : r.HasEnd z σ)
    (hr₂ : IsFramedOn r₂ (endRegion σ N₂)) (he₂ : r₂.HasEnd z₂ σ) {S : Set (X × X₂)}
    (hS : IsOpen S) (hz : (z, z₂) ∈ S)
    (hΦ : ContMDiffOn ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin m → ℂ) ∞ Φ S)
    (hm : ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 → r'.map p = Φ (r.map p, r₂.map p) ∧
      r'.frame p = splitMap e (splitDeriv m Φ r r₂ p) (r.frame p) (r₂.frame p))
    {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {B : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    {a : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {b : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hA : EndLimit (fun p => r.frameInChart z p * A p) a σ)
    (hB : EndLimit (fun p => r₂.frameInChart z₂ p * B p) b σ) :
    EndLimit (fun p => (r'.frameInChart (Φ (z, z₂)) p).comp (blockMap e (A p) (B p)))
      (fun s => splitMap e (pairDeriv Φ (z, z₂)) (a s) (b s)) σ := by
  obtain ⟨R, hR, hf⟩ := exists_map_endLimit hr he
  obtain ⟨R₂, hR₂, hf₂⟩ := exists_map_endLimit hr₂ he₂
  have h := endLimit_pair (k := m) (e := e) (R := max R R₂) hS hz hΦ hf
    (fun p hp hT => hR p hp ((le_max_left _ _).trans hT)) hf₂
    (fun p hp hT => hR₂ p hp ((le_max_right _ _).trans hT))
    (A := fun p => (r.frame p).comp (A p)) (B := fun p => (r₂.frame p).comp (B p)) hA hB
  refine h.congr (T₀ := T) fun p hp hT => ?_
  obtain ⟨h₁, h₂⟩ := hm p hp hT
  rw [← splitMap_comp_blockMap, ← h₂, ← h₁]
  rfl

end Ends

variable {Tα Tβ Tγ : Set X} {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v}
  {Tα₂ Tβ₂ Tγ₂ : Set X₂} {x₂ y₂ v₂ : X₂} {ψ₂ : TriangleClass Tα₂ Tβ₂ Tγ₂ x₂ y₂ v₂}
  {Tα' Tβ' Tγ' : Set Y}

/-- The frames of `F'` along the images under `Φ` of pairs of points of the three subsets are those
that the derivative of `Φ` makes of the frames of `F` and `F₂`. -/
structure IsSplitFrame (e : FibreSplitting d 1 m) (Φ : X × X₂ → Y)
    (F : FramedTriple (d := d) Tα Tβ Tγ) (F₂ : FramedTriple (d := 1) Tα₂ Tβ₂ Tγ₂)
    (F' : FramedTriple (d := m) Tα' Tβ' Tγ') : Prop where
  frame_α : ∀ q ∈ Tα, ∀ q₂ ∈ Tα₂, Φ (q, q₂) ∈ Tα' ∧ (F'.ab.frameα (Φ (q, q₂))).restrictScalars ℝ =
    splitMap e (pairDeriv Φ (q, q₂)) ((F.ab.frameα q).restrictScalars ℝ)
      ((F₂.ab.frameα q₂).restrictScalars ℝ)
  frame_β : ∀ q ∈ Tβ, ∀ q₂ ∈ Tβ₂, Φ (q, q₂) ∈ Tβ' ∧ (F'.ab.frameβ (Φ (q, q₂))).restrictScalars ℝ =
    splitMap e (pairDeriv Φ (q, q₂)) ((F.ab.frameβ q).restrictScalars ℝ)
      ((F₂.ab.frameβ q₂).restrictScalars ℝ)
  frame_γ : ∀ q ∈ Tγ, ∀ q₂ ∈ Tγ₂, Φ (q, q₂) ∈ Tγ' ∧ (F'.ac.frameβ (Φ (q, q₂))).restrictScalars ℝ =
    splitMap e (pairDeriv Φ (q, q₂)) ((F.ac.frameβ q).restrictScalars ℝ)
      ((F₂.ac.frameβ q₂).restrictScalars ℝ)

variable {r : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {r₂ : StripRep 1 X₂} {K₂ : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) X₂}

omit [IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ X₂] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Y] in
/-- The edges of a representative on the triangle. -/
theorem map_edge_mem_triangle (hr : IsOverTriangle r K ψ) (t : ℝ) :
    r.map (1, t) ∈ Tα ∧ (t < 0 → r.map (0, t) ∈ Tβ) ∧ (0 < t → r.map (0, t) ∈ Tγ) := by
  have key : ∀ c ∈ ({0, 1} : Set ℝ), (c, t) ∈ triangleStrip → ∃ (Tδ : Set X) (q : X),
      q = r.map (c, t) ∧ (c = 1 → q ∈ Tα) ∧ (c = 0 → q ∈ Tδ) ∧ (t < 0 → Tδ = Tβ) ∧
        (0 < t → Tδ = Tγ) := fun c hc hp => by
    obtain ⟨Tδ, w, ι, φ, hι, hev, hβ, hγ⟩ := exists_window hr hp
    have h := FloerAnalysis.Orientation.map_edge_mem hι t
    refine ⟨Tδ, (reparam r ι).map (c, t), congrArg r.map hev.self_of_nhds, ?_, ?_, hβ, hγ⟩
    · rintro rfl
      exact h.1
    · rintro rfl
      exact h.2
  refine ⟨?_, fun ht => ?_, fun ht => ?_⟩
  · obtain ⟨Tδ, q, rfl, h, -⟩ := key 1 (by simp) ⟨⟨by simp, mem_univ _⟩, fun h =>
      one_ne_zero (congrArg Prod.fst (mem_singleton_iff.1 h))⟩
    exact h rfl
  · obtain ⟨Tδ, q, rfl, -, h, h', -⟩ := key 0 (by simp) ⟨⟨by simp, mem_univ _⟩, fun h =>
      ht.ne (congrArg Prod.snd (mem_singleton_iff.1 h))⟩
    exact h' ht ▸ h rfl
  · obtain ⟨Tδ, q, rfl, -, h, -, h'⟩ := key 0 (by simp) ⟨⟨by simp, mem_univ _⟩, fun h =>
      ht.ne' (congrArg Prod.snd (mem_singleton_iff.1 h))⟩
    exact h' ht ▸ h rfl

/-- A gauge carries `i` to the complex structure in the frame. -/
theorem frameStructure_mul_gauge {F : FramedTriple (d := d) Tα Tβ Tγ} {k : ℤ} {p : ℝ × ℝ}
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hr : IsOverTriangle r K ψ)
    (hI : IsComplexFamily K) (hG : IsTriangleGauge F r x y v k G) (hp : p ∈ triangleStrip) :
    frameStructure r K p * G p = G p * FloerAnalysis.Gauge.mulI d := by
  ext w : 1
  have h := hI p hp (r.map p) (r.frame p (G p w))
  show r.coframe p (show Fin d → ℂ from K (stripPoint p) (r.map p) (r.frame p (G p w))) =
    G p (Complex.I • w)
  rw [h, ← hG.map_smul_I p hp]
  exact DFunLike.congr_fun (hr.2.1 p hp).2 _

section Gauge

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin (d + 1) → ℂ) Y]
  [IsManifold 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Y] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω X₂] [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω Y]
  {Φ : X × X₂ → Y} {Tα' Tβ' Tγ' : Set Y}
  {ψ' : TriangleClass Tα' Tβ' Tγ' (Φ (x, x₂)) (Φ (y, y₂)) (Φ (v, v₂))}
  {r' : StripRep (d + 1) Y} {K' : EndomorphismFamily 𝓘(ℝ, Fin (d + 1) → ℂ) Y}
  {F : FramedTriple (d := d) Tα Tβ Tγ} {F₂ : FramedTriple (d := 1) Tα₂ Tβ₂ Tγ₂}
  {F' : FramedTriple (d := d + 1) Tα' Tβ' Tγ'} {k k₂ : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {G₂ : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
  {S : Set (X × X₂)}

/-- **The blocks of two gauges are a gauge** of the turned representative at the family `i`. -/
theorem isTriangleGauge_split (h : IsSplitTriangle (lastSplitting d) Φ r K r₂ r' K')
    (hr : IsOverTriangle r K ψ) (hr₂ : IsOverTriangle r₂ K₂ ψ₂) (hr' : IsOverTriangle r' K' ψ')
    (hI : IsComplexFamily K₂) (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hK' : IsTamedTriangleFamily Tα' Tβ' Tγ' K')
    (hF : IsSplitFrame (lastSplitting d) Φ F F₂ F') (hS : IsOpen S)
    (hΦ : ContMDiffOn ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Φ S)
    (hx : (x, x₂) ∈ S) (hy : (y, y₂) ∈ S) (hv : (v, v₂) ∈ S)
    (ax : F'.ab.angle (Φ (x, x₂)) = withAngle (F₂.ab.angle x₂ 0) (F.ab.angle x))
    (ay : F'.bc.angle (Φ (y, y₂)) = withAngle (F₂.bc.angle y₂ 0) (F.bc.angle y))
    (av : shiftEnd k (F'.ac.angle (Φ (v, v₂))) =
      withAngle (shiftEnd k₂ (F₂.ac.angle v₂) 0) (shiftEnd k (F.ac.angle v)))
    (hG : IsTriangleGauge F (scaledTriangleRep r K 0) x y v k G)
    (hG₂ : IsTriangleGauge F₂ r₂ x₂ y₂ v₂ k₂ G₂) :
    IsTriangleGauge F' (turnRep r' (splitTurn (lastSplitting d) r K r₂ K₂ r' K' 0)
      (splitPotential (lastSplitting d) r K r₂ 0)) (Φ (x, x₂)) (Φ (y, y₂)) (Φ (v, v₂)) k
      fun p => blockMap (lastSplitting d) (G p) (G₂ p) := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hr0 := hK.isOverTriangle_scaled hr m0
  have hI0 := isComplexFamily_scaledFamily_zero K
  set e := lastSplitting d
  set Q := splitTurn e r K r₂ K₂ r' K' 0
  have hQ1 : ∀ p ∈ triangleStrip, IsComplexAt d (d + 1) Φ (r.map p, r₂.map p) → Q p = 1 :=
    fun p hp hc => h.splitTurn_eq_one hr hr₂ hr' hI hK hK' m0 hp hc
  -- the turned frame where the derivative is complex linear
  have hframe : ∀ p ∈ triangleStrip, IsComplexAt d (d + 1) Φ (r.map p, r₂.map p) →
      (r'.frame p).comp (Q p) =
        splitMap e (splitDeriv (d + 1) Φ r r₂ p) (r.frame p) (r₂.frame p) := fun p hp hc => by
    rw [hQ1 p hp hc, ← h.frame p hp]
    rfl
  have hedge : ∀ p ∈ triangleStrip, p.1 = 0 ∨ p.1 = 1 → ∀ (f : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
      (f₂ : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)), (∀ w, r.frame p (G p w) = f w) →
      (∀ w, r₂.frame p (G₂ p w) = f₂ w) → ∀ w, r'.frame p (Q p (blockMap e (G p) (G₂ p) w)) =
        splitMap e (splitDeriv (d + 1) Φ r r₂ p) (f.restrictScalars ℝ) (f₂.restrictScalars ℝ) w :=
    fun p hp he f f₂ hf hf₂ w => by
      have e₁ := DFunLike.congr_fun (hframe p hp (h.edge p hp he)) (blockMap e (G p) (G₂ p) w)
      refine e₁.trans ?_
      rw [splitMap_apply, splitMap_apply, fst_blockMap, snd_blockMap, hf, hf₂]
      rfl
  have h1 : ∀ t : ℝ, ((1 : ℝ), t) ∈ triangleStrip := fun t => ⟨⟨by simp, mem_univ _⟩, fun h =>
    one_ne_zero (congrArg Prod.fst (mem_singleton_iff.1 h))⟩
  have h0 : ∀ t : ℝ, t ≠ 0 → ((0 : ℝ), t) ∈ triangleStrip := fun t ht =>
    ⟨⟨by simp, mem_univ _⟩, fun h => ht (congrArg Prod.snd (mem_singleton_iff.1 h))⟩
  obtain ⟨mx, my, mv⟩ := mem_inter_of_isOverTriangle hr
  obtain ⟨mx₂, my₂, mv₂⟩ := mem_inter_of_isOverTriangle hr₂
  obtain ⟨T, hT⟩ := h.ends
  have hend : ∀ p ∈ strip, 1 ≤ |p.2| → p ∈ triangleStrip := fun p hp h1 => ⟨hp, fun h0 => by
    rw [mem_singleton_iff.1 h0, Prod.snd_zero, abs_zero] at h1
    linarith⟩
  -- the frames at a corner
  have hlim : ∀ {q : X × X₂} {f' : (Fin (d + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ)}
      {f : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {f₂ : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)}
      {a' : Fin (d + 1) → ℝ} {a : Fin d → ℝ} {b : Fin 1 → ℝ},
      f'.restrictScalars ℝ = splitMap e (pairDeriv Φ q) (f.restrictScalars ℝ)
        (f₂.restrictScalars ℝ) → a' = withAngle (b 0) a → ∀ s : ℝ,
      (f'.restrictScalars ℝ).comp (FloerAnalysis.TR.endRotation a' s) =
        splitMap e (pairDeriv Φ q) (f.restrictScalars ℝ * FloerAnalysis.TR.endRotation a s)
          (f₂.restrictScalars ℝ * FloerAnalysis.TR.endRotation b s) := by
    rintro q f' f f₂ a' a b hf rfl s
    rw [hf, endRotation_withAngle, splitMap_comp_blockMap,
      show (fun _ : Fin 1 => b 0) = b from funext fun i => congrArg b (Subsingleton.elim _ _)]
    rfl
  refine ⟨?_, fun p hp => ContinuousLinearMap.isUnit_iff_bijective.1 (isUnit_blockMap e
    (ContinuousLinearMap.isUnit_iff_bijective.2 (hG.bijective p hp))
    (ContinuousLinearMap.isUnit_iff_bijective.2 (hG₂.bijective p hp))).1, fun p hp w => ?_,
    fun t w => ?_, fun t ht w => ?_, fun t ht w => ?_, ?_, ?_, ?_⟩
  · have hd := (contDiff_blockMap_pair e).comp_contDiffOn (hG.contDiffOn.prodMk hG₂.contDiffOn)
    exact hd
  · have hI' := isComplexFamily_scaledFamily_zero K'
    have e₀ := frameStructure_mul_gauge hr0 hI0 hG hp
    rw [show frameStructure (scaledTriangleRep r K 0) (scaledFamily 0 K) p =
      frameStructure r (scaledFamily 0 K) p from rfl] at e₀
    have e₁ : splitStructure e r K r₂ K₂ 0 p * blockMap e (G p) (G₂ p) =
        blockMap e (G p) (G₂ p) * FloerAnalysis.Gauge.mulI (d + 1) := by
      rw [splitStructure, blockMap_mul, ← blockMap_mulI e, blockMap_mul, e₀,
        frameStructure_mul_gauge hr₂ hI hG₂ hp]
    have e₂ := frameStructure_mul_splitTurn (e := e) hr hr₂ hr' hI hK hK' m0 hp
    have e₃ : blockMap e (G p) (G₂ p) (Complex.I • w) =
        splitStructure e r K r₂ K₂ 0 p (blockMap e (G p) (G₂ p) w) :=
      (DFunLike.congr_fun e₁ w).symm
    show r'.frame p (Q p (blockMap e (G p) (G₂ p) (Complex.I • w))) =
      Complex.I • r'.frame p (Q p (blockMap e (G p) (G₂ p) w))
    rw [e₃, show Q p (splitStructure e r K r₂ K₂ 0 p (blockMap e (G p) (G₂ p) w)) =
      frameStructure r' (scaledFamily 0 K') p (Q p (blockMap e (G p) (G₂ p) w)) from
        (DFunLike.congr_fun e₂ _).symm]
    refine (DFunLike.congr_fun (hr'.2.1 p hp).1 _).trans ?_
    exact hI' p hp _ _
  · refine (hedge _ (h1 t) (Or.inr rfl) _ _ (hG.edge_one t) (hG₂.edge_one t) w).trans ?_
    have := (hF.frame_α _ (map_edge_mem_triangle hr t).1 _ (map_edge_mem_triangle hr₂ t).1).2
    rw [← h.map _ (h1 t)] at this
    exact (DFunLike.congr_fun this w).symm
  · refine (hedge _ (h0 t ht.ne) (Or.inl rfl) _ _ (hG.edge_lower t ht) (hG₂.edge_lower t ht)
      w).trans ?_
    have := (hF.frame_β _ ((map_edge_mem_triangle hr t).2.1 ht) _
      ((map_edge_mem_triangle hr₂ t).2.1 ht)).2
    rw [← h.map _ (h0 t ht.ne)] at this
    exact (DFunLike.congr_fun this w).symm
  · refine (hedge _ (h0 t ht.ne') (Or.inl rfl) _ _ (hG.edge_upper t ht) (hG₂.edge_upper t ht)
      w).trans ?_
    have := (hF.frame_γ _ ((map_edge_mem_triangle hr t).2.2 ht) _
      ((map_edge_mem_triangle hr₂ t).2.2 ht)).2
    rw [← h.map _ (h0 t ht.ne')] at this
    exact (DFunLike.congr_fun this w).symm
  · refine ((endLimit_split (e := e) (r' := turnRep r' Q (splitPotential e r K r₂ 0))
      (T := max T 1) (isFramedOn_endRegion hr0 (-1)) hr0.2.2.2.2.2.1 (isFramedOn_endRegion hr₂ (-1))
      hr₂.2.2.2.2.2.1 hS hx hΦ (fun p hp hpT => ?_) (hG.endLimit_frameInChart hr0 hI0).1
      (hG₂.endLimit_frameInChart hr₂ hI).1).congr_limit
        fun s _ => hlim (hF.frame_β x mx.2 x₂ mx₂.2).2 ax s).convergesAtEnd
    have hT' : max T 1 ≤ -p.2 := by simpa using hpT
    have hp' := hend p hp (((le_max_right _ _).trans hT').trans (neg_le_abs _))
    exact ⟨h.map p hp', hframe p hp' ((hT p hp).1
      (((le_max_left _ _).trans hT').trans (neg_le_abs _)))⟩
  · refine ((endLimit_split (e := e)
      (r' := cornerRep (turnRep r' Q (splitPotential e r K r₂ 0)) K')
      (T := max T 1) (isFramedOn_cornerRep hr0) hr0.2.2.2.2.2.2.2 (isFramedOn_cornerRep hr₂)
      hr₂.2.2.2.2.2.2.2 hS hy hΦ (fun q hq hqT => ?_) (hG.endLimit_frameInChart hr0 hI0).2.1
      (hG₂.endLimit_frameInChart hr₂ hI).2.1).congr_limit fun s _ => hlim ?_ ay s).convergesAtEnd
    · have hT' : max T 1 ≤ -q.2 := by simpa using hqT
      have hq' := (cornerPoint_mem hq (by linarith [le_max_right T 1])).1
      exact ⟨h.map _ hq', hframe _ hq' ((hT q hq).2 (by linarith [le_max_left T 1]))⟩
    · obtain ⟨m', hf⟩ := hF.frame_γ y my.2 y₂ my₂.2
      rw [F'.frame_γ _ m', hf, F.frame_γ y my.2, F₂.frame_γ y₂ my₂.2]
  · refine ((endLimit_split (e := e) (r' := turnRep r' Q (splitPotential e r K r₂ 0))
      (T := max T 1) (isFramedOn_endRegion hr0 1) hr0.2.2.2.2.2.2.1 (isFramedOn_endRegion hr₂ 1)
      hr₂.2.2.2.2.2.2.1 hS hv hΦ (fun p hp hpT => ?_) (hG.endLimit_frameInChart hr0 hI0).2.2
      (hG₂.endLimit_frameInChart hr₂ hI).2.2).congr_limit
        fun s _ => hlim (hF.frame_γ v mv.2 v₂ mv₂.2).2 av s).convergesAtEnd
    have hT' : max T 1 ≤ p.2 := by simpa using hpT
    have hp' := hend p hp (((le_max_right _ _).trans hT').trans (le_abs_self _))
    exact ⟨h.map p hp', hframe p hp' ((hT p hp).1
      (((le_max_left _ _).trans hT').trans (le_abs_self _)))⟩

end Gauge

end RefinedNotions.SignedNecks

end
