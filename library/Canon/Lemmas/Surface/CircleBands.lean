/-
Disjoint open bands about disjoint circles, and maps that stretch them.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Surface.EmbeddedCircleBand
import Canon.Lemmas.TopManifold.DomainImage

/-!
# Bands about circles

Finitely many disjoint circles of a Riemann surface have disjoint open bands.  A function of the
height that is the identity outside `(-2, 2)` gives a map of the surface that moves the points of
the bands along their fibres and fixes all others.

## Main definitions

* `Surface.oddExt`: the odd extension of a function on the half line.
* `Surface.bandMap`: the map.

## Main results

* `Surface.exists_bands`: the bands.
* `Surface.continuousAt_bandMap`: continuity of the map.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- The odd extension of a function on the non-negative half of the line. -/
def oddExt (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < 0 then -f (-t) else f t

/-- An odd extension of a continuous function is continuous off zero. -/
theorem continuousAt_oddExt {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : t ≠ 0) :
    ContinuousAt (oddExt f) t := by
  rcases lt_or_gt_of_ne ht with h | h
  · exact ((hf.comp continuous_neg).neg.continuousAt).congr
      ((eventually_lt_nhds h).mono fun s hs => (if_pos hs).symm)
  · exact hf.continuousAt.congr
      ((eventually_gt_nhds h).mono fun s hs => (if_neg hs.not_gt).symm)

open Classical in
/-- The map that moves the points of some bands by a function of the height. -/
def bandMap {X K : Type*} (e : K → Circle × ℝ → X) (φ : ℝ → ℝ) (x : X) : X :=
  if h : ∃ q : K × Circle × ℝ, e q.1 q.2 = x then e h.choose.1 (h.choose.2.1, φ h.choose.2.2)
  else x

/-- The map on a band. -/
theorem bandMap_band {X K : Type*} {e : K → Circle × ℝ → X}
    (he : Injective fun q : K × Circle × ℝ => e q.1 q.2) (φ : ℝ → ℝ) (k : K) (p : Circle × ℝ) :
    bandMap e φ (e k p) = e k (p.1, φ p.2) := by
  have h : ∃ q : K × Circle × ℝ, e q.1 q.2 = e k p := ⟨(k, p), rfl⟩
  have hq : h.choose = (k, p) := he h.choose_spec
  rw [bandMap, dif_pos h, hq]

/-- The map off the bands. -/
theorem bandMap_of_notMem {X K : Type*} {e : K → Circle × ℝ → X} (φ : ℝ → ℝ) {x : X}
    (hx : ∀ k, x ∉ range (e k)) : bandMap e φ x = x :=
  dif_neg fun ⟨q, hq⟩ => hx q.1 ⟨q.2, hq⟩

/-- The map is continuous where the function of the height is. -/
theorem continuousAt_bandMap {X K : Type*} [TopologicalSpace X] [T2Space X] [Finite K]
    {e : K → Circle × ℝ → X} (he : ∀ k, IsOpenEmbedding (e k))
    (hinj : Injective fun q : K × Circle × ℝ => e q.1 q.2) {φ : ℝ → ℝ}
    (hφ : ∀ t, 2 ≤ |t| → φ t = t) {x : X}
    (hx : ∀ k p, e k p = x → ContinuousAt φ p.2) : ContinuousAt (bandMap e φ) x := by
  by_cases hmem : ∃ k, x ∈ range (e k)
  · obtain ⟨k, p, rfl⟩ := hmem
    rw [← (he k).continuousAt_iff]
    exact (((he k).continuous.continuousAt).comp
      (continuousAt_fst.prodMk ((hx k p rfl).comp continuousAt_snd))).congr
        (Eventually.of_forall fun q => (bandMap_band hinj φ k q).symm)
  · push Not at hmem
    have hcl : ∀ k, IsClosed (e k '' univ ×ˢ Icc (-2 : ℝ) 2) := fun k =>
      ((isCompact_univ.prod isCompact_Icc).image (he k).continuous).isClosed
    have hev : ∀ᶠ y in 𝓝 x, ∀ k, y ∉ e k '' univ ×ˢ Icc (-2 : ℝ) 2 := eventually_all.2 fun k =>
      (hcl k).isOpen_compl.eventually_mem fun h => hmem k (image_subset_range _ _ h)
    refine continuousAt_id.congr (hev.mono fun y hy => ?_)
    by_cases hy' : ∃ k, y ∈ range (e k)
    · obtain ⟨k, p, rfl⟩ := hy'
      have h2 : 2 ≤ |p.2| := le_of_not_gt fun h => hy k ⟨p, ⟨mem_univ _,
        (abs_le.1 h.le).1, (abs_le.1 h.le).2⟩, rfl⟩
      rw [bandMap_band hinj, hφ _ h2]
      rfl
    · push Not at hy'
      exact (bandMap_of_notMem φ hy').symm

/-- **Bands.**  Disjoint circles have disjoint open bands. -/
theorem exists_bands {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {K : Type*} [Finite K] {c : K → Circle → S}
    (hc : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    ∃ e : K → Circle × ℝ → S, (∀ k, IsOpenEmbedding (e k)) ∧
      (Pairwise fun i j => Disjoint (range (e i)) (range (e j))) ∧ ∀ k z, e k (z, 0) = c k z := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨o, -⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation S
  have hK : ∀ k, IsCompact (range (c k)) := fun k => isCompact_range (hc k).isEmbedding.continuous
  have hsep : ∀ k l, ∃ U V : Set S, IsOpen U ∧ IsOpen V ∧
      (k ≠ l → range (c k) ⊆ U ∧ range (c l) ⊆ V ∧ Disjoint U V) := fun k l => by
    by_cases h : k = l
    · exact ⟨∅, ∅, isOpen_empty, isOpen_empty, fun h' => absurd h h'⟩
    · obtain ⟨U, V, hU, hV, hkU, hlV, hUV⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hK k) (hK l) (hd h)
      exact ⟨U, V, hU, hV, fun _ => ⟨hkU, hlV, hUV⟩⟩
  choose U V hU hV hUV using hsep
  let N : K → Set S := fun k => ⋂ l : {l // l ≠ k}, U k l ∩ V l k
  have hN : ∀ k, IsOpen (N k) := fun k => isOpen_iInter_of_finite fun l => (hU k l).inter (hV l k)
  have hcN : ∀ k, range (c k) ⊆ N k := fun k => subset_iInter fun l =>
    subset_inter (hUV k l l.2.symm).1 (hUV l k l.2).2.1
  have hE : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  choose e he heN he0 using fun k =>
    EmbeddedCircle.exists_annulus_subset hE o (hN k) (hc k) (hcN k)
  have hopen : ∀ k, IsOpenMap (e k) := fun k => by
    have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
    let L : (EuclideanSpace ℝ (Fin 1) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearEquiv.ofFinrankEq hrank
    refine TopManifold.isOpenMap_of_injective_of_euclidean_charts (n := 2) (fun p => ?_)
      (fun y => ?_)
      (he k).isEmbedding.continuous (he k).isEmbedding.injective
    · exact ⟨((chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod
        (OpenPartialHomeomorph.refl ℝ)).transHomeomorph L.toHomeomorph,
        mem_chart_source _ p.1, mem_univ _⟩
    · exact ⟨(chartAt ℂ y).transHomeomorph
        Complex.orthonormalBasisOneI.repr.toHomeomorph, mem_chart_source ℂ y⟩
  refine ⟨e, fun k => .of_continuous_injective_isOpenMap (he k).isEmbedding.continuous
    (he k).isEmbedding.injective (hopen k), fun i j hij => ?_, he0⟩
  exact (hUV i j hij).2.2.mono
    ((heN i).trans ((iInter_subset _ ⟨j, hij.symm⟩).trans inter_subset_left))
    ((heN j).trans ((iInter_subset _ ⟨i, hij⟩).trans inter_subset_right))

end Surface

end
