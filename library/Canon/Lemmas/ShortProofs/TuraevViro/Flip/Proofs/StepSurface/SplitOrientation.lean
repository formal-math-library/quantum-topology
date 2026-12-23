/-
The orientations of the triangles of a split.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.MergeOrientation

/-!
# The orientation of the triangles after a split

When a vertex `x` is put into the positive triangle `abc` and the three new triangles are made
regular by a motion, `abx` is positive.  The motion reads in `abc` as one injective map of the
plane.

## Main definitions

* `splitChart`: the coordinates in `abc` of a place of `abx`.

## Main results

* `coneShift_rotate`: the move is symmetric in the three vertices.
* `isPositiveOrdering_split`: the new triangle is positive.
-/

open Set Filter Function AbstractSimplicialComplex TriangulationB Manifold
open scoped Topology Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The coordinates in `abc` of a place of the triangle `abx`. -/
def splitChart : E2 →L[ℝ] E2 :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) !![(1 : ℝ), 1 / 3; 0, 1 / 3]

theorem splitChart_apply (u : E2) :
    splitChart u 0 = u 0 + u 1 / 3 ∧ splitChart u 1 = u 1 / 3 := by
  constructor <;> simp [splitChart, Matrix.mulVec, dotProduct]
  all_goals ring

theorem det_splitChart : LinearMap.det splitChart.toLinearMap = 1 / 3 := by
  refine (Matrix.det_toEuclideanCLM _).trans ?_
  norm_num [Matrix.det_fin_two]

theorem splitChart_mem {t : E2} (ht : t ∈ openSimplex 2) : splitChart t ∈ openSimplex 2 := by
  obtain ⟨e0, e1⟩ := splitChart_apply t
  have h0 := ht.1 0
  have h1 := ht.1 1
  have hs := ht.2
  rw [Fin.sum_univ_two] at hs
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · show (0 : ℝ) < splitChart t 0
      rw [e0]; linarith
    · show (0 : ℝ) < splitChart t 1
      rw [e1]; linarith
  · show ∑ i, splitChart t i < 1
    rw [Fin.sum_univ_two, e0, e1]; linarith

/-- The move of the common weight is symmetric in the three vertices. -/
theorem coneShift_rotate {n : ℕ} (a b c x : Fin n) : coneShift b c a x = coneShift a b c x := by
  funext z
  rw [coneShift, coneShift, min_comm (z c) (z a), ← min_assoc, min_comm (z b) (z a), min_assoc]
  congr 2
  abel

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) 1 X] {o : Manifold.Orientation (𝓡∂ 2) X} {j : X → E2}
  {n n' : ℕ} {φ : Fin n' → Fin n} {a b c x : Fin n}

/-- **A triangle of a split is positive.** -/
theorem isPositiveOrdering_split (hj : ContMDiff (𝓡∂ 2) (𝓡 2) 1 j) (hji : Injective j)
    (hpres : o.Preserves (Orientation.euclidean 2) j)
    {K : AbstractSimplicialComplex (Fin n)} {K' : AbstractSimplicialComplex (Fin n')}
    (h : K'.stdRealization ≃ₜ X) (Ψ : K'.stdRealization ≃ₜ K.stdRealization)
    (hΨ : ∀ y, (Ψ y : Fin n → ℝ) = coneShift a b c x (FunOnFinite.linearMap ℝ ℝ φ y))
    (e : K.stdRealization ≃ₜ K.stdRealization)
    (hcard : ∀ s ∈ K'.faces, s.card ≤ 3)
    (hkeep : ∀ s ∈ K.faces, ∀ y : K.stdRealization,
      (y : Fin n → ℝ) ∈ closedFace s → (e y : Fin n → ℝ) ∈ closedFace s)
    (hrest : ∀ y : K.stdRealization, (y : Fin n → ℝ) x = 0 → e y = y)
    (hstar : ∀ s ∈ K.faces, x ∈ s → s ⊆ {a, b, c, x}) (htri : {a, b, x} ∈ K.faces)
    (hφ : Injective φ) (hrange : ∀ i, i ∈ range φ ↔ i ≠ x)
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ b ≠ c ∧ b ≠ x ∧ c ≠ x)
    {v : Fin 3 → Fin n'} (hvφ : φ (v 0) = a ∧ φ (v 1) = b ∧ φ (v 2) = c)
    (habc : (TriangulationB.ofHomeomorph K' h).IsPositiveOrdering o v)
    {G : E2 → E2}
    (hG : ∀ (t : openSimplex 2) (y : K.stdRealization),
      (y : Fin n → ℝ) = stdSimplex.map ![a, b, x] (barycentric t) →
        G t = j (h (Ψ.symm (e y))))
    (hGd : ∀ t ∈ openSimplex 2, ∃ L : E2 →L[ℝ] E2, HasFDerivAt G L t ∧
      LinearMap.det L.toLinearMap ≠ 0) :
    (TriangulationB.ofHomeomorph K (e.trans (Ψ.symm.trans h))).IsPositiveOrdering o
      ![a, b, x] := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id hne
  obtain ⟨hva, hvb, hvc⟩ := id hvφ
  have hv : Injective v := habc.1
  have hvK : Finset.univ.image v ∈ K'.faces := habc.2.choose
  let g : K'.stdRealization ≃ₜ K'.stdRealization := Ψ.trans (e.trans Ψ.symm)
  have hx0 : ∀ r : Fin n' → ℝ, FunOnFinite.linearMap ℝ ℝ φ r x = 0 := fun r =>
    linearMap_apply_notMem r fun hx => (hrange x).1 hx rfl
  have hgrest : ∀ r : K'.stdRealization, (∃ k, (r : Fin n' → ℝ) (v k) = 0) → g r = r := by
    rintro r ⟨k, hk⟩
    have hEk : FunOnFinite.linearMap ℝ ℝ φ r a = 0 ∨ FunOnFinite.linearMap ℝ ℝ φ r b = 0 ∨
        FunOnFinite.linearMap ℝ ℝ φ r c = 0 := by
      rw [← hva, ← hvb, ← hvc, linearMap_apply_injective hφ, linearMap_apply_injective hφ,
        linearMap_apply_injective hφ]
      fin_cases k
      exacts [Or.inl hk, Or.inr (Or.inl hk), Or.inr (Or.inr hk)]
    have hnn : ∀ i, 0 ≤ FunOnFinite.linearMap ℝ ℝ φ (r : Fin n' → ℝ) i := fun i => by
      rw [FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_nonneg fun l _ => (realization_subset_stdSimplex K' r.2).1 l
    have hy : (Ψ r : Fin n → ℝ) x = 0 := by rw [hΨ, coneShift_eq_self hnn hEk, hx0]
    show Ψ.symm (e (Ψ r)) = r
    rw [hrest _ hy, Ψ.symm_apply_apply]
  have hgkeep : ∀ s ∈ K'.faces, ∀ r : K'.stdRealization,
      (r : Fin n' → ℝ) ∈ closedFace s → (g r : Fin n' → ℝ) ∈ closedFace s := by
    intro s hs r hr
    by_cases hz : ∃ k, (r : Fin n' → ℝ) (v k) = 0
    · rwa [hgrest r hz]
    push Not at hz
    have hvs : Finset.univ.image v = s := Finset.eq_of_subset_of_card_le
      (fun i hi => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
        exact by_contra fun hn => hz k (hr.2 _ hn))
      (by rw [Finset.card_image_of_injective _ hv, Finset.card_fin]; exact hcard s hs)
    have hpos : ∀ k, 0 < FunOnFinite.linearMap ℝ ℝ φ (r : Fin n' → ℝ) (φ (v k)) := fun k => by
      rw [linearMap_apply_injective hφ]; exact (hr.1.1 _).lt_of_ne (hz k).symm
    obtain ⟨f, hf, hyf⟩ := mem_iUnion₂.1 (Ψ r).2
    have hxf : x ∈ f := by_contra fun hn => by
      have h0 := hyf.2 x hn
      rw [hΨ, (coneShift_apply hne _).2.2.2.1, hx0] at h0
      have := lt_min (hva ▸ hpos 0) (lt_min (hvb ▸ hpos 1) (hvc ▸ hpos 2))
      linarith
    have hey := closedFace_mono (hstar f hf hxf) (hkeep f hf _ hyf)
    refine ⟨(realization_subset_stdSimplex K' (g r).2), fun i hi => ?_⟩
    have hφi : φ i ∉ ({a, b, c, x} : Finset (Fin n)) := by
      have hix : φ i ≠ x := (hrange _).1 ⟨i, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => hi (hvs ▸ Finset.mem_image.2 ⟨0, Finset.mem_univ _, hφ (hva.trans e.symm)⟩),
        fun e => hi (hvs ▸ Finset.mem_image.2 ⟨1, Finset.mem_univ _, hφ (hvb.trans e.symm)⟩),
        fun e => hi (hvs ▸ Finset.mem_image.2 ⟨2, Finset.mem_univ _, hφ (hvc.trans e.symm)⟩),
        hix⟩
    have h0 : (Ψ (g r) : Fin n → ℝ) (φ i) = 0 := by
      show (Ψ (Ψ.symm (e (Ψ r))) : Fin n → ℝ) (φ i) = 0
      rw [Ψ.apply_symm_apply]
      exact hey.2 _ hφi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hφi
    rw [hΨ, (coneShift_apply hne _).2.2.2.2 _ hφi.1 hφi.2.1 hφi.2.2.1 hφi.2.2.2,
      linearMap_apply_injective hφ] at h0
    exact h0
  obtain ⟨m, hmc, hmi, hout, -, hm⟩ := exists_triangle_motion hv hvK hcard g hgkeep hgrest
  have hSi : Injective splitChart := (LinearMap.equivOfDetNeZero splitChart.toLinearMap
    (by rw [det_splitChart]; norm_num)).injective
  have hw : Injective ![a, b, x] := injective_vecThree h1 h3 h5
  have hwK : Finset.univ.image ![a, b, x] ∈ K.faces := by rwa [image_vecThree]
  have hin : ∀ u ∈ openSimplex 2, m u ∈ openSimplex 2 := fun u hu => by_contra fun hn =>
    hn ((hmi (hout _ hn)).symm ▸ hu)
  -- a place with its derivative known
  have hfar : HasFDerivAt (fun t => m (splitChart t)) splitChart
      (WithLp.toLp 2 ![(2 : ℝ), 0]) := by
    refine splitChart.hasFDerivAt.congr_of_eventuallyEq ?_
    have hopen : IsOpen {t : E2 | 1 < splitChart t 0 + splitChart t 1} := isOpen_lt continuous_const
      (((PiLp.continuous_apply 2 _ 0).comp splitChart.continuous).add
        ((PiLp.continuous_apply 2 _ 1).comp splitChart.continuous))
    filter_upwards [hopen.mem_nhds (show WithLp.toLp 2 ![(2 : ℝ), 0] ∈ _ by
      obtain ⟨e0, e1⟩ := splitChart_apply (WithLp.toLp 2 ![(2 : ℝ), 0])
      show 1 < splitChart _ 0 + splitChart _ 1
      rw [e0, e1]; norm_num)] with t ht
    refine hout _ fun hin' => ?_
    have hs := hin'.2
    rw [Fin.sum_univ_two] at hs
    linarith [show 1 < splitChart t 0 + splitChart t 1 from ht]
  have hq : (WithLp.toLp 2 ![(1 / 4 : ℝ), 1 / 4] : E2) ∈ openSimplex 2 :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  refine isPositiveOrdering_of_motion hj hji hpres habc
    (U := TriangulationB.ofHomeomorph K (e.trans (Ψ.symm.trans h))) hw hwK (G := G) hG hGd
    (hmc.comp splitChart.continuous) (hmi.comp hSi) hfar (by rw [det_splitChart]; norm_num) hq
    (hin _ (splitChart_mem hq)) fun t hMt y y' hy hy' => ?_
  show h (Ψ.symm (e y)) = h y'
  let u : openSimplex 2 := ⟨splitChart t.1, splitChart_mem t.2⟩
  let r : K'.stdRealization := ⟨_, K'.map_mem_realization v hvK
    (fun k => Finset.mem_image_of_mem v (Finset.mem_univ k)) (barycentric u)⟩
  have hyr : Ψ r = y := by
    refine Subtype.ext ?_
    rw [hΨ, hy]
    obtain ⟨e0, e1⟩ := splitChart_apply t.1
    have p0 := t.2.1 0
    have p1 := t.2.1 1
    have ps := t.2.2
    rw [Fin.sum_univ_two] at ps
    obtain ⟨ha, hb, hc, hx, ho⟩ :=
      coneShift_apply hne (FunOnFinite.linearMap ℝ ℝ φ (r : Fin n' → ℝ))
    have hr : ∀ k, (r : Fin n' → ℝ) (v k) = barycentric u k := fun k =>
      map_apply_injective hv _ k
    have hEa : FunOnFinite.linearMap ℝ ℝ φ (r : Fin n' → ℝ) a = 1 - t.1 0 - 2 * t.1 1 / 3 := by
      rw [← hva, linearMap_apply_injective hφ, hr]
      show 1 - ∑ i, splitChart t.1 i = _
      rw [Fin.sum_univ_two, e0, e1]; ring
    have hEb : FunOnFinite.linearMap ℝ ℝ φ (r : Fin n' → ℝ) b = t.1 0 + t.1 1 / 3 := by
      rw [← hvb, linearMap_apply_injective hφ, hr]
      exact e0
    have hEc : FunOnFinite.linearMap ℝ ℝ φ (r : Fin n' → ℝ) c = t.1 1 / 3 := by
      rw [← hvc, linearMap_apply_injective hφ, hr]
      exact e1
    rw [hEa, hEb, hEc, min_eq_right (show t.1 1 / 3 ≤ t.1 0 + t.1 1 / 3 by linarith),
      min_eq_right (show t.1 1 / 3 ≤ 1 - t.1 0 - 2 * t.1 1 / 3 by linarith)] at ha hb hc hx
    funext k
    by_cases hk : k = a ∨ k = b ∨ k = x
    · have hco : ∀ l, (stdSimplex.map ![a, b, x] (barycentric t) : Fin n → ℝ) (![a, b, x] l) =
          barycentric t l := fun l => map_apply_injective hw _ l
      rcases hk with rfl | rfl | rfl
      · refine ha.trans (Eq.trans ?_ (hco 0).symm)
        show _ = 1 - ∑ i, t.1 i
        rw [Fin.sum_univ_two]; ring
      · refine hb.trans (Eq.trans ?_ (hco 1).symm)
        show _ = t.1 0
        ring
      · refine hx.trans (Eq.trans ?_ (hco 2).symm)
        show _ = t.1 1
        rw [hx0]; ring
    · push Not at hk
      refine Eq.trans ?_ ((map_mem_closedFace ![a, b, x] (s := {a, b, x})
        (fun l => by fin_cases l <;> simp) (barycentric t)).2 k
        (by simp [hk.1, hk.2.1, hk.2.2])).symm
      by_cases hkc : k = c
      · rw [hkc, hc, sub_self]
      rw [ho k hk.1 hk.2.1 hkc hk.2.2]
      obtain ⟨i, rfl⟩ := (hrange k).2 hk.2.2
      rw [linearMap_apply_injective hφ]
      refine (map_mem_closedFace v (fun l => Finset.mem_image_of_mem v (Finset.mem_univ l))
        (barycentric u)).2 i fun hi => ?_
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hi
      fin_cases l
      · exact hk.1 hva
      · exact hk.2.1 hvb
      · exact hkc hvc
  have hgr : (g r : Fin n' → ℝ) ∈ closedFace (Finset.univ.image v) := hgkeep _ hvK r
    (map_mem_closedFace v (fun k => Finset.mem_image_of_mem v (Finset.mem_univ k)) _)
  refine congrArg h (Subtype.ext ?_)
  rw [show Ψ.symm (e y) = g r by rw [← hyr]; rfl, hy',
    ← (triangleCoordinates_mem hv hgr).2, ← hm u r rfl]
  rfl

end ShortProofs.TuraevViroExtended
