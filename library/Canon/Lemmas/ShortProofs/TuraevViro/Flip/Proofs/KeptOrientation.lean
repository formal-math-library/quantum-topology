/-
The positive ordering of a tetrahedron is not changed by a motion fixed on its faces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.DerivativeSign
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.SignTool

/-!
# Positive orderings after a motion of the tetrahedra

Two triangulations by one complex which agree on the simplices with at most three vertices differ
by a motion of the space of the complex which maps every tetrahedron to itself and is fixed on
its boundary.  Continued by the identity this is an injective map of space, so where it is smooth
its derivative preserves orientation.  Hence, if one triangulation has a positive ordering of a
tetrahedron and the other has an oriented parametrisation of some open part of it, the two
orderings differ by an even permutation.

## Main results

* `exists_openCell_motion`: a motion fixed on the triangles maps an open tetrahedron to itself.
* `sign_eq_one_of_eqOn_faces`: the orderings have one sign.
-/

open Set Filter Module TopologicalSpace Topology TriangulationB AbstractSimplicialComplex
open Function (Injective)
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The closed standard simplex of space. -/
def closedSimplex : Set E3 := {t | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}

/-- The closed simplex is closed. -/
theorem isClosed_closedSimplex : IsClosed closedSimplex := by
  rw [closedSimplex, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
    (isClosed_le (continuous_finsetSum _ fun i _ => PiLp.continuous_apply 2 _ i) continuous_const)

/-- The open simplex lies in the closed one. -/
theorem openSimplex_subset_closedSimplex : (openSimplex 3 : Set E3) ⊆ closedSimplex :=
  fun _ ht => ⟨fun i => (ht.1 i).le, ht.2.le⟩

variable {n : ℕ} {v : Fin 4 → Fin n}

/-- The affine points of the closed simplex lie in the closed tetrahedron. -/
theorem affinePoint_mem_closedFace (hv : Injective v) {t : E3} (ht : t ∈ closedSimplex) :
    affinePoint v t ∈ closedFace (Finset.univ.image v) := by
  classical
  have h0 : ∀ k, k ∉ Finset.univ.image v → affinePoint v t k = 0 := fun k hk => by
    rw [affinePoint, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun j hj =>
      absurd (Finset.mem_image.2 ⟨j, Finset.mem_univ _, (Finset.mem_filter.1 hj).2⟩) hk
  refine ⟨⟨fun k => ?_, ?_⟩, h0⟩
  · by_cases hk : k ∈ Finset.univ.image v
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
      rw [affinePoint_apply hv]
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using ht.2
      · simpa using ht.1 i
    · rw [h0 k hk]
  · rw [← Fintype.sum_of_injective v hv _ (affinePoint v t) (fun k hk => h0 k (by simpa using hk))
      fun j => (affinePoint_apply hv t j).symm, Fin.sum_univ_succ]
    simp

/-- On the frontier of the simplex a weight is zero. -/
theorem exists_affinePoint_eq_zero (hv : Injective v) {t : E3} (ht : t ∈ closedSimplex)
    (ht' : t ∉ openSimplex 3) : ∃ j, affinePoint v t (v j) = 0 := by
  by_cases h : ∃ i, t i = 0
  · obtain ⟨i, hi⟩ := h
    exact ⟨i.succ, by simpa [affinePoint_apply hv] using hi⟩
  · push Not at h
    have : ∑ i, t i = 1 := le_antisymm ht.2 (not_lt.1 fun hlt => ht'
      ⟨fun i => (ht.1 i).lt_of_ne (h i).symm, hlt⟩)
    exact ⟨0, by simp [affinePoint_apply hv, this]⟩

variable {L : AbstractSimplicialComplex (Fin n)} (hL : ∀ a ∈ L.faces, a.card ≤ 4)
include hL

/-- **A motion fixed on the triangles maps each open tetrahedron to itself.** -/
theorem exists_openCell_motion (Φ : L.stdRealization ≃ₜ L.stdRealization)
    (hΦ : ∀ (z : L.stdRealization) (b : Finset (Fin n)), b.card ≤ 3 →
      (z : Fin n → ℝ) ∈ closedFace b → Φ z = z)
    (hv : Injective v) (hvL : Finset.univ.image v ∈ L.faces) {z : L.stdRealization}
    (hz : z ∈ openCell L v) : Φ z ∈ openCell L v := by
  classical
  have hcard : (Finset.univ.image v).card = 4 := by
    rw [Finset.card_image_of_injective _ hv]; simp
  let car : L.stdRealization → Finset (Fin n) := fun x =>
    Finset.univ.filter fun k => 0 < (x : Fin n → ℝ) k
  have hface : ∀ x, (x : Fin n → ℝ) ∈ closedFace (car x) := fun x => by
    obtain ⟨a, -, hxa⟩ := mem_iUnion₂.1 x.2
    refine ⟨hxa.1, fun k hk => le_antisymm ?_ (hxa.1.1 k)⟩
    simpa [car] using hk
  -- a point of the open tetrahedron goes into some open tetrahedron
  have h4 : ∀ x ∈ openCell L v, (car (Φ x)).card = 4 ∧ car (Φ x) ∈ L.faces := fun x hx => by
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (Φ x).2
    have hsub : car (Φ x) ⊆ a := fun k hk => by_contra fun hka =>
      (Finset.mem_filter.1 hk).2.ne' (hxa.2 k hka)
    have h3 : ¬(car (Φ x)).card ≤ 3 := fun h3 => by
      have heq := Φ.injective (hΦ _ _ h3 (hface (Φ x)))
      have hle : (Finset.univ.image v).card ≤ (car (Φ x)).card := Finset.card_le_card fun k hk => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
        simpa [car, heq] using hx j
      omega
    have hle := Finset.card_le_card hsub
    have h4a := hL a ha
    have he : car (Φ x) = a := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact ⟨by omega, he ▸ ha⟩
  -- which one it is does not change
  set A := car (Φ z) with hA
  have hpos : ∀ x ∈ openCell L v, ∀ k, (x ∈ openCell L v → car (Φ x) = A) →
      (k ∈ A ↔ 0 < (Φ x : Fin n → ℝ) k) := fun x hx k hk => by
    rw [← hk hx]; simp [car]
  have hopen : ∀ B : Finset (Fin n), IsOpen {x | ∀ k ∈ B, 0 < (Φ x : Fin n → ℝ) k} := fun B => by
    rw [show {x | ∀ k ∈ B, 0 < (Φ x : Fin n → ℝ) k} =
      ⋂ k ∈ B, {x | 0 < (Φ x : Fin n → ℝ) k} by ext; simp]
    exact isOpen_biInter_finset fun k _ => isOpen_lt continuous_const
      ((continuous_apply k).comp (continuous_subtype_val.comp Φ.continuous))
  have hconn : IsPreconnected (openCell L v) := by
    have : PreconnectedSpace (openSimplex 3) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_openSimplex_space 3).isPreconnected
    have he : openCell L v = range (simplexPoint L hvL) := by
      refine Subset.antisymm (fun x hx => ⟨_, simplexPoint_coordinates hL hv hvL hx⟩) ?_
      rintro _ ⟨t, rfl⟩
      exact simplexPoint_mem_openCell L hv hvL t
    rw [he]
    exact isPreconnected_range (((continuous_affinePoint v).comp
      continuous_subtype_val).subtype_mk _)
  have heq : ∀ x ∈ openCell L v, ∀ B : Finset (Fin n), B.card = 4 →
      (∀ k ∈ B, 0 < (Φ x : Fin n → ℝ) k) → car (Φ x) = B := fun x hx B hB h =>
    (Finset.eq_of_subset_of_card_le (fun k hk => by simpa [car] using h k hk)
      (by rw [(h4 x hx).1, hB])).symm
  have hconst : ∀ x ∈ openCell L v, car (Φ x) = A := by
    intro x hx
    by_contra hne
    obtain ⟨y, hy, hy1, hy2⟩ := hconn {x | ∀ k ∈ A, 0 < (Φ x : Fin n → ℝ) k}
      (⋃ B ∈ {B : Finset (Fin n) | B.card = 4 ∧ B ≠ A}, {x | ∀ k ∈ B, 0 < (Φ x : Fin n → ℝ) k})
      (hopen A) (isOpen_biUnion fun B _ => hopen B)
      (fun y hy => by
        by_cases hyA : car (Φ y) = A
        · exact Or.inl fun k hk => ((hpos y hy k fun _ => hyA).1 hk)
        · exact Or.inr (mem_biUnion (x := car (Φ y)) ⟨(h4 y hy).1, hyA⟩
            fun k hk => (Finset.mem_filter.1 hk).2))
      ⟨z, hz, fun k hk => (Finset.mem_filter.1 hk).2⟩
      ⟨x, hx, mem_biUnion (x := car (Φ x)) ⟨(h4 x hx).1, hne⟩
        fun k hk => (Finset.mem_filter.1 hk).2⟩
    obtain ⟨B, hB, hyB⟩ := mem_iUnion₂.1 hy2
    exact hB.2 ((heq y hy B hB.1 hyB).symm.trans (heq y hy A (h4 z hz).1 hy1))
  -- it contains the vertices
  suffices h : Finset.univ.image v ⊆ A from fun j =>
    (Finset.mem_filter.1 (h (Finset.mem_image_of_mem v (Finset.mem_univ j)))).2
  intro k hk
  by_contra hkA
  let y : L.stdRealization := ⟨Pi.single k 1, mem_biUnion hvL ⟨single_mem_stdSimplex ℝ k,
    fun i hi => Pi.single_eq_of_ne (fun h => hi (by rwa [h])) _⟩⟩
  have hy : Φ y = y := hΦ y {k} (by simp) ⟨single_mem_stdSimplex ℝ k,
    fun i hi => Pi.single_eq_of_ne (fun h => hi (by simp [h])) _⟩
  have hcl : y ∈ closure (openCell L v) := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
    have hbase : ∀ r ∈ Ioc (0 : ℝ) 1, ∃ w ∈ openCell L v,
        (w : Fin n → ℝ) = (1 - r) • Pi.single (v j) 1 + r • (z : Fin n → ℝ) := fun r hr => by
      have hz' := mem_closedFace_of_mem_openCell hL hv hz
      have hmem : (1 - r) • Pi.single (v j) 1 + r • (z : Fin n → ℝ) ∈
          closedFace (Finset.univ.image v) := by
        refine ⟨(convex_stdSimplex ℝ _) (single_mem_stdSimplex ℝ (v j)) hz'.1
          (by linarith [hr.2]) hr.1.le (by ring), fun i hi => ?_⟩
        simp [hz'.2 i hi, Pi.single_eq_of_ne (fun h : i = v j => hi (h ▸ by simp))]
      refine ⟨⟨_, mem_biUnion hvL hmem⟩, fun i => ?_, rfl⟩
      show 0 < (1 - r) * _ + r * (z : Fin n → ℝ) (v i)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hr.2])
        ((single_mem_stdSimplex ℝ (v j)).1 (v i))) (mul_pos hr.1 (hz i))
    rw [closure_subtype, mem_closure_iff_seq_limit]
    choose w hw hwe using hbase
    refine ⟨fun m => (1 - 1 / ((m : ℝ) + 1)) • Pi.single (v j) 1 +
      (1 / ((m : ℝ) + 1)) • (z : Fin n → ℝ), fun m => ?_, ?_⟩
    · have hr : (1 / ((m : ℝ) + 1)) ∈ Ioc (0 : ℝ) 1 :=
        ⟨by positivity, by rw [div_le_one (by positivity)]; simp⟩
      exact ⟨w _ hr, hw _ hr, hwe _ hr⟩
    · have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h).smul_const
        (Pi.single (v j) (1 : ℝ)) |>.add (h.smul_const (z : Fin n → ℝ))
  have hAc : IsClosed {x : L.stdRealization | (Φ x : Fin n → ℝ) k = 0} :=
    isClosed_eq ((continuous_apply k).comp (continuous_subtype_val.comp Φ.continuous))
      continuous_const
  have h0 : (Φ y : Fin n → ℝ) k = 0 := closure_minimal (fun x hx => (hface (Φ x)).2 k
    (by rw [hconst x hx]; exact hkA)) hAc hcl
  rw [hy] at h0
  simp [y] at h0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {X : Type*} [TopologicalSpace X] {π : M → X}

/-- **The orderings of a tetrahedron have one sign** before and after a motion fixed on its
faces. -/
theorem sign_eq_one_of_eqOn_faces (hn : finrank ℝ E = 3)
    (hfib : ∀ p q : M, I.IsInteriorPoint p → π q = π p → q = p)
    (h h' : L.stdRealization ≃ₜ X)
    (hfix : ∀ (z : L.stdRealization) (b : Finset (Fin n)), b.card ≤ 3 →
      (z : Fin n → ℝ) ∈ closedFace b → h' z = h z)
    (hv : Injective v) (hvL : Finset.univ.image v ∈ L.faces)
    (hint : ∀ z ∈ openCell L v, ∃ p, I.IsInteriorPoint p ∧ π p = h' z)
    (hpos : (TriangulationB.ofHomeomorph L h').IsPositiveOrderingOver o π v)
    {τ : Equiv.Perm (Fin 4)} (hu : Finset.univ.image (v ∘ τ) ∈ L.faces) {F : openSimplex 3 → M}
    (hF : ((Manifold.Orientation.euclidean 3).restrictOpens (openSimplex 3)).Preserves o F)
    {O : Set E3} (hO : IsOpen O) (hOs : O ⊆ openSimplex 3) (hne : O.Nonempty)
    (hOF : ∀ (t : openSimplex 3), t.1 ∈ O → π (F t) = h (simplexPoint L hu t)) :
    Equiv.Perm.sign τ = 1 := by
  classical
  obtain ⟨-, _, F', hF'π, hF'⟩ := hpos
  have hui : Injective (v ∘ τ) := hv.comp τ.injective
  let Φ : L.stdRealization ≃ₜ L.stdRealization := h.trans h'.symm
  have hΦ : ∀ (z : L.stdRealization) (b : Finset (Fin n)), b.card ≤ 3 →
      (z : Fin n → ℝ) ∈ closedFace b → Φ z = z := fun z b hb hz =>
    h'.injective ((h'.apply_symm_apply (h z)).trans (hfix z b hb hz).symm)
  have hmot : ∀ z ∈ openCell L (v ∘ τ), Φ z ∈ openCell L (v ∘ τ) := fun z hz =>
    exists_openCell_motion hL Φ hΦ hui hu hz
  let point : closedSimplex → L.stdRealization := fun t =>
    ⟨affinePoint (v ∘ τ) t, mem_biUnion hu (affinePoint_mem_closedFace hui t.2)⟩
  let g : E3 → E3 := fun t =>
    if ht : t ∈ closedSimplex then coordinates (v ∘ τ) (Φ (point ⟨t, ht⟩) : Fin n → ℝ) else t
  have hgout : ∀ t ∉ openSimplex 3, g t = t := fun t ht => by
    by_cases htc : t ∈ closedSimplex
    · obtain ⟨j, hj⟩ := exists_affinePoint_eq_zero hui htc ht
      have hb : (affinePoint (v ∘ τ) t) ∈
          closedFace ((Finset.univ.image (v ∘ τ)).erase ((v ∘ τ) j)) := by
        refine ⟨(affinePoint_mem_closedFace hui htc).1, fun k hk => ?_⟩
        by_cases hkj : k = (v ∘ τ) j
        · rw [hkj, hj]
        · exact (affinePoint_mem_closedFace hui htc).2 k fun h => hk (Finset.mem_erase.2 ⟨hkj, h⟩)
      simp only [g, dif_pos htc]
      rw [hΦ (point ⟨t, htc⟩) _ (by
        rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
          Finset.card_image_of_injective _ hui]; simp) hb]
      exact coordinates_affinePoint hui t
    · exact dif_neg htc
  have hgin : ∀ t : openSimplex 3,
      g t.1 = coordinates (v ∘ τ) (Φ (simplexPoint L hu t) : Fin n → ℝ) := fun t =>
    dif_pos (openSimplex_subset_closedSimplex t.2)
  have hgmem : ∀ t : openSimplex 3, g t.1 ∈ openSimplex 3 := fun t => by
    rw [hgin]
    exact coordinates_mem_openSimplex hL hui (hmot _ (simplexPoint_mem_openCell L hui hu t))
  have hgc : Continuous g := by
    rw [← continuousOn_univ, ← union_compl_self (closedSimplex : Set E3)]
    refine ContinuousOn.mono (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closedSimplex
      (openSimplex 3).isOpen.isClosed_compl)
      (union_subset_union_right _ (compl_subset_compl.2 openSimplex_subset_closedSimplex))
    · rw [continuousOn_iff_continuous_domRestrict]
      exact ((continuous_coordinates _).comp (continuous_subtype_val.comp (Φ.continuous.comp
        (((continuous_affinePoint _).comp continuous_subtype_val).subtype_mk _)))).congr
        fun t => (dif_pos t.2 : g t.1 = _).symm
    · exact continuousOn_id.congr fun t ht => hgout t ht
  have hginj : InjOn g univ := by
    intro s _ t _ hst
    by_cases hs : s ∈ openSimplex 3 <;> by_cases ht : t ∈ openSimplex 3
    · rw [hgin ⟨s, hs⟩, hgin ⟨t, ht⟩] at hst
      have e : ∀ r : openSimplex 3, affinePoint (v ∘ τ)
          (coordinates (v ∘ τ) (Φ (simplexPoint L hu r) : Fin n → ℝ)) =
          Φ (simplexPoint L hu r) := fun r => affinePoint_coordinates hui
        (mem_closedFace_of_mem_openCell hL hui (hmot _ (simplexPoint_mem_openCell L hui hu r)))
      have := (isOpenEmbedding_simplexPoint hL hui hu).injective (Φ.injective
        (Subtype.ext ((e ⟨s, hs⟩).symm.trans ((congrArg _ hst).trans (e ⟨t, ht⟩)))))
      exact congrArg Subtype.val this
    · exact absurd (hst.trans (hgout t ht) ▸ hgmem ⟨s, hs⟩) ht
    · exact absurd ((hst.symm.trans (hgout s hs)) ▸ hgmem ⟨t, ht⟩) hs
    · rwa [hgout s hs, hgout t ht] at hst
  obtain ⟨σ, w, hσ, hσw⟩ := exists_affine_reordering τ
  have heqF : ∀ t : openSimplex 3, t.1 ∈ O → ∃ hs : σ (g t.1) + w ∈ openSimplex 3,
      F t = F' ⟨_, hs⟩ := fun t ht => by
    obtain ⟨hs, hbar⟩ := hσw ⟨g t.1, hgmem t⟩
    refine ⟨hs, ?_⟩
    set z := simplexPoint L hvL ⟨_, hs⟩ with hz
    obtain ⟨p, hp, hpz⟩ := hint z (simplexPoint_mem_openCell L hv hvL _)
    have hz' : π (F' ⟨_, hs⟩) = h' z := hF'π _
    have hzΦ : z = Φ (simplexPoint L hu t) := by
      refine Subtype.ext ?_
      calc (z : Fin n → ℝ) = stdSimplex.map v (barycentric ⟨_, hs⟩) := rfl
        _ = stdSimplex.map (v ∘ τ) (barycentric ⟨g t.1, hgmem t⟩) := by
          rw [hbar, stdSimplex.map_comp_apply]
        _ = affinePoint (v ∘ τ) (g t.1) := rfl
        _ = _ := by
          rw [hgin]
          exact affinePoint_coordinates hui (mem_closedFace_of_mem_openCell hL hui
            (hmot _ (simplexPoint_mem_openCell L hui hu t)))
    have hzF : π (F t) = h' z := by
      rw [hOF t ht, hzΦ]
      exact (h'.apply_symm_apply _).symm
    exact (hfib p _ hp (hzF.trans hpz.symm)).trans (hfib p _ hp (hz'.trans hpz.symm)).symm
  -- derivatives at a point of the part
  obtain ⟨q, hq⟩ := hne
  obtain ⟨hs₀, he₀⟩ := heqF ⟨q, hOs hq⟩ hq
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hn]; norm_num)
  obtain ⟨A, hA, hAd⟩ := hasFDerivAt_of_preserves hF ⟨q, hOs hq⟩
  obtain ⟨A', hA', hA'd⟩ := hasFDerivAt_of_preserves hF' ⟨_, hs₀⟩
  let f : E3 → M := fun c => if hc : c ∈ openSimplex 3 then F ⟨c, hc⟩ else F ⟨q, hOs hq⟩
  let f' : E3 → M := fun c => if hc : c ∈ openSimplex 3 then F' ⟨c, hc⟩ else F' ⟨_, hs₀⟩
  have hd := hAd f fun u => dif_pos u.2
  have hd' := hA'd f' fun u => dif_pos u.2
  rw [← he₀] at hd' hA'
  simp only at hd hd'
  have haff : HasFDerivAt (fun c => σ c + w) (σ : E3 →L[ℝ] E3) (g q) :=
    σ.hasFDerivAt.add_const w
  let B : E3 ≃L[ℝ] E := σ.trans A'.toContinuousLinearEquiv
  have hcomp : HasFDerivAt ((fun c => extChartAt I (F ⟨q, hOs hq⟩) (f' c)) ∘ fun c => σ c + w)
      (B : E3 →L[ℝ] E) (g q) := hd'.comp (g q) haff
  have hg := hcomp.of_comp_of_leftInverse (f'symm := (B.symm : E →L[ℝ] E3)) hgc.continuousAt hd (by
    filter_upwards [hO.mem_nhds hq] with c hc
    obtain ⟨hs, he⟩ := heqF ⟨c, hOs hc⟩ hc
    simp only [Function.comp_apply, f, f', dif_pos hs,
      dif_pos (show c ∈ openSimplex 3 from hOs hc), he])
    B.symm_apply_apply
  -- at a point outside it is the identity
  have hout : HasFDerivAt g (ContinuousLinearMap.id ℝ E3) (EuclideanSpace.single 0 (-1 : ℝ)) := by
    refine (hasFDerivAt_id _).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_closedSimplex.isOpen_compl).mem_nhds
      (fun hc : EuclideanSpace.single 0 (-1 : ℝ) ∈ closedSimplex => by
        have := hc.1 0
        simp at this
        linarith)] with c hc
    exact hgout c fun h => hc (openSimplex_subset_closedSimplex h)
  have hdetA : 0 < LinearMap.det ((A.trans A'.symm : E3 ≃ₗ[ℝ] E3) : E3 →ₗ[ℝ] E3) := by
    have he := (_root_.Orientation.reindex ℝ E _).injective (hA.trans hA'.symm)
    refine (Orientation.map_eq_iff_det_pos (_root_.Orientation.reindex ℝ E3
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) _ (by simp)).1 ?_
    have hmap : ∀ x : _root_.Orientation ℝ E3 (Fin (finrank ℝ E3)),
        _root_.Orientation.map _ (A.trans A'.symm) x =
          (_root_.Orientation.map _ A').symm (_root_.Orientation.map _ A x) :=
      Module.Ray.ind ℝ fun _ _ => rfl
    rw [hmap, he, Equiv.symm_apply_apply]
  have hdetg : ContinuousLinearMap.det
      ((B.symm : E →L[ℝ] E3) ∘L (A.toContinuousLinearEquiv : E3 →L[ℝ] E)) =
      LinearMap.det (σ.symm.toLinearEquiv : E3 →ₗ[ℝ] E3) *
        LinearMap.det ((A.trans A'.symm : E3 ≃ₗ[ℝ] E3) : E3 →ₗ[ℝ] E3) := by
    rw [← LinearMap.det_comp]
    rfl
  have key := det_pos_iff_of_injOn (U := univ) (by simp) isOpen_univ isPreconnected_univ
    hgc.continuousOn hginj (mem_univ q) (mem_univ _) hg hout (by
      rw [hdetg]
      exact mul_ne_zero (LinearEquiv.isUnit_det' _).ne_zero hdetA.ne')
    (by rw [show (ContinuousLinearMap.id ℝ E3).det = 1 from LinearMap.det_id]; exact one_ne_zero)
  have hσdet : 0 < LinearMap.det (σ.toLinearEquiv : E3 →ₗ[ℝ] E3) := by
    have h1 : 0 < ContinuousLinearMap.det
        ((B.symm : E →L[ℝ] E3) ∘L (A.toContinuousLinearEquiv : E3 →L[ℝ] E)) := key.2 (by
        rw [show (ContinuousLinearMap.id ℝ E3).det = 1 from LinearMap.det_id]; exact one_pos)
    rw [hdetg] at h1
    have h2 := pos_of_mul_pos_left h1 hdetA.le
    rw [show σ.symm.toLinearEquiv = σ.toLinearEquiv.symm from rfl, LinearEquiv.det_coe_symm] at h2
    exact inv_pos.1 h2
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs
  · exact hs
  · rw [hσ, hs] at hσdet
    norm_num at hσdet

end ShortProofs.TuraevViroExtended
