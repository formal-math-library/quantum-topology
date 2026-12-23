/-
The shifted lift of a tangle is unique up to isotopy.
-/
import Canon.Lemmas.Links5.Proofs.EndShift.ForwardPath
import Canon.Lemmas.Skein.TangleEnds

/-!
# The shifted lift is unique up to isotopy

The ends of a tangle of a marked surface can be moved off the marked points in two ways: by an
isotopy of the surface that moves the marked points forward, or by any smooth family of tangles
whose ends leave forward and keep their heights.  The resulting tangles of the punctured surface,
with all states `+`, are isotopic.

## Main results

* `Links5.isTangleParam_moved`: the bands of one time of the family, moved by the isotopy.
* `Links5.isotopicB_of_leaving`: the two tangles are isotopic.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.RelFibred MixedLemmas.Skein
open Published5.EndShift

noncomputable section

namespace Links5

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {n m : ℕ}

/-- Bands that are a tangle for one end locus are one for a second locus when any two of their ends
over one component of the second locus that have the same height are equal. -/
theorem isTangleParam_of_ends {X X' : Set S} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam (𝓡∂ 2) X c a)
    (hX : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), (a j (t, 0)).1 ∈ X')
    (hh : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, ∀ j', ∀ t' ∈ ({0, 1} : Set ℝ),
      ∀ s' ∈ Icc (-1 : ℝ) 1, connectedComponentIn X' (a j (t, 0)).1 =
        connectedComponentIn X' (a j' (t', 0)).1 →
      (a j (t, s)).2 = (a j' (t', s')).2 → a j (t, s) = a j' (t', s')) :
    IsTangleParam (𝓡∂ 2) X' c a := by
  refine ⟨h.1, fun j t ht s hs => ?_, h.2.2.1, fun p hp q hq hpb hqb hcc he => ?_⟩
  · have e := (h.2.1 j t ht s hs).2
    exact ⟨e ▸ hX j t ht, e⟩
  · obtain ⟨j, t, ht, s, hs, rfl⟩ := h.exists_end_of_mem_boundary hp hpb
    obtain ⟨j', t', ht', s', hs', rfl⟩ := h.exists_end_of_mem_boundary hq hqb
    rw [(h.2.1 j t ht s hs).2, (h.2.1 j' t' ht' s' hs').2] at hcc
    exact hh j t ht s hs j' t' ht' s' hs' hcc he

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {P : Set S}
  {U : TopologicalSpace.Opens S} {r : ℕ}
  {κ : Fin r → OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
  {Ψ : (ℝ × S) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S)}
  {c : ℝ → Fin n → ℝ × ℝ → S × ℝ} {a : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- Bands that are a tangle over the boundary edges give a tangle of the punctured surface with all
states `+`. -/
theorem exists_isPlusStated_bands {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hU : IsPunctured P U) (h : IsTangleParam (𝓡∂ 2) ((U : Set S) ∩ (𝓡∂ 2).boundary S) c a) :
    ∃ T : StatedSurfaceTangle (𝓡∂ 2) U, Export.IsPlusStated T ∧
      (fun p : U × ℝ => ((p.1 : S), p.2)) '' T.1.1 = bandSystemSet c a := by
  let V : StatedTangle (𝓡∂ 2) ((U : Set S) ∩ (𝓡∂ 2).boundary S) Unit :=
    ⟨(_, _), n, m, c, a, fun _ _ => (), h, rfl, rfl⟩
  obtain ⟨T, hT⟩ := V.exists_isPlusLift hU.mem_of_isInteriorPoint inter_subset_left
    inter_subset_right fun x y => connectedComponentIn_inter_boundary_eq
  exact ⟨T, hT.2.2, hT.1.symm⟩

/-- The tangles of the punctured surface with all states `+` at the two ends of a smooth family of
bands over the boundary edges are isotopic. -/
theorem isotopicB_of_bands (hU : IsPunctured P U)
    (hd : IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a)
    (hp : ∀ u ∈ Icc (0 : ℝ) 1,
      IsTangleParam (𝓡∂ 2) ((U : Set S) ∩ (𝓡∂ 2).boundary S) (c u) (a u))
    {T₀ T₁ : StatedSurfaceTangle (𝓡∂ 2) U} (h₀ : Export.IsPlusStated T₀)
    (h₁ : Export.IsPlusStated T₁)
    (e₀ : (fun p : U × ℝ => ((p.1 : S), p.2)) '' T₀.1.1 = bandSystemSet (c 0) (a 0))
    (e₁ : (fun p : U × ℝ => ((p.1 : S), p.2)) '' T₁.1.1 = bandSystemSet (c 1) (a 1)) :
    T₀.IsotopicB T₁ := by
  let V : ∀ u ∈ Icc (0 : ℝ) 1, StatedTangle (𝓡∂ 2) ((U : Set S) ∩ (𝓡∂ 2).boundary S) Unit :=
    fun u hu => ⟨(_, _), n, m, c u, a u, fun _ _ => (), hp u hu, rfl, rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  exact (isPlusLift_of_isPlusStated (V := V 0 h0) h₀ e₀.symm).isotopic hU.mem_of_isInteriorPoint
    inter_subset_left inter_subset_right (fun x y => connectedComponentIn_inter_boundary_eq)
    ⟨n, m, c, a, fun _ _ => (), hd, hp, rfl, rfl⟩
    (isPlusLift_of_isPlusStated (V := V 1 h1) h₁ e₁.symm)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A smooth family of bands, run through at another speed and moved by an isotopy of the surface,
is smooth. -/
theorem isSmoothBandDeformation_moved
    (Ψ : (ℝ × S) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S))
    (hd : IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun u i => Prod.map (fun x => (Ψ (f u, x)).2) id ∘ c (g u) i)
      (fun u j => Prod.map (fun x => (Ψ (f u, x)).2) id ∘ a (g u) j) := by
  have hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : ℝ × S => (Ψ p).2 :=
    contMDiff_snd.comp Ψ.contMDiff
  have hg' : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun p : ℝ × ℝ × ℝ => (g p.1, p.2) :=
    ((hg.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  have hf' : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ × ℝ => f p.1 :=
    (hf.comp contDiff_fst).contMDiff
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have h := (hd.1 i).comp hg'
    exact (hχ.comp (hf'.prodMk (contMDiff_fst.comp h))).prodMk (contMDiff_snd.comp h)
  · have h := (hd.2 j).comp (s := univ ×ˢ bandRect) hg'.contMDiffOn fun p hp => ⟨mem_univ _, hp.2⟩
    exact (hχ.comp_contMDiffOn (hf'.contMDiffOn.prodMk (contMDiff_fst.comp_contMDiffOn h))).prodMk
      (contMDiff_snd.comp_contMDiffOn h)

variable [T2Space S]

/-- The bands of one time of a family whose ends keep their heights, moved by an isotopy of the
surface: they are a tangle over the boundary edges when each end is on the edge after its marked
point. -/
theorem isTangleParam_moved (hU : IsPunctured P U) (hκ : IsEndCharts o P κ)
    (hΨ : MovesForward o P Ψ) {c₀ c₁ : Fin n → ℝ × ℝ → S × ℝ} {a₀ a₁ : Fin m → ℝ × ℝ → S × ℝ}
    {X : Set S} (h₀ : IsTangleParam (𝓡∂ 2) P c₀ a₀) (h₁ : IsTangleParam (𝓡∂ 2) X c₁ a₁)
    (hh : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (a₁ j (t, s)).2 = (a₀ j (t, s)).2)
    {ι : Fin m → ℝ → Fin r}
    (hι : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), (a₀ j (t, 0)).1 = (κ (ι j t)).symm (halfPoint 0 0)) (s : ℝ)
    (he : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), (Ψ (s, (a₁ j (t, 0)).1)).2 ∈ edgeAfter U κ (ι j t)) :
    IsTangleParam (𝓡∂ 2) ((U : Set S) ∩ (𝓡∂ 2).boundary S)
      (fun i => Prod.map (fun x => (Ψ (s, x)).2) id ∘ c₁ i)
      (fun j => Prod.map (fun x => (Ψ (s, x)).2) id ∘ a₁ j) := by
  set χ := SurfaceDiagram.timeDiffeo Ψ hΨ.fst_eq s
  have h := h₁.comp_prodMap (P' := χ '' X) χ.contMDiff χ.injective (hΨ.preserves s)
    (fun x hx => mem_image_of_mem _ hx)
    (fun x _ hx => (SurfaceDiagram.isBoundaryPoint_homeomorph_iff χ.toHomeomorph x).2 hx)
    fun x hx y hy hxy => χ.injective.image_injective
      ((χ.toHomeomorph.image_connectedComponentIn hx).trans
        (hxy.trans (χ.toHomeomorph.image_connectedComponentIn hy).symm))
  refine isTangleParam_of_ends h (fun j t ht => edgeAfter_subset U κ _ (he j t ht))
    fun j t ht v hv j' t' ht' v' hv' hcc e => ?_
  have hi : ι j t = ι j' t' := by
    refine eq_of_mem_edgeAfter hU hκ (he j t ht) ?_
    rw [edgeAfter, connectedComponentIn_eq (he j' t' ht')]
    exact hcc ▸ mem_connectedComponentIn (edgeAfter_subset U κ _ (he j t ht))
  have e₀ : a₀ j (t, v) = a₀ j' (t', v') := by
    refine Prod.ext ?_ ?_
    · rw [(h₀.2.1 j t ht v hv).2, (h₀.2.1 j' t' ht' v' hv').2, hι j t ht, hι j' t' ht', hi]
    · rw [← hh j t ht v hv, ← hh j' t' ht' v' hv']
      exact e
  have hR : ∀ {t : ℝ}, t ∈ ({0, 1} : Set ℝ) → t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl) <;> simp
  obtain ⟨rfl, e₁⟩ := h₀.1.2.2.2.1 j j' _ ⟨hR ht, hv⟩ _ ⟨hR ht', hv'⟩ e₀
  rw [e₁]

/-- **The two ways to move the ends off the marked points.**  A smooth family of bands begins at a
tangle over the marked points, its ends leave forward along the boundary, keep their heights and
stay on the boundary edges.  Its last tangle and the image of its first tangle under an isotopy that
moves the marked points forward are isotopic in the punctured surface, with all states `+`. -/
theorem isotopicB_of_leaving (hU : IsPunctured P U) (hΨ : MovesForward o P Ψ)
    (hd : IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a)
    (h₀ : IsTangleParam (𝓡∂ 2) P (c 0) (a 0))
    (hu : ∀ u ∈ Ioc (0 : ℝ) 1,
      IsTangleParam (𝓡∂ 2) ((U : Set S) ∩ (𝓡∂ 2).boundary S) (c u) (a u))
    (hl : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), Export.LeavesPositively o fun u => (a u j (t, 0)).1)
    (hh : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      (a u j (t, s)).2 = (a 0 j (t, s)).2)
    {T T' : StatedSurfaceTangle (𝓡∂ 2) U} (hT : Export.IsPlusStated T)
    (hT' : Export.IsPlusStated T')
    (e : (fun p : U × ℝ => ((p.1 : S), p.2)) '' T.1.1 = bandSystemSet (c 1) (a 1))
    (e' : (fun p : U × ℝ => ((p.1 : S), p.2)) '' T'.1.1 =
      (fun p : S × ℝ => ((Ψ (1, p.1)).2, p.2)) '' bandSystemSet (c 0) (a 0)) :
    T.IsotopicB T' := by
  obtain ⟨r, κ, hκ⟩ := exists_isEndCharts o hU.finite fun x hx => hU.mem_boundary x (hU.notMem x hx)
  have hR : ∀ {t : ℝ}, t ∈ ({0, 1} : Set ℝ) → (t, (0 : ℝ)) ∈ bandRect := by
    rintro t (rfl | rfl) <;> simp [bandRect]
  -- the marked point of each end
  have hm : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∃ i, (a 0 j (t, 0)).1 = (κ i).symm (halfPoint 0 0) :=
    fun j t ht => by
      obtain ⟨i, hi⟩ := hκ.range_eq.symm.subset (h₀.2.1 j t ht 0 (by norm_num)).1
      exact ⟨i, hi.symm⟩
  have hι : ∀ j (t : ℝ), ∃ i, t ∈ ({0, 1} : Set ℝ) →
      (a 0 j (t, 0)).1 = (κ i).symm (halfPoint 0 0) := fun j t => by
    by_cases ht : t ∈ ({0, 1} : Set ℝ)
    · exact (hm j t ht).imp fun i hi _ => hi
    · exact ⟨(hm j 0 (by simp)).choose, fun h => absurd h ht⟩
  choose ι hι using hι
  -- for short times each end is on the edge after its marked point
  have hw : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), Continuous fun u => (a u j (t, 0)).1 := fun j t ht =>
    continuous_fst.comp (continuousOn_univ.1 ((hd.2 j).continuousOn.comp
      (f := fun u : ℝ => (u, t, (0 : ℝ))) (by fun_prop) fun u _ => ⟨mem_univ _, hR ht⟩))
  have hwb : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ u ∈ Icc (0 : ℝ) 1,
      (a u j (t, 0)).1 ∈ (𝓡∂ 2).boundary S := fun j t ht u hu' => by
    rcases hu'.1.eq_or_lt with rfl | h
    · rw [hι j t ht]
      exact hκ.isBoundaryPoint _ 0
    · exact ((hu u ⟨h, hu'.2⟩).2.1 j t ht 0 (by norm_num)).1.2
  obtain ⟨δ, hδ, hδ1⟩ := (((eventually_all (ι := Fin m)).2 fun j =>
    (eventually_all_finite (Set.toFinite ({0, 1} : Set ℝ))).2 fun t ht =>
      eventually_after_moved hκ hΨ (ι j t) (hw j t ht) (hwb j t ht) (hι j t ht)
        (eventually_after_of_leavesPositively hκ _ (hw j t ht).continuousAt (hι j t ht)
          (hl j t ht))).and (Ioc_mem_nhdsGT one_pos)).exists
  have hz : ∀ {X : Type} (b : X → S × ℝ), Prod.map (fun x => (Ψ (0, x)).2) id ∘ b = b := fun b =>
    funext fun x => Prod.ext (congrArg Prod.snd (hΨ.zero _)) rfl
  have hpar : ∀ s, ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ j, ∀ t ∈ ({0, 1} : Set ℝ), (Ψ (s, (a u j (t, 0)).1)).2 ∈ edgeAfter U κ (ι j t)) →
      IsTangleParam (𝓡∂ 2) ((U : Set S) ∩ (𝓡∂ 2).boundary S)
        (fun i => Prod.map (fun x => (Ψ (s, x)).2) id ∘ c u i)
        (fun j => Prod.map (fun x => (Ψ (s, x)).2) id ∘ a u j) := fun s u hu' he => by
    rcases hu'.1.eq_or_lt with rfl | h
    · exact isTangleParam_moved hU hκ hΨ h₀ h₀ (fun _ _ _ _ _ => rfl) hι s he
    · exact isTangleParam_moved hU hκ hΨ h₀ (hu u ⟨h, hu'.2⟩) (fun j t ht s hs =>
        hh j t ht u hu' s hs) hι s he
  have hmix : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam (𝓡∂ 2) ((U : Set S) ∩ (𝓡∂ 2).boundary S)
      (fun i => Prod.map (fun x => (Ψ (u * δ, x)).2) id ∘ c ((1 - u) * δ) i)
      (fun j => Prod.map (fun x => (Ψ (u * δ, x)).2) id ∘ a ((1 - u) * δ) j) := fun u hu' =>
    hpar _ _ ⟨mul_nonneg (sub_nonneg.2 hu'.2) hδ1.1.le,
      mul_le_one₀ (sub_le_self _ hu'.1) hδ1.1.le hδ1.2⟩ fun j t ht => by
        obtain ⟨v, hv, h⟩ := hδ j t ht u hu'
        rw [h]
        exact symm_halfPoint_mem_edgeAfter hU hκ _ hv
  have hi : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u * (1 - δ) ∈ Ioc (0 : ℝ) 1 := fun u hu =>
    ⟨by nlinarith [hu.1, hu.2, hδ1.1], by nlinarith [hu.1, hu.2, hδ1.2]⟩
  obtain ⟨V₀, hV₀, v₀⟩ := exists_isPlusStated_bands hU (hu δ hδ1)
  obtain ⟨V₁, hV₁, v₁⟩ := exists_isPlusStated_bands hU (hmix 1 ⟨zero_le_one, le_rfl⟩)
  have s₀ : T.IsotopicB V₀ := isotopicB_of_bands hU
    (isSmoothBandDeformation_moved Ψ hd (f := fun _ => 0) (g := fun u => 1 - u * (1 - δ))
      contDiff_const (by fun_prop)) (fun u hu' => by simpa only [hz] using hu _ (hi u hu'))
    hT hV₀ (by simpa [hz] using e) (by simpa [hz] using v₀)
  have s₁ : V₀.IsotopicB V₁ := isotopicB_of_bands hU
    (isSmoothBandDeformation_moved Ψ hd (f := fun u => u * δ) (g := fun u => (1 - u) * δ)
      (by fun_prop) (by fun_prop)) hmix hV₀ hV₁ (by simpa [hz] using v₀) v₁
  have s₂ : T'.IsotopicB V₁ := isotopicB_of_bands hU
    (isSmoothBandDeformation_moved Ψ hd (f := fun u => 1 - u * (1 - δ)) (g := fun _ => 0)
      (by fun_prop) contDiff_const) (fun u hu' => hpar _ _ ⟨le_rfl, zero_le_one⟩ fun j t ht => by
        rw [hι j t ht]
        exact forward_mem_edgeAfter hU hκ hΨ _ (hi u hu'))
    hT' hV₁ (by
      rw [e', ← TangleStack.bandSystemSet_comp]
      simp [Function.comp_def, Prod.map]) (by simpa using v₁)
  exact (s₀.trans s₁).trans s₂.symm

end Links5
