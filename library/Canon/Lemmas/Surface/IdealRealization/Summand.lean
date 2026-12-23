/-
A union of triangles of a glued space of ideal triangles which is glued to none of the others is
a summand of the glued space.
-/
import Canon.Lemmas.Surface.IdealRealization.MapSmooth
import Canon.Lemmas.Surface.IdealRealization.Boundary
import Canon.Lemmas.Skein.TangleSummand

/-!
# Summands of a glued space of ideal triangles

Let `φ` be an injective map of faces which is compatible with two labellings `side₁`, `side` of
sides, and *full*: every side of `side` which carries the label of a side of a face `φ f` is a
side of a face `φ f'`, and carries the label of that side already for `side₁`.  Then the faces
`φ f` are glued, in the glued space of `side`, to each other only, and exactly as for `side₁`:
the map `Surface.IdealRealization.map φ _ ψ _` is the inclusion of a summand
(`Skein.IsSummand`).

## Main statements

* `Surface.IdealRealization.isOpenEmbedding_map`: the map of a full map of faces is an open
  embedding.
* `Surface.IdealRealization.exists_isSummand_map`: it is the inclusion of a summand.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Surface

namespace IdealRealization

variable {F₁ E₁ F E : Type*} {side₁ : F₁ → Fin 3 → E₁} {side : F → Fin 3 → E}
  {φ : F₁ → F} {hφ : Function.Injective φ} {ψ : E₁ → E}
  {h : ∀ f k, side (φ f) k = ψ (side₁ f k)}

/-- The map of a full map of faces is injective. -/
theorem map_injective (hs : SideLeTwo side)
    (hfull : ∀ (f : F₁) (k : Fin 3) (p : F × Fin 3), side p.1 p.2 = side (φ f) k →
      ∃ f', p.1 = φ f' ∧ side₁ f' p.2 = side₁ f k) :
    Function.Injective (map (side₁ := side₁) (side := side) φ hφ ψ h) := by
  intro z z' hzz
  obtain ⟨f, x, rfl⟩ := exists_rep z
  obtain ⟨g, y, rfl⟩ := exists_rep z'
  rw [map_mk, map_mk] at hzz
  rcases (mk_eq_mk_iff hs).1 hzz with ⟨e, rfl⟩ | ⟨k, l, hne, hkl, hx, hy, h1, h2⟩
  · rw [hφ e]
  · obtain ⟨f', hf', hs'⟩ := hfull g l (φ f, k) hkl
    obtain rfl : f = f' := hφ hf'
    exact mk_eq_mk_of_glued ⟨k, l, fun e => hne (by
      simp only [Prod.mk.injEq] at e ⊢
      exact ⟨congrArg φ e.1, e.2⟩), hs', hx, hy, h1, h2⟩

/-- A point of a face which is not in the range of a full map of faces is not in the range of
its map. -/
theorem mk_notMem_range_map (hs : SideLeTwo side)
    (hfull : ∀ (f : F₁) (k : Fin 3) (p : F × Fin 3), side p.1 p.2 = side (φ f) k →
      ∃ f', p.1 = φ f' ∧ side₁ f' p.2 = side₁ f k) {g : F} (hg : g ∉ range φ)
    (x : idealTriangle) : mk side g x ∉ range (map (side₁ := side₁) (side := side) φ hφ ψ h) := by
  rintro ⟨z, hz⟩
  obtain ⟨f, y, rfl⟩ := exists_rep z
  rw [map_mk] at hz
  rcases (mk_eq_mk_iff hs).1 hz with ⟨e, -⟩ | ⟨k, l, -, hkl, -⟩
  · exact hg ⟨f, e⟩
  · obtain ⟨f', hf', -⟩ := hfull f k (g, l) hkl.symm
    exact hg ⟨f', hf'.symm⟩

/-- The map of a full map of faces is an open embedding. -/
theorem isOpenEmbedding_map (hs : SideLeTwo side)
    (hfull : ∀ (f : F₁) (k : Fin 3) (p : F × Fin 3), side p.1 p.2 = side (φ f) k →
      ∃ f', p.1 = φ f' ∧ side₁ f' p.2 = side₁ f k) :
    Topology.IsOpenEmbedding (map (side₁ := side₁) (side := side) φ hφ ψ h) := by
  have hinj := map_injective (hφ := hφ) (h := h) hs hfull
  refine .of_continuous_injective_isOpenMap (continuous_map φ hφ ψ h) hinj fun U hU => ?_
  rw [isOpen_iff]
  intro g
  by_cases hg : g ∈ range φ
  · obtain ⟨f, rfl⟩ := hg
    have e : {x : idealTriangle | mk side (φ f) x ∈ map φ hφ ψ h '' U} =
        {x : idealTriangle | mk side₁ f x ∈ U} := by
      ext x
      constructor
      · rintro ⟨z, hz, hzx⟩
        rw [← map_mk φ hφ ψ h] at hzx
        obtain rfl := hinj hzx
        exact hz
      · exact fun hx => ⟨_, hx, rfl⟩
    rw [e]
    exact isOpen_iff.1 hU f
  · have e : {x : idealTriangle | mk side g x ∈ map φ hφ ψ h '' U} = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨z, -, hzx⟩
      exact mk_notMem_range_map (hφ := hφ) (h := h) hs hfull hg x ⟨z, hzx⟩
    rw [e]
    exact isOpen_empty

/-- The range of the map of a full map of faces is closed. -/
theorem isClosed_range_map (hs : SideLeTwo side)
    (hfull : ∀ (f : F₁) (k : Fin 3) (p : F × Fin 3), side p.1 p.2 = side (φ f) k →
      ∃ f', p.1 = φ f' ∧ side₁ f' p.2 = side₁ f k) :
    IsClosed (range (map (side₁ := side₁) (side := side) φ hφ ψ h)) := by
  rw [← isOpen_compl_iff, isOpen_iff]
  intro g
  by_cases hg : g ∈ range φ
  · obtain ⟨f, rfl⟩ := hg
    have e : {x : idealTriangle | mk side (φ f) x ∈ (range (map φ hφ ψ h))ᶜ} = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      exact hx ⟨mk side₁ f x, rfl⟩
    rw [e]
    exact isOpen_empty
  · have e : {x : idealTriangle | mk side g x ∈ (range (map φ hφ ψ h))ᶜ} = univ :=
      eq_univ_of_forall fun x => mk_notMem_range_map (hφ := hφ) (h := h) hs hfull hg x
    rw [e]
    exact isOpen_univ

variable [hs₁ : Fact (SideLeTwo side₁)] [hs : Fact (SideLeTwo side)]

/-- A left inverse of the map of a full map of faces is smooth at the points of its range. -/
theorem contMDiffAt_leftInverse_map
    (hfull : ∀ (f : F₁) (k : Fin 3) (p : F × Fin 3), side p.1 p.2 = side (φ f) k →
      ∃ f', p.1 = φ f' ∧ side₁ f' p.2 = side₁ f k)
    {r : IdealRealization side → IdealRealization side₁}
    (hr : ∀ w, r (map φ hφ ψ h w) = w) (w : IdealRealization side₁) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ r (map φ hφ ψ h w) := by
  set j := map (side₁ := side₁) (side := side) φ hφ ψ h with hj
  have hopen : Topology.IsOpenEmbedding j := isOpenEmbedding_map hs.out hfull
  have hcont : ContinuousAt r (j w) := by
    intro V hV
    rw [hr w] at hV
    refine mem_map.2 (mem_of_superset (hopen.isOpenMap.image_mem_nhds hV) ?_)
    rintro _ ⟨w', hw', rfl⟩
    change r (j w') ∈ V
    rw [hr w']
    exact hw'
  obtain ⟨Φ, hΦ, hev⟩ := exists_isPosAffine_writtenInExtChartAt_map φ hφ ψ h w
  obtain ⟨Ψ, hΨ, hΨΦ⟩ := hΦ.exists_leftInverse
  have key : ∀ᶠ v in 𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) (j w) (j w)),
      extChartAt (𝓡∂ 2) w (r ((extChartAt (𝓡∂ 2) (j w)).symm v)) = Ψ v := by
    -- properties of the points near `j w`
    have hc₁ : ContinuousAt (fun z' => extChartAt (𝓡∂ 2) w (r z')) (j w) := by
      refine ContinuousAt.comp (f := r) (g := extChartAt (𝓡∂ 2) w) ?_ hcont
      rw [hr w]
      exact continuousAt_extChartAt w
    have ht : Tendsto (fun z' => extChartAt (𝓡∂ 2) w (r z')) (𝓝 (j w))
        (𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) w w)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun z' => mem_range_self _)
      have := hc₁.tendsto
      rwa [hr w] at this
    have h1 : ∀ᶠ z' in 𝓝 (j w), writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) w j
        (extChartAt (𝓡∂ 2) w (r z')) = Φ (extChartAt (𝓡∂ 2) w (r z')) := ht.eventually hev
    have h2 : ∀ᶠ z' in 𝓝 (j w), r z' ∈ (extChartAt (𝓡∂ 2) w).source := by
      have := hcont.eventually (show ∀ᶠ w' in 𝓝 (r (j w)), w' ∈ (extChartAt (𝓡∂ 2) w).source by
        rw [hr w]
        exact extChartAt_source_mem_nhds w)
      exact this
    have h3 : ∀ᶠ z' in 𝓝 (j w), z' ∈ range j := hopen.isOpen_range.mem_nhds (mem_range_self w)
    have h4 : ∀ᶠ z' in 𝓝 (j w), extChartAt (𝓡∂ 2) (j w) z' =
        Φ (extChartAt (𝓡∂ 2) w (r z')) := by
      filter_upwards [h1, h2, h3] with z' e1 e2 e3
      obtain ⟨w', rfl⟩ := e3
      rw [hr w'] at e1 e2 ⊢
      rw [← e1]
      simp only [writtenInExtChartAt, Function.comp_apply]
      rw [(extChartAt (𝓡∂ 2) w).left_inv e2]
    have hsymm : Tendsto (extChartAt (𝓡∂ 2) (j w)).symm
        (𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) (j w) (j w))) (𝓝 (j w)) := by
      have := (continuousAt_extChartAt_symm (I := 𝓡∂ 2) (j w)).tendsto
      rw [(extChartAt (𝓡∂ 2) (j w)).left_inv (mem_extChartAt_source (j w))] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [hsymm.eventually h4, extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) (j w)]
      with v e1 e2
    rw [(extChartAt (𝓡∂ 2) (j w)).right_inv e2] at e1
    have e3 := congrArg Ψ e1
    rw [hΨΦ] at e3
    exact e3.symm
  rw [contMDiffAt_iff]
  refine ⟨hcont, ?_⟩
  have key' : (extChartAt (𝓡∂ 2) (r (j w)) ∘ r ∘ (extChartAt (𝓡∂ 2) (j w)).symm)
      =ᶠ[𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) (j w) (j w))] Ψ := by
    rw [hr w]
    exact key
  exact (hΨ.contDiff ∞).contDiffWithinAt.congr_of_eventuallyEq key'
    (key'.self_of_nhdsWithin (mem_range_self _))

/-- **The map of a full map of faces is the inclusion of a summand**, if the source is
non-empty as soon as the target is. -/
theorem exists_isSummand_map
    (hfull : ∀ (f : F₁) (k : Fin 3) (p : F × Fin 3), side p.1 p.2 = side (φ f) k →
      ∃ f', p.1 = φ f' ∧ side₁ f' p.2 = side₁ f k)
    (hne : Nonempty (IdealRealization side) → Nonempty (IdealRealization side₁)) :
    ∃ r : IdealRealization side → IdealRealization side₁,
      Skein.IsSummand (orientation (side := side₁)) (orientation (side := side))
        (map φ hφ ψ h) r := by
  set j := map (side₁ := side₁) (side := side) φ hφ ψ h with hj
  have hinj : Function.Injective j := map_injective hs.out hfull
  have hopen : Topology.IsOpenEmbedding j := isOpenEmbedding_map hs.out hfull
  have hclosed : IsClosed (range j) := isClosed_range_map hs.out hfull
  classical
  let r : IdealRealization side → IdealRealization side₁ := fun z =>
    if hz : z ∈ range j then hz.choose else (hne ⟨z⟩).some
  have hr : ∀ w, r (j w) = w := fun w => by
    have hz : j w ∈ range j := mem_range_self w
    simp only [r, dif_pos hz]
    exact hinj hz.choose_spec
  refine ⟨r, contMDiff_map _ _ _ _ _, fun z => ?_, hr, ⟨hclosed, hopen.isOpen_range⟩,
    preserves_map _ _ _ _, fun z hz => ?_⟩
  · by_cases hz : z ∈ range j
    · obtain ⟨w, rfl⟩ := hz
      exact contMDiffAt_leftInverse_map hfull hr w
    · have hc : r =ᶠ[𝓝 z] fun _ => (hne ⟨z⟩).some := by
        filter_upwards [hclosed.isOpen_compl.mem_nhds hz] with z' hz'
        simp only [r, dif_neg (show z' ∉ range j from hz')]
      exact contMDiffAt_const.congr_of_eventuallyEq hc
  · obtain ⟨f, x, rfl⟩ := exists_rep z
    obtain ⟨k, hx, hk⟩ := (mk_mem_boundary_iff f x).1 hz
    refine (mk_mem_boundary_iff (φ f) x).2 ⟨k, hx, fun p hp => ?_⟩
    obtain ⟨f', hf', hs'⟩ := hfull f k p hp
    have e := hk (f', p.2) hs'
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (by rw [hf', e.1]) e.2

end IdealRealization

end Surface
