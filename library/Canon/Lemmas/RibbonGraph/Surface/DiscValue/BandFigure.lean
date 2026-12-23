/-
The figures of pictures in cubes moved inside their cubes, for the value of skein relations over
the square.
-/
import Canon.Lemmas.RibbonGraph.Surface.CubeMap
import Canon.Lemmas.RibbonGraph.Surface.DiagramMargin
import Canon.Lemmas.RibbonGraph.Surface.Locality.CubePicture
import Canon.Lemmas.RibbonGraph.Surface.RibbonPatch
import Canon.Lemmas.RibbonGraph.Surface.CubeValues

/-!
# Pictures moved inside their cubes

Outside the open cube the diagrams of a picture have the same points. A map supported in a
compact part of the open cube and carried by it changes the points and the coupons inside alone,
as it changes the parts. Cubes that agree near the closed cube carry the same pictures, and
finitely many diagrams over the square share one margin.

## Main statements

* `RibbonGraphB.SurfaceDiagram.IsCubePicture.mem_mapSpace_cubeMap_iff`
* `RibbonGraphB.SurfaceDiagram.IsCubePicture.mem_of_notMem_openCube`
* `RibbonGraphB.SurfaceDiagram.IsCubePicture.congr_of_eventuallyEq`
* `RibbonGraphB.Diagram.exists_common_margin`
-/

open CategoryTheory MonoidalCategory Set Filter TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {n : ℕ}

/-- Finitely many diagrams over the square have one margin, at most an eighth. -/
theorem Diagram.exists_common_margin (E : Fin n → Diagram A B) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 / 8 ∧ ∀ i,
      (∀ z ∈ (E i).figure.1, z.1.1 ∈ Icc (2 * δ) (1 - 2 * δ) ∧
        z.1.2.1 ∈ Icc (2 * δ) (1 - 2 * δ) ∧ z.1.2.2 ∈ Icc (0 : ℝ) 1) ∧
      (∀ top, ∀ z ∈ (E i).figure.1, |z.1.2.2 - level top| ≤ 2 * δ →
        z ∈ (if top then B else A).cylinder.1) ∧
      (∀ top, ∀ z ∈ (if top then B else A).cylinder.1,
        |z.1.2.2 - level top| ≤ 2 * δ → z ∈ (E i).figure.1) ∧
      ∀ c, ∀ q ∈ unitSquare, ((E i).plaque c q).1 ∈ Ioo (2 * δ) (1 - 2 * δ) ∧
        ((E i).plaque c q).2.1 ∈ Ioo (2 * δ) (1 - 2 * δ) ∧
          ((E i).plaque c q).2.2 ∈ Ioo (2 * δ) (1 - 2 * δ) := by
  choose η hη h1 h2 h3 h4 using fun i => (E i).exists_collar_margin
  obtain ⟨δ, ⟨hδ, hδ8⟩, hδ0⟩ : ∃ δ, ((∀ i, 2 * δ ≤ η i) ∧ δ ≤ 1 / 8) ∧ (0 : ℝ) < δ := by
    have hc : ∀ i, ∀ᶠ δ : ℝ in 𝓝[>] 0, 2 * δ ≤ η i := fun i => by
      filter_upwards [Ioo_mem_nhdsGT (half_pos (hη i))] with δ hδ
      linarith [hδ.2]
    have h8 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ 1 / 8 := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with δ hδ using hδ.2.le
    exact (((eventually_all.2 hc).and h8).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ0, hδ8, fun i => ⟨fun z hz => ?_, fun top z hz h => h2 i top z hz (h.trans (hδ i)),
    fun top z hz h => h3 i top z hz (h.trans (hδ i)), fun c q hq => ?_⟩⟩
  · obtain ⟨a, b, e⟩ := h1 i z hz
    exact ⟨Icc_subset_Icc (hδ i) (by linarith [hδ i]) a,
      Icc_subset_Icc (hδ i) (by linarith [hδ i]) b, e⟩
  · obtain ⟨a, b, e⟩ := h4 i c q hq
    have hs := Ioo_subset_Ioo (hδ i) (by linarith [hδ i] : 1 - η i ≤ 1 - 2 * δ)
    exact ⟨hs a, hs b, hs e⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {T : Fin n → SurfaceDiagram U X Y} {ε : ℝ × ℝ × ℝ → M × ℝ}

namespace SurfaceDiagram

/-- A cube agreeing with that of a picture near each point of the closed cube has the picture. -/
theorem IsCubePicture.congr_of_eventuallyEq {F : Fin n → Figure C} (h : IsCubePicture ε F T)
    {ε' : ℝ × ℝ × ℝ → M × ℝ} (hε' : IsSurfaceCube U ε')
    (e : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ε =ᶠ[𝓝 x] ε')
    (hF1 : ∀ i, ∀ z ∈ (F i).1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1)
    (hF2 : ∀ i, ∀ w ∈ (F i).2, ∀ q, w.1 q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) : IsCubePicture ε' F T := by
  have him : ε' '' Icc 0 1 = ε '' Icc 0 1 := image_congr fun x hx => (e x hx).self_of_nhds.symm
  refine ⟨hε', fun i => ?_, fun i j => him ▸ h.outside_eq i j⟩
  rw [him, h.inside_eq i]
  refine Prod.ext (image_congr fun z hz => ?_) (image_congr fun w hw => ?_)
  · simp only [(e _ (hF1 i z hz)).self_of_nhds, spaceDeriv_congr (e _ (hF1 i z hz))]
  · exact Prod.ext (funext fun q => (e _ (hF2 i w hw q)).self_of_nhds) rfl

variable {E : Fin n → Diagram A B}

/-- Outside the open cube the diagrams of a picture have the same points. -/
theorem IsCubePicture.mem_of_notMem_openCube (h : IsCubePicture ε (fun i => (E i).figure) T)
    (i j : Fin n) {z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (T i).figure.1)
    (ho : z.1 ∉ ε '' openCube) : z ∈ (T j).figure.1 := by
  by_cases hzK : z.1 ∈ ε '' Icc 0 1
  · have hz' : z ∈ ((T i).figure.inside (ε '' Icc 0 1)).1 := ⟨hz, hzK⟩
    rw [h.inside_eq i] at hz'
    obtain ⟨d, hd, rfl⟩ := hz'
    obtain ⟨hsq, hI⟩ :=
      (E i).mem_openSquare_and_mem_Icc_of_mem_support ((E i).fst_mem_support_of_mem_figure hd)
    obtain ⟨top, htop⟩ : ∃ top, d.1.2.2 = level top := by
      rcases hI.1.eq_or_lt with h0 | h0
      · exact ⟨false, by simp [level, ← h0]⟩
      · rcases hI.2.eq_or_lt with h1 | h1
        · exact ⟨true, by simp [level, h1]⟩
        · exact absurd (mem_image_of_mem ε (⟨hsq, h0, h1⟩ : d.1 ∈ openCube)) ho
    obtain ⟨δ, hδ, -, hm⟩ := Diagram.exists_common_margin E
    have hcyl := (hm i).2.1 top d hd (by rw [htop, sub_self, abs_zero]; positivity)
    have hd' : (ε d.1, spaceDeriv ε d.1 d.2.1, spaceDeriv ε d.1 d.2.2.1, d.2.2.2) ∈
        ((T j).figure.inside (ε '' Icc 0 1)).1 := by
      rw [h.inside_eq j]
      exact ⟨d, (hm j).2.2.1 top d hcyl (by rw [htop, sub_self, abs_zero]; positivity), rfl⟩
    exact hd'.1
  · have hz' : z ∈ ((T i).figure.outside (ε '' Icc 0 1)).1 := ⟨hz, hzK⟩
    rw [h.outside_eq i j] at hz'
    exact hz'.1

variable [T2Space M] {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K : Set (ℝ × ℝ × ℝ)}
  (h : IsCubePicture ε (fun i => (E i).figure) T) (hKc : IsCompact K) (hKo : K ⊆ openCube)
  (hgs : ContDiff ℝ ∞ g) (hfix : ∀ x ∉ K, g x = x)
include h hKc hKo hgs hfix

/-- **The points of a carried picture**: outside the open cube those of the diagram, inside the
images of those of the part. -/
theorem IsCubePicture.mem_mapSpace_cubeMap_iff (i : Fin n)
    (z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ ((T i).figure.mapSpace (cubeMap ε g)).1 ↔
      (z ∈ (T i).figure.1 ∧ z.1 ∉ ε '' openCube) ∨ ∃ d ∈ (E i).figure.1, d.1 ∈ openCube ∧
        (ε (g d.1), spaceDeriv ε (g d.1) (fderiv ℝ g d.1 d.2.1),
          spaceDeriv ε (g d.1) (fderiv ℝ g d.1 d.2.2.1), d.2.2.2) = z := by
  have hfix' : ∀ x ∈ openCube, x ∉ K → g x = x := fun x _ hx => hfix x hx
  have hgsm : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => g z.2 := hgs.comp contDiff_snd
  have hKim : IsClosed (ε '' K) := (hKc.image h.cube.contMDiff.continuous).isClosed
  have hev : ∀ y ∉ ε '' openCube, ∀ᶠ p in 𝓝 y, cubeMap ε g p = p := fun y hy =>
    eventually_of_mem (hKim.isOpen_compl.mem_nhds fun hm => hy (image_mono hKo hm)) fun p hp =>
      cubeMap_eq_self hfix' hp
  have hin : ∀ {d : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}, d.1 ∈ openCube →
      ((cubeMap ε g (ε d.1), spaceMapDeriv (cubeMap ε g) (ε d.1) (spaceDeriv ε d.1 d.2.1),
        spaceMapDeriv (cubeMap ε g) (ε d.1) (spaceDeriv ε d.1 d.2.2.1), d.2.2.2) :
          (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) =
        (ε (g d.1), spaceDeriv ε (g d.1) (fderiv ℝ g d.1 d.2.1),
          spaceDeriv ε (g d.1) (fderiv ℝ g d.1 d.2.2.1), d.2.2.2) := fun {d} hd => by
    have e := h.cube.spaceMapDeriv_cubeMap (G := fun _ : ℝ => g) hgsm hKc hKo
      (fun _ x hx => hfix' x hx) 0 hd
    rw [e, e, h.cube.cubeMap_apply g hd]
  constructor
  · rintro ⟨z₀, hz₀, rfl⟩
    by_cases ho : z₀.1 ∈ ε '' openCube
    · have hz' : z₀ ∈ ((T i).figure.inside (ε '' Icc 0 1)).1 :=
        ⟨hz₀, image_mono openCube_subset_Icc ho⟩
      rw [h.inside_eq i] at hz'
      obtain ⟨d, hd, rfl⟩ := hz'
      obtain ⟨x, hx, e⟩ := ho
      obtain rfl := h.cube.2.2.1 (openCube_subset_Icc hx) ((E i).mem_Icc_of_mem_figure.1 d hd) e
      exact Or.inr ⟨d, hd, hx, (hin hx).symm⟩
    · refine Or.inl ?_
      simp only [spaceMapDeriv_of_eventually_eq_id (hev _ ho), (hev _ ho).self_of_nhds]
      exact ⟨hz₀, ho⟩
  · rintro (⟨hz, ho⟩ | ⟨d, hd, hdo, rfl⟩)
    · exact ⟨z, hz, by
        simp only [spaceMapDeriv_of_eventually_eq_id (hev _ ho), (hev _ ho).self_of_nhds]⟩
    · have hz' : (ε d.1, spaceDeriv ε d.1 d.2.1, spaceDeriv ε d.1 d.2.2.1, d.2.2.2) ∈
          ((T i).figure.inside (ε '' Icc 0 1)).1 := by
        rw [h.inside_eq i]
        exact ⟨d, hd, rfl⟩
      exact ⟨_, hz'.1, hin hdo⟩

omit [T2Space M] hKc hgs in
/-- **The coupons of a carried picture**: those away from the cube stay, the others are the
images of those of the part. -/
theorem IsCubePicture.cases_of_mem_mapSpace_cubeMap (i : Fin n)
    {w : (unitSquare → M × ℝ) × Arrow C} (hw : w ∈ ((T i).figure.mapSpace (cubeMap ε g)).2) :
    w ∈ ((T i).figure.outside (ε '' Icc 0 1)).2 ∨
      ∃ c, w.1 = fun q : unitSquare => ε (g ((E i).plaque c q)) := by
  obtain ⟨w₀, hw₀, rfl⟩ := hw
  by_cases hm : (range w₀.1 ∩ ε '' Icc 0 1).Nonempty
  · have hw' : w₀ ∈ ((T i).figure.inside (ε '' Icc 0 1)).2 := ⟨hw₀, hm⟩
    rw [h.inside_eq i] at hw'
    obtain ⟨v, ⟨c, rfl⟩, rfl⟩ := hw'
    exact Or.inr ⟨c, funext fun q => h.cube.cubeMap_apply g ((E i).plaque_mem_openCube c q q.2)⟩
  · have hd := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hm)
    refine Or.inl ?_
    have e : cubeMap ε g ∘ w₀.1 = w₀.1 := funext fun q =>
      cubeMap_eq_self (fun x _ hx => hfix x hx) fun hL =>
        disjoint_left.1 hd ⟨q, rfl⟩ (image_mono (hKo.trans openCube_subset_Icc) hL)
    show (cubeMap ε g ∘ w₀.1, w₀.2) ∈ ((T i).figure.outside (ε '' Icc 0 1)).2
    rw [e]
    exact ⟨hw₀, hd⟩

end SurfaceDiagram

end RibbonGraphB

end
