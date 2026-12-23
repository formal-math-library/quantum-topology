/-
The image of a coloured ribbon diagram over the square under a smooth map of space, and
isotopies given by families of such maps.
-/
import Canon.Lemmas.RibbonGraph.Det3
import Canon.Lemmas.RibbonGraph.StackIsotopy

/-!
# The image of a diagram under a map of space

* `RibbonGraphB.det3_map`: the determinant of the images of three vectors under a linear map.
* `RibbonGraphB.Diagram.mapSpace`: the image of a diagram under a smooth map of space that is
  injective on the diagram, keeps it in the open cube, is the identity near the points of the
  bottom and top, carries the velocity and the framing vector of each ribbon to independent
  vectors, and at the points of the coupons keeps the orientation of space and keeps the
  coupons upward. The map need not be an immersion of space at the points of the ribbons.
  `RibbonGraphB.Diagram.figure_mapSpace`: its figure is the image of the figure.
* `RibbonGraphB.Diagram.exists_map`: the same with all hypotheses on the figure of the diagram.
* `RibbonGraphB.Diagram.isotopic_of_maps`: a smooth family of such maps that starts at the
  identity and is fixed outside the open cube is an isotopy.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The determinant of the images of three vectors under a linear map is the determinant of the
images of the three vectors of the standard basis times the determinant of the vectors. -/
theorem det3_map (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (a b c : ℝ × ℝ × ℝ) :
    det3 (L a) (L b) (L c) = det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)) * det3 a b c := by
  have key : ∀ u : ℝ × ℝ × ℝ,
      L u = u.1 • L (1, 0, 0) + u.2.1 • L (0, 1, 0) + u.2.2 • L (0, 0, 1) := by
    intro u
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext <;> simp
  rw [key a, key b, key c]
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- A linear map of space under which the standard basis has a positive determinant is
injective. -/
theorem injective_of_det3_pos (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)
    (h : 0 < det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1))) : Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have e1 : det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)) * u.1 = 0 := by
    have := det3_map L u (0, 1, 0) (0, 0, 1)
    rw [hu] at this
    simpa [det3] using this.symm
  have e2 : det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)) * u.2.1 = 0 := by
    have := det3_map L (1, 0, 0) u (0, 0, 1)
    rw [hu] at this
    simpa [det3] using this.symm
  have e3 : det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)) * u.2.2 = 0 := by
    have := det3_map L (1, 0, 0) (0, 1, 0) u
    rw [hu] at this
    simpa [det3] using this.symm
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (mul_eq_zero.1 e1).resolve_left h.ne'
  · exact (mul_eq_zero.1 e2).resolve_left h.ne'
  · exact (mul_eq_zero.1 e3).resolve_left h.ne'

variable {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The velocity of the image of a curve under a map of space. -/
theorem deriv_comp_space {γ : ℝ → ℝ × ℝ × ℝ} {s : ℝ} (hΘ : DifferentiableAt ℝ Θ (γ s))
    (hγ : DifferentiableAt ℝ γ s) :
    deriv (fun s => Θ (γ s)) s = fderiv ℝ Θ (γ s) (deriv γ s) :=
  (hΘ.hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt).deriv

/-- The derivative of the image of a square under a map of space. -/
theorem fderiv_comp_space {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ} (hΘ : DifferentiableAt ℝ Θ (κ q))
    (hκ : DifferentiableAt ℝ κ q) (w : ℝ × ℝ) :
    fderiv ℝ (fun q => Θ (κ q)) q w = fderiv ℝ Θ (κ q) (fderiv ℝ κ q w) := by
  rw [show (fun q => Θ (κ q)) = Θ ∘ κ from rfl, fderiv_comp q hΘ hκ]
  rfl

/-- The image of a smooth vector field along a smooth curve under the derivative of a smooth map
of space is smooth. -/
theorem contDiff_fderiv_comp_apply (hΘ : ContDiff ℝ ∞ Θ) {γ ν : ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) :
    ContDiff ℝ ∞ fun s => fderiv ℝ Θ (γ s) (ν s) :=
  ((hΘ.fderiv_right (m := ∞) (by simp)).comp hγ).clm_apply hν

/-- A curve attached to a base of a square stays attached when both are moved by a
differentiable map of space that keeps the orientation of space at the point of attachment. -/
theorem IsLegAt.mapSpace {γ ν : ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {e top : Bool} {x : ℝ}
    (hΘ : Differentiable ℝ Θ)
    (hdet : 0 < det3 (fderiv ℝ Θ (κ (x, level top)) (1, 0, 0))
      (fderiv ℝ Θ (κ (x, level top)) (0, 1, 0)) (fderiv ℝ Θ (κ (x, level top)) (0, 0, 1)))
    (hγ : Differentiable ℝ γ) (hκ : Differentiable ℝ κ) (h : IsLegAt γ ν κ e top x) :
    IsLegAt (fun s => Θ (γ s)) (fun s => fderiv ℝ Θ (γ s) (ν s)) (fun q => Θ (κ q)) e top x := by
  obtain ⟨h1, ⟨a, b, hb, h2⟩, h3⟩ := h
  refine ⟨by simp only [h1], ⟨a, b, hb, ?_⟩, ?_⟩
  · rw [deriv_comp_space (hΘ _) (hγ _), fderiv_comp_space (hΘ _) (hκ _),
      fderiv_comp_space (hΘ _) (hκ _), ← map_smul, h2, h1, map_add, map_smul, map_smul]
  · show 0 < det3 (fderiv ℝ (fun q => Θ (κ q)) (x, level top) (1, 0))
      (fderiv ℝ (fun q => Θ (κ q)) (x, level top) (0, 1))
      (fderiv ℝ Θ (γ (level e)) (ν (level e)))
    rw [fderiv_comp_space (hΘ _) (hκ _), fderiv_comp_space (hΘ _) (hκ _), h1, det3_map]
    exact mul_pos hdet h3

/-- A curve that ends vertically at a point of a face of the cube still does so, at the same
point with the same framing, when it is moved by a map of space that is the identity near that
point. -/
theorem IsVerticalEnd.mapSpace {γ ν : ℝ → ℝ × ℝ × ℝ} {e top : Bool} {p v : ℝ × ℝ}
    (hγ : Continuous γ)
    (hid : ∀ᶠ q in 𝓝 ((p.1, p.2, level top) : ℝ × ℝ × ℝ), Θ q = q)
    (h : IsVerticalEnd γ ν e top p v) :
    IsVerticalEnd (fun s => Θ (γ s)) (fun s => fderiv ℝ Θ (γ s) (ν s)) e top p v := by
  obtain ⟨h1, h2, h3⟩ := h
  have hid' : ∀ᶠ q in 𝓝 ((p.1, p.2, level top) : ℝ × ℝ × ℝ),
      Θ q = q ∧ fderiv ℝ Θ q = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
    filter_upwards [hid.eventually_nhds] with q hq
    refine ⟨hq.self_of_nhds, ?_⟩
    have hq' : Θ =ᶠ[𝓝 q] id := hq
    rw [hq'.fderiv_eq, fderiv_id]
  have hlim : Filter.Tendsto γ (𝓝[Icc 0 1] (level e)) (𝓝 (p.1, p.2, level top)) := by
    rw [← h1]
    exact hγ.continuousAt.mono_left nhdsWithin_le_nhds
  have hev := hlim.eventually hid'
  have h0 := hid'.self_of_nhds
  refine ⟨?_, ?_, ?_⟩
  · show Θ (γ (level e)) = _
    rw [h1, h0.1]
  · show fderiv ℝ Θ (γ (level e)) (ν (level e)) = _
    rw [h1, h0.2, h2]
    rfl
  · filter_upwards [h3, hev] with s hs hs'
    refine ⟨?_, ?_, ?_⟩
    · show (Θ (γ s)).1 = p.1
      rw [hs'.1]
      exact hs.1
    · show (Θ (γ s)).2.1 = p.2
      rw [hs'.1]
      exact hs.2.1
    · show fderiv ℝ Θ (γ s) (ν s) = fderiv ℝ Θ (γ (level e)) (ν (level e))
      rw [hs'.2, h1, h0.2, hs.2.2]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The image of a diagram under a smooth map `Θ` of space: a diagram with the same bottom and
top, with the same graph and colouring, whose ribbons and coupons are those of `D` moved by `Θ`
and whose framing vectors are moved by the derivative of `Θ`.

The map is injective on the points of the diagram, carries those of them that lie in the open
cube into the open cube and is the identity near the points of the bottom and of the top. Its
derivative carries the velocity and the framing vector of each ribbon to independent vectors.
At the points of the coupons it keeps the orientation of space, and it keeps the coupons
upward. -/
def mapSpace (D : Diagram A B) (hΘ : ContDiff ℝ ∞ Θ) (hinj : InjOn Θ D.support)
    (hcube : ∀ q ∈ D.support, q ∈ openCube → Θ q ∈ openCube)
    (hface : ∀ top, ∀ a ∈ (if top then B else A).pts,
      ∀ᶠ q in 𝓝 ((a.1.1, a.1.2, level top) : ℝ × ℝ × ℝ), Θ q = q)
    (hstrand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![fderiv ℝ Θ (D.strand r s) (deriv (D.strand r) s),
        fderiv ℝ Θ (D.strand r s) (D.framing r s)])
    (hdet : ∀ c, ∀ q ∈ unitSquare, 0 < det3 (fderiv ℝ Θ (D.plaque c q) (1, 0, 0))
      (fderiv ℝ Θ (D.plaque c q) (0, 1, 0)) (fderiv ℝ Θ (D.plaque c q) (0, 0, 1)))
    (hup : ∀ c, ∀ q ∈ unitSquare,
      0 < (fderiv ℝ Θ (D.plaque c q) (fderiv ℝ (D.plaque c) q (0, 1))).2.2) :
    Diagram A B where
  graph := D.graph
  colouring := D.colouring
  strand r s := Θ (D.strand r s)
  framing r s := fderiv ℝ Θ (D.strand r s) (D.framing r s)
  plaque c q := Θ (D.plaque c q)
  boundary_covered top a ha := by
    obtain ⟨b, hb, hb'⟩ := D.boundary_covered top a ha
    exact ⟨b, hb, by rw [hb']; exact (hface top a ha).self_of_nhds⟩
  plaque_upward c q hq := by
    rw [fderiv_comp_space ((hΘ.differentiable (by simp)).differentiableAt)
      (((D.plaque_contDiff c).differentiable (by simp)).differentiableAt)]
    exact hup c q hq
  strand_contDiff r := hΘ.comp (D.strand_contDiff r)
  framing_contDiff r :=
    contDiff_fderiv_comp_apply hΘ (D.strand_contDiff r) (D.framing_contDiff r)
  plaque_contDiff c := hΘ.comp (D.plaque_contDiff c)
  framing_independent r s hs := by
    rw [deriv_comp_space ((hΘ.differentiable (by simp)).differentiableAt)
      (((D.strand_contDiff r).differentiable (by simp)).differentiableAt)]
    exact hstrand r s hs
  plaque_immersion c q hq := by
    intro x y hxy
    rw [fderiv_comp_space ((hΘ.differentiable (by simp)).differentiableAt)
      (((D.plaque_contDiff c).differentiable (by simp)).differentiableAt),
      fderiv_comp_space ((hΘ.differentiable (by simp)).differentiableAt)
      (((D.plaque_contDiff c).differentiable (by simp)).differentiableAt)] at hxy
    exact D.plaque_immersion c q hq (injective_of_det3_pos _ (hdet c q hq) hxy)
  annular_periodic r hr :=
    ⟨fun s => by simp only [(D.annular_periodic r hr).1 s],
      fun s => by simp only [(D.annular_periodic r hr).1 s, (D.annular_periodic r hr).2 s]⟩
  strand_injective r r' s s' hs hs' h :=
    D.strand_injective r r' s s' hs hs'
      (hinj (D.strand_mem_support r hs) (D.strand_mem_support r' hs') h)
  plaque_injective c c' q q' hq hq' h :=
    D.plaque_injective c c' q q' hq hq'
      (hinj (D.plaque_mem_support c hq) (D.plaque_mem_support c' hq') h)
  strand_plaque r c s q hs hq h :=
    D.strand_plaque r c s q hs hq
      (hinj (D.strand_mem_support r hs) (D.plaque_mem_support c hq) h)
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    refine ⟨h3.1, fun {b x} hbx => ?_⟩
    have hx := h2 x (List.of_mem_zip hbx).2
    exact (h3.2 hbx).mapSpace (hΘ.differentiable (by simp))
      (hdet c _ ⟨⟨hx.1.le, hx.2.le⟩, level_mem_Icc top⟩)
      ((D.strand_contDiff b.1).differentiable (by simp))
      ((D.plaque_contDiff c).differentiable (by simp))
  strand_mem_openCube r s hs h :=
    hcube _ (D.strand_mem_support r hs) (D.strand_mem_openCube r s hs h)
  plaque_mem_openCube c q hq :=
    hcube _ (D.plaque_mem_support c hq) (D.plaque_mem_openCube c q hq)
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3⟩ := D.free_end b hb
    exact ⟨top, a, ha, h1, h2, h3.mapSpace (D.strand_contDiff b.1).continuous (hface top a ha)⟩

/-- The figure of the image of a diagram under a map of space is the image of its figure. -/
theorem figure_mapSpace (D : Diagram A B) (hΘ : ContDiff ℝ ∞ Θ) (hinj : InjOn Θ D.support)
    (hcube : ∀ q ∈ D.support, q ∈ openCube → Θ q ∈ openCube)
    (hface : ∀ top, ∀ a ∈ (if top then B else A).pts,
      ∀ᶠ q in 𝓝 ((a.1.1, a.1.2, level top) : ℝ × ℝ × ℝ), Θ q = q)
    (hstrand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![fderiv ℝ Θ (D.strand r s) (deriv (D.strand r) s),
        fderiv ℝ Θ (D.strand r s) (D.framing r s)])
    (hdet : ∀ c, ∀ q ∈ unitSquare, 0 < det3 (fderiv ℝ Θ (D.plaque c q) (1, 0, 0))
      (fderiv ℝ Θ (D.plaque c q) (0, 1, 0)) (fderiv ℝ Θ (D.plaque c q) (0, 0, 1)))
    (hup : ∀ c, ∀ q ∈ unitSquare,
      0 < (fderiv ℝ Θ (D.plaque c q) (fderiv ℝ (D.plaque c) q (0, 1))).2.2) :
    (D.mapSpace hΘ hinj hcube hface hstrand hdet hup).figure = D.figure.map Θ := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [figure, Figure.map, strandFigure, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
      simp only [mapSpace, map_add, map_smul]
      rw [deriv_comp_space ((hΘ.differentiable (by simp)).differentiableAt)
        (((D.strand_contDiff r).differentiable (by simp)).differentiableAt)]
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
      simp only [mapSpace, map_add, map_smul]
      rw [deriv_comp_space ((hΘ.differentiable (by simp)).differentiableAt)
        (((D.strand_contDiff r).differentiable (by simp)).differentiableAt)]
  · show (D.mapSpace hΘ hinj hcube hface hstrand hdet hup).couponFigure = _
    simp only [figure, Figure.map, couponFigure]
    rw [← range_comp]
    rfl

/-- If a linear map carries the tangent vector and the framing vector of every point of the
figure of a diagram to independent vectors, it carries the velocity and the framing vector of
every ribbon to independent vectors. -/
theorem linearIndependent_of_figure (D : Diagram A B)
    {L : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ}
    (h : ∀ z ∈ D.figure.1, LinearIndependent ℝ ![L z.1 z.2.1, L z.1 z.2.2.1])
    (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![L (D.strand r s) (deriv (D.strand r) s),
      L (D.strand r s) (D.framing r s)] := by
  have hz : (D.strand r s, (1 * outward (D.graph.dir r)) • deriv (D.strand r) s,
      (1 : ℝ) • D.framing r s + (0 : ℝ) • deriv (D.strand r) s, D.colouring.ribbon r) ∈
      D.figure.1 := ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
  have h1 := LinearIndependent.pair_iff.1 (h _ hz)
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have hσ : outward (D.graph.dir r) * outward (D.graph.dir r) = 1 := by
    cases D.graph.dir r <;> simp [outward]
  have h2 := h1 (a * outward (D.graph.dir r)) b (by
    simp only [one_mul, one_smul, zero_smul, add_zero, map_smul, smul_smul]
    rw [mul_assoc, hσ, mul_one]
    exact hab)
  refine ⟨?_, h2.2⟩
  have h3 : a * outward (D.graph.dir r) * outward (D.graph.dir r) = 0 := by
    rw [h2.1, zero_mul]
  rwa [mul_assoc, hσ, mul_one] at h3

/-- The image of the figure of a diagram under a smooth map `Θ` of space is the figure of a
diagram with the same bottom and top, when `Θ` is injective on the points of the diagram,
carries those of them that lie in the open cube into the open cube, is the identity near the
bottom and the top faces of the cube, carries the tangent vector and the framing vector of
every point of the figure to independent vectors, and at the points of the coupons keeps the
orientation of space and keeps the coupons upward. The map need not be an immersion of space at
the points of the ribbons. -/
theorem exists_map (D : Diagram A B) (hΘ : ContDiff ℝ ∞ Θ) (hinj : InjOn Θ D.support)
    (hface : ∃ δ > 0, ∀ p : ℝ × ℝ × ℝ, (p.2.2 ≤ δ ∨ 1 - δ ≤ p.2.2) → Θ p = p)
    (hcube : ∀ p ∈ D.support, p ∈ openCube → Θ p ∈ openCube)
    (hstrand : ∀ z ∈ D.figure.1,
      LinearIndependent ℝ ![fderiv ℝ Θ z.1 z.2.1, fderiv ℝ Θ z.1 z.2.2.1])
    (hdet : ∀ c, ∀ q ∈ unitSquare, 0 < det3 (fderiv ℝ Θ (D.plaque c q) (1, 0, 0))
      (fderiv ℝ Θ (D.plaque c q) (0, 1, 0)) (fderiv ℝ Θ (D.plaque c q) (0, 0, 1)))
    (hup : ∀ c, ∀ q ∈ unitSquare,
      0 < (fderiv ℝ Θ (D.plaque c q) (fderiv ℝ (D.plaque c) q (0, 1))).2.2) :
    ∃ E : Diagram A B, E.figure = D.figure.map Θ := by
  obtain ⟨δ, hδ, hfix⟩ := hface
  have hface' : ∀ top, ∀ a ∈ (if top then B else A).pts,
      ∀ᶠ q in 𝓝 ((a.1.1, a.1.2, level top) : ℝ × ℝ × ℝ), Θ q = q := by
    intro top a _
    cases top
    · have hopen : IsOpen {q : ℝ × ℝ × ℝ | q.2.2 < δ} :=
        isOpen_lt continuous_snd.snd continuous_const
      have hmem : ((a.1.1, a.1.2, level false) : ℝ × ℝ × ℝ) ∈ {q : ℝ × ℝ × ℝ | q.2.2 < δ} := by
        simpa [level] using hδ
      filter_upwards [hopen.mem_nhds hmem] with q hq using hfix q (Or.inl (le_of_lt hq))
    · have hopen : IsOpen {q : ℝ × ℝ × ℝ | 1 - δ < q.2.2} :=
        isOpen_lt continuous_const continuous_snd.snd
      have hmem : ((a.1.1, a.1.2, level true) : ℝ × ℝ × ℝ) ∈
          {q : ℝ × ℝ × ℝ | 1 - δ < q.2.2} := by
        simpa [level] using hδ
      filter_upwards [hopen.mem_nhds hmem] with q hq using hfix q (Or.inr (le_of_lt hq))
  have hstrand' := fun r s hs => D.linearIndependent_of_figure (L := fderiv ℝ Θ) hstrand r
    (s := s) hs
  exact ⟨D.mapSpace hΘ hinj hcube hface' hstrand' hdet hup,
    D.figure_mapSpace hΘ hinj hcube hface' hstrand' hdet hup⟩

/-- A smooth family of maps of space that starts at the identity and is fixed outside the open
cube is an isotopy from a diagram to every diagram whose figure is the image of its figure at
time `1`, provided that at each time of `[0, 1]` the map is injective on the points of the
diagram, is the identity near the bottom and the top faces of the cube, carries the points of
the diagram in the open cube into the open cube, carries the tangent vector and the framing
vector of every point of the figure to independent vectors, and at the points of the coupons
keeps the orientation of space and keeps the coupons upward. -/
theorem isIsotopy_of_maps {D D' : Diagram A B} {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2) (h0 : ∀ p, H 0 p = p)
    (hout : ∀ t, ∀ p ∉ openCube, H t p = p)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (H t) D.support ∧
      (∃ δ > 0, ∀ p : ℝ × ℝ × ℝ, (p.2.2 ≤ δ ∨ 1 - δ ≤ p.2.2) → H t p = p) ∧
      (∀ p ∈ D.support, p ∈ openCube → H t p ∈ openCube) ∧
      (∀ z ∈ D.figure.1,
        LinearIndependent ℝ ![fderiv ℝ (H t) z.1 z.2.1, fderiv ℝ (H t) z.1 z.2.2.1]) ∧
      (∀ c, ∀ q ∈ unitSquare, 0 < det3 (fderiv ℝ (H t) (D.plaque c q) (1, 0, 0))
        (fderiv ℝ (H t) (D.plaque c q) (0, 1, 0)) (fderiv ℝ (H t) (D.plaque c q) (0, 0, 1))) ∧
      ∀ c, ∀ q ∈ unitSquare,
        0 < (fderiv ℝ (H t) (D.plaque c q) (fderiv ℝ (D.plaque c) q (0, 1))).2.2)
    (hfig : D'.figure = D.figure.map (H 1)) : D.IsIsotopy H D' := by
  refine ⟨hH, h0, ⟨Icc 0 1, isThreeBall_cube, subset_rfl, fun t p hp =>
    hout t p fun hp' => hp (openCube_subset_interior_cube hp')⟩, fun t ht => ⟨(h t ht).1, ?_⟩,
    congrArg _ hfig⟩
  obtain ⟨hinj, hface, hcube, hstrand, hdet, hup⟩ := h t ht
  exact D.exists_map (contDiff_slice hH t) hinj hface hcube hstrand hdet hup

/-- Two diagrams are isotopic when a smooth family of maps of space that starts at the identity
and is fixed outside the open cube carries the figure of the first onto the figure of the second
at time `1`, provided that at each time of `[0, 1]` the map is injective on the points of the
first diagram, is the identity near the bottom and the top faces of the cube, carries the points
of the diagram in the open cube into the open cube, carries the tangent vector and the framing
vector of every point of the figure to independent vectors, and at the points of the coupons
keeps the orientation of space and keeps the coupons upward. -/
theorem isotopic_of_maps {D D' : Diagram A B} {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2) (h0 : ∀ p, H 0 p = p)
    (hout : ∀ t, ∀ p ∉ openCube, H t p = p)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (H t) D.support ∧
      (∃ δ > 0, ∀ p : ℝ × ℝ × ℝ, (p.2.2 ≤ δ ∨ 1 - δ ≤ p.2.2) → H t p = p) ∧
      (∀ p ∈ D.support, p ∈ openCube → H t p ∈ openCube) ∧
      (∀ z ∈ D.figure.1,
        LinearIndependent ℝ ![fderiv ℝ (H t) z.1 z.2.1, fderiv ℝ (H t) z.1 z.2.2.1]) ∧
      (∀ c, ∀ q ∈ unitSquare, 0 < det3 (fderiv ℝ (H t) (D.plaque c q) (1, 0, 0))
        (fderiv ℝ (H t) (D.plaque c q) (0, 1, 0)) (fderiv ℝ (H t) (D.plaque c q) (0, 0, 1))) ∧
      ∀ c, ∀ q ∈ unitSquare,
        0 < (fderiv ℝ (H t) (D.plaque c q) (fderiv ℝ (D.plaque c) q (0, 1))).2.2)
    (hfig : D'.figure = D.figure.map (H 1)) : D.IsotopicB D' :=
  Or.inl ⟨H, isIsotopy_of_maps hH h0 hout h hfig⟩

/-- A diagram whose figure has no coupon has no coupon. -/
theorem isEmpty_coupons_of_figure (D : Diagram A B) (h : D.figure.2 = ∅) :
    IsEmpty (Fin D.graph.coupons) :=
  ⟨fun c => by
    have hc : (unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c)) ∈
        D.figure.2 := mem_range_self c
    rw [h] at hc
    exact notMem_empty _ hc⟩

/-- The statement `RibbonGraphB.Diagram.isotopic_of_maps` for a diagram without coupons: a smooth
family of maps of space that starts at the identity and is fixed outside the open cube carries
the diagram to an isotopic diagram, provided that at each time of `[0, 1]` the map is injective
on the points of the diagram, is the identity near the bottom and the top faces of the cube,
carries the points of the diagram in the open cube into the open cube, and carries the tangent
vector and the framing vector of every point of the figure to independent vectors. -/
theorem isotopic_of_maps_of_no_coupon {D D' : Diagram A B} {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hD : D.figure.2 = ∅) (hH : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2)
    (h0 : ∀ p, H 0 p = p) (hout : ∀ t, ∀ p ∉ openCube, H t p = p)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (H t) D.support ∧
      (∃ δ > 0, ∀ p : ℝ × ℝ × ℝ, (p.2.2 ≤ δ ∨ 1 - δ ≤ p.2.2) → H t p = p) ∧
      (∀ p ∈ D.support, p ∈ openCube → H t p ∈ openCube) ∧
      ∀ z ∈ D.figure.1,
        LinearIndependent ℝ ![fderiv ℝ (H t) z.1 z.2.1, fderiv ℝ (H t) z.1 z.2.2.1])
    (hfig : D'.figure = D.figure.map (H 1)) : D.IsotopicB D' := by
  have hE := D.isEmpty_coupons_of_figure hD
  exact isotopic_of_maps hH h0 hout (fun t ht => ⟨(h t ht).1, (h t ht).2.1, (h t ht).2.2.1,
    (h t ht).2.2.2, fun c => hE.elim c, fun c => hE.elim c⟩) hfig

end Diagram

end RibbonGraphB

end
