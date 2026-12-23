/-
Height functions of an embedding of surfaces with boundary.
-/
import Canon.Lemmas.Manifold.BoundaryLocallyConnected
import Canon.Lemmas.Published5.StatedSkeinMap.BoundaryLine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Height functions of an embedding of surfaces

Let `f : S → S'` be an embedding of oriented surfaces with boundary.  Several boundary edges of
`S` may lie in one boundary edge of `S'`.  A height function of `f` is a smooth function `φ` on the
thickened surface `S × ℝ`, increasing in the height, for which the map `(x, t) ↦ (f x, φ (x, t))`
keeps the order of the heights over each boundary edge of `S` and puts two boundary edges of `S`
that lie in one boundary edge of `S'` one above the other, in their order along this edge.  The
direction of the boundary edges of `S'` is given by an orientation `o₁` of `S'`.

## Main definitions and results

* `Published5.IsHeightFunction o₁ f φ`: `φ` is a height function of `f`.
* `Published5.exists_isHeightFunction`: an embedding has one, if no compact boundary component of
  `S'` contains the images of two boundary components of `S`.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.HalfPlaneBoundary

noncomputable section

namespace Published5

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S']

/-- The function `φ` on the thickened surface `S × ℝ` is a *height function* of the map `f` from
the surface `S` to the surface `S'` with the orientation `o₁`: it is smooth and its derivative in
the height is positive; over two points of one boundary edge of `S` it takes the same values; if the
images of two different boundary edges of `S` lie in one boundary component of `S'`, then one of
them comes before the other in the direction of the boundary; and if `f x` comes before `f y`, for
`x` and `y` on two different boundary edges of `S`, then all the values of `φ` over `x` are smaller
than all its values over `y`. -/
def IsHeightFunction (o₁ : Manifold.Orientation (𝓡∂ 2) S') (f : S → S') (φ : S × ℝ → ℝ) : Prop :=
  ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ ∧ (∀ x t, 0 < deriv (fun s => φ (x, s)) t) ∧
    ∀ x ∈ (𝓡∂ 2).boundary S, ∀ y ∈ (𝓡∂ 2).boundary S,
      (connectedComponentIn ((𝓡∂ 2).boundary S) x = connectedComponentIn ((𝓡∂ 2).boundary S) y →
        ∀ t, φ (x, t) = φ (y, t)) ∧
      (connectedComponentIn ((𝓡∂ 2).boundary S) x ≠ connectedComponentIn ((𝓡∂ 2).boundary S) y →
        (connectedComponentIn ((𝓡∂ 2).boundary S') (f x) =
            connectedComponentIn ((𝓡∂ 2).boundary S') (f y) →
          BoundaryPrecedes o₁ (f x) (f y) ∨ BoundaryPrecedes o₁ (f y) (f x)) ∧
        (BoundaryPrecedes o₁ (f x) (f y) → ∀ s t, φ (x, s) < φ (y, t)))

/-- The boundary edges of a surface have coordinates in which they run upwards: there is a function
on the surface whose restriction to each boundary component that is not compact is injective and is
the smaller at the one of two points that comes first. -/
theorem exists_edgeCoordinate [T2Space S'] [SecondCountableTopology S']
    (o' : Manifold.Orientation (𝓡∂ 2) S') :
    ∃ κ : S' → ℝ, ∀ y ∈ (𝓡∂ 2).boundary S',
      ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S') y) →
        ∀ v ∈ connectedComponentIn ((𝓡∂ 2).boundary S') y,
          ∀ w ∈ connectedComponentIn ((𝓡∂ 2).boundary S') y,
            (BoundaryPrecedes o' v w ↔ κ v < κ w) ∧ (κ v = κ w → v = w) := by
  classical
  have key : ∀ C : Set S', ∃ κ : S' → ℝ, ∀ y ∈ (𝓡∂ 2).boundary S',
      connectedComponentIn ((𝓡∂ 2).boundary S') y = C → ¬ IsCompact C → ∀ v ∈ C, ∀ w ∈ C,
        (BoundaryPrecedes o' v w ↔ κ v < κ w) ∧ (κ v = κ w → v = w) := by
    intro C
    by_cases h : ∃ y ∈ (𝓡∂ 2).boundary S', connectedComponentIn ((𝓡∂ 2).boundary S') y = C ∧
      ¬ IsCompact C
    · obtain ⟨y, hy, rfl, hc⟩ := h
      obtain ⟨e, he⟩ := exists_homeomorph_real_precedes_iff o' hy hc
      refine ⟨fun v => if h : v ∈ connectedComponentIn ((𝓡∂ 2).boundary S') y then e ⟨v, h⟩ else 0,
        fun _ _ _ _ v hv w hw => ?_⟩
      simp only [dif_pos hv, dif_pos hw]
      exact ⟨he ⟨v, hv⟩ ⟨w, hw⟩, fun h => congrArg Subtype.val (e.injective h)⟩
    · exact ⟨0, fun y hy hC hc => absurd ⟨y, hy, hC, hc⟩ h⟩
  choose κ hκ using key
  refine ⟨fun v => κ (connectedComponentIn ((𝓡∂ 2).boundary S') v) v, fun y hy hc v hv w hw => ?_⟩
  simp only [← connectedComponentIn_eq hv, ← connectedComponentIn_eq hw]
  exact hκ _ y hy rfl hc v hv w hw

variable {o : Manifold.Orientation (𝓡∂ 2) S} {o' o₁ : Manifold.Orientation (𝓡∂ 2) S'} {f : S → S'}
  {x y u v : S}

/-- An embedding sends each boundary component into a boundary component. -/
theorem mem_connectedComponentIn_map (h : IsMarkedEmbedding o o' ∅ ∅ f) (hx : x ∈ (𝓡∂ 2).boundary S)
    (hu : u ∈ connectedComponentIn ((𝓡∂ 2).boundary S) x) :
    f u ∈ connectedComponentIn ((𝓡∂ 2).boundary S') (f x) := by
  refine (isPreconnected_connectedComponentIn.image f
    h.contMDiff.continuous.continuousOn).subset_connectedComponentIn
    ⟨x, mem_connectedComponentIn hx, rfl⟩ ?_ ⟨u, hu, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  exact h.boundary w (connectedComponentIn_subset _ _ hw)

/-- If `x` and `y` lie on different boundary edges of `S` and the embedding `f` sends `x` before
`y`, then it sends every point of the edge of `x` before every point of the edge of `y`. -/
theorem precedes_of_edges [T2Space S'] (h : IsMarkedEmbedding o o' ∅ ∅ f)
    (hxy : connectedComponentIn ((𝓡∂ 2).boundary S) x ≠ connectedComponentIn ((𝓡∂ 2).boundary S) y)
    (hfxy : BoundaryPrecedes o₁ (f x) (f y)) (hx : x ∈ (𝓡∂ 2).boundary S)
    (hy : y ∈ (𝓡∂ 2).boundary S) (hu : u ∈ connectedComponentIn ((𝓡∂ 2).boundary S) x)
    (hv : v ∈ connectedComponentIn ((𝓡∂ 2).boundary S) y) : BoundaryPrecedes o₁ (f u) (f v) := by
  have hJ : ∀ z, IsPreconnected (f '' connectedComponentIn ((𝓡∂ 2).boundary S) z) := fun z =>
    isPreconnected_connectedComponentIn.image _ h.contMDiff.continuous.continuousOn
  have hJb : ∀ z, f '' connectedComponentIn ((𝓡∂ 2).boundary S) z ⊆ (𝓡∂ 2).boundary S' := by
    rintro z _ ⟨w, hw, rfl⟩
    exact h.boundary w (connectedComponentIn_subset _ _ hw)
  have h1 : BoundaryPrecedes o₁ (f x) (f v) := by
    refine (precedes_of_isPreconnected (hJ y) (hJb y) ?_
      ⟨y, mem_connectedComponentIn hy, rfl⟩ ⟨v, hv, rfl⟩).1 hfxy
    rintro ⟨w, hw, hwx⟩
    rw [h.injective hwx] at hw
    exact hxy (connectedComponentIn_eq hw).symm
  refine (precedes_of_isPreconnected (hJ x) (hJb x) ?_
    ⟨x, mem_connectedComponentIn hx, rfl⟩ ⟨u, hu, rfl⟩).2 h1
  rintro ⟨w, hw, hwv⟩
  rw [h.injective hwv] at hw
  exact hxy ((connectedComponentIn_eq hw).trans (connectedComponentIn_eq hv).symm)

variable [T2Space S'] [SecondCountableTopology S']

/-- The images of two boundary edges of `S` that lie in one boundary edge of `S'` follow each other
in the direction of this edge. -/
theorem precedes_or (h : IsMarkedEmbedding o o' ∅ ∅ f) (hx : x ∈ (𝓡∂ 2).boundary S)
    (hy : y ∈ (𝓡∂ 2).boundary S)
    (hxy : connectedComponentIn ((𝓡∂ 2).boundary S) x ≠ connectedComponentIn ((𝓡∂ 2).boundary S) y)
    (he : connectedComponentIn ((𝓡∂ 2).boundary S') (f x) =
      connectedComponentIn ((𝓡∂ 2).boundary S') (f y))
    (hc : ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S') (f x))) :
    BoundaryPrecedes o₁ (f x) (f y) ∨ BoundaryPrecedes o₁ (f y) (f x) := by
  obtain ⟨κ, hκ⟩ := exists_edgeCoordinate o₁
  have hfx := mem_connectedComponentIn (h.boundary x hx)
  have hfy := he ▸ mem_connectedComponentIn (h.boundary y hy)
  have key := hκ (f x) (h.boundary x hx) hc
  rcases lt_trichotomy (κ (f x)) (κ (f y)) with h1 | h1 | h1
  · exact Or.inl ((key _ hfx _ hfy).1.2 h1)
  · exact absurd (congrArg _ (h.injective ((key _ hfx _ hfy).2 h1))) hxy
  · exact Or.inr ((key _ hfy _ hfx).1.2 h1)

/-- **Heights for the boundary edges.**  If no compact boundary component of `S'` contains the
images of two boundary components of `S`, then one can assign to each boundary edge of `S` an
interval of heights, such that the intervals of the edges that lie in one boundary edge of `S'`
follow each other in the order of these edges. -/
theorem exists_edgeIntervals (o₁ : Manifold.Orientation (𝓡∂ 2) S')
    (h : IsMarkedEmbedding o o' ∅ ∅ f)
    (hcirc : ∀ x ∈ (𝓡∂ 2).boundary S, ∀ y ∈ (𝓡∂ 2).boundary S,
      IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S') (f x)) →
        connectedComponentIn ((𝓡∂ 2).boundary S') (f x) =
          connectedComponentIn ((𝓡∂ 2).boundary S') (f y) →
        connectedComponentIn ((𝓡∂ 2).boundary S) x = connectedComponentIn ((𝓡∂ 2).boundary S) y) :
    ∃ a b : Set S → ℝ, ∀ x ∈ (𝓡∂ 2).boundary S,
      a (connectedComponentIn ((𝓡∂ 2).boundary S) x) <
        b (connectedComponentIn ((𝓡∂ 2).boundary S) x) ∧
      ∀ y ∈ (𝓡∂ 2).boundary S,
        connectedComponentIn ((𝓡∂ 2).boundary S) x ≠ connectedComponentIn ((𝓡∂ 2).boundary S) y →
        BoundaryPrecedes o₁ (f x) (f y) →
          b (connectedComponentIn ((𝓡∂ 2).boundary S) x) <
            a (connectedComponentIn ((𝓡∂ 2).boundary S) y) := by
  obtain ⟨κ, hκ⟩ := exists_edgeCoordinate o₁
  set B := (𝓡∂ 2).boundary S with hB
  set B' := (𝓡∂ 2).boundary S' with hB'
  -- two coordinates on each edge
  have key : ∀ E : Set S, ∃ a b : ℝ, ∀ x ∈ B, connectedComponentIn B x = E → a < b ∧
      (¬ IsCompact (connectedComponentIn B' (f x)) →
        (∃ u ∈ E, κ (f u) = a) ∧ ∃ u ∈ E, κ (f u) = b) := by
    intro E
    by_cases hE : ∃ x ∈ B, connectedComponentIn B x = E ∧
      ¬ IsCompact (connectedComponentIn B' (f x))
    · obtain ⟨x, hx, rfl, hc⟩ := hE
      obtain ⟨w, hwx, hxw⟩ := exists_precedes o hx
      have hxE : x ∈ connectedComponentIn B x := mem_connectedComponentIn hx
      have hwE : w ∈ connectedComponentIn B x := (mem_connectedComponentIn_of_precedes hxw).2
      have hne : κ (f x) ≠ κ (f w) := fun e => hwx (h.injective ((hκ (f x) (h.boundary x hx) hc
        _ (mem_connectedComponentIn_map h hx hxE)
        _ (mem_connectedComponentIn_map h hx hwE)).2 e)).symm
      rcases lt_or_gt_of_ne hne with e | e
      · exact ⟨_, _, fun _ _ _ => ⟨e, fun _ => ⟨⟨x, hxE, rfl⟩, w, hwE, rfl⟩⟩⟩
      · exact ⟨_, _, fun _ _ _ => ⟨e, fun _ => ⟨⟨w, hwE, rfl⟩, x, hxE, rfl⟩⟩⟩
    · exact ⟨0, 1, fun x hx e => ⟨one_pos, fun hc => absurd ⟨x, hx, e, hc⟩ hE⟩⟩
  choose a b hab using key
  refine ⟨a, b, fun x hx => ⟨(hab _ x hx rfl).1, fun y hy hxy hfxy => ?_⟩⟩
  have he : connectedComponentIn B' (f x) = connectedComponentIn B' (f y) :=
    connectedComponentIn_eq (mem_connectedComponentIn_of_precedes hfxy).2
  have hc : ¬ IsCompact (connectedComponentIn B' (f x)) :=
    fun hc => hxy (hcirc x hx y hy hc he)
  obtain ⟨u, hu, hub⟩ := ((hab _ x hx rfl).2 hc).2
  obtain ⟨v, hv, hva⟩ := ((hab _ y hy rfl).2 (he ▸ hc)).1
  rw [← hub, ← hva]
  exact (hκ (f x) (h.boundary x hx) hc _ (mem_connectedComponentIn_map h hx hu) _
    (he ▸ mem_connectedComponentIn_map h hy hv)).1.1 (precedes_of_edges h hxy hfxy hx hy hu hv)

/-- **Existence of height functions.**  An embedding `f : S → S'` of surfaces with boundary has a
height function, if no compact boundary component of `S'` contains the images of two boundary
components of `S`. -/
theorem exists_isHeightFunction [T2Space S] [SecondCountableTopology S]
    (o₁ : Manifold.Orientation (𝓡∂ 2) S') (h : IsMarkedEmbedding o o' ∅ ∅ f)
    (hcirc : ∀ x ∈ (𝓡∂ 2).boundary S, ∀ y ∈ (𝓡∂ 2).boundary S,
      IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S') (f x)) →
        connectedComponentIn ((𝓡∂ 2).boundary S') (f x) =
          connectedComponentIn ((𝓡∂ 2).boundary S') (f y) →
        connectedComponentIn ((𝓡∂ 2).boundary S) x = connectedComponentIn ((𝓡∂ 2).boundary S) y) :
    ∃ φ : S × ℝ → ℝ, IsHeightFunction o₁ f φ := by
  obtain ⟨a, b, hab⟩ := exists_edgeIntervals o₁ h hcirc
  set B := (𝓡∂ 2).boundary S with hB
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  -- the lower end and the length of the interval, extended to the surface
  obtain ⟨g, hg⟩ : ∃ g : C^∞⟮𝓡∂ 2, S; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯, ∀ x,
      g x ∈ {p : ℝ × ℝ | 0 < p.2 ∧ (x ∈ B → p = (a (connectedComponentIn B x),
        b (connectedComponentIn B x) - a (connectedComponentIn B x)))} := by
    refine exists_contMDiffMap_forall_mem_convex_of_local_const (𝓡∂ 2) (fun x => ?_) fun x => ?_
    · by_cases hx : x ∈ B
      · have e : {p : ℝ × ℝ | 0 < p.2 ∧ (x ∈ B → p = (a (connectedComponentIn B x),
            b (connectedComponentIn B x) - a (connectedComponentIn B x)))} =
            {(a (connectedComponentIn B x),
              b (connectedComponentIn B x) - a (connectedComponentIn B x))} := by
          ext p
          refine ⟨fun h => h.2 hx, fun h => ?_⟩
          rw [mem_singleton_iff] at h
          exact ⟨h ▸ sub_pos.2 (hab x hx).1, fun _ => h⟩
        rw [e]
        exact convex_singleton _
      · have e : {p : ℝ × ℝ | 0 < p.2 ∧ (x ∈ B → p = (a (connectedComponentIn B x),
            b (connectedComponentIn B x) - a (connectedComponentIn B x)))} = univ ×ˢ Ioi 0 := by
          ext p
          simp [hx]
        rw [e]
        exact convex_univ.prod (convex_Ioi 0)
    · by_cases hx : x ∈ B
      · refine ⟨(a (connectedComponentIn B x), b (connectedComponentIn B x) -
          a (connectedComponentIn B x)), ?_⟩
        filter_upwards [mem_nhdsWithin_iff_eventually.1
          (Manifold.connectedComponentIn_boundary_mem_nhdsWithin (I := 𝓡∂ 2)
            (mem_connectedComponentIn hx))] with y hy
        refine ⟨sub_pos.2 (hab x hx).1, fun hyB => ?_⟩
        rw [connectedComponentIn_eq (hy hyB)]
      · refine ⟨(0, 1), ?_⟩
        filter_upwards [(Surface.isClosed_boundary (K := S)).isOpen_compl.mem_nhds hx] with y hy
        exact ⟨one_pos, fun h => absurd h hy⟩
  have hg1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun x => (g x).1 :=
    (contDiff_fst.contMDiff (E := ℝ × ℝ)).comp g.contMDiff
  have hg2 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun x => (g x).2 :=
    (contDiff_snd.contMDiff (E := ℝ × ℝ)).comp g.contMDiff
  have hπ := Real.pi_pos
  have hd : ∀ x t, HasDerivAt (fun s => (g x).1 + (g x).2 * (Real.arctan s / Real.pi + 1 / 2))
      ((g x).2 * (1 / (1 + t ^ 2) / Real.pi)) t := fun x t =>
    ((((Real.hasDerivAt_arctan t).div_const _).add_const _).const_mul _).const_add _
  refine ⟨fun p => (g p.1).1 + (g p.1).2 * (Real.arctan p.2 / Real.pi + 1 / 2), ?_,
    fun x t => ?_, fun x hx y hy => ⟨fun hxy t => ?_, fun hxy =>
      ⟨fun he => precedes_or h hx hy hxy he fun hc => hxy (hcirc x hx y hy hc he),
        fun hfxy s t => ?_⟩⟩⟩
  · refine (hg1.comp contMDiff_fst).add ((hg2.comp contMDiff_fst).mul ?_)
    have h1 : ContDiff ℝ ∞ fun s : ℝ => Real.arctan s / Real.pi + 1 / 2 :=
      (Real.contDiff_arctan.div_const _).add contDiff_const
    exact h1.contMDiff.comp contMDiff_snd
  · rw [(hd x t).deriv]
    have := (hg x).1
    positivity
  · have e : connectedComponentIn B x = connectedComponentIn B y := hxy
    simp only [(hg x).2 hx, (hg y).2 hy, e]
  · have h1 := (hab x hx).2 y hy hxy hfxy
    simp only [(hg x).2 hx, (hg y).2 hy]
    have h2 : Real.arctan s / Real.pi + 1 / 2 < 1 := by
      have := Real.arctan_lt_pi_div_two s
      have h3 : Real.arctan s / Real.pi < 1 / 2 := by rw [div_lt_iff₀ hπ]; linarith
      linarith
    have h3 : 0 < Real.arctan t / Real.pi + 1 / 2 := by
      have := Real.neg_pi_div_two_lt_arctan t
      have h3 : -(1 / 2) < Real.arctan t / Real.pi := by rw [lt_div_iff₀ hπ]; linarith
      linarith
    nlinarith [mul_pos (sub_pos.2 (hab x hx).1) (sub_pos.2 h2),
      mul_pos (sub_pos.2 (hab y hy).1) h3]

end Published5
