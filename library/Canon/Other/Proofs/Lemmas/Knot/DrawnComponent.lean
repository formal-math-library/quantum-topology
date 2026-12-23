import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Examples
import Mathlib.Topology.Connected.PathConnected

/-!
# Points drawn with one colour

The points that a sliced diagram draws with a colour are the union of the images of its pieces of
that colour, which are continuous; the union is connected when each piece meets one of those
after it.

## Main results

* `Canon.SlicedTangle.coloured_eq_iUnion`
* `Canon.SlicedTangle.isConnected_chain`
-/

noncomputable section

open Set Real

namespace Canon.SlicedTangle

open RibbonGraphExamples

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  {s t : List (TangleEnd κ)}

/-- The points of the curves of a list, each run over the unit interval. -/
def pathsImage (l : List (ℝ → EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ f ∈ l, p ∈ f '' Icc 0 1}

/-- If `l` lists the pieces of colour `c`, their images are the points drawn with that colour. -/
theorem coloured_eq_iUnion (d : SlicedTangle κ Coupon s t) (c : κ)
    (l : List (ℝ → EuclideanSpace ℝ (Fin 3))) (h : ∀ γ ∈ d.pieces, γ.1 = c → γ.2 ∈ l)
    (h' : ∀ f ∈ l, (c, f) ∈ d.pieces) :
    {p | ∃ v, (c, p, v) ∈ d.drawnStrands} = pathsImage l := by
  ext p
  constructor
  · rintro ⟨v, γ, hγ, u, hu, e⟩
    obtain ⟨e₁, e₂, -⟩ := by simpa [Prod.ext_iff] using e
    exact ⟨γ.2, h γ hγ e₁.symm, u, hu, e₂.symm⟩
  · rintro ⟨f, hf, u, hu, rfl⟩
    exact ⟨_, _, h' f hf, u, hu, rfl⟩

/-- One continuous curve has a connected image. -/
theorem isConnected_chain_singleton {f : ℝ → EuclideanSpace ℝ (Fin 3)} (hf : Continuous f) :
    IsConnected (pathsImage [f]) := by
  have e : pathsImage [f] = f '' Icc 0 1 := by simp [pathsImage, Set.image]
  rw [e]
  exact (isConnected_Icc zero_le_one).image f hf.continuousOn

/-- A continuous curve meeting a connected union of curves keeps it connected. -/
theorem isConnected_chain {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {l : List (ℝ → EuclideanSpace ℝ (Fin 3))} (hf : Continuous f) (hl : IsConnected (pathsImage l))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h : f u ∈ pathsImage l) :
    IsConnected (pathsImage (f :: l)) := by
  have e : pathsImage (f :: l) = f '' Icc 0 1 ∪ pathsImage l := by
    ext p
    simp [pathsImage]
  rw [e]
  exact IsConnected.union ⟨f u, mem_image_of_mem f hu, h⟩
    ((isConnected_Icc zero_le_one).image f hf.continuousOn) hl

theorem continuous_cupCurve (k a : ℝ) : Continuous (cupCurve k a) :=
  (contDiff_vec (contDiff_const.add contDiff_swell) contDiff_const
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).sin.div_const _))).continuous

theorem continuous_capCurve (k a : ℝ) : Continuous (capCurve k a) :=
  (contDiff_vec (contDiff_const.add contDiff_swell) contDiff_const
    (contDiff_const.add ((contDiff_const.mul contDiff_id).sin.div_const _))).continuous

theorem continuous_risingCurve (k a b : ℝ) {y : ℝ → ℝ} (hy : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) y) :
    Continuous (risingCurve k a b y) :=
  (contDiff_vec (contDiff_const.add (contDiff_const.mul contDiff_swell)) hy
    (contDiff_const.add contDiff_id)).continuous

theorem swell_zero : swell 0 = 0 := by simp [swell]

theorem swell_one : swell 1 = 1 := by norm_num [swell]

theorem overDepth_zero : overDepth 0 = 0 := by simp [overDepth, swell]

theorem overDepth_one : overDepth 1 = 0 := by
  simp [overDepth, swell, show π * 2 = 2 * π by ring]

/-- A minimum and the maximum over it draw one closed curve. -/
theorem isConnected_pair (k a : ℝ) :
    IsConnected (pathsImage [fun u => cupCurve k a (1 - u), capCurve (k + 1) a]) := by
  refine isConnected_chain ((continuous_cupCurve k a).comp (continuous_const.sub continuous_id))
    (isConnected_chain_singleton (continuous_capCurve _ _)) (left_mem_Icc.2 zero_le_one)
    ⟨_, List.mem_cons_self, 1, right_mem_Icc.2 zero_le_one, ?_⟩
  simp [cupCurve, capCurve, swell_one]

end Canon.SlicedTangle

end
