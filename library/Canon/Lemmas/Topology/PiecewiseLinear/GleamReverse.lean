/-
Line fields for the opposite orientation.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Lemmas.Topology.PiecewiseLinear.DiscKind
import Canon.Lemmas.Topology.PiecewiseLinear.SignedVolumeLaws
import Canon.Topology.PiecewiseLinear.Shadow.Gleam

/-!
# Line fields for the opposite orientation

Turning over the last coordinate of a chart makes a positive cube positive for the opposite
orientation and conjugates the normal coordinate, so a line field is one for that orientation
with all indices negated.

* `Geometry.SimplicialComplex.RegionLineField.reversed`: the line field.
* `Geometry.SimplicialComplex.RegionLineField.gleam_reversed`: its gleam is the negative.
-/

noncomputable section

namespace Geometry.SimplicialComplex

open Set Topology Filter Orientation
open scoped ComplexConjugate

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4}

/-- The last coordinate negated. -/
def negLastCoord : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  let p : Fin 4 → (Fin 4 → ℝ) →ₗ[ℝ] ℝ := fun l => LinearMap.proj l
  LinearMap.pi ![p 0, p 1, p 2, -p 3]

theorem negLastCoord_apply (q : Fin 4 → ℝ) : negLastCoord q = ![q 0, q 1, q 2, -q 3] := by
  ext l; fin_cases l <;> simp [negLastCoord]

theorem negLastCoord_negLastCoord (q : Fin 4 → ℝ) : negLastCoord (negLastCoord q) = q := by
  ext l; fin_cases l <;> simp [negLastCoord_apply]

theorem negLastCoord_mem {q : Fin 4 → ℝ} (hq : q ∈ Icc (-1 : Fin 4 → ℝ) 1) :
    negLastCoord q ∈ Icc (-1 : Fin 4 → ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hq
  have := h0 3
  have := h1 3
  simp only [Pi.neg_apply, Pi.one_apply] at *
  rw [negLastCoord_apply]
  constructor <;> intro l <;> fin_cases l <;> simp
  all_goals first | exact h0 _ | exact h1 _ | linarith

theorem normalCoord_negLastCoord (q : Fin 4 → ℝ) : normalCoord (negLastCoord q) = conj (normalCoord q) := by
  simp [normalCoord, negLastCoord_apply, Complex.ext_iff]

theorem standardVolume_negLastCoord (p : Fin 5 → Fin 4 → ℝ) :
    standardVolume (fun i => negLastCoord (p i)) = -standardVolume p := by
  have h : (Matrix.of fun i => (Fin.cons 1 (negLastCoord (p i)) : Fin 5 → ℝ)) =
      (Matrix.of fun i => (Fin.cons 1 (p i) : Fin 5 → ℝ)) *
        Matrix.diagonal ![1, 1, 1, 1, -1] := by
    ext i j
    rw [Matrix.mul_diagonal]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simp only [Matrix.of_apply, Fin.cons_succ]
      fin_cases k <;> simp [negLastCoord_apply]
  rw [standardVolume, standardVolume, h, Matrix.det_mul, Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]

/-- A cube after turning over the last coordinate is positive for the opposite orientation. -/
theorem Orientation.IsPositiveCube.negLastCoord {g : (Fin 4 → ℝ) → E} (h : ω.IsPositiveCube g) :
    ω.reverse.IsPositiveCube (g ∘ SimplicialComplex.negLastCoord) := by
  obtain ⟨hg, ⟨S, hS, hsub⟩, hpos⟩ := h
  refine ⟨hg.comp (isPLEmbeddingOn_affine (isCompactPolyhedron_Icc (-1 : Fin 4 → ℝ) 1)
    SimplicialComplex.negLastCoord.toAffineMap fun a _ b _ e => ?_) fun q hq => negLastCoord_mem hq,
    ⟨S, hS, ?_⟩, fun p c hp haff hc => ?_⟩
  · simpa [negLastCoord_negLastCoord] using congrArg SimplicialComplex.negLastCoord e
  · rintro _ ⟨q, hq, rfl⟩
    exact hsub ⟨_, negLastCoord_mem hq, rfl⟩
  · have h := hpos (fun i => SimplicialComplex.negLastCoord (p i)) (-c) (fun i => negLastCoord_mem (hp i))
      (fun w hw => by simpa [map_sum] using haff w hw)
      ((hasSignedVolume_reverse (ω := ω)).1 hc)
    rw [standardVolume_negLastCoord, neg_mul_neg] at h
    exact h

theorem isAdaptedChart_negLastCoord {k : ℕ} {W X : Set E} {C : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → E} {x : Fin k → ℝ} {g : (Fin 4 → ℝ) → E} {N : Set (Fin k → ℝ)}
    (h : IsAdaptedChart W X C f x g N) : IsAdaptedChart W X C f x (g ∘ negLastCoord) N := by
  obtain ⟨hg, hgW, hn, h0, hNC, hN, hinj, hpl, hX⟩ := h
  have himg : (g ∘ negLastCoord) '' Icc (-1) 1 = g '' Icc (-1) 1 := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, negLastCoord_mem hq, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, negLastCoord_mem hq, congrArg g (negLastCoord_negLastCoord q)⟩
  refine ⟨hg.comp (isPLEmbeddingOn_affine (isCompactPolyhedron_Icc (-1 : Fin 4 → ℝ) 1)
    negLastCoord.toAffineMap fun a _ b _ e => ?_) fun q hq => negLastCoord_mem hq,
    himg ▸ hgW, himg ▸ hn, by simp [h0], hNC, hN, hinj, fun y hy => ?_, fun q hq hqX => ?_⟩
  · simpa [negLastCoord_negLastCoord] using congrArg negLastCoord e
  · obtain ⟨q, hq, hq0, hgq⟩ := hpl y hy
    exact ⟨negLastCoord q, negLastCoord_mem hq, by simp [normalCoord_negLastCoord, hq0],
      by simp [negLastCoord_negLastCoord, hgq]⟩
  · simpa [negLastCoord_apply] using hX _ (negLastCoord_mem hq) hqX

/-- An index for an orientation gives the negative index for the opposite one. -/
theorem hasIndexAt_reverse {k : ℕ} {X : Set E} {C B : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → E} {P : (Fin k → ℝ) → ℝ → Sym2 E} {S : Finset (Fin k → ℝ)}
    {x : Fin k → ℝ} {c : ℝ} (h : HasIndexAt ω X C B f P S x c) :
    HasIndexAt ω.reverse X C B f P S x (-c) := by
  obtain ⟨g, N, r, hg, hpos, hr, hN, hdisc, hev⟩ := h
  have he : ∀ u v : ℝ, negLastCoord ![u, v, 0, 0] = ![u, v, 0, 0] := fun u v => by
    simp [negLastCoord_apply]
  refine ⟨g ∘ negLastCoord, N, r, isAdaptedChart_negLastCoord hg, hpos.negLastCoord, hr, hN,
    fun q hq => by simpa [he] using hdisc q hq, fun r' hr' => ?_⟩
  filter_upwards [hev r' hr'] with s hs
  obtain ⟨y, a, b, θ, ha, hb, hθ, hθc, hloop⟩ := hs
  have hc : Continuous negLastCoord := negLastCoord.continuous_of_finiteDimensional
  refine ⟨y, negLastCoord ∘ a, negLastCoord ∘ b, fun t => -θ t, hc.comp_continuousOn ha,
    hc.comp_continuousOn hb, hθ.neg, by linarith, fun t ht => ?_⟩
  obtain ⟨hy, hf, hat, hbt, hP, hne, hexp⟩ := hloop t ht
  refine ⟨hy, by simpa [he] using hf, negLastCoord_mem hat, negLastCoord_mem hbt,
    by simpa [negLastCoord_negLastCoord] using hP, ?_, ?_⟩
  · simpa [normalCoord_negLastCoord, ← map_mul] using hne
  · simp only [Function.comp_apply, normalCoord_negLastCoord, ← map_mul]
    conv_lhs => rw [hexp]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, RCLike.norm_conj]
    congr 2
    push_cast
    ring

variable {X D : Set E}

/-- The same line field for the opposite orientation. -/
def RegionLineField.reversed (L : RegionLineField ω X D) : RegionLineField ω.reverse X D where
  ambientDim := L.ambientDim
  surface := L.surface
  map := L.map
  singular := L.singular
  pair := L.pair
  index y := -L.index y
  surface_manifold := L.surface_manifold
  map_isPL := L.map_isPL
  map_immersive := L.map_immersive
  map_interior := L.map_interior
  map_boundary := L.map_boundary
  singular_interior := L.singular_interior
  isPushOffAt := L.isPushOffAt
  hasIndexAt y hy := hasIndexAt_reverse (L.hasIndexAt y hy)

/-- Reversing the orientation negates the gleam and keeps the Möbius circles. -/
theorem RegionLineField.gleam_reversed (L : RegionLineField ω X D) :
    L.reversed.gleam = -L.gleam ∧ L.reversed.mobiusCount = L.mobiusCount :=
  ⟨Finset.sum_neg_distrib L.index, rfl⟩

end Geometry.SimplicialComplex
