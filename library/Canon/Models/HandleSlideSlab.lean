import Canon.Models.CollarRotation
import Canon.Skein.Module.Basic

noncomputable section

open Set unitInterval
open scoped Manifold ContDiff

namespace HandleSlideSlab

/-- `0 < 1` in `ℝ`, for the charts of `[0,1]`. -/
instance fact_zero_lt_one : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The slab `ℂ × [0,1]`. -/
abbrev Slab : Type := ℂ × Icc (0 : ℝ) 1

/-- The collar `Φ(θ, s, u) = ((1 + s) θ, u/2)` over the annulus `1 ≤ |z| ≤ 2` of the bottom face
`ℂ × {0}`. -/
def collar : C(Circle × I × I, Slab) :=
  ⟨fun p => ((1 + (p.2.1 : ℝ)) • (p.1 : ℂ),
      ⟨(p.2.2 : ℝ) / 2, by linarith [p.2.2.2.1], by linarith [p.2.2.2.2]⟩),
    by fun_prop⟩

/-- The circle `γ(θ) = (3/2) θ` in the bottom face `ℂ × {0}`, the core `s = ½` of the collar's
bottom annulus. -/
def curve : C(Circle, Slab) :=
  ⟨fun θ => ((3 / 2 : ℝ) • (θ : ℂ), ⟨0, le_rfl, zero_le_one⟩), by fun_prop⟩

/-- The circle `θ ↦ (θ, ½)` at mid height, off the boundary of the slab. -/
def innerCurve : C(Circle, Slab) :=
  ⟨fun θ => ((θ : ℂ), ⟨1 / 2, by norm_num, by norm_num⟩), by fun_prop⟩

/-- The framed knot `(θ, s, v) ↦ ((2s + ½) θ, ½ + (v - ½)/4)`, one component; its framing annulus
`s ∈ [¼, ¾]`, `v = ½` is the top `((1 + s) θ, ½)` of the collar. -/
def knot : FramedLink Slab where
  ι := Unit
  toFun _ := ⟨fun p => ((2 * (p.2.1 : ℝ) + 1 / 2) • (p.1 : ℂ),
      ⟨1 / 2 + ((p.2.2 : ℝ) - 1 / 2) / 4, by linarith [p.2.2.2.1], by linarith [p.2.2.2.2]⟩),
    by fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, θ, s, v⟩ ⟨⟨⟩, θ', s', v'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hr, rfl⟩ :=
      CollarRotation.smul_circle_inj (by linarith [s.2.1]) (by linarith [s'.2.1]) h1
    have h2' := congrArg Subtype.val h2
    have hs : s = s' := Subtype.ext (by linarith)
    have hv : v = v' := Subtype.ext (by simp only at h2'; linarith)
    subst hs hv
    rfl

/-- The bottom face `ℂ × {0}` and the top face `ℂ × {1}` of the slab are its boundary, the levels
strictly between `0` and `1` are not. -/
theorem mem_boundary_slab_iff (z : ℂ) (t : Icc (0 : ℝ) 1) :
    (z, t) ∈ (𝓘(ℝ, ℂ).prod (𝓡∂ 1)).boundary Slab ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  rw [boundary_product]
  change z ∈ univ ∧ t ∈ ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) ↔ _
  simp only [mem_univ, true_and, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (h | h)
    · left
      rw [h]
      rfl
    · right
      rw [h]
      rfl
  · rintro (h | h)
    · left
      exact Subtype.ext h
    · right
      exact Subtype.ext h

section Generation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓜 ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)]
  (o : ManifoldOrientation 𝓜 M) (R : Type*) [CommRing R] (A : Rˣ)

/-- The classes of all framed links generate the Kauffman bracket skein module. -/
theorem span_classes_univ :
    Submodule.span R ((fun L : FramedLink M =>
      (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L : FramedLinkClass M) (1 : R)) :
        Kauffman.skeinModule M o R A)) '' univ) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simpa only [Submodule.Quotient.mk_add] using Submodule.add_mem _ hf hg
    | single c r =>
      obtain ⟨L, rfl⟩ := Quot.exists_rep c
      have h : Finsupp.single (Quot.mk _ L : FramedLinkClass M) r =
          r • Finsupp.single (Quot.mk _ L : FramedLinkClass M) (1 : R) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h, Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨L, mem_univ _, rfl⟩)

end Generation

end HandleSlideSlab
