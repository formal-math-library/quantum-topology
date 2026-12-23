/-
Local extension and local inverse of a map of the plane that is smooth on the closed lower
half-plane.
-/
import Canon.Lemmas.Analysis.InverseWithin
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Maps smooth up to a line: local extensions and local inverses

The plane is `ℝ × ℝ` with coordinates `(s, t)`.  A map that is smooth on the part `t ≤ 0` of an
open set agrees there, near any given point, with a map that is smooth on a whole neighbourhood
of the point (`Manifold.Seam.exists_contDiffOn_extension`, a local form of Seeley's theorem).
If its derivative at the point is invertible, it therefore has near the point a left inverse
which is smooth on an open set (`Manifold.Seam.exists_contDiffOn_leftInverse`): the inverse of
the extension.
-/

open scoped ContDiff Topology
open Set

namespace Manifold.Seam

/-- The closed lower half-plane has unique derivatives. -/
theorem uniqueDiffOn_setOf_snd_nonpos : UniqueDiffOn ℝ {p : ℝ × ℝ | p.2 ≤ 0} := by
  have h : {p : ℝ × ℝ | p.2 ≤ 0} = univ ×ˢ Iic (0 : ℝ) := by
    ext p
    simp
  rw [h]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Iic 0)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Seeley's theorem, locally.**  A map that is smooth on the part `t ≤ 0` of an open set `D`
of the plane agrees there, near any point of that part, with a map that is smooth on an open
neighbourhood of the point. -/
theorem exists_contDiffOn_extension {φ : ℝ × ℝ → F} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hφ : ContDiffOn ℝ ∞ φ (D ∩ {p | p.2 ≤ 0})) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ D) (h0 : p₀.2 ≤ 0) :
    ∃ (φ' : ℝ × ℝ → F) (O : Set (ℝ × ℝ)), IsOpen O ∧ p₀ ∈ O ∧ O ⊆ D ∧ ContDiffOn ℝ ∞ φ' O ∧
      ∀ p ∈ O, p.2 ≤ 0 → φ' p = φ p := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hD p₀ hp₀
  set δ : ℝ := r / 2 with hδ
  have hδ0 : 0 < δ := half_pos hr
  have hbox : ∀ p : ℝ × ℝ, |p.1 - p₀.1| ≤ δ → |p.2 - p₀.2| ≤ δ → p ∈ D := fun p h1 h2 => by
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (by linarith) (by linarith)
  set b : ℝ := min (p₀.2 + δ) 0 with hb
  have hab : p₀.2 - δ < b := lt_min (by linarith) (by linarith)
  have hf : ContDiffOn ℝ ∞ φ (Icc (p₀.1 - δ) (p₀.1 + δ) ×ˢ Icc (p₀.2 - δ) b) := by
    refine hφ.mono fun p hp => ⟨hbox p ?_ ?_, hp.2.2.trans (min_le_right _ _)⟩
    · rw [abs_le]
      constructor <;> linarith [hp.1.1, hp.1.2]
    · rw [abs_le]
      constructor <;> linarith [hp.2.1, hp.2.2, min_le_left (p₀.2 + δ) 0]
  obtain ⟨g, hg, hgφ⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
    (convex_Icc (p₀.1 - δ) (p₀.1 + δ))
    (by rw [interior_Icc]; exact ⟨p₀.1, by constructor <;> linarith⟩) isClosed_Icc hab hf
  refine ⟨g, Ioo (p₀.1 - δ) (p₀.1 + δ) ×ˢ Ioo (p₀.2 - δ) (p₀.2 + δ), isOpen_Ioo.prod isOpen_Ioo,
    ⟨by constructor <;> linarith, by constructor <;> linarith⟩, fun p hp => hbox p ?_ ?_,
    hg.mono fun p hp => ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩, fun p hp hp0 => ?_⟩
  · rw [abs_le]
    constructor <;> linarith [hp.1.1, hp.1.2]
  · rw [abs_le]
    constructor <;> linarith [hp.2.1, hp.2.2]
  · exact hgφ p.1 (Ioo_subset_Icc_self hp.1) p.2 ⟨hp.2.1.le, le_min hp.2.2.le hp0⟩

/-- **A smooth local inverse of a map smooth up to a line.**  Let `φ` be smooth on the part
`t ≤ 0` of an open set `D` of the plane, with bijective derivative within that part at a point
`p₀` of it.  Then there are open sets `O` around `p₀` and `N` in the target, and a map `σ` that is
smooth on `N`, such that `φ` maps the part `t ≤ 0` of `O` into `N` and `σ` is a left inverse of
`φ` there. -/
theorem exists_contDiffOn_leftInverse {φ : ℝ × ℝ → F} {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hφ : ContDiffOn ℝ ∞ φ (D ∩ {p | p.2 ≤ 0})) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ D) (h0 : p₀.2 ≤ 0)
    (hbij : Function.Bijective (fderivWithin ℝ φ (D ∩ {p | p.2 ≤ 0}) p₀)) :
    ∃ (O : Set (ℝ × ℝ)) (N : Set F) (σ : F → ℝ × ℝ), IsOpen O ∧ p₀ ∈ O ∧ O ⊆ D ∧ IsOpen N ∧
      ContDiffOn ℝ ∞ σ N ∧ ∀ p ∈ O, p.2 ≤ 0 → φ p ∈ N ∧ σ (φ p) = p := by
  obtain ⟨φ', O₁, hO₁, hp₀O₁, hO₁D, hφ', hφ'φ⟩ := exists_contDiffOn_extension hD hφ hp₀ h0
  have hφ'at : ∀ p ∈ O₁, ContDiffAt ℝ ∞ φ' p := fun p hp => (hφ' p hp).contDiffAt (hO₁.mem_nhds hp)
  have hd : ∀ p ∈ O₁, HasFDerivAt φ' (fderiv ℝ φ' p) p := fun p hp =>
    ((hφ'at p hp).differentiableAt (by simp)).hasFDerivAt
  -- the derivative of the extension at `p₀`
  have hderiv : fderiv ℝ φ' p₀ = fderivWithin ℝ φ (D ∩ {p | p.2 ≤ 0}) p₀ := by
    have hud : UniqueDiffWithinAt ℝ (D ∩ {p : ℝ × ℝ | p.2 ≤ 0}) p₀ := by
      rw [inter_comm]
      exact (uniqueDiffOn_setOf_snd_nonpos.inter hD) p₀ ⟨h0, hp₀⟩
    rw [← ((hφ'at p₀ hp₀O₁).differentiableAt (by simp)).fderivWithin hud]
    refine Filter.EventuallyEq.fderivWithin_eq ?_ (hφ'φ p₀ hp₀O₁ h0)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO₁.mem_nhds hp₀O₁), self_mem_nhdsWithin]
      with p hp hp'
    exact hφ'φ p hp hp'.2
  have hfin : FiniteDimensional ℝ F := by
    have e : (ℝ × ℝ) ≃ₗ[ℝ] F := LinearEquiv.ofBijective
      (fderivWithin ℝ φ (D ∩ {p | p.2 ≤ 0}) p₀ : ℝ × ℝ →ₗ[ℝ] F) hbij
    exact e.finiteDimensional
  set A : (ℝ × ℝ) ≃L[ℝ] F := (LinearEquiv.ofBijective
    (fderivWithin ℝ φ (D ∩ {p | p.2 ≤ 0}) p₀ : ℝ × ℝ →ₗ[ℝ] F) hbij).toContinuousLinearEquiv
    with hA
  have hA' : HasFDerivAt φ' (A : ℝ × ℝ →L[ℝ] F) p₀ := by
    have h := hd p₀ hp₀O₁
    rw [hderiv] at h
    have hAeq : (A : ℝ × ℝ →L[ℝ] F) = fderivWithin ℝ φ (D ∩ {p | p.2 ≤ 0}) p₀ :=
      ContinuousLinearMap.ext fun v => rfl
    rw [hAeq]
    exact h
  -- the inverse function theorem
  set Ξ := (hφ'at p₀ hp₀O₁).toOpenPartialHomeomorph φ' hA' (by simp) with hΞ
  have hΞcoe : ⇑Ξ = φ' := (hφ'at p₀ hp₀O₁).toOpenPartialHomeomorph_coe hA' (by simp)
  have hp₀Ξ : p₀ ∈ Ξ.source := (hφ'at p₀ hp₀O₁).mem_toOpenPartialHomeomorph_source hA' (by simp)
  -- the derivative stays invertible near `p₀`
  obtain ⟨W, hWo, hp₀W, hW⟩ : ∃ W, IsOpen W ∧ p₀ ∈ W ∧ ∀ p ∈ W ∩ O₁,
      fderiv ℝ φ' p ∈ Set.range ((↑) : ((ℝ × ℝ) ≃L[ℝ] F) → (ℝ × ℝ) →L[ℝ] F) := by
    have hcont : ContinuousOn (fderiv ℝ φ') O₁ := hφ'.continuousOn_fderiv_of_isOpen hO₁ (by simp)
    have h1 := (hcont p₀ hp₀O₁).preimage_mem_nhdsWithin
      ((ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := ℝ × ℝ) (F := F)).mem_nhds
        ⟨A, hA'.fderiv.symm⟩)
    obtain ⟨W, hWo, hp₀W, hWs⟩ := mem_nhdsWithin.1 h1
    exact ⟨W, hWo, hp₀W, fun p hp => hWs hp⟩
  set O : Set (ℝ × ℝ) := Ξ.source ∩ O₁ ∩ W with hOdef
  have hOo : IsOpen O := (Ξ.open_source.inter hO₁).inter hWo
  have hOΞ : O ⊆ Ξ.source := fun p hp => hp.1.1
  have hNo : IsOpen (φ' '' O) := by
    rw [← hΞcoe]
    exact Ξ.isOpen_image_of_subset_source hOo hOΞ
  have hleft : ∀ p ∈ O, Ξ.symm (φ' p) = p := fun p hp => by
    rw [← hΞcoe]
    exact Ξ.left_inv (hOΞ hp)
  refine ⟨O, φ' '' O, Ξ.symm, hOo, ⟨⟨hp₀Ξ, hp₀O₁⟩, hp₀W⟩, fun p hp => hO₁D hp.1.2, hNo, ?_,
    fun p hp hp0 => ?_⟩
  · refine ContDiffOn.of_leftInverse (f := φ') (s := O) (hφ'.mono fun p hp => hp.1.2)
      hOo.uniqueDiffOn ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨B, hB⟩ := hW p ⟨hp.2, hp.1.2⟩
      exact ⟨B, by rw [hB]; exact (hd p hp.1.2).hasFDerivWithinAt⟩
    · refine Ξ.continuousOn_symm.mono ?_
      rintro _ ⟨p, hp, rfl⟩
      rw [← hΞcoe]
      exact Ξ.map_source (hOΞ hp)
    · rintro _ ⟨p, hp, rfl⟩
      rw [hleft p hp]
      exact hp
    · rintro _ ⟨p, hp, rfl⟩
      rw [hleft p hp]
  · rw [← hφ'φ p hp.1.2 hp0]
    exact ⟨mem_image_of_mem _ hp, hleft p hp⟩

end Manifold.Seam
