/-
General position of the cores of a collared tangle over a triangle: the cores lie over a diagram
after an isotopy.
-/
import Canon.Lemmas.QuantumTrace.Unique.CoreRegular
import Canon.Lemmas.QuantumTrace.Unique.CoreModel
import Canon.Lemmas.QuantumTrace.Unique.CoreReading
import Canon.Lemmas.QuantumTrace.Unique.CoreMove
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# General position of a collared tangle over one face

A collared parametrisation of a tangle of a smooth surface with one triangular face is
isotopic, for every state, to a parametrisation whose cores lie over a diagram of the face:
`Skein.exists_isCoreDiagram`.

The face has global plane coordinates (`Surface.IdealTriangulation.IsSmooth.exists_isPlaneChart`),
in which the cores are a collared system of curves of `ℝ² × ℝ` (`Skein.exists_isCollaredCores`).
A small generic cut-off shear puts the shadows of these curves in general position
(`Skein.IsCollaredCores.exists_shear`); the shears are the plane form of an interior diffeotopy
of the thickened surface (`Skein.IsPlaneCoordinates.exists_isInteriorDiffeotopy_coreShear`),
which does not move the first parts of the collars.  Its end carries the parametrisation to a
collared parametrisation of an isotopic tangle (`Skein.IsCollared.exists_isotopicB_comp`), and
the sheared shadows are the shadows of the new cores, which therefore lie over a diagram
(`Skein.exists_isCoreDiagram_of_plane`).
-/

open scoped Manifold ContDiff
open Set Surface

universe u v t

noncomputable section

namespace Skein

open KRel

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : Surface.IdealTriangulation S F E} {n m : ℕ}

/-- The cut-off shear keeps the points over the plane triangle over the plane triangle: a point
which moves has barycentric coordinates larger than `d / 4`, and these change by less than
`d / 4`. -/
theorem planeToTriangle_shearedShadow_mem {χ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {w : EuclideanSpace ℝ (Fin 2)} {d B : ℝ} (hχ01 : ∀ p, χ p ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ p, (∃ i, planeToTriangle p i ≤ d / 4) → χ p = 0)
    (hwd : B * (|w 0| + |w 1|) < d / 4) {q : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hq : q.1 ∈ planeToTriangle ⁻¹' idealTriangle) (hz : |q.2| ≤ B)
    (hKD : openPlaneTriangle ⊆ planeToTriangle ⁻¹' idealTriangle) :
    shearedShadow χ w q ∈ planeToTriangle ⁻¹' idealTriangle := by
  by_cases hχq : χ q.1 = 0
  · rw [shearedShadow_of_eq_zero hχq]
    exact hq
  · refine hKD fun i => ?_
    have h1 : d / 4 < planeToTriangle q.1 i := by
      by_contra hi
      exact hχq (hχ0 _ ⟨i, not_lt.1 hi⟩)
    have h2 : |q.2 * χ q.1| * (|w 0| + |w 1|) ≤ B * (|w 0| + |w 1|) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [abs_mul, abs_of_nonneg (hχ01 _).1]
      calc |q.2| * χ q.1 ≤ B * 1 :=
            mul_le_mul hz (hχ01 _).2 (hχ01 _).1 ((abs_nonneg _).trans hz)
        _ = B := mul_one B
    have h3 := abs_planeToTriangle_add_smul_sub_le q.1 w h2 i
    have h4 := (abs_le.1 h3).1
    show 0 < planeToTriangle (q.1 + (q.2 * χ q.1) • w) i
    linarith

/-- **General position.**  A collared parametrisation of a tangle is isotopic, for every state,
to a parametrisation whose cores lie over a diagram: the shadows of the cores are regular
curves of the faces with finitely many transverse double points and no triple point, and the
rectangles are still vertical of constant height over collar lines near their ends. -/
theorem exists_isCoreDiagram [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {f : Fin m → F}
    (hca : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (hcol : IsCollared lam f a) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ)
      (hca' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c' a') (g : Fin n → F)
      (y : Fin n → ℝ → Fin 3 → ℝ) (x : Fin m → ℝ → Fin 3 → ℝ),
      IsTangleDiagram lam g y f x ∧ IsCoreDiagram lam g y f x c' a' ∧
        ∀ σ : Fin m → Bool → ℤˣ,
          (StatedTangle.ofParam hca σ).IsotopicB (StatedTangle.ofParam hca' σ) := by
  have := lam.t2Space
  rcases isEmpty_or_nonempty F with hF | ⟨⟨f₀⟩⟩
  · -- no face: the surface is empty and so is the tangle
    have hS : IsEmpty S := ⟨fun s => by
      obtain ⟨f₁, -, -⟩ := lam.exists_faceMap_eq s
      exact hF.false f₁⟩
    have hn : IsEmpty (Fin n) := ⟨fun i => hS.false (c i (0, 0)).1⟩
    have hm : IsEmpty (Fin m) := ⟨fun j => hF.false (f j)⟩
    refine ⟨c, a, hca, fun i => isEmptyElim i, fun i => isEmptyElim i, fun j => isEmptyElim j,
      ⟨fun i => isEmptyElim i, fun j => isEmptyElim j, fun j => isEmptyElim j, Set.toFinite _,
        fun k => isEmptyElim k, fun k => isEmptyElim k⟩,
      ⟨fun i => isEmptyElim i, fun j => isEmptyElim j, fun j => isEmptyElim j⟩, fun σ => ?_⟩
    exact ⟨n, m, fun _ => c, fun _ => a, σ, ⟨fun i => isEmptyElim i, fun j => isEmptyElim j⟩,
      fun u _ => hca, rfl, rfl⟩
  -- the plane coordinates of the face
  have hf₀ : Function.Injective (lam.side f₀) := fun k k' hkk' =>
    (Prod.ext_iff.1 (hside (a₁ := (f₀, k)) (a₂ := (f₀, k')) hkk')).2
  obtain ⟨par, pl, hpc, hpl₀, -⟩ := h.exists_isPlaneChart f₀ hf₀
  have hpl : ∀ (f₁ : F) (x : idealTriangle), pl (lam.faceMap f₁ x) = triangleToPlane x :=
    fun f₁ x => by
      rw [Subsingleton.elim f₁ f₀]
      exact hpl₀ x
  -- the collars, shortened
  have hcol₀ := hcol
  obtain ⟨k, t, c₀, h₀, δ₀, ρ, hδ₀, hρ, hc, hne, hcollar⟩ := hcol₀
  set δ : ℝ := min δ₀ (1 / 4) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  have hδle : δ ≤ δ₀ := min_le_left _ _
  have hc' : ∀ j b, 0 < c₀ j b ∧ c₀ j b * δ < t j b ∧ t j b < 1 := fun j b =>
    ⟨(hc j b).1, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hδle (hc j b).1.le) (hc j b).2.1,
      (hc j b).2.2⟩
  have hcollar' : ∀ (j : Fin m) (b : Bool), ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ δ →
      ∀ s ∈ Icc (-1 : ℝ) 1,
        a j (τ, s) = (lam.arcCurve (f j)
          (fun τ' => collarPoint (k j b) (t j b) (c₀ j b * |τ' - endParam b|)) τ,
          h₀ j b + ρ * s) :=
    fun j b τ hτ hτδ s hs => hcollar j b τ hτ (hτδ.trans hδle) s hs
  -- the plane model of the cores and its general position by a cut-off shear
  obtain ⟨G, hG, hGcore⟩ := exists_isCollaredCores hca hpc hpl hδ hδ4 hc' hne hcollar'
  obtain ⟨d, χ, ζ, w, K, B, R, hd, hdc, hχs, hχL, hχ01, hχ0, hζs, hζB, hζ0, hwK, hwd, hζid,
    hGB, himm, htrans, htriple⟩ := hG.exists_shear
  obtain ⟨Φ, hΦ, hΦf⟩ :=
    hpc.exists_isInteriorDiffeotopy_coreShear hd hχs hχL hχ01 hχ0 hζs hζB hζ0 hwK hwd
  -- the end of the diffeotopy on the cores
  have hΦcore : ∀ κ, ∀ τ ∈ coreDom (n := n) (m := m) κ,
      Φ 1 (core c a κ τ) = (par (shearedShadow χ w (G κ τ)), (G κ τ).2) := by
    intro κ τ hτ
    have e1 : core c a κ τ = ((core c a κ τ).1, (core c a κ τ).2) := rfl
    have e2 := hGcore κ τ hτ
    have e3 := hζid κ τ
    rw [e2] at e3
    rw [e1, hΦf, Real.smoothTransition.one, one_mul, e3, e2]
    rfl
  -- the diffeotopy fixes the rectangles near their ends
  obtain ⟨ε₀, hε₀, hε₀'⟩ := NormalBand.exists_pos_forall_le
    (fun p : Fin m × Bool => d / (4 * c₀ p.1 p.2))
    (fun p => div_pos hd (mul_pos (by norm_num) (hc p.1 p.2).1))
  have hfix : ∀ (j : Fin m) (b : Bool), ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ min δ ε₀ →
      ∀ s ∈ Icc (-1 : ℝ) 1, Φ 1 (a j (τ, s)) = a j (τ, s) := by
    intro j b τ hτ hτε s hs
    have hτδ : |τ - endParam b| ≤ δ := hτε.trans (min_le_left _ _)
    have hτε₀ : |τ - endParam b| ≤ d / (4 * c₀ j b) :=
      (hτε.trans (min_le_right _ _)).trans (hε₀' (j, b))
    have hcpos := (hc' j b).1
    have hu : c₀ j b * |τ - endParam b| ≤ d / 4 := by
      have := mul_le_mul_of_nonneg_left hτε₀ hcpos.le
      rwa [show c₀ j b * (d / (4 * c₀ j b)) = d / 4 by field_simp] at this
    have hut : c₀ j b * |τ - endParam b| ≤ t j b :=
      (mul_le_mul_of_nonneg_left hτδ hcpos.le).trans (hc' j b).2.1.le
    have ht0 : 0 < t j b := lt_of_le_of_lt (mul_nonneg hcpos.le hδ.le) (hc' j b).2.1
    have hmem : collarPoint (k j b) (t j b) (c₀ j b * |τ - endParam b|) ∈ idealTriangle :=
      collarPoint_mem_idealTriangle _ ht0 (hc' j b).2.2
        (mul_nonneg hcpos.le (abs_nonneg _)) hut
    have e1 := hcollar' j b τ hτ hτδ s hs
    have e2 : pl (a j (τ, s)).1 =
        collarPlane (k j b) (t j b) (c₀ j b * |τ - endParam b|) := by
      rw [e1]
      show pl (lam.arcCurve (f j) _ τ) = _
      rw [lam.arcCurve_of_mem (f j)
        (x := fun τ' => collarPoint (k j b) (t j b) (c₀ j b * |τ' - endParam b|)) hmem, hpl]
      rfl
    have e3 : χ (pl (a j (τ, s)).1) = 0 := by
      refine hχ0 _ ⟨k j b + 2, ?_⟩
      rw [e2, planeToTriangle_collarPlane, collarPoint_add_two]
      exact hu
    have e4 : a j (τ, s) = ((a j (τ, s)).1, (a j (τ, s)).2) := rfl
    rw [e4, hΦf, e3, mul_zero, zero_smul, add_zero, hpc.par_pl]
  obtain ⟨hca', hcol', hiso⟩ := hcol.exists_isotopicB_comp hΦ hca (lt_min hδ hε₀) hfix
  -- the sheared shadows read the moved cores
  have hP : ∀ κ, ContDiff ℝ ∞ fun τ => shearedShadow χ w (G κ τ) := fun κ =>
    contDiff_shearedShadow hχs (hG.contDiff κ)
  have hcore : ∀ κ, ∀ τ ∈ coreDom (n := n) (m := m) κ, shearedShadow χ w (G κ τ) =
      pl (core (fun i => Φ 1 ∘ c i) (fun j => Φ 1 ∘ a j) κ τ).1 := by
    intro κ τ hτ
    have e1 : core (fun i => Φ 1 ∘ c i) (fun j => Φ 1 ∘ a j) κ τ = Φ 1 (core c a κ τ) := by
      rcases κ with i | j <;> rfl
    rw [e1, hΦcore κ τ hτ]
    refine (hpc.pl_par _ (planeToTriangle_shearedShadow_mem hχ01 hχ0 hwd ?_ (hGB κ τ)
      hpc.subset)).symm
    rw [hGcore κ τ hτ]
    exact hpc.pl_mem _
  obtain ⟨g, y, x, hdiag, hcd⟩ := exists_isCoreDiagram_of_plane hside hca' hcol' hpc hpl hP hcore
    (fun κ τ _ => himm κ τ)
    (fun κ κ' τ τ' _ _ hns hPP => htrans κ κ' τ τ' hPP fun hsame =>
      hns ((sameParam_iff_corePeriod κ κ' τ τ').2 hsame))
    (fun κ κ' κ'' τ τ' τ'' _ _ _ h1 h2 => by
      rcases htriple κ κ' κ'' τ τ' τ'' h1 h2 with h3 | h3 | h3
      · exact Or.inl ((sameParam_iff_corePeriod _ _ _ _).2 h3)
      · exact Or.inr (Or.inl ((sameParam_iff_corePeriod _ _ _ _).2 h3))
      · exact Or.inr (Or.inr ((sameParam_iff_corePeriod _ _ _ _).2 h3)))
  exact ⟨_, _, hca', g, y, x, hdiag, hcd, hiso⟩

end Skein
