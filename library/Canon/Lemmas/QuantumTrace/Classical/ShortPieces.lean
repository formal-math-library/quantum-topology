/-
Short-piece position of an immersed closed curve with heights on a triangulated surface.
-/
import Canon.Lemmas.QuantumTrace.Classical.ShortParams
import Canon.Lemmas.QuantumTrace.Classical.OpenFaces
import Canon.Lemmas.QuantumTrace.Components.Restrict
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.CurveCrossings
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Surface.NormalCurve.Transverse
import Canon.Lemmas.Surface.NormalCurvePieces

/-!
# Short-piece position

Let `γ` be an immersed closed curve of a surface without boundary with a smooth ideal
triangulation, and `h` a height along `γ` which separates the strands over the double points by
more than `c`, as for the curve under a vertical knot.  A diffeomorphism of the surface which
preserves the orientation and is isotopic to the identity carries `γ` to a curve which crosses
the edges transversally and is cut by them into pieces so short that, in the parameters of `γ`,
two consecutive pieces have no double point and two pieces that meet lie at heights which
differ by more than `c` throughout.

The parameters are first cut by a fine subdivision of an even number of points per period, with
different images (`Function.Periodic.exists_subdivision_forall_short`).  A first diffeomorphism
moves these images to points chosen in the open faces of two different faces of the same component
of the surface, taken in turn (`Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected`); a
second one makes the curve transverse to the edges while each of the points stays in its open face
(`Surface.IdealTriangulation.exists_diffeomorph_isEdgeTransverse`).  The new curve then crosses
an edge between any two consecutive points of the subdivision, so its pieces are short.

## Main statements

* `Surface.IdealTriangulation.exists_diffeomorph_isCutStructure_short`: the short-piece position.
-/

open Set Function
open scoped Manifold ContDiff Topology

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}
  {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **Short-piece position.**  Let `lam` be a smooth ideal triangulation of a Hausdorff surface
without boundary, `γ` an immersed smooth closed curve of period `1` and `h` a continuous
height of period `1` with `c < |h s - h s'|` whenever `γ s = γ s'` and `s`, `s'` do not differ
by an integer.  Then there are a diffeomorphism `φ` of the surface which preserves the
orientation and is isotopic to the identity, and a cut structure of the curve `φ ∘ γ`, which
crosses the edges transversally, such that `γ` is injective on the union of any two consecutive
pieces and such that, of two pieces on which `γ` takes a common value at parameters that do not
differ by an integer, one lies above the other by more than `c` at all their parameters. -/
theorem exists_diffeomorph_isCutStructure_short [T2Space S] [BoundarylessManifold (𝓡∂ 2) S]
    (hlam : lam.IsSmooth (𝓡∂ 2) o) {γ : ℝ → S}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (hper : Periodic γ 1)
    (hreg : ∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s ≠ 0) {h : ℝ → ℝ} (hh : Continuous h)
    (hhper : Periodic h 1) {c : ℝ}
    (hsep : ∀ s s', γ s = γ s' → (∃ n : ℤ, s' = s + n) ∨ c < |h s - h s'|) :
    ∃ (φ : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (m : ℕ) (t : ℤ → ℝ) (f : ℤ → F) (a b : ℤ → Fin 3)
      (y : ℤ → ℝ → Fin 3 → ℝ),
      o.Preserves o φ ∧ (Homeomorph.refl S).IsotopicB φ.toHomeomorph ∧
      lam.IsEdgeTransverse (φ ∘ γ) ∧ lam.IsCutStructure (φ ∘ γ) m t f a b y ∧
      (∀ j, InjOn γ (Icc (t j) (t (j + 2)))) ∧
      ∀ j j' : ℤ, ∀ s ∈ Icc (t j) (t (j + 1)), ∀ s' ∈ Icc (t j') (t (j' + 1)),
        γ s = γ s' → (∃ n : ℤ, s' = s + n) ∨
          (∀ v ∈ Icc (t j) (t (j + 1)), ∀ v' ∈ Icc (t j') (t (j' + 1)), h v + c < h v') ∨
          ∀ v ∈ Icc (t j) (t (j + 1)), ∀ v' ∈ Icc (t j') (t (j' + 1)), h v' + c < h v := by
  classical
  -- the fine subdivision of the parameters
  have hloc : ∀ s, ∃ U ∈ 𝓝 s, InjOn γ U := fun s =>
    Manifold.exists_nhds_injOn_of_mfderiv_ne_zero ((hγ s).of_le (by simp)) (hreg s)
  obtain ⟨N, u, hNe, hN4, hu, huN, hudiff, hshort⟩ :=
    hper.exists_subdivision_forall_short hγ.continuous hloc hh hhper hsep
  have hN0 : (0 : ℤ) < N := by exact_mod_cast (by omega : 0 < N)
  -- two faces of the component of the curve, taken in turn, and distinct target points in them
  have hW := lam.isClopen_connectedComponent (γ 0)
  obtain ⟨f₀, x₀, hx₀⟩ := lam.exists_faceMap_eq (γ 0)
  have hf₀ : lam.faceSet f₀ ⊆ connectedComponent (γ 0) :=
    lam.faceSet_subset_of_mem hW ⟨x₀, hx₀⟩ mem_connectedComponent
  obtain ⟨f₁, hne', k, k', hk⟩ := lam.exists_ne_face f₀
  have hf₁ : lam.faceSet f₁ ⊆ connectedComponent (γ 0) :=
    (lam.edgeSet_side_subset_iff hW f₁ k').1 (hk ▸ (lam.edgeSet_side_subset_iff hW f₀ k).2 hf₀)
  have hne := hne'.symm
  set fz : ℤ → F := fun k => if Even k then f₀ else f₁ with hfz
  have hfz_succ : ∀ k, fz k ≠ fz (k + 1) := fun k => by
    by_cases hk : Even k
    · have hk' : ¬ Even (k + 1) := by rw [Int.even_add_one]; exact not_not.2 hk
      simp only [hfz, if_pos hk, if_neg hk']
      exact hne
    · have hk' : Even (k + 1) := by rw [Int.even_add_one]; exact hk
      simp only [hfz, if_neg hk, if_pos hk']
      exact hne.symm
  have hfz_mod : ∀ k : ℤ, fz (k % N) = fz k := fun k => by
    have h2 : (2 : ℤ) ∣ N := by
      obtain ⟨r, hr⟩ := hNe
      exact ⟨r, by rw [hr]; push_cast; ring⟩
    have h3 : Even (k % N) ↔ Even k := by
      rw [Int.even_iff, Int.even_iff, Int.emod_emod_of_dvd k h2]
    simp only [hfz, h3]
  obtain ⟨q, hqinj, hq⟩ := lam.exists_injective_forall_mem_image (fun k : Fin N => fz k)
  -- the points of the subdivision go to the target points
  have hxinj : Injective fun k : Fin N => γ (u k) := fun k l hkl => by
    obtain ⟨n, hn⟩ := hudiff k l hkl
    have hk := k.isLt
    have hl := l.isLt
    have hn0 : n = 0 := by
      by_contra hne0
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have : n * (N : ℤ) ≤ -1 * N := mul_le_mul_of_nonneg_right (by omega) hN0.le
        omega
      · have : 1 * (N : ℤ) ≤ n * N := mul_le_mul_of_nonneg_right (by omega) hN0.le
        omega
    rw [hn0] at hn
    exact Fin.ext (by omega)
  obtain ⟨φ₁, hφ₁, -, hφ₁o, hφ₁i⟩ :=
    Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected (I := 𝓡∂ 2) (M := S)
      (by rw [finrank_euclideanSpace_fin]; norm_num) hW.isOpen isPreconnected_connectedComponent
      (fun x _ => BoundarylessManifold.isInteriorPoint) hxinj hqinj
      (fun k => (isPreconnected_range hγ.continuous).subset_connectedComponent ⟨0, rfl⟩ ⟨u k, rfl⟩)
      (fun k => by
        obtain ⟨x, -, hx⟩ := hq k
        have hsub : lam.faceSet (fz k) ⊆ connectedComponent (γ 0) := by
          simp only [hfz]
          split_ifs
          exacts [hf₀, hf₁]
        exact hsub ⟨x, hx⟩)
  -- the curve and the target points, as one family of closed curves with their open sets
  set g : Fin (N + 1) → ℝ → S := fun i =>
    if hi : (i : ℕ) < N then fun _ => q ⟨i, hi⟩ else fun s => φ₁ (γ s) with hg
  set V : Fin (N + 1) → Set S := fun i =>
    if (i : ℕ) < N then
      lam.faceMap (fz ((i : ℕ) : ℤ)) '' {x : idealTriangle | ∀ j, 0 < (x : Fin 3 → ℝ) j}
    else univ with hV
  have hgsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (g i) := fun i => by
    by_cases hi : (i : ℕ) < N
    · simp only [hg, dif_pos hi]
      exact contMDiff_const
    · simp only [hg, dif_neg hi]
      exact φ₁.contMDiff.comp hγ
  have hgper : ∀ i, Periodic (g i) 1 := fun i s => by
    by_cases hi : (i : ℕ) < N
    · simp only [hg, dif_pos hi]
    · simp only [hg, dif_neg hi]
      rw [hper s]
  have hVo : ∀ i, IsOpen (V i) := fun i => by
    by_cases hi : (i : ℕ) < N
    · simp only [hV, if_pos hi]
      exact lam.isOpen_image_faceMap_setOf_forall_pos _
    · simp only [hV, if_neg hi]
      exact isOpen_univ
  have hgV : ∀ i s, g i s ∈ V i := fun i s => by
    by_cases hi : (i : ℕ) < N
    · simp only [hg, hV, dif_pos hi, if_pos hi]
      exact hq ⟨i, hi⟩
    · simp only [hV, if_neg hi]
      exact mem_univ _
  obtain ⟨φ₂, hφ₂o, hφ₂i, hφ₂V, hφ₂tr⟩ :=
    exists_diffeomorph_isEdgeTransverse hlam hgsm hgper hVo hgV
  -- the new curve
  set γ' : ℝ → S := fun s => φ₂ (φ₁ (γ s)) with hγ'
  have hγ'sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ' := φ₂.contMDiff.comp (φ₁.contMDiff.comp hγ)
  have hγ'per : Periodic γ' 1 := fun s => by simp only [hγ', hper s]
  have hlast : g (Fin.last N) = fun s => φ₁ (γ s) := by simp [hg]
  have htr : lam.IsEdgeTransverse γ' := by
    have h1 := hφ₂tr (Fin.last N)
    rwa [hlast] at h1
  -- the points of the subdivision lie in the two open faces, in turn
  have hpt : ∀ k : ℤ, γ' (u k) ∈
      lam.faceMap (fz k) '' {x : idealTriangle | ∀ j, 0 < (x : Fin 3 → ℝ) j} := fun k => by
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = k % N :=
      ⟨(k % N).toNat, Int.toNat_of_nonneg (Int.emod_nonneg k hN0.ne')⟩
    have hiN : i < N := by
      have := Int.emod_lt_of_pos k hN0
      omega
    have huk : u k = u (i : ℤ) + ((k / (N : ℤ) : ℤ) : ℝ) := by
      rw [← apply_add_intCast_mul_of_forall_add huN (i : ℤ) (k / N), hi,
        Int.emod_add_ediv_mul]
    have h1 : γ' (u k) = γ' (u (i : ℤ)) := by
      rw [huk]
      exact hγ'per.apply_add_intCast _ _
    have h2 := hφ₂V (⟨i, by omega⟩ : Fin (N + 1)) 0
    simp only [hg, hV, dif_pos hiN, if_pos hiN] at h2
    have h3 : φ₁ (γ (u (i : ℤ))) = q ⟨i, hiN⟩ := hφ₁ ⟨i, hiN⟩
    rw [h1, ← hfz_mod k, ← hi]
    show φ₂ (φ₁ (γ (u (i : ℤ)))) ∈ _
    rw [h3]
    exact h2
  have hm : ∃ s e, γ' s ∈ lam.edgeSet e := by
    obtain ⟨s, -, e, he⟩ := lam.exists_mem_Ioo_mem_edgeSet_of_ne (hu (lt_add_one 0))
      hγ'sm.continuous.continuousOn (hfz_succ 0) (hpt 0) (hpt (0 + 1))
    exact ⟨s, e, he⟩
  obtain ⟨m, t, f, a, b, y, hcut⟩ := htr.exists_isCutStructure hlam hγ'sm hγ'per hm
  have hcross : ∀ k, ∃ j, t j ∈ Icc (u k) (u (k + 1)) := fun k => by
    obtain ⟨s, hs, e, he⟩ := lam.exists_mem_Ioo_mem_edgeSet_of_ne (hu (lt_add_one k))
      hγ'sm.continuous.continuousOn (hfz_succ k) (hpt k) (hpt (k + 1))
    obtain ⟨j, rfl⟩ := (hcut.mem_edgeSet_iff s).1 ⟨e, he⟩
    exact ⟨j, Ioo_subset_Icc_self hs⟩
  obtain ⟨h1, h2⟩ := hshort t hcut.strictMono hcross
  exact ⟨φ₁.trans φ₂, m, t, f, a, b, y,
    (hφ₂o o).comp (hφ₁o o) (φ₂.contMDiff.mdifferentiable (by simp))
      (φ₁.contMDiff.mdifferentiable (by simp)),
    (hφ₁i.trans hφ₂i).isotopicB, htr, hcut, h1, h2⟩

end Surface.IdealTriangulation
