/-
The cut structure of an edge-transverse closed curve.
-/
import Canon.Lemmas.Surface.NormalCurvePieces.Deriv
import Canon.Lemmas.Surface.NormalCurvePieces.Lift
import Canon.Lemmas.Surface.NormalCurvePieces.Sides
import Canon.Lemmas.Surface.NormalCurvePieces.Smooth
import Canon.Lemmas.Surface.NormalCurvePieces.Times

/-!
# The cut structure of an edge-transverse closed curve

A smooth closed curve of a surface with a smooth ideal triangulation which crosses the edges
transversally, and meets at least one of them, is cut by the edges into finitely many pieces in
each period.  Each piece lies in one face and is the image of a smooth path of the triangle,
smooth up to its two ends, which joins two sides through the open triangle and is transverse to
them; consecutive pieces lie on the two sides of the edge they share.  This is the cut structure
`Surface.IdealTriangulation.IsCutStructure` of the curve.

The proof assembles the five statements on one piece of the curve: the cut times
(`IsEdgeTransverse.exists_strictMono_times`), the continuous lift of a piece
(`exists_continuousOn_lift_of_notMem_edgeSet`), its smoothness up to the ends
(`IsSmooth.contDiffOn_of_faceMap_eq`), the derivative at an end
(`IsSmooth.derivWithin_ne_zero_of_isEdgeTransverse`) and the two sides of a crossing
(`IsEdgeTransverse.side_eq_and_ne`).  The lifts of the pieces of one period are carried to the
other periods by translation.

## Main statement

* `Surface.IdealTriangulation.IsEdgeTransverse.exists_isCutStructure`
-/

open scoped Manifold ContDiff
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- **The cut structure of an edge-transverse closed curve.**  A smooth closed curve of period
`1` of a surface with a smooth ideal triangulation which crosses the edges transversally and
meets an edge has a cut structure: cut times `t j`, of which there are `m` in each period, faces
`f j`, sides `a j` and `b j` and smooth lifts `y j` of its pieces to the triangle. -/
theorem IsEdgeTransverse.exists_isCutStructure {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    (hp : Function.Periodic γ 1) (ht : lam.IsEdgeTransverse γ)
    (hm : ∃ s e, γ s ∈ lam.edgeSet e) :
    ∃ (m : ℕ) (t : ℤ → ℝ) (f : ℤ → F) (a b : ℤ → Fin 3) (y : ℤ → ℝ → Fin 3 → ℝ),
      lam.IsCutStructure γ m t f a b y := by
  obtain ⟨m, t, hm0, hmono, hadd, hiff⟩ := ht.exists_strictMono_times hγ.continuous hp hm
  have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast hm0.ne'
  -- the cut times advance with the periods
  have haddq : ∀ j q : ℤ, t (j + q * m) = t j + q := by
    intro j q
    induction q using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show j + ((n : ℤ) + 1) * m = j + n * m + m by ring, hadd, ih]
      push_cast
      ring
    | pred n ih =>
      have h1 := hadd (j + (-(n : ℤ) - 1) * m)
      rw [show j + (-(n : ℤ) - 1) * m + m = j + -(n : ℤ) * m by ring, ih] at h1
      push_cast at h1 ⊢
      linarith
  have hlt : ∀ j, t j < t (j + 1) := fun j => hmono (lt_add_one j)
  -- between two consecutive cut times the curve meets no edge
  have hno : ∀ j, ∀ s ∈ Ioo (t j) (t (j + 1)), ∀ e, γ s ∉ lam.edgeSet e := by
    intro j s hs e he
    obtain ⟨i, rfl⟩ := (hiff s).1 ⟨e, he⟩
    have h1 : j < i := hmono.lt_iff_lt.1 hs.1
    have h2 : i < j + 1 := hmono.lt_iff_lt.1 hs.2
    omega
  -- the lifts of the pieces
  choose f₀ y₀ hy₀c hy₀l hy₀p using fun j =>
    lam.exists_continuousOn_lift_of_notMem_edgeSet (hlt j) hγ.continuous.continuousOn (hno j)
  -- the lifts of the pieces of one period, carried to the other periods
  set f : ℤ → F := fun j => f₀ (j % m) with hf
  set y : ℤ → ℝ → Fin 3 → ℝ := fun j s => y₀ (j % m) (s - ((j / m : ℤ) : ℝ)) with hy
  have htj : ∀ j : ℤ, t j = t (j % m) + ((j / m : ℤ) : ℝ) := fun j => by
    rw [← haddq (j % m) (j / m), Int.emod_add_ediv_mul]
  have htj1 : ∀ j : ℤ, t (j + 1) = t (j % m + 1) + ((j / m : ℤ) : ℝ) := fun j => by
    rw [← haddq (j % m + 1) (j / m)]
    congr 1
    linarith [Int.emod_add_ediv_mul j m]
  have hIcc : ∀ j s, s ∈ Icc (t j) (t (j + 1)) →
      s - ((j / m : ℤ) : ℝ) ∈ Icc (t (j % m)) (t (j % m + 1)) := fun j s hs => by
    rw [htj j, htj1 j] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hIoo : ∀ j s, s ∈ Ioo (t j) (t (j + 1)) →
      s - ((j / m : ℤ) : ℝ) ∈ Ioo (t (j % m)) (t (j % m + 1)) := fun j s hs => by
    rw [htj j, htj1 j] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hγq : ∀ (s : ℝ) (q : ℤ), γ (s - q) = γ s := fun s q => by
    have h1 := hp.sub_int_mul_eq (x := s) q
    rwa [mul_one] at h1
  have hyc : ∀ j, ContinuousOn (y j) (Icc (t j) (t (j + 1))) := fun j =>
    (hy₀c (j % m)).comp (continuous_id.sub continuous_const).continuousOn fun s hs => hIcc j s hs
  have hyl : ∀ j, ∀ s ∈ Icc (t j) (t (j + 1)),
      ∃ h : y j s ∈ idealTriangle, lam.faceMap (f j) ⟨y j s, h⟩ = γ s := fun j s hs => by
    obtain ⟨h1, h2⟩ := hy₀l (j % m) _ (hIcc j s hs)
    exact ⟨h1, h2.trans (hγq s _)⟩
  have hyp : ∀ j, ∀ s ∈ Ioo (t j) (t (j + 1)), ∀ i, 0 < y j s i := fun j s hs =>
    hy₀p (j % m) _ (hIoo j s hs)
  have hfadd : ∀ j, f (j + m) = f j := fun j => by
    rw [hf]
    simp only [Int.add_emod_right]
  have hyadd : ∀ j s, y (j + m) (s + 1) = y j s := fun j s => by
    have h1 : (j + m) / (m : ℤ) = j / m + 1 := by
      have h2 := Int.add_mul_ediv_right j 1 hmz
      rwa [one_mul] at h2
    rw [hy]
    simp only [Int.add_emod_right, h1]
    congr 1
    push_cast
    ring
  -- the ends of the lifts are on sides of the triangles
  have hzero : ∀ j, ∀ s ∈ Icc (t j) (t (j + 1)), (∃ e, γ s ∈ lam.edgeSet e) →
      ∃ k : Fin 3, y j s (k + 2) = 0 := by
    rintro j s hs ⟨e, he⟩
    obtain ⟨h1, h2⟩ := hyl j s hs
    by_contra hne
    push Not at hne
    refine lam.faceMap_notMem_edgeSet_of_pos (x := ⟨y j s, h1⟩) (fun i => ?_) e (h2 ▸ he)
    have h3 : i + 1 + 2 = i := by
      fin_cases i <;> rfl
    refine lt_of_le_of_ne (idealTriangle_nonneg h1 i) fun h0 => hne (i + 1) ?_
    rw [h3]
    exact h0.symm
  choose a ha using fun j =>
    hzero j (t j) (left_mem_Icc.2 (hlt j).le) ((hiff _).2 ⟨j, rfl⟩)
  choose b hb using fun j =>
    hzero j (t (j + 1)) (right_mem_Icc.2 (hlt j).le) ((hiff _).2 ⟨j + 1, rfl⟩)
  have haadd : ∀ j, a (j + m) = a j := fun j => by
    have h1 := ha (j + m)
    rw [hadd, hyadd] at h1
    exact side_unique (hyl j (t j) (left_mem_Icc.2 (hlt j).le)).1 h1 (ha j)
  have hbadd : ∀ j, b (j + m) = b j := fun j => by
    have h1 := hb (j + m)
    rw [show j + m + 1 = j + 1 + m by ring, hadd, hyadd] at h1
    exact side_unique (hyl j (t (j + 1)) (right_mem_Icc.2 (hlt j).le)).1 h1 (hb j)
  have hsm : ∀ j, ContDiffOn ℝ ∞ (y j) (Icc (t j) (t (j + 1))) := fun j =>
    h.contDiffOn_of_faceMap_eq hγ.contMDiffOn (hyc j) (hyl j)
  have hside : ∀ j, lam.side (f j) (b j) = lam.side (f (j + 1)) (a (j + 1)) ∧
      (f j, b j) ≠ (f (j + 1), a (j + 1)) := fun j =>
    ht.side_eq_and_ne (hlt j) (hlt (j + 1)) (hyc j) (hyl j) (hyp j) (hyc (j + 1)) (hyl (j + 1))
      (hyp (j + 1)) (hb j) (ha (j + 1))
  exact ⟨m, t, f, a, b, y, hm0, hmono, hadd, hfadd, haadd, hbadd, hyadd, hiff, hsm, hyl, hyp, ha,
    hb, fun j => h.derivWithin_ne_zero_of_isEdgeTransverse ht (hlt j) (hsm j) (hyl j)
      (Or.inl rfl) (ha j),
    fun j => h.derivWithin_ne_zero_of_isEdgeTransverse ht (hlt j) (hsm j) (hyl j)
      (Or.inr rfl) (hb j),
    fun j => (hside j).1, fun j => (hside j).2⟩

end IdealTriangulation

end Surface
