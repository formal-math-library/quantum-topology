/-
Linear fans at the vertices of a triangulated surface.
-/
import Canon.Lemmas.Triangulation.SurfaceLink
import Canon.Lemmas.Triangulation.TopSimplices
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Fan
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Linear fans at the vertices of a triangulated surface

The link of a vertex of a triangulated surface without boundary is a circle, so the directions of
a regular polygon at the neighbours give a map, linear in the barycentric coordinates, which is
injective on the open star of the vertex.

## Main results

* `ShortProofs.TuraevViroExtended.exists_starMap`: the map.
-/

open Set Complex
open scoped Real Manifold Topology

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The regular fan of `n ≥ 3` rays. -/
theorem isFanLog_regular {n : ℕ} (hn : 3 ≤ n) :
    Manifold3.IsFanLog n fun k : ℤ => ((2 * π * k / n : ℝ) : ℂ) * I := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · push_cast
    field_simp
  · have h : (((2 * π * ((k + 1 : ℤ) : ℝ) / n : ℝ) : ℂ) * I -
        ((2 * π * (k : ℝ) / n : ℝ) : ℂ) * I).im = 2 * π / n := by
      simp
      field_simp
      ring
    rw [h]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- A vertex of a triangulated surface is on a triangle. -/
theorem exists_triangle (T : TriangulationB X) (a : Fin T.numVertices) :
    ∃ s ∈ T.faces, s.card = 3 ∧ a ∈ s := by
  classical
  set x := T.toHomeomorph (T.complex.vertex a)
  have hU : T.toHomeomorph ''
      {y : T.complex.stdRealization | 0 < (y : Fin T.numVertices → ℝ) a} ∈ 𝓝 x := by
    refine (T.toHomeomorph.isOpenMap _ (isOpen_lt continuous_const
      ((continuous_apply a).comp continuous_subtype_val))).mem_nhds ⟨_, ?_, rfl⟩
    simp [AbstractSimplicialComplex.vertex]
  obtain ⟨s, b, -, y, hy, he⟩ := TriangulationB.exists_simplex_toSingular_mem (I := 𝓡 2) T
    (BoundarylessManifold.isInteriorPoint (x := x)) hU
  refine ⟨s.1, s.2.1, by simpa using s.2.2, by_contra fun ha => ?_⟩
  have hy' : 0 < (y : Fin T.numVertices → ℝ) a := hy
  rw [T.toHomeomorph.injective he] at hy'
  have h := (AbstractSimplicialComplex.map_mem_closedFace s.vertex
    (s := s.1) (Finset.orderEmbOfFin_mem _ _) b).2 a ha
  exact hy'.ne' h

/-- The star map: the linear map with value `θ i` at the vertex `i` is injective on the open
star of the vertex `a`. -/
theorem exists_starMap (T : TriangulationB X) (a : Fin T.numVertices) :
    ∃ θ : Fin T.numVertices → ℂ, InjOn (fun x : Fin T.numVertices → ℝ => ∑ i, (x i : ℂ) * θ i)
      (T.complex.stdRealization ∩ {x | 0 < x a}) := by
  classical
  obtain ⟨s₀, hs₀, hs₀3, has₀⟩ := exists_triangle T a
  obtain ⟨N, c, hN, hc, hfaces⟩ := T.isCircle_link_singleton hs₀ hs₀3 has₀
  have : NeZero N := ⟨by omega⟩
  set L : ℤ → ℂ := fun k => ((2 * π * k / N : ℝ) : ℂ) * I
  have hL : Manifold3.IsFanLog N L := isFanLog_regular hN
  let θ : Fin T.numVertices → ℂ := fun i =>
    if h : ∃ k : ZMod N, c k = i then exp (L (h.choose.val : ℤ)) else 0
  have hθ : ∀ k : ℤ, θ (c k) = exp (L k) := fun k => by
    have h : ∃ j : ZMod N, c j = c k := ⟨k, rfl⟩
    simp only [θ, dif_pos h]
    refine hL.exp_eq_of_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 ?_)
    rw [hc h.choose_spec]
    simp
  have hca : ∀ k : ZMod N, c k ≠ a := fun k he => by
    have hk : ({c k} : Finset _) ∈ (T.complex.toPreAbstractSimplicialComplex.link {a}).faces := by
      rw [hfaces]; exact ⟨k, Or.inl rfl⟩
    exact Finset.disjoint_left.1 (PreAbstractSimplicialComplex.mem_faces_link.1 hk).2.1
      (Finset.mem_singleton_self _) (Finset.mem_singleton.2 he)
  have hθa : θ a = 0 := dif_neg fun ⟨k, hk⟩ => hca k hk
  refine ⟨θ, ?_⟩
  have key : ∀ x ∈ T.complex.stdRealization ∩ {x : Fin T.numVertices → ℝ | 0 < x a},
      ∃ (k : ℤ) (α β : ℝ), 0 ≤ α ∧ 0 ≤ β ∧
        x = (1 - α - β) • Pi.single a 1 + (α • Pi.single (c k) 1 + β • Pi.single (c ↑(k + 1)) 1) ∧
        ∑ i, (x i : ℂ) * θ i = α * exp (L k) + β * exp (L (k + 1)) := by
    rintro x ⟨hx, hxa⟩
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    have has : a ∈ s := AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hxs hxa.ne'
    obtain ⟨k, hk⟩ : ∃ k : ℤ, s ⊆ {a, c (k : ZMod N), c ↑(k + 1)} := by
      by_cases he : (s.erase a).Nonempty
      · have hl : s.erase a ∈ (T.complex.toPreAbstractSimplicialComplex.link {a}).faces :=
          PreAbstractSimplicialComplex.mem_faces_link.2
            ⟨he, Finset.disjoint_singleton_right.2 (Finset.notMem_erase _ _),
              by rwa [Finset.union_comm, Finset.singleton_union, Finset.insert_erase has]⟩
        rw [hfaces] at hl
        obtain ⟨i, hi⟩ := hl
        refine ⟨(i.val : ℤ), fun w hw => ?_⟩
        by_cases hwa : w = a
        · simp [hwa]
        · have hwe : w ∈ s.erase a := Finset.mem_erase.2 ⟨hwa, hw⟩
          rcases hi with hi | hi <;> rw [hi] at hwe
          · simp [Finset.mem_singleton.1 hwe]
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hwe
            rcases hwe with rfl | rfl <;> simp
      · refine ⟨0, fun w hw => ?_⟩
        by_cases hwa : w = a
        · simp [hwa]
        · exact absurd ⟨w, Finset.mem_erase.2 ⟨hwa, hw⟩⟩ he
    have hne : c (k : ZMod N) ≠ c ↑(k + 1) := fun he => by
      have h1 := hc he
      push_cast at h1
      have : ((1 : ℕ) : ZMod N) = 0 := by simpa using h1.symm
      rw [ZMod.natCast_eq_zero_iff] at this
      exact absurd (Nat.le_of_dvd one_pos this) (by omega)
    have hzero : ∀ i, i ≠ a → i ≠ c (k : ZMod N) → i ≠ c ↑(k + 1) → x i = 0 :=
      fun i h1 h2 h3 => hxs.2 i fun hi => by
        rcases Finset.mem_insert.1 (hk hi) with h | h
        · exact h1 h
        rcases Finset.mem_insert.1 h with h | h
        · exact h2 h
        · exact h3 (Finset.mem_singleton.1 h)
    refine ⟨k, x (c (k : ZMod N)), x (c ↑(k + 1)), hxs.1.1 _, hxs.1.1 _, ?_⟩
    rw [← hθ k, ← hθ (k + 1)]
    have hPa := hca (k : ZMod N)
    have hQa := hca ((k + 1 : ℤ) : ZMod N)
    generalize c (k : ZMod N) = P, c ((k + 1 : ℤ) : ZMod N) = Q at *
    have hout : ∀ i ∉ ({a, P, Q} : Finset _), x i = 0 := fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hzero i hi.1 hi.2.1 hi.2.2
    refine ⟨?_, ?_⟩
    · have hsum : x a + x P + x Q = 1 := by
        rw [← hxs.1.2, ← Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hout i hi]
        simp [hPa.symm, hQa.symm, hne, add_assoc]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne i a with rfl | h1
      · rw [Pi.single_eq_same, Pi.single_eq_of_ne hPa.symm, Pi.single_eq_of_ne hQa.symm]
        linarith
      rcases eq_or_ne i P with rfl | h2
      · rw [Pi.single_eq_of_ne h1, Pi.single_eq_same, Pi.single_eq_of_ne hne]
        ring
      rcases eq_or_ne i Q with rfl | h3
      · rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_same]
        ring
      rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne h3, hzero i h1 h2 h3]
      ring
    · rw [← Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [hout i hi]; simp]
      simp [hPa.symm, hQa.symm, hne, hθa]
  intro x hx y hy he
  obtain ⟨k, α, β, hα, hβ, hxe, hxs⟩ := key x hx
  obtain ⟨l, α', β', hα', hβ', hye, hys⟩ := key y hy
  have hF := hL.eq_of_combination hα hβ hα' hβ' (hxs.symm.trans (he.trans hys))
    (F := fun j : ℤ => (Pi.single (c (j : ZMod N)) (1 : ℝ) : Fin T.numVertices → ℝ))
    fun j m => by simp
  have hsum : α + β = α' + β' := by
    have := congrArg (fun f : Fin T.numVertices → ℝ => ∑ i, f i) hF
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using this
  rw [hxe, hye, show 1 - α - β = 1 - α' - β' by linarith, hF]

end ShortProofs.TuraevViroExtended
