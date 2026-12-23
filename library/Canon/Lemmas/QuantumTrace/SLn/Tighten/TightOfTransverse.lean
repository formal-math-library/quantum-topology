/-
A transverse closed curve without kinks and U-turns is tight.
-/
import Canon.Lemmas.Surface.NormalCurvePieces
import Canon.Lemmas.Surface.NormalSign.FaceSign
import Canon.QuantumTrace.SLn.Monodromy

/-!
# Transverse curves without kinks and U-turns

A smooth closed curve which meets the edges of a smooth ideal triangulation, and crosses them
transversally, is cut by its crossings into finitely many pieces, each in one face.  If no piece
crosses itself and none returns to the side by which it entered, the curve is tight, with the
itinerary of the left and right turns of its pieces.

## Main statements

* `Surface.IdealTriangulation.IsCutStructure.exists_isTightLoop`.
* `Surface.IdealTriangulation.IsSmooth.exists_isTightLoop_of_isEdgeTransverse`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A cut curve without returning pieces, none of whose pieces crosses itself, is tight. -/
theorem IsCutStructure.exists_isTightLoop {α : C(AddCircle (1 : ℝ), S)} {m : ℕ} {t : ℤ → ℝ}
    {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}
    (hcut : lam.IsCutStructure (fun s : ℝ => α (s : AddCircle (1 : ℝ))) m t f a b y)
    (hret : lam.HasNoReturn fun s : ℝ => α (s : AddCircle (1 : ℝ)))
    (hkink : ∀ u v : ℝ, u < v → v < u + 1 →
      (∀ s ∈ Ioo u v, ∀ e, α (s : AddCircle (1 : ℝ)) ∉ lam.edgeSet e) →
        α (u : AddCircle (1 : ℝ)) ≠ α (v : AddCircle (1 : ℝ))) :
    ∃ l, lam.IsTightLoop α l := by
  have hab : ∀ j, a j ≠ b j := fun j => hcut.a_ne_b hret j
  have hle : ∀ i : ℕ, t (i : ℤ) ≤ t ((i : ℤ) + 1) := fun i =>
    (hcut.strictMono (lt_add_one _)).le
  have hmem : ∀ (i : ℕ) (r : ℝ), y i (projIcc _ _ (hle i) r : ℝ) ∈ idealTriangle := fun i r =>
    (hcut.lift i (projIcc _ _ (hle i) r : ℝ) (projIcc _ _ (hle i) r).2).1
  set l : List (F × Fin 3 × Bool) :=
    (List.range m).map fun i : ℕ => (f i, a i, decide (b i = a i + 2)) with hl
  have hlen : l.length = m := by simp [hl]
  have hexit : ∀ j, exitSide (a j) (decide (b j = a j + 2)) = b j := fun j => by
    have : ∀ p q : Fin 3, p ≠ q → exitSide p (decide (q = p + 2)) = q := by
      unfold exitSide
      decide
    exact this _ _ (hab j)
  have hnext : ∀ i : ℕ, i < m → f (((i + 1) % m : ℕ) : ℤ) = f ((i : ℤ) + 1) ∧
      a (((i + 1) % m : ℕ) : ℤ) = a ((i : ℤ) + 1) := fun i hi => by
    rcases (show i + 1 < m ∨ i + 1 = m by omega) with h | h
    · rw [Nat.mod_eq_of_lt h]
      push_cast
      exact ⟨rfl, rfl⟩
    · have h' : (i : ℤ) + 1 = 0 + m := by omega
      rw [h, Nat.mod_self, h', hcut.f_add, hcut.a_add]
      exact ⟨rfl, rfl⟩
  refine ⟨l, fun h => hcut.pos.ne' (by rw [← hlen, h, List.length_nil]),
    fun i => t i, fun i r => ⟨_, hmem i r⟩, ?_, ?_⟩
  · rw [hlen]
    simpa using hcut.t_add 0
  intro i hi
  rw [hlen] at hi
  simp only [hl, List.getElem_map, List.getElem_range, List.length_map, List.length_range,
    hexit, Nat.cast_add, Nat.cast_one]
  have hproj : ∀ r ∈ Icc (t (i : ℤ)) (t ((i : ℤ) + 1)),
      (projIcc _ _ (hle i) r : ℝ) = r := fun r hr => by rw [projIcc_of_mem _ hr]
  refine ⟨hcut.strictMono (lt_add_one _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Continuous.subtype_mk ((hcut.contDiffOn i).continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun r => (projIcc _ _ (hle i) r).2)
      _).continuousOn
  · have key : ∀ u ∈ Icc (t (i : ℤ)) (t ((i : ℤ) + 1)),
        ∀ v ∈ Icc (t (i : ℤ)) (t ((i : ℤ) + 1)), u < v → y i u ≠ y i v := by
      intro u hu v hv huv he'
      obtain ⟨hyu, eu⟩ := hcut.lift i u hu
      obtain ⟨hyv, ev⟩ := hcut.lift i v hv
      by_cases hv1 : v < u + 1
      · refine hkink u v huv hv1 (fun s hs e hse => ?_)
          (eu.symm.trans ((congrArg (lam.faceMap (f i)) (Subtype.ext he')).trans ev))
        obtain ⟨k, hk⟩ := (hcut.mem_edgeSet_iff s).1 ⟨e, hse⟩
        have h1 : t i < t k := by rw [hk]; linarith [hu.1, hs.1]
        have h2 : t k < t ((i : ℤ) + 1) := by rw [hk]; linarith [hv.2, hs.2]
        have := hcut.strictMono.lt_iff_lt.1 h1
        have := hcut.strictMono.lt_iff_lt.1 h2
        omega
      · have hper : t ((i : ℤ) + 1) ≤ t i + 1 := by
          rw [← hcut.t_add]
          exact hcut.strictMono.monotone (by have := hcut.pos; omega)
        have hu' : u = t i := by linarith [hu.1, hv.2, not_lt.1 hv1]
        have hv' : v = t ((i : ℤ) + 1) := by linarith [hu.1, hv.2, not_lt.1 hv1]
        have hb : y i u (b i + 2) = 0 := by
          rw [he', hv']
          exact hcut.stop i
        have ha : y i u (a i + 2) = 0 := by
          rw [hu']
          exact hcut.start i
        exact hab i (side_unique hyu ha hb)
    intro u hu v hv he
    have he' : y i u = y i v := by
      simpa [hproj u hu, hproj v hv] using congrArg Subtype.val he
    rcases lt_trichotomy u v with h' | h' | h'
    · exact absurd he' (key u hu v hv h')
    · exact h'
    · exact absurd he'.symm (key v hv u hu h')
  · intro r hr k
    simp only [hproj r (Ioo_subset_Icc_self hr)]
    exact hcut.pos_of_mem_Ioo i r hr k
  · simp only [hproj _ (left_mem_Icc.2 (hle i))]
    exact hcut.start i
  · simp only [hproj _ (right_mem_Icc.2 (hle i))]
    exact hcut.stop i
  · intro r hr
    simp only [hproj r hr]
    obtain ⟨_, e⟩ := hcut.lift i r hr
    exact e
  · rw [(hnext i hi).1, (hnext i hi).2]
    exact hcut.side_eq i
  · rw [(hnext i hi).1, (hnext i hi).2]
    exact hcut.side_ne i

/-- **Transverse curves without kinks are tight.**  A smooth closed curve which meets an edge,
crosses the edges transversally, makes no U-turn and does not return to a point without crossing
an edge in between is tight. -/
theorem IsSmooth.exists_isTightLoop_of_isEdgeTransverse {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {α : C(AddCircle (1 : ℝ), S)}
    (hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun s : ℝ => α (s : AddCircle (1 : ℝ)))
    (htr : lam.IsEdgeTransverse fun s : ℝ => α (s : AddCircle (1 : ℝ)))
    (hm : ∃ (s : ℝ) (e : E), α (s : AddCircle (1 : ℝ)) ∈ lam.edgeSet e)
    (hret : lam.HasNoReturn fun s : ℝ => α (s : AddCircle (1 : ℝ)))
    (hkink : ∀ u v : ℝ, u < v → v < u + 1 →
      (∀ s ∈ Ioo u v, ∀ e, α (s : AddCircle (1 : ℝ)) ∉ lam.edgeSet e) →
        α (u : AddCircle (1 : ℝ)) ≠ α (v : AddCircle (1 : ℝ))) :
    ∃ l, lam.IsTightLoop α l := by
  obtain ⟨m, t, f, a, b, y, hcut⟩ :=
    htr.exists_isCutStructure h hs (fun s => by simp) hm
  exact hcut.exists_isTightLoop hret hkink

end Surface.IdealTriangulation
