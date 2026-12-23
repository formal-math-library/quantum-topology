/-
Families of almost complex structures over the rectangles: the published notion and that of the
proofs agree.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSetting
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFamilyMono
import Canon.Lemmas.Links5.Proofs.RectangleClass
import Canon.Published5.RectangleFamily

/-!
# Families over rectangles

A published family of almost complex structures over the rectangles of all heights is a family of
the proofs, for some translations of the coordinates at the four vertices, whose marked points and
curves satisfy the conditions for nearly symmetric structures, and that agrees with families over
triangles for tall and for flat rectangles.  The neighbourhoods of the vertices are ends of strips
in the one notion and round discs in the other.

## Main results

* `Links5.isRectangleFamily_iff`: the two notions agree, but for the families over triangles.
* `Links5.isRectangleFamily_iff_isSmoothRectangleFamilies`: the same for the families of such
  families, with idle parameters.
-/

open Complex Metric Set FloerAnalysis
open HeegaardFloer hiding stripShift
open scoped Real Topology Manifold ContDiff

noncomputable section

namespace Links5

/-- The points of the rectangles which are no vertices. -/
theorem puncturedRectangles_eq : Published5.puncturedRectangles = rectangleDomain := by
  ext ⟨h, z⟩
  simp only [Published5.puncturedRectangles, rectangleDomain, rectangleCorners, fourthVertex_eq,
    coe_heightPoint_zero, mem_ofPred_eq, Set.mem_sdiff, mem_closedBall_zero_iff]

/-- The translation of the strip, as a map of the disc. -/
theorem moveDown_eq (h : ℝ) (z : ℂ) : Published5.moveDown h z = stripShift (-h) z := by
  simp [Published5.moveDown, stripShift, diskTranslationFun, neg_div]

/-! ### The ends of the rectangles -/

/-- The map of the disc which carries the vertex number `k` of the rectangle of height `h` to the
incoming end of the strip. -/
def toEnd (h : ℝ) : Fin 4 → ℂ → ℂ :=
  ![fun z => z, fun z => I * z, fun z => I * stripShift (-h) z, fun z => -z]

/-- The inverse map. -/
def fromEnd (h : ℝ) : Fin 4 → ℂ → ℂ :=
  ![fun w => w, fun w => -I * w, fun w => stripShift h (-I * w), fun w => -w]

/-- The maps are inverse to each other. -/
theorem fromEnd_toEnd (h : ℝ) (k : Fin 4) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    fromEnd h k (toEnd h k z) = z := by
  have h1 : ∀ w : ℂ, -I * (I * w) = w := fun w => by linear_combination -w * I_mul_I
  fin_cases k
  · rfl
  · exact h1 z
  · show stripShift h (-I * (I * stripShift (-h) z)) = z
    rw [h1]
    simpa using stripShift_neg_stripShift (-h) hz
  · exact neg_neg z

/-- The vertices go to the end. -/
theorem toEnd_rectangleCorner (h : ℝ) (k : Fin 4) : toEnd h k (rectangleCorner h k) = -I := by
  fin_cases k
  · rfl
  · exact mul_neg_one I
  · show I * stripShift (-h) (rectangleCorner h 2) = -I
    rw [stripShift_neg_rectangleCorner, mul_neg_one]
  · rfl

/-- The disc goes to the disc. -/
theorem norm_toEnd_le (h : ℝ) (k : Fin 4) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖toEnd h k z‖ ≤ 1 := by
  fin_cases k
  · exact hz
  · simpa [toEnd] using hz
  · simpa [toEnd] using norm_stripShift_le (-h) hz
  · simpa [toEnd] using hz

/-- The maps are continuous in the height and the point. -/
theorem continuousOn_toEnd (k : Fin 4) :
    ContinuousOn (fun p : ℝ × ℂ => toEnd p.1 k p.2) (univ ×ˢ closedBall 0 1) := by
  fin_cases k
  · exact continuousOn_snd
  · exact continuousOn_const.mul continuousOn_snd
  · exact continuousOn_const.mul (ContinuousOn.comp (g := fun q : ℝ × ℂ => stripShift q.1 q.2)
      (f := fun p : ℝ × ℂ => (-p.1, p.2)) contDiffOn_stripShift_prod.continuousOn (by fun_prop)
      fun p hp => ⟨mem_univ _, hp.2⟩)
  · exact continuousOn_snd.neg

/-- The inverse maps are continuous in the height and the point. -/
theorem continuousOn_fromEnd (k : Fin 4) :
    ContinuousOn (fun p : ℝ × ℂ => fromEnd p.1 k p.2) (univ ×ˢ closedBall 0 1) := by
  fin_cases k
  · exact continuousOn_snd
  · exact continuousOn_const.mul continuousOn_snd
  · exact ContinuousOn.comp (g := fun q : ℝ × ℂ => stripShift q.1 q.2)
      (f := fun p : ℝ × ℂ => (p.1, -I * p.2)) contDiffOn_stripShift_prod.continuousOn (by fun_prop)
      fun p hp => ⟨mem_univ _, by simpa using hp.2⟩
  · exact continuousOn_snd.neg

/-- Near a vertex the points are in a given end, uniformly on compact sets of heights. -/
theorem exists_radius_toEnd {K : Set ℝ} (hK : IsCompact K) (T : ℝ) (k : Fin 4) :
    ∃ ε > 0, ∀ h ∈ K, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖z - rectangleCorner h k‖ < ε →
      toEnd h k z ∈ incomingEnd T := by
  obtain ⟨ε, hε, h⟩ := exists_radius_of_eq (φ := fun p => toEnd p.1 k p.2)
    (v := fun h => rectangleCorner h k) hK
    ((continuousOn_toEnd k).mono (prod_mono_left (subset_univ K)))
    (fun h _ => norm_rectangleCorner_le h k) (fun h _ => toEnd_rectangleCorner h k)
    (lt_min one_pos (Real.exp_pos (-(π * T))))
  refine ⟨ε, hε, fun R hR z hz hd => ?_⟩
  have h1 := h R hR z hz hd
  rw [sub_neg_eq_add] at h1
  exact mem_incomingEnd_of_norm_lt (h1.trans_le (min_le_left _ _)) (h1.trans_le (min_le_right _ _))

/-- The points of a far end are near the vertex, uniformly on compact sets of heights. -/
theorem exists_end_fromEnd {K : Set ℝ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) (k : Fin 4) :
    ∃ T : ℝ, ∀ h ∈ K, ∀ z : ℂ, ‖z‖ ≤ 1 → toEnd h k z ∈ incomingEnd T →
      ‖z - rectangleCorner h k‖ < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_radius_of_eq (φ := fun p => fromEnd p.1 k p.2 - rectangleCorner p.1 k)
    (v := fun _ => -I) (c := 0) hK
    (((continuousOn_fromEnd k).mono (prod_mono_left (subset_univ K))).sub
      ((contDiff_rectangleCorner k).continuous.comp continuous_fst).continuousOn)
    (fun h _ => by simp) (fun h _ => sub_eq_zero.2 (by
      rw [← toEnd_rectangleCorner h k, fromEnd_toEnd h k (norm_rectangleCorner_le h k)])) hε
  refine ⟨Real.log (2 / δ) / π, fun R hR z hz hd => ?_⟩
  have hw := norm_toEnd_le R k hz
  have h1 := h R hR (toEnd R k z) hw (by
    have h2 : ‖1 + I * toEnd R k z‖ ≤ 2 := (norm_add_le _ _).trans (by
      rw [norm_one, norm_mul, norm_I, one_mul]
      linarith)
    have h3 := lt_of_lt_of_le hd h2
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.exp_log (by positivity),
      show (1 : ℂ) - I * toEnd R k z = -I * (toEnd R k z - -I) by linear_combination I_mul_I,
      norm_mul, norm_neg, norm_I, one_mul, div_mul_eq_mul_div, div_lt_iff₀ hδ] at h3
    linarith)
  rwa [fromEnd_toEnd R k hz, sub_zero] at h1

/-- A property holds in the ends at the vertices, uniformly near each height, exactly when it holds
on discs about the vertices, of one radius for the heights of a compact interval. -/
theorem forall_toEnd_iff {Q : ℝ → Fin 4 → ℂ → Prop} :
    (∀ h₀ > 0, ∃ T, ∀ᶠ h in 𝓝 h₀, ∀ z, (h, z) ∈ rectangleDomain → ∀ k,
      toEnd h k z ∈ incomingEnd T → Q h k z) ↔
    ∀ a b : ℝ, 0 < a → ∃ ε > 0, ∀ h ∈ Icc a b, ∀ (k : Fin 4) (z : ℂ),
      (h, z) ∈ rectangleDomain → ‖z - rectangleCorner h k‖ < ε → Q h k z := by
  have hnorm : ∀ {h : ℝ} {z : ℂ}, (h, z) ∈ rectangleDomain → ‖z‖ ≤ 1 := fun hz =>
    mem_closedBall_zero_iff.1 hz.2.1
  constructor
  · intro H a b ha
    obtain ⟨T, hT⟩ : ∃ T, ∀ h ∈ Icc a b, ∀ z, (h, z) ∈ rectangleDomain → ∀ k,
        toEnd h k z ∈ incomingEnd T → Q h k z := by
      refine isCompact_Icc.induction_on (p := fun s => ∃ T, ∀ h ∈ s, ∀ z, (h, z) ∈ rectangleDomain →
        ∀ k, toEnd h k z ∈ incomingEnd T → Q h k z) ⟨0, by simp⟩
        (fun s t hst ⟨T, h⟩ => ⟨T, fun R hR => h R (hst hR)⟩) ?_ ?_
      · rintro s t ⟨T₁, h₁⟩ ⟨T₂, h₂⟩
        refine ⟨max T₁ T₂, fun R hR z hz k hk => ?_⟩
        rcases hR with hR | hR
        · exact h₁ R hR z hz k (incomingEnd_antitone (le_max_left _ _) hk)
        · exact h₂ R hR z hz k (incomingEnd_antitone (le_max_right _ _) hk)
      · intro h₀ hh₀
        obtain ⟨T, hT⟩ := H h₀ (ha.trans_le hh₀.1)
        exact ⟨_, mem_nhdsWithin_of_mem_nhds hT, T, fun R hR => hR⟩
    choose ε hε h using exists_radius_toEnd (isCompact_Icc (a := a) (b := b)) T
    refine ⟨Finset.univ.inf' Finset.univ_nonempty ε, (Finset.lt_inf'_iff _).2 fun k _ => hε k,
      fun R hR k z hz hd => hT R hR z hz k (h k R hR z (hnorm hz) (hd.trans_le ?_))⟩
    exact Finset.inf'_le ε (Finset.mem_univ k)
  · intro H h₀ hh₀
    obtain ⟨ε, hε, h⟩ := H (h₀ / 2) (2 * h₀) (half_pos hh₀)
    choose T hT using exists_end_fromEnd (isCompact_Icc (a := h₀ / 2) (b := 2 * h₀)) hε
    refine ⟨Finset.univ.sup' Finset.univ_nonempty T, ?_⟩
    filter_upwards [Icc_mem_nhds (show h₀ / 2 < h₀ by linarith) (show h₀ < 2 * h₀ by linarith)]
      with R hR z hz k hk
    exact h R hR k z hz (hT k R hR z (hnorm hz)
      (incomingEnd_antitone (Finset.le_sup' T (Finset.mem_univ k)) hk))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a : Fin 4 → Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J : ℝ → ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

variable (a B V g P K J) in
/-- What is asked of a published family over rectangles and of no family of the proofs: the marked
points meet every region, and for tall and for flat rectangles the family is put together from the
families `K` over triangles. -/
def AgreesWithTriangles : Prop :=
  MeetsEveryRegion (Fin.append (a 0) (a 1)) (Fin.append (a 2) (a 3)) B ∧
    (∀ i j l, i < j → j < l →
      ∃ T, IsTriangleFamily (a i) (a j) (a l) B V g (P i j) (P j l) (P i l) T (K i j l)) ∧
    (∃ T, ∀ᶠ h in Filter.atTop, ∀ z, (h, z) ∈ Published5.puncturedRectangles →
      (Published5.moveDown h z ∈ incomingEnd T → J h z = K 0 1 2 z) ∧
      (z ∈ outgoingEnd T → J h z = K 0 2 3 (Published5.moveDown h z))) ∧
    ∃ T, ∀ᶠ h in 𝓝[>] 0, ∀ z, (h, z) ∈ Published5.puncturedRectangles →
      (I * z ∈ incomingEnd T →
        J h z = K 1 2 3 (Published5.moveDown (-Published5.dualHeight h) (I * z))) ∧
      (Published5.moveDown (-Published5.dualHeight h) (I * z) ∈ outgoingEnd T → J h z = K 0 1 3 z)

/-- **A published family over rectangles is one of the proofs**, for some translations of the
coordinates at the vertices, that agrees with families over triangles; the marked points and the
curves satisfy the conditions for nearly symmetric structures. -/
theorem isRectangleFamily_iff :
    Published5.IsRectangleFamily a B V g P K J ↔ AgreesWithTriangles a B V g P K J ∧
      (∀ i j, IsNearlySymmetric.Data SymmetricProductSpace.mk (a i) (a j) B V g) ∧
        ∃ σ, IsMovedRectangleFamily V g ![P 0 1, P 1 2, P 2 3, P 0 3] σ fun p => J p.1 p.2 := by
  have key : ∀ (σ : Fin 4 → ℝ → ℝ) (h : ℝ) (z : ℂ) (T : ℝ),
      ((z ∈ incomingEnd T → J h z = P 0 1 (Published5.endCoordinate (σ 0 h) z)) ∧
        (I * z ∈ incomingEnd T → J h z = P 1 2 (Published5.endCoordinate (σ 1 h) (I * z))) ∧
        (Published5.vertexTurn h z ∈ incomingEnd T →
          J h z = P 2 3 (Published5.endCoordinate (σ 2 h) (Published5.vertexTurn h z))) ∧
        (-z ∈ incomingEnd T → J h z = P 0 3 (1 - Published5.endCoordinate (σ 3 h) (-z)))) ↔
      ∀ k, toEnd h k z ∈ incomingEnd T →
        J h z = (![P 0 1, P 1 2, P 2 3, P 0 3] : Fin 4 → _) k (movedAbscissa σ h k z) := by
    intro σ h z T
    rw [Published5.vertexTurn, moveDown_eq]
    refine ⟨fun ⟨h0, h1, h2, h3⟩ k => ?_, fun H => ⟨H 0, H 1, H 2, H 3⟩⟩
    fin_cases k
    exacts [h0, h1, h2, h3]
  constructor
  · rintro ⟨hB, hs, hn, ⟨σ, hσ, hc⟩, hK, ht, hf⟩
    refine ⟨⟨hB, hK, ht, hf⟩, ?_⟩
    rw [puncturedRectangles_eq] at hs hn hc
    simp only [key] at hc
    have h0 : ((1 : ℝ), (0 : ℂ)) ∈ rectangleDomain := by
      refine ⟨one_pos, by simp, fun h => ?_⟩
      simp only [rectangleCorners, mem_insert_iff, mem_singleton_iff] at h
      rcases h with h | h | h | h <;> simpa [(heightPoint_spec _).1] using congrArg norm h
    exact ⟨fun i j => (hn _ h0 i j).1, σ, hs, fun p hp => (hn p hp 0 0).2, hσ,
      forall_toEnd_iff.1 hc⟩
  · rintro ⟨⟨hB, hK, ht, hf⟩, hd, σ, hs, hn, hσ, hc⟩
    refine ⟨hB, ?_, ?_, ⟨σ, hσ, ?_⟩, hK, ht, hf⟩ <;> rw [puncturedRectangles_eq]
    · exact hs
    · exact fun p hp i j => ⟨hd i j, hn p hp⟩
    · simp only [key]
      exact forall_toEnd_iff.2 hc

/-- It is also a smooth family of families of the proofs, whatever the number of idle parameters. -/
theorem isRectangleFamily_iff_isSmoothRectangleFamilies (m : ℕ) :
    Published5.IsRectangleFamily a B V g P K J ↔ AgreesWithTriangles a B V g P K J ∧
      (∀ i j, IsNearlySymmetric.Data SymmetricProductSpace.mk (a i) (a j) B V g) ∧
        ∃ σ, IsSmoothRectangleFamilies V g ![P 0 1, P 1 2, P 2 3, P 0 3] σ
          (univ : Set (EuclideanSpace ℝ (Fin m))) fun _ p => J p.1 p.2 :=
  isRectangleFamily_iff.trans <| and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun _ => ⟨fun h => h.isSmoothRectangleFamilies m, fun h => h.1 0 (mem_univ _)⟩

end Links5
