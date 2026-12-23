/-
A slide of a turn is cut into short parts.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StarClass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnSlides
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedLift

/-!
# The parts of a slide

In two parts of the closed way of a turn, a line of a generator slides in a neck. We cut such a
slide into short parts. The lines move slowly along each part, so they are the surface of solutions
of the equations.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_slideParts`
-/

open Filter FloerAnalysis HeegaardFloer Manifold MonopoleFloer SeibergWitten.VortexSurface Set
open FurtherProofs.MonopoleKnot SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hD : IsPlugDiagram E.upper E.lower c T) (hz : c.symm 0 = E.basepoint)
  {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  {m : Y → Fin 3 → ℝ} (hm1 : ∀ y, m y ⬝ᵥ m y = 1) (x : E.spinGenerators s)
  {y : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} (hy : ∀ j, P j (y j) ∈ points x.1.1)
  (j : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) (i : Fin 2)

include hD hz hF hcl hwind hv hw hA hm1 hy

/-- **The parts of the slide** `i` of a turn, and the surfaces of the lines along them. -/
theorem exists_holds_slideParts {δ₁ η₁ : ℝ} (hδ₁ : 0 < δ₁) (hη₁ : 0 < η₁) :
    HoldsWithScale F w A P ν ε δ fun {_ d _ _ _} σ η N =>
      letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ Z₀ Z₁ μ Θ K K',
        N.IsStill η y Z₀ → N.IsStill η (Function.update y j (y j + w)) Z₁ →
        N.IsTurnWay x.1.1 y j μ G₀ Z₀ Z₁ Θ K K' → ∀ k : ℕ, k < T →
        let S := turnSlide w (y j + w) i d
        let K₁ := turnPart K i
        let n' (p : ℂ × ℝ) : Y := N.neck j (p.1 + S.curve (0, p.2), p.2)
        ∃ Z ζ Γ, ζ ∈ Ioc 0 (1 / 4) ∧ MapsTo n' (lineBox S.first S.last ζ) (N.handle j).target ∧
          IsSlidingLine K₁ (Θ i.succ) Z n' S.first S.last ζ ∧
          IsSpeedFamily K₁ (Θ i.succ) Z n' S.first S.last ζ Γ ∧
          ∀ κ > 0, ∃ (M : ℕ) (t : ℕ → ℝ) (R : ∀ q : Fin M, N.SolvableSurface (K₁ 0).isFrame
              (fun y => (K₁ 0).vector (m y) y) (K₁ (t (q + 1))) (K₁ (t q)) k k 0 δ₁ η₁),
            t 0 = 0 ∧ t M = 1 ∧ (∀ q, t q ∈ Icc (0 : ℝ) 1) ∧ ∀ q : Fin M, |t (q + 1) - t q| ≤ κ ∧
              (R q).IsSliding Γ (Θ i.succ)
                (fun u => t q + (t (q + 1) - t q) * Real.smoothTransition (-u)) (![0, 1] i) x.1.1
                (![Function.update y j (y j + w), y] i) σ.bound ∧ (R q).HasTimes ∧
              (R q).HasRoom σ := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have hsurf := exists_solvableSurface_slide hD hF hcl hv hwind hA hw (x := x.1.1)
    ⟨x.1.2.2, x.1.2.1⟩ (x' := ![Function.update y j (y j + w), y] i)
    (by fin_cases i; exacts [hA.mem_points_update hy j, hy]) hδ₁ hη₁ j fun d =>
      turnSlide w (y j + w) i d
  refine hsurf.mono fun {n d H μ' B} σ η N h G G₀ Q hG hQ hQs Z₀ Z₁ μ Θ K K' hZ₀ hZ₁ hK k hk => ?_
  obtain ⟨u₀, hu₀, hu0, hu, hclass⟩ := hG.exists_vectorField hQs hz
  obtain ⟨Z, ζ, Γ, hζ, hn, hZ, hΓ, κ₀, hκ₀, hsurf⟩ := h u₀ hu₀ hu0 (hu ▸ hG.isFitting) (hclass x)
    (![Z₁, Z₀] i) (by fin_cases i; exacts [hZ₁, hZ₀]) k hk (Θ i.succ) (turnPart K i) (hK.isSlide i)
    (fun t _ => hK.isVariant_slide i t) (![0, 1] i) (by fin_cases i <;> simp) (hK.isStillAt i)
    (fun y => (turnPart K i 0).vector (m y) y) ((ExactField.direction_eq hm1).trans
      (hQ.symm.trans hu.symm))
  refine ⟨Z, ζ, Γ, hζ, hn, hZ, hΓ, fun κ hκ => ?_⟩
  -- the bounds of the clock
  have hσ : HasCompactSupport (deriv Real.smoothTransition) :=
    .intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht => by
      obtain h | h := not_and_or.1 ht
      · exact Real.deriv_smoothTransition_of_nonpos (not_le.1 h).le
      · exact Real.deriv_smoothTransition_of_one_le (not_le.1 h).le
  have hσ1 : ContDiff ℝ ∞ (deriv Real.smoothTransition) := Real.smoothTransition.contDiff.deriv'
  obtain ⟨D, hD⟩ := hσ.deriv.exists_bound_of_continuous (hσ1.continuous_deriv (by simp))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  -- the number of the parts
  obtain ⟨M, hM⟩ := exists_nat_gt (max (1 / κ) (max (2 / κ₀) (D / κ₀)))
  simp only [max_lt_iff] at hM
  have hM0 : (0 : ℝ) < M := (by positivity : 0 < 1 / κ).trans hM.1
  let t (q : ℕ) : ℝ := min 1 (q / M)
  have ht (q : ℕ) : t q ∈ Icc (0 : ℝ) 1 := ⟨by positivity, min_le_left ..⟩
  have htM (q : ℕ) (hq : q ≤ M) : t q = q / M :=
    min_eq_right (div_le_one_of_le₀ (by exact_mod_cast hq) hM0.le)
  have ht' (q : Fin M) : t (q + 1) - t q = 1 / M := by
    rw [htM _ q.2.le, htM _ q.2]
    push_cast
    ring
  have hc' (q : Fin M) : ∃ R : N.SolvableSurface (turnPart K i 0).isFrame
      (fun y => (turnPart K i 0).vector (m y) y) (turnPart K i (t (q + 1))) (turnPart K i (t q)) k k
      0 δ₁ η₁, R.IsSliding Γ (Θ i.succ)
        (fun u => t q + (t (q + 1) - t q) * Real.smoothTransition (-u)) (![0, 1] i) x.1.1
        (![Function.update y j (y j + w), y] i) σ.bound ∧ R.HasTimes ∧ R.HasRoom σ := by
    have h1 : deriv (fun u => t q + (t (q + 1) - t q) * Real.smoothTransition (-u)) =
        fun u => -(1 / M * deriv Real.smoothTransition (-u)) := funext fun u => by
      rw [deriv_const_add', deriv_const_mul_field, deriv_comp_neg, ht', mul_neg]
    have h2 (u : ℝ) : deriv (fun u => -(1 / M * deriv Real.smoothTransition (-u))) u =
        1 / M * deriv (deriv Real.smoothTransition) (-u) := by
      rw [deriv.fun_neg, deriv_const_mul_field, deriv_comp_neg (deriv Real.smoothTransition),
        mul_neg, neg_neg]
    have h3 (u : ℝ) := Real.smoothTransition.nonneg u
    have h4 (u : ℝ) := Real.smoothTransition.le_one u
    have h5 : 2 / M ≤ κ₀ := (div_le_comm₀ hM0 hκ₀).2 hM.2.1.le
    obtain ⟨R, hR, hRt, -, hRr⟩ := hsurf
      (fun u => t q + (t (q + 1) - t q) * Real.smoothTransition (-u)) (t (q + 1)) (t q)
      (contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_neg)))
      ((eventually_le_atBot (-1)).mono fun u hu => by
        rw [Real.smoothTransition.one_of_one_le (by linarith)]
        ring)
      ((eventually_ge_atTop 0).mono fun u hu => by
        rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
        ring)
      fun u => by
        refine ⟨?_, ?_, ?_⟩
        · have h6 := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem (ht q) (ht (q + 1)) ⟨h3 (-u), h4 (-u)⟩
          rwa [smul_eq_mul, mul_comm] at h6
        · rw [h1, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / M),
            abs_of_nonneg (Real.deriv_smoothTransition_nonneg _)]
          exact (mul_le_mul_of_nonneg_left (Real.deriv_smoothTransition_le_two _)
            (by positivity)).trans (by rwa [one_div_mul_eq_div])
        · rw [h1, h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / M)]
          exact (mul_le_mul_of_nonneg_left (hD _) (by positivity)).trans
            (by rw [one_div_mul_eq_div]; exact (div_le_comm₀ hM0 hκ₀).2 hM.2.2.le)
    refine ⟨R, hR, hRt fun u => ?_, hRr⟩
    rw [show t q + (t (q + 1) - t q) * Real.smoothTransition (-u) - t (q + 1) =
      -((t (q + 1) - t q) * (1 - Real.smoothTransition (-u))) by ring, ht', abs_neg, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / M), abs_of_nonneg (sub_nonneg.2 (h4 _))]
    exact (mul_le_mul_of_nonneg_left (by linarith [h3 (-u)] : _ ≤ (2 : ℝ)) (by positivity)).trans
      (by rwa [one_div_mul_eq_div])
  choose R hR using hc'
  exact ⟨M, t, R, by simp [t], by rw [htM M le_rfl, div_self hM0.ne'], ht, fun q => ⟨by
    rw [ht', abs_of_pos (by positivity), div_le_comm₀ hM0 hκ]
    exact hM.1.le, hR q⟩⟩

end SeibergWitten.HeegaardPlug
