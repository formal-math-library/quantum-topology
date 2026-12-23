/-
One representative over a path of families over the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.NearlySymmetric
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Settle
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyFamily
import Canon.Lemmas.FurtherNotions.UnbrokenTriangles.ExactPath

/-!
# One representative over a path of families

Two families of structures over the triangle with the same paths at the vertices are joined by a
path of such families.  They all agree near the vertices, so that a representative for the first
family is one for the whole path.

## Main results

* `Supplements.TriangleRatio.isContinuousTriangleFamily_of_still`: the representative.
* `Supplements.TriangleRatio.exists_family_path`: the path.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis
open FarFloer.Signs (IsTamedTriangleFamily)
open FarFloer.ContactIndependence (IsOverTriangle IsContinuousTriangleFamily HasUniformStructure
  cornerPoint cornerRep frameStructure)

noncomputable section

namespace Supplements.TriangleRatio

/-- Points late in the strip, or late at the middle corner, are in the ends of the triangle. -/
theorem exists_forall_mem_ends (T : ℝ) : ∃ R : ℝ, ∀ q ∈ HeegaardFloer.strip,
    (R ≤ |q.2| → stripPoint q ∈ puncturedTriangle ∧
      (stripPoint q ∈ incomingEnd T ∨ stripPoint q ∈ outgoingEnd T)) ∧
    (q.2 ≤ -R → stripPoint (cornerPoint q) ∈ puncturedTriangle ∧
      Complex.I * stripPoint (cornerPoint q) ∈ incomingEnd T) := by
  refine ⟨|T| + 1, fun q hq => ?_⟩
  have hT := abs_nonneg T
  have hT' := le_abs_self T
  have hre : ((q.1 : ℂ) + q.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hq.1
  have hin : q.2 < -T → stripPoint q ∈ incomingEnd T := fun h => by
    rw [Orientation.stripPoint_eq_stripMap]
    exact stripMap_mem_incomingEnd hre (by simpa using h)
  have hout : T < q.2 → stripPoint q ∈ outgoingEnd T := fun h => by
    rw [Orientation.stripPoint_eq_stripMap]
    exact stripMap_mem_outgoingEnd hre (by simpa using h)
  refine ⟨fun h => ⟨FarFloer.Signs.continuousOn_stripPoint_triangle.2 ⟨hq, fun h0 => ?_⟩, ?_⟩,
    fun h => ⟨FarFloer.Signs.continuousOn_stripPoint_triangle.2
      (FarFloer.Signs.cornerPoint_mem hq (by linarith)).1, ?_⟩⟩
  · rw [mem_singleton_iff.1 h0] at h
    simp at h
    linarith
  · rcases le_total 0 q.2 with h0 | h0
    · exact .inr (hout (by rw [abs_of_nonneg h0] at h; linarith))
    · exact .inl (hin (by rw [abs_of_nonpos h0] at h; linarith))
  · have hq0 : q.2 < 0 := by linarith
    rw [FarFloer.Signs.stripPoint_eq_of_halfPlanePoint
      (FarFloer.ContactIndependence.add_one_ne_zero hq0)
      (FarFloer.ContactIndependence.halfPlanePoint_cornerPoint hq0), ← mul_assoc, mul_neg,
      Complex.I_mul_I, neg_neg, one_mul]
    exact hin (by linarith)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v} {r : StripRep d X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {R : ℝ}

/-- **A path that stands still at the vertices.**  If the structures `H τ` agree with the tamed
family `K` beyond the time `R` of the three ends, then a representative for `K` is one,
continuously, for the whole path. -/
theorem isContinuousTriangleFamily_of_still (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hr : IsOverTriangle r K ψ) (h : ∀ τ, ∀ q ∈ HeegaardFloer.strip,
      (R ≤ |q.2| → H τ (stripPoint q) = K (stripPoint q)) ∧
      (q.2 ≤ -R → H τ (stripPoint (cornerPoint q)) = K (stripPoint (cornerPoint q)))) :
    (∀ τ, IsOverTriangle r (H τ) ψ) ∧ IsContinuousTriangleFamily (fun _ => r) H x y v := by
  have hfs : ∀ {τ : ℝ} {p : ℝ × ℝ}, H τ (stripPoint p) = K (stripPoint p) →
      frameStructure r (H τ) p = frameStructure r K p := fun h => by
    unfold frameStructure
    rw [h]
  have hpot : ∀ (τ : ℝ), ∀ q ∈ HeegaardFloer.strip, R ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 →
      (cornerRep r (H τ)).potential q = (cornerRep r K).potential q := fun τ q hq hR => by
    show (FarFloer.ContactIndependence.scaleBy _ (frameStructure r (H τ) (cornerPoint q))).comp _ =
      (FarFloer.ContactIndependence.scaleBy _ (frameStructure r K (cornerPoint q))).comp _
    rw [hfs ((h τ q hq).2 (by simp at hR; linarith))]
  have hset : ∀ {e : ℝ × ℝ → ℝ × ℝ} {σ : ℤˣ}, (∀ τ, ∀ q ∈ HeegaardFloer.strip,
      R ≤ ((σ : ℤ) : ℝ) * q.2 → H τ (stripPoint (e q)) = K (stripPoint (e q))) →
      HasUniformStructure (fun _ => r) (fun _ => K) e σ →
        HasUniformStructure (fun _ => r) H e σ := fun he hu ε hε => by
    obtain ⟨R₁, hR₁⟩ := hu ε hε
    refine ⟨max R₁ R, fun τ hτ s hs t t' ht ht' => ?_⟩
    rw [max_le_iff] at ht ht'
    rw [hfs (he τ (s, t) ⟨hs, mem_univ _⟩ ht.2), hfs (he τ (s, t') ⟨hs, mem_univ _⟩ ht'.2)]
    exact hR₁ τ hτ s hs t t' ht.1 ht'.1
  obtain ⟨c₁, c₂, cx, cv, cy, cx', cv', cy'⟩ := hK.isContinuousTriangleFamily_const hr
  obtain ⟨h₁, h₂, h₃, h₄, h₅, hx, hv, hy⟩ := hr
  refine ⟨fun τ => ⟨h₁, h₂, h₃, h₄, h₅, hx, hv, Continuation.hasEnd_congr_late hy (T₀ := R)
    fun q hq hR => ⟨rfl, rfl, hpot τ q hq hR⟩⟩, c₁, c₂, cx, cv, fun ε hε => ?_,
    hset (fun τ q hq hR => (h τ q hq).1 ?_) cx', hset (fun τ q hq hR => (h τ q hq).1 ?_) cv',
    hset (fun τ q hq hR => (h τ q hq).2 ?_) cy'⟩
  · obtain ⟨R₁, hR₁⟩ := cy ε hε
    refine ⟨max R₁ R, fun τ hτ s hs t t' ht ht' => ?_⟩
    rw [max_le_iff] at ht ht'
    rw [hpot τ (s, t) ⟨hs, mem_univ _⟩ ht.2, hpot τ (s, t') ⟨hs, mem_univ _⟩ ht'.2]
    exact hR₁ τ hτ s hs t t' ht.1 ht'.1
  · simp at hR
    linarith [neg_le_abs q.2]
  · simp at hR
    linarith [le_abs_self q.2]
  · simp at hR
    linarith

/-- **One representative over a path of families.**  Two families of structures with the same paths
at the vertices are joined by a path of such families, and a representative for the first is one,
continuously, for the whole path. -/
theorem exists_family_path {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {T T' : ℝ}
    {K K' : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
    (hK' : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac T' K')
    {x y v : SymmetricProductSpace D.Surface D.d}
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    {r : StripRep D.d (SymmetricProductSpace D.Surface D.d)} (hr : IsOverTriangle r K ψ) :
    ∃ H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      H 0 = K ∧ H 1 = K' ∧ Continuous H ∧
      (∀ τ, (∃ R, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac R (H τ)) ∧ IsOverTriangle r (H τ) ψ) ∧
      IsContinuousTriangleFamily (fun _ => r) H x y v := by
  classical
  obtain ⟨J, m, Y, δ, h, O, hP, -, hJ₀, hJ₁⟩ := TriangleHomotopy.exists_isPerturbation
    isCompact_empty (empty_disjoint _) hK hK'
  let F := TriangleHomotopy.member J Y h 0
  let H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    fun τ => if τ = 0 then K else if τ = 1 then K' else F τ
  have he : ∀ τ, EqOn (F τ) (H τ) puncturedTriangle := fun τ => by
    simp only [H]
    split_ifs with h0 h1
    · rw [h0, show F 0 = J 0 from hP.member_eq_of_notMem 0 (by simp)]
      exact hJ₀
    · rw [h1, show F 1 = J 1 from hP.member_eq_of_notMem 0 (by simp)]
      exact hJ₁
    · exact fun _ _ => rfl
  have hH : ∀ τ, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac (max T T') (H τ) := fun τ =>
    FurtherNotions.UnbrokenTriangles.isTriangleFamily_congr Δ (J := ![Jab, Jbc, Jac])
      (hP.isTriangleFamily_member 0 τ) (he τ)
  have hc : Continuous H := SeparationQuotient.isInducing_mk.continuous_iff.2
    ((SeparationQuotient.continuous_mk.comp (hP.continuous_member.comp
      (continuous_const.prodMk continuous_id))).congr fun τ => SeparationQuotient.mk_eq_mk.2
        (FurtherNotions.UnbrokenTriangles.inseparable_of_eqOn (he τ)))
  obtain ⟨R, hR⟩ := exists_forall_mem_ends (max T T')
  have hends := fun τ => (hH τ).eq_on_ends (hK.mono (le_max_left T T'))
  obtain ⟨h₁, h₂⟩ := isContinuousTriangleFamily_of_still
    (FarFloer.Signs.isTamedTriangleFamily_of_isTriangleFamily (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
      (fun c => (D.curve_isSmoothEmbedding i c).contMDiff.comp contMDiff_circleExp)
      (fun c => (D.curve_isSmoothEmbedding j c).contMDiff.comp contMDiff_circleExp)
      (fun c => (D.curve_isSmoothEmbedding l c).contMDiff.comp contMDiff_circleExp) hK) hr
    fun τ q hq => ⟨fun hqR => hends τ _ ((hR q hq).1 hqR).1 (((hR q hq).1 hqR).2.imp_right .inr),
      fun hqR => hends τ _ ((hR q hq).2 hqR).1 (.inr (.inl ((hR q hq).2 hqR).2))⟩
  exact ⟨H, if_pos rfl, by simp [H], hc, fun τ => ⟨⟨_, hH τ⟩, h₁ τ⟩, h₂⟩

end Supplements.TriangleRatio

end
