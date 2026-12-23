/-
One triangle in the windows of three families.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LensTop
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.OneTriangle
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.HatData
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.Proofs.WindowComparison

/-!
# The triangle in the windows of three families

Let three families cross one another in windows of disjoint bands, with a small triangle in each
window.  For paths near the complex structure every generic set of families of structures has one
for which the small triangles are the only triangle from the crossings of the first two families
there.

## Main result

* `RefinedNotions.OpenBookClass.exists_nhds_hasOneTriangle`
-/

open Set HeegaardFloer FloerAnalysis FurtherProofs.ContactClass
open scoped Topology ENNReal

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- **The triangle in the windows** is the only one, for some family of every generic set. -/
theorem exists_nhds_hasOneTriangle {N : MultiDiagram 3} (hk : N.k = 1)
    {G : Fin N.d → ℝ × ℝ → N.Surface} {w : Fin 3 → Fin N.d → ℝ → ℝ} {lo hi : ℝ}
    {τ : Fin 3 → Fin N.d → ℝ} {m : Fin N.k} (h : IsTripleWindow N.curve G w lo hi τ (N.w m))
    (hw : ∀ j k t y, t ∈ Ioo lo hi → |y| < 1 → G k (t, y) ≠ N.w j) {K : Fin N.d → Set N.Surface}
    (hK : HasWindowTriangles (toBasedMulti N) G lo hi τ K) (Δ : MultiAnalyticData N)
    {x : N.Generator 0 1} {θ : N.Generator 1 2} {v : N.Generator 0 2}
    (hx : x.1 = SymmetricProductSpace.mk fun k => N.curve 0 k (Circle.exp (τ 1 k)))
    (hθ : θ.1 = SymmetricProductSpace.mk fun k => N.curve 1 k (Circle.exp (τ 0 k)))
    (hv : v.1 = SymmetricProductSpace.mk fun k => N.curve 0 k (Circle.exp (τ 2 k))) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace N.Surface N.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
        (Δ.pairData 1 2 (by decide)).IsPath J₂ → (Δ.pairData 0 2 (by decide)).IsPath J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1)
            (range ∘ N.curve 2) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ L, P L ∧ HasOneTriangle m L x θ v := by
  have : CompactSpace N.Surface := N.isOfType.compactSpace
  have : Subsingleton (Fin N.k) := by rw [hk]; infer_instance
  obtain ⟨O, hO, hcount⟩ := IsTripleWindow.exists_nhds_ncard (N := toBasedMulti N) h hw hK
    (toBasedMultiData Δ) hx hθ hv
  refine ⟨O, hO, fun J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ P hP => ?_⟩
  obtain ⟨L, ⟨hPL, T, hL⟩, hone⟩ := hcount J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ (fun L => P L ∧
    ∃ T, IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2) Δ.marked
      Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T L) fun T hT => ⟨(hP T hT).1,
        (hP T hT).2.imp fun F hF => ⟨hF.1, hF.2.1, fun L hL => ⟨hF.2.2 L hL, T, L.2⟩⟩⟩
  have hfree : ∀ {v' : N.Generator 0 2} {ψ : N.TriClass x θ v'},
      IsTriangleMultiplicity (N.w m) ψ 0 → IsWFreeTriangle N.w ψ := fun hψ =>
    N.isWFreeTriangle_of_zero fun i => Subsingleton.elim m i ▸ hψ
  refine ⟨L, hPL, fun v' ψ hψ ⟨u, hu⟩ => Subtype.ext ?_,
    (congrArg ncard (ext fun u => exists_congr fun ψ =>
      ⟨fun h => ⟨hfree h.1, h.2⟩, fun h => ⟨(h.1 m 0).2 rfl, h.2⟩⟩)).trans hone⟩
  obtain ⟨f, hf, hf0, hnn, -⟩ := HS.exists_nonneg_domain_of_mem_moduli Δ hL (hfree hψ) hu
  rw [hx] at hf
  exact (h.eq_of_isTriangleDomain N.isCurveFamily_curve hf hnn (hf0 _ ⟨m, rfl⟩) v'.2.2).trans
    hv.symm

/-- **A choice with one triangle** for three families with windows, of which the last two meet in
lenses and one more point: near the complex structure there is one out of every generic set, with
the upper corners of the lenses as the top generator. -/
theorem exists_nhds_hasTriangleChoice [Fact (1 ≤ (3 : ℝ≥0∞))] {N : MultiDiagram 3} (hk : N.k = 1)
    (hadm : N.IsAdmissible) {G : Fin N.d → ℝ × ℝ → N.Surface} {w : Fin 3 → Fin N.d → ℝ → ℝ}
    {lo hi : ℝ} {τ : Fin 3 → Fin N.d → ℝ} {m : Fin N.k}
    (h : IsTripleWindow N.curve G w lo hi τ (N.w m))
    (hw : ∀ j k t y, t ∈ Ioo lo hi → |y| < 1 → G k (t, y) ≠ N.w j) {K : Fin N.d → Set N.Surface}
    (hK : HasWindowTriangles (toBasedMulti N) G lo hi τ K) {q : ℕ} {σ : Equiv.Perm (Fin N.d)}
    {μ : Fin N.d} {em : Fin q → Fin N.d} {H : Fin q → ℝ × ℝ → N.Surface}
    (hH : IsOnceCrossed (N.pair 1 2 (by decide)) σ μ em H)
    (htc : FurtherProofs.FloerNaturality.HasTopClass (N.pair 1 2 (by decide)) m)
    (Δ : MultiAnalyticData N)
    {x : N.Generator 0 1} {θ : N.Generator 1 2} {v : N.Generator 0 2}
    (hx : x.1 = SymmetricProductSpace.mk fun k => N.curve 0 k (Circle.exp (τ 1 k)))
    (hθ : θ.1 = SymmetricProductSpace.mk fun k => N.curve 1 k (Circle.exp (τ 0 k)))
    (hv : v.1 = SymmetricProductSpace.mk fun k => N.curve 0 k (Circle.exp (τ 2 k)))
    (hcorner : ∀ k, H k (0, 0) ∈ SymmetricProductSpace.points θ.1) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace N.Surface N.d)), ∀ J₁ ∈ O, ∀ J₃ ∈ O,
      (Δ.pairData 0 1 (by decide)).IsPath J₁ → (Δ.pairData 0 2 (by decide)).IsPath J₃ →
        HasTriangleChoice Δ m J₁ J₃ x θ v := by
  obtain ⟨O, hO, hcount⟩ := exists_nhds_hasOneTriangle hk h hw hK Δ hx hθ hv
  obtain ⟨V, hV, hsigned⟩ := exists_nhds_isSignedTop_upper (i := 0) hk hH hcorner m hadm htc Δ
    (by decide) (by decide)
  have htop := holdsForGenericPath_isTopGenerator_iff_upper hk hH hcorner m hadm htc Δ
  refine ⟨O, hO, fun J₁ h₁ J₃ h₃ p₁ p₃ P hP => ?_⟩
  have hgen := (hsigned.and_of_compactSpace htop).and_of_compactSpace hP
  obtain ⟨J₂, hJ₂, p₂, ⟨hs₂, ht₂⟩, hP₂⟩ :=
    (Δ.pairData 1 2 (by decide)).exists_generic_near_complexStructure hgen (Filter.inter_mem hV hO)
  obtain ⟨hreg, hs₂⟩ := hs₂ hJ₂.1
  exact ⟨J₂, hP₂, hreg, ht₂, hs₂, hcount J₁ h₁ J₂ hJ₂.2 J₃ h₃ p₁ p₂ p₃⟩

end RefinedNotions.OpenBookClass

end
