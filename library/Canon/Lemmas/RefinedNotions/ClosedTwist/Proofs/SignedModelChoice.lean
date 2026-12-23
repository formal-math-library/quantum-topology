/-
The choices for the second map of the surgery triangle with absolute signs.
-/
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.LargeGroups
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.ModelChoice
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.SignedChoice
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.FactorChanges
import Canon.Lemmas.RefinedNotions.SignedTriangle.Proofs.MeridianMaps
import Canon.Lemmas.RefinedNotions.SignedTriangle.Proofs.SurgeryMaps

/-!
# Signed choices exist

Let `Z` be given by surgery on a knot of infinite order in `Y`, and `R` by surgery on the dual knot,
and let maps to the circle agree on the three manifolds off the knots, up to exponentials of real
functions.  If the value of the first Chern class is large against the genus of the fibres in `R`,
the groups of its structures in `R` vanish, also over the integers.  So there are choices for the
two-handle from `Y` to `Z` turned around for which its map between the structures with this value is
bijective on homology.

## Main results

* `RefinedNotions.ClosedTwist.exists_turnedChoice_of_model`: the choices in a quadruple.
* `RefinedNotions.ClosedTwist.exists_turnedChoice`: the choices for a two-handle.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.TwoHandle
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open RefinedNotions.SignedNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.ClosedTwist

variable {Y Z R : BasedThreeManifold} {C : Knot.Link (𝓡 3) Y.carrier 1} {S : Knot.Tube C}
  {E : DualTube Y Z S} {D : DualTube Z R E.tube} {f : Y.carrier → ℂ} {f' : Z.carrier → ℂ}
  {v : Z.carrier → ℝ} (hv : ContinuousOn v (range (E.knot 0))ᶜ)
  (hff' : ∀ z ∉ range (E.knot 0), f' z = f (E.toBase z) * Complex.exp (v z * Complex.I))
  {θ : R.carrier → ℂ} {u : R.carrier → ℝ} (hu : ContinuousOn u (range (D.knot 0))ᶜ)
  (hfθ : ∀ x ∉ range (D.knot 0), θ x = f (E.toBase (D.toBase x)) * Complex.exp (u x * Complex.I))

include hv hff' hu hfθ

/-- **The maps to the circle on the surface**: where the surfaces in `R`, `Z` and `Y` correspond off
the knots, so do the maps, up to exponentials of real functions. -/
theorem exists_surfaceAngles {A : Type*} [TopologicalSpace A] {i₁ : A → R.carrier}
    {i₂ : A → Z.carrier} {i₃ : A → Y.carrier} (hi₁ : Continuous i₁) (hi₂ : Continuous i₂)
    (h₂ : ∀ p, E.toBase (i₂ p) = i₃ p) (h₁ : ∀ p, E.toBase (D.toBase (i₁ p)) = i₃ p)
    (h₃ : ∀ p, i₃ p ∉ S.closedTube) : ∃ w w' : A → ℝ, Continuous w ∧ Continuous w' ∧
      (∀ p, f' (i₂ p) = θ (i₁ p) * Complex.exp (w p * Complex.I)) ∧
      ∀ p, f (i₃ p) = f' (i₂ p) * Complex.exp (w' p * Complex.I) := by
  have k₂ (p : A) : i₂ p ∉ range (E.knot 0) := fun h =>
    have ⟨a, ha⟩ := (E.toBase_mem_core_iff _).2 h
    h₃ p (S.mem_closedTube_iff_one.2 ⟨(a, 0), by simp, (S.core 0 a).trans (ha.trans (h₂ p))⟩)
  have e (p : A) : D.toBase (i₁ p) = i₂ p := E.toBase.injective ((h₁ p).trans (h₂ p).symm)
  have k₁ (p : A) : i₁ p ∉ range (D.knot 0) := fun h =>
    k₂ p (e p ▸ (D.toBase_mem_core_iff _).2 h)
  have hv' := hv.comp_continuous hi₂ k₂
  refine ⟨fun p => v (i₂ p) - u (i₁ p), fun p => -v (i₂ p),
    hv'.sub (hu.comp_continuous hi₁ k₁), hv'.neg, fun p => ?_, fun p => ?_⟩
  · rw [hff' _ (k₂ p), hfθ _ (k₁ p), e, mul_assoc, ← Complex.exp_add, ← add_mul,
      ← Complex.ofReal_add, add_sub_cancel]
  · rw [hff' _ (k₂ p), h₂, mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      add_neg_cancel, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {W : BasedCobordism Y Z}
  {c : Y.carrier × unitInterval → W.bordism.carrier} (hW : W.IsTwoHandle S c)
  (hE : ∀ y, E.toBase y ∉ S.closedTube → W.bordism.outEnd y = c (E.toBase y, 1))
  {P : ∀ D : AnalyticDiagram (-Z.orientation), D.StructurePath → Prop}
  {P' : ∀ D : AnalyticDiagram (-Y.orientation), D.StructurePath → Prop}
  (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) (h1 : ∀ x, ‖f x‖ = 1) (hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f')
  (h1' : ∀ x, ‖f' x‖ = 1) (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
  (hθr : ∀ x, θ x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x ≠ 0) {g : ℕ} (hg : 1 ≤ g)
  (hθg : _root_.Surface.IsOfType ↥{x | θ x = 1} g 0 0) {κ : ℤ} (hκ : 2 * (g : ℤ) - 2 < |κ|)

include hf h1 hf' h1' hθ hθ1 hθr hg hθg hκ

/-- **Signed choices in a quadruple** whose second map is bijective on homology wherever the first
complex is exact. -/
theorem exists_turnedChoice_of_model {M : MultiDiagram 4} [Subsingleton (Fin M.k)]
    {Δ : MultiAnalyticData M} {m : Fin M.k} (hk : M.k = 1)
    (A₁ : PairEmbedding (reversed R) Δ m (show (0 : Fin 4) < 1 by decide))
    (A₂ : PairEmbedding (reversed Z) Δ m (show (0 : Fin 4) < 2 by decide))
    (A₃ : PairEmbedding (reversed Y) Δ m (show (0 : Fin 4) < 3 by decide))
    (hA : IsTurnedPair E A₂ A₃) (h₁ : ∀ x, E.toBase (D.toBase (A₁.inclusion x)) = A₃.inclusion x)
    (h₃ : ∀ x, A₃.inclusion x ∉ S.closedTube) {q₁ : M.Generator 1 2} {q₂ : M.Generator 2 3}
    (hq₁ : IsTorsionGenerator (range ∘ M.curve 1) (range ∘ M.curve 2) (M.w m) q₁)
    {J : Fin 4 → Fin 4 → M.PathOn} (hJ : ∀ i j (h : i < j), Δ.IsRegularPath 3 i j h.ne (J i j))
    (hq₂ : IsTopGenerator (range ∘ M.curve 2) (range ∘ M.curve 3) (M.w m) (J 2 3)
      (Finsupp.single (q₂, ⟨0, mem_Iic.2 le_rfl⟩) 1))
    (htop : ∃ o, Supplements.ContactIndependence.IsSignedTop Δ (by decide) m (J 2 3) q₂ o)
    (p₁ : J 0 1 ∈ GenericPaths A₁.diagram) (p₂ : J 0 2 ∈ GenericPaths A₂.diagram)
    (p₃ : J 0 3 ∈ GenericPaths A₃.diagram) (hP : P A₂.diagram (J 0 2)) (hP' : P' A₃.diagram (J 0 3))
    (hmap : ∀ (S₁ : Set (M.Generator 0 1)) (S₂ : Set (M.Generator 0 2))
        (S₃ : Set (M.Generator 0 3)),
      (∀ x v, Nonempty (M.TriClass x q₁ v) → (x ∈ S₁ ↔ v ∈ S₂)) →
      (∀ v y, Nonempty (M.TriClass v q₂ y) → (v ∈ S₂ ↔ y ∈ S₃)) →
      IsClassClosed (M.pair 0 1 (by decide)) S₁ → IsClassClosed (M.pair 0 2 (by decide)) S₂ →
      IsClassClosed (M.pair 0 3 (by decide)) S₃ →
      let σ := absoluteRule M.Surface M.d
      Function.Exact (σ.differential m (J 0 1) S₁) (σ.differential m (J 0 1) S₁) →
      ∃ L, Δ.IsRegularFamily 3 J 0 2 3 L ∧
        let μ := matrixMap fun (v : S₂) (y : S₃) => σ.triangles m L v.1 q₂ y.1
        (∀ b, σ.differential m (J 0 2) S₂ b = 0 →
          μ b ∈ LinearMap.range (σ.differential m (J 0 3) S₃) →
            b ∈ LinearMap.range (σ.differential m (J 0 2) S₂)) ∧
        ∀ c, σ.differential m (J 0 3) S₃ c = 0 →
          ∃ b, σ.differential m (J 0 2) S₂ b = 0 ∧ μ b = c) :
    ∃ T : TurnedChoice E hW hE, P T.second.diagram (T.path 0 2) ∧ P' T.third.diagram (T.path 0 3) ∧
      T.IsSigned (valueGenerators T.second.diagram f' κ) (valueGenerators T.third.diagram f κ) := by
  obtain ⟨w, w', hw, hw', hfw, hfw'⟩ := exists_surfaceAngles hv hff' hu hfθ (i₁ := A₁.inclusion)
    A₁.isDiagram.complexStructure.isEmbedding.continuous
    A₂.isDiagram.complexStructure.isEmbedding.continuous hA.toBase_inclusion h₁ h₃
  have hS (i j : Fin 4) (h : i < j) {X : BasedThreeManifold} (B : PairEmbedding X Δ m h)
      (f : X.carrier → ℂ) : IsClassClosed (M.pair i j h.ne) (valueGenerators B.diagram f κ) :=
    isClassClosed_valueGenerators (D := B.diagram) M.d_pos f κ
  obtain ⟨L, hL, hinj, hsurj⟩ := hmap (valueGenerators A₁.diagram θ κ)
    (valueGenerators A₂.diagram f' κ) (valueGenerators A₃.diagram f κ)
    (fun x v ⟨ψ⟩ => mem_valueGenerators_iff_of_triangle (by decide) A₁ A₂ hθ hf' hθ1 h1' hw hfw
      hq₁ ψ)
    (fun x v ⟨ψ⟩ => mem_valueGenerators_iff_of_triangle (by decide) A₂ A₃ hf' hf h1' h1 hw' hfw'
      (isTorsionGenerator_of_isTopGenerator hq₂) ψ)
    (hS 0 1 (by decide) A₁ θ) (hS 0 2 (by decide) A₂ f') (hS 0 3 (by decide) A₃ f)
    fun a => ⟨fun h0 => exists_differential_eq_of_lt_abs A₁ p₁ hθg hg hθr
      (hS 0 1 (by decide) A₁ θ) (fun x ⟨t, ht, hk⟩ => ⟨t, κ, ht, hk, hκ⟩) h0, fun ⟨b, hb⟩ => hb ▸
        (isLawful_absoluteRule _).differential_differential hk (hJ 0 1 (by decide))
          (isDiscSetting_hat hA.isAdmissible (hS 0 1 (by decide) A₁ θ)) b⟩
  have r := hJ 2 3 (by decide)
  exact ⟨⟨M, Δ, m, A₂, A₃, hA, h₃, J, fun _ _ _ => L, q₂, p₂, p₃, ⟨r.path, r.regular,
    r.regular_reverse⟩, hq₂, hL⟩, hP, hP', htop, hinj, hsurj⟩

/-- **Signed choices for a two-handle** turned around, with any generic properties of the paths of
`-Z` and `-Y`. -/
theorem exists_turnedChoice (hC : HasInfiniteCore C)
    (hP : ∀ D : AnalyticDiagram (-Z.orientation), 0 < D.genus → D.IsAdmissible →
      D.HoldsForGenericPath (P D))
    (hP' : ∀ D : AnalyticDiagram (-Y.orientation), 0 < D.genus → D.IsAdmissible →
      D.HoldsForGenericPath (P' D)) :
    ∃ T : TurnedChoice E hW hE, P T.second.diagram (T.path 0 2) ∧ P' T.third.diagram (T.path 0 3) ∧
      T.IsSigned (valueGenerators T.second.diagram f' κ) (valueGenerators T.third.diagram f κ) := by
  obtain ⟨A, _, _, _, _, _, _, n, F, hA, hcoarse, ε₂, hε₂, hM⟩ :=
    exists_turnedPairs hW.1 hW.2.1 E D
  obtain ⟨Q, K, circ, lo, hi, ch, q, z, hfar, ε₀, hε₀, hmodel⟩ :=
    F.exists_triangleModel hA hcoarse
  obtain ⟨ε₁, hε₁, hsecond⟩ := exists_bijective_second hA hcoarse hfar
  have hr := F.radius_pos
  obtain ⟨ε, hε, hlt⟩ := exists_between (lt_min (lt_min hε₀ (lt_min hε₁ hε₂))
    (lt_min (by norm_num : (0 : ℝ) < 1 / 16) (half_pos hr)))
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨h₀, h₁, h₂⟩, h16, hlt⟩ := hlt
  have hε' : ε ≤ 1 := by linarith
  obtain ⟨hs, hmodel⟩ := hmodel ε hε hε' h₀
  obtain ⟨hc, hM⟩ := hM Q K circ lo hi ch q ε hε hε' hs h₂
  obtain ⟨hadm, hmodel⟩ := hmodel hc
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (F.quadruple hs hA hc)
  obtain ⟨O, g', H⟩ := hmodel Δ
  obtain ⟨E₀, E₁, E₂, hE', i₁, i₂, hh⟩ := hM Δ hadm
  obtain ⟨U₀, hU₀, htop⟩ := exists_nhds_isSignedTop_topSecond hs h16 hlt.le hA hc hadm Δ
    ⟨0, Nat.one_pos⟩
  obtain ⟨O', hO', U, hU, key⟩ := exists_generic_of_pairEmbeddings E₀ E₁ E₂
    (hP _ (F.quadruple hs hA hc).d_pos (isAdmissible_diagram E₁))
    (hP' _ (F.quadruple hs hA hc).d_pos (isAdmissible_diagram E₂))
    ((holdsForGenericPath_isTopGenerator_topSecond hs h16 hlt.le hA hc hadm Δ
      ⟨0, Nat.one_pos⟩).and_of_compactSpace htop)
  obtain ⟨J, hJ, hmap⟩ := hsecond ε hε hε' h₁ hs hc hadm Δ z O g' H
    (exists_meridian_map_of_hasInfiniteCore hC E₂ hh) ⟨0, Nat.one_pos⟩ (O' ∩ U₀)
    (Filter.inter_mem hO' hU₀) U hU
  obtain ⟨p₁, p₂, p₃, ht, ht'⟩ := key J fun i j h => ⟨(hJ i j h).2.1.1, (hJ i j h).2.2⟩
  have r (i j : Fin 4) (h : i < j) := (hJ i j h).1
  exact exists_turnedChoice_of_model hv hff' hu hfθ hW hE hf h1 hf' h1' hθ hθ1 hθr hg hθg hκ rfl
    E₀ E₁ E₂ hE' i₁ i₂ (isTorsionGenerator_topFirst hs h16 hlt.le hA hc hadm Δ _) r
    (ht (r 2 3 (by decide))) (ht' (hJ 2 3 (by decide)).2.1.2).2 p₁ p₂.1 p₃.1 p₂.2 p₃.2 hmap

end RefinedNotions.ClosedTwist

end
