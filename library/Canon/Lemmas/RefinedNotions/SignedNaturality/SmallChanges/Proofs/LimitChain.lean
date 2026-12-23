/-
Discs of bounded energy leave a chain of discs whose domains sum to theirs up to a constant.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.PullbackDomain
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.DualMaps

/-!
# The chain left by discs of bounded energy

Let paths of almost complex structures tend to a path of the data of a diagram with one basepoint.
Discs of these paths in classes of one domain, with bounded Dirichlet integral, leave a chain of
discs of the limit path to which translates of a subsequence converge off finitely many points.  The
domains of the chain sum to the given one up to a constant.  The constant may have either sign:
nothing is asked of the paths near the diagonal.

## Main results

* `RefinedNotions.SignedNaturality.exists_limit_chain`: the chain.
-/

open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
  FloerAnalysis.Degeneration
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} {A : AnalyticData D}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **The chain of limits.** -/
theorem exists_limit_chain (hk : D.k = 1) (hJ₀ : A.IsPath J₀)
    {J : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : Tendsto J atTop (𝓝 J₀)) {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {x y : D.Generator} {φ : ℕ → Cls D.lower D.upper x y}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J n) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (φ n))
    (hsm : ∀ n, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) (u n)) {f : D.Surface → ℤ}
    (hf : ∀ n, IsDomain (range ∘ D.lower) (range ∘ D.upper) (φ n) f) {B : ℝ}
    (hB : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal B) :
    ∃ (σ : ℕ → ℕ) (l : ℕ) (c : ℕ → Fin l → ℝ) (b : Fin l → Set (ℝ × ℝ))
      (p : Fin (l + 1) → D.Generator)
      (v : Fin l → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (ψ : ∀ j, Cls D.lower D.upper (p j.castSucc) (p j.succ)), StrictMono σ ∧ p 0 = x ∧
      p (Fin.last l) = y ∧
      (∀ j, v j ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (p j.castSucc).1 (p j.succ).1 (ψ j) ∧ (b j).Finite ∧
        TendstoLocallyUniformlyOn (fun n z => e (stripForm (u (σ n)) (z.1, z.2 + c n j)))
          (fun z => e (stripForm (v j) z)) atTop (Icc (0 : ℝ) 1 ×ˢ univ \ b j)) ∧
      ∀ h : Fin l → D.Surface → ℤ,
        (∀ j, IsDomain (range ∘ D.lower) (range ∘ D.upper) (ψ j) (h j)) →
        ∃ K : ℤ, ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = ∑ j, h j q + K := by
  have : Subsingleton (Fin D.k) := by
    rw [hk]
    infer_instance
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨U, V, hU, hV⟩ := D.exists_dual_circleMaps ⟨0, by omega⟩
  obtain ⟨M, hfam⟩ := Persistence.exists_isStructureFamily_onePoint A.toNearlySymmetricData hJ₀
    (fun n => (hu n).1) hJ T
  choose hW hWφ using fun n => (hu n).2
  obtain ⟨ρ, hρ, hturns⟩ := Bubble.exists_radius_eventually_turn
    T.isClosedEmbedding.isEmbedding (Sum.elim
      (fun i => ClassExistence.productMap (d := D.d) (U i))
      (fun i => ClassExistence.productMap (d := D.d) (V i)))
  have hshift : Tendsto (fun n => n + M) atTop atTop := tendsto_add_atTop_nat M
  obtain ⟨q, σ, l, c, b, g, p, R, -, hσ, hgap, hwin, hp, hp0, hp1, hends, hfar, -⟩ :=
    T.exists_window_chain hfam (fun i a => ⟨i, funext fun z => by simp [pathFamily]⟩)
      (r := fun n => (n : OnePoint ℕ)) (Λ := {OnePoint.infty})
      (fun φ' τ' r' hφ' hr' => ⟨id, OnePoint.infty, strictMono_id, rfl, fun x' z hz y' hy' => by
        have he : ∀ k, pathFamily (fun i : OnePoint ℕ => i.elim J₀ fun n => J (n + M)) (r' k) =
            fun z => J (φ' k + M) z.1 := fun k => by
          rw [← hr' k]
          funext z
          simp [pathFamily]
        simp only [id_eq, he]
        exact tendsto_chartCoeff_of_tendsto (fun n => (hu _).1) hJ₀.1
          (hJ.comp (hshift.comp hφ'.tendsto_atTop)) x' hz hy'⟩)
      (v := fun n => stripForm (u (n + M)))
      (fun n => isStripSolution_stripForm (hu _).1.1 (hu _).2.1 (hu _).2.2.2 (hsm _))
      (fun n => hB _) (x := x.1) (y := y.1) ⟨x.2.2, x.2.1⟩ ⟨y.2.2, y.2.1⟩
      (fun n ε hε => by
        obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot (hW (n + M))
          ((T.isClosedEmbedding.continuous.tendsto x.1) (ball_mem_nhds (e x.1) hε))
        refine ⟨R, fun z hz => ?_⟩
        simpa using hR (x := (z.1, -z.2)) ⟨hz.1, show R ≤ -z.2 by linarith [mem_Iic.1 hz.2]⟩)
      (fun n ε hε => by
        obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top (hW (n + M))
          ((T.isClosedEmbedding.continuous.tendsto y.1) (ball_mem_nhds (e y.1) hε))
        exact ⟨R, fun z hz => hR (x := z) hz⟩) hρ
  have hsol : ∀ j, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun z => J₀ z.1) univ (g j) := fun j => by
    obtain ⟨i, hi, h⟩ := (hwin j).1
    rwa [show i = OnePoint.infty from hi] at h
  let r : Fin (l + 1) → D.Generator := fun j => ⟨p j, (hp j).2, (hp j).1⟩
  -- the limits are discs
  have hdisc : ∀ j, ∃ v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      ∃ h : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (r j.castSucc).1
        (r j.succ).1 v, v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (r j.castSucc).1 (r j.succ).1 (Quot.mk _ ⟨v, h⟩) ∧
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, stripForm v z = g j z := by
    intro j
    obtain ⟨v, hv, hvg⟩ := exists_whitneyDisk_of_strip T.isClosedEmbedding.isInducing
      (r j.castSucc).2 (r j.succ).2 ((hsol j).contMDiffOn.continuousOn.mono fun z hz =>
        ⟨mem_univ z, hz⟩) (fun t => (hsol j).edge_zero t (mem_univ _))
      (fun t => (hsol j).edge_one t (mem_univ _)) (hends j).1 (hends j).2
    exact ⟨v, hv, ⟨hJ₀.1, hv, rfl, isHolomorphicDisk_of_strip hJ₀.1.1 hvg
      ((hsol j).contMDiffOn.mono fun z hz =>
        ⟨mem_univ z, prod_mono Ioo_subset_Icc_self subset_rfl hz⟩)
      fun z hz => (hsol j).equation z ⟨mem_univ _, hz⟩⟩, hvg⟩
  choose v hv hvM hvg using hdisc
  have hlim : ∀ j, TendstoLocallyUniformlyOn
      (fun n z => e (stripForm (u (σ n + M)) (z.1, z.2 + c n j))) (fun z => e (stripForm (v j) z))
      atTop (Icc (0 : ℝ) 1 ×ˢ univ \ b j) := fun j =>
    (hwin j).2.2.tendsto.congr_right fun z hz => congrArg e (hvg j z hz.1).symm
  refine ⟨fun n => σ n + M, l, c, b, r, v, fun j => Quot.mk _ ⟨v j, hv j⟩,
    fun i j hij => Nat.add_lt_add_right (hσ hij) M, Subtype.ext hp0, Subtype.ext hp1,
    fun j => ⟨hvM j, (hwin j).2.2.finite, hlim j⟩, fun h hh => ?_⟩
  -- the turns agree, so the domains differ by a constant
  obtain ⟨s, hs⟩ := (hturns (u := fun s => u (σ s + M)) (v := v) (p := p) hgap
    (fun j => (hwin j).2.2.finite) hlim
    (fun s => ⟨((hW _).1 _ rfl).trans hp0.symm, ((hW _).2.1 _ rfl).trans hp1.symm⟩)
    (fun j => ⟨(hv j).1 _ rfl, (hv j).2.1 _ rfl⟩) hfar).exists
  have hus : ∀ {a a' : SymmetricProductSpace D.Surface D.d}, a = x.1 → a' = y.1 →
      ∃ h : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a a' (u (σ s + M)),
        IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u (σ s + M), h⟩) f := by
    rintro a a' rfl rfl
    exact ⟨hW _, (hWφ (σ s + M)).1 ▸ hf _⟩
  obtain ⟨hu', huf⟩ := hus hp0 hp1
  exact Bubble.exists_eq_sum_add_const_of_turns D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses hU hV hu' huf hv hh fun W hW' Θ Θ' hΘ hΘ' zb zt hb ht => by
      obtain rfl : zb = StripPath.bottomPoint := Subtype.ext hb
      obtain rfl : zt = StripPath.topPoint := Subtype.ext ht
      rcases hW' with ⟨i, rfl⟩ | ⟨i, rfl⟩
      exacts [hs (.inl i) Θ Θ' hΘ hΘ', hs (.inr i) Θ Θ' hΘ hΘ']

end RefinedNotions.SignedNaturality
