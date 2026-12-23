/-
Sequences of pieces whose images converge.
-/
import Canon.Lemmas.Hyperbolic.Branched.Deck
import Canon.Lemmas.Hyperbolic.Turnover.BodyEscape
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelChart
import Canon.Lemmas.Topology.FundamentalShadowLink.PieceLifts

/-!
# Properness of maps of the lifted pieces

A sequence of a piece has a subsequence that converges or escapes along an edge of the model.  So
a map of the universal cover in which the meridian of an edge moves the image of a piece point no
further than the level of the edge has no sequence that escapes while its image converges
downstairs.

## Main results

* `FundamentalShadowLink.BlockModel.exists_subseq_tendsto_or_pairLevel`.
* `FundamentalShadowLink.PieceLift.exists_subseq_tendsto`: properness.
-/

open Set Filter Topology Metric Hyperbolic Hyperbolic.Branched
open Hyperbolic.Turnover (pairLevel)
open scoped ENNReal

noncomputable section

namespace Hyperbolic.Branched

/-- A fixed-point free deck transformation moves little no point near a given smooth point. -/
theorem not_tendsto_of_deck {E Y : Type*} [TopologicalSpace E] [MetricSpace Y] {π : E → Y}
    (h : IsLiftCover π) {γ : E ≃ₜ E} (hγ : ∀ q, π (γ q) = π q) (hfree : ∀ q, γ q ≠ q)
    {e : ℕ → E} (he : Tendsto (fun n => liftEDist π (e n) (γ (e n))) atTop (𝓝 0)) {y : Y}
    (hy : y ∈ range π) : ¬Tendsto (fun n => π (e n)) atTop (𝓝 y) := by
  intro hlim
  obtain ⟨ε, hε, hsheet, hnear⟩ := exists_sheets h hy
  have hε3 : 0 < ENNReal.ofReal (ε / 3) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨n, hn₁, hn₂⟩ := ((hlim.eventually (ball_mem_nhds y (by positivity : 0 < ε / 3))).and
    (he.eventually_lt_const hε3)).exists
  obtain ⟨p, hp, hpe⟩ := hnear (e n) (ball_subset_ball (by linarith) hn₁)
  obtain ⟨U, -, hpU, -, hinj, hsub, -⟩ := hsheet p hp
  have hpn : liftEDist π p (e n) < ENNReal.ofReal (ε / 3) := by
    rw [hpe, edist_dist, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hn₁
  have hlt : liftEDist π p (γ p) < ENNReal.ofReal ε := by
    have e2 : liftEDist π (γ (e n)) (γ p) < ENNReal.ofReal (ε / 3) := by
      rwa [LiftedSpace.liftEDist_deck γ hγ, liftEDist_comm]
    have h1 := (liftEDist_triangle h p (γ (e n)) (γ p)).trans
      (add_le_add_left (liftEDist_triangle h p (e n) (γ (e n))) _)
    refine h1.trans_lt ((ENNReal.add_lt_add (ENNReal.add_lt_add hpn hn₂) e2).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  exact hfree p (hinj (hsub ⟨by rw [mem_preimage, hγ]; exact mem_ball_self hε, hlt⟩) hpU (hγ p))

end Hyperbolic.Branched

namespace FundamentalShadowLink

variable {g : ℕ} {D : FundamentalShadowLink g} {a : ConnectedComponents D.link → ℝ}

namespace BlockModel

variable (B : D.BlockModel a)

/-- **A sequence of a piece converges or escapes along an edge.** -/
theorem exists_subseq_tendsto_or_pairLevel (v : Fin g) (q : ℕ → OpenPiece) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ((∃ q₀, Tendsto (q ∘ φ) atTop (𝓝 q₀)) ∨
      ∃ k l, k ≠ l ∧ Tendsto (fun n => pairLevel ((B.tet v).unitNormal k) ((B.tet v).unitNormal l)
        (UpperHalfSpace.sheetVector (B.chart v (q (φ n))))) atTop (𝓝 0)) := by
  set X := fun n => B.chart v (q n) with hX
  obtain ⟨φ, hφ, ⟨X₀, hX₀, hlim⟩ | ⟨k, l, hkl, hlev⟩⟩ :=
    (B.tet v).exists_subseq_tendsto_or_pairLevel (B.nearRegular v) X fun _ => chart_mem
  swap
  · exact ⟨φ, hφ, Or.inr ⟨k, l, hkl, hlev⟩⟩
  refine ⟨φ, hφ, ?_⟩
  set Z : (B.tet v).body := ⟨X₀, hX₀⟩
  have hlimZ : Tendsto (fun n => B.toBody v (q (φ n))) atTop (𝓝 Z) := tendsto_subtype_rng.2 hlim
  by_cases hz : ∀ i j, (B.block v Z).1.1 i = 0 → (B.block v Z).1.1 j = 0 → i = j
  · refine Or.inl ⟨⟨(B.block v Z).1.1, (B.block v Z).1.2, hz⟩, tendsto_subtype_rng.2 ?_⟩
    have hcv : Continuous fun r : Block => r.1 := continuous_subtype_val
    have hco : Continuous fun r : D.OpenBlock a v => r.1.1 :=
      hcv.comp (continuous_subtype_val (p := fun r : Block => r ∈ D.openBlock a v))
    have h := ((hco.comp (B.block v).continuous).tendsto Z).comp hlimZ
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, B.block_toBody]
    rfl
  · push Not at hz
    obtain ⟨i, j, hi, hj, hij⟩ := hz
    refine Or.inr ⟨i, j, hij, ?_⟩
    have hc : Continuous fun W : (B.tet v).body => pairLevel ((B.tet v).unitNormal i)
        ((B.tet v).unitNormal j) (UpperHalfSpace.sheetVector W.1) := by
      have hf : ∀ k, Continuous fun W : (B.tet v).body => (B.tet v).faceCoord W.1 k := fun k =>
        ((continuous_apply k).comp (B.tet v).continuous_faceCoord).comp continuous_subtype_val
      exact (((hf i).pow 2).add ((hf j).pow 2)).add ((continuous_const.mul (hf i)).mul (hf j))
    have h := (hc.tendsto Z).comp hlimZ
    have ei : (B.tet v).faceCoord Z.1 i = 0 := (B.block_eq_zero v Z i).1 hi
    have ej : (B.tet v).faceCoord Z.1 j = 0 := (B.block_eq_zero v Z j).1 hj
    simp only [UpperHalfSpace.TruncatedTetrahedron.faceCoord] at ei ej
    simpa [pairLevel, ei, ej, Function.comp_def, chart] using h

end BlockModel

namespace PieceLift

variable {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] {p : E → D.Complement}
  (hp : IsCoveringMap p) {Y : Type*} [MetricSpace Y] {ι : D.Complement → Y}

/-- **Properness**: where each meridian moves the image of a piece point by at most the level of
its edge, a sequence whose images converge downstairs has a subsequence that converges
downstairs. -/
theorem exists_subseq_tendsto (h : IsLiftCover (ι ∘ p)) (hι : Continuous ι) (hsurj : Function.Surjective p) (B : D.BlockModel a)
    (hne : ∀ (L : D.PieceLift p) k l, k ≠ l → meridian hp L k l ≠ 1) {F : E → E}
    (hF : ∀ (L : D.PieceLift p) k l, k ≠ l → ∀ q,
      √(pairLevel ((B.tet L.vertex).unitNormal k) ((B.tet L.vertex).unitNormal l)
        (UpperHalfSpace.sheetVector (B.chart L.vertex q))) < 1 / 20 →
      liftEDist (ι ∘ p) (F (L.toMap q)) ((meridian hp L k l).1 (F (L.toMap q))) ≤
        ENNReal.ofReal (2 * √(pairLevel ((B.tet L.vertex).unitNormal k)
          ((B.tet L.vertex).unitNormal l) (UpperHalfSpace.sheetVector (B.chart L.vertex q)))))
    (hdeck : ∀ (φ : deckTransformations p) e, F (φ.1 e) = φ.1 (F e))
    {u : ℕ → E} {y : D.Complement} (hu : Tendsto (fun n => p (F (u n))) atTop (𝓝 y)) :
    ∃ (x : D.Complement) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => p (u (φ n))) atTop (𝓝 x) := by
  choose L q hLq using fun n => exists_toMap_eq hp (u n)
  obtain ⟨⟨v, b⟩, hvb⟩ := Finite.exists_infinite_fiber fun n => ((L n).vertex, (L n).layer)
  obtain ⟨φ₀, hφ₀, hφ₀v⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ n, ((L (φ n)).vertex, (L (φ n)).layer) = (v, b) :=
    extraction_of_frequently_atTop
      (Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hvb))
  obtain ⟨ψ, hψ, ⟨q₀, hq₀⟩ | ⟨k, l, hkl, hlev⟩⟩ :=
    B.exists_subseq_tendsto_or_pairLevel v (q ∘ φ₀)
  · refine ⟨D.pieceMap v b q₀, φ₀ ∘ ψ, hφ₀.comp hψ,
      (((D.pieceMap v b).continuous.tendsto q₀).comp hq₀).congr fun n => ?_⟩
    obtain ⟨hv, hb⟩ := Prod.ext_iff.1 (hφ₀v (ψ n))
    simp only [Function.comp_apply, ← hLq, PieceLift.proj]
    simp only at hv hb
    rw [← hv, ← hb]
  -- all the pieces are translates of one, whose meridian moves the images little
  exfalso
  have hm := fun n => exists_smul_eq hp (L (φ₀ 0)) (L (φ₀ n))
    ((congrArg Prod.fst (hφ₀v n)).trans (congrArg Prod.fst (hφ₀v 0)).symm)
    ((congrArg Prod.snd (hφ₀v n)).trans (congrArg Prod.snd (hφ₀v 0)).symm)
  choose c hc using hm
  set L₀ := L (φ₀ 0) with hL₀
  have hv₀ : L₀.vertex = v := congrArg Prod.fst (hφ₀v 0)
  set γ := meridian hp L₀ k l with hγ
  have hπ : ∀ (φ : deckTransformations p) x, (ι ∘ p) (φ.1 x) = (ι ∘ p) x := fun φ x =>
    congrArg ι (congrFun φ.2 x)
  have hfree : ∀ x, γ.1 x ≠ x := fun x hx => hne L₀ k l hkl (deck_ext hp x hx)
  set w := fun n => F (L₀.toMap (q (φ₀ (ψ n)))) with hw
  have hpw : ∀ n, (ι ∘ p) (w n) = ι (p (F (u (φ₀ (ψ n))))) := fun n => by
    have h1 : u (φ₀ (ψ n)) = (c (ψ n)).1 (L₀.toMap (q (φ₀ (ψ n)))) := by
      rw [← hLq, ← hc (ψ n)]
      exact smul_toMap _
    rw [h1, hdeck, ← Function.comp_apply (f := ι), hπ]
  refine not_tendsto_of_deck h (hπ γ) hfree (e := w) ?_ (y := ι y) ?_ ?_
  · have h0 : Tendsto (fun n => ENNReal.ofReal (2 * √(pairLevel ((B.tet v).unitNormal k)
        ((B.tet v).unitNormal l) (UpperHalfSpace.sheetVector (B.chart v (q (φ₀ (ψ n))))))))
        atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal ((hlev.sqrt).const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [(hlev.sqrt).eventually_lt_const (by rw [Real.sqrt_zero]; norm_num :
      √(0 : ℝ) < 1 / 20)] with n hn
    have := hF L₀ k l hkl (q (φ₀ (ψ n)))
    rw [hv₀] at this
    exact this hn
  · obtain ⟨e, he⟩ := hsurj y
    exact ⟨e, congrArg ι he⟩
  · simp only [hpw]
    exact ((hι.tendsto y).comp (hu.comp (hφ₀.comp hψ).tendsto_atTop))

end PieceLift

end FundamentalShadowLink
