/-
Sequences of solutions on a manifold with a plug that stay near a generator.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.StripDisk
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripTuples
import Canon.Lemmas.FloerAnalysis.SheetCurves.NearCrossing
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OneLevel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniqueLabel

/-!
# Between the levels

A sequence of solutions on a manifold with a plug that stays near a generator has a constant limit,
the points of the tuple of this generator.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_eq_zero_of_isNearLabel`
-/

open Complex EmbeddedContact Filter FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily Manifold
open MeasureTheory Metric Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

open Classical in
/-- **Between the levels** nothing happens: if the solutions are near the same generator at all
times, their limit is constant. -/
theorem exists_forall_eq_zero_of_isNearLabel (hD : IsPlugDiagram a b c T) :
    ∃ ε₁ > 0, ∀ (thin : ℕ → Set (S × ℝ)) (F : ∀ n, PlugField o ι a b c (thin n) T L), ∀ ε < ε₁,
      ∀ (A : ℕ → Set M) (D : ℝ) (P : PathSequence o) (x) (k : ℕ) N B E,
        IsLevelSequence F A D P ε x k → (∀ (φ : ℕ → ℕ) (hφ : StrictMono φ) N B E,
          HasLimit (P.comp hφ) (F 0) N B E → ∀ ζ p, (p, 2 - ζ.re) ∈ (F 0).page.source →
            ζ.re < 0 ∨ 1 < ζ.re → N ζ p = 0 ∨ N ζ p = ⊤) →
        (∀ S, ∀ᶠ n in atTop, ∀ s ∈ Ioo (-S) S, IsNearLabel P (F 0) ε x k n s) →
          HasLimit P (F 0) N B E → ∀ ζ ∈ verticalStrip 0 1, ∀ p ≠ c.symm 0,
            N ζ p = if p ∈ points x then 1 else 0 := by
  have hS0 : Nonempty S := ⟨c.symm 0⟩
  have ha := hD.isCurveFamily_lower
  have hb := hD.isCurveFamily_upper
  have hz : ∀ w ∈ closedBall (0 : ℂ) 1,
      c.symm w ∉ Manifold3.circleSet a ∧ c.symm w ∉ Manifold3.circleSet b := fun w hw => by
    have h1 : c.symm w ∈ c.symm '' closedBall 0 2 :=
      mem_image_of_mem _ (closedBall_subset_closedBall one_le_two hw)
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩ <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h2
    exacts [disjoint_left.1 (hD.disjoint_lower i) hi h1,
      disjoint_left.1 (hD.disjoint_upper i) hi h1]
  have hz0 := hz 0 (by simp)
  choose! q hqi hq hqx using fun x => hD.exists_mk_eq (x := x)
  choose! V hV hVf using fun x => exists_nhds_forall_eq (x := x) ha hb hD.crosses
    hD.isConnected_lower hD.isConnected_upper hz0.1 hz0.2
  obtain ⟨ε₁, hε₁, h1⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 ((eventually_all_finite
    (finite_generators ha hb hD.crosses)).2 fun x hx =>
      eventually_image_pi_chartDisc_subset (q x) (U := V x) (by rw [hqx x hx]; exact hV x hx))
  refine ⟨ε₁, hε₁, fun thin F ε hε A D P x k N B E h hS hn hL => ?_⟩
  obtain ⟨N', u, y, l, hL', hy, hu, -, hz', S₂, hS₂⟩ := h.exists_isLevel_of_hasLimit hD hL
    (hS _ strictMono_id N B E (hL.comp _))
  obtain ⟨rfl, rfl⟩ : y = x ∧ l = k := by
    obtain ⟨n, h2, h3, h4⟩ := ((hS₂ (|S₂| + 2)).and ((hn (|S₂| + 2)).and
      (h.toIsPlugSequence.eventually_eq_of_isNearLabel hD h.isFine))).exists
    exact h4 y hy x h.mem_torus l k _
      (h2 (-(|S₂| + 1)) ⟨by linarith, by linarith [le_abs_self S₂]⟩)
      (h3 _ ⟨by linarith, by linarith [abs_nonneg S₂]⟩)
  obtain ⟨n, -, hn0, hn1⟩ := hu.exists_multiplicity
  have hcount (ζ) (hζ : ζ ∈ verticalStrip 0 1) := hu.count_eq ζ hζ (hn1 (by omega) ζ hζ)
  -- the disc as a map of the strip
  have hf : ContinuousOn (stripForm u) (Icc 0 1 ×ˢ univ) := StripDisc.continuousOn_stripForm u
  have hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) (fun ζ : ℂ => stripForm u (ζ.re, ζ.im))
      (verticalStrip 0 1) := fun ζ hζ => ((GenericCurves.contMDiffAt_stripForm hu.isHolomorphicDisk
    hζ).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  have hf0 := StripDisc.stripForm_mem_of_zero hu.isWhitneyDisk
  have hf1 := StripDisc.stripForm_mem_of_one hu.isWhitneyDisk
  have hl : Tendsto (stripForm u) (𝓟 (Icc 0 1 ×ˢ univ) ⊓ comap (fun p => |p.2|) atTop) (𝓝 y) := by
    have h2 := (GLUB.tendsto_stripForm_atBot hu.isWhitneyDisk).sup
      (GLUB.tendsto_stripForm_atTop hu.isWhitneyDisk)
    rwa [GLUB.stripBot, GLUB.stripTop, ← inf_sup_right, ← comap_sup, ← comap_abs_atTop, comap_comap,
      inf_comm] at h2
  have hmem {d : Fin g → Circle → S} {s : SymmetricProductSpace S g}
      (hs : s ∈ torus fun j => range (d j)) : ∀ q ∈ points s, q ∈ Manifold3.circleSet d := by
    obtain ⟨p, hp, rfl⟩ := hs
    intro q hq
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hq
    exact mem_iUnion.2 ⟨k, hp k⟩
  -- the basepoint
  have hz1 : ∀ r ∈ Icc (0 : ℝ) 1 ×ˢ univ, c.symm 0 ∉ points (stripForm u r) := by
    rintro ⟨r, t⟩ ⟨⟨hr0, hr1⟩, -⟩ h2
    obtain rfl | hr0 := (show 0 ≤ r from hr0).eq_or_lt
    · exact hz0.2 (hmem (hf0 t) _ h2)
    obtain rfl | hr1 := (show r ≤ 1 from hr1).eq_or_lt
    · exact hz0.1 (hmem (hf1 t) _ h2)
    have h3 : (r + t * I : ℂ) ∈ verticalStrip 0 1 := ⟨by simpa using hr0, by simpa using hr1⟩
    have h4 := (hcount _ h3 (c.symm 0)).trans (hz' le_rfl _ h3)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, Nat.cast_eq_zero, Multiset.count_eq_zero] at h4
    exact h4 h2
  have hc : IsPreconnected (c.symm '' closedBall 0 1) :=
    (convex_closedBall 0 1).isPreconnected.image _ (c.continuousOn_symm.mono
      ((closedBall_subset_closedBall one_le_two).trans hD.closedBall_subset))
  have hz2 := forall_notMem_points_of_isPreconnected hf hd hl hc
    (fun t r hr ⟨w, hw, hwr⟩ => (hz w hw).2 (hwr ▸ hmem (hf0 t) r hr))
    (fun t r hr ⟨w, hw, hwr⟩ => (hz w hw).1 (hwr ▸ hmem (hf1 t) r hr))
    (fun r hr ⟨w, hw, hwr⟩ => (hz w hw).1 (hwr ▸ hmem hy.1 r hr)) ⟨0, by simp, rfl⟩ hz1
  have key := hVf y hy (stripForm u) hf hd (fun t => ⟨hf0 t, hf1 t⟩) hl (fun t => ?_) hz1
  · intro ζ hζ p hp
    have h2 : (p, 2 - ζ.re) ∈ (F 0).page.source := (F 0).mem_page_source.2 ⟨hp,
      ⟨by linarith [hζ.1], by linarith [hζ.2]⟩, fun h => absurd h (not_le.2 hζ.2),
        fun h => absurd h (not_le.2 hζ.1)⟩
    have h3 := ((hL.page (ζ, p) h2).eventually_eq (hL'.page (ζ, p) h2)).self_of_nhds
    refine h3.trans ?_
    have h4 : (points y).Nodup := by
      rw [← hqx y hy, points_mk]
      exact List.nodup_ofFn.2 (hqi y hy)
    rw [← hcount ζ hζ p, key (ζ.re, ζ.im) ⟨⟨hζ.1.le, hζ.2.le⟩, trivial⟩,
      Multiset.count_eq_of_nodup h4]
    split_ifs <;> rfl
  · have h2 : (1 / 2 + t * I : ℂ) ∈ verticalStrip 0 1 := by norm_num [verticalStrip]
    have h3 : stripForm u ((1 / 2 + t * I : ℂ).re, (1 / 2 + t * I : ℂ).im) =
      stripForm u (1 / 2, t) := by norm_num
    have h4 := hcount _ h2
    rw [h3] at h4
    obtain ⟨w, hw, hwN⟩ := h.toIsPlugSequence.exists_tuple (t := t) h.isFine hL'.page (hq y hy)
      (hqi y hy) (k := l) (by
        rw [hqx y hy]
        exact (hn (|t| + 1)).mono fun n hn => hn t (abs_lt.1 (lt_add_one _))) fun p hp => by
        rw [← h4, Nat.cast_eq_zero, Multiset.count_eq_zero]
        exact hz2 p hp _ ⟨by norm_num, trivial⟩
    have h5 : stripForm u (1 / 2, t) = w := SymmetricProductSpace.ext (Multiset.ext.2 fun p => by
      exact_mod_cast (h4 p).trans (hwN p))
    exact h5 ▸ h1 ⟨h.isFine.pos, hε⟩ y hy hw

end SeibergWitten.HeegaardPlug
