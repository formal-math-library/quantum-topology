/-
One level of the limit of a sequence of solutions on a manifold with a plug.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.BasepointMultiplicity
import Canon.Lemmas.FloerAnalysis.SheetCurves.Discs
import Canon.Lemmas.FloerAnalysis.SheetCurves.ExistsEnd
import Canon.Lemmas.FloerAnalysis.SheetCurves.Level
import Canon.Lemmas.FloerAnalysis.SheetCurves.OtherEnd
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Basepoint
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FarCrossings
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelPolynomials
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearBelow
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearTuple
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortBelow
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Subsequences

/-!
# One level of the limit

A sequence of solutions on a manifold with a plug that leaves a generator has a limit, which
consists of a holomorphic disc in the symmetric product and of whole pages. The number of whole
pages and the multiplicity of the disc at the basepoint are at most the change of the number of
points of the short orbit. Below, the solutions are near another generator.

## Main result

* `SeibergWitten.HeegaardPlug.IsLevelSequence.exists_isLevel`
-/

open Complex EmbeddedContact Filter FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily Manifold
open MeasureTheory Metric Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T : ℝ} {x : SymmetricProductSpace S g}

/-- The orders of a polynomial at different points add up to at most the degree. -/
theorem sum_rootMultiplicity_le {ι : Type*} {l : ℕ} {p : Polynomial ℂ} (hp : p ≠ 0)
    (hl : Polynomial.X ^ l ∣ p) {s : Finset ι} {e : ι → ℂ} (he : InjOn e s)
    (h0 : ∀ i ∈ s, e i ≠ 0) : l + ∑ i ∈ s, p.rootMultiplicity (e i) ≤ p.natDegree := by
  classical
  have h1 : (0 : ℂ) ∉ s.image e := by simpa using h0
  have h2 : l ≤ p.roots.count 0 := by
    rw [Polynomial.count_roots, Polynomial.le_rootMultiplicity_iff hp, Polynomial.C_0, sub_zero]
    exact hl
  calc l + ∑ i ∈ s, p.rootMultiplicity (e i)
      ≤ ∑ z ∈ insert 0 (s.image e), p.roots.count z := by
        rw [Finset.sum_insert h1, Finset.sum_image he]
        simp only [Polynomial.count_roots] at h2 ⊢
        omega
    _ ≤ ∑ z ∈ insert 0 (s.image e) ∪ p.roots.toFinset, p.roots.count z :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = Multiset.card p.roots := Multiset.sum_count_eq_card fun z hz =>
        Finset.mem_union_right _ (Multiset.mem_toFinset.2 hz)
    _ ≤ p.natDegree := Polynomial.card_roots' p

/-- The zeros of a polynomial at the exponentials of the complex time in the strip. There are fewer
of them if the polynomial has another zero at a time outside. -/
theorem finsum_rootMultiplicity_le (hT : 1 < T) {l : ℕ} {p : Polynomial ℂ} (hp : p ≠ 0)
    (hl : Polynomial.X ^ l ∣ p) :
    let e (ζ : ℂ) := exp (2 * π * (I * (2 - ζ)) / T)
    let m := ∑ᶠ ζ ∈ verticalStrip 0 1, p.rootMultiplicity (e ζ)
    {ζ ∈ verticalStrip 0 1 | p.rootMultiplicity (e ζ) ≠ 0}.Finite ∧ l + m ≤ p.natDegree ∧
      ∀ ζ ∉ verticalStrip 0 1, 2 - ζ.re ∈ Ico 1 (T + 1) → p.eval (e ζ) = 0 →
        l + m < p.natDegree := by
  classical
  intro e m
  have he : InjOn e {ζ | 2 - ζ.re ∈ Ico 1 (T + 1)} := fun ζ hζ ζ' hζ' h => by
    have h1 : I * (2 - ζ) = I * (2 - ζ') := injOn_exp_div (by linarith)
      (add_sub_cancel_right T 1).le (by simpa using hζ) (by simpa using hζ') h
    simpa using h1
  have hs {ζ : ℂ} (hζ : ζ ∈ verticalStrip 0 1) : 2 - ζ.re ∈ Ico 1 (T + 1) :=
    ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
  have h1 : (verticalStrip 0 1 ∩ Function.support fun ζ => p.rootMultiplicity (e ζ)).Finite := by
    refine Finite.of_finite_image (f := e) (p.roots.toFinset.finite_toSet.subset ?_)
      (he.mono fun ζ hζ => hs hζ.1)
    rintro _ ⟨ζ, hζ, rfl⟩
    have h2 : p.rootMultiplicity (e ζ) ≠ 0 := hζ.2
    rw [← Polynomial.count_roots] at h2
    simpa using Multiset.count_ne_zero.1 h2
  have hm : m = ∑ ζ ∈ h1.toFinset, p.rootMultiplicity (e ζ) := finsum_mem_eq_sum _ h1
  refine ⟨h1, ?_, fun ζ hζ' hζ h0 => ?_⟩
  · rw [hm]
    exact sum_rootMultiplicity_le hp hl (he.mono fun ζ hζ => hs (h1.mem_toFinset.1 hζ).1)
      fun ζ _ => exp_ne_zero _
  · have h2 := sum_rootMultiplicity_le hp hl (s := insert ζ h1.toFinset) (e := e) (he.mono ?_)
      fun ζ _ => exp_ne_zero _
    · rw [Finset.sum_insert fun h => hζ' (h1.mem_toFinset.1 h).1, ← hm] at h2
      have h3 := (Polynomial.rootMultiplicity_pos hp).2 h0
      omega
    · rw [Finset.coe_insert]
      exact insert_subset hζ fun ζ hζ => hs (h1.mem_toFinset.1 hζ).1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {thin : ℕ → Set (S × ℝ)} {L : ℝ} {F : ∀ n, PlugField o ι a b c (thin n) T L}
  {A : ℕ → Set M} {D : ℝ} {P : PathSequence o} {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞} {ε : ℝ} {k : ℕ}

/-- **The limit** of a sequence of solutions that leaves a generator consists of a holomorphic disc
and whole pages, and the solutions are near a generator below. -/
theorem IsLevelSequence.exists_isLevel_of_hasLimit (hD : IsPlugDiagram a b c T)
    (h : IsLevelSequence F A D P ε x k) (hL : HasLimit P (F 0) N B E)
    (hS : ∀ ζ p, (p, 2 - ζ.re) ∈ (F 0).page.source → ζ.re < 0 ∨ 1 < ζ.re → N ζ p = 0 ∨ N ζ p = ⊤) :
    ∃ (N' : ℂ → S → ℕ∞) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g))
      (y : SymmetricProductSpace S g) (l : ℕ), HasLimit P (F 0) N' B E ∧
        y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) ∧
        IsLevel (c.symm 0) a b N' u y x l k ∧
        ((∃ ζ w, 2 - ζ.re ∈ Ioo (5 / 2) (T + 1 / 2) ∧ B ζ w ≠ 0) ∨
          (∃ ζ ∉ verticalStrip 0 1, ∃ p, (p, 2 - ζ.re) ∈ pageDomain a b {c.symm 0} (3 / 4) (9 / 4) ∧
            N' ζ p ≠ 0) → ∃ k' < k, IsLevel (c.symm 0) a b N' u y x l k') ∧
        (k ≤ l → ∀ ζ ∈ verticalStrip 0 1, N' ζ (c.symm 0) = 0) ∧
        ∃ S₂, ∀ S, ∀ᶠ n in atTop, ∀ s ∈ Ioo (-S) (-S₂), IsNearLabel P (F 0) ε y l n s := by
  have ha := hD.isCurveFamily_lower
  have hb := hD.isCurveFamily_upper
  have hab := fun i => And.intro (hD.contMDiff_lower i) (hD.contMDiff_upper i)
  obtain ⟨δ, η, k₀, f, hf⟩ := h.exists_hasPolynomials hD hL
  obtain ⟨N', hL', hm, hg⟩ := h.exists_meetsPlaneAt hD hL hf
  have hN : IsStripLimit (F 0) N' (f 0) := ⟨hm, hg, fun ζ p hp hζ => by
    have h1 := ((hL.page (ζ, p) hp).eventually_eq (hL'.page (ζ, p) hp)).self_of_nhds
    exact h1 ▸ hS ζ p hp hζ⟩
  have hf0 := hf.monic 0 (by simp)
  obtain ⟨l, S₁, hlf, hE⟩ := h.exists_short_eq hD hL' hf hN
  have hup := (h.tendsToCrossings hD hL' hf hN (.inl rfl)).1
  have hlow := (h.tendsToCrossings hD hL' hf hN (.inr rfl)).1
  have hz : c.symm 0 ∉ Manifold3.circleSet a ∧ c.symm 0 ∉ Manifold3.circleSet b := by
    have h1 : c.symm 0 ∈ c.symm '' closedBall 0 2 := mem_image_of_mem _ (by simp)
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩ <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h2
    exacts [disjoint_left.1 (hD.disjoint_lower i) hi h1,
      disjoint_left.1 (hD.disjoint_upper i) hi h1]
  have : Nonempty S := ⟨c.symm 0⟩
  have hs (ζ : ℂ) (hζ : ζ ∈ verticalStrip 0 1) (p : S) : IsSheetCurveAt N' (ζ, p) :=
    hN.isSheetCurveAt hL' ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
      (fun h => absurd h (not_le.2 hζ.2)) fun h => absurd h (not_le.2 hζ.1)
  have h0 := fun (t : ℝ) (p : S) => hN.eventually_eq_zero_or_eq_top_upper hL' hD t (q := p)
  have h1 := fun (t : ℝ) (p : S) => hN.eventually_eq_zero_or_eq_top_lower hL' hD t (q := p)
  have hx : IsEndOf a b N' atTop x := by
    obtain ⟨p, hpi, hp, rfl⟩ := hD.exists_mk_eq h.mem_torus
    refine hup.isEndOf (finite_curves_inter ha hb hD.crosses) hs
      (fun w => h.isFine.eq_mk_of_mem_closure hp) ?_
    obtain ⟨ρ, hρ, hn⟩ := h.exists_isNearLabel
    have hC : IsCompact (c.symm '' closedBall 0 1) :=
      (isCompact_closedBall 0 1).image_of_continuousOn (c.continuousOn_symm.mono
        ((closedBall_subset_closedBall one_le_two).trans hD.closedBall_subset))
    have hC0 := hup ({1 / 2} ×ˢ (c.symm '' closedBall 0 1)) (isCompact_singleton.prod hC)
      fun q ⟨(hq1 : q.1 = 1 / 2), hq2⟩ => by
        refine ⟨by norm_num [hq1], fun h => ?_, by norm_num [hq1], by norm_num [hq1]⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 h.1
        exact disjoint_left.1 (hD.disjoint_lower i) hi
          (image_mono (closedBall_subset_closedBall one_le_two) hq2)
    filter_upwards [eventually_gt_atTop 0, hC0] with t ht ht0
    refine h.toIsPlugSequence.exists_tuple h.isFine hL'.page hp hpi (k := k) ?_ fun y hy => by
      simpa using ht0 (1 / 2, y) ⟨rfl, hy⟩
    filter_upwards [hn, hρ.eventually_gt_atTop t] with n hn hnt using hn t ⟨ht, hnt⟩
  obtain ⟨y, hy, hNy⟩ := hlow.exists_isEndOf_atBot ha hb hD.crosses hab hs h0 h1 h.mem_torus hx
  obtain ⟨u, hu, huh, hfin, hcount⟩ :=
    exists_disc_of_isSheetCurveAt ha hb hab hs h0 h1 h.mem_torus hy hx hNy
  obtain ⟨hmf, hml, hml'⟩ := finsum_rootMultiplicity_le (by linarith [hD.lt]) hf0.1.ne_zero hlf
  dsimp only at hml hml'
  rw [hf0.2] at hml hml'
  have hm' (ζ : ℂ) (hζ : ζ ∈ verticalStrip 0 1) := hm ζ ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
  obtain ⟨n, p, hn, hnp, hp0⟩ :=
    exists_hasClassMultiplicity hu huh hs hcount hz.1 hz.2 hm' hmf
  refine ⟨N', u, y, l, hL', hy, ⟨hu, huh, hfin, hcount, n, hn, by omega, fun h => hp0 (by omega)⟩,
    fun h2 => ?_, fun hkl ζ hζ => (hm' ζ hζ).eq_zero ?_,
    h.exists_eventually_isNearLabel hD hL' hf hN hy hNy hE⟩
  · obtain ⟨ζ, hζ, hζT, h3⟩ : ∃ ζ ∉ verticalStrip 0 1, 2 - ζ.re ∈ Ico 1 (T + 1) ∧
        (f 0).eval (exp (2 * π * (I * (2 - ζ)) / T)) = 0 := by
      obtain ⟨ζ, w, hζ, hw⟩ | ⟨ζ, hζ, p, hp, hζp⟩ := h2
      · exact ⟨ζ, fun h3 => by linarith [h3.1, hζ.1], ⟨by linarith [hζ.1], by linarith [hζ.2]⟩,
          by_contra fun h3 =>
            hf.ne_top hL.back hζ h3 w ((h.eq_zero_or_eq_top hD hL hζ w).resolve_left hw)⟩
      obtain ⟨-, hζr, hpa, hpb⟩ := (F 0).mem_page_source.1 ((F 0).page_source ▸ hp)
      have hζ' : ζ.re ≤ 0 ∨ 1 ≤ ζ.re := by
        by_contra! h3
        exact hζ h3
      have h3 : (f 0).eval (exp (2 * π * (I * (2 - ζ)) / T)) = 0 :=
        by_contra fun h3 => hN.ne_top hL' hD hζr h3 hpa hpb
          ((hN.eq_zero_or_eq_top_of_notMem hL' hD hζr
            (hζ'.imp (fun h => ⟨h, hpb h⟩) fun h => ⟨h, hpa h⟩)).resolve_left hζp)
      rcases le_or_gt ζ.re 1 with h4 | h4
      · exact ⟨ζ, hζ, ⟨by linarith, by linarith [hζr.1, hD.lt]⟩, h3⟩
      · have h5 : (ζ - T).re = ζ.re - T := by simp
        have h6 : 2 * π * (I * (2 - (ζ - T))) / T = 2 * π * (I * (2 - ζ)) / T + 2 * π * I := by
          have : (T : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hD.lt] : T ≠ 0)
          field_simp
          ring
        refine ⟨ζ - T, fun h7 => ?_, ?_, by rwa [h6, exp_periodic]⟩
        · linarith [h5 ▸ h7.1, hζr.2, hD.lt]
        · constructor <;> linarith [hζr.2, hD.lt]
    have h4 := hml' ζ hζ hζT h3
    exact ⟨k - 1, by omega, hu, huh, hfin, hcount, n, hn, by omega, fun h => hp0 (by omega)⟩
  have h2 : ∑ᶠ ζ ∈ verticalStrip 0 1,
      (f 0).rootMultiplicity (exp (2 * π * (I * (2 - ζ)) / T)) = 0 := by omega
  rw [finsum_mem_eq_sum _ hmf, Finset.sum_eq_zero_iff] at h2
  exact by_contra fun h3 => h3 (h2 ζ (hmf.mem_toFinset.2 ⟨hζ, h3⟩))

/-- **One level**: sequences of solutions that leave a generator have a limit that consists of a
holomorphic disc and whole pages, and they are near a generator below. -/
theorem IsLevelSequence.exists_isLevel (hD : IsPlugDiagram a b c T)
    (h : IsLevelSequence F A D P ε x k)
    (hS : ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ) N B E, HasLimit (P.comp hφ) (F 0) N B E →
      ∀ ζ p, (p, 2 - ζ.re) ∈ (F 0).page.source → ζ.re < 0 ∨ 1 < ζ.re → N ζ p = 0 ∨ N ζ p = ⊤) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (N : ℂ → S → ℕ∞) (B E : ℂ → ℂ → ℕ∞)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) (y : SymmetricProductSpace S g)
      (l : ℕ), HasLimit (P.comp hφ) (F 0) N B E ∧
        y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) ∧
        IsLevel (c.symm 0) a b N u y x l k ∧
        ((∃ ζ w, 2 - ζ.re ∈ Ioo (5 / 2) (T + 1 / 2) ∧ B ζ w ≠ 0) ∨
          (∃ ζ ∉ verticalStrip 0 1, ∃ p, (p, 2 - ζ.re) ∈ pageDomain a b {c.symm 0} (3 / 4) (9 / 4) ∧
            N ζ p ≠ 0) → ∃ k' < k, IsLevel (c.symm 0) a b N u y x l k') ∧
        ∃ (S₁ : ℝ) (R : ℕ → ℝ), Tendsto R atTop atTop ∧
          ∀ n, ∀ s ∈ Ioo (-R n) (-S₁), IsNearLabel (P.comp hφ) (F 0) ε y l n s := by
  have hT := h.isThinning
  obtain ⟨φ, hφ, N₀, B, E, hL⟩ :=
    h.toIsPlugSequence.exists_hasLimit fun y hy => h.isBoundedAt hD hy
  obtain ⟨N, u, y, l, hL, hy, hu, hB, -, S₂, hS₂⟩ := (h.comp hφ).exists_isLevel_of_hasLimit hD
    ((hT.hasLimit_iff _).2 hL) fun ζ p hp hζ => hS φ hφ N₀ B E hL ζ p (hT.page_eq (φ 0) ▸ hp) hζ
  obtain ⟨ψ, hψ, hψS⟩ := extraction_forall_of_eventually fun n : ℕ => hS₂ n
  refine ⟨φ ∘ ψ, hφ.comp hψ, N, B, E, u, y, l, ((hT.hasLimit_iff _).1 hL).comp hψ, hy, hu, hB, S₂,
    fun n => n, tendsto_natCast_atTop_atTop, fun n s hs => ?_⟩
  have h1 := (hT.isNearLabel_iff (φ 0)).1 (hψS n s hs)
  have h2 := isNearLabel_comp_iff.1 h1
  exact isNearLabel_comp_iff.2 h2

end SeibergWitten.HeegaardPlug
