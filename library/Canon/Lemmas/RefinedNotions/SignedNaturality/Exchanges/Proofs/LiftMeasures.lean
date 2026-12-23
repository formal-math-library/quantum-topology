/-
Lemmas only: the point measures of a periodic domain from a lift.
-/
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.HS.SideDomains
import Canon.Lemmas.FloerAnalysis.ISO.PeriodicBridge

/-!
# Point measures from lifts

The value of a periodic lift of two families of cuts jumps across the cuts.  On a cut the cut
function agrees with its continuation from one side, so the mean of the values around a crossing is
the value at the crossing and half of the two coefficients.  Hence the point measure of a periodic
domain at a tuple is the sum of the values of the lift, up to a constant.

## Main results

* `RefinedNotions.SignedNaturality.exists_sideIndicator`: the side on which a cut function jumps.
* `RefinedNotions.SignedNaturality.isSideSum_of_liftValue`: the values near a crossing.
* `RefinedNotions.SignedNaturality.pointMeasure_eq_sum_liftValue`: the point measures.
-/

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.Isotopy

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **The side of a cut.**  Near a point of the cut the cut function and the indicator of one side
have a continuous sum, with the value of the cut function on the cut. -/
theorem exists_sideIndicator {X : Type*} [TopologicalSpace X] {C : Set X} {c : X → ℝ}
    (h : IsCutFunction C c) {p : X} (hp : p ∈ C) :
    ∃ (T : Set X) (g : X → ℤ) (E : X → ℝ), IsOpen T ∧ p ∈ T ∧ ContinuousOn E T ∧ E p = c p ∧
      (∀ x ∈ T, c x + g x = E x) ∧ ∀ U ⊆ T, IsOpen U → IsSideIndicator U C g := by
  classical
  obtain ⟨T, Up, Um, E, hT, hpT, -, hUp, hUm, -, -, hd, hun, -, -, hE, hEp, hEm⟩ :=
    h.sides p hp univ univ_mem
  have hm : ∀ x ∈ Um, x ∉ Up := fun x hx hx' => disjoint_left.1 hd hx' hx
  have hval : ∀ x ∈ T, c x + ((if x ∈ Up then 1 else 0 : ℤ) : ℝ) = E x := fun x hx => by
    split_ifs with hx'
    · rw [hEp x hx', Int.cast_one]
    · rw [hEm x ⟨hx, hx'⟩, Int.cast_zero, add_zero]
  -- both sides reach each point of the cut
  have key : ∀ U ⊆ T, IsOpen U → ∀ q ∈ C ∩ U, ∀ v : ℤ,
      ∃ᶠ x in 𝓝 q, x ∈ U \ C ∧ (if x ∈ Up then 1 else 0 : ℤ) ≠ v := by
    intro U hUT hU q hq v hv
    obtain ⟨V, Vp, Vm, G, hV, hqV, hVU, -, -, -, -, hd', hun', hp', hm', hG, hGp, hGm⟩ :=
      h.sides q hq.1 U (hU.mem_nhds hq.2)
    have hlim : ∀ {W : Set X} {r : ℝ}, q ∈ closure W → W ⊆ V \ C → (∀ x ∈ W, G x = c x + r) →
        E q - G q = v - r := fun {W r} hqW hW hr => by
      have : (𝓝[W] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hqW
      refine tendsto_nhds_unique (f := fun x => E x - G x) (l := 𝓝[W] q) (((hE.continuousAt
        (hT.mem_nhds (hUT hq.2))).sub (hG.continuousAt (hV.mem_nhds hqV))).tendsto.mono_left
          nhdsWithin_le_nhds) (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hv] with x hx hxv
      have hxU : x ∈ U := hVU (hW hx).1
      rw [← hval x (hUT hxU), hr x hx, of_not_not fun h' => hxv ⟨⟨hxU, (hW hx).2⟩, h'⟩]
      ring
    have h₁ := hlim (r := 1) hp' (subset_union_left.trans hun'.subset) hGp
    have h₀ := hlim (r := 0) hm' (subset_union_right.trans hun'.subset) fun x hx =>
      (hGm x ⟨(hun'.subset (.inr hx)).1, fun h' => disjoint_left.1 hd' h' hx⟩).trans
        (add_zero _).symm
    linarith
  refine ⟨T, fun x => if x ∈ Up then 1 else 0, E, hT, hpT, hE,
    hEm p ⟨hpT, fun hx => (hun.subset (.inl hx)).2 hp⟩, hval, fun U hUT hU =>
      ⟨fun x hx => ?_, fun x _ => ?_, fun q hq => ?_, fun q hq => ?_⟩⟩
  · refine ContinuousAt.continuousWithinAt ?_
    rcases hun.symm.subset ⟨hUT hx.1, hx.2⟩ with hx | hx
    · exact (continuousAt_const (y := (1 : ℤ))).congr
        (eventually_of_mem (hUp.mem_nhds hx) fun y hy => (if_pos hy).symm)
    · exact (continuousAt_const (y := (0 : ℤ))).congr
        (eventually_of_mem (hUm.mem_nhds hx) fun y hy => (if_neg (hm y hy)).symm)
  · by_cases hx : x ∈ Up <;> simp [hx]
  · refine mem_closure_iff_frequently.2 ((key U hUT hU q hq 0).mono fun x hx => ⟨hx.1, ?_⟩)
    by_contra h'
    exact hx.2 (if_neg fun hx' => h' (if_pos hx'))
  · exact mem_closure_iff_frequently.2 ((key U hUT hU q hq 1).mono fun x hx =>
      ⟨hx.1, if_neg fun hx' => hx.2 (if_pos hx')⟩)

variable {S : Type} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Circle → S}
  {F G : CutFamily S (Fin d)} (hF : ∀ k, F.curve k = range (a k))
  (hG : ∀ k, G.curve k = range (b k)) {n m : Fin d → ℤ} {L : C(S, ℝ)} {f : S → ℤ}
  (hf : ∀ x ∉ F.union ∪ G.union, liftValue F G n m L x = f x)
include hF hG hf

/-- **The values of a lift near a crossing** of two cuts. -/
theorem isSideSum_of_liftValue {i j : Fin d} {p : S} (hp : p ∈ range (a i)) (hp' : p ∈ range (b j))
    {e : ℤ} (he : liftValue F G n m L p = e) : IsSideSum a b f i j p e (n i) (m j) := by
  classical
  rw [← hF] at hp
  rw [← hG] at hp'
  obtain ⟨T, g, E, hT, hpT, hE, hEp, hgE, hg⟩ := exists_sideIndicator (F.isCut i) hp
  obtain ⟨T', g', E', hT', hpT', hE', hEp', hgE', hg'⟩ := exists_sideIndicator (G.isCut j) hp'
  set R : S → ℝ := fun x => L x - (n i * E x + F.combo (Function.update n i 0) x) -
    (m j * E' x + G.combo (Function.update m j 0) x) with hR
  have h0 : ∀ {F : CutFamily S (Fin d)} {i} (n : Fin d → ℤ), p ∈ F.curve i → ∀ k, p ∈ F.curve k →
      Function.update n i 0 k = 0 := fun {F i} n hi k hk => by
    rw [F.eq_of_mem hk hi, Function.update_self]
  have hRc : ContinuousAt R p := (L.continuous.continuousAt.sub ((continuousAt_const.mul
    (hE.continuousAt (hT.mem_nhds hpT))).add (F.continuousAt_combo _ (h0 n hp)))).sub
      ((continuousAt_const.mul (hE'.continuousAt (hT'.mem_nhds hpT'))).add
        (G.continuousAt_combo _ (h0 m hp')))
  have hRp : R p = e := by
    rw [← he, liftValue, F.combo_eq_add n i, G.combo_eq_add m j, hR]
    simp only [hEp, hEp']
    ring
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 (hRc.eventually
    (Metric.ball_mem_nhds (R p) one_pos))
  refine ⟨T ∩ T' ∩ U, g, g', (hT.inter hT').inter hUo, ⟨⟨hpT, hpT'⟩, hpU⟩, hF i ▸ hp, hG j ▸ hp',
    hF i ▸ hg _ (fun x hx => hx.1.1) ((hT.inter hT').inter hUo),
    hG j ▸ hg' _ (fun x hx => hx.1.2) ((hT.inter hT').inter hUo), fun z hz hza hzb => ?_⟩
  have hval := hf z fun h => h.elim (fun h => hza ?_) fun h => hzb ?_
  · have key : R z = f z - n i * g z - m j * g' z := by
      rw [← hval, liftValue, F.combo_eq_add n i, G.combo_eq_add m j, hR]
      simp only [← hgE z hz.1.1, ← hgE' z hz.1.2]
      ring
    have h1 : |(f z - n i * g z - m j * g' z : ℝ) - e| < 1 := by
      rw [← key, ← hRp]
      exact hU z hz.2
    have h2 : |f z - n i * g z - m j * g' z - e| < 1 := by exact_mod_cast h1
    linarith [Int.abs_lt_one_iff.1 h2]
  · obtain ⟨k, hk⟩ := F.mem_union.1 h
    exact mem_iUnion.2 ⟨k, hF k ▸ hk⟩
  · obtain ⟨k, hk⟩ := G.mem_union.1 h
    exact mem_iUnion.2 ⟨k, hG k ▸ hk⟩

omit hF hG hf in
/-- **The point measure of a periodic domain** is the sum of the values of a lift at the points, up
to a constant. -/
theorem pointMeasure_eq_sum_liftValue {E : PointedDiagram} {F G : CutFamily E.Surface (Fin E.d)}
    (hF : ∀ k, F.curve k = range (E.lower k)) (hG : ∀ k, G.curve k = range (E.upper k))
    {n m : Fin E.d → ℤ} {L : C(E.Surface, ℝ)} {B O : Set E.Surface}
    (hL : IsPeriodicLift F G B n m L)
    {P : E.Surface → ℤ} (hf : ∀ x ∉ F.union ∪ G.union, liftValue F G n m L x = P x)
    (hP : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet E.lower)
      (Manifold3.circleSet E.upper) O P) (x : E.Generator) {q : Fin E.d → E.Surface}
    (hq : ∀ k, q k ∈ range (E.lower k)) (hx : SymmetricProductSpace.mk q = x.1) :
    (pointMeasure (range ∘ E.lower) (range ∘ E.upper) P x.1 : ℝ) =
      ∑ k, liftValue F G n m L (q k) + (∑ k, (n k : ℝ) + ∑ k, (m k : ℝ)) / 2 := by
  obtain ⟨r, hr, hrx⟩ := x.2.2
  obtain ⟨π, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q r).1 (hx.trans hrx.symm)
  have key : ∀ k, (pointMeasureAt (range ∘ E.lower) (range ∘ E.upper) P (q k) : ℝ) =
      liftValue F G n m L (q k) + ((n k : ℝ) + m (π.symm k)) / 2 := fun k => by
    obtain ⟨e, he⟩ := hL.exists_int (q k)
    have h := (isSideSum_of_liftValue hF hG hf (hq k) (by simpa using hr (π.symm k)) he
      ).pointMeasureAt_eq E.isCurveFamily_lower E.isCurveFamily_upper
        (DomainBoundary.eq_on_regions_of_isPeriodicDomain hP)
        (E.isCrossing_of_mem_points x (hx ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩))
    rw [h, he]
    push_cast
    ring
  rw [← hx, IND.pointMeasure_mk]
  push_cast
  simp only [key, Finset.sum_add_distrib, ← Finset.sum_div,
    Equiv.sum_comp π.symm fun k => (m k : ℝ)]

end RefinedNotions.SignedNaturality
