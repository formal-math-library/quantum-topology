import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Manifold.Surface.FibreBands
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.InitialLevel

/-!
# Circles dual to an action on a tree

An action of the fundamental group of a closed surface on a tree without inversions gives finitely
many disjoint circles with bands, labelled by edges, their complement by vertices, so that each
band crosses from one end of the edge of its circle to the other.

## Main definitions

* `Canon.DualCurves`: such circles with their labels.

## Main results

* `Canon.nonempty_dualCurves`: they exist.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real unitInterval

namespace Canon

open Path TreePotential

/-- If the potential of the edge `ab` is in `(0, 1)` and passes its threshold then `b` is the
vertex favoured by all edges at it. -/
theorem TreePotential.isSink_of_potential_mem {V ι : Type*} [Fintype ι] {T : SimpleGraph V}
    {w : ι → ℝ} {z : ι → V} {thr : V → V → ℝ} (hT : T.IsTree) (h0 : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (hthr : ∀ u v, T.Adj u v → 0 < thr u v ∧ thr v u = 1 - thr u v) {a b : V}
    (hab : T.Adj a b) (hlt : thr a b < potential T w z a b) (h : potential T w z a b < 1) :
    IsSink T w z thr b := fun x hx => by
  rcases eq_or_ne x a with rfl | hne
  · exact hlt
  have hne' : s(b, x) ≠ s(a, b) := fun he => by
    rcases Sym2.eq_iff.1 he with ⟨h2, -⟩ | ⟨-, h2⟩
    exacts [hab.ne h2.symm, hne h2]
  have hb := onSide_self hab.symm
  have ha : OnSide T b x a := onSide_of_adj hT hx hab.symm
    (fun he => hne' (he.symm.trans Sym2.eq_swap)) (onSide_self hx)
  have h2 := potential_away_lt (z := z) hT h0 h1 hab hx
    ⟨hb, onSide_of_adj hT hab.symm hx (by rwa [Sym2.eq_swap (a := b) (b := a)]) hb, ha⟩
  rw [potential_symm (z := z) hT h1 hx]
  linarith [(hthr b x hx).1, (hthr b x hx).2]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

/-- The middle circles of a family of bands. -/
def bandCores {ι : Type*} (e : ι → ℝ × ℝ → M) : Set M :=
  ⋃ c, e c '' (univ ×ˢ {0})

/-- The segment of a band from the middle circle to a point. -/
def bandSegment {e : ℝ × ℝ → M} (he : IsAnnularBand (𝓡 2) e) (x s : ℝ) :
    Path (e (x, 0)) (e (x, s)) :=
  (Path.segment (0 : ℝ) s).map (f := fun t => e (x, t))
    (he.contMDiff.continuous.comp (continuous_const.prodMk continuous_id))

theorem bandSegment_mem {e : ℝ × ℝ → M} (he : IsAnnularBand (𝓡 2) e) (x s : ℝ) (t : I) :
    bandSegment he x s t ∈ range e :=
  mem_range_self _

/-- Disjoint banded circles labelled by the edges of a tree, their complement by its vertices, each
band crossing from the first end of the edge of its circle to the second. -/
structure DualCurves {V : Type*} (T : SimpleGraph V) (x₀ : M)
    [MulAction (FundamentalGroup M x₀) V] where
  /-- The number of circles. -/
  card : ℕ
  /-- The bands about them. -/
  band : Fin card → ℝ × ℝ → M
  isAnnularBand : ∀ c, IsAnnularBand (𝓡 2) (band c)
  pairwise_disjoint : Pairwise (Disjoint on fun c => range (band c))
  /-- The labels of the complement. -/
  vertex : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) (bandCores band)ᶜ
  /-- The labels of the circles. -/
  edge : Labelling (fun (g : FundamentalGroup M x₀) (e : V × V) => g • e) (bandCores band)
  adj : ∀ x hx p, T.Adj (edge.toFun x hx p).1 (edge.toFun x hx p).2
  vertex_band : ∀ c x s (h0 : band c (x, 0) ∈ bandCores band)
    (hs : band c (x, s) ∈ (bandCores band)ᶜ) (p : Path.Homotopic.Quotient x₀ (band c (x, 0))),
      (s < 0 → vertex.toFun _ hs (p.trans (.mk (bandSegment (isAnnularBand c) x s))) =
        (edge.toFun _ h0 p).1) ∧
      (0 < s → vertex.toFun _ hs (p.trans (.mk (bandSegment (isAnnularBand c) x s))) =
        (edge.toFun _ h0 p).2)

variable (S : ClosedOrientedManifold 2) {x₀ : S.carrier} {V : Type*}
  [MulAction (FundamentalGroup S.carrier x₀) V]

/-- An action on a tree without inversions gives dual circles. -/
theorem nonempty_dualCurves {T : SimpleGraph V} (hT : T.IsTree)
    (hadj : TreeSplitting.PreservesAdj (FundamentalGroup S.carrier x₀) T)
    (hinv : TreeSplitting.NoInversion (FundamentalGroup S.carrier x₀) T) :
    Nonempty (DualCurves T x₀) := by
  classical
  obtain ⟨root⟩ := hT.1.nonempty
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  -- small discs with labels
  choose B hBo hxB hBs using exists_isOpen_isSimplyConnected_of_model (𝓡 2) (M := S.carrier)
  let L₀ : Labelling (fun (g : FundamentalGroup S.carrier x₀) (v : V) => g • v)
      (∅ : Set S.carrier) :=
    ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ _ h => h.elim⟩
  choose L hL using fun x => exists_labelling_of_simple L₀ root (B := B x)
    (isPathConnected_iff_pathConnectedSpace.2
      (by have := (hBs x).simplyConnectedSpace; infer_instance))
    (fun a b η η' hη hη' =>
      (hBs x).path_homotopic (range_subset_iff.2 hη) (range_subset_iff.2 hη'))
    fun a ha => absurd ha.2 id
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover B hBo
    fun x _ => mem_iUnion.2 ⟨x, hxB x⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 2) isClosed_univ
    (fun i : t => B i) (fun i => hBo i) fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨pos, hpos, hposiff⟩ := exists_orientation hinv
  let D : BandData T x₀ t :=
    { dom := fun i => B i
      isOpen_dom := fun i => hBo i
      label := fun i => L i
      weight := fun i => f i
      continuous_weight := fun i => (f i).contMDiff.continuous
      weight_nonneg := fun i x => f.nonneg i x
      sum_weight := fun x => by
        rw [← finsum_eq_sum_of_fintype]
        exact f.sum_eq_one (mem_univ x)
      tsupport_subset := hf
      root := root
      isTree := hT
      preservesAdj := hadj
      pos := pos
      pos_smul := hpos
      pos_iff := hposiff }
  have hh : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ D.height D.band := fun x hx => by
    obtain ⟨p, e, he⟩ := id hx
    exact (ContMDiffAt.congr_of_eventuallyEq
      (contMDiff_finsetSum fun i _ => (f i).contMDiff.mul contMDiff_const).contMDiffAt
      (D.eventuallyEq_height he)).contMDiffWithinAt
  -- the height read as an angle
  let ang : ℝ → ℝ := fun r => Real.smoothTransition (3 * r - 1)
  let θ : S.carrier → Circle := fun x =>
    if x ∈ D.band then Circle.exp (2 * π * ang (D.height x)) else 1
  set K : Set S.carrier := {x ∈ D.band | D.height x ∈ Icc (1 / 3 : ℝ) (2 / 3)}
  have hK : IsClosed K :=
    D.isClosed_band_preimage isClosed_Icc (Icc_subset_Ioo (by norm_num) (by norm_num))
  have hθK : ∀ x ∉ K, θ x = 1 := fun x hx => by
    simp only [θ, ang]
    split_ifs with h
    · rcases not_and_or.1 (fun h' => hx ⟨h, h'⟩ : ¬ ((1 / 3 : ℝ) ≤ D.height x ∧
        D.height x ≤ 2 / 3)) with h' | h'
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 3 * D.height x - 1 ≤ 0), mul_zero,
          Circle.exp_zero]
      · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 * D.height x - 1), mul_one,
          Circle.exp_two_pi]
    · rfl
  have hang : ContDiff ℝ ∞ fun r => (Circle.exp (2 * π * ang r) : ℂ) := by
    simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
        contDiff_const)))).mul contDiff_const).cexp
  have hθs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => (θ x : ℂ) := fun x => by
    by_cases hx : x ∈ D.band
    · refine ContMDiffAt.congr_of_eventuallyEq (hang.contMDiff.contMDiffAt.comp x
        (hh.contMDiffAt (D.isOpen_band.mem_nhds hx))) ?_
      filter_upwards [D.isOpen_band.mem_nhds hx] with y hy
      simp [θ, hy]
    · refine ContMDiffAt.congr_of_eventuallyEq (contMDiffAt_const (c := (1 : ℂ))) ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun h => hx h.1] with y hy
      simp [hθK y hy]
  have hθc : Continuous θ := hθs.continuous.subtype_mk fun x => (θ x).2
  obtain ⟨β, hβ, hreg⟩ := exists_regularValue_offValue S (θ := ⟨θ, hθc⟩) hθs
  rw [abs_le] at hβ
  have hexp : ∀ a b : ℝ, 0 < a → a < 1 → b ∈ Icc (0 : ℝ) 1 →
      Circle.exp (2 * π * b) = Circle.exp (2 * π * a) → b = a := fun a b ha ha' hb h => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
    have hk' : b = a + k := mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hk]; ring)
    obtain rfl : k = 0 := by
      have h1 : (k : ℝ) < 1 := by linarith [hb.2]
      have h2 : (-1 : ℝ) < k := by linarith [hb.1]
      norm_cast at h1 h2
      omega
    simpa using hk'
  -- the height of the level
  obtain ⟨r, hr, hrβ⟩ := intermediate_value_Icc zero_le_one
    Real.smoothTransition.continuous.continuousOn
    (show β ∈ Icc (Real.smoothTransition 0) (Real.smoothTransition 1) by
      rw [Real.smoothTransition.zero, Real.smoothTransition.one]
      exact ⟨by linarith [hβ.1], by linarith [hβ.2]⟩)
  set c₀ : ℝ := (r + 1) / 3 with hc₀
  have hcang : ang c₀ = β := by rw [← hrβ]; show Real.smoothTransition _ = _; congr 1; rw [hc₀]; ring
  have hc : c₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hlevel : ∀ {x} {s : ℝ}, 0 < s → s < 1 → θ x = Circle.exp (2 * π * s) →
      x ∈ D.band ∧ ang (D.height x) = s ∧ 3 * D.height x - 1 ∈ Icc (0 : ℝ) 1 :=
        fun {x s} h0 h1 h => by
    have hxK : x ∈ K := by
      by_contra hx
      rw [hθK x hx, show (1 : Circle) = Circle.exp (2 * π * 0) by simp] at h
      exact h0.ne (hexp s 0 h0 h1 ⟨le_rfl, zero_le_one⟩ h)
    refine ⟨hxK.1, hexp s _ h0 h1 ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      ?_, by linarith [hxK.2.1], by linarith [hxK.2.2]⟩
    simpa [θ, hxK.1] using h
  obtain ⟨n, e, he, hdis, hO, hcore, hangle⟩ := exists_fibreBands (θ := ⟨θ, hθc⟩) hθs hreg
    D.isOpen_band fun x hx => (hlevel (by linarith [hβ.1]) (by linarith [hβ.2]) hx).1
  have hcores : bandCores e = {x ∈ D.band | D.height x = c₀} := by
    ext x
    have hiff : x ∈ bandCores e ↔ θ x = Circle.exp (2 * π * β) := by
      refine Iff.trans ?_ (hcore x).symm
      simp [bandCores]
    refine hiff.trans ⟨fun h => ?_, fun ⟨hx, h⟩ => ?_⟩
    · obtain ⟨hx, hs, hI⟩ := hlevel (by linarith [hβ.1]) (by linarith [hβ.2]) h
      refine ⟨hx, ?_⟩
      have hr' : r = 3 * D.height x - 1 :=
        smoothTransition_strictMonoOn.injOn hr hI (hrβ.trans hs.symm)
      rw [hc₀, hr']; ring
    · simp only [θ, if_pos hx, h, hcang]
  obtain ⟨Lc, hLc⟩ := D.exists_vertexLabelling hc
  obtain ⟨Le, hLe⟩ := D.exists_edgeLabelling
  refine ⟨{
    card := n
    band := e
    isAnnularBand := he
    pairwise_disjoint := hdis
    vertex := Lc.restrict (compl_subset_compl.2 hcores.ge)
    edge := Le.restrict fun x hx => (hcores.le hx).1
    adj := fun x hx p => (hLe x (hcores.le hx).1 p).1
    vertex_band := fun c x s h0 hs p => ?_ }⟩
  set y := e c (x, s) with hy
  set p' := p.trans (.mk (bandSegment (he c) x s)) with hp'
  have hyb : y ∈ D.band := hO c (mem_range_self _)
  have hedge : Le.toFun y hyb p' = Le.toFun _ (hcores.le h0).1 p :=
    Le.map_path _ _ _ hyb p _ fun t => hO c (bandSegment_mem _ _ _ t)
  have hband := hLe y hyb p'
  rw [hedge] at hband
  obtain ⟨s', hs', hθy, hpos', hneg'⟩ := hangle c (x, s)
  rw [abs_lt] at hs'
  have hangy : ang (D.height y) = s' :=
    (hlevel (by linarith [hs'.1, hβ.1]) (by linarith [hs'.2, hβ.2]) hθy).2.1
  have hmono : Monotone ang := fun a b hab => Real.smoothTransition.monotone (by linarith)
  set uv := Le.toFun _ (hcores.le h0).1 p
  have hpot := D.height_eq hband
  have hsink : ∀ v, IsSink T (fun i => D.weight i y) (D.labels y p') (D.thr c₀) v →
      Lc.toFun y (compl_subset_compl.2 hcores.ge hs) p' = v := fun v hv =>
    isSink_unique hT (fun i => D.weight_nonneg i y) (D.sum_weight y) (D.thr_spec hc)
      (hLc y _ p') hv
  refine ⟨fun hlt => hsink _ ?_, fun hlt => hsink _ ?_⟩
  · have hlow : D.height y < c₀ := lt_of_not_ge fun h => by
      have := hmono h
      linarith [hneg' hlt]
    have hsymm := D.pot_symm y p' y hband.1
    refine isSink_of_potential_mem hT (fun i => D.weight_nonneg i y) (D.sum_weight y)
      (D.thr_spec hc) hband.1.symm ?_ ?_
    · show D.thr c₀ uv.2 uv.1 < D.pot y p' y (uv.2, uv.1)
      rw [BandData.thr, if_neg ((D.pos_iff _ _ hband.1).1 hband.2.1), hsymm, ← hpot]
      linarith
    · show D.pot y p' y (uv.2, uv.1) < 1
      rw [hsymm, ← hpot]
      linarith [(D.height_mem_Ioo hyb).1]
  · have hhigh : c₀ < D.height y := lt_of_not_ge fun h => by
      have := hmono h
      linarith [hpos' hlt]
    refine isSink_of_potential_mem hT (fun i => D.weight_nonneg i y) (D.sum_weight y)
      (D.thr_spec hc) hband.1 ?_ ?_
    · show D.thr c₀ uv.1 uv.2 < D.pot y p' y (uv.1, uv.2)
      rw [BandData.thr, if_pos hband.2.1]
      linarith
    · show D.pot y p' y (uv.1, uv.2) < 1
      linarith [(D.height_mem_Ioo hyb).2]

end Canon

end
