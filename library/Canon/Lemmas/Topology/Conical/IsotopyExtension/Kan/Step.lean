/-
Correcting a family of open embeddings along the image of a projection.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Kan.Family
import Canon.Lemmas.Topology.OpenCone
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Correcting a family along the image of a projection

Let `F` and `D` be families of open embeddings over `E`, the second one factoring through a
projection `π` which does not increase the norm, and let them agree on a cone `O` which `π`
preserves.  If isotopies in the target extend, `F` can be changed off `O` so as to agree with `D`
on the image of `π`.  This is done on larger and larger compact sets: a move `P` extends the
isotopy from the common value at the origin to the present family, and in its coordinates the
isotopy towards `D` stands still where the earlier stage is right.

## Main results

* `Topology.IsOpenEmbeddingFamily.exists_stage`: one compact stage.
* `Topology.IsOpenEmbeddingFamily.exists_correct`: the corrected family.
-/

open Set Filter Metric

noncomputable section

namespace Topology

open PartialFamily

/-- A conically smooth stratified space is weakly locally compact: the links are compact. -/
theorem ConicallySmoothStratifiedSpace.weaklyLocallyCompactSpace
    (X : ConicallySmoothStratifiedSpace) : WeaklyLocallyCompactSpace X.carrier where
  exists_compact_mem_nhds x := by
    obtain ⟨φ, hφ, w, rfl⟩ := X.str.exists_mem_range_map x
    have := X.str.compactSpace_link hφ
    obtain ⟨K, hK, hKw⟩ := exists_compact_mem_nhds w
    exact ⟨φ.map '' K, hK.image (X.str.isOpenEmbedding_map hφ).continuous,
      (X.str.isOpenEmbedding_map hφ).isOpenMap.image_mem_nhds hKw⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : ConicallySmoothStratifiedSpace} {F D G : E × X.carrier → Y.carrier} {π : E →L[ℝ] E}

namespace IsOpenEmbeddingFamily

/-- Where a move extends a transition, it gives the value of the second family. -/
private theorem eventually_fn_eq {a b : E × X.carrier → Y.carrier}
    (ha : IsOpenEmbeddingFamily E a) (hb : IsOpenEmbeddingFamily E b) {Ψ : PartialFamily E Y}
    {z : E × X.carrier}
    (h : (z.1, a z) ∈ interior {w | Ψ.fn w = (ha.transition hb).fn w}) :
    ∀ᶠ w in 𝓝 z, Ψ.fn (w.1, a w) = b w :=
  ((ha.1.continuous.tendsto z).eventually (isOpen_interior.mem_nhds h)).mono fun w hw =>
    (interior_subset hw : (w.1, a w) ∈ {w | Ψ.fn w = (ha.transition hb).fn w}).trans
      (ha.transition_fn hb w)

variable [FiniteDimensional ℝ E]

/-- One stage: agreement with `D` on the image of `π` near a compact product is enlarged to a
bigger one, keeping the family near the smaller one and on `O`. -/
theorem exists_stage (hY : IsotopyExtensionIn Y univ) (hG : IsOpenEmbeddingFamily E G)
    (hD : IsOpenEmbeddingFamily E D) (hπ : ∀ u, π (π u) = π u) (hπn : ∀ u, ‖π u‖ ≤ ‖u‖)
    (hDπ : ∀ u x, D (π u, x) = D (u, x)) {O : Set E} (h0 : (0 : E) ∈ O)
    (hO : ∀ u ∈ O, ∀ τ : ℝ, τ • u ∈ O)
    (hOD : ∀ u ∈ O, ∀ x, D (u, x) = G (π u, x)) {r r' : ℝ} (hr : r ≤ r')
    {K K' : Set X.carrier} (hK : IsCompact K) (hK' : IsCompact K') (hKK' : K ⊆ K')
    (hS : ∀ z ∈ closedBall (0 : E) r ×ˢ K, ∀ᶠ w in 𝓝 z, G (π w.1, w.2) = D w) :
    ∃ G', IsOpenEmbeddingFamily E G' ∧ (∀ u ∈ O, ∀ x, G' (u, x) = G (u, x)) ∧
      (∀ z ∈ closedBall (0 : E) r ×ˢ K, ∀ᶠ w in 𝓝 z, G' w = G w) ∧
      ∀ z ∈ closedBall (0 : E) r' ×ˢ K', ∀ᶠ w in 𝓝 z, G' (π w.1, w.2) = D w := by
  -- the value at the origin, as a constant family
  let J : E × X.carrier → Y.carrier := fun z => D (0, z.2)
  have hJ : IsOpenEmbeddingFamily E J := hD.pullback (A := fun _ => (0 : E)) contDiff_const
  have hG0 : ∀ x, G (0, x) = D (0, x) := fun x => by rw [hOD 0 h0 x, map_zero]
  have hJc : Continuous fun z : E × X.carrier => (z.1, J z) :=
    continuous_fst.prodMk hJ.continuous
  have hball : ∀ {s : ℝ} {u : E}, u ∈ closedBall (0 : E) s → ∀ {σ : ℝ}, σ ∈ Icc (0 : ℝ) 1 →
      σ • u ∈ closedBall (0 : E) s ∧ σ • π u ∈ closedBall (0 : E) s := by
    intro s u hu σ hσ
    simp only [mem_closedBall_zero_iff] at hu ⊢
    constructor <;> rw [norm_smul, Real.norm_of_nonneg hσ.1]
    exacts [(mul_le_of_le_one_left (norm_nonneg _) hσ.2).trans hu,
      (mul_le_of_le_one_left (norm_nonneg _) hσ.2).trans ((hπn u).trans hu)]
  let C : Set (E × Y.carrier) := (fun z => (z.1, J z)) '' closedBall (0 : E) r' ×ˢ K'
  have hC : IsCompact C := ((isCompact_closedBall 0 r').prod hK').image hJc
  -- the move from the value at the origin to `G`
  let T₁ : PartialFamily (ℝ × E) Y := (hJ.transition hG).pullback (fun p => p.1 • p.2)
    (contDiff_fst.smul contDiff_snd)
  have hT₁ : T₁.StartsAtId := fun e y hy => by
    obtain ⟨⟨t, x⟩, hx⟩ := hy
    obtain rfl : D (0, x) = y := congrArg Prod.snd hx
    simp only [T₁, pullback_fn]
    refine (hJ.transition_fn hG ((0 : ℝ) • e, x)).trans ?_
    rw [zero_smul]
    exact hG0 x
  obtain ⟨P, hP⟩ := hY E T₁ C univ ∅ hT₁ hC isOpen_univ (by simp) isClosed_empty
    (fixedNear_empty _) (by
      rintro _ ⟨⟨u, x⟩, -, rfl⟩ τ -
      exact ⟨⟨(τ • u, x), rfl⟩, mem_univ _⟩)
  let N : Set (E × Y.carrier) := interior {w | P.fn w = (hJ.transition hG).fn w}
  have hCN : C ⊆ N := fun z hz => by
    refine mem_interior_iff_mem_nhds.2 ((hP.exact_near z hz).mono fun w hw => hw.2.trans ?_)
    simp [T₁]
  have hPG : ∀ {u : E} {x : X.carrier}, (u, J (u, x)) ∈ N → P.fn (u, D (0, x)) = G (u, x) :=
    fun {u x} h => (interior_subset h : (u, J (u, x)) ∈ _).trans (hJ.transition_fn hG (u, x))
  -- the isotopy which is left, in the coordinates of `P`
  let U : Set ((ℝ × E) × Y.carrier) := (fun w => (w.1.1 • π w.1.2, w.2)) ⁻¹' N
  have hU : IsOpen U := isOpen_interior.preimage (by fun_prop)
  let L : PartialFamily (ℝ × E) Y :=
    (((hJ.transition hD).pullback (fun p : ℝ × E => p.1 • p.2)
      (contDiff_fst.smul contDiff_snd)).restr hU).trans
    (P.symm.pullback (fun p : ℝ × E => p.1 • π p.2)
      (contDiff_fst.smul (π.contDiff.comp contDiff_snd)))
  have hLmem : ∀ (τ : ℝ) (u : E) (x : X.carrier), (τ • π u, D (0, x)) ∈ N →
      ((τ, u), D (0, x)) ∈ L.source ∧
        L.fn ((τ, u), D (0, x)) = P.symm.fn (τ • π u, D (τ • u, x)) := by
    intro τ u x h
    have h' : ((τ, u), D (0, x)) ∈ (((hJ.transition hD).pullback (fun p : ℝ × E => p.1 • p.2)
        (contDiff_fst.smul contDiff_snd)).restr hU).source := ⟨⟨(τ • u, x), rfl⟩, h⟩
    refine ⟨mem_trans_source.2 ⟨h', hP.isMove.mem_target _⟩, (fn_trans h').trans ?_⟩
    exact congrArg (fun y => P.symm.fn (τ • π u, y)) (hJ.transition_fn hD (τ • u, x))
  have hLsrc : ∀ {w}, w ∈ L.source → ∃ x, w.2 = D (0, x) ∧ (w.1.1 • π w.1.2, w.2) ∈ N := by
    intro w hw
    obtain ⟨⟨⟨t, x⟩, hx⟩, hw'⟩ := (mem_trans_source.1 hw).1
    exact ⟨x, (congrArg Prod.snd hx).symm, hw'⟩
  -- where `D` is already `G`, this isotopy stands still
  have hLfix : ∀ (τ : ℝ) (u : E) (x : X.carrier), (τ • π u, D (0, x)) ∈ N →
      D (τ • u, x) = G (τ • π u, x) → L.fn ((τ, u), D (0, x)) = D (0, x) := by
    intro τ u x h hDG
    rw [(hLmem τ u x h).2, hDG, ← hPG h]
    exact hP.isMove.symm_fn_fn (τ • π u, D (0, x))
  have hL : L.StartsAtId := fun e y hy => by
    obtain ⟨x, rfl, h⟩ := hLsrc hy
    exact hLfix 0 e x h (by simp [hG0])
  have hLtriv : ∀ u ∈ O, L.TrivialAt u := fun u hu τ y hy => by
    obtain ⟨x, rfl, h⟩ := hLsrc hy
    exact hLfix τ u x h (by rw [hOD _ (hO u hu τ), map_smul])
  let A : Set (E × Y.carrier) := (fun z => (z.1, J z)) '' closedBall (0 : E) r ×ˢ K
  have hA : IsClosed A := (((isCompact_closedBall 0 r).prod hK).image hJc).isClosed
  have hAC : A ⊆ C := image_mono (prod_mono (closedBall_subset_closedBall hr) hKK')
  have hLA : L.clamp.FixedNear A := by
    rintro _ ⟨⟨u₀, x₀⟩, hz, rfl⟩
    have hev : ∀ᶠ z in 𝓝 (u₀, x₀), ∀ σ ∈ Icc (0 : ℝ) 1,
        (σ • π z.1, J z) ∈ N ∧ G (π (σ • z.1), z.2) = D (σ • z.1, z.2) := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun σ hσ => ?_
      have hb := hball hz.1 hσ
      have h₁ : ∀ᶠ q in 𝓝 ((u₀, x₀), σ), (q.2 • π q.1.1, J q.1) ∈ N :=
        (((by fun_prop : Continuous fun q : (E × X.carrier) × ℝ => q.2 • π q.1.1).prodMk
          (hJ.continuous.comp continuous_fst)).tendsto ((u₀, x₀), σ)).eventually
            (isOpen_interior.mem_nhds (hCN (hAC ⟨(σ • π u₀, x₀), ⟨hb.2, hz.2⟩, rfl⟩)))
      have h₂ : ∀ᶠ q in 𝓝 ((u₀, x₀), σ), G (π (q.2 • q.1.1), q.1.2) = D (q.2 • q.1.1, q.1.2) :=
        ((by fun_prop : Continuous fun q : (E × X.carrier) × ℝ =>
          (q.2 • q.1.1, q.1.2)).tendsto ((u₀, x₀), σ)).eventually (hS (σ • u₀, x₀) ⟨hb.1, hz.2⟩)
      exact h₁.and h₂
    have hev' := (hJ.1.isOpenMap.image_mem_nhds hev)
    filter_upwards [hev'] with w hw τ
    obtain ⟨⟨u, x⟩, hux, rfl⟩ := hw
    obtain ⟨h1, h2⟩ := hux _ ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
    refine ⟨(hLmem _ u x h1).1, ?_⟩
    rw [clamp_fn]
    exact hLfix _ u x h1 (by rw [← map_smul]; exact h2.symm)
  obtain ⟨Φ, hΦ⟩ := hY E L.clamp C univ A hL.clamp hC isOpen_univ (by simp) hA hLA (by
    rintro _ ⟨⟨u, x⟩, hz, rfl⟩ τ -
    refine ⟨(hLmem _ u x (hCN ⟨(Real.smoothTransition τ • π u, x), ⟨(hball hz.1
      ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩).2, hz.2⟩, rfl⟩)).1,
      mem_univ _⟩)
  -- the move, and the new family
  let Ψ : PartialFamily E Y := P.symm.trans (Φ.trans P)
  have hΨ : Ψ.IsMove := hP.isMove.symm.trans (hΦ.isMove.trans hP.isMove)
  have hΨfn : ∀ u y, Ψ.fn (u, y) = P.fn (u, Φ.fn (u, P.symm.fn (u, y))) := fun u y =>
    (fn_trans (hP.isMove.mem_target (u, y))).trans (fn_trans (hΦ.isMove.mem_source _))
  have hΨO : ∀ u ∈ O, ∀ y, Ψ.fn (u, y) = y := fun u hu y => by
    rw [hΨfn, hΦ.trivial u (hLtriv u hu).clamp]
    exact hP.isMove.fn_symm_fn (u, y)
  refine ⟨fun z => Ψ.fn (z.1, G z), (hΨ.isOpenEmbeddingFamily (hΨO 0 h0)).comp hG,
    fun u hu x => hΨO u hu _, fun z hz => ?_, fun z hz => ?_⟩
  · have hzA : (z.1, J z) ∈ A := ⟨z, hz, rfl⟩
    filter_upwards [eventually_fn_eq hJ hG (hCN (hAC hzA)),
      (hJc.tendsto z).eventually (hΦ.fixed _ hzA)] with w hw hw'
    show Ψ.fn (w.1, G w) = G w
    rw [hΨfn, ← hw, hP.isMove.symm_fn_fn (w.1, J w), hw']
  · obtain ⟨u₀, x₀⟩ := z
    have hv : π u₀ ∈ closedBall (0 : E) r' := by
      simpa using (hball hz.1 (right_mem_Icc.2 zero_le_one)).2
    have hzC : (π u₀, J (π u₀, x₀)) ∈ C := ⟨(π u₀, x₀), ⟨hv, hz.2⟩, rfl⟩
    have hc : Continuous fun w : E × X.carrier => (π w.1, w.2) := by fun_prop
    filter_upwards [(hc.tendsto (u₀, x₀)).eventually
        ((hJc.tendsto (π u₀, x₀)).eventually (hΦ.exact_near _ hzC)),
      (hc.tendsto (u₀, x₀)).eventually
        ((hJc.tendsto (π u₀, x₀)).eventually (isOpen_interior.mem_nhds (hCN hzC)))] with w hw hwN
    obtain ⟨u, x⟩ := w
    have hone : Real.smoothTransition (1 : ℝ) • π (π u) = π u := by
      rw [Real.smoothTransition.one, one_smul, hπ]
    have hN : (π u, D (0, x)) ∈ N := hwN
    show Ψ.fn (π u, G (π u, x)) = D (u, x)
    rw [hΨfn, ← hPG hN, hP.isMove.symm_fn_fn (π u, D (0, x))]
    rw [show Φ.fn (π u, D (0, x)) = L.fn ((Real.smoothTransition 1, π u), D (0, x)) from hw.2,
      (hLmem _ (π u) x (by rwa [hone])).2, hone, Real.smoothTransition.one, one_smul, hDπ]
    exact hP.isMove.fn_symm_fn (π u, D (u, x))

/-- **Correction along the image of a projection.** -/
theorem exists_correct [SigmaCompactSpace X.carrier] (hY : IsotopyExtensionIn Y univ)
    (hF : IsOpenEmbeddingFamily E F) (hD : IsOpenEmbeddingFamily E D)
    (hπ : ∀ u, π (π u) = π u) (hπn : ∀ u, ‖π u‖ ≤ ‖u‖)
    (hDπ : ∀ u x, D (π u, x) = D (u, x)) {O : Set E} (h0 : (0 : E) ∈ O)
    (hO : ∀ u ∈ O, ∀ τ : ℝ, τ • u ∈ O) (hOπ : ∀ u ∈ O, π u ∈ O)
    (hOD : ∀ u ∈ O, ∀ x, D (u, x) = F (π u, x)) :
    ∃ G, IsOpenEmbeddingFamily E G ∧ (∀ u ∈ O, ∀ x, G (u, x) = F (u, x)) ∧
      ∀ u x, G (π u, x) = D (u, x) := by
  have := X.weaklyLocallyCompactSpace
  obtain ⟨K⟩ : Nonempty (CompactExhaustion X.carrier) := ⟨CompactExhaustion.choice _⟩
  let S : ℕ → Set (E × X.carrier) := fun m => closedBall (0 : E) m ×ˢ K m
  let P : ℕ → (E × X.carrier → Y.carrier) → Prop := fun m G => IsOpenEmbeddingFamily E G ∧
    (∀ u ∈ O, ∀ x, G (u, x) = F (u, x)) ∧ ∀ z ∈ S m, ∀ᶠ w in 𝓝 z, G (π w.1, w.2) = D w
  have hOD' : ∀ {m G}, P m G → ∀ u ∈ O, ∀ x, D (u, x) = G (π u, x) := fun hG u hu x =>
    (hOD u hu x).trans (hG.2.1 _ (hOπ u hu) x).symm
  have hbase : ∃ G, P 0 G := by
    obtain ⟨G, h1, h2, -, h4⟩ := hF.exists_stage (K := ∅) (r := (0 : ℕ)) hY hD hπ hπn hDπ h0 hO
      hOD le_rfl isCompact_empty (K.isCompact 0) (empty_subset _) (by simp)
    exact ⟨G, h1, h2, h4⟩
  have hstep : ∀ m G, P m G → ∃ G', P (m + 1) G' ∧ ∀ z ∈ S m, ∀ᶠ w in 𝓝 z, G' w = G w := by
    intro m G hG
    obtain ⟨G', h1, h2, h3, h4⟩ := hG.1.exists_stage (r := m) (r' := ((m + 1 : ℕ) : ℝ)) hY hD hπ
      hπn hDπ h0 hO (hOD' hG) (by exact_mod_cast Nat.le_succ m) (K.isCompact m)
      (K.isCompact (m + 1)) (K.subset_succ m) hG.2.2
    exact ⟨G', ⟨h1, fun u hu x => (h2 u hu x).trans (hG.2.1 u hu x), h4⟩, h3⟩
  choose next hnext hkeep using hstep
  let Gs : ∀ m, {G // P m G} :=
    Nat.rec ⟨_, hbase.choose_spec⟩ fun m G => ⟨next m G.1 G.2, hnext m G.1 G.2⟩
  have hsucc : ∀ m, ∀ z ∈ S m, ∀ᶠ w in 𝓝 z, (Gs (m + 1)).1 w = (Gs m).1 w := fun m =>
    hkeep m (Gs m).1 (Gs m).2
  have hmono : Monotone fun m => interior (S m) := fun m m' h => interior_mono
    (prod_mono (closedBall_subset_closedBall (Nat.cast_le.2 h)) (K.subset h))
  have hS : ∀ m, S m ⊆ interior (S (m + 1)) := fun m z hz => by
    refine interior_maximal (t := ball (0 : E) ((m : ℝ) + 1) ×ˢ interior (K (m + 1))) ?_
      (isOpen_ball.prod isOpen_interior) ⟨?_, K.subset_interior_succ m hz.2⟩
    · exact prod_mono (by push_cast [S]; exact ball_subset_closedBall) interior_subset
    · have := mem_closedBall.1 hz.1
      exact mem_ball.2 (by linarith)
  have hcover : ∀ z : E × X.carrier, ∃ m, z ∈ interior (S m) := fun z => by
    obtain ⟨m, hm⟩ := K.exists_mem z.2
    obtain ⟨l, hl⟩ := exists_nat_ge ‖z.1‖
    refine ⟨max l m + 1, hS _ ⟨mem_closedBall_zero_iff.2 (hl.trans ?_),
      K.subset (le_max_right l m) hm⟩⟩
    exact_mod_cast le_max_left l m
  have hstable : ∀ {m k}, m ≤ k → ∀ z ∈ interior (S m), (Gs k).1 z = (Gs m).1 z := by
    intro m k h z hz
    induction k, h using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      exact ((hsucc k z (interior_subset (hmono hk hz))).self_of_nhds).trans ih
  classical
  let G : E × X.carrier → Y.carrier := fun z => (Gs (Nat.find (hcover z))).1 z
  have hGm : ∀ m, ∀ z ∈ interior (S m), G z = (Gs m).1 z := fun m z hz =>
    (hstable (Nat.find_min' (hcover z) hz) z (Nat.find_spec (hcover z))).symm
  have hGO : ∀ u ∈ O, ∀ x, G (u, x) = F (u, x) := fun u hu x => (Gs _).2.2.1 u hu x
  refine ⟨G, of_locally fun z z' => ?_, hGO, fun u x => ?_⟩
  · obtain ⟨m, hm⟩ := hcover z
    obtain ⟨m', hm'⟩ := hcover z'
    refine ⟨(Gs (max m m')).1, (Gs _).2.1, ?_, ?_⟩ <;>
      refine eventually_of_mem (isOpen_interior.mem_nhds ?_) (hGm (max m m'))
    exacts [hmono (le_max_left m m') hm, hmono (le_max_right m m') hm']
  · obtain ⟨m, hm⟩ := hcover (u, x)
    have hx : (u, x) ∈ S m := interior_subset hm
    have hπx : (π u, x) ∈ S m :=
      ⟨mem_closedBall_zero_iff.2 ((hπn u).trans (mem_closedBall_zero_iff.1 hx.1)), hx.2⟩
    rw [hGm (m + 1) _ (hS m hπx)]
    exact ((Gs (m + 1)).2.2.2 _ (interior_subset (hS m hx))).self_of_nhds

end IsOpenEmbeddingFamily

end Topology
