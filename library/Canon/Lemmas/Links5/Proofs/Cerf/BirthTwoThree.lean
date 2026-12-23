/-
Births of a 2-handle and a 3-handle, and those of the proof.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bend.Slide
import Canon.Lemmas.Links5.Proofs.Cerf.Isotopies
import Canon.Lemmas.Links5.Proofs.Cerf.PlanarUnknot
import Canon.Published5.Cerf.HandleMove

/-!
# Births of a 2-handle and a 3-handle

A solid torus is born about the boundary of a disc in the level; in the proof it is born as a planar
unknot in a cylinder.  Up to isotopies of the nodes before and after the birth both are the same.

## Main results

* `Links5.Cerf.exists_isBirthTwoThree`: every such birth is one of the proof.
* `Links5.Cerf.exists_published_isBirthTwoThree`: every birth of the proof is one of these.
* `Links5.Cerf.exists_isBirthTwoThree_iff`: attaching links differ by isotopies and one birth in
  both senses or in none.
-/

open Set Filter Function Metric HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {A B : Node M} {N N' : Published5.Cerf.AttachingLink M} {h : M → ℝ} {m : ℕ}

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- Isotopic tubes in the level of a regular node of the proof. -/
theorem isProofIsotopy_of_areIsotopicTubes (hA : A.IsRegular) (e : Fin m ≃ Fin A.count)
    {T : Fin m → ℝ × ℂ → M} (h : AreIsotopicTubes A.level (fun i => A.tube (e i)) T) :
    IsProofIsotopy A ⟨A.cut, m, T⟩ :=
  ⟨hA, ⟨hA.contMDiff_cut, hA.mfderiv_ne_zero, h.right⟩,
    .inr (.inl (isTubeIsotopy_of_areIsotopicTubes rfl rfl e (Equiv.refl _) h))⟩

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- Reflected tubes in the level of a regular node of the proof. -/
theorem isProofIsotopy_reflection (hA : A.IsRegular) (σ : Fin A.count → Bool) :
    IsProofIsotopy A ⟨A.cut, A.count, fun i p => A.tube i (p.1, reflection (σ i) p.2)⟩ := by
  exact ⟨hA, ⟨hA.contMDiff_cut, hA.mfderiv_ne_zero, isTubeSystem_reflection hA.isTubeSystem σ⟩,
    .inr (.inr ⟨rfl, rfl, Equiv.refl _,
      fun i => ⟨0, 1, _, .inl rfl, reflection_eq (σ i), fun s w => by simp⟩⟩)⟩

variable [CompactSpace M]

/-- **A birth of a 2-handle and a 3-handle is one of the proof**, up to isotopies before and
after. -/
theorem exists_isBirthTwoThree (hA : Shows A N) (hB : Shows B N') (h : N.IsBirthTwoThree N') :
    ∃ A₁ B₁ : Node M, Relation.EqvGen IsProofIsotopy A A₁ ∧ A₁.IsBirthTwoThree B₁ ∧
      Relation.EqvGen IsProofIsotopy B₁ B := by
  obtain ⟨hcut, e, d, hkeep, hd, hdi, hdd, hdl, hcore, hframe⟩ := h
  obtain ⟨a, ha⟩ := hA.exists_equiv
  obtain ⟨b, hb⟩ := hB.exists_equiv
  have hh := N.contMDiff_cut
  have hreg : ∀ x, N.cut x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N.cut x ≠ 0 := fun x hx h0 => by
    obtain ⟨v, hv⟩ := (N.isRegularValue_cut x hx).2 (1 : ℝ)
    exact one_ne_zero (α := ℝ) (hv.symm.trans (DFunLike.congr_fun h0 v))
  have hl : ∀ _ : Fin N'.numTubes, (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := fun _ => by norm_num
  have hw : ∀ w, ‖shrinkDisc (1 / 2) w‖ ≤ 1 := fun w =>
    (norm_shrinkDisc_le (by norm_num) le_rfl w).trans (by norm_num)
  -- the tubes after the birth, made thinner
  have hTB : IsTubeSystem {x | N.cut x = 0} fun i => B.tube (b i) := by
    rw [← hcut, ← hB.level_eq]
    exact hB.isRegular.isTubeSystem.reindex b
  set U : Fin N'.numTubes → ℝ × ℂ → M := shrinkTubes (fun _ => 1 / 2) fun i => B.tube (b i)
  have hU : ∀ i p, U i p = N'.tube i (p.1, shrinkDisc (1 / 2) p.2) := fun i p => hb i _ _ (hw _)
  have hUk : ∀ k p, U (e (some k)) p = N.tube k (p.1, shrinkDisc (1 / 2) p.2) := fun k p => by
    rw [hU, hkeep k _ _ (hw _)]
  have hUs : IsTubeSystem {x | N.cut x = 0} U := hTB.shrinkTubes hl
  -- the tubes before the birth fill a closed set
  set C : Set M := ⋃ i, A.closedTube i
  have hC : IsClosed C := isClosed_iUnion_of_finite fun i =>
    (hA.isRegular.isTubeSystem.isCompact_tube_image i 1).isClosed
  have hmemC : ∀ x, x ∈ C ↔ ∃ k t w, ‖w‖ ≤ 1 ∧ N.tube k (t, w) = x := fun x => by
    refine mem_iUnion.trans ⟨fun ⟨i, ⟨t, w⟩, hp, hx⟩ => ?_, fun ⟨k, t, w, hw, hx⟩ =>
      ⟨a k, (t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩, (ha k t w hw).trans hx⟩⟩
    obtain ⟨k, rfl⟩ := a.surjective i
    have hw := mem_closedBall_zero_iff.1 hp.2
    exact ⟨k, t, w, hw, (ha k t w hw).symm.trans hx⟩
  have hsome : ∀ i, i ≠ e none → ∃ k, e (some k) = i := fun i hi => by
    obtain ⟨_ | k, rfl⟩ := e.surjective i
    exacts [absurd rfl hi, ⟨k, rfl⟩]
  have hframe' : ∀ t : ℝ, ∀ᶠ u : ℝ in 𝓝[>] 0, U (e none) (t, u) ∈ d '' closedBall 0 1 := fun t => by
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ shrinkDisc (1 / 2) u = r :=
      ⟨1 / 2 / √(1 + (1 - (1 / 2) ^ 2) * ‖(u : ℂ)‖ ^ 2) * u, by positivity, by
        rw [shrinkDisc, Complex.real_smul, Complex.ofReal_mul]⟩
    have hr1 := hw u
    rw [hr, Complex.norm_real, Real.norm_of_nonneg hr0] at hr1
    rw [hU, hr]
    exact hframe t r ⟨hr0, hr1⟩
  obtain ⟨Φ, hΦ, hΦi, hΦd, hΦl, hΦC, P, hP, hP1, hP0, σ, hσ⟩ := exists_isotopic_planar hh hreg hUs
    (i₀ := e none) hd hdi hdd (fun z hz => (hdl z hz).1) hC (fun z hz hzC => by
      obtain ⟨k, t, w, hw, hx⟩ := (hmemC _).1 hzC
      exact (hdl z hz).2 k t w hw hx.symm) (fun i hi p => by
        obtain ⟨k, rfl⟩ := hsome i hi
        exact (hmemC _).2 ⟨k, p.1, _, hw p.2, (hUk k p).symm⟩) (fun t => by
          rw [hU, Circle.coe_exp, ← hcore]
          simp [shrinkDisc]) hframe'
  have hP' : (⟨N.cut, N'.numTubes, P⟩ : Node M).IsRegular := ⟨hh, hreg, hP⟩
  refine ⟨⟨N.cut, N.numTubes, fun k => U (e (some k))⟩, ⟨N.cut, N'.numTubes, P⟩, ?_,
    ⟨rfl, rfl, (Equiv.optionEquivSumPUnit _).symm.trans e, Φ, hΦ, hΦi, hΦd, hΦl, fun k => ?_,
      fun k => hP1 _ fun h => by simpa using e.injective h, hP0⟩, ?_⟩
  · have hTA := hA.isRegular.isTubeSystem.reindex a
    have key := hTA.areIsotopicTubes_shrinkTubes (l := fun _ => 1 / 2) fun _ => by norm_num
    have e' : shrinkTubes (fun _ => 1 / 2) (fun k => A.tube (a k)) = fun k => U (e (some k)) :=
      funext fun k => funext fun p => (ha k _ _ (hw p.2)).trans (hUk k p).symm
    rw [e'] at key
    have hs : IsTubeSystem {x | N.cut x = 0} fun k => U (e (some k)) := by
      obtain ⟨H, -, hH, -, h1⟩ := id key
      exact hA.level_eq ▸ h1 ▸ hH 1
    exact .rel _ _ ⟨hA.isRegular, ⟨hh, hreg, hs⟩, .inr (.inl
      (isTubeIsotopy_of_areIsotopicTubes hA.low_eq.symm hA.level_eq.symm a (Equiv.refl _) key))⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, -, hq⟩
    exact hΦC p hp (hq ▸ (hmemC _).2 ⟨k, q.1, _, hw q.2, (hUk k q).symm⟩)
  · have h1 := isProofIsotopy_reflection hP' σ
    have hlev : B.level = {x | N.cut x = 0} := by rw [hB.level_eq, hcut]
    have hlow : B.low = {x | N.cut x < 0} := by rw [hB.low_eq, hcut]
    exact .trans _ _ _ (.rel _ _ h1) (.symm _ _ (.rel _ _ ⟨hB.isRegular, h1.2.1, .inr (.inl
      (isTubeIsotopy_of_areIsotopicTubes hlow.symm hlev.symm b (Equiv.refl _)
        (hlev ▸ (hTB.areIsotopicTubes_shrinkTubes hl).trans hσ)))⟩))

omit [CompactSpace M] in
/-- **A birth of the proof of a pair of indices two and three is the birth of a 2-handle and a
3-handle**, up to isotopies after the birth. -/
theorem exists_published_isBirthTwoThree (hA : Shows A N) (hB : Shows B N')
    (h : A.IsBirthTwoThree B) :
    ∃ N₂, N.IsBirthTwoThree N₂ ∧ Relation.EqvGen IsIsotopy N₂ N' := by
  obtain ⟨hlow, hlev, e, Φ, hΦ, hΦi, hΦd, hΦl, hdis, hold, hnew⟩ := h
  obtain ⟨a, ha⟩ := hA.exists_equiv
  set e' : Option (Fin N.numTubes) ≃ Fin B.count :=
    ((Equiv.optionEquivSumPUnit _).trans (a.sumCongr (Equiv.refl Unit))).trans e with he'
  -- the framing of the plane points outwards, that of the disc inwards
  have hturn := areIsotopicTubes_neg hB.isRegular.isTubeSystem (e (.inr ()))
  set T : Fin B.count → ℝ × ℂ → M := fun i p =>
    B.tube i (p.1, if i = e (.inr ()) then -p.2 else p.2) with hT
  have hlevN : B.level = {x | N.cut x = 0} := hlev.trans hA.level_eq
  have hTN : IsTubeSystem {x | N.cut x = 0} T := hlevN ▸ hturn.right
  have hB₂ := isProofIsotopy_of_areIsotopicTubes hB.isRegular (Equiv.refl _) hturn
  have hshow : Shows ⟨B.cut, B.count, T⟩ (withTube N (isTubeFamily_of_isTubeSystem hTN)) :=
    ⟨hB₂.2.1, hlow.trans hA.low_eq, hlevN, Equiv.refl _, fun _ _ _ _ => rfl⟩
  refine ⟨_, ?_, (eqvGen_isIsotopy_iff hshow hB).2 (.symm _ _ (.rel _ _ hB₂))⟩
  -- the disc of the plane
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, -, hψ1, -⟩ :=
    Manifold.exists_radialSqueeze (E := ℂ) zero_le_one (b := 4) (by norm_num)
  have hψd : ∀ w, Injective (fderiv ℝ ψ w) := fun w => injective_fderiv_of_leftInverse
    ((hσ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hψb w)))).differentiableAt
      (by simp)) (hψ.differentiable (by simp) w) (Eventually.of_forall hσψ)
  have hmem : ∀ z, (ψ z, (0 : ℝ)) ∈ unknotDomain := fun z => ⟨hψb z, by simp⟩
  have hj : ContDiff ℝ ∞ fun z => (ψ z, (0 : ℝ)) := hψ.prodMk contDiff_const
  have hΦat : ∀ z, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Φ (ψ z, 0) := fun z =>
    hΦ.contMDiffAt (isOpen_unknotDomain.mem_nhds (hmem z))
  have hd : ContMDiff 𝓘(ℝ, ℂ) (𝓡 4) ∞ (Φ ∘ fun z => (ψ z, (0 : ℝ))) := fun z =>
    ContMDiffAt.comp z (hΦat z) (hj.contMDiff z)
  have hnone : ∀ t w, ‖w‖ ≤ 1 → T (e (.inr ())) (t, w) = Φ (planarTube t (-w)) := fun t w hw => by
    simp only [hT, if_pos]
    exact hnew t (-w) ((norm_neg w).trans_le hw)
  refine ⟨rfl, e', Φ ∘ fun z => (ψ z, 0), fun k t w hw => ?_, hd, fun z hz z' hz' h => ?_,
    fun z hz => ?_, fun z hz => ⟨?_, fun k t w hw h => ?_⟩, fun t => ?_, fun t u hu => ?_⟩
  · show T (e (.inl (a k))) (t, w) = _
    rw [hT, ← ha k t w hw]
    simp only [e.injective.eq_iff, reduceCtorEq, if_false, hold]
  · have := congrArg Prod.fst (hΦi (hmem z) (hmem z') h)
    exact (hσψ z).symm.trans ((congrArg σ this).trans (hσψ z'))
  · have hjz : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) (fun z => (ψ z, (0 : ℝ))) z
        ((fderiv ℝ ψ z).prod 0) :=
      ((hψ.differentiable (by simp) z).hasFDerivAt.prodMk (hasFDerivAt_const 0 z)).hasMFDerivAt
    rw [(((hΦat z).mdifferentiableAt (by simp)).hasMFDerivAt.comp z hjz).mfderiv]
    exact (hΦd _ (hmem z)).comp fun v v' h => hψd z (congrArg Prod.fst h)
  · have h1 := hΦl (hmem z)
    rw [hA.level_eq] at h1
    exact h1
  · refine disjoint_left.1 (hdis (a k)) ⟨_, hmem z, rfl⟩ ⟨(t, w), ⟨mem_univ _,
      mem_closedBall_zero_iff.2 hw⟩, (ha k t w hw).trans h.symm⟩
  · show T (e (.inr ())) (t, 0) = _
    rw [hnone t 0 (by simp)]
    refine congrArg Φ (Prod.ext ?_ (by simp [planarTube]))
    have h1 : ‖Complex.exp (t * Complex.I)‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I t).le
    simp [planarTube, hψ1 _ h1, Circle.coe_exp]
  · have h1 : ‖(u : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hu.1]
      exact hu.2
    have h2 : ‖((1 + (-(u : ℂ)).re / 8 : ℝ) : ℂ) * (Circle.exp t : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.neg_re, Complex.ofReal_re,
        Real.norm_of_nonneg (by linarith [hu.2])]
      linarith [hu.1]
    refine ⟨_, mem_closedBall_zero_iff.2 h2, ?_⟩
    show _ = T (e (.inr ())) (t, u)
    rw [hnone t u h1]
    refine congrArg Φ (Prod.ext (hψ1 _ h2) (by simp [planarTube]))

/-- **Births of a 2-handle and a 3-handle are those of the proof**: two attaching links differ by
isotopies and such a birth if and only if the nodes of the proof which show them do. -/
theorem exists_isBirthTwoThree_iff (hA : Shows A N) (hB : Shows B N') :
    (∃ N₁ N₂, Relation.EqvGen IsIsotopy N N₁ ∧ N₁.IsBirthTwoThree N₂ ∧
      Relation.EqvGen IsIsotopy N₂ N') ↔
    ∃ A₁ B₁, Relation.EqvGen IsProofIsotopy A A₁ ∧ A₁.IsBirthTwoThree B₁ ∧
      Relation.EqvGen IsProofIsotopy B₁ B :=
  exists_iff_of_shows exists_isBirthTwoThree (fun hA hB h =>
    ⟨_, (exists_published_isBirthTwoThree hA hB h).imp fun _ h => ⟨.refl _, h⟩⟩) hA hB

end Links5.Cerf
