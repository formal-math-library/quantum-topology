import Canon.Lemmas.Skein.Cut.CrossingFamily
import Canon.Lemmas.Skein.SLnCut.TransverseSlide
import Canon.Lemmas.Skein.Wall.HeightShear
import Canon.Skein.SLn.Web

/-!
# Crossings of the wall and vertical shears

A curve transverse to a wall meets it at isolated times and there has nonzero horizontal
velocity.  A vertical shear by a smooth function of the surface that vanishes on the boundary
separates the heights of finitely many points over the wall.

## Main results

* `Skein.SLnCut.isTransverseAtB_of_deriv_ne_zero`: transversality read in a wall chart.
* `Skein.SLnCut.finite_crossingTimes`: finitely many crossings.
* `Skein.SLnCut.exists_diffeomorph_family_injOn_snd`: heights are separated.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.SLnCut

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S]

variable {o : Manifold.Orientation I S} {A : Set S}

/-- A curve with nonzero derivative of the first coordinate of a wall chart is transverse to the
wall. -/
theorem isTransverseAtB_of_deriv_ne_zero
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o A e ψ) {γ : ℝ → S} {t : ℝ}
    (hsrc : γ t ∈ e.source) (hd : deriv (fun t => e (γ t) 0) t ≠ 0) :
    IsTransverseAtB I A γ t := by
  refine ⟨e.source, e.open_source.mem_nhds hsrc, fun x => e x 0, ?_, ?_, _, hd,
    (differentiableAt_of_deriv_ne_zero hd).hasDerivAt⟩
  · exact (contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).contMDiff.comp_contMDiffOn
      hψ.contMDiffOn_chart
  · ext z
    exact ⟨fun h => ⟨h.2, (hψ.mem_wall_iff z h.2).1 h.1⟩,
      fun h => ⟨(hψ.mem_wall_iff z h.1).2 h.2, h.1⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A curve transverse to a set has nonzero horizontal velocity at the crossing. -/
theorem curveVelocity_fst_ne_zero {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ}
    {t : ℝ} (hF : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun t => (F t).proj) s) (hs : s ∈ 𝓝 t)
    (h : IsTransverseAtB I A (fun t => (F t).proj.1) t) :
    (show E × ℝ from curveVelocity F s t).1 ≠ 0 := by
  obtain ⟨U, hU, φ, hφ, -, d, hd, hder⟩ := h
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun t => (F t).proj) t :=
    (hF.contMDiffAt hs).mdifferentiableAt (by simp)
  have hφd : MDifferentiableAt I 𝓘(ℝ) φ (F t).proj.1 :=
    (hφ.contMDiffAt hU).mdifferentiableAt (by simp)
  have h1 := hφd.hasMFDerivAt.comp t ((hasMFDerivAt_fst (F t).proj).comp t hγ.hasMFDerivAt)
  have h2 := hasMFDerivAt_unique h1 hder.hasFDerivAt.hasMFDerivAt
  intro h0
  refine hd ?_
  have h3 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h2
  have h4 : (show E × ℝ from curveVelocity F s t) =
      mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun t => (F t).proj) t (1 : ℝ) :=
    congrArg (fun L : ℝ →L[ℝ] E × ℝ => L 1)
      (mfderivWithin_of_mem_nhds hs :
        mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun t => (F t).proj) s t = _)
  rw [h4] at h0
  refine (Eq.trans ?_ h3.symm).trans ?_
  · simp
  · show mfderiv I 𝓘(ℝ) φ (F t).proj.1
      (show E × ℝ from mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun t => (F t).proj) t (1 : ℝ)).1 = 0
    exact (congrArg (mfderiv I 𝓘(ℝ) φ (F t).proj.1) h0).trans (map_zero _)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A curve transverse to a closed set meets it at finitely many times of a compact set. -/
theorem finite_crossingTimes (hA : IsClosed A) {γ : ℝ → S} {K : Set ℝ} (hK : IsCompact K)
    (hcont : ContinuousOn γ K)
    (h : ∀ t ∈ K, γ t ∈ A → ContinuousAt γ t ∧ IsTransverseAtB I A γ t) :
    {t ∈ K | γ t ∈ A}.Finite := by
  have hT : IsCompact {t ∈ K | γ t ∈ A} :=
    hK.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hK.isClosed hA) fun t ht => ht.1
  have hev : ∀ t ∈ {t ∈ K | γ t ∈ A}, {r | γ r ∈ A → r = t} ∈ 𝓝 t := fun t ht => by
    have h' := (h t ht.1 ht.2).2.eventually_notMem_nhdsNE (h t ht.1 ht.2).1
    rw [eventually_nhdsWithin_iff] at h'
    filter_upwards [h'] with r hr hrA
    by_contra hne
    exact hr hne hrA
  obtain ⟨T, hTK, hTc⟩ := hT.elim_nhds_subcover _ hev
  refine T.finite_toSet.subset fun r hr => ?_
  obtain ⟨t, ht, hrt⟩ := mem_iUnion₂.1 (hTc hr)
  exact (hrt hr.2).symm ▸ ht

variable {n nC nE : ℕ} {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The points of circles and edges. -/
theorem mem_fst_webFrames_iff {p : S × ℝ} :
    p ∈ Sigma.fst '' webFrames c e ↔
      (∃ i t, (c i t).proj = p) ∨ ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, (e j t).proj = p := by
  constructor
  · rintro ⟨x, hx | hx, rfl⟩ <;> obtain ⟨i, t, ht, a, b, d, -, -, rfl⟩ := mem_iUnion.1 hx
    · exact .inl ⟨i, t, rfl⟩
    · exact .inr ⟨i, t, ht, rfl⟩
  · rintro (⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩)
    · exact ⟨_, .inl (mem_iUnion.2 ⟨i, t, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩), rfl⟩
    · exact ⟨_, .inr (mem_iUnion.2 ⟨j, t, ht, 1, 1, 0, one_pos, one_pos, rfl⟩), rfl⟩

omit [FiniteDimensional ℝ E] in
/-- A web transverse to a closed set has finitely many points over it. -/
theorem finite_webPoints_over (hA : IsClosed A) (h : IsWebParam n c e)
    (hc : ∀ i t, (c i t).proj.1 ∈ A → IsTransverseAtB I A (fun t => (c i t).proj.1) t)
    (he : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj.1 ∈ A →
      t ∈ Ioo (0 : ℝ) 1 ∧ IsTransverseAtB I A (fun t => (e j t).proj.1) t) :
    {p | p ∈ Sigma.fst '' webFrames c e ∧ p.1 ∈ A}.Finite := by
  refine ((finite_iUnion fun i => (finite_crossingTimes hA (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (γ := fun t => (c i t).proj.1)
      (continuous_fst.comp_continuousOn ((h.1 i).1.1.continuousOn.mono (subset_univ _)))
      fun t _ ht => ⟨continuous_fst.continuousAt.comp
        ((contMDiffOn_univ.1 (h.1 i).1.1) t).continuousAt, hc i t ht⟩).image
        fun t => (c i t).proj).union
    (finite_iUnion fun j => (finite_crossingTimes hA (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (γ := fun t => (e j t).proj.1)
      (continuous_fst.comp_continuousOn (h.2.1 j).1.1.continuousOn)
      fun t ht ht' => ⟨continuous_fst.continuousAt.comp ((h.2.1 j).1.1.continuousOn.continuousAt
        (Icc_mem_nhds (he j t ht ht').1.1 (he j t ht ht').1.2)), (he j t ht ht').2⟩).image
        fun t => (e j t).proj)).subset ?_
  rintro p ⟨hp, hpA⟩
  rcases mem_fst_webFrames_iff.1 hp with ⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩
  · have hper : Function.Periodic (fun t => (c i t).proj) 1 := fun t =>
      congrArg Bundle.TotalSpace.proj ((h.1 i).2.1 t)
    have hfr : (c i (Int.fract t)).proj = (c i t).proj := by
      simpa [Int.self_sub_floor] using hper.sub_int_mul_eq (x := t) ⌊t⌋
    exact .inl (mem_iUnion.2 ⟨i, Int.fract t,
      ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, by rw [hfr]; exact hpA⟩, hfr⟩)
  · exact .inr (mem_iUnion.2 ⟨j, t, ⟨ht, hpA⟩, rfl⟩)

/-- Finitely many points of the wall get any prescribed values of some smooth function vanishing
on the boundary and on a given closed set off the wall. -/
theorem exists_contMDiff_prescribed [T2Space S]
    (hchart : ∀ x ∈ A, ∃ e ψ, IsWallChart o A e ψ ∧ x ∈ e.source) {P : Finset S}
    (hP : ↑P ⊆ A) {Q : Set S} (hQ : IsClosed Q) (hQA : Disjoint Q A) (v : S → ℝ) :
    ∃ a : S → ℝ, ContMDiff I 𝓘(ℝ) ∞ a ∧ (∀ x ∈ I.boundary S, a x = 0) ∧
      (∀ x ∈ Q, a x = 0) ∧ ∀ x ∈ P, a x = v x := by
  classical
  have key : ∀ x ∈ P, ∃ a : S → ℝ, ContMDiff I 𝓘(ℝ) ∞ a ∧ (∀ y ∈ I.boundary S, a y = 0) ∧
      a x = 1 ∧ ∀ y, (y ∈ P ∧ y ≠ x) ∨ y ∈ Q → a y = 0 := by
    intro x hx
    obtain ⟨e, ψ, hψ, hxe⟩ := hchart x (hP hx)
    set Z : Set S := ↑(P.erase x) ∪ Q
    have hO : IsOpen (e '' (e.source ∩ Zᶜ)) :=
      e.isOpen_image_of_subset_source
        (e.open_source.inter ((P.erase x).finite_toSet.isClosed.union hQ).isOpen_compl)
        inter_subset_left
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO (e x)
      ⟨x, ⟨hxe, by simp [Z, Set.disjoint_right.1 hQA (hP hx)]⟩, rfl⟩
    let β : ContDiffBump (e x) := ⟨r / 4, r / 2, by positivity, by linarith⟩
    refine ⟨fun y => e.source.indicator (fun y => β (e y)) y,
      (hψ.contMDiff_extend β.contDiff β.hasCompactSupport).1,
      (hψ.contMDiff_extend β.contDiff β.hasCompactSupport).2, ?_, fun y hy => ?_⟩
    · beta_reduce
      rw [indicator_of_mem hxe]
      exact β.eventuallyEq_one.eq_of_nhds
    · by_cases hye : y ∈ e.source
      · beta_reduce
        rw [indicator_of_mem hye]
        by_contra hne0
        have h1 : e y ∈ Metric.ball (e x) (r / 2) := by
          rw [← β.support_eq]
          exact hne0
        obtain ⟨z, ⟨hze, hz⟩, hzy⟩ := hrO (Metric.ball_subset_ball (by linarith) h1)
        rw [e.injOn hze hye hzy] at hz
        exact hz (hy.imp (fun h => by simp [h.1, h.2]) _root_.id)
      · exact indicator_of_notMem hye _
  choose! b hb hbb hb1 hb0 using key
  refine ⟨fun y => ∑ x ∈ P, v x * b x y,
    ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · exact contMDiff_finsetSum fun x hx => contMDiff_const.mul (hb x hx)
  · exact Finset.sum_eq_zero fun x hx => by rw [hbb x hx y hy, mul_zero]
  · exact Finset.sum_eq_zero fun x hx => by rw [hb0 x hx y (.inr hy), mul_zero]
  · beta_reduce
    rw [Finset.sum_eq_single y (fun x hx hne => by rw [hb0 x hx y (.inl ⟨hy, hne.symm⟩), mul_zero])
      (fun h => absurd hy h), hb1 y hy, mul_one]

/-- **Separating heights.**  A vertical shear which fixes the points over a given closed set off
the wall carries finitely many points over the wall to points of different heights. -/
theorem exists_diffeomorph_family_injOn_snd [T2Space S]
    (hchart : ∀ x ∈ A, ∃ e ψ, IsWallChart o A e ψ ∧ x ∈ e.source) {P : Set (S × ℝ)}
    (hP : P.Finite) (hPA : ∀ p ∈ P, p.1 ∈ A) {Q : Set S} (hQ : IsClosed Q)
    (hQA : Disjoint Q A) :
    ∃ Φ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × S × ℝ => Φ q.1 q.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ v x, x.1 ∈ I.boundary S → Φ v x = x) ∧ (∀ v x, x.1 ∈ Q → Φ v x = x) ∧
      (∀ v x, (Φ v x).1 = x.1) ∧ InjOn (fun p => (Φ 1 p).2) P := by
  classical
  set B : Finset S := hP.toFinset.image Prod.fst
  obtain ⟨idx, hidx⟩ : ∃ idx : S → ℕ, InjOn idx B :=
    ⟨fun x => if h : x ∈ B then (B.equivFin ⟨x, h⟩ : ℕ) else 0, fun x hx y hy hxy => by
      beta_reduce at hxy
      rw [dif_pos (Finset.mem_coe.1 hx), dif_pos (Finset.mem_coe.1 hy)] at hxy
      exact congrArg Subtype.val (B.equivFin.injective (Fin.ext hxy))⟩
  obtain ⟨R, hR⟩ := (hP.image fun p => ‖p.2‖).bddAbove
  set M : ℝ := 2 * |R| + 1
  obtain ⟨a, ha, hab, haQ, haP⟩ := exists_contMDiff_prescribed hchart (P := B)
    (by intro x hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx; exact hPA p (by simpa using hp))
    hQ hQA fun x => M * idx x
  have hsh : ∀ w : ℝ, ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun x : S × ℝ => (x.1, x.2 + w * a x.1) := fun w =>
    contMDiff_fst.prodMk (contMDiff_snd.add (contMDiff_const.mul (ha.comp contMDiff_fst)))
  let Φ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ) := fun w =>
    { toFun := fun x => (x.1, x.2 + w * a x.1)
      invFun := fun x => (x.1, x.2 + -w * a x.1)
      left_inv := fun x => Prod.ext rfl (by ring)
      right_inv := fun x => Prod.ext rfl (by ring)
      contMDiff_toFun := hsh w
      contMDiff_invFun := hsh (-w) }
  refine ⟨Φ, ?_, fun x => Prod.ext rfl (show x.2 + 0 * a x.1 = x.2 by simp),
    fun v x hx => Prod.ext rfl (show x.2 + v * a x.1 = x.2 by simp [hab _ hx]),
    fun v x hx => Prod.ext rfl (show x.2 + v * a x.1 = x.2 by simp [haQ _ hx]),
    fun v x => rfl, ?_⟩
  · exact (contMDiff_fst.comp contMDiff_snd).prodMk ((contMDiff_snd.comp contMDiff_snd).add
      (contMDiff_fst.mul (ha.comp (contMDiff_fst.comp contMDiff_snd))))
  · intro p hp q hq hpq
    have hval : ∀ p ∈ P, a p.1 = M * idx p.1 ∧ |p.2| ≤ |R| := fun p hp =>
      ⟨haP _ (Finset.mem_image.2 ⟨p, by simpa using hp, rfl⟩),
        (hR ⟨p, hp, rfl⟩).trans (le_abs_self R)⟩
    obtain ⟨hpa, hpR⟩ := hval p hp
    obtain ⟨hqa, hqR⟩ := hval q hq
    change p.2 + 1 * a p.1 = q.2 + 1 * a q.1 at hpq
    rw [one_mul, one_mul, hpa, hqa] at hpq
    have hb : ∀ m k : ℕ, m < k → ∀ x y : ℝ, |x| ≤ |R| → |y| ≤ |R| → x + M * m ≠ y + M * k := by
      intro m k hmk x y hx hy heq
      have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hmk
      have hM : M * (m + 1) ≤ M * k := mul_le_mul_of_nonneg_left this (by positivity)
      simp only [M] at *
      linarith [abs_le.1 hx, abs_le.1 hy]
    rcases lt_trichotomy (idx p.1) (idx q.1) with hlt | heq | hlt
    · exact absurd hpq (hb _ _ hlt _ _ hpR hqR)
    · have h1 : p.1 = q.1 := hidx (Finset.mem_image.2 ⟨p, by simpa using hp, rfl⟩)
        (Finset.mem_image.2 ⟨q, by simpa using hq, rfl⟩) heq
      exact Prod.ext h1 (by rw [heq] at hpq; linarith)
    · exact absurd hpq.symm (hb _ _ hlt _ _ hqR hpR)

end Skein.SLnCut
