/-
Filling simplices of families in groups whose loops contract.
-/
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.Filling
import Canon.Lemmas.StatementNotions.OpenModuli.IsotopyGroup

/-!
# Groups whose loops contract

In a group with a notion of smooth families over vector spaces let every element be joined to the
unit, and let every family which is the unit for large parameters contract. Then families given on
the boundary hyperplanes of an extended simplex extend to the simplex. This is the argument of
`StableMappingClass.Classifying.fillsDiffeoFamilies_of_loopsContract` for an abstract group.

## Main results

* `StatementNotions.OpenModuli.SmoothGroup.exists_extension`.
* `StatementNotions.OpenModuli.exists_extension_isotopyGroup`.
-/

open Set Function Topology Manifold HigherBord StableMappingClass.Classifying
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

namespace SmoothGroup

variable {G : Type*} [Group G] {𝒢 : SmoothGroup G} {l : ℕ}

/-- Families given on hyperplanes, none opposite to a given vertex, extend from them by the group
law. -/
theorem exists_eq_on_faces_mul {F : Finset (Fin (l + 1))} {g : ExtSimplex l → G} (v : Fin (l + 1))
    (hv : v ∉ F)
    (hF : ∀ i ∈ F, ∃ h, 𝒢.IsSimplex h ∧ ∀ s : ExtSimplex l, s.1 i = 0 → h s = g s) :
    ∃ f, 𝒢.IsSimplex f ∧ ∀ i ∈ F, ∀ s : ExtSimplex l, s.1 i = 0 → f s = g s := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, 𝒢.one, by simp⟩
  | insert i F hi ih =>
    obtain ⟨f, hf, hfg⟩ := ih (fun h => hv (Finset.mem_insert_of_mem h))
      fun j hj => hF j (Finset.mem_insert_of_mem hj)
    obtain ⟨h, hh, hhg⟩ := hF i (Finset.mem_insert_self i F)
    have hvi : v ≠ i := fun e => hv (e ▸ Finset.mem_insert_self i F)
    let θ : Fin (l + 1) → Fin (l + 1) := Function.update id i v
    have hθi : ∀ k, θ k ≠ i := fun k => by
      rcases eq_or_ne k i with rfl | hk
      · simp [θ, hvi]
      · simp [θ, hk]
    refine ⟨fun s => f s * ((f (ExtSimplex.map θ s))⁻¹ * h (ExtSimplex.map θ s)),
      hf.mul ((hf.map θ).inv.mul (hh.map θ)), fun j hj s hs => ?_⟩
    show f s * ((f (ExtSimplex.map θ s))⁻¹ * h (ExtSimplex.map θ s)) = g s
    rcases Finset.mem_insert.1 hj with rfl | hj
    · have e : ExtSimplex.map θ s = s :=
        HigherBord.ExtSimplex.ext (ExtSimplex.pushforward_eq_self fun k hk => by
          have : k ≠ j := fun e => hk (e ▸ hs)
          simp [θ, this])
      rw [e, mul_inv_cancel_left, hhg s hs]
    · have hjv : j ≠ v := fun e => hv (e ▸ Finset.mem_insert_of_mem hj)
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      have h0 : (ExtSimplex.map θ s).1 j = 0 := by
        rw [ExtSimplex.map_val, ExtSimplex.pushforward_apply]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' := (Finset.mem_filter.1 hk).2
        rcases eq_or_ne k i with rfl | hki
        · exact absurd (by simpa [θ] using hk') (Ne.symm hjv)
        · rw [show k = j by simpa [θ, hki] using hk']; exact hs
      rw [hhg _ (ExtSimplex.pushforward_apply_of_forall_ne s.1 hθi), hfg j hj _ h0, hfg j hj s hs,
        inv_mul_cancel, mul_one]

/-- A null-homotopy relative to the boundary hyperplanes gives a family on the next simplex. -/
theorem exists_cone (v : Fin (l + 2)) {h : ExtSimplex l → G}
    {H : ℝ × (Fin (l + 1) → ℝ) → G} (hH : 𝒢.IsFamily H) (h0 : ∀ s : ExtSimplex l, H (0, s.1) = h s)
    (h1 : ∀ t x, 1 / 2 ≤ t → H (t, x) = 1)
    (hbd : ∀ t (s : ExtSimplex l) k, s.1 k = 0 → H (t, s.1) = 1) :
    ∃ F, 𝒢.IsSimplex F ∧ (∀ j ≠ v, ∀ s : ExtSimplex (l + 1), s.1 j = 0 → F s = 1) ∧
      ∀ s : ExtSimplex l, F (ExtSimplex.map v.succAbove s) = h s := by
  set χ : ℝ → ℝ := fun t => Real.smoothTransition (3 - 4 * t) with hχ
  set d : ℝ → ℝ := fun t => 1 - t * χ t with hd
  have hdpos : ∀ t, 0 < d t := by
    intro t
    have h1 := Real.smoothTransition.nonneg (3 - 4 * t)
    have h2 := Real.smoothTransition.le_one (3 - 4 * t)
    rcases le_or_gt (3 / 4) t with ht | ht
    · simp [hd, hχ, Real.smoothTransition.zero_of_nonpos (show 3 - 4 * t ≤ 0 by linarith)]
    · rcases le_or_gt t 0 with ht' | ht'
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg ht' h1]
      · nlinarith [mul_le_of_le_one_right ht'.le h2]
  have hds : ContDiff ℝ ∞ d := contDiff_const.sub (contDiff_id.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))))
  set σ : (Fin (l + 2) → ℝ) → ℝ × (Fin (l + 1) → ℝ) :=
    fun x => (x v, fun k => (d (x v))⁻¹ * x (v.succAbove k)) with hσ
  have hσs : ContDiff ℝ ∞ σ := (contDiff_apply ℝ ℝ v).prodMk (contDiff_pi.2 fun k =>
    ((hds.comp (contDiff_apply ℝ ℝ v)).inv fun x => (hdpos _).ne').mul (contDiff_apply ℝ ℝ _))
  refine ⟨fun s => H (σ s.1), 𝒢.comp hH (hσs.comp contDiff_simplexPoint), fun j hj s hs => ?_,
    fun s => ?_⟩
  · show H (σ s.1) = 1
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    rcases le_or_gt (1 / 2) (s.1 v) with ht | ht
    · exact h1 _ _ ht
    · have hd1 : d (s.1 v) = 1 - s.1 v := by
        simp [hd, hχ, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 - 4 * s.1 v by linarith)]
      refine hbd (s.1 v) ⟨fun k => (d (s.1 v))⁻¹ * s.1 (v.succAbove k), ?_⟩ k (by simp [hs])
      have := s.2
      rw [Fin.sum_univ_succAbove _ v] at this
      rw [← Finset.mul_sum, hd1, inv_mul_eq_one₀ (by linarith)]
      linarith
  · show H (σ _) = h s
    have e : σ (ExtSimplex.map v.succAbove s).1 = (0, s.1) := by
      simp [hσ, hd, ExtSimplex.map_succAbove_val_self, ExtSimplex.map_succAbove_val_succAbove]
    rw [e, h0]

/-- **What is left on one hyperplane extends.** A family that is the unit on the boundary
hyperplanes is null-homotopic relative to them when loops contract. -/
theorem exists_nullHomotopy (hpath : 𝒢.IsPathConnected) (hloops : 𝒢.LoopsContract)
    {h : ExtSimplex l → G} (hh : 𝒢.IsSimplex h)
    (hbd : ∀ (s : ExtSimplex l) k, s.1 k = 0 → h s = 1) :
    ∃ H : ℝ × (Fin (l + 1) → ℝ) → G, 𝒢.IsFamily H ∧ (∀ s : ExtSimplex l, H (0, s.1) = h s) ∧
      (∀ t x, 1 / 2 ≤ t → H (t, x) = 1) ∧
      ∀ t (s : ExtSimplex l) k, s.1 k = 0 → H (t, s.1) = 1 := by
  classical
  obtain _ | n := l
  · -- one element
    obtain ⟨K, hK, hK0, hK1⟩ := hpath (h (ExtSimplex.vertex 0))
    refine ⟨fun q => K (Real.smoothTransition (2 * q.1)), 𝒢.comp hK
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)),
      fun s => ?_, fun t x ht => ?_, fun t s k hk => ?_⟩
    · show K (Real.smoothTransition (2 * 0)) = h s
      rw [Real.smoothTransition.zero_of_nonpos (by norm_num), hK0, ExtSimplex.eq_vertex_zero s]
    · show K (Real.smoothTransition (2 * t)) = 1
      rw [Real.smoothTransition.one_of_one_le (by linarith), hK1]
    · obtain rfl : k = 0 := Fin.ext (by omega)
      have := s.2
      simp [hk] at this
  -- pushing off the boundary hyperplanes
  obtain ⟨δ, hδpos, push, hpushs, hpushsum, hpush0, hpush1, hpushzero⟩ := exists_push n
  set pushPt : ℝ → (Fin (n + 2) → ℝ) → ExtSimplex (n + 1) :=
    fun t x => ⟨push t x, hpushsum t x⟩ with hpushPt
  -- the loop
  set chart : (Fin (n + 1) → ℝ) → (Fin (n + 2) → ℝ) := fun x => Fin.cons (1 - ∑ i, x i) x
    with hchart
  have hchartsum : ∀ x, ∑ k, chart x k = 1 := fun x => by
    simp [hchart, Fin.sum_univ_succ]
  have hcharts : ContDiff ℝ ∞ chart := contDiff_pi.2 fun k => by
    refine Fin.cases ?_ (fun i => ?_) k
    · simpa [hchart] using contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i)
    · simpa [hchart] using contDiff_apply ℝ ℝ i
  set k₀ : (Fin (n + 1) → ℝ) → G := fun x => h (pushPt 1 (chart x)) with hk₀
  have hk₀f : 𝒢.IsFamily k₀ :=
    hh.comp (σ := fun x => pushPt 1 (chart x)) (hpushs.comp (contDiff_const.prodMk hcharts))
  have hCk : ∀ x k, chart x k < δ → k₀ x = 1 := fun x k hk =>
    hbd _ k (hpushzero 1 ⟨chart x, hchartsum x⟩ k (.inr ⟨le_rfl, hk.le⟩))
  obtain ⟨R, Fd, hFdf, hFd0, hFd1, hFdR⟩ := hloops n k₀ hk₀f ⟨2, fun x hx => by
    by_contra hne
    have hge : ∀ k, δ ≤ chart x k := fun k => not_lt.1 fun hk => hne (hCk x k hk)
    have hnn : ∀ k, 0 ≤ chart x k := fun k => hδpos.le.trans (hge k)
    have h1 : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      have hi : chart x i.succ = x i := by simp [hchart]
      have := Finset.single_le_sum (f := chart x) (fun k _ => hnn k) (Finset.mem_univ i.succ)
      rw [hchartsum, hi] at this
      rw [Real.norm_of_nonneg (hi ▸ hnn i.succ)]
      exact this
    linarith⟩
  set L : ℝ := ((n + 2 : ℕ) : ℝ) with hL
  have hLpos : 0 < L := by positivity
  set T : ℝ → ℝ := Real.smoothTransition with hT
  have hTI : ∀ t, T t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  -- the homotopy
  set M : ℝ := L * (max R 0) + 1 with hM
  have hMpos : 0 < M := by positivity
  set μ : ℝ → ℝ := fun t => 1 + T (8 * t - 1) * (L * M) with hμ
  set tail : (Fin (n + 2) → ℝ) → (Fin (n + 1) → ℝ) := fun x i => x i.succ with htail
  set scaled : ℝ × (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ) :=
    fun q k => 1 / L + μ q.1 * ((simplexPoint q.2).1 k - 1 / L) with hscaled
  have hscaledsum : ∀ q, ∑ k, scaled q k = 1 := fun q => by
    simp only [hscaled, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      (simplexPoint q.2).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hL]
    field_simp
    ring
  have hTs : ∀ a b : ℝ, ContDiff ℝ ∞ fun q : ℝ × (Fin (n + 2) → ℝ) => T (a * q.1 - b) :=
    fun a b => Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have hscaleds : ContDiff ℝ ∞ scaled := contDiff_pi.2 fun k => contDiff_const.add
    ((contDiff_const.add ((hTs 8 1).mul contDiff_const)).mul
      (((contDiff_apply ℝ ℝ k).comp (contDiff_simplexPoint.comp contDiff_snd)).sub contDiff_const))
  set X : ℝ × (Fin (n + 2) → ℝ) → (Fin (n + 1) → ℝ) := fun q => tail (scaled q) with hX
  have hXs : ContDiff ℝ ∞ X := contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ i.succ).comp hscaleds
  have hchartX : ∀ q, chart (X q) = scaled q := fun q => by
    have := hscaledsum q
    rw [Fin.sum_univ_succ] at this
    funext k
    refine Fin.cases ?_ (fun i => ?_) k <;> simp [hchart, hX, htail]
    linarith
  set H : ℝ × (Fin (n + 2) → ℝ) → G := fun q =>
    Fd (T (8 * q.1 - 2), X q) * (Fd (0, X q))⁻¹ * h (pushPt (8 * q.1) (scaled q)) with hH
  have hμ1 : ∀ t, T (8 * t - 1) = 1 → μ t = 1 + L * M := fun t ht => by simp [hμ, ht]
  refine ⟨H, 𝒢.mul (𝒢.mul (𝒢.comp hFdf ((hTs 8 2).prodMk hXs))
    (𝒢.inv (𝒢.comp hFdf (contDiff_const.prodMk hXs)))) (hh.comp
      (σ := fun q : ℝ × (Fin (n + 2) → ℝ) => pushPt (8 * q.1) (scaled q))
      (hpushs.comp ((contDiff_const.mul contDiff_fst).prodMk hscaleds))),
    fun s => ?_, fun t x ht => ?_, fun t s k hk => ?_⟩
  · have hc : T (8 * (0 : ℝ) - 2) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hs : scaled (0, s.1) = s.1 := by
      funext k
      simp [hscaled, hμ, hT, Real.smoothTransition.zero_of_nonpos, simplexPoint_val]
    show Fd (T (8 * 0 - 2), X (0, s.1)) * (Fd (0, X (0, s.1)))⁻¹ * h (pushPt _ _) = h s
    rw [hc, mul_inv_cancel, one_mul, hs]
    exact congrArg h (Subtype.ext (hpush0 s _ (by norm_num)))
  · show Fd (T (8 * t - 2), X (t, x)) * (Fd (0, X (t, x)))⁻¹ * h (pushPt _ _) = 1
    rw [hT, Real.smoothTransition.one_of_one_le (by linarith), hFd1, one_mul, hFd0, hk₀]
    simp only [hchartX]
    have e : pushPt (8 * t) (scaled (t, x)) = pushPt 1 (scaled (t, x)) := by
      simp [hpushPt, hpush1 (8 * t) (by linarith)]
    rw [e, inv_mul_cancel]
  · show Fd (T (8 * t - 2), X (t, s.1)) * (Fd (0, X (t, s.1)))⁻¹ * h (pushPt _ _) = 1
    have hμge : 1 ≤ μ t := by
      have := (hTI (8 * t - 1)).1
      simp only [hμ]
      nlinarith [mul_pos hLpos hMpos]
    have hsk : scaled (t, s.1) k = (1 - μ t) / L := by
      simp [hscaled, simplexPoint_val, hk]
      ring
    have h3 : h (pushPt (8 * t) (scaled (t, s.1))) = 1 := by
      refine hbd _ k (hpushzero (8 * t) ⟨scaled (t, s.1), hscaledsum _⟩ k ?_)
      rcases le_or_gt t (1 / 8) with ht | ht
      · left
        simp [hsk, hμ, hT, Real.smoothTransition.zero_of_nonpos (show 8 * t - 1 ≤ 0 by linarith)]
      · right
        refine ⟨by linarith, ?_⟩
        show scaled (t, s.1) k ≤ δ
        rw [hsk]
        exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hLpos.le) (by positivity)
    rw [h3, mul_one]
    rcases le_or_gt (8 * t - 2) 0 with ht | ht
    · rw [hT, Real.smoothTransition.zero_of_nonpos ht, mul_inv_cancel]
    · have hm := hμ1 t (Real.smoothTransition.one_of_one_le (by linarith))
      have hfar : R ≤ ‖X (t, s.1)‖ := by
        have hneg : scaled (t, s.1) k = -M := by
          rw [hsk, hm]; field_simp; ring
        have hR0 : R ≤ max R 0 := le_max_left _ _
        by_contra hlt
        push Not at hlt
        have hb : ∀ i, |scaled (t, s.1) (Fin.succ i)| ≤ max R 0 := fun i =>
          ((norm_le_pi_norm (X (t, s.1)) i).trans hlt.le).trans hR0
        have hLge : (n + 1 : ℝ) + 1 ≤ L := by simp [hL]; linarith
        have hm0 : 0 ≤ max R 0 := le_max_right _ _
        revert hneg
        refine Fin.cases ?_ (fun i => ?_) k <;> intro hneg
        · have hs := hscaledsum (t, s.1)
          rw [Fin.sum_univ_succ, hneg] at hs
          have : ∑ i : Fin (n + 1), scaled (t, s.1) i.succ ≤ ∑ _i : Fin (n + 1), max R 0 :=
            Finset.sum_le_sum fun i _ => (abs_le.1 (hb i)).2
          simp at this
          nlinarith
        · have := (abs_le.1 (hb i)).1
          rw [hneg] at this
          nlinarith
      rw [hFdR _ _ hfar, hFdR _ _ hfar]
      simp

/-- **Families given on the boundary hyperplanes extend.** -/
theorem exists_extension (hpath : 𝒢.IsPathConnected) (hloops : 𝒢.LoopsContract)
    {g : ExtSimplex (l + 1) → G}
    (hg : ∀ j : Fin (l + 2), 𝒢.IsSimplex fun s => g (ExtSimplex.map j.succAbove s)) :
    ∃ f, 𝒢.IsSimplex f ∧ ∀ (j : Fin (l + 2)) (s : ExtSimplex (l + 1)), s.1 j = 0 → f s = g s := by
  classical
  set v : Fin (l + 2) := 0
  obtain ⟨f, hf, hfg⟩ := exists_eq_on_faces_mul (𝒢 := 𝒢) (g := g) v
    (Finset.notMem_erase v Finset.univ) fun i _ =>
      ⟨fun s => g (ExtSimplex.map i.succAbove (ExtSimplex.map (Function.invFun i.succAbove) s)),
        (hg i).map _, fun s hs => congrArg g (ExtSimplex.map_faceProj i s hs)⟩
  have hfg' : ∀ i ≠ v, ∀ s : ExtSimplex (l + 1), s.1 i = 0 → f s = g s := fun i hi =>
    hfg i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
  -- what is left on the last hyperplane
  obtain ⟨H, hH, h0, h1, hHbd⟩ := exists_nullHomotopy hpath hloops
    ((hf.map v.succAbove).inv.mul (hg v)) fun s k hk => by
      rw [hfg' _ (Fin.succAbove_ne v k) _ (by rw [ExtSimplex.map_succAbove_val_succAbove, hk]),
        inv_mul_cancel]
  obtain ⟨F, hF, hF1, hFv⟩ := exists_cone v hH h0 h1 hHbd
  refine ⟨fun s => f s * F s, hf.mul hF, fun j s hs => ?_⟩
  show f s * F s = g s
  by_cases hj : j = v
  · subst hj
    obtain ⟨z, rfl⟩ : ∃ z, ExtSimplex.map v.succAbove z = s := ⟨_, ExtSimplex.map_faceProj _ s hs⟩
    rw [hFv z, mul_inv_cancel_left]
  · rw [hfg' j hj s hs, hF1 j hj s hs, mul_one]

end SmoothGroup

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **Families of diffeomorphisms isotopic to the identity, relative to half discs, given on the
boundary hyperplanes of an extended simplex extend.** -/
theorem exists_extension_isotopyGroup (o : Orientation (𝓡∂ 2) S)
    (hb : ∀ x : S, (connectedComponent x ∩ (𝓡∂ 2).boundary S).Nonempty) {K X : Set S}
    (hKX : IsSqueezable K X) (hX : X ⊆ (𝓡∂ 2).boundary S) (hK : TwistsNone K) {l : ℕ}
    {g : ExtSimplex (l + 1) → isotopyGroup (𝓡∂ 2) K}
    (hg : ∀ j : Fin (l + 2),
      (smoothIsotopyGroup (𝓡∂ 2) K).IsSimplex fun s => g (ExtSimplex.map j.succAbove s)) :
    ∃ f, (smoothIsotopyGroup (𝓡∂ 2) K).IsSimplex f ∧
      ∀ (j : Fin (l + 2)) (s : ExtSimplex (l + 1)), s.1 j = 0 → f s = g s :=
  SmoothGroup.exists_extension (isPathConnected_smoothIsotopyGroup (𝓡∂ 2) K)
    (loopsContract_smoothIsotopyGroup o hb hKX hX hK) hg

end StatementNotions.OpenModuli
