import Canon.Other.Proofs.Lemmas.Analysis.BranchCoordinates
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.ParameterShifts
import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Family
import Canon.Other.Proofs.Knot.Diagram.Plane
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Carrying a projection to a nearby time

Let some parameters of a moving link be free, and let all meetings of the others at time `τ₀` be
followed transversal crossings. For times `τ` near `τ₀` an isotopy of the plane close to the
identity then carries the projection at `τ₀`, off the free parameters, onto the one at `τ`,
reparametrised so that crossings go to crossings. Pulled back by it, the projections at nearby
times are close to the one at `τ₀` together with their velocities.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold NNReal

namespace Canon

/-- A displacement of the plane with small derivative is the end of a plane isotopy. -/
theorem exists_planeIsotopy_of_small {X : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X)
    (hsmall : ∀ x, ‖fderiv ℝ X x‖₊ ≤ 1 / 2) :
    ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = x + X x := by
  obtain ⟨T, U, hT, hU, hUT, hTU, h₀, h₁, -⟩ := exists_isotopy_of_small hX hsmall
  exact ⟨⟨T, U, hT, hU, hUT, hTU, h₀⟩, h₁⟩

/-- A continuous periodic bound on one period holds everywhere. -/
lemma eventually_forall_of_periodic {α : Type*} [TopologicalSpace α] {x₀ : α}
    {f : α → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (hper : ∀ a, Function.Periodic (f a) 1)
    (hlt : ∀ t, f x₀ t < 0) : ∀ᶠ a in 𝓝 x₀, ∀ t, f a t < 0 := by
  have h := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := x₀)
    (K := Icc (0 : ℝ) 1) (P := fun a t => f a t < 0)
    fun t _ => hf.continuousAt.eventually (gt_mem_nhds (hlt t))
  filter_upwards [h] with a ha t
  have := ha (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  rwa [← Int.self_sub_floor, show f a (t - ⌊t⌋) = f a t by
    simpa using ((hper a).int_mul ⌊t⌋).sub_eq t] at this

namespace CurveFamily

variable {F : CurveFamily} {τ₀ : ℝ} {C : Type*} {P : ℝ → C × Bool → Fin F.numComponents × ℝ}

/-- If the meetings of the parameters outside `W` at `τ₀` are followed crossings, isotopies of
the plane close to the identity carry their projection to that at nearby times, and pulled back
by these the projections at nearby times are close to that at `τ₀` with their velocities. -/
theorem IsTracking.exists_deformation [Fintype C] (htrack : F.IsTracking τ₀ P)
    (hinj : ∀ x y, SameParam (P τ₀ x) (P τ₀ y) → x = y) (W : Fin F.numComponents → Set ℝ)
    (hW : ∀ i, IsOpen (W i)) (hWper : ∀ i, ∀ t ∈ W i, ∀ k : ℤ, t + k ∈ W i)
    (hWP : ∀ x, (P τ₀ x).2 ∉ closure (W (P τ₀ x).1))
    (himm : ∀ i t, t ∉ W i → partialParam (F.plane i) (τ₀, t) ≠ 0)
    (hmeet : ∀ p q : Fin F.numComponents × ℝ, p.2 ∉ W p.1 → q.2 ∉ W q.1 → F.IsMeeting τ₀ p q →
      ∃ c b, SameParam (P τ₀ (c, b)) p ∧ SameParam (P τ₀ (c, !b)) q) :
    ∃ (ψ : ℝ → PlaneIsotopy) (h : ℝ → Fin F.numComponents → CircleReparam),
      (∀ᶠ τ in 𝓝 τ₀,
        (∀ i t, t ∉ W i →
          (ψ τ).toFun 1 (F.plane i (τ₀, t)) = F.plane i (τ, (h τ i).toFun t)) ∧
        (∀ i, ∀ t ∈ W i, (h τ i).toFun t = t) ∧
        ∀ x, (h τ (P τ₀ x).1).toFun (P τ₀ x).2 = (P τ x).2) ∧
      ∀ ε > 0, ∀ᶠ τ in 𝓝 τ₀, ∀ i t,
        ‖(ψ τ).invFun 1 (F.plane i (τ, (h τ i).toFun t)) - F.plane i (τ₀, t)‖ < ε ∧
        ‖deriv (fun s => (ψ τ).invFun 1 (F.plane i (τ, (h τ i).toFun s))) t -
          partialParam (F.plane i) (τ₀, t)‖ < ε := by
  classical
  obtain ⟨h₀, hhs, hhk, hh0, hhW, hhP⟩ := exists_shifts (P τ₀) hinj W hWper hWP
  let z₀ : ℝ × (C × Bool → ℝ) := (τ₀, 0)
  let H : Fin F.numComponents → (ℝ × (C × Bool → ℝ)) × ℝ → ℝ × ℝ := fun i z =>
    F.plane i (z.1.1, h₀ z.1.2 i z.2)
  have hHs : ∀ i, ContDiff ℝ ∞ (H i) := fun i => (F.contDiff_plane i).comp
    ((contDiff_fst.comp contDiff_fst).prodMk
      ((hhs i).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))
  have hHk : ∀ i z t (k : ℤ), H i (z, t + k) = H i (z, t) := fun i z t k => by
    simp only [H, hhk, plane_add_int]
  have hH0 : ∀ i t, H i (z₀, t) = F.plane i (τ₀, t) := fun i t => by simp [H, z₀, hh0]
  let Good : ℝ × (C × Bool → ℝ) → Prop := fun z =>
    ∀ c, H (P τ₀ (c, true)).1 (z, (P τ₀ (c, true)).2) =
      H (P τ₀ (c, false)).1 (z, (P τ₀ (c, false)).2)
  let T : (ℝ × (C × Bool → ℝ)) × ℝ × ℝ → Set (ℝ × ℝ) := fun q => {v | (q.1 = z₀ → v = 0) ∧
    (Good q.1 → ∀ i t, t ∉ W i → F.plane i (τ₀, t) = q.2 → v = H i (q.1, t) - q.2)}
  have hT : ∀ q, Convex ℝ (T q) := fun q v hv w hw α β _ _ hαβ =>
    ⟨fun h => by rw [hv.1 h, hw.1 h]; simp,
      fun hg i t ht he => by
        rw [hv.2 hg i t ht he, hw.2 hg i t ht he, ← add_smul, hαβ, one_smul]⟩
  -- the kept parameters over points near a point are near those over it
  have hnear : ∀ (S : Set (Fin F.numComponents × ℝ)) (y₀ : ℝ × ℝ), (∀ p : Fin F.numComponents × ℝ,
      p.2 ∉ W p.1 → F.plane p.1 (τ₀, p.2) = y₀ → ∃ r ∈ S, SameParam r p) →
      ∀ δ > 0, ∀ᶠ y in 𝓝 y₀, ∀ p : Fin F.numComponents × ℝ, p.2 ∉ W p.1 →
        F.plane p.1 (τ₀, p.2) = y → ∃ r ∈ S, r.1 = p.1 ∧ ∃ k : ℤ, |p.2 + k - r.2| < δ := by
    intro S y₀ hS δ hδ
    let B : Fin F.numComponents → Set ℝ := fun i =>
      Icc (0 : ℝ) 1 ∩ ((W i) ∪ ⋃ r ∈ {r ∈ S | r.1 = i}, ⋃ k : ℤ,
        (fun t : ℝ => t + k - r.2) ⁻¹' Ioo (-δ) δ)ᶜ
    have hB : ∀ i, IsCompact (B i) := fun i => isCompact_Icc.inter_right
      ((hW i).union (isOpen_biUnion fun r _ => isOpen_iUnion fun k =>
        isOpen_Ioo.preimage (by fun_prop))).isClosed_compl
    have hBc : IsCompact (⋃ i, (fun t => F.plane i (τ₀, t)) '' B i) :=
      isCompact_iUnion fun i => (hB i).image (by
        have := (F.contDiff_plane i).continuous
        fun_prop)
    have hy : y₀ ∉ ⋃ i, (fun t => F.plane i (τ₀, t)) '' B i := by
      simp only [mem_iUnion, mem_image]
      rintro ⟨i, t, ⟨-, ht⟩, he⟩
      simp only [mem_compl_iff, mem_union, mem_iUnion, mem_preimage, not_or, not_exists] at ht
      obtain ⟨r, hr, h₁, k, hk⟩ := hS (i, t) ht.1 he
      refine ht.2 r ⟨hr, h₁⟩ (-k) ?_
      simp only at hk
      rw [hk]
      push_cast
      constructor <;> linarith
    filter_upwards [hBc.isClosed.isOpen_compl.mem_nhds hy] with y hy p hp he
    by_contra hno
    refine hy (mem_iUnion.2 ⟨p.1, Int.fract p.2, ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ?_⟩, ?_⟩)
    · simp only [mem_compl_iff, mem_union, mem_iUnion, mem_preimage, not_or, not_exists]
      refine ⟨fun hm => hp ?_, fun r hr k hk => hno ⟨r, hr.1, hr.2, k - ⌊p.2⌋, ?_⟩⟩
      · simpa using hWper _ _ hm ⌊p.2⌋
      · rw [abs_lt]
        rw [← Int.self_sub_floor] at hk
        push_cast
        constructor <;> linarith [hk.1, hk.2]
    · simp only [← Int.self_sub_floor]
      rw [← F.plane_add_int p.1 τ₀ (p.2 - ⌊p.2⌋) ⌊p.2⌋, sub_add_cancel]
      exact he
  have hloc : ∀ q, ∃ U ∈ 𝓝 q, ∃ g : (ℝ × (C × Bool → ℝ)) × ℝ × ℝ → ℝ × ℝ,
      ContMDiffOn 𝓘(ℝ, (ℝ × (C × Bool → ℝ)) × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g U ∧
        ∀ x ∈ U, g x ∈ T x := by
    rintro ⟨z₁, y₀⟩
    by_cases hex : ∃ p : Fin F.numComponents × ℝ, p.2 ∉ W p.1 ∧ F.plane p.1 (τ₀, p.2) = y₀
    swap
    · push Not at hex
      have hev := hnear ∅ y₀ (fun p hp he => absurd he (hex p hp)) 1 one_pos
      refine ⟨Prod.snd ⁻¹' {y | ∀ p : Fin F.numComponents × ℝ, p.2 ∉ W p.1 →
        F.plane p.1 (τ₀, p.2) = y → ∃ r ∈ (∅ : Set (Fin F.numComponents × ℝ)),
          r.1 = p.1 ∧ ∃ k : ℤ, |p.2 + k - r.2| < 1}, continuous_snd.continuousAt hev,
        fun _ => 0, contMDiffOn_const, fun x hx => ⟨fun _ => rfl, fun _ i t ht he => ?_⟩⟩
      obtain ⟨r, hr, -⟩ := hx (i, t) ht he
      exact absurd hr (notMem_empty _)
    obtain ⟨⟨i, a⟩, ha, hpa⟩ := hex
    simp only at ha hpa
    let f : Fin F.numComponents → (ℝ × (C × Bool → ℝ)) × ℝ → ℝ × ℝ := fun i z =>
      H i z - F.plane i (τ₀, z.2)
    have hfs : ∀ i, ContDiff ℝ ∞ (f i) := fun i => (hHs i).sub
      ((F.contDiff_plane i).comp (contDiff_const.prodMk contDiff_snd))
    have hf0 : ∀ i t, f i (z₀, t) = 0 := fun i t => by simp [f, hH0]
    have hfv : ∀ (i : Fin F.numComponents) z t (k : ℤ),
        H i (z, t) - F.plane i (τ₀, t) = f i (z, t + k) := fun i z t k => by
      simp only [f, hHk, plane_add_int]
    have hpi : ∀ i : Fin F.numComponents, ContDiff ℝ ∞ fun t => F.plane i (τ₀, t) := fun i =>
      (F.contDiff_plane i).comp (contDiff_const.prodMk contDiff_id)
    have hdi : ∀ i t, deriv (fun t => F.plane i (τ₀, t)) t = partialParam (F.plane i) (τ₀, t) :=
      fun i t => (F.hasDerivAt_plane i τ₀ t).deriv
    by_cases hm : ∃ q : Fin F.numComponents × ℝ, q.2 ∉ W q.1 ∧ F.IsMeeting τ₀ (i, a) q
    · -- a crossing
      obtain ⟨⟨j, b⟩, hb, hab⟩ := hm
      simp only at hb
      obtain ⟨c, β, hcA, hcB⟩ := hmeet (i, a) (j, b) ha hb hab
      have hcr : Link.planeCross (deriv (fun t => F.plane i (τ₀, t)) a)
          (deriv (fun t => F.plane j (τ₀, t)) b) ≠ 0 := by
        rw [hdi, hdi]
        have h := htrack.cross_ne c
        have e₁ := partialParam_eq_of_sameParam hcA τ₀
        have e₂ := partialParam_eq_of_sameParam hcB τ₀
        simp only at e₁ e₂
        rw [e₁, e₂]
        cases β
        · exact fun h0 => h (by
            simp only [cross, Link.planeCross, Bool.not_false] at h0 ⊢; linarith)
        · exact h
      obtain ⟨U, hU, u, v, hu, hv, huA, hvB⟩ :=
        exists_branch_coordinates (hpi i) (hpi j) hab.1 hcr
      obtain ⟨δ, hδ, hA⟩ := Metric.eventually_nhds_iff.1 huA
      obtain ⟨δ', hδ', hB⟩ := Metric.eventually_nhds_iff.1 hvB
      rw [hpa] at hU
      have hev := hnear {(i, a), (j, b)} y₀ (fun p hp he => by
        by_cases hs : SameParam (i, a) p
        · exact ⟨_, mem_insert _ _, hs⟩
        obtain ⟨d, β', hd₁, hd₂⟩ := hmeet (i, a) p ha hp ⟨hpa.trans he.symm, hs⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hinj _ _ (hd₁.trans hcA.symm))
        exact ⟨_, mem_insert_of_mem _ rfl, hcB.symm.trans hd₂⟩) (min δ δ') (lt_min hδ hδ')
      refine ⟨Prod.snd ⁻¹' (interior U ∩ {y | ∀ p : Fin F.numComponents × ℝ, p.2 ∉ W p.1 →
          F.plane p.1 (τ₀, p.2) = y → ∃ r ∈ ({(i, a), (j, b)} : Set _), r.1 = p.1 ∧
            ∃ k : ℤ, |p.2 + k - r.2| < min δ δ'}),
        continuous_snd.continuousAt (inter_mem (interior_mem_nhds.2 hU) hev),
        fun x => f i (x.1, u x.2) + f j (x.1, v x.2) - f i (x.1, a), ?_, fun x hx =>
          ⟨fun h => by simp [h, hf0], fun hg l t ht he => ?_⟩⟩
      · rw [contMDiffOn_iff_contDiffOn]
        have hu' : ContDiffOn ℝ ∞ (fun x : (ℝ × (C × Bool → ℝ)) × ℝ × ℝ => u x.2)
            (Prod.snd ⁻¹' interior U) :=
          hu.comp contDiff_snd.contDiffOn fun x hx => interior_subset hx
        have hv' : ContDiffOn ℝ ∞ (fun x : (ℝ × (C × Bool → ℝ)) × ℝ × ℝ => v x.2)
            (Prod.snd ⁻¹' interior U) :=
          hv.comp contDiff_snd.contDiffOn fun x hx => interior_subset hx
        exact ((((hfs i).comp_contDiffOn (contDiff_fst.contDiffOn.prodMk hu')).add
          ((hfs j).comp_contDiffOn (contDiff_fst.contDiffOn.prodMk hv'))).sub
          ((hfs i).comp_contDiffOn (contDiff_fst.contDiffOn.prodMk contDiffOn_const))).mono
            fun x hx => hx.1
      · -- the two prescriptions agree at the crossing
        have hagree : f i (x.1, a) = f j (x.1, b) := by
          have hH : ∀ p p' : Fin F.numComponents × ℝ, SameParam p p' →
              H p.1 (x.1, p.2) = H p'.1 (x.1, p'.2) := by
            rintro ⟨l, s⟩ ⟨l', s'⟩ ⟨h₁, k, hk⟩
            simp only at h₁ hk
            subst h₁ hk
            exact (hHk _ _ _ _).symm
          show H i (x.1, a) - F.plane i (τ₀, a) = H j (x.1, b) - F.plane j (τ₀, b)
          rw [show F.plane i (τ₀, a) = F.plane j (τ₀, b) from hab.1]
          have e₁ := hH _ _ hcA
          have e₂ := hH _ _ hcB
          simp only at e₁ e₂
          rw [← e₁, ← e₂]
          cases β
          exacts [congrArg (· - _) (hg c).symm, congrArg (· - _) (hg c)]
        obtain ⟨r, hr, hrl, k, hk⟩ := hx.2 (l, t) ht he
        simp only at hrl hk
        have he' : F.plane l (τ₀, t + k) = x.2 := by rw [plane_add_int]; exact he
        rw [show H l (x.1, t) - x.2 = f l (x.1, t + k) by rw [← he]; exact hfv l x.1 t k]
        rcases hr with rfl | rfl <;> subst hrl
        · obtain ⟨e₁, e₂⟩ := hA (y := t + k) ((Real.dist_eq _ _).trans_lt
            (hk.trans_le (min_le_left _ _)))
          rw [he'] at e₁ e₂
          simp only [e₁, e₂, ← hagree, add_sub_cancel_right]
        · obtain ⟨e₁, e₂⟩ := hB (y := t + k) ((Real.dist_eq _ _).trans_lt
            (hk.trans_le (min_le_right _ _)))
          rw [he'] at e₁ e₂
          simp only [e₁, e₂, add_sub_cancel_left]
    · -- a single branch
      push Not at hm
      have hv₀ := himm i a ha
      set n : ℝ × ℝ := (-(partialParam (F.plane i) (τ₀, a)).2,
        (partialParam (F.plane i) (τ₀, a)).1)
      have hn : ∀ t : ℝ, deriv (fun s : ℝ => y₀ + s • n) t = n := fun t =>
        (((hasDerivAt_id t).smul_const n).const_add y₀).deriv.trans (one_smul _ _)
      obtain ⟨U, hU, u, v, hu, -, huA, -⟩ := exists_branch_coordinates (hpi i)
        (show ContDiff ℝ ∞ fun s : ℝ => y₀ + s • n from
          contDiff_const.add (contDiff_id.smul contDiff_const)) (b := 0)
        (by simpa using hpa) (by
          rw [hdi, hn]
          simp only [Link.planeCross, n]
          intro h0
          refine hv₀ (Prod.ext ?_ ?_) <;> show _ = (0 : ℝ) <;>
            nlinarith [sq_nonneg (partialParam (F.plane i) (τ₀, a)).1,
              sq_nonneg (partialParam (F.plane i) (τ₀, a)).2])
      obtain ⟨δ, hδ, hA⟩ := Metric.eventually_nhds_iff.1 huA
      rw [hpa] at hU
      have hev := hnear {(i, a)} y₀ (fun p hp he => ⟨_, rfl, by_contra fun hs =>
        hm p hp ⟨hpa.trans he.symm, hs⟩⟩) δ hδ
      refine ⟨Prod.snd ⁻¹' (interior U ∩ {y | ∀ p : Fin F.numComponents × ℝ, p.2 ∉ W p.1 →
          F.plane p.1 (τ₀, p.2) = y → ∃ r ∈ ({(i, a)} : Set _), r.1 = p.1 ∧
            ∃ k : ℤ, |p.2 + k - r.2| < δ}),
        continuous_snd.continuousAt (inter_mem (interior_mem_nhds.2 hU) hev),
        fun x => f i (x.1, u x.2), ?_, fun x hx =>
          ⟨fun h => by simp [h, hf0], fun hg l t ht he => ?_⟩⟩
      · rw [contMDiffOn_iff_contDiffOn]
        exact (hfs i).comp_contDiffOn (contDiff_fst.contDiffOn.prodMk
          (hu.comp contDiff_snd.contDiffOn fun x hx => interior_subset hx.1))
      · obtain ⟨r, rfl, hrl, k, hk⟩ := hx.2 (l, t) ht he
        simp only at hrl hk
        subst hrl
        rw [show H i (x.1, t) - x.2 = f i (x.1, t + k) by rw [← he]; exact hfv i x.1 t k]
        have he' : F.plane i (τ₀, t + k) = x.2 := by rw [plane_add_int]; exact he
        obtain ⟨e₁, -⟩ := hA (y := t + k) ((Real.dist_eq _ _).trans_lt hk)
        rw [he'] at e₁
        simp only [e₁]
  obtain ⟨X₀, hX₀⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    𝓘(ℝ, (ℝ × (C × Bool → ℝ)) × ℝ × ℝ) hT hloc
  have hX₀s : ContDiff ℝ ∞ X₀ := contMDiff_iff_contDiff.mp X₀.contMDiff
  obtain ⟨R, hR⟩ := (isCompact_iUnion fun i =>
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).image (f := fun t => F.plane i (τ₀, t)) (by
      have := (F.contDiff_plane i).continuous
      fun_prop)).isBounded.subset_closedBall 0
  let χ₁ : ContDiffBump (0 : ℝ) :=
    ⟨max R 1, max R 1 + 1, lt_of_lt_of_le one_pos (le_max_right _ _), by linarith⟩
  let X : (ℝ × (C × Bool → ℝ)) × ℝ × ℝ → ℝ × ℝ := fun q => (χ₁ q.2.1 * χ₁ q.2.2) • X₀ q
  have hXs : ContDiff ℝ ∞ X := ((χ₁.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
    (χ₁.contDiff.comp (contDiff_snd.comp contDiff_snd))).smul hX₀s
  have hX0 : ∀ y, X (z₀, y) = 0 := fun y => by simp [X, (hX₀ (z₀, y)).1 rfl]
  have hXout : ∀ (z : ℝ × (C × Bool → ℝ)) (y : ℝ × ℝ),
      y ∉ Metric.closedBall 0 (max R 1 + 1) → X (z, y) = 0 := fun z y hy => by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, not_and_or] at hy
    rcases hy with hy | hy <;>
      simp [X, χ₁.zero_of_le_dist (x := _) (le_of_lt (not_le.1 hy))]
  have hfd : ∀ z y, fderiv ℝ (fun w => X (z, w)) y =
      (fderiv ℝ X (z, y)).comp (ContinuousLinearMap.inr ℝ (ℝ × (C × Bool → ℝ)) (ℝ × ℝ)) :=
    fun z y => ((hXs.differentiable (by simp) (z, y)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right z y)).fderiv
  have hsmall : ∀ ε > 0, ∀ᶠ z in 𝓝 z₀, ∀ y,
      ‖X (z, y)‖ < ε ∧ ‖fderiv ℝ (fun w => X (z, w)) y‖ < ε := fun ε hε => by
    have hev : ∀ᶠ z in 𝓝 z₀, ∀ y ∈ Metric.closedBall (0 : ℝ × ℝ) (max R 1 + 1),
        ‖X (z, y)‖ < ε ∧ ‖fderiv ℝ (fun w => X (z, w)) y‖ < ε := by
      refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun y _ => ?_
      have h₁ : Continuous fun q : (ℝ × (C × Bool → ℝ)) × ℝ × ℝ => ‖X q‖ := hXs.continuous.norm
      have h₂ : Continuous fun q : (ℝ × (C × Bool → ℝ)) × ℝ × ℝ =>
          ‖fderiv ℝ (fun w => X (q.1, w)) q.2‖ := by
        simp_rw [hfd]
        exact ((hXs.continuous_fderiv (by simp)).clm_comp continuous_const).norm
      have h0 : fderiv ℝ (fun w => X (z₀, w)) y = 0 := by
        rw [show (fun w => X (z₀, w)) = fun _ => (0 : ℝ × ℝ) from funext hX0]
        simp
      exact (h₁.continuousAt.eventually (gt_mem_nhds (by simp [hX0, hε]))).and
        (h₂.continuousAt.eventually (gt_mem_nhds (by simp [h0, hε])))
    filter_upwards [hev] with z hz y
    by_cases hy : y ∈ Metric.closedBall (0 : ℝ × ℝ) (max R 1 + 1)
    · exact hz y hy
    · have he : (fun w => X (z, w)) =ᶠ[𝓝 y] fun _ => (0 : ℝ × ℝ) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy] with w hw
        exact hXout z w hw
      simp [he.fderiv_eq, hXout z y hy, hε]
  -- the reparametrisations are increasing for small shifts
  let dh : Fin F.numComponents → (C × Bool → ℝ) × ℝ → ℝ := fun i =>
    fun z => fderiv ℝ (fun z : (C × Bool → ℝ) × ℝ => h₀ z.1 i z.2) z (0, 1)
  have hdh : ∀ w i t, HasDerivAt (h₀ w i) (dh i (w, t)) t := fun w i t =>
    ((hhs i).differentiable (by simp) (w, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t w).prodMk (hasDerivAt_id t))
  have hdhc : ∀ i, Continuous (dh i) := fun i =>
    ((hhs i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdhk : ∀ w i, Function.Periodic (fun t => dh i (w, t)) 1 := fun w i t => by
    have h₁ : HasDerivAt (fun u => h₀ w i (u + ((1 : ℤ) : ℝ))) (dh i (w, t + 1)) t := by
      simpa using (hdh w i (t + 1)).comp_add_const t 1
    simp only [hhk] at h₁
    exact (h₁.sub_const ((1 : ℤ) : ℝ)).unique (by simpa using hdh w i t)
  have hdh0 : ∀ i t, dh i (0, t) = 1 := fun i t =>
    (hdh 0 i t).unique (by rw [show h₀ 0 i = id from funext (hh0 i)]; exact hasDerivAt_id t)
  let w : ℝ → C × Bool → ℝ := fun τ x => (P τ x).2 - (P τ₀ x).2
  have hw : Tendsto (fun τ => (τ, w τ)) (𝓝 τ₀) (𝓝 z₀) := by
    have : ContinuousAt w τ₀ := continuousAt_pi.2 fun x =>
      (htrack.differentiableAt x).continuousAt.sub continuousAt_const
    have h := (continuousAt_id.prodMk this).tendsto
    rwa [show (id τ₀, w τ₀) = z₀ from Prod.ext rfl (funext fun x => sub_self _)] at h
  have hpos : ∀ᶠ τ in 𝓝 τ₀, ∀ i t, 0 < dh i (w τ, t) := by
    refine eventually_all.2 fun i => ?_
    have h := eventually_forall_of_periodic (x₀ := (0 : C × Bool → ℝ))
      (f := fun w t => -dh i (w, t)) (hdhc i).neg (fun w t => by simp [hdhk w i t])
      fun t => by simp [hdh0]
    filter_upwards [(hw.snd_nhds).eventually h] with τ hτ t
    simpa using hτ t
  have hmeetτ : ∀ᶠ τ in 𝓝 τ₀, Good (τ, w τ) := by
    refine eventually_all.2 fun c => ?_
    filter_upwards [htrack.meet c] with τ hτ
    simp only [H, hhP, w, add_sub_cancel]
    simpa only [htrack.comp τ] using hτ
  have hgood := hmeetτ.and (hpos.and (hw.eventually (hsmall (1 / 2) (by norm_num))))
  have hex : ∀ τ, ∃ (ψ : PlaneIsotopy) (h : Fin F.numComponents → CircleReparam),
      (Good (τ, w τ) ∧ (∀ i t, 0 < dh i (w τ, t)) ∧ (∀ y, ‖X ((τ, w τ), y)‖ < 1 / 2 ∧
        ‖fderiv ℝ (fun v => X ((τ, w τ), v)) y‖ < 1 / 2)) →
      (∀ y, ψ.toFun 1 y = y + X ((τ, w τ), y)) ∧ ∀ i, (h i).toFun = h₀ (w τ) i := fun τ => by
    by_cases hτ : Good (τ, w τ) ∧ (∀ i t, 0 < dh i (w τ, t)) ∧ (∀ y, ‖X ((τ, w τ), y)‖ < 1 / 2 ∧
        ‖fderiv ℝ (fun v => X ((τ, w τ), v)) y‖ < 1 / 2)
    · obtain ⟨ψ, hψ⟩ := exists_planeIsotopy_of_small
        (hXs.comp (contDiff_const.prodMk contDiff_id)) fun y => by
          rw [← NNReal.coe_le_coe]
          simpa [Function.comp_def] using (hτ.2.2 y).2.le
      exact ⟨ψ, fun i => ⟨h₀ (w τ) i, (hhs i).comp (contDiff_const.prodMk contDiff_id),
        fun t => (hdh _ i t).deriv.symm ▸ hτ.2.1 i t,
        fun t => by simpa using hhk (w τ) i t 1⟩, fun _ => ⟨hψ, fun i => rfl⟩⟩
    · exact ⟨PlaneIsotopy.refl, fun _ => .id, fun h => absurd h hτ⟩
  choose ψ h hψh using hex
  refine ⟨ψ, h, ?_, fun ε hε => ?_⟩
  · filter_upwards [hgood] with τ hτ
    obtain ⟨hψ, hh⟩ := hψh τ hτ
    refine ⟨fun i t ht => ?_, fun i t ht => by rw [hh, hhW _ _ _ ht],
      fun x => by rw [hh, hhP]; simp [w]⟩
    have hX : X₀ ((τ, w τ), F.plane i (τ₀, t)) =
        H i ((τ, w τ), t) - F.plane i (τ₀, t) :=
      (hX₀ ((τ, w τ), F.plane i (τ₀, t))).2 hτ.1 i t ht rfl
    have hball : F.plane i (τ₀, t) ∈ Metric.closedBall (0 : ℝ × ℝ) (max R 1) :=
      Metric.closedBall_subset_closedBall (le_max_left _ _) (hR (mem_iUnion.2 ⟨i, Int.fract t,
        ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, by
          show F.plane i (τ₀, Int.fract t) = _
          rw [← F.plane_add_int i τ₀ (Int.fract t) ⌊t⌋, Int.fract_add_floor]⟩))
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hball
    rw [hψ, hh]
    show F.plane i (τ₀, t) + (χ₁ _ * χ₁ _) • X₀ _ = _
    rw [χ₁.one_of_mem_closedBall (Metric.mem_closedBall.2 hball.1),
      χ₁.one_of_mem_closedBall (Metric.mem_closedBall.2 hball.2), mul_one, one_smul, hX,
      add_sub_cancel]
  · -- bounds on the right hand side of `E + X E = H`
    let dH : Fin F.numComponents → (ℝ × (C × Bool → ℝ)) × ℝ → ℝ × ℝ := fun i z =>
      fderiv ℝ (H i) z (0, 1)
    have hdH : ∀ i z t, HasDerivAt (fun s => H i (z, s)) (dH i (z, t)) t := fun i z t =>
      ((hHs i).differentiable (by simp) (z, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))
    have hdHc : ∀ i, Continuous (dH i) := fun i =>
      ((hHs i).continuous_fderiv (by simp)).clm_apply continuous_const
    have hdHk : ∀ i z t, dH i (z, t + 1) = dH i (z, t) := fun i z t => by
      have h₁ : HasDerivAt (fun u => H i (z, u + ((1 : ℤ) : ℝ))) (dH i (z, t + 1)) t := by
        simpa using (hdH i z (t + 1)).comp_add_const t 1
      simp only [hHk] at h₁
      exact h₁.unique (hdH i z t)
    have hdH0 : ∀ i t, dH i (z₀, t) = partialParam (F.plane i) (τ₀, t) := fun i t =>
      ((funext fun s => hH0 i s : (fun s => H i (z₀, s)) = _) ▸ hdH i z₀ t).unique
        (F.hasDerivAt_plane i τ₀ t)
    have hper₀ : ∀ i t, partialParam (F.plane i) (τ₀, t + 1) = partialParam (F.plane i) (τ₀, t) :=
      fun i t => by simpa using F.partialParam_add_int i τ₀ t 1
    obtain ⟨M, hM⟩ : ∃ M, ∀ i t, ‖partialParam (F.plane i) (τ₀, t)‖ ≤ M := by
      obtain ⟨M, hM⟩ := (isCompact_iUnion fun i =>
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
          (f := fun t => partialParam (F.plane i) (τ₀, t))
          ((contDiff_partialParam (F.contDiff_plane i)).continuous.comp
            (Continuous.prodMk_right τ₀))).exists_bound_of_continuousOn (f := id) continuousOn_id
      refine ⟨M, fun i t => ?_⟩
      have h := hM (partialParam (F.plane i) (τ₀, Int.fract t)) (mem_iUnion.2 ⟨i, Int.fract t,
        ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩)
      rwa [id, show partialParam (F.plane i) (τ₀, Int.fract t) = partialParam (F.plane i) (τ₀, t)
        by rw [← F.partialParam_add_int i τ₀ (Int.fract t) ⌊t⌋, Int.fract_add_floor]] at h
    set M' := |M| + 1
    obtain ⟨η, hη, hη1, hηε⟩ : ∃ η > 0, η ≤ 1 / 2 ∧ η * (4 + 4 * M') ≤ ε := by
      have : 0 < M' := by positivity
      refine ⟨min (1 / 2) (ε / (4 + 4 * M')), lt_min (by norm_num) (by positivity),
        min_le_left _ _, ?_⟩
      calc min (1 / 2) (ε / (4 + 4 * M')) * (4 + 4 * M')
          ≤ ε / (4 + 4 * M') * (4 + 4 * M') :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ = ε := div_mul_cancel₀ _ (by linarith)
    have hrhs : ∀ᶠ τ in 𝓝 τ₀, ∀ i t, ‖H i ((τ, w τ), t) - F.plane i (τ₀, t)‖ < η ∧
        ‖dH i ((τ, w τ), t) - partialParam (F.plane i) (τ₀, t)‖ < η := by
      refine eventually_all.2 fun i => ?_
      have h₁ := eventually_forall_of_periodic (x₀ := z₀)
        (f := fun z t => ‖H i (z, t) - F.plane i (τ₀, t)‖ - η) (by
          have := (hHs i).continuous
          have := (F.contDiff_plane i).continuous
          fun_prop)
        (fun z t => by simp only [show H i (z, t + 1) = H i (z, t) by simpa using hHk i z t 1,
          F.periodic_plane]) fun t => by simp [hH0, hη]
      have h₂ := eventually_forall_of_periodic (x₀ := z₀)
        (f := fun z t => ‖dH i (z, t) - partialParam (F.plane i) (τ₀, t)‖ - η) (by
          have := hdHc i
          have := (contDiff_partialParam (F.contDiff_plane i)).continuous
          fun_prop)
        (fun z t => by simp only [hdHk, hper₀]) fun t => by simp [hdH0, hη]
      filter_upwards [hw.eventually (h₁.and h₂)] with τ hτ t
      exact ⟨by linarith [hτ.1 t], by linarith [hτ.2 t]⟩
    filter_upwards [hgood, hw.eventually (hsmall η hη), hrhs] with τ hτ hX hr i t
    obtain ⟨hψ, hh⟩ := hψh τ hτ
    rw [hh]
    set E : ℝ → ℝ × ℝ := fun s => (ψ τ).invFun 1 (F.plane i (τ, h₀ (w τ) i s))
    have hEs : ContDiff ℝ ∞ E := (ψ τ).smooth_inv.comp
      (contDiff_const.prodMk ((hHs i).comp ((contDiff_const (c := (τ, w τ))).prodMk contDiff_id)))
    have hE : ∀ s, E s + X ((τ, w τ), E s) = H i ((τ, w τ), s) := fun s => by
      rw [← hψ]
      exact (ψ τ).right_inv 1 _
    obtain ⟨hr₁, hr₂⟩ := hr i t
    obtain ⟨hX₁, hX₂⟩ := hX (E t)
    set d := deriv E t
    have hd : d + fderiv ℝ (fun v => X ((τ, w τ), v)) (E t) d = dH i ((τ, w τ), t) := by
      have h₁ : HasDerivAt E d t := (hEs.differentiable (by simp) t).hasDerivAt
      have hXd : DifferentiableAt ℝ (fun v => X ((τ, w τ), v)) (E t) :=
        ((hXs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _)
      have h₂ := h₁.add (hXd.hasFDerivAt.comp_hasDerivAt t h₁)
      refine h₂.unique ?_
      rw [show E + (fun v => X ((τ, w τ), v)) ∘ E = fun s => H i ((τ, w τ), s) from funext hE]
      exact hdH i _ t
    set D := fderiv ℝ (fun v => X ((τ, w τ), v)) (E t)
    have hDd : ‖D d‖ ≤ η * ‖d‖ :=
      (D.le_opNorm d).trans (mul_le_mul_of_nonneg_right hX₂.le (norm_nonneg _))
    have hMt := hM i t
    have hM'' : M ≤ |M| := le_abs_self M
    constructor
    · calc ‖E t - F.plane i (τ₀, t)‖
          = ‖(H i ((τ, w τ), t) - F.plane i (τ₀, t)) - X ((τ, w τ), E t)‖ := by
            rw [← hE t]; congr 1; abel
        _ ≤ ‖H i ((τ, w τ), t) - F.plane i (τ₀, t)‖ + ‖X ((τ, w τ), E t)‖ := norm_sub_le _ _
        _ < ε := by nlinarith [abs_nonneg M]
    · set p' := partialParam (F.plane i) (τ₀, t)
      have hdH' : ‖dH i ((τ, w τ), t)‖ ≤ M + η := by
        calc ‖dH i ((τ, w τ), t)‖ ≤ ‖p'‖ + ‖dH i ((τ, w τ), t) - p'‖ := norm_le_insert' _ _
          _ ≤ M + η := by linarith
      have hd2 : ‖d‖ ≤ 2 * (M + η) := by
        have : ‖d‖ ≤ ‖dH i ((τ, w τ), t)‖ + ‖D d‖ := by
          rw [← hd]
          simpa using norm_sub_le (d + D d) (D d)
        nlinarith [norm_nonneg d]
      calc ‖d - p'‖ = ‖(dH i ((τ, w τ), t) - p') - D d‖ := by rw [← hd]; congr 1; abel
        _ ≤ ‖dH i ((τ, w τ), t) - p'‖ + ‖D d‖ := norm_sub_le _ _
        _ < ε := by nlinarith [norm_nonneg d, abs_nonneg M,
            mul_le_mul_of_nonneg_left hd2 hη.le]

end CurveFamily

end Canon
