import Canon.Other.Proofs.Lemmas.Analysis.BirthJet
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Family
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Generic paths of functions

Two Morse functions on a closed manifold are joined by a smooth family which is Morse except at
finitely many times, at each of which it has a single degenerate critical point, a birth or death:
there the kernel of the second derivative is a line on which the third derivative and the time
derivative of the differential do not vanish.

## Main definitions

* `IsBirthPoint n F t z`: the family `F` has a birth or death at the time `t` and the point `z`.

## Main results

* `exists_generic_path`: generic families join any two Morse functions.
-/

noncomputable section

open Set Filter Function Module Canon.BirthJet
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- In some chart around `z` the family `F` has a degenerate point at `(t, z)` that is not bad. -/
def IsBirthPoint (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (F : ℝ → M → ℝ) (t : ℝ) (z : M) : Prop :=
  ∃ e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M, z ∈ e.source ∧
    IsBirthJet (fun q : ℝ × EuclideanSpace ℝ (Fin n) => F q.1 (e.symm q.2)) (t, e z)

namespace BirthJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G H : ℝ × E → ℝ} {U : Set (ℝ × E)}
  {t : ℝ} {y : E}

/-- The differential in space is the differential of the slice. -/
theorem spaceD_eq_fderiv_slice (hG : DifferentiableAt ℝ G (t, y)) :
    spaceD G (t, y) = fderiv ℝ (fun w => G (t, w)) y :=
  (HasFDerivAt.comp (g := G) y hG.hasFDerivAt
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)).fderiv.symm

/-- The second derivative in space is that of the slice. -/
theorem spaceD_dir_eq_fderiv_slice (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hz : (t, y) ∈ U)
    (u v : E) : spaceD (dir v G) (t, y) u = fderiv ℝ (fderiv ℝ fun w => G (t, w)) y u v := by
  have hd := fun q (hq : q ∈ U) => differentiableAt_of_mem hU hG hq
  have hev : (fun w => dir v G (t, w)) =ᶠ[𝓝 y] fun w => fderiv ℝ (fun w' => G (t, w')) w v :=
    ((Continuous.prodMk_right t).continuousAt.eventually (hU.eventually_mem hz)).mono
      fun w hw => by simp [dir, spaceD_eq_fderiv_slice (hd _ hw)]
  have hc : DifferentiableAt ℝ (fderiv ℝ fun w => G (t, w)) y := by
    have h2 : ContDiffAt ℝ 2 (fun w => G (t, w)) y :=
      ((hG.contDiffAt (hU.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)).comp (g := G) y
        (contDiffAt_const.prodMk contDiffAt_id)
    exact (h2.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  rw [spaceD_eq_fderiv_slice (differentiableAt_of_mem hU (contDiffOn_dir hU hG v) hz),
    hev.fderiv_eq, fderiv_clm_apply hc (differentiableAt_const v)]
  simp

/-- Nearby equal families have the same degenerate points and births. -/
theorem isBirthJet_congr {z : ℝ × E} (h : G =ᶠ[𝓝 z] H) (hG : IsBirthJet G z) :
    IsBirthJet H z :=
  ⟨hG.1.imp fun _ => (isDegenerateJet_congr h).1, fun hb => hG.2 ((isBadJet_congr h).2 hb)⟩

/-- Births move with translations of time. -/
theorem IsBirthJet.comp_add (a : ℝ) (h : IsBirthJet G (t + a, y)) :
    IsBirthJet (fun q => G (q.1 + a, q.2)) (t, y) := by
  have e : (fun q : ℝ × E => G (q.1 + a, q.2)) = fun q => G (q + (a, 0)) := by
    funext q
    rw [show q + (a, (0 : E)) = (q.1 + a, q.2) from Prod.ext rfl (add_zero _)]
  have hs : ∀ (K : ℝ × E → ℝ) (q : ℝ × E),
      spaceD (fun q => K (q + (a, 0))) q = spaceD K (q + (a, 0)) := fun K q => by
    rw [spaceD, fderiv_comp_add_right]; rfl
  have hd : ∀ (v : E) (K : ℝ × E → ℝ),
      dir v (fun q => K (q + (a, 0))) = fun q => dir v K (q + (a, 0)) := fun v K =>
    funext fun q => by simp [dir, hs]
  have hz : ((t, y) : ℝ × E) + (a, 0) = (t + a, y) := Prod.ext rfl (add_zero _)
  have ht : ∀ K : ℝ × E → ℝ,
      timeD (fun q => K (q + (a, 0))) (t, y) = timeD K (t + a, y) := fun K => by
    rw [timeD, fderiv_comp_add_right, hz]; rfl
  rw [e]
  simpa only [IsBirthJet, IsBadJet, IsDegenerateJet, hd, hs, ht, hz] using h

end BirthJet

variable {F : ℝ → M → ℝ}

/-- In a chart the degenerate critical points are the degenerate points of the family. -/
theorem exists_isDegenerateJet_iff
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {t : ℝ} {x : M} (hx : x ∈ e.source) :
    (∃ v, IsDegenerateJet (fun q : ℝ × EuclideanSpace ℝ (Fin n) => F q.1 (e.symm q.2))
      (t, e x) v) ↔
      IsCriticalPoint (𝓡 n) (F t) x ∧ ¬IsNondegenerateCriticalPoint (𝓡 n) (F t) x := by
  set G := fun q : ℝ × EuclideanSpace ℝ (Fin n) => F q.1 (e.symm q.2)
  have hG := contDiffOn_familyInChart hF he
  have hU : IsOpen ((univ : Set ℝ) ×ˢ e.target) := isOpen_univ.prod e.open_target
  have hz : (t, e x) ∈ (univ : Set ℝ) ×ˢ e.target := ⟨trivial, e.map_source hx⟩
  have h2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 (F t) x :=
    ((contMDiff_familyMember hF t).of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt
  rw [isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas he hx
      BoundarylessManifold.isInteriorPoint h2,
    isCriticalPoint_iff_fderiv_extend_eq_zero he hx BoundarylessManifold.isInteriorPoint h2]
  have e1 : (e.extend (𝓡 n)).symm = (e.symm : EuclideanSpace ℝ (Fin n) → M) := by
    ext; simp
  have e2 : e.extend (𝓡 n) x = e x := by simp
  rw [e2]
  have e3 : F t ∘ (e.extend (𝓡 n)).symm = fun w => G (t, w) := by
    funext w; simp [G]
  rw [e3, ← spaceD_eq_fderiv_slice (differentiableAt_of_mem hU hG hz)]
  simp only [not_and, not_forall]
  refine ⟨fun ⟨v, hv, h1, h2⟩ => ⟨h1, fun _ => ⟨v, fun w => ?_, hv⟩⟩,
    fun ⟨h1, h⟩ => (h h1).elim fun v ⟨h2, hv⟩ => ⟨v, hv, h1, ?_⟩⟩
  · rw [← spaceD_dir_eq_fderiv_slice hU hG hz, spaceD_dir_comm hU hG hz, h2, zero_apply]
  · ext w
    rw [spaceD_dir_comm hU hG hz, spaceD_dir_eq_fderiv_slice hU hG hz, h2 w, zero_apply]

variable [CompactSpace M] [T2Space M] [NeZero n] {f₀ f₁ : M → ℝ}

/-- Two Morse functions are joined by a family whose degenerate critical points are births and
deaths inside the interval. -/
theorem exists_path_isBirthPoint (h₀ : IsMorseFunction (𝓡 n) f₀)
    (h₁ : IsMorseFunction (𝓡 n) f₁) :
    ∃ F : ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => F q.1 q.2) ∧
      F 0 = f₀ ∧ F 1 = f₁ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsCriticalPoint (𝓡 n) (F t) x →
        ¬IsNondegenerateCriticalPoint (𝓡 n) (F t) x → t ∈ Ioo (0 : ℝ) 1 ∧ IsBirthPoint n F t x := by
  classical
  set E := EuclideanSpace ℝ (Fin n)
  obtain ⟨ι, fs, -⟩ := SmoothBumpCovering.exists_isSubordinate (𝓡 n) (isClosed_univ (X := M))
    (U := fun _ => univ) fun _ _ => univ_mem
  have := fs.fintype
  set e : ι → OpenPartialHomeomorph M E := fun i => chartAt E (fs.c i)
  set ψ : ι → M → E := fun i x => fs i x • e i x
  have hψ : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ (ψ i) := fun i =>
    (fs i).contMDiff_smul contMDiffOn_chart
  set B : ℝ → M → ℝ := fun t x => (1 - t) * f₀ x + t * f₁ x
  set L : (ι → Cubic E × Cubic E) → ℝ → M → ℝ := fun p t x =>
    t * (1 - t) * ∑ i, ((p i).1.eval (ψ i x) + t * (p i).2.eval (ψ i x))
  have hL : ∀ p, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => L p q.1 q.2 := by
    intro p
    have hev : ∀ q : Cubic E, ContDiff ℝ ∞ q.eval := Cubic.contDiff_eval
    refine ((contDiff_id.mul (contDiff_const.sub contDiff_id)).contMDiff.comp contMDiff_fst).mul
      (ContMDiff.sum fun i _ => ?_)
    exact ((hev _).contMDiff.comp ((hψ i).comp contMDiff_snd)).add
      (contMDiff_fst.mul ((hev _).contMDiff.comp ((hψ i).comp contMDiff_snd)))
  have hBs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => B q.1 q.2 :=
    ((contMDiff_const.sub contMDiff_fst).mul (h₀.1.comp contMDiff_snd)).add
      (contMDiff_fst.mul (h₁.1.comp contMDiff_snd))
  set W : ι → Set M := fun i => interior {x | fs i x = 1}
  have hWs : ∀ i, W i ⊆ (e i).source := fun i x hx =>
    fs.mem_chartAt_source_of_eq_one (interior_subset hx : x ∈ {x | fs i x = 1})
  set U : ι → Set (ℝ × E) := fun i => Ioo (0 : ℝ) 1 ×ˢ (e i '' W i)
  have hU : ∀ i, IsOpen (U i) := fun i =>
    isOpen_Ioo.prod ((e i).isOpen_image_of_subset_source isOpen_interior (hWs i))
  have hsub : ∀ i, U i ⊆ univ ×ˢ (e i).target := fun i q hq => by
    obtain ⟨x, hx, hxq⟩ := hq.2
    exact ⟨trivial, hxq ▸ (e i).map_source (hWs i hx)⟩
  have : Nontrivial E := ⟨EuclideanSpace.single 0 1, 0, fun h => by
    simpa using congrArg (fun v : E => v 0) h⟩
  obtain ⟨p, hp⟩ := exists_forall_not_isBadJet (E := E) (b := fun t => t * (1 - t)) hU
    (B := fun i q => B q.1 ((e i).symm q.2)) (ψ := fun i j q => ψ j ((e i).symm q.2))
    (fun i => (contDiffOn_familyInChart hBs (IsManifold.chart_mem_maximalAtlas _)).mono (hsub i))
    (by fun_prop) (fun i z hz => mul_ne_zero hz.1.1.ne' (sub_pos.2 hz.1.2).ne')
    (fun i j q hq => ((contMDiffAt_iff_contDiffAt.1 ((hψ j).contMDiffAt.comp _
      (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
        (hsub i hq).2))).comp q contDiffAt_snd).contDiffWithinAt)
    (fun i z hz => by
      obtain ⟨x, hx, hxz⟩ := hz.2
      have h1 : fs i x = 1 := (interior_subset hx : x ∈ {x | fs i x = 1})
      simp [ψ, ← hxz, (e i).left_inv (hWs i hx), h1])
  refine ⟨fun t x => B t x + L p t x, hBs.add (hL p), funext fun x => by simp [B, L],
    funext fun x => by simp [B, L], fun t ht x hc hnd => ?_⟩
  have htI : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨ht.1.lt_of_ne fun h => hnd ?_, ht.2.lt_of_ne fun h => hnd ?_⟩ <;> subst h
    · have e0 : (fun x => B 0 x + L p 0 x) = f₀ := funext fun x => by simp [B, L]
      simp only [e0] at hc ⊢
      exact h₀.2 x hc
    · have e1 : (fun x => B 1 x + L p 1 x) = f₁ := funext fun x => by simp [B, L]
      simp only [e1] at hc ⊢
      exact h₁.2 x hc
  refine ⟨htI, ?_⟩
  have hx : x ∈ W (fs.ind x (mem_univ x)) :=
    mem_interior_iff_mem_nhds.2 (fs.eventuallyEq_one x (mem_univ x))
  generalize fs.ind x (mem_univ x) = i at hx
  refine ⟨e i, IsManifold.chart_mem_maximalAtlas _, hWs i hx, ?_,
    hp i _ ⟨htI, mem_image_of_mem _ hx⟩⟩
  · exact (exists_isDegenerateJet_iff (F := fun t x => B t x + L p t x) (hBs.add (hL p))
      (IsManifold.chart_mem_maximalAtlas _)
      (hWs i hx)).2 ⟨hc, hnd⟩

/-- Two Morse functions are joined by a family which is Morse except at finitely many times of
one birth or death each. -/
theorem exists_generic_path (h₀ : IsMorseFunction (𝓡 n) f₀) (h₁ : IsMorseFunction (𝓡 n) f₁) :
    ∃ F : ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => F q.1 q.2) ∧
      F 0 = f₀ ∧ F 1 = f₁ ∧ ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Ioo 0 1 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, t ∉ T → IsMorseFunction (𝓡 n) (F t)) ∧
        ∀ t ∈ T, ∃ z, IsBirthPoint n F t z ∧ ∀ x, x ≠ z → IsCriticalPoint (𝓡 n) (F t) x →
          IsNondegenerateCriticalPoint (𝓡 n) (F t) x := by
  classical
  obtain ⟨F, hF, hF0, hF1, hdeg⟩ := exists_path_isBirthPoint h₀ h₁
  have hbad : IsClosed {q : ℝ × M | IsCriticalPoint (𝓡 n) (F q.1) q.2 ∧
      ¬IsNondegenerateCriticalPoint (𝓡 n) (F q.1) q.2} := by
    rw [← isOpen_compl_iff]
    convert isOpen_setOf_critical_imp_nondegenerate hF using 1
    ext q
    simp [imp_iff_not_or]
  set D : Set (ℝ × M) := Icc (0 : ℝ) 1 ×ˢ univ ∩ {q : ℝ × M | IsCriticalPoint (𝓡 n) (F q.1) q.2 ∧
      ¬IsNondegenerateCriticalPoint (𝓡 n) (F q.1) q.2}
  have hD : ∀ q ∈ D, q.1 ∈ Ioo (0 : ℝ) 1 ∧ IsBirthPoint n F q.1 q.2 := fun q hq =>
    hdeg q.1 hq.1.1 q.2 hq.2.1 hq.2.2
  have hfin : D.Finite := by
    refine ((isCompact_Icc.prod isCompact_univ).inter_right hbad).finite
      (isDiscrete_iff_forall_mem_exists_isOpen.2 fun q hq => ?_)
    obtain ⟨e, he, hqe, hb⟩ := (hD q hq).2
    have hev := hb.eventually_eq (isOpen_univ.prod e.open_target)
      (contDiffOn_familyInChart hF he) ⟨trivial, e.map_source hqe⟩
    have hmap : Tendsto (fun r : ℝ × M => (r.1, e r.2)) (𝓝 q) (𝓝 (q.1, e q.2)) :=
      continuousAt_fst.prodMk ((e.continuousAt hqe).comp continuousAt_snd)
    obtain ⟨O, hO, hOo, hqO⟩ := eventually_nhds_iff.1 ((hmap.eventually hev).and
      (continuousAt_snd.eventually (e.open_source.mem_nhds hqe)))
    refine ⟨O, hOo, Subset.antisymm (fun r hr => ?_) (singleton_subset_iff.2 ⟨hqO, hq⟩)⟩
    obtain ⟨v, hv⟩ := (exists_isDegenerateJet_iff hF he (hO r hr.1).2).2 hr.2.2
    have h := (hO r hr.1).1 v hv
    exact Prod.ext (congrArg Prod.fst h :) (e.injOn (hO r hr.1).2 hqe (congrArg Prod.snd h :))
  set Z : Finset M := (hfin.image Prod.snd).toFinset
  have hZ : ∀ q ∈ D, q.2 ∈ Z := fun q hq => (Set.Finite.mem_toFinset _).2 (mem_image_of_mem _ hq)
  obtain ⟨V, hV, hVd⟩ := Z.finite_toSet.t2_separation
  choose b hb using fun z : M =>
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) (c := z)).mem_iff.1
      ((hV z).2.mem_nhds (hV z).1)
  set c : Z → ℝ := fun z => ((Fintype.equivFin Z z : ℕ) : ℝ)
  set ψ : M → ℝ := fun x => ∑ z : Z, c z * b z.1 x
  have hψs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ :=
    ContMDiff.sum fun z _ => contMDiff_const.mul (b z.1).contMDiff
  have hψ : ∀ z : Z, ψ =ᶠ[𝓝 (z : M)] fun _ => c z := fun z => by
    filter_upwards [(hV z.1).2.mem_nhds (hV z.1).1, (b z.1).eventuallyEq_one] with x hx hx1
    show ∑ w : Z, c w * b w.1 x = c z
    rw [Finset.sum_eq_single z (fun w _ hw => ?_) (by simp), hx1, Pi.one_apply, mul_one]
    rw [image_eq_zero_of_notMem_tsupport (fun h => disjoint_left.1
      (hVd w.2 z.2 fun e => hw (Subtype.ext e)) ((hb w.1).2 h) hx), mul_zero]
  obtain ⟨r, hr, hrD⟩ : ∃ r > (0 : ℝ), ∀ q ∈ D, 2 * r < q.1 ∧ q.1 + 2 * r < 1 := by
    have : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q ∈ D, 2 * r < q.1 ∧ q.1 + 2 * r < 1 :=
      hfin.eventually_all.2 fun q hq => by
        refine (IsOpen.eventually_mem (isOpen_Ioo.preimage (continuous_const.mul continuous_id)
          |>.inter (isOpen_Iio.preimage
            (continuous_const.add (continuous_const.mul continuous_id))))
          (x := (0 : ℝ)) (s := (fun r : ℝ => 2 * r) ⁻¹' Ioo (-1) q.1 ∩
            (fun r : ℝ => q.1 + 2 * r) ⁻¹' Iio 1) ?_).mono fun r hr => ⟨hr.1.2, hr.2⟩
        have := (hD q hq).1
        simp [this.1, this.2]; linarith
    obtain ⟨r, hr, hr0⟩ := ((this.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨r, hr0, hr⟩
  set γ : ℝ → ℝ := fun t => Real.smoothTransition (t / r) * Real.smoothTransition ((1 - t) / r)
  have hγ : ContDiff ℝ ∞ γ := by
    have := Real.smoothTransition.contDiff (n := ⊤)
    fun_prop
  have hγ1 : ∀ t ∈ Icc r (1 - r), γ t = 1 := fun t ht => by
    simp only [γ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hr).2 ht.1),
      Real.smoothTransition.one_of_one_le ((one_le_div hr).2 (by linarith [ht.2])), one_mul]
  set H : ℝ × ℝ → M → ℝ := fun q x => F (q.2 + q.1 * γ q.2 * ψ x) x
  have hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      fun q : (ℝ × ℝ) × M => H q.1 q.2 := by
    refine hF.comp (ContMDiff.prodMk ?_ contMDiff_snd)
    have h1 := (contDiff_fst (E := ℝ) (F := ℝ) (𝕜 := ℝ) (n := ∞)).mul (hγ.comp contDiff_snd)
    exact ((contDiff_snd (E := ℝ) (F := ℝ) (𝕜 := ℝ)).contMDiff.comp contMDiff_fst).add
      ((h1.contMDiff.comp contMDiff_fst).mul (hψs.comp contMDiff_snd))
  set O : Set (ℝ × M) := Ioo r (1 - r) ×ˢ ⋃ z : Z, interior (V z.1 ∩ {x | ψ x = c z})
  have hO : IsOpen O := isOpen_Ioo.prod (isOpen_iUnion fun _ => isOpen_interior)
  have hDO : D ⊆ O := fun q hq => ⟨⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩,
    mem_iUnion.2 ⟨⟨q.2, hZ q hq⟩, mem_interior_iff_mem_nhds.2 (Filter.inter_mem
      ((hV q.2).2.mem_nhds (hV q.2).1) (hψ ⟨q.2, hZ q hq⟩))⟩⟩
  have hout : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) \ O,
      IsCriticalPoint (𝓡 n) (H (ε, q.1)) q.2 →
        IsNondegenerateCriticalPoint (𝓡 n) (H (ε, q.1)) q.2 := by
    refine ((isCompact_Icc.prod isCompact_univ).diff hO).eventually_forall_of_forall_eventually
      fun q hq => ?_
    have h0 : H (0, q.1) = F q.1 := funext fun x => by simp [H]
    have := (isOpen_setOf_critical_imp_nondegenerate hH).mem_nhds (x := ((0, q.1), q.2)) (by
      show IsCriticalPoint (𝓡 n) (H (0, q.1)) q.2 → _
      rw [h0]
      exact fun hc => by_contra fun hn => hq.2 (hDO ⟨hq.1, hc, hn⟩))
    exact (((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)).tendsto ((0 : ℝ), q)).eventually this
  have hsmallε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ z : Z, |ε * c z| < r) ∧
      ∀ q ∈ D, ∀ q' ∈ D, q ≠ q' → ∀ z z' : Z, (z : M) = q.2 → (z' : M) = q'.2 →
        q.1 - ε * c z ≠ q'.1 - ε * c z' := by
    refine ((eventually_all.2 fun z => ?_).filter_mono nhdsWithin_le_nhds).and
      (hfin.eventually_all.2 fun q hq => hfin.eventually_all.2 fun q' hq' => ?_)
    · exact (continuous_abs.comp (continuous_id.mul continuous_const)).continuousAt.eventually
        (eventually_lt_nhds (by simpa using hr))
    · by_cases hqq : q = q'
      · exact Eventually.of_forall fun _ h => absurd hqq h
      by_cases ht : q.1 = q'.1
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) _ z z' hz hz' heq
        have : c z = c z' := by
          rw [ht] at heq
          exact mul_left_cancel₀ hε.ne' (by linarith)
        simp only [c, Nat.cast_inj, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq] at this
        exact hqq (Prod.ext ht (by rw [← hz, ← hz', this]))
      · refine Eventually.filter_mono nhdsWithin_le_nhds ?_
        refine (eventually_all.2 fun z => eventually_all.2 fun z' => ?_).mono
          fun ε hε _ z z' _ _ => hε z z'
        have hcont : Continuous fun ε : ℝ => (q.1 - ε * c z) - (q'.1 - ε * c z') := by fun_prop
        refine (hcont.continuousAt.eventually_ne (x := 0) (y := 0)
          (by simpa [sub_eq_zero] using ht)).mono fun ε h e => h (sub_eq_zero.2 e)
  obtain ⟨ε, ⟨hε1, hε2⟩, hε3⟩ := (hsmallε.and (hout.filter_mono nhdsWithin_le_nhds)).exists
  set G : ℝ → M → ℝ := fun t => H (ε, t)
  set T : Finset ℝ := (hfin.image fun q : ℝ × M => q.1 - ε * ψ q.2).toFinset
  have hGs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => G q.1 q.2 :=
    hH.comp (((contDiff_const (c := ε)).prodMk contDiff_id).contMDiff.comp contMDiff_fst
      |>.prodMk contMDiff_snd)
  have hψz : ∀ z : Z, ψ z = c z := fun z => (hψ z).self_of_nhds
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsCriticalPoint (𝓡 n) (G t) x →
      ¬IsNondegenerateCriticalPoint (𝓡 n) (G t) x →
        ∃ z : Z, x = z ∧ (t + ε * c z, x) ∈ D ∧ t ∈ T := by
    intro t ht x hc hn
    have hxO : (t, x) ∈ O := by_contra fun h => hn (hε3 (t, x) ⟨⟨ht, trivial⟩, h⟩ hc)
    obtain ⟨htr, hxU⟩ := hxO
    obtain ⟨z, hxz⟩ := mem_iUnion.1 hxU
    have hex : G t =ᶠ[𝓝 x] F (t + ε * c z) := by
      filter_upwards [isOpen_interior.mem_nhds hxz] with y hy
      simp only [G, H, hγ1 t ⟨htr.1.le, htr.2.le⟩, show ψ y = c z from (interior_subset hy).2,
        mul_one]
    have hmem : (t + ε * c z, x) ∈ D := by
      have := abs_lt.1 (hε1 z)
      refine ⟨⟨⟨by linarith [htr.1], by linarith [htr.2]⟩, trivial⟩, ?_, fun h => hn ?_⟩
      · exact ((isCriticalPoint_iff_of_eventuallyEq hex).1 hc)
      · exact IsNondegenerateCriticalPoint.congr_of_eventuallyEq h hex
    have hxz' : x = z := by_contra fun hne => disjoint_left.1 (hVd (hZ _ hmem) z.2 hne) (hV x).1
      (interior_subset hxz).1
    refine ⟨z, hxz', hmem, (Set.Finite.mem_toFinset _).2 ⟨_, hmem, ?_⟩⟩
    show t + ε * c z - ε * ψ x = t
    rw [hxz', hψz, add_sub_cancel_right]
  refine ⟨G, hGs, funext fun x => by simp [G, H, γ, hF0],
    funext fun x => by simp [G, H, γ, hF1], T, fun t ht => ?_, fun t ht hT =>
      ⟨contMDiff_familyMember hGs t, fun x hc => by_contra fun hn => hT ?_⟩, fun t ht => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := (Set.Finite.mem_toFinset _).1 (Finset.mem_coe.1 ht)
    have := abs_lt.1 (hε1 ⟨q.2, hZ q hq⟩)
    simp only [show ψ q.2 = _ from hψz ⟨q.2, hZ q hq⟩]
    exact ⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩
  · exact (key t ht x hc hn).choose_spec.2.2
  obtain ⟨q, hq, rfl⟩ := (Set.Finite.mem_toFinset _).1 ht
  set z : Z := ⟨q.2, hZ q hq⟩
  have hb' := abs_lt.1 (hε1 z)
  have hI : q.1 - ε * c z ∈ Ioo r (1 - r) :=
    ⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩
  simp only [show ψ q.2 = c z from hψz z]
  refine ⟨q.2, ?_, fun x hx hc => by_contra fun hn => ?_⟩
  · obtain ⟨e, he, hqe, hbj⟩ := (hD q hq).2
    refine ⟨e, he, hqe, isBirthJet_congr ?_ (IsBirthJet.comp_add (ε * c z)
      (by rwa [sub_add_cancel]))⟩
    have hsym : Tendsto (fun w : ℝ × EuclideanSpace ℝ (Fin n) => (w.1, e.symm w.2))
        (𝓝 (q.1 - ε * c z, e q.2)) (𝓝 (q.1 - ε * c z, q.2)) := by
      have := continuousAt_fst.prodMk ((e.continuousAt_symm (e.map_source hqe)).comp
        (x := (q.1 - ε * c z, e q.2)) (f := Prod.snd) continuousAt_snd)
      simpa [ContinuousAt, e.left_inv hqe] using this
    filter_upwards [hsym.eventually (prod_mem_nhds (isOpen_Ioo.mem_nhds hI) (hψ z))] with w hw
    simp only [G, H, hγ1 w.1 ⟨hw.1.1.le, hw.1.2.le⟩, show ψ (e.symm w.2) = c z from hw.2, mul_one]
  · have hI' : q.1 - ε * c z ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩
    obtain ⟨z', hz', hmem, -⟩ := key _ hI' x hc hn
    refine hε2 q hq _ hmem (fun h => hx (congrArg Prod.snd h).symm) z z' rfl hz'.symm ?_
    show q.1 - ε * c z = q.1 - ε * c z + ε * c z' - ε * c z'
    ring

end Canon
