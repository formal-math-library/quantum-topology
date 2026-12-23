/-
Source and target read off wall charts.
-/
import Canon.AlgebraicTopology.TQFT.Defect.GrayCategory
import Canon.Lemmas.Topology.HyperplaneSides

/-!
# Source and target read off wall charts

Two wall charts around a point of a stratification of `ℝ^(n+1)` differ by a local homeomorphism
that keeps the wall. The orientations of the top strata make it preserve orientation, those of
the wall make its restriction to the wall preserve orientation, so it keeps each side.

* `ExteriorAlgebra.map_ιMulti_eq_det_smul`: a linear map acts on the top degree by its determinant.
* `OrientedStratification.IsSourceTarget.eq_and_eq`: source and target of a wall point are unique.
* `OrientedStratification.isSourceTarget_wall_iff`: a wall has the source and target that it is
  built from, at each of its points.
-/

open Set Filter Topology Manifold Metric
open scoped ContDiff

noncomputable section

universe u

namespace ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

/-- A linear map acts on the product of a basis by its determinant. -/
theorem map_ιMulti_eq_det_smul (e : Module.Basis (Fin n) R M) (f : M →ₗ[R] M) :
    map f (ιMulti R n e) = LinearMap.det f • ιMulti R n e := by
  have h : ιMulti R n =
      ((LinearMap.toSpanSingleton R _ (ιMulti R n e)).compAlternatingMap e.det) := by
    refine Module.Basis.ext_alternating e fun i hi => ?_
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
    change ιMulti R n (e ∘ σ) =
      (LinearMap.toSpanSingleton R _ (ιMulti R n e)).compAlternatingMap e.det (e ∘ σ)
    simp [AlternatingMap.map_perm, Module.Basis.det_self]
  rw [map_apply_ιMulti]
  have hf := Module.Basis.det_comp e f e
  conv_lhs => rw [h]
  simp [hf, Module.Basis.det_self]

/-- The product of a basis is not zero. -/
theorem ιMulti_basis_ne_zero [Nontrivial R] (e : Module.Basis (Fin n) R M) :
    ιMulti R n e ≠ 0 := by
  intro h
  let F : ∀ i, M [⋀^Fin i]→ₗ[R] R := fun i => if hi : n = i then hi ▸ e.det else 0
  have h1 := congrArg (liftAlternating (R := R) (M := M) (N := R) F) h
  rw [liftAlternating_apply_ιMulti, map_zero] at h1
  simp [F, Module.Basis.det_self] at h1

end ExteriorAlgebra

namespace StratifiedModel

variable {L : ℕ → Type u} {n : ℕ} {a : L n} {b c : L (n + 1)} {y : Fin (n + 1) → ℝ}

theorem wall_label_neg (h : y 0 < 0) : (wall n a b c).strat.label y = ⟨n + 1, b⟩ := by
  simp [wall, h]

theorem wall_label_zero (h : y 0 = 0) : (wall n a b c).strat.label y = ⟨n, a⟩ := by
  simp [wall, h]

theorem wall_label_pos (h : 0 < y 0) : (wall n a b c).strat.label y = ⟨n + 1, c⟩ := by
  simp [wall, h.ne', not_lt.2 h.le]

theorem wall_label_fst (y : Fin (n + 1) → ℝ) :
    ((wall n a b c).strat.label y).1 = if y 0 = 0 then n else n + 1 := by
  rcases lt_trichotomy (y 0) 0 with h | h | h
  · rw [wall_label_neg h, if_neg h.ne]
  · rw [wall_label_zero h, if_pos h]
  · rw [wall_label_pos h, if_neg h.ne']

end StratifiedModel

namespace OrientedStratification

variable {L : ℕ → Type u} {n : ℕ}
  {s : OrientedStratification L (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ)} {x : Fin (n + 1) → ℝ}

/-- The inclusion of the wall `y₀ = 0`. -/
private def incl (n : ℕ) : (Fin n → ℝ) →L[ℝ] Fin (n + 1) → ℝ :=
  ContinuousLinearMap.pi fun i => Fin.cases 0 (fun k => ContinuousLinearMap.proj k) i

private theorem incl_apply (t : Fin n → ℝ) : incl n t = Fin.cons 0 t := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [incl]

private theorem ιMulti_succ_eq : (ExteriorAlgebra.ιMulti ℝ n fun i : Fin n =>
      (Pi.single i.succ 1 : Fin (n + 1) → ℝ)) =
    ExteriorAlgebra.map (incl n).toLinearMap
      (ExteriorAlgebra.ιMulti ℝ n (Pi.basisFun ℝ (Fin n))) := by
  rw [ExteriorAlgebra.map_apply_ιMulti]
  congr 1
  funext i j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [incl_apply, (Fin.succ_ne_zero i).symm]
  · simp [incl_apply, Pi.single_apply, Fin.succ_inj]

/-- A wall chart at `x`, read at the levels of the model and of the stratification. -/
private structure WallChart (s : OrientedStratification L (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ))
    (x : Fin (n + 1) → ℝ) (a : L n) (b c : L (n + 1)) where
  toFun : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ
  injective : Function.Injective toFun
  isEmbedding : IsEmbedding toFun
  range_mem : range toFun ∈ 𝓝 x
  center : Fin (n + 1) → ℝ
  map_center : toFun center = x
  center_zero : center 0 = 0
  label : ∀ y, s.label (toFun y) = (StratifiedModel.wall n a b c).strat.label y
  bulk : ∀ y, y 0 ≠ 0 → ∃ P : (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ,
    HasFDerivAt toFun P y ∧ P.det ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ s.orient (toFun y) =
      (r * P.det) • ExteriorAlgebra.ιMulti ℝ (n + 1) (Pi.basisFun ℝ (Fin (n + 1)))
  plane : ∃ ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ, ψ =ᶠ[𝓝[{y | y 0 = 0}] center] toFun ∧
    ∃ Q : (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ, HasFDerivAt ψ Q center ∧
      Function.Injective Q ∧ ∃ r : ℝ, 0 < r ∧ s.orient x = r • ExteriorAlgebra.map
        (Q.comp (incl n)).toLinearMap (ExteriorAlgebra.ιMulti ℝ n (Pi.basisFun ℝ (Fin n)))

private theorem nonempty_wallChart {a : L n} {b c : L (n + 1)}
    (h : s.IsSourceTarget 𝓘(ℝ, Fin (n + 1) → ℝ) x a b c) : Nonempty (WallChart s x a b c) := by
  obtain ⟨hx, X, rfl, φ, -, hinj, hemb, hnhds, hloc⟩ := h
  simp only [StratifiedModel.wall, mem_univ, forall_true_left] at hloc
  have hc : (StratifiedModel.wall n a b c).carrier = univ := rfl
  have hemb' : IsEmbedding φ := by
    have h1 : IsEmbedding (fun y : Fin (n + 1) → ℝ =>
        (StratifiedModel.wall n a b c).carrier.domRestrict φ ⟨y, trivial⟩) :=
      hemb.comp (Homeomorph.Set.univ _).symm.isEmbedding
    exact h1
  rw [hc, nhdsWithin_univ, image_univ] at hnhds
  obtain ⟨z, hz⟩ := mem_of_mem_nhds hnhds
  have hlab : ∀ y, s.label (φ y) = (StratifiedModel.wall n a b c).strat.label y := fun y =>
    (hloc y).1
  have hz0 : z 0 = 0 := by
    have h1 := congrArg Sigma.fst (hlab z)
    rw [hz, hx, StratifiedModel.wall_label_fst] at h1
    by_contra h0
    simp [h0] at h1
  have hdata : ∀ (y : Fin (n + 1) → ℝ) (S : Set (Fin (n + 1) → ℝ)), IsPreconnected S → y ∈ S →
      (∀ v ∈ S, v 0 = 0 ↔ y 0 = 0) → ∃ ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ,
        ψ =ᶠ[𝓝[S] y] φ ∧ ∃ Q : (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ, HasFDerivAt ψ Q y ∧
          Function.Injective Q ∧ ∃ r : ℝ, 0 < r ∧ s.orient (φ y) = r • ExteriorAlgebra.map
            Q.toLinearMap ((StratifiedModel.wall n a b c).strat.orient y) := by
    intro y S hS hy hsame
    obtain ⟨ψ, hψ, hsmooth, hQ, r, hr, hor⟩ := (hloc y).2
    have hd : HasFDerivAt ψ (fderiv ℝ ψ y) y := by
      have h1 := contMDiffWithinAt_iff_contDiffWithinAt.1 hsmooth
      exact ((h1.differentiableWithinAt (by simp)).differentiableAt (by simp)).hasFDerivAt
    rw [mfderivWithin_univ, mfderiv_eq_fderiv] at hQ hor
    refine ⟨ψ, hψ.filter_mono (nhdsWithin_mono _ (hS.subset_connectedComponentIn hy fun v hv => ?_)),
      fderiv ℝ ψ y, hd, hQ, r, hr, hor⟩
    refine ⟨trivial, ?_⟩
    have h1 := StratifiedModel.wall_label_fst (a := a) (b := b) (c := c) v
    have h2 := StratifiedModel.wall_label_fst (a := a) (b := b) (c := c) y
    simp only [hsame v hv] at h1
    exact h1.trans h2.symm
  refine ⟨⟨φ, fun u v huv => hinj trivial trivial huv, hemb', hnhds, z, hz, hz0, hlab,
    fun y hy => ?_, ?_⟩⟩
  · obtain ⟨ψ, hψ, Q, hQ, hQi, r, hr, hor⟩ := hdata y (ball y |y 0|)
      (convex_ball y _).isPreconnected (mem_ball_self (abs_pos.2 hy)) fun v hv => by
        refine iff_of_false (fun h0 => ?_) hy
        have h1 := (dist_le_pi_dist v y 0).trans_lt (mem_ball.1 hv)
        simp [Real.dist_eq, h0] at h1
    rw [(isOpen_ball.nhdsWithin_eq (mem_ball_self (abs_pos.2 hy)))] at hψ
    have hdet : Q.det ≠ 0 := by
      have := (LinearEquiv.ofInjectiveEndo Q.toLinearMap hQi).isUnit_det'
      exact this.ne_zero
    refine ⟨Q, hQ.congr_of_eventuallyEq hψ.symm, hdet, r, hr, ?_⟩
    rw [hor, mul_smul]
    congr 1
    have : (StratifiedModel.wall n a b c).strat.orient y =
        ExteriorAlgebra.ιMulti ℝ (n + 1) (Pi.basisFun ℝ (Fin (n + 1))) := by
      simp only [StratifiedModel.wall, if_neg hy]
      exact congrArg _ (funext fun i => (Pi.basisFun_apply ℝ _ i).symm)
    rw [this, ExteriorAlgebra.map_ιMulti_eq_det_smul]
  · obtain ⟨ψ, hψ, Q, hQ, hQi, r, hr, hor⟩ := hdata z {y | y 0 = 0}
      (convex_hyperplane (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).isLinear
        0).isPreconnected hz0 fun v hv => iff_of_true hv hz0
    refine ⟨ψ, hψ, Q, hQ, hQi, r, hr, ?_⟩
    have : (StratifiedModel.wall n a b c).strat.orient z = ExteriorAlgebra.ιMulti ℝ n
        fun i : Fin n => (Pi.single i.succ 1 : Fin (n + 1) → ℝ) := by
      simp [StratifiedModel.wall, hz0]
    rw [← hz, hor, this, ιMulti_succ_eq, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    rfl

/-- The source and the target of a point on a wall are unique: two wall charts around it read the
same labels on the sides `y₀ < 0` and `0 < y₀`. -/
theorem IsSourceTarget.eq_and_eq {a : L n} {b c b' c' : L (n + 1)}
    (h : s.IsSourceTarget 𝓘(ℝ, Fin (n + 1) → ℝ) x a b c)
    (h' : s.IsSourceTarget 𝓘(ℝ, Fin (n + 1) → ℝ) x a b' c') : b = b' ∧ c = c' := by
  obtain ⟨C⟩ := nonempty_wallChart h
  obtain ⟨C'⟩ := nonempty_wallChart h'
  let g := Function.invFun C'.toFun ∘ C.toFun
  have hpre : C.toFun ⁻¹' interior (range C'.toFun) ∈ 𝓝 C.center :=
    C.isEmbedding.continuous.continuousAt.preimage_mem_nhds
      (by rw [C.map_center]; exact interior_mem_nhds.2 C'.range_mem)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have heq : ∀ y ∈ ball C.center δ, C'.toFun (g y) = C.toFun y := fun y hy =>
    Function.invFun_eq (mem_range.1 (interior_subset (s := range C'.toFun) (hball hy)))
  have hcont : ∀ y ∈ ball C.center δ, ContinuousAt g y := fun y hy => by
    rw [C'.isEmbedding.isInducing.continuousAt_iff]
    exact C.isEmbedding.continuous.continuousAt.congr
      (eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) fun v hv => (heq v hv).symm)
  have hz : C.center ∈ ball C.center δ := mem_ball_self hδ
  have hgz : g C.center = C'.center := C'.injective (by rw [heq _ hz, C.map_center, C'.map_center])
  have hdim : ∀ y ∈ ball C.center δ, g y 0 = 0 ↔ y 0 = 0 := fun y hy => by
    have h1 := congrArg Sigma.fst ((C.label y).symm.trans (heq y hy ▸ C'.label (g y)))
    rw [StratifiedModel.wall_label_fst, StratifiedModel.wall_label_fst] at h1
    constructor <;> intro h0 <;> by_contra hne <;> simp [h0, hne] at h1
  have hinj : InjOn g (ball C.center δ) := fun u hu v hv huv =>
    C.injective (by rw [← heq u hu, ← heq v hv, huv])
  have hmap : 𝓝 (g C.center) ≤ map g (𝓝 C.center) := by
    refine le_of_eq ((Filter.map_inj C'.injective).1 ?_)
    rw [Filter.map_map, map_congr (eventuallyEq_of_mem (ball_mem_nhds _ hδ) heq : C'.toFun ∘ g
      =ᶠ[𝓝 C.center] C.toFun), C.isEmbedding.map_nhds_of_mem _ (C.map_center.symm ▸ C.range_mem),
      hgz, C'.isEmbedding.map_nhds_of_mem _ (C'.map_center.symm ▸ C'.range_mem), C.map_center,
      C'.map_center]
  -- the transition preserves orientation off the wall, hence at the centre
  have hop : IsOrientationPreservingAt g C.center := by
    let q := C.center + Pi.single 0 (δ / 4)
    have hqd : dist q C.center ≤ δ / 4 := by
      simp [q, dist_eq_norm, Pi.norm_single, abs_of_pos hδ]
    have hq : q ∈ ball C.center δ := mem_ball.2 (by linarith)
    have hq0 : q 0 ≠ 0 := by simp [q, C.center_zero, hδ.ne']
    obtain ⟨P, hP, hP0, r, hr, hor⟩ := C.bulk q hq0
    obtain ⟨P', hP', hP0', r', hr', hor'⟩ := C'.bulk (g q) ((hdim q hq).not.2 hq0)
    rw [heq q hq, hor] at hor'
    have hscal := smul_left_injective ℝ (ExteriorAlgebra.ιMulti_basis_ne_zero
      (Pi.basisFun ℝ (Fin (n + 1)))) hor'
    let Λ := P'.toContinuousLinearEquivOfDetNeZero hP0'
    have hd : HasFDerivAt g ((Λ.symm : (Fin (n + 1) → ℝ) →L[ℝ] _).comp P) q :=
      hP'.of_comp_of_leftInverse
        (f'symm := (Λ.symm : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))) (hcont q hq)
        hP (eventuallyEq_of_mem (isOpen_ball.mem_nhds hq) heq) fun v => Λ.symm_apply_apply v
    have hdet : 0 < ((Λ.symm : (Fin (n + 1) → ℝ) →L[ℝ] _).comp P).det := by
      have h1 : P'.comp ((Λ.symm : (Fin (n + 1) → ℝ) →L[ℝ] _).comp P) = P :=
        ContinuousLinearMap.ext fun v => Λ.apply_symm_apply (P v)
      have h2 : P'.det * ((Λ.symm : (Fin (n + 1) → ℝ) →L[ℝ] _).comp P).det = P.det :=
        (LinearMap.det_comp _ _).symm.trans (congrArg ContinuousLinearMap.det h1)
      rw [← h2, mul_comm P'.det, ← mul_assoc] at hscal
      have h3 := mul_right_cancel₀ hP0' hscal
      exact (mul_pos_iff_of_pos_left hr).1 (h3 ▸ hr')
    have hsub : ball q (2 * (δ / 3)) ⊆ ball C.center δ := ball_subset_ball' (by linarith)
    exact (isOrientationPreservingAt_of_hasFDerivAt hd
      (eventually_of_mem (isOpen_ball.mem_nhds hq) hcont) hdet).of_injOn
      (fun y hy => (hcont y (hsub hy)).continuousWithinAt) (hinj.mono hsub)
      (mem_ball.2 (by rw [dist_comm]; linarith))
  -- the derivative along the wall has positive determinant
  obtain ⟨ψ, hψ, Q, hQ, -, r, hr, hor⟩ := C.plane
  obtain ⟨ψ', hψ', Q', hQ', hQi', r', hr', hor'⟩ := C'.plane
  let t := Fin.tail C.center
  let k := fun v => Fin.tail (g (incl n v))
  have hincl : ∀ (p : Fin (n + 1) → ℝ), p 0 = 0 → incl n (Fin.tail p) = p := fun p hp => by
    rw [incl_apply, ← hp, Fin.cons_self_tail]
  have ht : incl n t = C.center := hincl _ C.center_zero
  have hnear : ∀ᶠ v in 𝓝 t, incl n v ∈ ball C.center δ :=
    (incl n).continuous.continuousAt.eventually_mem (by rw [ht]; exact ball_mem_nhds _ hδ)
  have htail : Continuous fun y : Fin (n + 1) → ℝ => (Fin.tail y : Fin n → ℝ) :=
    continuous_pi fun i => continuous_apply i.succ
  have hkc : ContinuousAt k t := htail.continuousAt.comp
    ((hcont _ (ht ▸ hz)).comp (incl n).continuous.continuousAt)
  have hk : incl n (k t) = C'.center := by
    rw [hincl _ ((hdim _ (ht ▸ hz)).2 (ht ▸ C.center_zero)), ht, hgz]
  have hinner : (fun v => ψ' (incl n (k v))) =ᶠ[𝓝 t] fun v => ψ (incl n v) := by
    have h1 : ∀ᶠ v in 𝓝 t, ψ (incl n v) = C.toFun (incl n v) :=
      (tendsto_nhdsWithin_iff.2 ⟨(incl n).continuous.tendsto' t _ ht,
        Eventually.of_forall fun v => show incl n v 0 = 0 by simp [incl_apply]⟩).eventually hψ
    have h2 : ∀ᶠ v in 𝓝 t, ψ' (incl n (k v)) = C'.toFun (incl n (k v)) :=
      (tendsto_nhdsWithin_iff.2 ⟨hk ▸ ((incl n).continuous.continuousAt.comp hkc).tendsto,
        Eventually.of_forall fun v => show incl n (k v) 0 = 0 by simp [incl_apply]⟩).eventually hψ'
    filter_upwards [h1, h2, hnear] with v h1 h2 h3
    rw [h2, h1, hincl _ ((hdim _ h3).2 (by simp [incl_apply])), heq _ h3]
  let J := Q.comp (incl n)
  let J' := Q'.comp (incl n)
  have hd : HasFDerivAt (fun v => ψ (incl n v)) J t :=
    (show HasFDerivAt ψ Q (incl n t) from ht.symm ▸ hQ).comp t (incl n).hasFDerivAt
  have hd' : HasFDerivAt (fun v => ψ' (incl n v)) J' (k t) :=
    (show HasFDerivAt ψ' Q' (incl n (k t)) from hk.symm ▸ hQ').comp _ (incl n).hasFDerivAt
  have hJ' : Function.Injective J' := fun u v huv => by
    funext i
    simpa [incl] using congrFun (hQi' huv) i.succ
  obtain ⟨F, hF⟩ := LinearMap.exists_leftInverse_of_injective J'.toLinearMap
    (LinearMap.ker_eq_bot.2 hJ')
  let A := (LinearMap.toContinuousLinearMap F).comp J
  have hA : HasFDerivAt k A t := hd'.of_comp_of_leftInverse hkc hd hinner
    fun v => LinearMap.congr_fun hF v
  have hJA : J'.comp A = J := ((hd'.comp t hA).congr_of_eventuallyEq hinner.symm).unique hd
  have hAdet : 0 < A.det := by
    rw [hor] at hor'
    change r • ExteriorAlgebra.map J.toLinearMap _ = r' • ExteriorAlgebra.map J'.toLinearMap _
      at hor'
    rw [show J.toLinearMap = J'.toLinearMap ∘ₗ A.toLinearMap from
      congrArg ContinuousLinearMap.toLinearMap hJA.symm, ← ExteriorAlgebra.map_comp_map,
      AlgHom.comp_apply, ExteriorAlgebra.map_ιMulti_eq_det_smul, map_smul, smul_smul] at hor'
    have h0 : ExteriorAlgebra.map J'.toLinearMap
        (ExteriorAlgebra.ιMulti ℝ n (Pi.basisFun ℝ (Fin n))) ≠ 0 :=
      (map_ne_zero_iff _ (ExteriorAlgebra.map_injective ⟨F, hF⟩)).2
        (ExteriorAlgebra.ιMulti_basis_ne_zero _)
    have h1 : r * A.det = r' := smul_left_injective ℝ h0 hor'
    exact (mul_pos_iff_of_pos_left hr).1 (h1 ▸ hr')
  have hgk : ∀ᶠ y in 𝓝 C.center, y 0 = 0 → Fin.tail (g y) = k (Fin.tail y) :=
    Eventually.of_forall fun y hy => by simp [k, hincl y hy]
  have hside := hop.eventually_side hmap C.center_zero
    (eventually_of_mem (ball_mem_nhds _ hδ) hdim) hA hAdet.ne' hgk
  -- compare the labels on either side
  obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff_ball.1
    (hside.and (ball_mem_nhds C.center hδ))
  have hpt : ∀ v : ℝ, v ≠ 0 → |v| < ε → (C.center + Pi.single 0 v : Fin (n + 1) → ℝ) ∈
      ball C.center ε := fun v _ hv => by simpa [dist_eq_norm, Pi.norm_single] using hv
  have hlab : ∀ y ∈ ball C.center ε, (StratifiedModel.wall n a b c).strat.label y =
      (StratifiedModel.wall n a b' c').strat.label (g y) := fun y hy => by
    rw [← C.label, ← heq y (hεball y hy).2, C'.label]
  constructor
  · have hy := hpt (-(ε / 2)) (by linarith) (by rw [abs_neg, abs_of_pos] <;> linarith)
    set y := C.center + Pi.single (0 : Fin (n + 1)) (-(ε / 2))
    have hy0 : y 0 < 0 := by simp [y, C.center_zero, hε]
    have hs := (hεball y hy).1 hy0.ne
    have hg0 : g y 0 < 0 := by
      by_contra hcon
      exact absurd hs (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hcon) hy0.le) hAdet.le))
    have := hlab y hy
    rw [StratifiedModel.wall_label_neg hy0, StratifiedModel.wall_label_neg hg0] at this
    exact eq_of_heq (Sigma.mk.inj this).2
  · have hy := hpt (ε / 2) (by linarith) (by rw [abs_of_pos] <;> linarith)
    set y := C.center + Pi.single (0 : Fin (n + 1)) (ε / 2)
    have hy0 : 0 < y 0 := by simp [y, C.center_zero, hε]
    have hs := (hεball y hy).1 hy0.ne'
    have hg0 : 0 < g y 0 :=
      (mul_pos_iff_of_pos_right hy0).1 ((mul_pos_iff_of_pos_right hAdet).1 hs)
    have := hlab y hy
    rw [StratifiedModel.wall_label_pos hy0, StratifiedModel.wall_label_pos hg0] at this
    exact eq_of_heq (Sigma.mk.inj this).2

/-- At every point of a wall, the source and the target are the two labels it is built from. -/
theorem isSourceTarget_wall_iff (a : L n) (b c : L (n + 1)) (hx : x 0 = 0) (b' c' : L (n + 1)) :
    (StratifiedModel.wall n a b c).strat.IsSourceTarget 𝓘(ℝ, Fin (n + 1) → ℝ) x a b' c' ↔
      b' = b ∧ c' = c := by
  have h : (StratifiedModel.wall n a b c).strat.IsSourceTarget 𝓘(ℝ, Fin (n + 1) → ℝ) x a b c := by
    refine ⟨StratifiedModel.wall_label_zero hx, _, rfl, id, mapsTo_univ _ _, injOn_id _,
      IsEmbedding.subtypeVal, ?_, fun y _ => ⟨rfl, id, EventuallyEq.rfl, contMDiffWithinAt_id,
        ?_, 1, one_pos, ?_⟩⟩
    · rw [image_id, nhdsWithin_univ]
      exact univ_mem
    · rw [show (StratifiedModel.wall n a b c).carrier = univ from rfl, mfderivWithin_univ,
        mfderiv_id]
      exact fun _ _ h => h
    · rw [show (StratifiedModel.wall n a b c).carrier = univ from rfl, mfderivWithin_univ,
        mfderiv_id, one_smul]
      exact (DFunLike.congr_fun ExteriorAlgebra.map_id _).symm
  exact ⟨fun h' => h'.eq_and_eq h, fun ⟨hb, hc⟩ => by rw [hb, hc]; exact h⟩

end OrientedStratification
