import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Compact
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Unique

/-!
# Surgeries along tubes that correspond near the cores

Surgeries along two families of tubes give orientation-preservingly diffeomorphic manifolds when
the end of an ambient isotopy with compact support carries one family onto the other near the
cores, up to conjugation of the discs.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_diffeomorph_of_germ`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.Link

/-- The identity or complex conjugation, for the discs of a tube. -/
def discFlip (b : Bool) : ℂ ≃L[ℝ] ℂ := if b then Complex.conjCLE else .refl ℝ ℂ

/-- The change of the angle that goes with `discFlip`. -/
def angleFlip (b : Bool) : ℝ ≃L[ℝ] ℝ := if b then ContinuousLinearEquiv.neg ℝ else .refl ℝ ℝ

/-- The value of `discFlip`. -/
lemma discFlip_apply (b : Bool) (z : ℂ) :
    discFlip b z = if b then (starRingEnd ℂ) z else z := by cases b <;> simp [discFlip]

/-- The value of `angleFlip`. -/
lemma angleFlip_apply (b : Bool) (t : ℝ) : angleFlip b t = if b then -t else t := by
  cases b <;> simp [angleFlip]

/-- `discFlip` turns the angle by `angleFlip`. -/
lemma discFlip_polar (b : Bool) (r t : ℝ) :
    discFlip b (r * unitPoint t) = r * unitPoint (angleFlip b t) := by
  cases b <;>
    simp [discFlip, angleFlip, unitPoint, ← Complex.exp_conj, Complex.conj_ofNat, Complex.exp_neg]

/-- `discFlip` is an involution. -/
lemma discFlip_discFlip (b : Bool) (z : ℂ) : discFlip b (discFlip b z) = z := by
  cases b <;> simp [discFlip]

/-- The new cores are parametrised with period one in either direction. -/
lemma periodic_angleFlip {X : Type*} {f : ℝ → X} (hf : Periodic f 1) (b : Bool) :
    Periodic (fun t => f (angleFlip b t)) 1 := fun t => by
  cases b
  · exact hf t
  · simp only [angleFlip_apply, if_true, neg_add, ← sub_eq_add_neg, hf.sub_eq]

variable {L L' : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {τ' : Fin L'.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o' : ManifoldOrientation (𝓡 3) N} {ψ' : SphereThree → N}
  {σ' : Fin L'.numComponents → ℝ × ℂ → N}
  {φ : AmbientIsotopy} {e : Fin L.numComponents ≃ Fin L'.numComponents}
  {b : Fin L.numComponents → Bool}

namespace IsSurgeryGluing

/-- The isotopy carries the components onto the components. -/
lemma curve_of_germ (g : L.IsSurgeryGluing o τ ψ σ) (g' : L'.IsSurgeryGluing o' τ' ψ' σ')
    (h : ∀ i, ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t : ℝ,
      φ.toFun 1 (τ i (t, z)) = τ' (e i) (t, discFlip (b i) z)) (i : Fin L.numComponents) (t : ℝ) :
    φ.toFun 1 (L.curve i t) = L'.curve (e i) t := by
  rw [← g.tubes.core i t, ← g'.tubes.core (e i) t, (h i).self_of_nhds t, map_zero]

/-- The map induced between the two results of surgery. -/
theorem exists_map_of_germ (g : L.IsSurgeryGluing o τ ψ σ) (g' : L'.IsSurgeryGluing o' τ' ψ' σ')
    {Φ : SphereThree → SphereThree} (hΦ : ∀ p, Φ (toSphereThree p) = toSphereThree (φ.toFun 1 p))
    (h : ∀ i, ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t : ℝ,
      φ.toFun 1 (τ i (t, z)) = τ' (e i) (t, discFlip (b i) z)) :
    ∃ f : M → N, (∀ q ∉ L.sphereImage, f (ψ q) = ψ' (Φ q)) ∧
      (∀ i t, f (σ i (t, 0)) = σ' (e i) (angleFlip (b i) t, 0)) ∧
      ∀ i, ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t, f (σ i (t, z)) = σ' (e i) (angleFlip (b i) t, z) := by
  have hx : ∀ x : M, ∃ y : N, (∀ q ∉ L.sphereImage, ψ q = x → y = ψ' (Φ q)) ∧
      ∀ i t, σ i (t, 0) = x → y = σ' (e i) (angleFlip (b i) t, 0) := fun x => by
    rcases g.cover x with ⟨q₀, hq₀, rfl⟩ | ⟨i₀, t₀, rfl⟩
    · exact ⟨ψ' (Φ q₀), fun q hq hqq => by rw [g.exterior_injective hq hq₀ hqq],
        fun i t ht => (g.core_notMem i t ⟨q₀, hq₀, ht.symm⟩).elim⟩
    · refine ⟨σ' (e i₀) (angleFlip (b i₀) t₀, 0),
        fun q hq hqq => (g.core_notMem i₀ t₀ ⟨q, hq, hqq⟩).elim, fun i t ht => ?_⟩
      obtain ⟨rfl, k, rfl⟩ := g.core_eq_imp _ _ _ _ ht
      have hper := periodic_angleFlip (f := fun s => σ' (e i) (s, 0))
        (fun s => g'.solid_periodic (e i) s 0) (b i)
      simpa using hper.int_mul k t
  choose f hf hf' using hx
  refine ⟨f, fun q hq => hf _ q hq rfl, fun i t => hf' _ i t rfl, fun i => ?_⟩
  obtain ⟨δ, hδ, hgerm⟩ := Metric.eventually_nhds_iff.1 (h i)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with z hz t
  rcases eq_or_ne z 0 with rfl | hz0
  · exact hf' _ i t rfl
  obtain ⟨r, c, hr, hc⟩ := exists_polar hz0
  obtain ⟨u, hu⟩ : ∃ u, unitPoint u = (c : ℂ) := ⟨_, unitPoint_arg c⟩
  rw [← hu] at hc
  subst hc
  have hnorm : ‖(r : ℂ) * unitPoint t‖ = ‖(r : ℂ) * unitPoint u‖ := by
    rw [norm_mul, norm_mul, unitPoint, unitPoint, Circle.norm_coe, Circle.norm_coe]
  have hq : toSphereThree (τ i (u, r * unitPoint t)) ∉ L.sphereImage := fun ⟨y, hy, hye⟩ => by
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hy
    rw [← g.tubes.core j s] at hye
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
      (g.tubes.eq_imp _ _ _ _ (toSphereThree_injective hye)).2.1.symm
  rw [g.gluing i t u r hr, hf _ _ hq rfl, hΦ, g'.gluing (e i) _ u r hr, hgerm ?_ u, discFlip_polar]
  rw [dist_zero_right, hnorm]
  exact mem_ball_zero_iff.1 hz

/-- The induced map is smooth. -/
theorem contMDiff_map_of_germ (g : L.IsSurgeryGluing o τ ψ σ)
    (g' : L'.IsSurgeryGluing o' τ' ψ' σ') {Φ : SphereThree → SphereThree}
    (hΦc : ContMDiff (𝓡 3) (𝓡 3) ∞ Φ) (hΦs : ∀ q ∉ L.sphereImage, Φ q ∉ L'.sphereImage)
    {f : M → N} (hf : ∀ q ∉ L.sphereImage, f (ψ q) = ψ' (Φ q))
    (hσ : ∀ i, ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t, f (σ i (t, z)) = σ' (e i) (angleFlip (b i) t, z)) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ f := fun x => by
  rcases g.cover x with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
  · have hl := g.exterior_localDiffeomorph q hq
    have hi : hl.localInverse (ψ q) = q := hl.localInverse_left_inv hl.localInverse_mem_target
    have hcomp : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (ψ' ∘ Φ) q :=
      (g'.exterior_localDiffeomorph _ (hΦs q hq)).contMDiffAt.comp q (hΦc q)
    refine (hcomp.comp_of_eq hl.localInverse_contMDiffAt hi).congr_of_eventuallyEq ?_
    have hm : ∀ᶠ y in 𝓝 (ψ q), hl.localInverse y ∉ L.sphereImage :=
      hl.localInverse_contMDiffAt.continuousAt.eventually
        (by rw [hi]; exact L.isClosed_sphereImage.isOpen_compl.mem_nhds hq)
    filter_upwards [hm, hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source]
      with y hy hys
    exact (congrArg f (hl.localInverse_right_inv hys)).symm.trans (hf _ hy)
  · have hl := g.solid_localDiffeomorph i (t, 0)
    have hi : hl.localInverse (σ i (t, 0)) = (t, 0) :=
      hl.localInverse_left_inv hl.localInverse_mem_target
    let A : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
      (angleFlip (b i)).toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℂ)
    have hcomp : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (σ' (e i) ∘ A) (t, 0) :=
      (g'.solid_localDiffeomorph (e i) (A (t, 0))).contMDiffAt.comp (t, 0)
        A.contMDiff.contMDiffAt
    refine (hcomp.comp_of_eq hl.localInverse_contMDiffAt hi).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), f (σ i p) = σ' (e i) (A p) := by
      filter_upwards [(continuous_snd.continuousAt (x := ((t, 0) : ℝ × ℂ))).eventually (hσ i)]
        with p hp
      exact hp p.1
    have hm := hl.localInverse_contMDiffAt.continuousAt.eventually
      (p := fun p => f (σ i p) = σ' (e i) (A p)) (by rw [hi]; exact hev)
    filter_upwards [hm, hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source]
      with y hy hys
    exact (congrArg f (hl.localInverse_right_inv hys)).symm.trans hy

/-- Surgeries along tubes that correspond near the cores under an isotopy with compactly
supported end give manifolds with an orientation-preserving diffeomorphism between them, which on
the exterior is the end of the isotopy. -/
theorem exists_diffeomorph_eqOn_of_germ (g : L.IsSurgeryGluing o τ ψ σ)
    (g' : L'.IsSurgeryGluing o' τ' ψ' σ')
    (hφ : φ.toFun 1 =ᶠ[cocompact (EuclideanSpace ℝ (Fin 3))] id)
    (h : ∀ i, ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t : ℝ,
      φ.toFun 1 (τ i (t, z)) = τ' (e i) (t, discFlip (b i) z)) :
    ∃ (f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (Φ : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree),
      IsOrientationPreserving o o' f ∧
      (∀ p, Φ (toSphereThree p) = toSphereThree (φ.toFun 1 p)) ∧
      (∀ q, Φ q ∈ L'.sphereImage ↔ q ∈ L.sphereImage) ∧
      ∀ q ∉ L.sphereImage, f (ψ q) = ψ' (Φ q) := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := AmbientIsotopy.exists_sphereDiffeomorph hφ
  have hc := curve_of_germ g g' h
  have hs : ∀ q ∉ L.sphereImage, Φ q ∉ L'.sphereImage := by
    rintro q hq ⟨y, hy, hye⟩
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [← hc i s, ← hΦ] at hye
    exact hq ⟨_, mem_iUnion.2 ⟨i, s, rfl⟩, Φ.injective hye⟩
  have hs' : ∀ q ∉ L'.sphereImage, Φ.symm q ∉ L.sphereImage := by
    rintro q hq ⟨y, hy, hye⟩
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
    refine hq ⟨_, mem_iUnion.2 ⟨e i, s, rfl⟩, ?_⟩
    rw [← hc i s, ← hΦ, hye, Φ.apply_symm_apply]
  have h' : ∀ j, ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t : ℝ,
      φ.symm.toFun 1 (τ' j (t, z)) = τ (e.symm j) (t, discFlip (b (e.symm j)) z) := fun j => by
    have hcont : Tendsto (discFlip (b (e.symm j))) (𝓝 0) (𝓝 0) := by
      simpa using (discFlip (b (e.symm j))).continuous.tendsto 0
    filter_upwards [hcont.eventually (h (e.symm j))] with z hz t
    have := congrArg (φ.invFun 1) (hz t)
    rw [φ.left_inv, discFlip_discFlip, e.apply_symm_apply] at this
    exact this.symm
  obtain ⟨f, hf, hf0, hfσ⟩ := exists_map_of_germ g g' hΦ h
  obtain ⟨k, hk, hk0, hkσ⟩ := exists_map_of_germ (φ := φ.symm) (b := fun j => b (e.symm j))
    g' g hΦ' h'
  have hflip : ∀ b t, angleFlip b (angleFlip b t) = t := fun b t => by
    cases b <;> simp [angleFlip_apply]
  have hkf : ∀ x, k (f x) = x := fun x => by
    rcases g.cover x with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
    · rw [hf q hq, hk _ (hs q hq), Φ.symm_apply_apply]
    · rw [hf0, hk0, e.symm_apply_apply, hflip]
  have hfk : ∀ y, f (k y) = y := fun y => by
    rcases g'.cover y with ⟨q, hq, rfl⟩ | ⟨j, t, rfl⟩
    · rw [hk q hq, hf _ (hs' q hq), Φ.apply_symm_apply]
    · rw [hk0, hf0, e.apply_symm_apply, hflip]
  let F : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N :=
    { toFun := f, invFun := k, left_inv := hkf, right_inv := hfk
      contMDiff_toFun := contMDiff_map_of_germ g g' Φ.contMDiff hs hf hfσ
      contMDiff_invFun := contMDiff_map_of_germ g' g Φ.symm.contMDiff hs' hk hkσ }
  refine ⟨F, Φ, isOrientationPreserving_of_dense (dense_image g) (F.contMDiff.of_le (by simp))
    (fun y => bijective_differential (F.isLocalDiffeomorph y) (by simp)) ?_, hΦ,
    fun q => ⟨fun hm => not_not.1 fun hq => hs q hq hm, fun hq => not_not.1 fun hm => ?_⟩, hf⟩
  swap
  · exact hs' _ hm (by simpa using hq)
  rintro _ ⟨x, hx, rfl⟩
  have hq : toSphereThree x ∉ L.sphereImage := fun ⟨y, hy, hye⟩ =>
    hx (toSphereThree_injective hye ▸ hy)
  have hx' : φ.toFun 1 x ∉ L'.image := fun hm => hs _ hq ⟨_, hm, (hΦ x).symm⟩
  have hψd : MDifferentiableAt (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) x :=
    ((g.exterior_localDiffeomorph _ hq).mdifferentiableAt (by simp)).comp x
      ((contMDiff_toSphereThree x).mdifferentiableAt (by simp))
  have hψd' : MDifferentiableAt (𝓡 3) (𝓡 3) (ψ' ∘ toSphereThree) (φ.toFun 1 x) := by
    have hq' : toSphereThree (φ.toFun 1 x) ∉ L'.sphereImage := fun ⟨y, hy, hye⟩ =>
      hx' (toSphereThree_injective hye ▸ hy)
    exact ((g'.exterior_localDiffeomorph _ hq').mdifferentiableAt (by simp)).comp _
      ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
  refine (g.preservesOrientationAt hx).of_comp_right ?_ (F.mdifferentiable (by simp) _) hψd
  refine (PreservesOrientationAt.comp (g := ψ' ∘ toSphereThree) (f := φ.toFun 1)
    (g'.preservesOrientationAt hx') (φ.preservesOrientationAt_toFun 1 x) hψd'
    (((φ.smooth_at 1).contMDiff x).mdifferentiableAt (by simp))).congr ?_
  filter_upwards [continuous_toSphereThree.continuousAt.eventually
    (L.isClosed_sphereImage.isOpen_compl.mem_nhds hq)] with y hy
  show f (ψ (toSphereThree y)) = ψ' (toSphereThree (φ.toFun 1 y))
  rw [hf _ hy, hΦ]

/-- Surgeries along tubes that correspond near the cores under an isotopy with compactly
supported end give orientation-preservingly diffeomorphic manifolds. -/
theorem exists_diffeomorph_of_germ (g : L.IsSurgeryGluing o τ ψ σ)
    (g' : L'.IsSurgeryGluing o' τ' ψ' σ')
    (hφ : φ.toFun 1 =ᶠ[cocompact (EuclideanSpace ℝ (Fin 3))] id)
    (h : ∀ i, ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t : ℝ,
      φ.toFun 1 (τ i (t, z)) = τ' (e i) (t, discFlip (b i) z)) :
    ∃ f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N, IsOrientationPreserving o o' f :=
  let ⟨f, _, hf, _⟩ := exists_diffeomorph_eqOn_of_germ g g' hφ h
  ⟨f, hf⟩

end IsSurgeryGluing

end Canon.Link

end
