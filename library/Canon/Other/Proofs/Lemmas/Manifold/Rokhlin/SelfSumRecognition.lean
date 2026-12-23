import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.DiscPair
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.SphereSummand
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Symm
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.CircleSphereSelfSum
import Canon.Other.Proofs.Lemmas.Manifold.TangentMapFamily

/-!
# A sum with itself is a sum with circle times sphere

A connected three-manifold is its sum with the three-sphere along any disc. When two discs along
which the manifold is summed with itself are moved into that disc, the sum is made in the sphere,
where it gives `S¹ × S²`.

## Main results

* `Canon.IsSelfSumBy.eq_of_notMem`, `Canon.IsSelfSumBy.comp_diffeomorph`;
* `Canon.IsSelfSumBy.exists_isOrientedConnectedSumBy`.
-/

noncomputable section

open Set Metric Function Topology TopologicalSpace Module Filter
open scoped Manifold ContDiff

namespace Canon

open SphereThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- An injective local diffeomorphism of space preserving orientation is a disc. -/
theorem IsOrientedDisc.of_injective {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {o : ManifoldOrientation (𝓡 n) M} {i : EuclideanSpace ℝ (Fin n) → M} (hinj : Injective i)
    (hl : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ i)
    (ho : IsOrientationPreserving (standardOrientation n) o i) : IsOrientedDisc o i :=
  .of_isOrientationPreserving
    (.of_continuous_injective_isOpenMap hl.contMDiff.continuous hinj hl.isOpenMap) hl ho

variable {P P' N : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] [TopologicalSpace P'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P']
  [IsManifold (𝓡 3) ∞ P'] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oP : ManifoldOrientation (𝓡 3) P}
  {oP' : ManifoldOrientation (𝓡 3) P'} {o : ManifoldOrientation (𝓡 3) N}
  {a b : EuclideanSpace ℝ (Fin 3) → P}
  {ψ : ↥(puncturedAt (𝓡 3) (a 0) ⊓ puncturedAt (𝓡 3) (b 0)) → N}

namespace IsSelfSumBy

/-- Off the closed balls a sum of a manifold with itself identifies nothing. -/
theorem eq_of_notMem (h : IsSelfSumBy oP o a b ψ)
    {p q : ↥(puncturedAt (𝓡 3) (a 0) ⊓ puncturedAt (𝓡 3) (b 0))}
    (hp : (p : P) ∉ a '' closedBall 0 1 ∪ b '' closedBall 0 1) (e : ψ p = ψ q) : p = q := by
  rcases (h.eq_iff p q).1 e with e | ⟨u, hu, t, ht, ⟨e₁, -⟩ | ⟨-, e₂⟩⟩
  · exact e
  · exact absurd (.inl ⟨t • u, by
      rw [mem_closedBall_zero_iff, norm_smul_of_mem_sphere hu ht.1.le]; exact ht.2.le, e₁.symm⟩) hp
  · exact absurd (.inr ⟨(1 - t) • u, by
      rw [mem_closedBall_zero_iff, norm_smul_of_mem_sphere hu (sub_nonneg.2 ht.2.le)]
      linarith [ht.1], e₂.symm⟩) hp

/-- A diffeomorphism carrying the closed balls of the discs to those of others carries the sum to
a sum along these. -/
theorem comp_diffeomorph (h : IsSelfSumBy oP o a b ψ) (g : P ≃ₘ⟮𝓡 3, 𝓡 3⟯ P')
    (hg : IsOrientationPreserving oP oP' g) {a' b' : EuclideanSpace ℝ (Fin 3) → P'}
    (ha' : IsOrientedDisc oP' a') (hb' : IsOrientedDisc (-oP') b')
    (ea : EqOn (g ∘ a) a' (closedBall 0 1)) (eb : EqOn (g ∘ b) b' (closedBall 0 1)) :
    ∃ ψ', IsSelfSumBy oP' o a' b' ψ' := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let U := puncturedAt (𝓡 3) (a 0) ⊓ puncturedAt (𝓡 3) (b 0)
  let U' := puncturedAt (𝓡 3) (a' 0) ⊓ puncturedAt (𝓡 3) (b' 0)
  have h0 : (0 : E) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  have hmem : ∀ x : U', g.symm x ∈ U := fun x => by
    refine ⟨fun e => x.2.1 ?_, fun e => x.2.2 ?_⟩
    · have e' := congrArg g (mem_singleton_iff.1 e)
      rw [g.apply_symm_apply] at e'
      exact e'.trans (ea h0)
    · have e' := congrArg g (mem_singleton_iff.1 e)
      rw [g.apply_symm_apply] at e'
      exact e'.trans (eb h0)
  let r : U' → U := fun x => ⟨g.symm x, hmem x⟩
  have hrc : Continuous r := (g.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have hr : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ r := fun x =>
    (U.isLocalDiffeomorph_val (r x)).of_comp hrc.continuousAt
      ((U'.isLocalDiffeomorph_val x).comp (g := g.symm) (hg := g.symm.isLocalDiffeomorph x))
  have hro : IsOrientationPreserving (oP'.restrict U') (oP.restrict U) r := fun x =>
    PreservesOrientationAt.of_comp_left (g := (Subtype.val : U → P)) (o'' := oP)
      (oP.isOrientationPreserving_restrict U (r x))
      (PreservesOrientationAt.comp (g := g.symm) (hg.symm_diffeomorph _)
        (oP'.isOrientationPreserving_restrict U' x)
        ((g.symm.isLocalDiffeomorph _).mdifferentiableAt hn)
        ((U'.isLocalDiffeomorph_val x).mdifferentiableAt hn))
      ((U.isLocalDiffeomorph_val _).mdifferentiableAt hn) ((hr x).mdifferentiableAt hn)
  have hball : ∀ {u : E}, u ∈ sphere (0 : E) 1 → ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 →
      t • u ∈ closedBall (0 : E) 1 ∧ (1 - t) • u ∈ closedBall (0 : E) 1 := fun hu t ht => by
    refine ⟨mem_closedBall_zero_iff.2 ?_, mem_closedBall_zero_iff.2 ?_⟩
    · rw [norm_smul_of_mem_sphere hu ht.1.le]; exact ht.2.le
    · rw [norm_smul_of_mem_sphere hu (sub_nonneg.2 ht.2.le)]; linarith [ht.1]
  have hpull : ∀ (x : U') (c : E → P) (c' : E → P') (v : E), g (c v) = c' v →
      ((r x : P) = c v ↔ (x : P') = c' v) := fun x c c' v e => by
    rw [← e]
    exact ⟨fun e₁ => (g.apply_symm_apply _).symm.trans (congrArg g e₁),
      fun e₁ => (congrArg g.symm e₁).trans (g.symm_apply_apply _)⟩
  refine ⟨ψ ∘ r, ha', hb', ?_, fun x => (hr x).comp (g := ψ) (hg := h.isLocalDiffeomorph _),
    fun x => PreservesOrientationAt.comp (g := ψ) (f := r) (h.orientation _) (hro x)
      ((h.isLocalDiffeomorph _).mdifferentiableAt hn)
      ((hr x).mdifferentiableAt hn), fun z => ?_, fun p q => ?_⟩
  · rw [← ea.image_eq, ← eb.image_eq, image_comp, image_comp]
    exact disjoint_image_of_injective g.injective h.disjoint
  · obtain ⟨x, rfl⟩ := h.surjective z
    refine ⟨⟨g x, fun e => x.2.1 (g.injective ((mem_singleton_iff.1 e).trans (ea h0).symm)),
      fun e => x.2.2 (g.injective ((mem_singleton_iff.1 e).trans (eb h0).symm))⟩, ?_⟩
    exact congrArg ψ (Subtype.ext (g.symm_apply_apply _))
  · refine (h.eq_iff _ _).trans (or_congr ⟨fun e => Subtype.ext ?_, fun e => congrArg r e⟩ ?_)
    · exact g.symm.injective (congrArg Subtype.val e)
    · refine exists_congr fun u => and_congr_right fun hu => exists_congr fun t =>
        and_congr_right fun ht => or_congr ?_ ?_
      · exact and_congr (hpull p a a' _ (ea (hball hu ht).1))
          (hpull q b b' _ (eb (hball hu ht).2))
      · exact and_congr (hpull q a a' _ (ea (hball hu ht).1))
          (hpull p b b' _ (eb (hball hu ht).2))

end IsSelfSumBy

/-- Space shrunk into a small ball about a point on the first axis. -/
private def smallBall (l s : ℝ) (v : E) : E :=
  l • (EuclideanSpace.single 0 s + (1 / 2 : ℝ) • ballShrink v)

private theorem norm_smallBall_le {l s : ℝ} (hl : 0 < l) (hs : |s| ≤ 1) (v : E) :
    ‖smallBall l s v‖ ≤ 2 * l := by
  rw [smallBall, norm_smul, Real.norm_of_nonneg hl.le, mul_comm 2 l]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hl.le
  rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, Real.norm_of_nonneg (by norm_num)]
  linarith [norm_ballShrink_lt v]

private theorem smallBall_ne {l : ℝ} (hl : 0 < l) (v w : E) :
    smallBall l 1 v ≠ smallBall l (-1) w := fun e => by
  have h := congrArg (fun z : E => z 0) (smul_right_injective E hl.ne' e)
  simp at h
  linarith [(abs_lt.1 ((PiLp.norm_apply_le (ballShrink v) 0).trans_lt (norm_ballShrink_lt v))).1,
    (abs_lt.1 ((PiLp.norm_apply_le (ballShrink w) 0).trans_lt (norm_ballShrink_lt w))).2]

private theorem smallBall_injective {l : ℝ} (hl : 0 < l) (s : ℝ) :
    Injective (smallBall l s) := fun _ _ e =>
  ballShrink_injective (smul_right_injective E (show (1 / 2 : ℝ) ≠ 0 by norm_num)
    (add_left_cancel (smul_right_injective E hl.ne' e)))

private theorem smallBall_regular {l : ℝ} (hl : 0 < l) (s : ℝ) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (smallBall l s) ∧
      IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (smallBall l s) := by
  set d : ℝ := l * (1 / 2)
  have hd : 0 < d := by positivity
  let T : E → E := fun w => l • (EuclideanSpace.single 0 s + (1 / 2 : ℝ) • w)
  have hT : ∀ w, HasFDerivAt T (d • ContinuousLinearMap.id ℝ E) w := fun w => by
    have h : HasFDerivAt T (l • (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E) w :=
      ((((hasFDerivAt_id (𝕜 := ℝ) w).const_smul (1 / 2 : ℝ)).const_add
        (EuclideanSpace.single (0 : Fin 3) s)).const_smul l)
    rwa [smul_smul] at h
  have hTinj : Injective T := fun _ _ e => smul_right_injective E (show (1 / 2 : ℝ) ≠ 0 by norm_num)
    (add_left_cancel (smul_right_injective E hl.ne' e))
  have hTo : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) T := fun w =>
    PuncturedSum.preservesOrientationAt_of_hasFDerivAt 2 (hT w) (by
      simp [LinearMap.det_smul, hd])
  have hTl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ T := fun w =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ
      ((contDiff_const.add (contDiff_id.const_smul (1 / 2 : ℝ))).const_smul l).contMDiff.contMDiffOn
      hTinj.injOn (fun y _ => (hTo y).bijective) (mem_univ w)
  have h0 : ballShrink =ᶠ[𝓝 (0 : E)] id := eventually_of_mem
    (ball_mem_nhds (0 : E) (show (0 : ℝ) < 1 / 2 by norm_num))
    fun w hw => ballShrink_of_norm_le (mem_ball_zero_iff.1 hw).le
  have hbo : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3)
      (ballShrink (n := 3)) := fun v =>
    ((preservesOrientationAt_id (0 : E)).congr h0).of_isPreconnected isPreconnected_univ
      (fun w _ => (isLocalDiffeomorph_ballShrink w).contMDiffAt.of_le (by simp))
      (fun w _ => bijective_differential (isLocalDiffeomorph_ballShrink w) (by simp)) (mem_univ _)
      (mem_univ v)
  exact ⟨fun v => (isLocalDiffeomorph_ballShrink v).comp (g := T) (hg := hTl _), fun v =>
    PreservesOrientationAt.comp (g := T) (hTo _) (hbo v)
      ((hTl _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_ballShrink v).mdifferentiableAt (by simp))⟩

/-- The two small discs inside a disc. -/
private theorem isOrientedDisc_small {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : ManifoldOrientation (𝓡 3) M} {i : E → M} (hi : IsOrientedDisc oM i) {l : ℝ}
    (hl : 0 < l) :
    IsOrientedDisc oM (i ∘ smallBall l 1) ∧
      IsOrientedDisc (-oM) ((i ∘ smallBall l (-1)) ∘ PuncturedSum.reflect 2) ∧
      Disjoint ((i ∘ smallBall l 1) '' closedBall 0 1)
        (((i ∘ smallBall l (-1)) ∘ PuncturedSum.reflect 2) '' closedBall 0 1) := by
  have key : ∀ s, IsOrientedDisc oM (i ∘ smallBall l s) := fun s =>
    .of_injective (hi.isOpenEmbedding.injective.comp (smallBall_injective hl s))
      (fun v => ((smallBall_regular hl s).1 v).comp (g := i) (hg := hi.isLocalDiffeomorph _))
      fun v => (hi.preservesOrientationAt _).comp ((smallBall_regular hl s).2 v)
        ((hi.isLocalDiffeomorph _).mdifferentiableAt (by simp))
        (((smallBall_regular hl s).1 v).mdifferentiableAt (by simp))
  refine ⟨key 1, IsOrientedDisc.comp_reflect (by rw [neg_neg]; exact key (-1)), ?_⟩
  rw [disjoint_left]
  rintro _ ⟨v, -, rfl⟩ ⟨w, -, e⟩
  exact smallBall_ne hl v _ (hi.isOpenEmbedding.injective e.symm)

private theorem isLocalDiffeomorphAt_toSphereThree (x : E) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ toSphereThree x :=
  have : Nonempty SphereThree := ⟨northPole⟩
  isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn
    toSphereThree_injective.injOn
    (fun y _ => (preservesOrientationAt_toSphereThree y).bijective) (mem_univ _)

open CircleSurgery in
/-- A sum of a connected closed three-manifold with itself is its connected sum with `S¹ × S²`,
and spin structures that agree along the sum with itself agree along the connected sum. -/
theorem IsSelfSumBy.exists_isOrientedConnectedSumBy {P N : ClosedOrientedManifold 3}
    [ConnectedSpace P.carrier] {a b : EuclideanSpace ℝ (Fin 3) → P.carrier}
    {ψ : ↥(puncturedAt (𝓡 3) (a 0) ⊓ puncturedAt (𝓡 3) (b 0)) → N.carrier}
    (h : IsSelfSumBy P.orientation N.orientation a b ψ) :
    ∃ (i : EuclideanSpace ℝ (Fin 3) → P.carrier)
      (j : EuclideanSpace ℝ (Fin 3) → circleTimesSphereManifold.carrier)
      (φ₁ : puncturedAt (𝓡 3) (i 0) → N.carrier) (φ₂ : puncturedAt (𝓡 3) (j 0) → N.carrier),
      IsOrientedConnectedSumBy P.orientation circleTimesSphereManifold.orientation N.orientation
        i j φ₁ φ₂ ∧
      ∀ (sP : ManifoldSpinStructure P.orientation 3) (sN : ManifoldSpinStructure N.orientation 3),
        sP.AgreesAlong sN ψ (a '' closedBall 0 1 ∪ b '' closedBall 0 1) →
          sP.AgreesAlong sN φ₁ (i '' closedBall 0 1) := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace SphereThree := isConnected_iff_connectedSpace.1 (isConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num))
    0 zero_le_one)
  have h0 : (0 : E) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  -- the small discs of the sphere give the product
  obtain ⟨Ψ₀, hΨ₀⟩ := exists_isSelfSumBy_circleTimesSphere
  set a₁ : E → SphereThree := toSphereThree ∘ smallBall 1 1
  set b₁ : E → SphereThree := (toSphereThree ∘ smallBall 1 (-1)) ∘ PuncturedSum.reflect 2
  have hT : IsOrientedDisc (ManifoldOrientation.sphere 3) toSphereThree :=
    .of_injective toSphereThree_injective isLocalDiffeomorphAt_toSphereThree
      fun x => preservesOrientationAt_toSphereThree x
  obtain ⟨ha₁, hb₁, hd₁⟩ := isOrientedDisc_small hT one_pos
  obtain ⟨g, hg, hga, hgb⟩ := exists_diffeomorph_eqOn_pair (by norm_num) hΨ₀.disc₁ hΨ₀.disc₂
    hΨ₀.disjoint ha₁ hb₁ hd₁
  obtain ⟨Ψ, hΨ⟩ := hΨ₀.comp_diffeomorph g hg ha₁ hb₁ hga hgb
  -- the discs of the manifold moved into one disc
  obtain ⟨x₀⟩ := (inferInstance : Nonempty P.carrier)
  obtain ⟨i₀, hi₀, -⟩ := exists_isOrientedDisc (m := 2) P.orientation (x := x₀)
    BoundarylessManifold.isInteriorPoint
  obtain ⟨ha₂, hb₂, hd₂⟩ := isOrientedDisc_small hi₀ (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨H, hH, hHa, hHb⟩ :=
    exists_diffeomorph_eqOn_pair (by norm_num) ha₂ hb₂ hd₂ h.disc₁ h.disc₂ h.disjoint
  set i : E → P.carrier := H ∘ i₀
  have hi : IsOrientedDisc P.orientation i :=
    .of_injective (H.injective.comp hi₀.isOpenEmbedding.injective)
      (fun v => (hi₀.isLocalDiffeomorph v).comp (g := H) (hg := H.isLocalDiffeomorph _))
      fun v => PreservesOrientationAt.comp (g := H) (f := i₀) (hH _) (hi₀.preservesOrientationAt v)
        ((H.isLocalDiffeomorph _).mdifferentiableAt hn)
        ((hi₀.isLocalDiffeomorph v).mdifferentiableAt hn)
  obtain ⟨θ₁, θ₂, hθ, hθid, hθball⟩ := hi.exists_sphereSummand (show (0 : ℝ) < 4 by norm_num)
  have hpole : ∀ y, toSphereThree y ∈ puncturedAt (𝓡 3) (poleDisc 4 0) := fun y e =>
    toSphereThree_ne_northPole y ((mem_singleton_iff.1 e).trans (poleDisc_zero 4))
  have hval : ∀ (s : ℝ), |s| ≤ 1 → ∀ v,
      θ₂ ⟨toSphereThree (smallBall 1 s v), hpole _⟩ = i (smallBall (1 / 4) s v) := fun s hs v => by
    rw [hθball _ _ ((norm_smallBall_le one_pos hs v).trans_eq (by norm_num))]
    simp [smallBall]
  have hva : ∀ v ∈ closedBall (0 : E) 1, ∀ hm, θ₂ ⟨a₁ v, hm⟩ = a v := fun v hv _ =>
    (hval 1 (by simp) v).trans (hHa hv)
  have hvb : ∀ v ∈ closedBall (0 : E) 1, ∀ hm, θ₂ ⟨b₁ v, hm⟩ = b v := fun v hv _ =>
    (hval (-1) (by simp) _).trans (hHb hv)
  have hout : ∀ p, θ₁ p ∉ a '' closedBall 0 1 ∪ b '' closedBall 0 1 := fun p => by
    have key : ∀ y : E, ‖y‖ ≤ 2 → θ₁ p ≠ θ₂ ⟨toSphereThree y, hpole y⟩ := fun y hy e => by
      obtain ⟨u, -, t, -, -, e'⟩ := (hθ.eq_iff _ _).1 e
      exact poleDisc_ne_toSphereThree (show (0 : ℝ) < 4 by norm_num) (y := y)
        (by linarith) _ e'.symm
    rintro (⟨v, hv, e⟩ | ⟨v, hv, e⟩)
    · exact key _ ((norm_smallBall_le one_pos (by simp) v).trans_eq (mul_one 2))
        (e.symm.trans (hva v hv (hpole _)).symm)
    · exact key _ ((norm_smallBall_le one_pos (by simp) _).trans_eq (mul_one 2))
        (e.symm.trans (hvb v hv (hpole _)).symm)
  -- the first map
  let U := puncturedAt (𝓡 3) (a 0) ⊓ puncturedAt (𝓡 3) (b 0)
  have hmem₁ : ∀ p, θ₁ p ∈ U := fun p => ⟨fun e => hout p (.inl ⟨0, h0, e.symm⟩),
    fun e => hout p (.inr ⟨0, h0, e.symm⟩)⟩
  let ι₁ : puncturedAt (𝓡 3) (i 0) → U := fun p => ⟨θ₁ p, hmem₁ p⟩
  have hι₁ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι₁ := fun p =>
    (U.isLocalDiffeomorph_val (ι₁ p)).of_comp
      (hθ.isLocalDiffeomorph₁.contMDiff.continuous.subtype_mk _).continuousAt
      (hθ.isLocalDiffeomorph₁ p)
  have hι₁o : IsOrientationPreserving (P.orientation.restrict (puncturedAt (𝓡 3) (i 0)))
      (P.orientation.restrict U) ι₁ := fun p =>
    PreservesOrientationAt.of_comp_left (g := (Subtype.val : U → P.carrier))
      (P.orientation.isOrientationPreserving_restrict U (ι₁ p)) (hθ.orientation₁ p)
      ((U.isLocalDiffeomorph_val _).mdifferentiableAt hn) ((hι₁ p).mdifferentiableAt hn)
  -- the sphere less the centres and the pole, over both sides
  let V := puncturedAt (𝓡 3) (a₁ 0) ⊓ puncturedAt (𝓡 3) (b₁ 0)
  let W := V ⊓ puncturedAt (𝓡 3) (poleDisc 4 0)
  have hinj₂ := hθ.injective₂
  have hmem₂ : ∀ s : W, θ₂ ⟨s, s.2.2⟩ ∈ U := fun s =>
    ⟨fun e => s.2.1.1 (congrArg Subtype.val
        (hinj₂ ((mem_singleton_iff.1 e).trans (hva 0 h0 (hpole _)).symm))),
      fun e => s.2.1.2 (congrArg Subtype.val
        (hinj₂ ((mem_singleton_iff.1 e).trans (hvb 0 h0 (hpole _)).symm)))⟩
  let Φ : W → N.carrier := fun s => ψ ⟨θ₂ ⟨s, s.2.2⟩, hmem₂ s⟩
  have hpd : ∀ v, poleDisc 4 v ∉ a₁ '' closedBall 0 1 ∪ b₁ '' closedBall 0 1 := by
    rintro v (⟨w, -, e⟩ | ⟨w, -, e⟩)
    · exact poleDisc_ne_toSphereThree (show (0 : ℝ) < 4 by norm_num)
        ((norm_smallBall_le one_pos (show |(1 : ℝ)| ≤ 1 by simp) w).trans_eq (by norm_num)) v
        e.symm
    · exact poleDisc_ne_toSphereThree (show (0 : ℝ) < 4 by norm_num)
        ((norm_smallBall_le one_pos (show |(-1 : ℝ)| ≤ 1 by simp)
          (PuncturedSum.reflect 2 w)).trans_eq (by norm_num)) v e.symm
  have hpV : ∀ v, poleDisc 4 v ∈ V := fun v =>
    ⟨fun e => hpd v (.inl ⟨0, h0, e.symm⟩), fun e => hpd v (.inr ⟨0, h0, e.symm⟩)⟩
  set j : E → circleTimesSphereManifold.carrier := fun v => Ψ ⟨poleDisc 4 v, hpV v⟩
  have hρne : ∀ s : W, Ψ ⟨s, s.2.1⟩ ∈ puncturedAt (𝓡 3) (j 0) := fun s e =>
    s.2.2 (congrArg Subtype.val (hΨ.eq_of_notMem (hpd 0) (mem_singleton_iff.1 e).symm).symm)
  let ρ : W → puncturedAt (𝓡 3) (j 0) := fun s => ⟨Ψ ⟨s, s.2.1⟩, hρne s⟩
  have hρs : Surjective ρ := fun q => by
    obtain ⟨s, hs⟩ := hΨ.surjective q.1
    refine ⟨⟨s, s.2, fun e => q.2 ?_⟩, Subtype.ext hs⟩
    show (q : circleTimesSphereManifold.carrier) = j 0
    rw [← hs]
    exact congrArg Ψ (Subtype.ext (mem_singleton_iff.1 e))
  have hiff : ∀ s t, Φ s = Φ t ↔ ρ s = ρ t := fun s t => by
    rw [Subtype.ext_iff]
    refine (h.eq_iff _ _).trans (Iff.trans (or_congr ?_ ?_) (hΨ.eq_iff _ _).symm)
    · exact ⟨fun e => Subtype.ext (show (s : SphereThree) = t from
          congrArg (fun w : puncturedAt (𝓡 3) (poleDisc 4 0) => (w : SphereThree))
            (hinj₂ (congrArg (fun w : U => (w : P.carrier)) e))),
        fun e => Subtype.ext (congrArg θ₂ (Subtype.ext
          (show (s : SphereThree) = t from congrArg (fun w : V => (w : SphereThree)) e)))⟩
    · refine exists_congr fun u => and_congr_right fun hu => exists_congr fun r =>
        and_congr_right fun hr => ?_
      have h1 : r • u ∈ closedBall (0 : E) 1 := mem_closedBall_zero_iff.2
        ((norm_smul_of_mem_sphere hu hr.1.le).trans_le hr.2.le)
      have h2 : (1 - r) • u ∈ closedBall (0 : E) 1 := mem_closedBall_zero_iff.2
        ((norm_smul_of_mem_sphere hu (sub_nonneg.2 hr.2.le)).trans_le (by linarith [hr.1]))
      have hA : ∀ w : W, θ₂ ⟨w, w.2.2⟩ = a (r • u) ↔ (w : SphereThree) = a₁ (r • u) := fun w => by
        rw [← hva _ h1 (hpole _)]
        exact ⟨fun e => congrArg Subtype.val (hinj₂ e), fun e => congrArg θ₂ (Subtype.ext e)⟩
      have hB : ∀ w : W, θ₂ ⟨w, w.2.2⟩ = b ((1 - r) • u) ↔
          (w : SphereThree) = b₁ ((1 - r) • u) := fun w => by
        rw [← hvb _ h2 (hpole _)]
        exact ⟨fun e => congrArg Subtype.val (hinj₂ e), fun e => congrArg θ₂ (Subtype.ext e)⟩
      exact or_congr (and_congr (hA s) (hB t)) (and_congr (hA t) (hB s))
  let iV : W → V := fun s => ⟨s, s.2.1⟩
  let iθ : W → puncturedAt (𝓡 3) (poleDisc 4 0) := fun s => ⟨s, s.2.2⟩
  have hiV : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ iV := fun s =>
    (V.isLocalDiffeomorph_val (iV s)).of_comp
      (continuous_subtype_val.subtype_mk _).continuousAt (W.isLocalDiffeomorph_val s)
  have hiθ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ iθ := fun s =>
    ((puncturedAt (𝓡 3) (poleDisc 4 0)).isLocalDiffeomorph_val (iθ s)).of_comp
      (continuous_subtype_val.subtype_mk _).continuousAt (W.isLocalDiffeomorph_val s)
  set oS := ManifoldOrientation.sphere 3
  have hiVo : IsOrientationPreserving (oS.restrict W) (oS.restrict V) iV := fun s =>
    PreservesOrientationAt.of_comp_left (g := (Subtype.val : V → SphereThree))
      (oS.isOrientationPreserving_restrict V (iV s)) (oS.isOrientationPreserving_restrict W s)
      ((V.isLocalDiffeomorph_val _).mdifferentiableAt hn) ((hiV s).mdifferentiableAt hn)
  have hiθo : IsOrientationPreserving (oS.restrict W)
      (oS.restrict (puncturedAt (𝓡 3) (poleDisc 4 0))) iθ := fun s =>
    PreservesOrientationAt.of_comp_left
      (g := (Subtype.val : puncturedAt (𝓡 3) (poleDisc 4 0) → SphereThree))
      (oS.isOrientationPreserving_restrict _ (iθ s)) (oS.isOrientationPreserving_restrict W s)
      (((puncturedAt (𝓡 3) (poleDisc 4 0)).isLocalDiffeomorph_val _).mdifferentiableAt hn)
      ((hiθ s).mdifferentiableAt hn)
  let ι₂ : W → U := fun s => ⟨θ₂ (iθ s), hmem₂ s⟩
  have hι₂ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι₂ := fun s =>
    (U.isLocalDiffeomorph_val (ι₂ s)).of_comp
      ((hθ.isLocalDiffeomorph₂.contMDiff.continuous.comp
        hiθ.contMDiff.continuous).subtype_mk _).continuousAt
      ((hiθ s).comp (g := θ₂) (hg := hθ.isLocalDiffeomorph₂ _))
  have hι₂o : IsOrientationPreserving (oS.restrict W) (P.orientation.restrict U) ι₂ := fun s =>
    PreservesOrientationAt.of_comp_left (g := (Subtype.val : U → P.carrier))
      (P.orientation.isOrientationPreserving_restrict U (ι₂ s))
      (PreservesOrientationAt.comp (g := θ₂) (f := iθ) (hθ.orientation₂ _) (hiθo s)
        ((hθ.isLocalDiffeomorph₂ _).mdifferentiableAt hn) ((hiθ s).mdifferentiableAt hn))
      ((U.isLocalDiffeomorph_val _).mdifferentiableAt hn) ((hι₂ s).mdifferentiableAt hn)
  have hΦd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ := fun s =>
    (hι₂ s).comp (g := ψ) (hg := h.isLocalDiffeomorph _)
  have hΦo : IsOrientationPreserving (oS.restrict W) N.orientation Φ := fun s =>
    PreservesOrientationAt.comp (g := ψ) (f := ι₂) (h.orientation _) (hι₂o s)
      ((h.isLocalDiffeomorph _).mdifferentiableAt hn)
      ((hι₂ s).mdifferentiableAt hn)
  set oQ := circleTimesSphereManifold.orientation
  let Q₀ := puncturedAt (𝓡 3) (j 0)
  have hρd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ρ := fun s =>
    (Q₀.isLocalDiffeomorph_val (ρ s)).of_comp
      ((hΨ.isLocalDiffeomorph.contMDiff.continuous.comp
        hiV.contMDiff.continuous).subtype_mk _).continuousAt
      ((hiV s).comp (g := Ψ) (hg := hΨ.isLocalDiffeomorph _))
  have hρo : IsOrientationPreserving (oS.restrict W) (oQ.restrict Q₀) ρ := fun s =>
    PreservesOrientationAt.of_comp_left (g := (Subtype.val : Q₀ → _)) (o'' := oQ)
      (oQ.isOrientationPreserving_restrict Q₀ (ρ s))
      (PreservesOrientationAt.comp (g := Ψ) (f := iV) (hΨ.orientation _) (hiVo s)
        ((hΨ.isLocalDiffeomorph _).mdifferentiableAt hn) ((hiV s).mdifferentiableAt hn))
      ((Q₀.isLocalDiffeomorph_val _).mdifferentiableAt hn) ((hρd s).mdifferentiableAt hn)
  set φ₂ : Q₀ → N.carrier := fun q => Φ (surjInv hρs q)
  have hφρ : φ₂ ∘ ρ = Φ := funext fun s => (hiff _ _).2 (surjInv_eq hρs _)
  have hφd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ₂ := fun q => by
    obtain ⟨s, rfl⟩ := hρs q
    exact (hρd s).of_comp_right (hφρ.symm ▸ hΦd s)
  -- the disc of the product
  let pV : E → V := fun v => ⟨poleDisc 4 v, hpV v⟩
  have hp := isOrientedDisc_poleDisc (show (0 : ℝ) < 4 by norm_num)
  have hpVd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ pV := fun v =>
    (V.isLocalDiffeomorph_val (pV v)).of_comp
      (hp.isOpenEmbedding.continuous.subtype_mk _).continuousAt (hp.isLocalDiffeomorph v)
  have hj : IsOrientedDisc (-oQ) j := .of_injective
    (fun v w e => hp.isOpenEmbedding.injective
      (congrArg Subtype.val (hΨ.eq_of_notMem (hpd v) e)))
    (fun v => (hpVd v).comp (g := Ψ) (hg := hΨ.isLocalDiffeomorph _)) fun v => by
    refine PreservesOrientationAt.comp (o' := -oS.restrict V) (g := Ψ) (f := pV)
      (preservesOrientationAt_neg_neg_iff.2 (hΨ.orientation _)) ?_
      ((hΨ.isLocalDiffeomorph _).mdifferentiableAt hn) ((hpVd v).mdifferentiableAt hn)
    exact PreservesOrientationAt.of_comp_left (g := (Subtype.val : V → SphereThree))
      (preservesOrientationAt_neg_neg_iff.2 (oS.isOrientationPreserving_restrict V (pV v)))
      (hp.preservesOrientationAt v) ((V.isLocalDiffeomorph_val _).mdifferentiableAt hn)
      ((hpVd v).mdifferentiableAt hn)
  refine ⟨i, j, ψ ∘ ι₁, φ₂, ⟨hi, hj, fun p => (hι₁ p).comp (g := ψ) (hg := h.isLocalDiffeomorph _),
    hφd, fun p q e => hθ.injective₁ (congrArg Subtype.val (h.eq_of_notMem (hout p) e)),
    fun q q' e => ?_, fun p => PreservesOrientationAt.comp (g := ψ) (f := ι₁) (h.orientation _)
      (hι₁o p)
      ((h.isLocalDiffeomorph _).mdifferentiableAt hn) ((hι₁ p).mdifferentiableAt hn),
    fun q => ?_, ?_, fun p q => ?_⟩, fun sP sN hs => ?_⟩
  · rw [← surjInv_eq hρs q, ← surjInv_eq hρs q']
    exact (hiff _ _).1 e
  · obtain ⟨s, rfl⟩ := hρs q
    exact PreservesOrientationAt.of_comp_right (g := φ₂) (hρo s) (hφρ.symm ▸ hΦo s)
      ((hφd _).mdifferentiableAt hn) ((hρd s).mdifferentiableAt hn)
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨x, rfl⟩ := h.surjective z
    rcases hθ.exists_eq x with ⟨p, hp⟩ | ⟨s, hs⟩
    · exact .inl ⟨p, congrArg ψ (Subtype.ext hp)⟩
    · have hsV : (s : SphereThree) ∈ V := by
        refine ⟨fun e => x.2.1 ?_, fun e => x.2.2 ?_⟩
        · rw [← hs, show s = ⟨a₁ 0, hpole _⟩ from Subtype.ext e]
          exact hva 0 h0 _
        · rw [← hs, show s = ⟨b₁ 0, hpole _⟩ from Subtype.ext e]
          exact hvb 0 h0 _
      exact .inr ⟨ρ ⟨s, hsV, s.2⟩, (congrFun hφρ _).trans (congrArg ψ (Subtype.ext hs))⟩
  · obtain ⟨s, rfl⟩ := hρs q
    rw [show φ₂ (ρ s) = Φ s from congrFun hφρ s]
    constructor
    · intro e
      obtain ⟨u, hu, t, ht, e₁, e₂⟩ :=
        (hθ.eq_iff p (iθ s)).1 (congrArg Subtype.val (h.eq_of_notMem (hout p) e))
      exact ⟨u, hu, t, ht, e₁, congrArg Ψ (Subtype.ext e₂)⟩
    · rintro ⟨u, hu, t, ht, e₁, e₂⟩
      refine congrArg ψ (Subtype.ext ((hθ.eq_iff p (iθ s)).2 ⟨u, hu, t, ht, e₁, ?_⟩))
      exact congrArg Subtype.val (hΨ.eq_of_notMem (hpd _) e₂.symm).symm
  · -- the frames off the disc
    intro e γ δ hK hγ hδ
    refine hs (fun z k => tangentMap (𝓡 3) (𝓡 3) ι₁ (e z k)) γ δ (fun z k => hout _)
      (fun z k => ?_) fun z k => ?_
    · rw [hγ z k, ← tangentMap_comp_at (e z k)
        ((U.isLocalDiffeomorph_val _).mdifferentiableAt hn)
        ((hι₁ _).mdifferentiableAt hn)]
      have hev : (Subtype.val : U → P.carrier) ∘ ι₁ =ᶠ[𝓝 (e z k).proj] Subtype.val :=
        eventually_of_mem ((((isCompact_closedBall (0 : E) 1).image
          hi.isOpenEmbedding.continuous).isClosed.isOpen_compl.preimage
            continuous_subtype_val).mem_nhds (hK z k)) fun p hp => hθid p hp
      refine Bundle.TotalSpace.ext hev.self_of_nhds.symm ?_
      simp only [tangentMap, hev.mfderiv_eq]
      exact HEq.rfl
    · rw [hδ z k, ← tangentMap_comp_at (e z k) ((h.isLocalDiffeomorph _).mdifferentiableAt hn)
        ((hι₁ _).mdifferentiableAt hn)]

end Canon

end
