/-
Surgery of the cylinder on a homology sphere on good tubes, cut along a three-sphere.
-/
import Canon.Bridge.Proofs.SimplyConnectedFour.CylinderTubes
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.CircleSurgery
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.CylinderLevel
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.LevelFunction

/-!
# Homology spheres through a three-sphere

The cylinder on an integral homology sphere, surgered on some circles in its middle, is the
composite of two connected bordisms through the three-sphere, and the tubes of the circles have
value one for every class of an ambient open set which is one on the turns.

## Main results

* `SimplyConnectedFour.exists_cylinderCut`: the two bordisms.
-/

open Set Function Filter Topology Canon
open BordismB (cylinder cylinderDiffeomorph glue glueInl glueInr)
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {N : BordismB.ClosedOrientedManifold 3}

/-- A side of the middle is connected: it is the closure of the image of a half of the cylinder. -/
private theorem isConnected_side [ConnectedSpace N.carrier] {P : BordismB N N} {n : ℕ}
    {U : Fin n → CircleModel → (cylinder N).carrier} {G : Fin n → SphereModel → P.carrier}
    {K : (cylinder N).carrier → P.carrier} (h : IsSurgerySystem (cylinder N) P U G K)
    (hcore : ∀ x ∈ circleCores U, cylinderHeight N x = 0) {f : P.carrier → ℝ} (hfc : Continuous f)
    (hf : ∀ x ∉ circleCores U, ∃ c : ℝ, 0 < c ∧ f (K x) = c * cylinderHeight N x) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hzero : {y | f y = 0} ⊆ closure {y | ε * f y < 0}) :
    IsConnected {y | ε * f y ≤ 0} := by
  set C : Set (cylinder N).carrier := {x | ε * cylinderHeight N x < 0}
  have hoff : ∀ x ∈ C, x ∉ circleCores U := fun x hx hc => by
    simp [C, hcore x hc] at hx
  have hC : IsConnected C := by
    have hI : IsConnected {t : ℝ | |t| ≤ 1 / 2 ∧ ε * t < 0} := by
      rcases hε with rfl | rfl
      · rw [show {t : ℝ | |t| ≤ 1 / 2 ∧ (1 : ℝ) * t < 0} = Ico (-(1 / 2)) 0 by
          ext t
          simp only [mem_ofPred_eq, mem_Ico, abs_le, one_mul]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by linarith [h.2]⟩, h.2⟩⟩]
        exact isConnected_Ico (by norm_num)
      · rw [show {t : ℝ | |t| ≤ 1 / 2 ∧ (-1 : ℝ) * t < 0} = Ioc 0 (1 / 2) by
          ext t
          simp only [mem_ofPred_eq, mem_Ioc, abs_le]
          exact ⟨fun h => ⟨by linarith [h.2], h.1.2⟩,
            fun h => ⟨⟨by linarith [h.1], h.2⟩, by linarith [h.1]⟩⟩]
        exact isConnected_Ioc (by norm_num)
    have hcont : Continuous (cylinderPoint N) :=
      (cylinderDiffeomorph N).symm.continuous.comp
        ((continuous_projIcc.comp (continuous_const.add continuous_fst)).prodMk continuous_snd)
    have := (hI.prod isConnected_univ).image (cylinderPoint N) hcont.continuousOn
    refine (?_ : C = _) ▸ this
    refine subset_antisymm (fun x hx => ⟨(_, _), ⟨⟨abs_cylinderHeight_le x, hx⟩, trivial⟩,
      cylinderPoint_height x⟩) ?_
    rintro _ ⟨p, ⟨⟨hp, hp'⟩, -⟩, rfl⟩
    show ε * cylinderHeight N (cylinderPoint N p) < 0
    rwa [(cylinderHeight_point hp).1]
  have hKc : ContinuousOn K C := fun x hx =>
    (h.isLocalDiffeomorphAt x (hoff x hx)).contMDiffAt.continuousAt.continuousWithinAt
  have hKC : IsConnected (K '' C) := hC.image K hKc
  have hlt : {y | ε * f y < 0} ⊆ closure (K '' C) := by
    have key : ∀ y ∉ sphereCores G, ε * f y < 0 → y ∈ K '' C := fun y hy hyf => by
      obtain ⟨x, hx, rfl⟩ := h.image_eq.symm.subset hy
      obtain ⟨c, hc, hfx⟩ := hf x hx
      refine ⟨x, ?_, rfl⟩
      rw [hfx, mul_left_comm] at hyf
      exact neg_of_mul_neg_right hyf hc.le
    intro y hyf
    by_cases hy : y ∈ sphereCores G
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hy
      have hc : ContinuousAt (fun t : ℝ => G j (s, t • EuclideanSpace.single 0 1)) 0 :=
        ((h.sphereTube j).isOpenEmbedding.continuous.comp (by fun_prop)).continuousAt
      have hG0 : G j (s, (0 : ℝ) • EuclideanSpace.single 0 1) = G j (s, 0) := by rw [zero_smul]
      refine mem_closure_of_tendsto
        (f := fun t : ℝ => G j (s, t • EuclideanSpace.single 0 1)) (b := 𝓝[≠] 0)
        (hG0 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds) ?_
      have hcont : ContinuousAt (fun t : ℝ => ε * f (G j (s, t • EuclideanSpace.single 0 1))) 0 :=
        continuousAt_const.mul (hfc.continuousAt.comp hc)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hcont.tendsto.eventually_lt_const
        (show ε * f (G j (s, (0 : ℝ) • EuclideanSpace.single 0 1)) < 0 by
          rw [hG0]; exact hyf))] with t ht htf
      refine key _ (fun hm => ht ?_) htf
      obtain ⟨i, s', hs⟩ := mem_iUnion.1 hm
      by_cases hij : i = j
      · subst hij
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
          (Prod.mk.inj ((h.sphereTube i).injective hs)).2
        simpa using this.symm
      · exact absurd ⟨_, hs.symm⟩
          (disjoint_left.1 (h.disjoint_spheres hij) (mem_range_self (s', (0 : EuclideanSpace ℝ (Fin 2)))))
    · exact subset_closure (key y hy hyf)
  have heq : {y | ε * f y ≤ 0} = closure (K '' C) := by
    refine subset_antisymm (fun y hy => ?_) ?_
    · rcases (show ε * f y ≤ 0 from hy).lt_or_eq with h0 | h0
      · exact hlt h0
      · refine closure_minimal hlt isClosed_closure (hzero ?_)
        rcases hε with rfl | rfl <;> simpa using h0
    · refine closure_minimal ?_ (isClosed_le (continuous_const.mul hfc) continuous_const)
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, hc, hfx⟩ := hf x (hoff x hx)
      show ε * f (K x) ≤ 0
      rw [hfx, mul_left_comm]
      exact (mul_neg_of_pos_of_neg hc hx).le
  rw [heq]
  exact hKC.closure

/-- A compact space with a continuous injection onto a connected set is connected. -/
private theorem connectedSpace_of_range {α β : Type*} [TopologicalSpace α] [CompactSpace α]
    [TopologicalSpace β] [T2Space β] {j : α → β} (hj : Continuous j) (hji : Injective j)
    (hr : IsConnected (range j)) : ConnectedSpace α := by
  have : Nonempty α := range_nonempty_iff_nonempty.1 hr.nonempty
  have hp : IsPreconnected (univ : Set α) :=
    (hj.isClosedEmbedding hji).isInducing.isPreconnected_image.1 (by
      rw [image_univ]; exact hr.isPreconnected)
  exact { toPreconnectedSpace := ⟨hp⟩, toNonempty := this }

/-- **A homology sphere through the three-sphere.**  Surgery on some circle tubes makes the
cylinder on a homology sphere a composite of two connected bordisms through the three-sphere, and
every class of an open set holding the interior which is one on the turns is one on the tubes. -/
theorem exists_cylinderCut [ConnectedSpace N.carrier]
    (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier) :
    ∃ (k : ℕ) (P : BordismB N N)
      (P₁ : BordismB N (BordismB.ClosedOrientedManifold.sphere 3))
      (P₂ : BordismB (BordismB.ClosedOrientedManifold.sphere 3) N)
      (U : Fin k → CircleModel → (cylinder N).carrier)
      (G : Fin k → SphereModel → P.carrier) (K : (cylinder N).carrier → P.carrier),
      IsSurgerySystem (cylinder N) P U G K ∧ (glue P₁ P₂).Equiv P ∧
      ConnectedSpace P₁.carrier ∧ ConnectedSpace P₂.carrier ∧
      ∀ {Z : ClosedFour} {O : Set Z.carrier} (g : (cylinder N).carrier → Z.carrier),
        IsOpen O →
        (∀ x, (𝓡∂ 4).IsInteriorPoint x → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g x ∧
          (cylinder N).orientation.PreservesAt Z.orientation g x ∧ g x ∈ O) →
        InjOn g {x | (𝓡∂ 4).IsInteriorPoint x} →
        ∀ (u : singularHomology 1 ↥(framesOn Z.orientation O) →+ ZMod 2),
        HandleCalculus.Wall.IsTurnOdd u →
        ∀ (j : Fin k) (hT : IsCircleTube Z (g ∘ U j)) (hTO : ∀ θ, g (U j (0, θ)) ∈ O),
          u (closedCurveClass (hT.frameLoop (B := O) hTO)) = 1 := by
  obtain ⟨L, τ, ψ, σ, ρ, η, U, hρ, hρ2, hη, gl, hUt, hUd, hUf, hval⟩ := exists_cylinderTubes hN
  obtain ⟨P, G, K, h⟩ := exists_isSurgerySystem hUt hUd
  obtain ⟨f, hfs, hf, hend, hfG, hreg⟩ := exists_levelFunction hρ hρ2 hη hUf h
  have hη0 : ∀ j, η j * ρ ≠ 0 := fun j =>
    mul_ne_zero (by rcases hη j with h | h <;> simp [h]) hρ.ne'
  obtain ⟨J, hJ, hJi, hJd, hJr⟩ := exists_middleSphere gl hρ hUf h hf hη0 hfG
  obtain ⟨P₁, P₂, j₁, j₂, hgl, hj₁, hj₂, hr₁, hr₂, hz₁, hz₂⟩ :=
    exists_split hfs hend hreg hJ hJi hJd hJr
  have hcore : ∀ x ∈ circleCores U, cylinderHeight N x = 0 := fun x hx => by
    obtain ⟨j, θ, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq θ
    show cylinderHeight N (U j (0, _)) = 0
    rw [hUf, squash_zero, (cylinderHeight_point (by simp)).1]
    simp
  refine ⟨L.numComponents, P, P₁, P₂, U, G, K, h, (BordismB.isGluing_glue P₁ P₂).equiv hgl, ?_, ?_,
    fun g _ hg hgi u hu j hT hTO => hval g hg hgi u hu j hT hTO⟩
  · refine connectedSpace_of_range hj₁ hgl.injective_left ?_
    have hc := isConnected_side h hcore hfs.continuous hf (Or.inl rfl)
      (by simpa only [one_mul] using hz₁)
    simpa only [one_mul, hr₁] using hc
  · refine connectedSpace_of_range hj₂ hgl.injective_right ?_
    have hc := isConnected_side h hcore hfs.continuous hf (Or.inr rfl)
      (by simpa only [neg_one_mul, neg_lt_zero] using hz₂)
    simpa only [neg_one_mul, neg_nonpos, hr₂] using hc

end SimplyConnectedFour
