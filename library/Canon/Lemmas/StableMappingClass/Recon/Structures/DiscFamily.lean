/-
Diffeomorphisms carrying one family of parametrised discs to another.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.StableMappingClass.Recon.Structures.GermFamily
import Mathlib.Topology.Separation.Hausdorff

/-!
# Families of discs round fixed points

Over a compact convex set of parameters let smooth families of parametrised neighbourhoods of
finitely many points of a manifold be given.  A smooth family of diffeomorphisms carries those of
one parameter, on small balls, to those of every parameter: so over a simplex a family of curves
with coordinates at the marks is trivial relative to small discs.

## Main results

* `StableMappingClass.Recon.exists_diffeomorph_family_eqOn_balls`: the diffeomorphisms.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {N : ℕ} {E E₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E₂ X] [IsManifold 𝓘(ℝ, E₂) ∞ X]

omit [T2Space X] in
/-- Near a point where its differential is bijective a smooth map parametrises a ball injectively
and locally diffeomorphically, into a given neighbourhood of the image. -/
theorem exists_ball_parametrisation {q : E → X} {S : Set E} (hS : IsOpen S)
    (hq : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E₂) ∞ q S) (h0 : (0 : E) ∈ S)
    (hd : Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₂) q 0)) {O : Set X} (hO : IsOpen O)
    (hqO : q 0 ∈ O) :
    ∃ ρ > (0 : ℝ), ball 0 ρ ⊆ S ∧ InjOn q (ball 0 ρ) ∧ MapsTo q (ball 0 ρ) O ∧
      ∀ z ∈ ball (0 : E) ρ, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E₂) ∞ q z := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace E₂ := FiniteDimensional.complete ℝ E₂
  obtain ⟨Φ, h0Φ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hS.mem_nhds h0) fun z hz => hq.contMDiffAt (hS.mem_nhds hz)) hd
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 (Φ.open_source.inter
    (hq.continuousOn.isOpen_inter_preimage hS hO)) 0 ⟨h0Φ, h0, hqO⟩
  exact ⟨ρ, hρ, fun z hz => (hsub hz).2.1,
    fun z hz w hw h => Φ.injOn (hsub hz).1 (hsub hw).1 (by
      rwa [← hΦ (hsub hz).1, ← hΦ (hsub hw).1]),
    fun z hz => (hsub hz).2.2, fun z hz => ⟨Φ, (hsub hz).1, hΦ⟩⟩

/-- The family carrying the discs at one point: supported in a given neighbourhood of it. -/
theorem exists_implanted_family {ψ : (Fin N → ℝ) × E → X} {W₀ : Set ((Fin N → ℝ) × E)}
    (hW₀ : IsOpen W₀) (hψ : ContMDiffOn 𝓘(ℝ, (Fin N → ℝ) × E) 𝓘(ℝ, E₂) ∞ ψ W₀)
    {K : Set (Fin N → ℝ)} (hK : IsCompact K) (hKc : Convex ℝ K)
    (h0W : ∀ p ∈ K, (p, (0 : E)) ∈ W₀) {m : X} (hm : ∀ p ∈ K, ψ (p, 0) = m)
    (hd : ∀ p ∈ K, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₂) (fun z => ψ (p, z)) 0))
    {p₀ : Fin N → ℝ} (hp₀ : p₀ ∈ K) {O : Set X} (hO : IsOpen O) (hmO : m ∈ O) :
    ∃ (φ φ' : (Fin N → ℝ) × X → X) (δ : ℝ), 0 < δ ∧
      ContMDiff (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) ∞ φ ∧
      ContMDiff (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) ∞ φ' ∧
      (∀ p x, φ' (p, φ (p, x)) = x ∧ φ (p, φ' (p, x)) = x) ∧
      (∀ p, ∀ x ∉ O, φ (p, x) = x) ∧
      ∀ p ∈ K, ∀ z, ‖z‖ < δ → ψ (p₀, z) ∈ O ∧ ψ (p, z) ∈ O ∧ φ (p, ψ (p₀, z)) = ψ (p, z) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hS : IsOpen ((fun z : E => (p₀, z)) ⁻¹' W₀) :=
    hW₀.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨ρ, hρ, hρS, hinj, hmaps, hloc⟩ := exists_ball_parametrisation
    (q := fun z => ψ (p₀, z)) hS
    (hψ.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun z hz => hz)
    (h0W p₀ hp₀) (hd p₀ hp₀) hO (by rwa [hm p₀ hp₀])
  obtain ⟨q, hq⟩ : ∃ q : E → X, q = fun z => ψ (p₀, z) := ⟨_, rfl⟩
  rw [← hq] at hinj hmaps hloc
  have hqm : q 0 = m := by rw [hq]; exact hm p₀ hp₀
  have himg : IsOpen (q '' ball 0 ρ) :=
    Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball hloc
  -- the discs read in the parametrisation at `p₀`
  let W : Set ((Fin N → ℝ) × E) := (W₀ ∩ ψ ⁻¹' (q '' ball 0 ρ)) ∩ univ ×ˢ ball (0 : E) ρ
  have hW : IsOpen W := (hψ.continuousOn.isOpen_inter_preimage hW₀ himg).inter
    (isOpen_univ.prod isOpen_ball)
  let F : (Fin N → ℝ) × E → E := fun r => invFunOn q (ball 0 ρ) (ψ r)
  have hF : ∀ r ∈ W, ContDiffAt ℝ ∞ F r := fun r hr => by
    obtain ⟨z, hz, hzr⟩ := hr.1.2
    have h1 : ContMDiffAt 𝓘(ℝ, E₂) 𝓘(ℝ, E) ∞ (invFunOn q (ball 0 ρ)) (ψ r) :=
      hzr ▸ (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_ball hinj hz (hloc z hz)).contMDiffAt
    exact contMDiffAt_iff_contDiffAt.1 (h1.comp r (hψ.contMDiffAt (hW₀.mem_nhds hr.1.1)))
  have h0 : ∀ p ∈ K, (p, (0 : E)) ∈ W := fun p hp => ⟨⟨h0W p hp, by
    rw [mem_preimage, hm p hp, ← hqm]
    exact mem_image_of_mem q (mem_ball_self hρ)⟩, trivial, mem_ball_self hρ⟩
  have hqF : ∀ r ∈ W, q (F r) = ψ r := fun r hr => invFunOn_eq hr.1.2
  have hFd : ∀ p ∈ K, Injective (fderiv ℝ (fun z => F (p, z)) 0) := fun p hp => by
    have hFp : DifferentiableAt ℝ (fun z => F (p, z)) 0 :=
      ((hF _ (h0 p hp)).comp (f := fun z : E => (p, z)) 0
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hev : (fun z => ψ (p, z)) =ᶠ[𝓝 0] q ∘ fun z => F (p, z) :=
      eventually_of_mem ((hW.preimage (continuous_const.prodMk continuous_id)).mem_nhds (h0 p hp))
        fun z hz => (hqF _ hz).symm
    have hFb : F (p, 0) ∈ ball (0 : E) ρ := invFunOn_mem (h0 p hp).1.2
    have hc := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E₂)) (g := q)
      (f := fun z => F (p, z)) (0 : E) ((hloc _ hFb).mdifferentiableAt (by simp))
      hFp.mdifferentiableAt
    rw [← hev.mfderiv_eq, mfderiv_eq_fderiv] at hc
    intro v w h
    refine (hd p hp).1 ?_
    rw [hc]
    exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₂) q (F (p, 0))) h
  obtain ⟨Θ, Θ', δ, hδ, hΘ, hΘ', hinv, ⟨r, hr, hfix⟩, heq⟩ := exists_family_eqOn_ball_of_germs
    hW (fun x hx => (hF x hx).contDiffWithinAt) hK hKc h0 (fun p hp => by
      change invFunOn q (ball 0 ρ) (ψ (p, 0)) = 0
      rw [hm p hp, ← hqm, hinj.leftInvOn_invFunOn (mem_ball_self hρ)]) hFd hp₀
    (fun z hz => by
      change invFunOn q (ball 0 ρ) (ψ (p₀, z)) = z
      rw [← congrFun hq z, hinj.leftInvOn_invFunOn hz.2.2]) hρ
  have hfix' : ∀ p z, r < ‖z‖ → Θ' (p, z) = z := fun p z hz => by
    conv_lhs => rw [← hfix p z hz]
    exact (hinv p z).1
  have hball : ∀ (G : (Fin N → ℝ) × E → E), (∀ p z, r < ‖z‖ → G (p, z) = z) →
      (∀ p, Injective fun z => G (p, z)) → ∀ p, ∀ z ∈ ball (0 : E) ρ, G (p, z) ∈ ball (0 : E) ρ :=
    fun G hG hGi p z hz => by
      by_contra hn
      have h : r < ‖G (p, z)‖ :=
        hr.trans_le (le_of_not_gt fun h' => hn (mem_ball_zero_iff.2 h'))
      exact hn ((hGi p (hG p _ h) : G (p, z) = z).symm ▸ hz)
  have hΘb := hball Θ hfix fun p => LeftInverse.injective (g := fun z => Θ' (p, z))
    fun z => (hinv p z).1
  have hΘb' := hball Θ' hfix' fun p => LeftInverse.injective (g := fun z => Θ (p, z))
    fun z => (hinv p z).2
  have hC : closedBall (0 : E) r ⊆ ball 0 ρ := closedBall_subset_ball hr
  have hid : ∀ (G : (Fin N → ℝ) × E → E), (∀ p z, r < ‖z‖ → G (p, z) = z) →
      ∀ p, ∀ z ∉ closedBall (0 : E) r, G (p, z) = z := fun G hG p z hz =>
    hG p z (lt_of_not_ge fun h => hz (mem_closedBall_zero_iff.2 h))
  have := FiniteDimensional.proper ℝ E
  refine ⟨fun a => Manifold.implantOn q (ball 0 ρ) (fun z => Θ (a.1, z)) a.2,
    fun a => Manifold.implantOn q (ball 0 ρ) (fun z => Θ' (a.1, z)) a.2, min δ ρ, lt_min hδ hρ,
    Manifold.contMDiff_implantOn isOpen_ball hloc hinj (isCompact_closedBall 0 r) hC hΘ
      (hid Θ hfix) hΘb,
    Manifold.contMDiff_implantOn isOpen_ball hloc hinj (isCompact_closedBall 0 r) hC hΘ'
      (hid Θ' hfix') hΘb',
    fun p x => ?_, fun p x hx => ?_, fun p hp z hz => ?_⟩
  · by_cases hx : x ∈ q '' ball 0 ρ
    · obtain ⟨z, hz, rfl⟩ := hx
      simp only
      rw [Manifold.implantOn_apply hinj _ hz, Manifold.implantOn_apply hinj _ (hΘb p z hz),
        Manifold.implantOn_apply hinj _ hz, Manifold.implantOn_apply hinj _ (hΘb' p z hz),
        (hinv p z).1, (hinv p z).2]
      exact ⟨rfl, rfl⟩
    · simp only [Manifold.implantOn_of_notMem _ hx]
      exact ⟨trivial, trivial⟩
  · exact Manifold.implantOn_of_notMem _ fun ⟨z, hz, (hzx : q z = x)⟩ => hx (hzx ▸ hmaps hz)
  · have hzρ : z ∈ ball (0 : E) ρ := mem_ball_zero_iff.2 (hz.trans_le (min_le_right _ _))
    obtain ⟨hzW, hzeq⟩ := heq p hp z (hz.trans_le (min_le_left _ _))
    rw [← congrFun hq z]
    refine ⟨hmaps hzρ, ?_, ?_⟩
    · rw [← hqF _ hzW, ← hzeq]
      exact hmaps (hΘb p z hzρ)
    · change Manifold.implantOn q (ball 0 ρ) (fun z => Θ (p, z)) (q z) = _
      rw [Manifold.implantOn_apply hinj _ hzρ, hzeq, hqF _ hzW]

/-- **A family of diffeomorphisms carrying small discs round finitely many points.** -/
theorem exists_diffeomorph_family_eqOn_balls {ι : Type*} [Finite ι]
    {ψ : ι → (Fin N → ℝ) × E → X} {W₀ : ι → Set ((Fin N → ℝ) × E)} (hW₀ : ∀ j, IsOpen (W₀ j))
    (hψ : ∀ j, ContMDiffOn 𝓘(ℝ, (Fin N → ℝ) × E) 𝓘(ℝ, E₂) ∞ (ψ j) (W₀ j))
    {K : Set (Fin N → ℝ)} (hK : IsCompact K) (hKc : Convex ℝ K)
    (h0W : ∀ j, ∀ p ∈ K, (p, (0 : E)) ∈ W₀ j) {m : ι → X} (hmi : Injective m)
    (hm : ∀ j, ∀ p ∈ K, ψ j (p, 0) = m j)
    (hd : ∀ j, ∀ p ∈ K, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₂) (fun z => ψ j (p, z)) 0))
    {p₀ : Fin N → ℝ} (hp₀ : p₀ ∈ K) :
    ∃ (φ φ' : (Fin N → ℝ) × X → X) (δ : ℝ), 0 < δ ∧
      ContMDiff (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) ∞ φ ∧
      ContMDiff (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) ∞ φ' ∧
      (∀ p x, φ' (p, φ (p, x)) = x ∧ φ (p, φ' (p, x)) = x) ∧
      ∀ j, ∀ p ∈ K, ∀ z, ‖z‖ < δ → φ (p, ψ j (p₀, z)) = ψ j (p, z) := by
  classical
  obtain ⟨U, hU, hUd⟩ := (Set.finite_range m).t2_separation
  suffices h : ∀ s : Finset ι, ∃ (φ φ' : (Fin N → ℝ) × X → X) (δ : ℝ), 0 < δ ∧
      ContMDiff (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) ∞ φ ∧
      ContMDiff (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) ∞ φ' ∧
      (∀ p x, φ' (p, φ (p, x)) = x ∧ φ (p, φ' (p, x)) = x) ∧
      (∀ p x, (∀ j ∈ s, x ∉ U (m j)) → φ (p, x) = x) ∧
      ∀ j ∈ s, ∀ p ∈ K, ∀ z, ‖z‖ < δ → φ (p, ψ j (p₀, z)) = ψ j (p, z) by
    have := Fintype.ofFinite ι
    obtain ⟨φ, φ', δ, h1, h2, h3, h4, -, h5⟩ := h Finset.univ
    exact ⟨φ, φ', δ, h1, h2, h3, h4, fun j => h5 j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Prod.snd, Prod.snd, 1, one_pos, contMDiff_snd, contMDiff_snd,
      fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun j hj => absurd hj (Finset.notMem_empty j)⟩
  | @insert i s his ih =>
    obtain ⟨φ, φ', δ, hδ, hφ, hφ', hinv, hout, heq⟩ := ih
    obtain ⟨χ, χ', ε, hε, hχ, hχ', hinv₁, hout₁, heq₁⟩ := exists_implanted_family (hW₀ i) (hψ i)
      hK hKc (h0W i) (hm i) (hd i) hp₀ (hU _).2 (hU (m i)).1
    have hsep : ∀ j ∈ s, ∀ x ∈ U (m i), x ∉ U (m j) := fun j hj x hxi hxj =>
      (hUd (mem_range_self i) (mem_range_self j) fun h => his (hmi h ▸ hj)).le_bot ⟨hxi, hxj⟩
    obtain ⟨ε', hε', hε'U⟩ : ∃ ε' > 0, ∀ j ∈ s, ∀ p ∈ K, ∀ z : E, ‖z‖ < ε' →
        ψ j (p, z) ∈ U (m j) := by
      have hall : ∀ j : ι, ∀ᶠ z in 𝓝 (0 : E), ∀ p ∈ K, ψ j (p, z) ∈ U (m j) := fun j =>
        hK.eventually_forall_of_forall_eventually fun p hp => by
          have hc : ContinuousAt (fun w : E × (Fin N → ℝ) => ψ j (w.2, w.1)) (0, p) :=
            ContinuousAt.comp (g := ψ j) (f := Prod.swap) (x := ((0 : E), p))
              ((hψ j).continuousOn.continuousAt ((hW₀ j).mem_nhds (h0W j p hp)))
              continuous_swap.continuousAt
          exact hc.preimage_mem_nhds ((hU _).2.mem_nhds
            (show ψ j (p, 0) ∈ U (m j) from (hm j p hp).symm ▸ (hU (m j)).1))
      obtain ⟨ε', hε', h⟩ := Metric.mem_nhds_iff.1 ((Finset.eventually_all s).2 fun j _ => hall j)
      exact ⟨ε', hε', fun j hj p hp z hz => h (mem_ball_zero_iff.2 hz) j hj p hp⟩
    refine ⟨fun a => χ (a.1, φ a), fun a => φ' (a.1, χ' a), min (min δ ε) ε',
      lt_min (lt_min hδ hε) hε', hχ.comp (contMDiff_fst.prodMk hφ),
      hφ'.comp (contMDiff_fst.prodMk hχ'), fun p x => ?_, fun p x hx => ?_,
      fun j hj p hp z hz => ?_⟩
    · simp only [(hinv₁ p _).1, (hinv₁ p _).2, (hinv p _).1, (hinv p _).2]
      exact ⟨trivial, trivial⟩
    · change χ (p, φ (p, x)) = x
      rw [hout p x fun j hj => hx j (Finset.mem_insert_of_mem hj)]
      exact hout₁ p x (hx i (Finset.mem_insert_self i s))
    · change χ (p, φ (p, ψ j (p₀, z))) = ψ j (p, z)
      rcases Finset.mem_insert.1 hj with rfl | hjs
      · obtain ⟨h1, -, h3⟩ := heq₁ p hp z
          (hz.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        rw [hout p _ fun k hk => hsep k hk _ h1]
        exact h3
      · rw [heq j hjs p hp z (hz.trans_le ((min_le_left _ _).trans (min_le_left _ _)))]
        exact hout₁ p _ fun hi => hsep j hjs _ hi
          (hε'U j hjs p hp z (hz.trans_le (min_le_right _ _)))

end StableMappingClass.Recon
