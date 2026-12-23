/-
A space with a tube of roots over the sphere is the zero surgery along the lift.
-/
import Canon.Lemmas.CassonGordon.SliceExterior.BlownUpTube
import Canon.Lemmas.CassonGordon.SliceExterior.BoundarySurgery
import Canon.Lemmas.Knot.Solvable.CapTube

/-!
# Roots in a tube and the zero surgery along the lift

Let `g` cut out the knot and `ξ` be an `n`-th root of it on the cyclic branched cover.  Suppose a
compact space has a tube and the complement of the core is identified with the complement of the
lift so that, in polar coordinates of the tube, the point over the sphere extends to radius zero,
where it is on the knot at the angle of the disc, and the direction of the root is the core
coordinate.  Then the space is the zero surgery along the lift, compatibly with the complement.

## Main results

* `FarTopology.CG.exists_homeomorph_of_rootTube`: the homeomorphism.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff unitInterval
open Knot.IsZeroSurgeryOfLift CassonGordon

noncomputable section

namespace FarTopology.CG

open Knot

open Knot.CappedTube (Sphere₃)

variable {K : Link (𝓡 3) Sphere₃ 1} {M N : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {n : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {p : M → Sphere₃} {oN : Manifold.Orientation (𝓡 3) N}
  {ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞}
  {ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) M N ∞} {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)}
  {g : Sphere₃ → ℂ} {ξ : C(M, ℂ)} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]

/-- **A root tube gives the zero surgery.** -/
theorem exists_homeomorph_of_rootTube (hn : n ≠ 0) (hc : IsSmoothCyclicBranchedCover n K o p)
    (hν : IsZeroFramedTube K o p ν) (hψ : IsZeroSurgery K o p ν oN ψ) (hf : ∀ x, f x = ψ x)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g) (hg0 : ∀ y, g y = 0 ↔ y ∈ K.carrier)
    (hgd : ∀ y ∈ K.carrier, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g y))
    (hξ : ∀ x, ξ x ^ n = g (p x)) (hinj : Injective fun x => (p x, ξ x))
    {τ : C(ℂ × Circle, X)} (hτ : IsOpenEmbedding τ)
    (pre : C(↥(tubeCore τ)ᶜ, ↥((p ⁻¹' K.carrier)ᶜ))) (hpre : Bijective pre)
    (P : C(I × Circle × Circle, Sphere₃)) (hP0 : ∀ u v, P (0, u, v) = p (ν (u, 0)))
    (hPv : ∀ (s : I) (u v : Circle), 0 < (s : ℝ) → Complex.circleArg (g (P (s, u, v))) = v ^ n)
    (hPp : ∀ (s : I) (u v : Circle), 0 < (s : ℝ) → ∀ x : ↥(tubeCore τ)ᶜ,
      (x : X) = τ ((s : ℝ) • (u : ℂ), v) →
        p (pre x) = P (s, u, v) ∧ Complex.circleArg (ξ (pre x : M)) = v) :
    ∃ (H : N ≃ₜ X) (k : C(↥((p ⁻¹' K.carrier)ᶜ), ↥(tubeCore τ)ᶜ)), (∀ m, pre (k m) = m) ∧
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(tubeCore τ)ᶜ, X)).comp k).Homotopic
        ((H : C(N, X)).comp f) := by
  obtain ⟨hT2, hC, hsrc, ν', hν', htgt, -, hform⟩ := hψ
  classical
  have := hc.1.compactSpace
  have := hc.1.t2Space
  let h₀ : C(↥(tubeCore τ)ᶜ, N) := f.comp pre
  let c : C(Circle, N) := ⟨fun v => ν' (0, v), ν'.contMDiffOn_toFun.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) fun v => hν'.symm.subset ⟨mem_ball_self one_pos,
      trivial⟩⟩
  have hcr : ψ.target = (range c)ᶜ := by
    rw [htgt]
    congr 1
    ext y
    exact ⟨fun ⟨⟨a, v⟩, ⟨ha, _⟩, hy⟩ => ⟨v, by rw [← hy, show a = 0 from ha]; rfl⟩,
      fun ⟨v, hy⟩ => ⟨(0, v), ⟨rfl, trivial⟩, hy⟩⟩
  have hci : Injective c := fun v w h =>
    (Prod.ext_iff.1 (ν'.injOn (hν'.symm.subset ⟨mem_ball_self one_pos, trivial⟩)
      (hν'.symm.subset ⟨mem_ball_self one_pos, trivial⟩) h)).2
  have hfi : Injective f := fun x y h =>
    Subtype.ext (ψ.injOn (hsrc.symm.subset x.2) (hsrc.symm.subset y.2) (by rwa [← hf, ← hf]))
  have hfr : range f = (range c)ᶜ := by
    rw [← hcr]
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, rfl⟩
      exact (hf _).symm ▸ ψ.map_source (hsrc.symm.subset x.2)
    · exact ⟨⟨ψ.symm y, hsrc.subset (ψ.map_target hy)⟩, (hf _).trans (ψ.right_inv hy)⟩
  have hh₀i : Injective h₀ := hfi.comp hpre.1
  have hh₀r : range h₀ = (range c)ᶜ := by
    rw [← hfr]
    exact hpre.2.range_comp f
  -- the blown-up tube of the lift
  obtain ⟨Ψ, O, ℓ, hΨ, hO, hKO, hΨpos, hΨ0, hℓ, hrg⟩ :=
    exists_blowUp hn hc hν hg hg0 hgd hξ hinj
  let Θ₀ : C(Circle × Circle, Circle) := ⟨fun q => (Ψ (q.1, 0, q.2)).2, by fun_prop⟩
  have hΘ₀i : ∀ u, Injective fun v => Θ₀ (u, v) := fun u v v' h =>
    congrArg (fun q : Circle × I × Circle => q.2.2)
      (hΨ.injective (Prod.ext ((hΨ0 u v).trans (hΨ0 u v').symm) h))
  have hΘ₀s : ∀ u, Surjective fun v => Θ₀ (u, v) := fun u =>
    Circle.surjective_of_continuous_of_injective (by fun_prop) (hΘ₀i u)
  let F₀ : C(Circle × Circle, Circle × Circle) := ⟨fun q => (q.1, Θ₀ q), by fun_prop⟩
  have hF₀ : Bijective F₀ :=
    ⟨fun q q' h => Prod.ext (Prod.ext_iff.1 h).1 (hΘ₀i q.1 (by
      have h' := (Prod.ext_iff.1 h).2
      rwa [show q' = (q.1, q'.2) from Prod.ext (Prod.ext_iff.1 h).1.symm rfl] at h')),
    fun q => let ⟨v, hv⟩ := hΘ₀s q.1 q.2; ⟨(q.1, v), Prod.ext rfl hv⟩⟩
  let F₁ := (show Continuous (Equiv.ofBijective F₀ hF₀) from F₀.continuous).homeoOfEquivCompactToT2
  let V : C(Circle × Circle, Circle) := ⟨fun q => (F₁.symm q).2, by fun_prop⟩
  have hV : ∀ u v, Θ₀ (u, V (u, v)) = v := fun u v => by
    have h : F₀ (F₁.symm (u, v)) = (u, v) := F₁.apply_symm_apply (u, v)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact (congrArg Θ₀ (Prod.ext h1.symm rfl : ((u, (F₁.symm (u, v)).2) : Circle × Circle) =
      F₁.symm (u, v))).trans h2
  have hVi : ∀ u, Injective fun v => V (u, v) := fun u v v' h => by
    rw [← hV u v, show V (u, v) = V (u, v') from h, hV]
  obtain ⟨A, -, hA1, hAb, hA0⟩ := exists_circleFamily_straightening Θ₀ hΘ₀i ℓ hℓ
  obtain ⟨w₀, hw₀⟩ := hAb.2 1
  obtain ⟨ℓV, hℓV⟩ := Circle.exists_lift_of_nullhomotopic
    (⟨fun u => A (0, u, w₀), by fun_prop⟩ : C(Circle, Circle))
    ⟨w₀, ⟨⟨⟨fun q => A (q.1, q.2, w₀), by fun_prop⟩, fun u => rfl, fun u => hA1 u w₀⟩⟩⟩
  have hV1 : ∀ u, V (u, 1) = A (0, u, w₀) := fun u =>
    hΘ₀i u (by
      change Θ₀ (u, V (u, 1)) = Θ₀ (u, A (0, u, w₀))
      rw [hV, hA0]; exact hw₀.symm)
  -- the polar values
  let pol : C(I × Circle × Circle, Sphere₃ × Circle) := ⟨fun q => (P q, q.2.2), by fun_prop⟩
  let eΨ := hΨ.isEmbedding.toHomeomorph
  have hK0 : ∀ u v, P (0, u, v) ∈ K.carrier := fun u v => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [hP0, hν.2.1 s]
    exact mem_iUnion.2 ⟨0, s, rfl⟩
  have hrg' : ∀ q, P q ∈ O → pol q ∈ range Ψ := by
    rintro ⟨s, u, v⟩ hq
    refine hrg _ hq _ ?_
    rcases eq_or_lt_of_le s.2.1 with h | h
    · obtain rfl : s = 0 := Subtype.ext h.symm
      exact Or.inl ((hg0 _).2 (hK0 u v))
    · exact Or.inr (hPv s u v h).symm
  have hcoreS : ∀ (s : I) (u v : Circle), 0 < (s : ℝ) →
      τ ((s : ℝ) • (u : ℂ), v) ∈ (tubeCore τ)ᶜ := fun s u v hs ⟨v', hv'⟩ =>
    smul_ne_zero hs.ne' (Circle.coe_ne_zero u) (congrArg Prod.fst (hτ.injective hv')).symm
  let Q : I × Circle × Circle → N := fun q =>
    if h : pol q ∈ range Ψ then
      ν' ((((eΨ.symm ⟨_, h⟩).2.1 : ℝ) / 2) • ((eΨ.symm ⟨_, h⟩).1 : ℂ), (eΨ.symm ⟨_, h⟩).2.2)
    else if hs : 0 < (q.1 : ℝ) then h₀ ⟨τ ((q.1 : ℝ) • (q.2.1 : ℂ), q.2.2), hcoreS _ _ _ hs⟩
    else c 1
  have hQpos : ∀ (s : I) (u v : Circle), 0 < (s : ℝ) → ∀ x : ↥(tubeCore τ)ᶜ,
      (x : X) = τ ((s : ℝ) • (u : ℂ), v) → Q (s, u, v) = h₀ x := by
    intro s u v hs x hx
    obtain ⟨hpx, hvx⟩ := hPp s u v hs x hx
    obtain ⟨x, hx'⟩ := x
    dsimp only at hx
    subst hx
    by_cases h : pol (s, u, v) ∈ range Ψ
    · simp only [Q, dif_pos h]
      obtain ⟨⟨u', r, v'⟩, hq⟩ := id h
      rw [show eΨ.symm ⟨_, h⟩ = (u', r, v') from
        (Homeomorph.symm_apply_eq eΨ).2 (Subtype.ext hq.symm)]
      have hoff : P (s, u, v) ∉ K.carrier := hpx ▸ (pre ⟨_, hx'⟩).2
      have hr : 0 < (r : ℝ) := by
        refine lt_of_le_of_ne r.2.1 fun hr => hoff ?_
        obtain rfl : r = 0 := Subtype.ext hr.symm
        rw [show P (s, u, v) = (Ψ (u', 0, v')).1 from congrArg Prod.fst hq.symm, hΨ0, ← hP0 u' v']
        exact hK0 u' v'
      rw [hΨpos u' r v' hr] at hq
      obtain ⟨hq1, hq2⟩ := Prod.ext_iff.1 hq
      dsimp only [pol, ContinuousMap.coe_mk] at hq1 hq2
      set m := ν (u', ((r : ℝ) / 2) • (v' : ℂ))
      have hm : (pre ⟨_, hx'⟩ : M) = m := hinj (Prod.ext (hpx.trans hq1.symm) (by
        have hn' : ‖ξ (pre ⟨_, hx'⟩ : M)‖ = ‖ξ m‖ :=
          (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn).1
            (by rw [← norm_pow, ← norm_pow, hξ, hξ, hpx, hq1])
        change ξ _ = ξ _
        rw [← Complex.norm_mul_circleArg (ξ (pre ⟨_, hx'⟩ : M)), hn', hvx, ← hq2,
          Complex.norm_mul_circleArg]))
      change _ = f (pre _)
      rw [hf, hm]
      exact (hform u' v' ((r : ℝ) / 2) ⟨half_pos hr, by linarith [r.2.2]⟩).symm
    · simp only [Q, dif_neg h, dif_pos hs]
  have hQ0 : ∀ u v, Q (0, u, v) = c (V (u, v)) := fun u v => by
    have hP : Ψ (u, 0, V (u, v)) = pol (0, u, v) :=
      Prod.ext ((hΨ0 _ _).trans (hP0 u v).symm) (hV u v)
    have h : pol (0, u, v) ∈ range Ψ := ⟨_, hP⟩
    simp only [Q, dif_pos h]
    rw [show eΨ.symm ⟨_, h⟩ = (u, 0, V (u, v)) from
      (Homeomorph.symm_apply_eq eΨ).2 (Subtype.ext hP.symm)]
    simp [c]
  have hQc : Continuous Q := by
    rw [← continuousOn_univ, show (univ : Set (I × Circle × Circle)) =
      pol ⁻¹' range Ψ ∪ {q | P q ∉ O} from
      (eq_univ_of_forall fun q => (em (P q ∈ O)).imp (hrg' q) id).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (hΨ.isClosed_range.preimage pol.continuous) (hO.isClosed_compl.preimage P.continuous)
    · rw [continuousOn_iff_continuous_domRestrict]
      let D := pol ⁻¹' range Ψ
      let co : D → Circle × I × Circle := fun q => eΨ.symm ⟨pol q.1, q.2⟩
      have hco : Continuous co := eΨ.symm.continuous.comp
        ((pol.continuous.comp continuous_subtype_val).subtype_mk _)
      refine (ν'.contMDiffOn_toFun.continuousOn.comp_continuous
        (f := fun q : D => ((((co q).2.1 : ℝ) / 2) • ((co q).1 : ℂ), (co q).2.2)) (by fun_prop)
        fun q => hν'.symm.subset ⟨mem_ball_zero_iff.2 ?_, trivial⟩).congr fun q => ?_
      · rw [norm_smul, Circle.norm_coe, mul_one,
          Real.norm_of_nonneg (by linarith [(co q).2.1.2.1])]
        linarith [(co q).2.1.2.2]
      · simp only [Function.comp_apply, Set.domRestrict, Q]
        rw [dif_pos (show pol q.1 ∈ range Ψ from q.2)]
    · have hpos : ∀ q : I × Circle × Circle, P q ∉ O → 0 < (q.1 : ℝ) := by
        rintro ⟨s, u, v⟩ hq
        refine lt_of_le_of_ne s.2.1 fun h => hq (hKO ?_)
        obtain rfl : s = 0 := Subtype.ext h.symm
        exact hK0 u v
      rw [continuousOn_iff_continuous_domRestrict]
      refine (h₀.continuous.comp (Continuous.subtype_mk (τ.continuous.comp
        (by fun_prop : Continuous fun q : {q : I × Circle × Circle | P q ∉ O} =>
          (((q.1.1 : ℝ) • (q.1.2.1 : ℂ)), q.1.2.2))) fun q =>
            hcoreS _ _ _ (hpos q.1 q.2))).congr fun q => ?_
      exact (hQpos _ _ _ (hpos q.1 q.2) ⟨_, hcoreS _ _ _ (hpos q.1 q.2)⟩ rfl).symm
  -- regluing
  obtain ⟨h, hh⟩ := exists_homeomorph_compl_of_polarLimit hτ h₀ hh₀i hh₀r ⟨Q, hQc⟩ hQpos
    fun u v => ⟨V (u, v), (hQ0 u v).symm⟩
  obtain ⟨H', hH'⟩ := exists_homeomorph_polarRegluing hτ hci h ⟨Q, hQc⟩
    (fun s u v hs x hx => (hQpos s u v hs x hx).trans (hh x).symm) V hVi ℓV
    (fun u => (hℓV u).trans (hV1 u).symm) hQ0
  have hfc : ∀ m, f m ∈ (range c)ᶜ := fun m => hfr.subset ⟨m, rfl⟩
  let k : C(↥((p ⁻¹' K.carrier)ᶜ), ↥(tubeCore τ)ᶜ) :=
    ⟨fun m => h.symm ⟨f m, hfc m⟩, h.symm.continuous.comp (f.continuous.subtype_mk _)⟩
  have hk : ∀ m, h₀ (k m) = f m := fun m =>
    (hh (k m)).symm.trans (congrArg Subtype.val (h.apply_symm_apply ⟨f m, hfc m⟩))
  refine ⟨H'.symm, k, fun m => hfi (hk m), ?_⟩
  have h2 := (ContinuousMap.Homotopic.refl (H'.symm : C(N, X))).comp
    (hH'.comp (ContinuousMap.Homotopic.refl k))
  convert h2 using 1
  · exact ContinuousMap.ext fun m => (H'.symm_apply_apply _).symm
  · exact ContinuousMap.ext fun m => congrArg H'.symm ((hk m).symm.trans (hh (k m)).symm)

end FarTopology.CG
