/-
The class of a map that crosses the core of a tube.
-/
import Canon.Lemmas.Lasagna.HandleClass.Degree
import Canon.Lemmas.Manifold.LocalCycleHomotopy
import Canon.Lemmas.Manifold.Orientation.NegativeJacobian
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.TubeIntersection.Sign

/-!
# The class of a map that crosses the core of a tube

Let `G : B × E → N` be a tube round a connected manifold `B` in `N`, and let `f : A → N` be a map of
a manifold of the dimension of the fibre `E` which is transverse to the core `b ↦ G (b, 0)`.  Near
each crossing the map sweeps a fibre once, up to sign and a homotopy off the core.  So relative to
the complement of the core the image of a fundamental cycle of `A` is a fibre times the intersection
number of `f` with the core.

## Main results

* `Manifold.homologousRel_push_crossing`: the class of one crossing.
* `Manifold.homologousRel_push_intersectionNumber`: the class of the map.
-/

open scoped Manifold ContDiff Topology unitInterval
open Module Function Set AlgebraicTopology Filter

noncomputable section

namespace Manifold

section Homotopy

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homotopic maps carry a chain to homologous chains, relative to every set that the homotopy
keeps the boundary of the chain in. -/
theorem homologousRel_push_homotopySlice (H : C(I × X, Y)) {S : Set X} {T : Set Y}
    (hST : ∀ x ∈ S, ∀ t, H (t, x) ∈ T) {n : ℕ} {c : singularChain X n}
    (hc : singularChainBoundary X n c ∈ singularChainsIn X S (n - 1)) :
    HomologousRel T (singularChainPush n (homotopySlice H 0) c)
      (singularChainPush n (homotopySlice H 1) c) := by
  obtain ⟨r, hr, -, h⟩ := exists_singularChainBoundary_prismOperator H n c
  exact ⟨_, r, h S T hST hc, hr⟩

end Homotopy

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A normed space has a continuous injection into each ball around the origin with identity
differential there. -/
theorem exists_squeeze {r : ℝ} (hr : 0 < r) : ∃ q : C(E, E), (∀ v, ‖q v‖ < r) ∧ Injective q ∧
    q 0 = 0 ∧ HasFDerivAt q (ContinuousLinearMap.id ℝ E) 0 := by
  have hpos : ∀ v : E, 0 < r + ‖v‖ := fun v => by positivity
  have hnorm : ∀ v : E, ‖(r / (r + ‖v‖)) • v‖ = r * ‖v‖ / (r + ‖v‖) := fun v => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]
  refine ⟨⟨fun v => (r / (r + ‖v‖)) • v, ?_⟩, fun v => ?_, fun v w h => ?_, ?_, ?_⟩
  · exact (continuous_const.div (by fun_prop) fun v => (hpos v).ne').smul continuous_id
  · refine (hnorm v).trans_lt ((div_lt_iff₀ (hpos v)).2 ?_)
    nlinarith [hpos v, norm_nonneg v]
  · have hn := (hnorm v).symm.trans ((congrArg norm h).trans (hnorm w))
    rw [div_eq_div_iff (hpos v).ne' (hpos w).ne'] at hn
    have hvw : ‖v‖ = ‖w‖ := by
      have : r * r * (‖v‖ - ‖w‖) = 0 := by linear_combination hn
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (by positivity)
      · linarith
    have h' : (r / (r + ‖v‖)) • v = (r / (r + ‖v‖)) • w := by
      rw [show (r / (r + ‖v‖)) • w = (r / (r + ‖w‖)) • w by rw [hvw]]
      exact h
    exact (smul_right_injective E (div_pos hr (hpos v)).ne') h'
  · simp
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
    filter_upwards [Metric.ball_mem_nhds (0 : E) (mul_pos hc hr)] with v hv
    have hv' : ‖v‖ < c * r := by simpa using hv
    have he : (r / (r + ‖v‖)) • v - v = (-(‖v‖ / (r + ‖v‖))) • v := by
      rw [← one_smul ℝ v, smul_smul, ← sub_smul, smul_smul, one_smul]
      congr 1
      field_simp [(hpos v).ne']
      ring
    simp only [zero_add, ContinuousMap.coe_mk, smul_zero, sub_zero, ContinuousLinearMap.id_apply]
    rw [he, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (hpos v)).2 ?_) (norm_nonneg v)
    nlinarith [norm_nonneg v]

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold J 1 M]

/-- Every interior point of a manifold has small parametrised neighbourhoods: the model space is
mapped injectively into a given neighbourhood, with the origin going to the point and invertible
differential there. -/
theorem exists_parametrisation_mem {x : M} (hx : J.IsInteriorPoint x) {W : Set M} (hW : W ∈ 𝓝 x) :
    ∃ ψ : C(E, M), ψ 0 = x ∧ Injective ψ ∧ (∀ v, ψ v ∈ W) ∧
      MDifferentiableAt 𝓘(ℝ, E) J ψ 0 ∧ Bijective (mfderiv 𝓘(ℝ, E) J ψ 0) := by
  set e := extChartAt J x
  have hint : e.target ∈ 𝓝 (e x) :=
    mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hx)
  have hcont : ContinuousAt e.symm (e x) := continuousAt_extChartAt_symm x
  have hWe : e.symm ⁻¹' W ∈ 𝓝 (e x) := hcont.preimage_mem_nhds (by
    rw [extChartAt_to_inv x]; exact hW)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hint hWe)
  obtain ⟨q, hqr, hqi, hq0, hqd⟩ := exists_squeeze (E := E) hr
  have hmem : ∀ v, e x + q v ∈ e.target ∩ e.symm ⁻¹' W := fun v => hball (by simpa using hqr v)
  have hd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun v => e x + q v) 0 (ContinuousLinearMap.id ℝ E) :=
    (hqd.const_add (e x)).hasMFDerivAt
  have hrange : range J ∈ 𝓝 (e x) := mem_of_superset hint (extChartAt_target_subset_range x)
  have hs : MDifferentiableAt 𝓘(ℝ, E) J e.symm (e x) :=
    (mdifferentiableWithinAt_extChartAt_symm (mem_extChartAt_target x)).mdifferentiableAt hrange
  have hinv : (mfderiv 𝓘(ℝ, E) J e.symm (e x)).IsInvertible := by
    rw [← mfderivWithin_of_mem_nhds hrange]
    exact isInvertible_mfderivWithin_extChartAt_symm (mem_extChartAt_target x)
  have h0 : e x + q 0 = e x := by rw [hq0, add_zero]
  have hd' : HasMFDerivAt 𝓘(ℝ, E) J (e.symm ∘ fun v => e x + q v) 0
      ((mfderiv 𝓘(ℝ, E) J e.symm (e x + q 0)).comp (ContinuousLinearMap.id ℝ E)) :=
    HasMFDerivAt.comp (I' := 𝓘(ℝ, E)) (0 : E) (g := e.symm) (f := fun v => e x + q v)
      (by rw [h0]; exact hs.hasMFDerivAt) hd
  refine ⟨⟨e.symm ∘ fun v => e x + q v, (continuousOn_extChartAt_symm x).comp_continuous
    (by fun_prop) fun v => (hmem v).1⟩, ?_, fun v w h => ?_, fun v => (hmem v).2,
    hd'.mdifferentiableAt, ?_⟩
  · exact (congrArg e.symm h0).trans (extChartAt_to_inv x)
  · exact hqi (add_left_cancel (e.symm.injOn (hmem v).1 (hmem w).1 h))
  · have h1 : Bijective (mfderiv 𝓘(ℝ, E) J e.symm (e x + q 0)) := by
      rw [h0]
      exact hinv.bijective
    change Bijective (mfderiv 𝓘(ℝ, E) J (e.symm ∘ fun v => e x + q v) 0)
    rw [hd'.mfderiv]
    exact h1

end Chart

section Crossing

variable {EA : Type} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {B : Type} [TopologicalSpace B] [PathConnectedSpace B] {N : Type} [TopologicalSpace N]

/-- **Straightening a chain in a tube**: the image of a chain of the fibre under a map to the tube
is homologous, relative to the complement of the core, to the image of its fibre coordinate in one
fibre. -/
theorem homologousRel_push_fibre {G : C(B × EA, N)} {K : Set N}
    (hK : ∀ p, G p ∈ K → p.2 = 0) (h : C(EA, B × EA))
    (h0 : ∀ v, (h v).2 = 0 → v = 0) (b₀ : B) {n : ℕ} {c : singularChain EA n}
    (hc : singularChainBoundary EA n c ∈ singularChainsIn EA {0}ᶜ (n - 1)) :
    HomologousRel Kᶜ (singularChainPush n (G.comp h) c)
      (singularChainPush n ((G.comp ⟨fun v => (b₀, v), by fun_prop⟩).comp
        ((⟨Prod.snd, continuous_snd⟩ : C(B × EA, EA)).comp h)) c) := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined (h 0).1 b₀
  let H₁ : C(I × EA, N) := ⟨fun p => G ((h ((1 - (p.1 : ℝ)) • p.2)).1, (h p.2).2), by fun_prop⟩
  let H₂ : C(I × EA, N) := ⟨fun p => G (γ p.1, (h p.2).2), by fun_prop⟩
  have hoff : ∀ (b : B), ∀ v ∈ ({0} : Set EA)ᶜ, G (b, (h v).2) ∈ Kᶜ := fun b v hv hmem =>
    hv (h0 v (hK (b, (h v).2) hmem))
  have h1 := homologousRel_push_homotopySlice H₁ (S := {0}ᶜ) (T := Kᶜ)
    (fun v hv t => hoff _ v hv) hc
  have h2 := homologousRel_push_homotopySlice H₂ (S := {0}ᶜ) (T := Kᶜ)
    (fun v hv t => hoff _ v hv) hc
  have e0 : homotopySlice H₁ 0 = G.comp h := ContinuousMap.ext fun v => by
    change G ((h ((1 - ((0 : I) : ℝ)) • v)).1, (h v).2) = G (h v)
    simp
  have e1 : homotopySlice H₁ 1 = homotopySlice H₂ 0 := ContinuousMap.ext fun v => by
    change G ((h ((1 - ((1 : I) : ℝ)) • v)).1, (h v).2) = G (γ 0, (h v).2)
    simp
  have e2 : homotopySlice H₂ 1 = (G.comp ⟨fun v => (b₀, v), by fun_prop⟩).comp
      ((⟨Prod.snd, continuous_snd⟩ : C(B × EA, EA)).comp h) := ContinuousMap.ext fun v => by
    change G (γ 1, (h v).2) = G (b₀, (h v).2)
    simp
  rw [e0, e1] at h1
  rw [e2] at h2
  exact h1.trans h2

variable [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  [ChartedSpace HN N] [IsManifold IN 1 N]
  {oA : Orientation IA A} {oB : Orientation IB B} {oN : Orientation IN N}

/-- **The class of a crossing with a tube**: a small piece of `f` that crosses the core of a tube
at one point is homologous, relative to the complement of the core, to the fibre with the sign of
the crossing. -/
theorem homologousRel_push_crossing {n : ℕ} (hn : finrank ℝ EA = n) {m : WithTop ℕ∞} (hm : m ≠ 0)
    (f : C(A, N))
    {G : C(B × EA, N)} (hG : Topology.IsOpenEmbedding G)
    {w₀ : _root_.Orientation ℝ EA (Fin (finrank ℝ EA))} {b : B}
    (hGd : IsLocalDiffeomorphAt (IB.prod 𝓘(ℝ, EA)) IN m G (b, 0))
    (hGo : (oB.prod (Orientation.ofModel 𝓘(ℝ, EA) w₀)).PreservesAt oN G (b, 0))
    {ψ : C(EA, A)} (hψb : f (ψ 0) = G (b, 0)) (hf : MDifferentiableAt IA IN f (ψ 0))
    (ht : Surjective (sumDeriv IA IB IN f (fun b => G (b, 0)) (ψ 0) b))
    (hψr : ∀ v, f (ψ v) ∈ range G)
    (hψi : ∀ v, f (ψ v) ∈ range (fun b => G (b, 0)) → v = 0)
    (hψd : MDifferentiableAt 𝓘(ℝ, EA) IA ψ 0)
    (hψo : (Orientation.ofModel 𝓘(ℝ, EA) w₀).PreservesAt oA ψ 0) (b₀ : B)
    {μ : singularChain EA n} (hμ : IsLocalCycleAt (Orientation.ofModel 𝓘(ℝ, EA) w₀) μ 0) :
    HomologousRel (range fun b => G (b, 0))ᶜ (singularChainPush n f (singularChainPush n ψ μ))
      (((-1) ^ (finrank ℝ EA * finrank ℝ EB) *
        intersectionSign oA oB oN f (fun b => G (b, 0)) (ψ 0) b) •
          singularChainPush n (G.comp ⟨fun v => (b₀, v), by fun_prop⟩) μ) := by
  have : Nonempty (B × EA) := ⟨(b, 0)⟩
  let s : N → B × EA := invFun G
  have hsG : ∀ p, s (G p) = p := leftInverse_invFun hG.injective
  have hGs : ∀ y ∈ range G, G (s y) = y := fun y hy => invFun_eq hy
  -- the piece in the coordinates of the tube
  let h : C(EA, B × EA) := ⟨fun v => s (f (ψ v)), hG.isEmbedding.continuous_iff.2 (by
    rw [show G ∘ (fun v => s (f (ψ v))) = f ∘ ψ from funext fun v => hGs _ (hψr v)]
    fun_prop)⟩
  have hh : G.comp h = f.comp ψ := ContinuousMap.ext fun v => hGs _ (hψr v)
  have hb : s (f (ψ 0)) = (b, 0) := by rw [hψb, hsG]
  have h0 : ∀ v, (h v).2 = 0 → v = 0 := fun v hv => hψi v
    ⟨(h v).1, (congrArg G (show ((h v).1, (0 : EA)) = h v from Prod.ext rfl hv.symm)).trans
      (hGs _ (hψr v))⟩
  let q : C(EA, EA) := (⟨Prod.snd, continuous_snd⟩ : C(B × EA, EA)).comp h
  have hq0 : q 0 = 0 := congrArg Prod.snd hb
  -- the inverse of the tube is differentiable
  have hsd : MDifferentiableAt IN (IB.prod 𝓘(ℝ, EA)) s (f (ψ 0)) := by
    rw [hψb]
    refine (hGd.localInverse_mdifferentiableAt hm).congr_of_eventuallyEq ?_
    filter_upwards [hGd.localInverse_eventuallyEq_right] with y hy
    exact (congrArg s hy.symm).trans (hsG _)
  have hev : (fun y => G (s y)) =ᶠ[𝓝 (f (ψ 0))] id := by
    filter_upwards [hG.isOpen_range.mem_nhds (hψr 0)] with y hy using hGs y hy
  have hsign := intersectionSign_pushoff (oA := oA) (oB := oB) (oN := oN) (a := ψ 0) (x := 0) hψb hb
    hev (hGd.mdifferentiableAt hm) hsd hf rfl hψd hGo hψo
  have hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN := by
    obtain ⟨T, -⟩ := hGo
    have h1 : finrank ℝ (EB × EA) = finrank ℝ EN := T.finrank_eq
    rw [← h1, finrank_prod, add_comm]
  have hne := (surjective_sumDeriv_iff_intersectionSign_ne_zero oA oB oN hdim hψb).1 ht
  set D := (fderiv ℝ q 0).det with hD
  have hsign' : intersectionSign oA oB oN f (fun b => G (b, 0)) (ψ 0) b =
      (-1) ^ (finrank ℝ EA * finrank ℝ EB) * (SignType.sign D : ℤ) := hsign
  have hDne : D ≠ 0 := fun h => hne (by rw [hsign', h, sign_zero]; simp)
  have hqd : MDifferentiableAt 𝓘(ℝ, EA) 𝓘(ℝ, EA) q 0 := by
    have h1 : MDifferentiableAt 𝓘(ℝ, EA) (IB.prod 𝓘(ℝ, EA)) (s ∘ (f ∘ ψ)) 0 :=
      hsd.comp (0 : EA) (hf.comp (0 : EA) hψd)
    exact mdifferentiableAt_snd.comp (0 : EA) h1
  have hint : ∀ v : EA, 𝓘(ℝ, EA).IsInteriorPoint v := fun v =>
    BoundarylessManifold.isInteriorPoint
  have hdeg : HomologousRel {(0 : EA)}ᶜ (singularChainPush n q μ)
      ((∑ _i : Unit, (SignType.sign D : ℤ)) • μ) := by
    refine homologousRel_push_sum_signs (o := Orientation.ofModel 𝓘(ℝ, EA) w₀)
      (o' := Orientation.ofModel 𝓘(ℝ, EA) w₀) hn hn (x := fun _ : Unit => (0 : EA))
      (injective_of_subsingleton _) (fun _ => hint _) ?_ (fun _ => hμ) q (hint 0) (fun _ => hq0)
      (fun y hy => ⟨(), (h0 y hy).symm⟩) (fun _ => hqd) (fun _ => ?_) hμ
    · rw [range_const]
      exact hμ.singularChainBoundary_mem hn
    · rcases hDne.lt_or_gt with hlt | hlt
      · exact Or.inr ⟨by rw [sign_neg hlt]; rfl,
          Orientation.preservesAt_ofModel_neg_of_det_neg w₀ hlt⟩
      · exact Or.inl ⟨by rw [sign_pos hlt]; rfl,
          Orientation.preservesAt_ofModel_of_det_pos w₀ hlt⟩
  have hcore : ∀ p, G p ∈ range (fun b => G (b, (0 : EA))) → p.2 = 0 := by
    rintro p ⟨b', hb'⟩
    exact (congrArg Prod.snd (hG.injective hb')).symm
  have h1 := homologousRel_push_fibre hcore h h0 b₀ (hμ.singularChainBoundary_mem hn)
  have h2 := hdeg.push (G.comp ⟨fun v => (b₀, v), by fun_prop⟩) (S := {0}ᶜ)
    (T := (range fun b => G (b, 0))ᶜ) fun v hv hmem => hv (hcore _ hmem)
  rw [hh, singularChainPush_comp, singularChainPush_comp] at h1
  refine (h1.trans h2).trans ?_
  rw [hsign', ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, map_smul]
  simpa using HomologousRel.refl _ _

/-- **The class of a map in a tube**: let a chain `z` represent the orientation at the finitely
many points where `f` meets the core of a tube, and let `f` cross the core there.  Then the image of
`z` is homologous, relative to the complement of the core, to the intersection number of `f` with
the core times a fibre, up to the sign `(-1) ^ (dim A * dim B)`. -/
theorem homologousRel_push_intersectionNumber [T2Space A] {n : ℕ} (hn : finrank ℝ EA = n)
    {m : WithTop ℕ∞} (hm : m ≠ 0)
    {f : C(A, N)} {G : C(B × EA, N)} (hG : Topology.IsOpenEmbedding G)
    {w₀ : _root_.Orientation ℝ EA (Fin (finrank ℝ EA))}
    (hGd : ∀ b, IsLocalDiffeomorphAt (IB.prod 𝓘(ℝ, EA)) IN m G (b, 0))
    (hGo : ∀ b, (oB.prod (Orientation.ofModel 𝓘(ℝ, EA) w₀)).PreservesAt oN G (b, 0))
    (ht : Transverse IA IB IN f fun b => G (b, 0))
    (hfin : (f ⁻¹' range fun b => G (b, 0)).Finite)
    (hint : ∀ x ∈ f ⁻¹' range fun b => G (b, 0), IA.IsInteriorPoint x)
    (hf : ∀ x ∈ f ⁻¹' range fun b => G (b, 0), MDifferentiableAt IA IN f x) (b₀ : B)
    {μ : singularChain EA n} (hμ : IsLocalCycleAt (Orientation.ofModel 𝓘(ℝ, EA) w₀) μ 0)
    {z : singularChain A n}
    (hz : ∀ x ∈ f ⁻¹' range fun b => G (b, 0), IsLocalCycleAt oA z x)
    (hzb : singularChainBoundary A n z ∈
      singularChainsIn A (f ⁻¹' range fun b => G (b, 0))ᶜ (n - 1)) :
    HomologousRel (range fun b => G (b, 0))ᶜ (singularChainPush n f z)
      (((-1) ^ (finrank ℝ EA * finrank ℝ EB) *
        intersectionNumber oA oB oN f fun b => G (b, 0)) •
          singularChainPush n (G.comp ⟨fun v => (b₀, v), by fun_prop⟩) μ) := by
  classical
  set P : Set A := f ⁻¹' range fun b => G (b, 0) with hP
  have : Finite P := hfin
  cases nonempty_fintype P
  have hPb : ∀ x : P, ∃ b, G (b, 0) = f x := fun x => x.2
  choose b hb using hPb
  have hcore : Injective fun b => G (b, (0 : EA)) := fun b b' h =>
    congrArg Prod.fst (hG.injective h)
  have key : ∀ x : P, ∃ c ∈ singularChainsIn A (P \ {(x : A)})ᶜ n, IsLocalCycleAt oA c x ∧
      HomologousRel (range fun b => G (b, 0))ᶜ (singularChainPush n f c)
        (((-1) ^ (finrank ℝ EA * finrank ℝ EB) *
          intersectionSign oA oB oN f (fun b => G (b, 0)) x (b x)) •
            singularChainPush n (G.comp ⟨fun v => (b₀, v), by fun_prop⟩) μ) := by
    intro x
    have hW : f ⁻¹' range G ∩ (P \ {(x : A)})ᶜ ∈ 𝓝 (x : A) :=
      inter_mem (f.continuous.continuousAt.preimage_mem_nhds
        (hG.isOpen_range.mem_nhds ⟨(b x, 0), hb x⟩))
        ((hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
    obtain ⟨ψ, hψ0, hψi, hψW, hψd, hψb⟩ := exists_parametrisation_mem (hint x x.2) hW
    have hψP : ∀ v, f (ψ v) ∈ range (fun b => G (b, (0 : EA))) → v = 0 := fun v hv =>
      hψi (by
        by_contra hne
        exact (hψW v).2 ⟨hv, fun h => hne (h.trans hψ0.symm)⟩)
    have hin : ∀ ν : singularChain EA n, singularChainPush n ψ ν ∈
        singularChainsIn A (P \ {(x : A)})ᶜ n := fun ν => by
      refine singularChainPush_mem_singularChainsIn (S := univ) n ψ (fun v _ => (hψW v).2) ?_
      exact (mem_singularChainsIn_iff _).2 fun _ _ _ => trivial
    have hloc : ∀ o : Orientation IA A, (Orientation.ofModel 𝓘(ℝ, EA) w₀).PreservesAt o ψ 0 →
        IsLocalCycleAt o (singularChainPush n ψ μ) x ∧
          HomologousRel (range fun b => G (b, 0))ᶜ (singularChainPush n f (singularChainPush n ψ μ))
            (((-1) ^ (finrank ℝ EA * finrank ℝ EB) *
              intersectionSign o oB oN f (fun b => G (b, 0)) x (b x)) •
                singularChainPush n (G.comp ⟨fun v => (b₀, v), by fun_prop⟩) μ) := by
      intro o ho
      rw [← hψ0]
      refine ⟨hμ.push hn ψ BoundarylessManifold.isInteriorPoint (hψ0 ▸ hint x x.2) hψd ho
        (fun y hy => hψi hy), ?_⟩
      exact homologousRel_push_crossing hn hm f hG (hGd (b x)) (hGo (b x)) (hψ0.symm ▸ (hb x).symm)
        (hψ0.symm ▸ hf x x.2) (ht _ _ (hψ0.symm ▸ (hb x).symm)) (fun v => (hψW v).1) hψP hψd ho b₀
          hμ
    rcases carriesOrientation_or_neg (E := EA) (E' := EA) w₀ (oA.toFun (ψ 0)) hψb with ho | ho
    · exact ⟨_, hin μ, hloc oA ho⟩
    · obtain ⟨h1, h2⟩ := hloc (-oA) ho
      refine ⟨-singularChainPush n ψ μ, neg_mem (hin μ), h1.neg_of_toFun_eq_neg
        (neg_neg (oA.toFun x)).symm, ?_⟩
      rw [intersectionSign_neg_left, mul_neg, neg_smul] at h2
      have h3 := h2.neg
      rwa [neg_neg, ← map_neg] at h3
  choose c hcP hcx hcf using key
  have hcb : ∀ x : P, singularChainBoundary A n (c x) ∈ singularChainsIn A Pᶜ (n - 1) := fun x => by
    refine singularChainsIn_mono ?_ _ (mem_singularChainsIn_inter
      ((hcx x).singularChainBoundary_mem hn) (singularChainBoundary_mem_singularChainsIn (hcP x)))
    rintro y ⟨hy1, hy2⟩ hyP
    exact hy2 ⟨hyP, hy1⟩
  have hr : range (Subtype.val : P → A) = P := Subtype.range_val
  have h := homologousRel_sum_of_isLocalCycleAt (x := (Subtype.val : P → A)) hn
    (fun x => hint x x.2) (by rw [hr]; exact hzb) (fun x => hz x x.2)
    (by rw [hr]; exact hcb) hcx fun i k hk => singularChainsIn_mono (S := (P \ {(k : A)})ᶜ)
      (T := {(i : A)}ᶜ) (fun y hy hyi => hy ⟨mem_singleton_iff.1 hyi ▸ i.2, fun h => hk
        (Subtype.ext (mem_singleton_iff.1 h ▸ mem_singleton_iff.1 hyi))⟩) n (hcP k)
  rw [hr] at h
  refine (h.symm.push f (T := (range fun b => G (b, 0))ᶜ) fun y hy => hy).trans ?_
  have hsum : (intersectionNumber oA oB oN f fun b => G (b, 0)) =
      ∑ x : P, intersectionSign oA oB oN f (fun b => G (b, 0)) x (b x) := by
    rw [intersectionNumber_eq_sum oA oB oN f _ (Finset.univ.image fun x : P => ((x : A), b x))
      fun p hp => intersectionSign_of_ne fun hne => hp (Finset.mem_image.2
        ⟨⟨p.1, p.2, hne.symm⟩, Finset.mem_univ _, Prod.ext rfl (hcore ((hb _).trans hne))⟩),
      Finset.sum_image fun x _ y _ hxy => Subtype.ext (congrArg Prod.fst hxy)]
  rw [hsum, Finset.mul_sum, Finset.sum_smul, map_sum]
  induction (Finset.univ : Finset P) using Finset.induction_on with
  | empty => simpa using HomologousRel.refl _ _
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hcf a).add ih

end Crossing

end Manifold
