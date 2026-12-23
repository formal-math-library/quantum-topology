/-
Self-transversality by small homotopies.
-/
import Canon.Lemmas.TopologicalFour.Immersion.GenericPush
import Canon.Lemmas.TopologicalFour.Immersion.PerturbImmersion
import Canon.Lemmas.TopologicalFour.Immersion.StableGoodPairs

/-!
# Perturbing a map to a self-transverse one

Let `f : A → M` be a smooth map with `2 dim A ≤ dim M` which is an immersion on a compact set
`L`, and let `K` and `K'` be compact sets of interior points with `K ∩ K' ⊆ L`.  A small homotopy
supported in a given neighbourhood of `K` ends at a map all whose meetings between a point of
`K` and a different point of `K'` are transverse, and which is still an immersion on `L`.

## Main results

* `TopologicalFour.exists_supportedHomotopy_isGoodPair`: the perturbation.
-/

open Set Filter Function Metric MeasureTheory Module
open scoped Manifold ContDiff Topology

namespace TopologicalFour

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A] [T2Space A]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ EA] [IsManifold IA ∞ A] [T2Space A] [FiniteDimensional ℝ EM]
  [IsManifold IM ∞ M] [T2Space M] [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] in
/-- Transversality is seen in a chart of the target. -/
theorem surjective_sumDeriv_of_chart {e : OpenPartialHomeomorph M P}
    (heo : ContMDiffOn IM 𝓘(ℝ, P) ∞ e e.source) (hei : ContMDiff 𝓘(ℝ, P) IM ∞ e.symm)
    {f : A → M} {a b : A} (hab : f a = f b) (he : f a ∈ e.source) (hfa : MDiffAt f a)
    (hfb : MDiffAt f b) {c c' : V → A} {v w : V} (hc : MDiffAt c v) (hc' : MDiffAt c' w)
    (hv : c v = a) (hw : c' w = b)
    (h : Surjective ((fderiv ℝ (fun z => e (f (c z))) v).coprod
      (fderiv ℝ (fun z => e (f (c' z))) w))) :
    Surjective (Manifold.sumDeriv IA IA IM f f a b) := by
  subst hv hw
  have hed : MDiffAt e (f (c v)) :=
    (heo.contMDiffAt (e.open_source.mem_nhds he)).mdifferentiableAt (by simp)
  have h1 : fderiv ℝ (fun z => e (f (c z))) v =
      (mfderiv IM 𝓘(ℝ, P) e (f (c v))).comp (mfderiv 𝓘(ℝ, V) IM (f ∘ c) v) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp v (f := f ∘ c) hed (hfa.comp v hc)
  have h2 : fderiv ℝ (fun z => e (f (c' z))) w =
      (mfderiv IM 𝓘(ℝ, P) e (f (c' w))).comp (mfderiv 𝓘(ℝ, V) IM (f ∘ c') w) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp w (f := f ∘ c') (show MDiffAt e (f (c' w)) by rw [← hab]; exact hed)
      (hfb.comp w hc')
  have hinj : Injective (mfderiv IM 𝓘(ℝ, P) e (f (c v))) :=
    injective_mfderiv_of_leftInverse (g := e.symm) (hei.mdifferentiable (by simp) _) hed
      (Filter.mem_of_superset (e.open_source.mem_nhds he) fun y hy => e.left_inv hy)
  intro x
  obtain ⟨u, hu⟩ := h (mfderiv IM 𝓘(ℝ, P) e (f (c v)) x)
  refine ⟨(mfderiv 𝓘(ℝ, V) IA c v u.1, mfderiv 𝓘(ℝ, V) IA c' w u.2), hinj ?_⟩
  refine Eq.trans ?_ hu
  rw [ContinuousLinearMap.coprod_apply, h1, h2, mfderiv_comp v hfa hc, mfderiv_comp w hfb hc']
  have aux : ∀ {z z' : M}, z = z' → (mfderiv IM 𝓘(ℝ, P) e z : EM → P) =
      (mfderiv IM 𝓘(ℝ, P) e z' : EM → P) := by
    rintro z z' rfl
    rfl
  refine (map_add (mfderiv IM 𝓘(ℝ, P) e (f (c v))) _ _).trans ?_
  exact congrArg₂ (· + ·) rfl (congrFun (aux (z := f (c v)) (z' := f (c' w)) hab) _)

/-- The inductive step: a pair of disjoint charts of the source and a chart of the target. -/
theorem IsSupportedHomotopy.exists_isGoodPair_chart
    (hdim : 2 * finrank ℝ V ≤ finrank ℝ P) {c c' : OpenPartialHomeomorph A V}
    (hc : c.target = univ) (hco : ContMDiffOn IA 𝓘(ℝ, V) ∞ c c.source)
    (hci : ContMDiff 𝓘(ℝ, V) IA ∞ c.symm) (hc'i : ContMDiff 𝓘(ℝ, V) IA ∞ c'.symm)
    (hdisj : Disjoint (c.symm '' closedBall 0 2) (c'.symm '' closedBall 0 2))
    {e : OpenPartialHomeomorph M P} (he : e.target = univ)
    (heo : ContMDiffOn IM 𝓘(ℝ, P) ∞ e e.source) (hei : ContMDiff 𝓘(ℝ, P) IM ∞ e.symm)
    {O : Set (A × M)} (hO : IsOpen O) {S : Set A} (hS : c.symm '' closedBall 0 2 ⊆ S)
    {f : A → M} {H : ℝ × A → M} (hH : IsSupportedHomotopy IA IM O S f H)
    (hHe : ∀ t, ∀ x ∈ c.symm '' closedBall 0 2, H (t, x) ∈ e.source)
    {L : Set A} (hL : IsCompact L)
    (hLi : ∀ x ∈ L, Injective (mfderiv IA IM (fun y => H (1, y)) x))
    {Q : Set (A × A)} (hQ : IsCompact Q) (hQd : ∀ p ∈ Q, p.1 = p.2 → p.1 ∈ L)
    (hQg : ∀ p ∈ Q, IsGoodPair IA IM (fun y => H (1, y)) p) {Inv : (A → M) → Prop}
    (hInv : ∀ D : P × A → P, ContMDiff (𝓘(ℝ, P).prod IA) 𝓘(ℝ, P) ∞ D →
      (∀ x, D (0, x) = 0) → (∀ l, ∀ x ∉ c.symm '' closedBall 0 2, D (l, x) = 0) →
      ∀ᶠ l in 𝓝 (0 : P), Inv (chartPush e (fun x => H (1, x)) fun x => D (l, x))) :
    ∃ H' : ℝ × A → M, IsSupportedHomotopy IA IM O S f H' ∧ Inv (fun y => H' (1, y)) ∧
      (∀ x ∈ L, Injective (mfderiv IA IM (fun y => H' (1, y)) x)) ∧
      ∀ p ∈ Q ∪ (c.symm '' closedBall 0 1) ×ˢ (c'.symm '' closedBall 0 1),
        IsGoodPair IA IM (fun y => H' (1, y)) p := by
  have : IsManifold IA 1 A := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold IM 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨ρ, hρ, hρ1, hρ0⟩ := exists_bump_chart hc hco
  set C := c.symm '' closedBall (0 : V) 2
  have hC : IsCompact C :=
    (isCompact_closedBall _ _).image_of_continuousOn hci.continuous.continuousOn
  set D : P × A → P := fun q => ρ q.2 • q.1 with hDdef
  have hD : ContMDiff (𝓘(ℝ, P).prod IA) 𝓘(ℝ, P) ∞ D :=
    ContMDiff.smul (hρ.comp contMDiff_snd) contMDiff_fst
  set f₁ : A → M := fun x => H (1, x)
  have hf₁ : ContMDiff IA IM ∞ f₁ := hH.contMDiff_end
  set g : V → P := fun v => e (f₁ (c.symm v))
  set g' : V → P := fun w => e (f₁ (c'.symm w))
  set U' : Set V := (fun w => f₁ (c'.symm w)) ⁻¹' e.source
  have hU' : IsOpen U' := (hf₁.comp hc'i).continuous.isOpen_preimage _ e.open_source
  have hgU : ∀ v ∈ ball (0 : V) 2, f₁ (c.symm v) ∈ e.source := fun v hv =>
    hHe 1 _ ⟨v, ball_subset_closedBall hv, rfl⟩
  have hg : ∀ v ∈ ball (0 : V) 2, DifferentiableAt ℝ g v := fun v hv =>
    ((heo.comp (hf₁.comp hci).contMDiffOn hgU).contDiffOn.contDiffAt
      (isOpen_ball.mem_nhds hv)).differentiableAt (by simp)
  have hg' : ∀ w ∈ U', DifferentiableAt ℝ g' w := fun w hw =>
    ((heo.comp (hf₁.comp hc'i).contMDiffOn fun z hz => hz).contDiffOn.contDiffAt
      (hU'.mem_nhds hw)).differentiableAt (by simp)
  borelize P
  have hgen := ae_forall_surjective_of_meet (Measure.addHaar : Measure P) (by omega)
    (ρ := fun _ : V => (1 : ℝ)) (σ := fun _ : V => (0 : ℝ)) hg hg'
    (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
  have hpush := hH.eventually_chartPush heo hei hO hC hS hHe hD (fun x => by simp [hDdef])
    fun l x hx => by simp [hDdef, hρ0 x hx]
  set G : P × A → M := chartPush e (fun q => f₁ q.2) D
  have hG : ContMDiff (𝓘(ℝ, P).prod IA) IM ∞ G :=
    contMDiff_chartPush heo hei (hf₁.comp contMDiff_snd) hD (K := univ ×ˢ C)
      (isClosed_univ.prod hC.isClosed) (fun q hq => hHe 1 _ hq.2)
      fun q hq => by simp [hDdef, hρ0 q.2 fun h => hq ⟨mem_univ _, h⟩]
  have hG0 : (fun y => G (0, y)) = f₁ :=
    funext fun y => chartPush_of_eq_zero e _ (by simp [hDdef])
  have hstab : ∀ᶠ l in 𝓝 (0 : P), (∀ x ∈ L, Injective (mfderiv IA IM (fun y => G (l, y)) x)) ∧
      ∀ p ∈ Q, IsGoodPair IA IM (fun y => G (l, y)) p := by
    refine (eventually_forall_injective_mfderiv (hG.of_le (by simp)) hL fun x hx => ?_).and
      (eventually_forall_isGoodPair (hG.of_le (by simp)) hQ (fun p hp => ?_) fun p hp hpd => ?_)
    all_goals rw [hG0]
    exacts [hLi x hx, hQg p hp, hLi _ (hQd p hp hpd)]
  obtain ⟨a, ⟨⟨⟨H', hH', hH'1⟩, haL, haQ⟩, haI⟩, ha⟩ :=
    mem_closure_iff_nhds.1 (Measure.dense_of_ae hgen 0) _ ((hpush.and hstab).and
      (hInv D hD (fun x => by simp [hDdef]) fun l x hx => by simp [hDdef, hρ0 x hx]))
  have hend : (fun y => H' (1, y)) = fun y => G (a, y) := funext hH'1
  refine ⟨H', hH', (funext hH'1 : (fun y => H' (1, y)) = _) ▸ haI, ?_, ?_⟩ <;> rw [hend]
  · exact haL
  rintro p (hp | ⟨⟨v, hv, hp1⟩, ⟨w, hw, hp2⟩⟩)
  · exact haQ p hp
  by_cases hne : G (a, p.1) = G (a, p.2)
  swap
  · exact Or.inr (Or.inl hne)
  refine Or.inr (Or.inr ?_)
  have hv2 : v ∈ ball (0 : V) (3 / 2) := closedBall_subset_ball (by norm_num) hv
  have hv2' : v ∈ ball (0 : V) 2 := ball_subset_ball (by norm_num) hv2
  have hwC : c'.symm w ∉ C := fun h => Set.disjoint_left.1 hdisj h
    ⟨w, closedBall_subset_closedBall (by norm_num) hw, rfl⟩
  have hx : ∀ᶠ z in 𝓝 v, e (G (a, c.symm z)) = g z + (1 : ℝ) • a := by
    filter_upwards [isOpen_ball.mem_nhds hv2] with z hz
    have hzs : c.symm z ∈ c.source := c.map_target (hc ▸ mem_univ z)
    have hcz : c (c.symm z) = z := c.right_inv (hc ▸ mem_univ z)
    refine (chart_chartPush he (f := fun q : P × A => f₁ q.2) D
      (x := (a, c.symm z)) (hgU z (ball_subset_ball (by norm_num) hz))).2.trans ?_
    simp [hDdef, g, hρ1 _ hzs (by rwa [hcz])]
  have hy : ∀ᶠ z in 𝓝 w, G (a, c'.symm z) = f₁ (c'.symm z) := by
    filter_upwards [hc'i.continuous.continuousAt.eventually_mem
      (hC.isClosed.isOpen_compl.mem_nhds hwC)] with z hz
    exact chartPush_of_eq_zero e _ (by simp [hDdef, hρ0 _ hz])
  have hGe : G (a, p.1) ∈ e.source := by
    rw [← hp1]
    exact (chart_chartPush he (f := fun q : P × A => f₁ q.2) D (x := (a, c.symm v))
      (hgU v hv2')).1
  have hw' : w ∈ U' := by
    rw [mem_preimage, ← hy.self_of_nhds, hp2, ← hne]
    exact hGe
  have hGd : MDifferentiable IA IM fun y => G (a, y) :=
    (hG.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  refine surjective_sumDeriv_of_chart heo hei hne hGe (hGd _) (hGd _)
    (hci.mdifferentiable (by simp) v) (hc'i.mdifferentiable (by simp) w) hp1 hp2 ?_
  have hy' : ∀ᶠ z in 𝓝 w, e (G (a, c'.symm z)) = g' z + (0 : ℝ) • a :=
    hy.mono fun z hz => by simp [g', hz]
  rw [Filter.EventuallyEq.fderiv_eq hx, Filter.EventuallyEq.fderiv_eq hy']
  refine ha v hv2' w hw' one_ne_zero ?_
  rw [← hx.self_of_nhds, ← hy'.self_of_nhds, hp1, hp2, hne]

/-- **Self-transversality.**  After a small homotopy supported near `K`, every meeting of a point
of `K` with a different point of `K'` is transverse; immersion on `L` is kept. -/
theorem exists_supportedHomotopy_isGoodPair (hdim : 2 * finrank ℝ EA ≤ finrank ℝ EM)
    {f : A → M} (hf : ContMDiff IA IM ∞ f) {O : Set (A × M)} (hO : IsOpen O)
    (hfO : ∀ x, (x, f x) ∈ O) {S : Set A} (hS : IsOpen S) {K K' : Set A} (hK : IsCompact K)
    (hK' : IsCompact K') (hKS : K ⊆ S) (hKi : ∀ x ∈ K, IA.IsInteriorPoint x)
    (hK'i : ∀ x ∈ K', IA.IsInteriorPoint x) (hKf : ∀ x ∈ K, IM.IsInteriorPoint (f x))
    {L : Set A} (hL : IsCompact L) (hLi : ∀ x ∈ L, Injective (mfderiv IA IM f x))
    (hKL : K ∩ K' ⊆ L) {Inv : (A → M) → Prop} (hInv : IsPushStable IA IM S Inv) (hI : Inv f) :
    ∃ H : ℝ × A → M, IsSupportedHomotopy IA IM O S f H ∧ Inv (fun y => H (1, y)) ∧
      (∀ x ∈ L, Injective (mfderiv IA IM (fun y => H (1, y)) x)) ∧
      ∀ x ∈ K, ∀ y ∈ K', IsGoodPair IA IM (fun z => H (1, z)) (x, y) := by
  have : IsManifold IA 1 A := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold IM 1 M := IsManifold.of_le (n := ∞) (by simp)
  have := Manifold.locallyCompact_of_finiteDimensional (M := A) IA
  have hconst : ContMDiff (𝓘(ℝ, ℝ).prod IA) IM 1 fun q : ℝ × A => f q.2 :=
    (hf.comp contMDiff_snd).of_le (by simp)
  -- pairs near the diagonal are good to begin with
  set U : Set (A × A) := interior {p | IsGoodPair IA IM f p ∧ Injective (mfderiv IA IM f p.1)}
  have hdiagU : K ×ˢ K' ∩ diagonal A ⊆ U := by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, rfl : x = y⟩
    have hi := hLi x (hKL ⟨hx, hy⟩)
    rw [mem_interior_iff_mem_nhds]
    have h1 := eventually_isGoodPair hconst (l := 0) (p := (x, x)) (Or.inl rfl) fun _ => hi
    have h2 := eventually_injective_mfderiv (hconst ((0 : ℝ), x)) hi
    have hin : ContinuousAt (fun p : A × A => ((0 : ℝ), p)) (x, x) := by fun_prop
    have hin1 : ContinuousAt (fun p : A × A => ((0 : ℝ), p.1)) (x, x) := by fun_prop
    exact (hin.eventually h1).and (hin1.eventually h2)
  obtain ⟨Q₀, hQ₀, hdiagQ₀, hQ₀U⟩ := exists_compact_between
    ((hK.prod hK').inter_right isClosed_diagonal) isOpen_interior hdiagU
  have hQ₀g : ∀ p ∈ Q₀, IsGoodPair IA IM f p ∧ Injective (mfderiv IA IM f p.1) :=
    fun p hp => interior_subset
      (s := {p | IsGoodPair IA IM f p ∧ Injective (mfderiv IA IM f p.1)}) (hQ₀U hp)
  set L₀ := L ∪ Prod.fst '' Q₀
  have hL₀ : IsCompact L₀ := hL.union (hQ₀.image continuous_fst)
  have hL₀i : ∀ x ∈ L₀, Injective (mfderiv IA IM f x) := by
    rintro x (hx | ⟨p, hp, rfl⟩)
    exacts [hLi x hx, (hQ₀g p hp).2]
  set K₂ := K ×ˢ K' \ interior Q₀
  let a : EuclideanSpace ℝ (Fin (finrank ℝ EA)) ≃L[ℝ] EA :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let b : EuclideanSpace ℝ (Fin (finrank ℝ EM)) ≃L[ℝ] EM :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  have hpt : ∀ p ∈ K₂, ∃ (c c' : OpenPartialHomeomorph A (EuclideanSpace ℝ (Fin (finrank ℝ EA))))
      (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (finrank ℝ EM)))),
      p.1 ∈ c.source ∧ c p.1 = 0 ∧ c.source ⊆ S ∩ f ⁻¹' e.source ∧ c.target = univ ∧
      ContMDiffOn IA 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EA))) ∞ c c.source ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EA))) IA ∞ c.symm ∧
      p.2 ∈ c'.source ∧ c' p.2 = 0 ∧ c'.target = univ ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EA))) IA ∞ c'.symm ∧
      Disjoint c.source c'.source ∧ e.target = univ ∧
      ContMDiffOn IM 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EM))) ∞ e e.source ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EM))) IM ∞ e.symm ∧
      ∀ y ∈ e.source, IM.IsInteriorPoint y := by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hxy⟩
    have hne : x ≠ y := fun h => hxy (hdiagQ₀ ⟨⟨hx, hy⟩, h⟩)
    obtain ⟨u, u', hu, hu', hxu, hyu, huu⟩ := t2_separation hne
    obtain ⟨e, hxe, -, -, het, heo, hei, heint⟩ :=
      Manifold.exists_openPartialHomeomorph_of_isInteriorPoint b (hKf x hx) univ_mem
    obtain ⟨c, hxc, hc0, hcs, hct, hco, hci, -⟩ :=
      Manifold.exists_openPartialHomeomorph_of_isInteriorPoint a (hKi x hx)
        (((hS.inter (hf.continuous.isOpen_preimage _ e.open_source)).inter hu).mem_nhds
          ⟨⟨hKS hx, hxe⟩, hxu⟩)
    obtain ⟨c', hyc, hc'0, hc's, hc't, -, hc'i, -⟩ :=
      Manifold.exists_openPartialHomeomorph_of_isInteriorPoint a (hK'i y hy) (hu'.mem_nhds hyu)
    exact ⟨c, c', e, hxc, hc0, hcs.trans inter_subset_left, hct, hco, hci, hyc, hc'0, hc't, hc'i,
      huu.mono (hcs.trans inter_subset_right) hc's, het, heo, hei, heint⟩
  rcases K₂.eq_empty_or_nonempty with hK₂ | ⟨p₀, hp₀⟩
  · refine ⟨_, isSupportedHomotopy_refl hf hfO, hI, hLi, fun x hx y hy => (hQ₀g (x, y) ?_).1⟩
    exact interior_subset (by_contra fun h => (hK₂.subset ⟨⟨hx, hy⟩, h⟩ : (x, y) ∈ (∅ : Set _)))
  obtain ⟨c₀, -, e₀, -⟩ := hpt p₀ hp₀
  have := Nonempty.intro c₀
  have := Nonempty.intro e₀
  choose! c c' e hxc hc0 hcs hct hco hci hyc hc'0 hc't hc'i hdisj het heo hei heint using hpt
  have hK₂c : IsCompact K₂ := (hK.prod hK').diff isOpen_interior
  obtain ⟨T, hTK, hcover⟩ := hK₂c.elim_nhds_subcover
    (fun p => ((c p).source ∩ c p ⁻¹' ball 0 1) ×ˢ ((c' p).source ∩ c' p ⁻¹' ball 0 1))
    fun p hp => (((c p).isOpen_inter_preimage isOpen_ball).prod
      ((c' p).isOpen_inter_preimage isOpen_ball)).mem_nhds
        ⟨⟨hxc p hp, by simp [hc0 p hp]⟩, hyc p hp, by simp [hc'0 p hp]⟩
  have key : ∀ T : Finset (A × A), (∀ p ∈ T, p ∈ K₂) → ∀ O : Set (A × M), IsOpen O →
      (∀ x, (x, f x) ∈ O) → ∃ H : ℝ × A → M, IsSupportedHomotopy IA IM O S f H ∧ Inv (fun y => H (1, y)) ∧
        (∀ x ∈ L₀, Injective (mfderiv IA IM (fun y => H (1, y)) x)) ∧
        ∀ p ∈ Q₀ ∪ ⋃ i ∈ T, ((c i).symm '' closedBall 0 1) ×ˢ ((c' i).symm '' closedBall 0 1),
          IsGoodPair IA IM (fun y => H (1, y)) p := by
    intro T
    classical
    induction T using Finset.induction_on with
    | empty =>
      intro _ O _ hfO
      exact ⟨_, isSupportedHomotopy_refl hf hfO, hI, hL₀i, by simpa using fun p hp => (hQ₀g p hp).1⟩
    | insert i T hiT ih =>
      intro hT O hO hfO
      have hi : i ∈ K₂ := hT i (Finset.mem_insert_self i T)
      have hT' : ∀ j ∈ T, j ∈ K₂ := fun j hj => hT j (Finset.mem_insert_of_mem hj)
      set C := (c i).symm '' closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ EA))) 2
      have hC : IsCompact C :=
        (isCompact_closedBall _ _).image_of_continuousOn (hci i hi).continuous.continuousOn
      have hCs : C ⊆ (c i).source := by
        rintro _ ⟨v, -, rfl⟩
        exact (c i).map_target (hct i hi ▸ mem_univ v)
      have hC's : (c' i).symm '' closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ EA))) 2 ⊆
          (c' i).source := by
        rintro _ ⟨v, -, rfl⟩
        exact (c' i).map_target (hc't i hi ▸ mem_univ v)
      set O' : Set (A × M) := O ∩ ((Prod.fst ⁻¹' C)ᶜ ∪ Prod.snd ⁻¹' (e i).source)
      have hO' : IsOpen O' := hO.inter ((hC.isClosed.preimage continuous_fst).isOpen_compl.union
        ((e i).open_source.preimage continuous_snd))
      obtain ⟨H, hH, hHI, hHi, hHg⟩ := ih hT' O' hO' fun x =>
        ⟨hfO x, (em (x ∈ C)).symm.imp id fun h => (hcs i hi (hCs h)).2⟩
      obtain ⟨H', hH', hH'I, hH'i, hH'g⟩ := hH.exists_isGoodPair_chart
        (by simpa using hdim) (hct i hi) (hco i hi) (hci i hi) (hc'i i hi)
        ((hdisj i hi).mono hCs hC's) (het i hi) (heo i hi) (hei i hi)
        hO' (fun x hx => (hcs i hi (hCs hx)).1) (fun t x hx =>
          (hH.graph_mem t x).2.resolve_left fun h => h hx) hL₀ hHi
        (hQ₀.union <| T.finite_toSet.isCompact_biUnion fun j hj =>
          ((isCompact_closedBall _ _).image_of_continuousOn
            (hci j (hT' j hj)).continuous.continuousOn).prod
          ((isCompact_closedBall _ _).image_of_continuousOn
            (hc'i j (hT' j hj)).continuous.continuousOn))
        (fun p hp hpd => by
          rcases hp with hp | hp
          · exact Or.inr ⟨p, hp, rfl⟩
          obtain ⟨j, hj, ⟨v, -, h1⟩, ⟨w, -, h2⟩⟩ := mem_iUnion₂.1 hp
          refine absurd hpd fun h => Set.disjoint_left.1 (hdisj j (hT' j hj))
            ((c j).map_target (hct j (hT' j hj) ▸ mem_univ v)) ?_
          rw [h1, h, ← h2]
          exact (c' j).map_target (hc't j (hT' j hj) ▸ mem_univ w)) hHg
        (fun D hD hD0 hDC => hInv (e i) (het i hi) (heo i hi) (hei i hi) (heint i hi) C hC
          (fun x hx => (hcs i hi (hCs hx)).1) _ hH.contMDiff_end
          (fun x hx => (hH.graph_mem 1 x).2.resolve_left fun h => h hx) _ D hD hD0 hDC hHI)
      refine ⟨H', hH'.mono inter_subset_left Subset.rfl, hH'I, hH'i, fun p hp => hH'g p ?_⟩
      rw [Finset.set_biUnion_insert] at hp
      rcases hp with hp | hp | hp
      exacts [Or.inl (Or.inl hp), Or.inr hp, Or.inl (Or.inr hp)]
  obtain ⟨H, hH, hHI, hi, hg⟩ := key T hTK O hO hfO
  refine ⟨H, hH, hHI, fun x hx => hi x (Or.inl hx), fun x hx y hy => hg (x, y) ?_⟩
  by_cases hq : (x, y) ∈ interior Q₀
  · exact Or.inl (interior_subset hq)
  obtain ⟨i, hiT, ⟨hxs, hxb⟩, hys, hyb⟩ := mem_iUnion₂.1 (hcover ⟨⟨hx, hy⟩, hq⟩)
  exact Or.inr (mem_iUnion₂.2 ⟨i, hiT, ⟨_, ball_subset_closedBall hxb, (c i).left_inv hxs⟩,
    _, ball_subset_closedBall hyb, (c' i).left_inv hys⟩)

end TopologicalFour
