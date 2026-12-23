/-
A cover with simple poles of the central curve of a family of smooth curves, extended to the
nearby curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Family.FamilyFunctions
import Canon.Lemmas.StableMappingClass.Moduli.Family.MatchedCharts
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Perturbation.Dimension
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Plumbing

/-!
# Extending a cover to a family

A function with simple poles on a curve isomorphic to the central curve of a family of smooth
stable curves of genus `g` extends to the nearby curves, when the space of such functions has no
more than the least dimension `N + 1 - g`.  The extension has coordinates `1/G` round its poles.

## Main results

* `StableMappingClass.Moduli.finrank_polarFunctions_le_of_biholomorph`
* `StableMappingClass.Moduli.exists_extended_cover`
-/

open Set Filter Topology Metric Function Asymptotics
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- Functions with simple poles pull back along a biholomorph onto a surface without nodes. -/
theorem finrank_polarFunctions_le_of_biholomorph {X X' : Type*} [TopologicalSpace X]
    [CompactSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [TopologicalSpace X']
    [CompactSpace X'] [ChartedSpace ℂ X'] [RiemannSurface X'] {ι κ κ' : Type*}
    [Finite ι] [IsEmpty κ'] {node : κ → X × X} {node' : κ' → X' × X'}
    (e : RiemannSurface.Biholomorph X' X) (q : ι → X') :
    Module.finrank ℂ (polarFunctions node fun j => e.toEquiv (q j)) ≤
      Module.finrank ℂ (polarFunctions node' q) := by
  have := Fintype.ofFinite ι
  have he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.toEquiv := e.mdifferentiable_toFun
  have hmem : ∀ G : polarFunctions node fun j => e.toEquiv (q j),
      (G : X → ℂ) ∘ e.toEquiv ∈ polarFunctions node' q := by
    rintro ⟨G, hG⟩
    refine ⟨hG.1.comp he.mdifferentiableOn fun x hx ⟨j, hj⟩ => hx ⟨j, e.toEquiv.injective hj⟩,
      fun j => hG.2.1 j, fun j => ?_, fun k => isEmptyElim k⟩
    set φ := chartAt ℂ (e.toEquiv (q j))
    obtain ⟨ψ, hψ, hsrc, -, hψe⟩ := Necks.exists_chart_of_injOn
      (u := φ ∘ e.toEquiv) (S := e.toEquiv ⁻¹' φ.source)
      (φ.open_source.preimage he.continuous)
      (fun x hx => ((mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hx).comp x
        (he x)).mdifferentiableWithinAt)
      (fun x hx y hy h => e.toEquiv.injective (φ.injOn hx hy h)) ⟨q j, mem_chart_source ℂ _⟩
    refine polarFunctions.isBigO_mul_of_coordinate (IsManifold.chart_mem_maximalAtlas _) hψ
      (mem_chart_source ℂ _) (hsrc ▸ mem_chart_source ℂ _) ?_
    have ht : Tendsto e.toEquiv (𝓝[≠] q j) (𝓝[≠] e.toEquiv (q j)) :=
      tendsto_nhdsWithin_iff.2 ⟨(he.continuous.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun x hx h => hx (e.toEquiv.injective h)⟩
    refine ((hG.2.2.1 j).comp_tendsto ht).congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
    simp [hψe, φ]
  refine LinearMap.finrank_le_finrank_of_injective (f :=
    { toFun := fun G => ⟨_, hmem G⟩
      map_add' := fun G H => rfl
      map_smul' := fun c G => rfl }) fun G H h => ?_
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨x, rfl⟩ := e.toEquiv.surjective x
  exact congrFun (congrArg Subtype.val h) x

variable {g n : ℕ} {V P : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {E : Type} [TopologicalSpace E] [T2Space E] [ChartedSpace V E] [IsManifold 𝓘(ℂ, V) ω E]
  {π : E → P} {X' : Type} [TopologicalSpace X'] [CompactSpace X'] [ChartedSpace ℂ X']
  [RiemannSurface X'] {ι : Type} [Fintype ι] {κ : Type} [IsEmpty κ]

/-- **A cover of the central curve of a family extends to the nearby curves.** -/
theorem exists_extended_cover (hπ : MDifferentiable 𝓘(ℂ, V) 𝓘(ℂ, P) π)
    (hdim : Module.finrank ℂ V = Module.finrank ℂ P + 1)
    (hsurj : ∀ x, Surjective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, P) π x))
    (hK : ∀ K : Set P, IsCompact K → K ⊆ ball 0 1 → IsCompact (π ⁻¹' K))
    (B : ball (0 : P) 1 → StableNodalCurve g n) (hB : ∀ b, (B b).nodes = 0)
    {i : ∀ b, (B b).carrier → E} (hi : ∀ b : ball (0 : P) 1, IsFibreMap V π (b : P) (i b))
    {o : ball (0 : P) 1} (ho : (o : P) = 0)
    {node : κ → X' × X'} {q : ι → X'} (hq : Injective q) {f : X' → ℂ}
    (hf : f ∈ polarFunctions node q)
    (hord : ∀ j, RiemannSurface.order f (q j) = ((-1 : ℤ) : WithTop ℤ))
    (hrank : Module.finrank ℂ (polarFunctions node q) + g ≤ Fintype.card ι + 1)
    (e₀ : RiemannSurface.Biholomorph X' (B o).carrier) :
    ∃ (G : E → ℂ) (W : Set E), IsOpen W ∧ MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ) G W ∧
      (∀ x, x ∉ range q → i o (e₀.toEquiv x) ∈ W) ∧ (∀ x, G (i o (e₀.toEquiv x)) = f x) ∧
      ∀ j, ∃ Φ : OpenPartialHomeomorph E (ℂ × P), IsFibredChart V π 0 Φ ∧
        i o (e₀.toEquiv (q j)) ∈ Φ.source ∧ ∀ y ∈ Φ.source, (Φ y).1 = (G y)⁻¹ := by
  classical
  have hne : ∀ b, Nonempty (B b).carrier := fun b =>
    (B b).connected.toNonempty.elim fun z => ⟨z.out⟩
  have := (B o).compactSpace
  have := hne o
  have hπo : ∀ x, π (i o x) = 0 := fun x => ho ▸ (hi o).range_eq.subset (mem_range_self x)
  choose δ hδ s hsd hsπ hs0 using fun j =>
    exists_localSection hπ hdim (hsurj (i o (e₀.toEquiv (q j))))
  simp only [hπo] at hsd hsπ hs0
  have hsinj : ∀ᶠ b in 𝓝 (0 : P), Injective fun j => s j b := by
    refine (eventually_all.2 fun j => eventually_all.2 fun k => ?_).mono
      fun b (hb : ∀ j k, j ≠ k → s j b ≠ s k b) j k hjk => by_contra fun hne => hb j k hne hjk
    by_cases hjk : j = k
    · exact Eventually.of_forall fun b h => absurd hjk h
    have hc : ContinuousAt (fun b => (s j b, s k b)) 0 :=
      ((hsd j).continuousOn.continuousAt (ball_mem_nhds _ (hδ j))).prodMk
        ((hsd k).continuousOn.continuousAt (ball_mem_nhds _ (hδ k)))
    refine (hc.eventually (isClosed_diagonal.isOpen_compl.mem_nhds (x := (s j 0, s k 0)) ?_)).mono
      fun b hb _ => hb
    rw [hs0, hs0]
    exact fun h => hjk (hq (e₀.toEquiv.injective ((hi o).injective h)))
  obtain ⟨R, hR, hRball⟩ := Metric.mem_nhds_iff.1 (hsinj.and ((eventually_all.2 fun j =>
    ball_mem_nhds (0 : P) (hδ j)).and (ball_mem_nhds (0 : P) one_half_pos)))
  have hR1 : ball (0 : P) R ⊆ ball 0 1 := fun b hb =>
    ball_subset_ball (by norm_num) (hRball hb).2.2
  let Bx : Type := {b : ball (0 : P) 1 // (b : P) ∈ ball (0 : P) R}
  let qq : ∀ b : Bx, ι → (B b.1).carrier := fun b j =>
    haveI := hne b.1
    invFun (i b.1) (s j b.1)
  have hqq : ∀ (b : Bx) j, i b.1 (qq b j) = s j b.1 := fun b j => by
    have := hne b.1
    exact invFun_eq ((hi b.1).range_eq.superset (hsπ j _ ((hRball b.2).2.1 j)))
  let b₁ : Bx := ⟨o, by rw [ho]; exact mem_ball_self hR⟩
  have hq₁ : qq b₁ = fun j => e₀.toEquiv (q j) := funext fun j => (hi o).injective <| by
    rw [hqq b₁ j]
    change s j (o : P) = _
    rw [ho, hs0]
  have hqinj : ∀ b : Bx, Injective (qq b) := fun b j k h =>
    (hRball b.2).1 (show s j b.1 = s k b.1 by rw [← hqq, ← hqq, h])
  have hK' : IsCompact (π ⁻¹' closedBall (0 : P) (R / 2)) := by
    refine hK _ (isCompact_closedBall _ _) fun b hb => hR1 ?_
    exact lt_of_le_of_lt hb (half_lt_self hR)
  have : ∀ b : Bx, IsEmpty (Fin (B b.1).nodes) := fun b => by
    rw [hB]; infer_instance
  have : ∀ b : Bx, CompactSpace (B b.1).carrier := fun b => (B b.1).compactSpace
  have : ∀ b : Bx, Nonempty (B b.1).carrier := fun b => hne b.1
  have hmemR : ∀ {p : P}, p ∈ ball (0 : P) (R / 2) → p ∈ ball (0 : P) R := fun hp =>
    ball_subset_ball (half_le_self hR.le) hp
  have hrr : ∀ b : Bx, (b.1 : P) ∈ ball (0 : P) (R / 2) →
      Module.finrank ℂ (polarFunctions (B b₁.1).node (qq b₁)) ≤
        Module.finrank ℂ (polarFunctions (B b.1).node (qq b)) := fun b _ => by
    have h1 := le_finrank_polarFunctions_add_genus (B b.1) (hqinj b)
    have h2 := finrank_polarFunctions_le_of_biholomorph (node := (B o).node) (node' := node) e₀ q
    rw [hq₁]
    change Module.finrank ℂ (polarFunctions (B o).node fun j => e₀.toEquiv (q j)) ≤ _
    omega
  have hf₁ : f ∘ e₀.toEquiv.symm ∈ polarFunctions (B b₁.1).node (qq b₁) := by
    rw [hq₁]
    have hmaps : MapsTo e₀.toEquiv.symm (range fun j => e₀.toEquiv (q j))ᶜ (range q)ᶜ := by
      rintro x hx ⟨j, hj⟩
      exact hx ⟨j, by simp [hj]⟩
    refine ⟨hf.1.comp e₀.mdifferentiable_invFun.mdifferentiableOn hmaps, fun j => ?_, fun j => ?_,
      fun k => isEmptyElim (α := Fin (B b₁.1).nodes) k⟩
    · change f (e₀.toEquiv.symm (e₀.toEquiv (q j))) = 0
      rw [Equiv.symm_apply_apply]
      exact hf.2.1 j
    · set φ := chartAt ℂ (q j)
      obtain ⟨ψ, hψ, hsrc, -, hψe⟩ := Necks.exists_chart_of_injOn
        (u := φ ∘ e₀.toEquiv.symm) (S := e₀.toEquiv.symm ⁻¹' φ.source)
        (φ.open_source.preimage e₀.mdifferentiable_invFun.continuous)
        (fun x hx => ((mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hx).comp x
          (e₀.mdifferentiable_invFun x)).mdifferentiableWithinAt)
        (fun x hx y hy h => e₀.toEquiv.symm.injective (φ.injOn hx hy h))
        ⟨e₀.toEquiv (q j), by simp [φ]⟩
      refine polarFunctions.isBigO_mul_of_coordinate (IsManifold.chart_mem_maximalAtlas _) hψ
        (mem_chart_source ℂ _) (by rw [hsrc]; simp [φ]) ?_
      have ht : Tendsto e₀.toEquiv.symm (𝓝[≠] e₀.toEquiv (q j)) (𝓝[≠] q j) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun x hx h => hx ?_⟩
        · have := e₀.mdifferentiable_invFun.continuous.tendsto (e₀.toEquiv (q j))
          rw [show e₀.invFun (e₀.toEquiv (q j)) = q j from e₀.toEquiv.symm_apply_apply _] at this
          exact this.mono_left nhdsWithin_le_nhds
        · rw [← e₀.toEquiv.apply_symm_apply x]
          exact congrArg e₀.toEquiv h
      refine ((hf.2.2.1 j).comp_tendsto ht).congr' (Eventually.of_forall fun x => ?_)
        EventuallyEq.rfl
      simp [hψe, φ]
  obtain ⟨δ₀, hδ₀, hδ₀R, G, hGpolar, hG₁, hGd, hGN⟩ := exists_family_function
    (pt := fun b : Bx => (b.1 : P))
    (i := fun b : Bx => i b.1) (q := qq) (node := fun b : Bx => (B b.1).node) (s := s)
    (b₀ := (0 : P)) (half_pos hR) hπ hdim (fun x _ => hsurj x) hK'
    (fun j => ⟨(hsd j).mono fun b hb => (hRball (hmemR hb)).2.1 j,
      fun b hb => hsπ j b ((hRball (hmemR hb)).2.1 j)⟩)
    (fun j k h => hq (e₀.toEquiv.injective ((hi o).injective (by rw [← hs0, ← hs0]; exact h))))
    (fun b => ⟨(hi b.1).mdifferentiable, (hi b.1).injective, (hi b.1).immersive,
      (hi b.1).range_eq, hqq b⟩)
    (fun p hp => ⟨⟨⟨p, hR1 (hmemR hp)⟩, hmemR hp⟩, rfl⟩) (b₁ := b₁) ho hrr ⟨_, hf₁⟩
  have hGe : ∀ x, G (i o (e₀.toEquiv x)) = f x := fun x => by
    have h := congrFun hG₁ (e₀.toEquiv x)
    change (G ∘ i o) (e₀.toEquiv x) = f x
    exact h.trans (congrArg f (e₀.toEquiv.symm_apply_apply x))
  refine ⟨G, interior {y | π y ∈ ball (0 : P) δ₀ ∧ ∀ j, y ≠ s j (π y)}, isOpen_interior,
    hGd.mono interior_subset, fun x hx => ?_, hGe, fun j => ?_⟩
  · rw [mem_interior_iff_mem_nhds]
    refine (Eventually.and (hπ.continuous.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (by rw [hπo]; exact mem_ball_self hδ₀))) (eventually_all.2 fun j => ?_))
    have hc : ContinuousAt (fun y => (y, s j (π y))) (i o (e₀.toEquiv x)) :=
      continuousAt_id.prodMk (((hsd j).continuousOn.continuousAt
        (by rw [hπo]; exact ball_mem_nhds _ (hδ j))).comp hπ.continuous.continuousAt)
    refine hc.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds ?_)
    change i o (e₀.toEquiv x) ≠ s j (π (i o (e₀.toEquiv x)))
    rw [hπo, hs0]
    exact fun h => hx ⟨j, (e₀.toEquiv.injective ((hi o).injective h)).symm⟩
  · obtain ⟨Ψ, W, N, hW, hWs, hsW, hsnd, hΨd, hΨd', hzero, hN, hdiv⟩ := hGN j
    have hΨ : IsFibredChart V π 0 (Ψ.restrOpen W hW) :=
      ⟨fun y hy => hsnd y hy.2, hΨd.mono inter_subset_left, hΨd'.mono fun _ hp => hp.1⟩
    set W' := W ∩ π ⁻¹' ball (0 : P) δ₀
    have hW' : IsOpen W' := hW.inter (isOpen_ball.preimage hπ.continuous)
    have hxW : i o (e₀.toEquiv (q j)) ∈ W' :=
      ⟨hs0 j ▸ hsW, by rw [mem_preimage, hπo]; exact mem_ball_self hδ₀⟩
    have hval : ∀ y ∈ W', y = s j (π y) → G y = 0 := fun y hy he => by
      have hp : π y ∈ ball (0 : P) (R / 2) := ball_subset_ball hδ₀R hy.2
      let b : Bx := ⟨⟨π y, hR1 (hmemR hp)⟩, hmemR hp⟩
      have hGb : G ∘ i b.1 ∈ polarFunctions (B b.1).node (qq b) := by
        exact hGpolar b hy.2
      have := hGb.2.1 j
      rwa [comp_apply, hqq, ← he] at this
    obtain ⟨Φ, hΦ, hxΦ, -, hΦF, -⟩ := exists_poleChart (hi := ho ▸ hi o) (x := e₀.toEquiv (q j))
      (F := G) hΨ hW' (fun y hy => ⟨hWs hy.1, hy.1⟩) hxW (fun y hy => hzero y hy.1)
      ((hzero _ hxW.1).2 (by rw [hπo, hs0])) (hN.mono inter_subset_left)
      (fun y hy hne => hdiv y hy.1 hne) hval (by
        rw [← order_comp_biholomorph e₀, show (fun y => G (i o (e₀.toEquiv y))) = f from funext hGe]
        exact hord j)
    exact ⟨Φ, hΦ, hxΦ, fun y hy => by rw [hΦF y hy, inv_inv]⟩

end StableMappingClass.Moduli
