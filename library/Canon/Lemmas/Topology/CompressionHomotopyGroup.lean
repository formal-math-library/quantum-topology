/-
Maps that are highly connected on homotopy groups compress maps of cubes.
-/
import Canon.Lemmas.HomotopyGroup.LoopCurry
import Canon.Lemmas.HomotopyGroup.MappingFiber
import Canon.Lemmas.Topology.VerticalPath

/-!
# Compression from homotopy groups

If a map is injective on the `k`-th homotopy groups and surjective on the `(k + 1)`-st, at every
base point, then its mapping fibres have trivial `k`-th homotopy groups.  So every map of
`(Iᵏ⁺¹, ∂Iᵏ⁺¹)` into the target, lifted on the boundary, is homotopic relative to the boundary to
the image of one that extends the lift.

## Main results

* `FibrewiseMap.homotopic_const_mappingFiber`: the homotopy groups of the mapping fibre.
* `FibrewiseMap.isCompressingAt_succ`: the compression property.
-/

open Topology unitInterval DeltaGeneratedQuillen ContinuousMap

noncomputable section

namespace FibrewiseMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : C(X, Y)} {k : ℕ}

/-- The `k`-th homotopy group of the mapping fibre over `p x₀` is trivial if `p` is injective on the
`k`-th and surjective on the `(k + 1)`-st homotopy groups at `x₀`. -/
theorem homotopic_const_mappingFiber {x₀ : X} (h₁ : Function.Injective (piMap p (x := x₀) rfl k))
    (h₂ : Function.Surjective (piMap p (x := x₀) rfl (k + 1)))
    (δ : GenLoop (Fin k) (p.MappingFiber (p x₀)) (MappingFiber.base p rfl)) :
    GenLoop.Homotopic δ GenLoop.const := by
  -- the projection to `X` is null-homotopic
  let γ : GenLoop (Fin k) X x₀ := ⟨(MappingFiber.proj p).comp δ.1, fun y hy =>
    congrArg (MappingFiber.proj p) (δ.2 y hy)⟩
  have hγ : piMap p rfl k (Quotient.mk' γ) = piMap p rfl k (Quotient.mk' GenLoop.const) :=
    Quotient.sound' ⟨MappingFiber.projHomotopy p rfl δ⟩
  obtain ⟨K⟩ : GenLoop.Homotopic γ GenLoop.const := Quotient.exact' (h₁ hγ)
  -- so the cube is one of loops of `Y`, which come from `X`
  obtain ⟨a, ha⟩ := h₂ (Quotient.mk' (GenLoop.ofLoops (MappingFiber.loopOfNullHomotopy p rfl δ K)))
  obtain ⟨κ, rfl⟩ := Quotient.mk'_surjective a
  let Φ : C(Path x₀ x₀, Path (p x₀) (p x₀)) := ⟨fun q => q.map p.continuous,
    Path.continuous_uncurry_iff.1 (p.continuous.comp continuous_eval)⟩
  have h := GenLoop.toLoops_homotopic (Quotient.exact' ha : GenLoop.Homotopic _ _)
  rw [GenLoop.toLoops_ofLoops] at h
  obtain ⟨H⟩ := h
  exact (show ContinuousMap.HomotopicRel _ _ _ from ⟨MappingFiber.homotopyToLoop p rfl δ K⟩).trans
    ((show ContinuousMap.HomotopicRel _ _ _ from
      ⟨H.symm.compContinuousMap (MappingFiber.ofLoop p rfl)⟩).trans
      ⟨MappingFiber.ofLoopMapHomotopy p rfl Φ (fun _ _ => rfl) (GenLoop.toLoops κ)⟩)

/-- The fibres of the ends of paths that start on the image of `p` have trivial `k`-th homotopy
groups if `p` is injective on the `k`-th and surjective on the `(k + 1)`-st homotopy groups. -/
theorem fibreLoopsTrivial_verticalEnd
    (h₁ : ∀ x, Function.Injective (piMap p (x := x) rfl k))
    (h₂ : ∀ x, Function.Surjective (piMap p (x := x) rfl (k + 1))) :
    FibreLoopsTrivial (verticalEnd p (.const Y ())) k := by
  classical
  intro y e hey γ hγ hpγ
  have hp : IsSerreFibration (verticalEnd p (.const Y ())) :=
    isSerreFibration_verticalEnd (isSerreFibration_const_unit X) (isSerreFibration_const_unit Y)
  have hend : ∀ t, verticalEnd p (.const Y ()) t = t.1.2 1 := fun _ => rfl
  -- the path of `e` is shrunk to its start
  let τ : C(I, VerticalPath p (.const Y ())) :=
    ⟨fun t => ⟨(e.1.1, (e.1.2.comp ⟨fun z : I × I => z.2 * σ z.1,
        continuous_induced_rng.2 ((continuous_subtype_val.comp continuous_snd).mul
          (continuous_subtype_val.comp (continuous_symm.comp continuous_fst)))⟩).curry t), by
        change e.1.2 (0 * σ t) = p e.1.1
        rw [zero_mul, e.2.1], fun _ => rfl⟩,
      (continuous_const.prodMk (ContinuousMap.continuous _)).subtype_mk _⟩
  have hτ : ∀ t u, (τ t).1.2 u = e.1.2 (u * σ t) := fun _ _ => rfl
  have hτ0 : τ 0 = e := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun u => by
    rw [hτ, symm_zero, mul_one]))
  have hpτ : ∀ t, verticalEnd p (.const Y ()) (τ t) = e.1.2 (σ t) := fun t => by
    rw [hend, hτ, one_mul]
  -- the cube moves along it to the fibre over the start
  obtain ⟨G, hG0, hGb, hG⟩ := exists_lift_rel hp k γ (τ.comp .snd)
    (e.1.2.comp ⟨fun z => σ z.2, by fun_prop⟩)
    (fun b => hτ0.trans (hγ b b.2).symm)
    (fun c => by
      change e.1.2 (σ 0) = _
      rw [symm_zero, hpγ, ← hey, hend])
    (fun b t => (hpτ t).symm)
  have hG' : ∀ c t, verticalEnd p (.const Y ()) (G (c, t)) = e.1.2 (σ t) := fun c t =>
    DFunLike.congr_fun hG (c, t)
  -- where it contracts
  let δ : GenLoop (Fin k) (p.MappingFiber (p e.1.1)) (MappingFiber.base p rfl) :=
    ⟨⟨fun c => ⟨(G (c, 1)).1, (G (c, 1)).2.1, by
        rw [← hend, hG', symm_one, e.2.1]⟩,
      (continuous_subtype_val.comp (G.continuous.comp (by fun_prop))).subtype_mk _⟩, fun c hc =>
      Subtype.ext (by
        change (G (c, 1)).1 = _
        rw [hGb ⟨c, hc⟩ 1]
        refine Prod.ext rfl (ContinuousMap.ext fun u => ?_)
        change (τ 1).1.2 u = p e.1.1
        rw [hτ, symm_one, mul_zero, e.2.1])⟩
  obtain ⟨Ψ⟩ := homotopic_const_mappingFiber (h₁ _) (h₂ _) δ
  -- and the contraction moves back
  let L : C(I^(Fin (k + 1)), VerticalPath p (.const Y ())) :=
    ⟨fun w => ⟨(Ψ (w 0, cubeTail w)).1, (Ψ (w 0, cubeTail w)).2.1, fun _ => rfl⟩,
      (continuous_subtype_val.comp (Ψ.continuous.comp ((continuous_apply 0).prodMk
        (continuous_cubeTail k)))).subtype_mk _⟩
  let Φ : (I^(Fin (k + 1))) × I → VerticalPath p (.const Y ()) := fun z =>
    if z.1 0 = 0 then G (cubeTail z.1, σ z.2) else τ (σ z.2)
  have hΦ0 : ∀ z : (I^(Fin (k + 1))) × I, z.1 0 = 0 → Φ z = G (cubeTail z.1, σ z.2) :=
    fun z hz => if_pos hz
  have hΦ1 : ∀ z : (I^(Fin (k + 1))) × I, z.1 0 = 1 ∨ cubeTail z.1 ∈ Cube.boundary (Fin k) →
      Φ z = τ (σ z.2) := fun z hz => by
    by_cases h0 : z.1 0 = 0
    · rw [hΦ0 z h0]
      exact hGb ⟨_, hz.resolve_left fun h1 => zero_ne_one (h0.symm.trans h1)⟩ _
    · exact if_neg h0
  have hc0 : Continuous fun z : (I^(Fin (k + 1))) × I => z.1 0 :=
    (continuous_apply 0).comp continuous_fst
  have hct : Continuous fun z : (I^(Fin (k + 1))) × I => cubeTail z.1 :=
    (continuous_cubeTail k).comp continuous_fst
  have hcσ : Continuous fun z : (I^(Fin (k + 1))) × I => σ z.2 :=
    continuous_symm.comp continuous_snd
  have hΦ : ContinuousOn Φ ({z | z.1 0 = 0} ∪
      ({z | z.1 0 = 1} ∪ {z | cubeTail z.1 ∈ Cube.boundary (Fin k)})) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq hc0 continuous_const)
      ((isClosed_eq hc0 continuous_const).union ((isClosed_boundary k).preimage hct))
    · exact (G.continuous.comp (hct.prodMk hcσ)).continuousOn.congr hΦ0
    · exact (τ.continuous.comp hcσ).continuousOn.congr hΦ1
  have hbd : ∀ w ∈ Cube.boundary (Fin (k + 1)), ∀ t, (w, t) ∈ {z : (I^(Fin (k + 1))) × I |
      z.1 0 = 0} ∪ ({z | z.1 0 = 1} ∪ {z | cubeTail z.1 ∈ Cube.boundary (Fin k)}) := by
    intro w hw t
    rcases (mem_boundary_succ_iff w).1 hw with (h | h) | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  have hτ1 : (τ 1).1 = (MappingFiber.base p rfl : p.MappingFiber (p e.1.1)).1 :=
    Prod.ext rfl (ContinuousMap.ext fun u => by
      rw [hτ, symm_one, mul_zero, e.2.1]
      rfl)
  obtain ⟨M, -, hMb, hM⟩ := exists_lift_rel hp (k + 1) L
    ⟨fun z : Cube.boundary (Fin (k + 1)) × I => Φ (z.1, z.2), hΦ.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun z => hbd _ z.1.2 _⟩
    (e.1.2.comp .snd)
    (fun b => by
      rcases (mem_boundary_succ_iff b.1).1 b.2 with (h | h) | h
      · refine (hΦ0 _ h).trans (Subtype.ext ?_)
        change (G (cubeTail b.1, σ 0)).1 = (Ψ (b.1 0, cubeTail b.1)).1
        rw [h, symm_zero, Ψ.apply_zero]
        rfl
      · refine (hΦ1 _ (Or.inl h)).trans (Subtype.ext ?_)
        change (τ (σ 0)).1 = (Ψ (b.1 0, cubeTail b.1)).1
        rw [h, symm_zero, Ψ.apply_one, hτ1]
        rfl
      · refine (hΦ1 (b.1, 0) (Or.inr h)).trans (Subtype.ext ?_)
        change (τ (σ 0)).1 = (Ψ (b.1 0, cubeTail b.1)).1
        rw [symm_zero, hτ1, Ψ.eq_snd (b.1 0) (x := cubeTail b.1) h]
        rfl)
    (fun w => e.2.1.trans (Ψ (w 0, cubeTail w)).2.2.symm)
    (fun b t => by
      change e.1.2 t = verticalEnd p (.const Y ()) (Φ (b, t))
      rcases (mem_boundary_succ_iff b.1).1 b.2 with (h | h) | h
      · rw [hΦ0 _ h, hG', symm_symm]
      · rw [hΦ1 _ (Or.inl h), hpτ, symm_symm]
      · rw [hΦ1 (b.1, t) (Or.inr h), hpτ, symm_symm])
  have hM' : ∀ u c, cubeCons u c ∈ Cube.boundary (Fin (k + 1)) →
      M (cubeCons u c, 1) = Φ (cubeCons u c, 1) := fun u c hc => hMb ⟨_, hc⟩ 1
  refine ⟨M.comp ⟨fun z => (cubeCons z.2 z.1, 1), ((continuous_cubeCons k).comp
    (continuous_snd.prodMk continuous_fst)).prodMk continuous_const⟩, fun c => ?_, fun c => ?_,
    fun c hc t => ?_, fun z => ?_⟩
  · refine (hM' 0 c ((mem_boundary_succ_iff _).2 (Or.inl (Or.inl rfl)))).trans
      ((hΦ0 _ rfl).trans ?_)
    change G (c, σ 1) = γ c
    rw [symm_one, hG0]
  · refine (hM' 1 c ((mem_boundary_succ_iff _).2 (Or.inl (Or.inr rfl)))).trans
      ((hΦ1 _ (Or.inl rfl)).trans ?_)
    change τ (σ 1) = e
    rw [symm_one, hτ0]
  · refine (hM' t c ((mem_boundary_succ_iff _).2 (Or.inr hc))).trans
      ((hΦ1 (cubeCons t c, 1) (Or.inr hc)).trans ?_)
    change τ (σ 1) = e
    rw [symm_one, hτ0]
  · exact (DFunLike.congr_fun hM (cubeCons z.2 z.1, 1)).trans hey

/-- **Compression from homotopy groups.**  A map that is injective on the `k`-th and surjective on
the `(k + 1)`-st homotopy groups, at every base point, has the compression property for
`(Iᵏ⁺¹, ∂Iᵏ⁺¹)`. -/
theorem isCompressingAt_succ (h₁ : ∀ x, Function.Injective (piMap p (x := x) rfl k))
    (h₂ : ∀ x, Function.Surjective (piMap p (x := x) rfl (k + 1))) :
    IsCompressingAt p (k + 1) := by
  intro f F hF
  have hp : IsSerreFibration (verticalEnd p (.const Y ())) :=
    isSerreFibration_verticalEnd (isSerreFibration_const_unit X) (isSerreFibration_const_unit Y)
  obtain ⟨L, hL, hpL⟩ := exists_lift_of_hasFibreFillers hp
    (hasFibreFillers_succ hp k (fibreLoopsTrivial_verticalEnd h₁ h₂))
    ⟨fun s => ⟨(f s, .const I (p (f s))), rfl, fun _ => rfl⟩,
      (f.continuous.prodMk (continuous_const'.comp (p.comp f).continuous)).subtype_mk _⟩ F hF
  have hLc : Continuous fun z => (L z).1 := continuous_subtype_val.comp L.continuous
  refine ⟨⟨fun z => (L z).1.1, continuous_fst.comp hLc⟩,
    fun b => congrArg (fun z : VerticalPath p (.const Y ()) => z.1.1) (hL b), ⟨{
      toFun := fun z => (L z.2).1.2 z.1
      continuous_toFun := (continuous_snd.comp (hLc.comp continuous_snd)).eval continuous_fst
      map_zero_left := fun z => (L z).2.1
      map_one_left := fun z => DFunLike.congr_fun hpL z
      prop' := fun t z hz => by
        change (L z).1.2 t = p (L z).1.1
        rw [hL ⟨z, hz⟩]
        rfl }⟩⟩

end FibrewiseMap
