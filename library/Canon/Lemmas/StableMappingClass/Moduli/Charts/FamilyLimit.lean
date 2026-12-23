/-
Limits of functions with simple poles on a varying model curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarFunctions
import Canon.Lemmas.StableMappingClass.Moduli.Charts.FamilyLimit.Holomorphic

/-!
# Functions with simple poles on a family of model curves

For parameters tending to `w₀` and poles tending to points of the core off the discs, functions
with simple poles that stay bounded on the compact subsets of the core away from the limiting
poles converge along every finer ultrafilter to such a function of the curve at `w₀`, also on the
models.  When a node is smoothed in the family the means on the two sides of the neck are equal,
so the limit has equal values at the two branches.  A normalised family that is unique is
therefore continuous.

## Main results

* `CoverDiscs.IsBoundedFamily.exists_limit`: the limit.
* `CoverDiscs.continuousAt_of_unique`: continuity of normalised functions.
-/

open Set Metric Filter Topology Function TopologicalSpace Real Asymptotics
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C}
variable {α ι : Type*} {w : α → Param F.crit C.nodes n} {hw : ∀ a, ‖w a‖ < 1 / 8}
  {p : α → ι → F.core} {p₀ : ι → F.core} {Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ}
  {w₀ : Param F.crit C.nodes n}

/-- The parameters tend to `w₀` and the poles to distinct points of the core off the closed
discs; the functions have simple poles and equal values at the nodes that are not smoothed, and
they are bounded on each compact subset of the core away from the limiting poles. -/
structure IsBoundedFamily (l : Filter α) (w₀ : Param F.crit C.nodes n) (hw : ∀ a, ‖w a‖ < 1 / 8)
    (p : α → ι → F.core) (p₀ : ι → F.core) (Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ) : Prop where
  tendsto : Tendsto w l (𝓝 w₀)
  tendsto_pole : ∀ j, Tendsto (fun a => p a j) l (𝓝 (p₀ j))
  injective : Injective p₀
  notMem_disc : ∀ (j : ι) (s : Cut F.crit C.nodes),
    (p₀ j : C.carrier) ∉ (F.coord (.inl s)).symm '' closedBall 0 2
  mem : ∀ᶠ a in l, Φ a ∈ polarFunctions (F.node (w a) (hw a))
    (fun j => F.ofCore (w a) (hw a) (p a j))
  bounded : ∀ K : Set F.core, IsCompact K → (∀ j, p₀ j ∉ K) →
    ∃ M, ∀ᶠ a in l, ∀ x ∈ K, ‖Φ a (F.ofCore (w a) (hw a) x)‖ ≤ M

namespace IsBoundedFamily

variable [Finite ι] {u : Ultrafilter α}

/-- Off the poles the functions are holomorphic. -/
theorem mdifferentiableAt_of_mem {a : α}
    (hΦ : Φ a ∈ polarFunctions (F.node (w a) (hw a)) (fun j => F.ofCore (w a) (hw a) (p a j)))
    {P : F.Carrier (w a) (hw a)} (hP : ∀ j, F.ofCore (w a) (hw a) (p a j) ≠ P) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Φ a) P := by
  have := F.riemannSurface_carrier (w a) (hw a)
  exact (hΦ.1 P fun ⟨j, hj⟩ => hP j hj).mdifferentiableAt
    ((finite_range _).isClosed.isOpen_compl.mem_nhds fun ⟨j, hj⟩ => hP j hj)

/-- Off the poles these are families of holomorphic functions. -/
theorem isHolomorphicFamily {l : Filter α} (h : IsBoundedFamily l w₀ hw p p₀ Φ) :
    IsHolomorphicFamily l w₀ hw p p₀ Φ where
  tendsto := h.tendsto
  tendsto_pole := h.tendsto_pole
  notMem_disc := h.notMem_disc
  mdifferentiableAt := h.mem.mono fun _ ha _ hP => mdifferentiableAt_of_mem ha hP
  node_eq := h.mem.mono fun _ ha => ha.2.2.2
  bounded := h.bounded

/-- Near a limiting pole the limit times the coordinate is bounded. -/
theorem isBigO_coreLim (h : IsBoundedFamily (u : Filter α) w₀ hw p p₀ Φ) (j : ι) :
    IsBigO (𝓝[≠] (p₀ j : C.carrier))
      (fun y => (chartAt ℂ (p₀ j : C.carrier) y -
        chartAt ℂ (p₀ j : C.carrier) (p₀ j : C.carrier)) * coreLim u Φ y) (fun _ => (1 : ℂ)) := by
  set e := chartAt ℂ (p₀ j : C.carrier) with he
  have hje : (p₀ j : C.carrier) ∈ e.source := mem_chart_source ℂ _
  set c := e (p₀ j : C.carrier) with hc
  have hU : IsOpen (e.source ∩ ((F.core : Set C.carrier) \
      (range fun i : {i // i ≠ j} => (p₀ i : C.carrier)))) :=
    e.open_source.inter (F.core.isOpen.sdiff (finite_range _).isClosed)
  obtain ⟨r, hr, hrsub⟩ := nhds_basis_closedBall.mem_iff.1
    ((e.isOpen_image_of_subset_source hU inter_subset_left).mem_nhds
      ⟨(p₀ j : C.carrier), ⟨hje, (p₀ j).2, by
        rintro ⟨⟨i, hi⟩, hij⟩
        exact hi (h.injective (Subtype.ext hij))⟩, rfl⟩)
  have hsymm : ∀ z ∈ closedBall c r, z ∈ e.target ∧ e.symm z ∈ F.core ∧
      ∀ i, (p₀ i : C.carrier) = e.symm z → i = j := fun z hz => by
    obtain ⟨y, ⟨hye, hyc, hyp⟩, rfl⟩ := hrsub hz
    rw [e.left_inv hye]
    exact ⟨e.map_source hye, hyc, fun i hi => by_contra fun hne => hyp ⟨⟨i, hne⟩, hi⟩⟩
  set K : Set F.core := Subtype.val ⁻¹' (e.symm '' sphere c r)
  have hsph : sphere c r ⊆ closedBall c r := sphere_subset_closedBall
  have hK : IsCompact K := Topology.IsInducing.subtypeVal.isCompact_preimage'
    ((isCompact_sphere _ _).image_of_continuousOn
      (e.continuousOn_symm.mono fun z hz => (hsymm z (hsph hz)).1))
    (by simpa using image_subset_iff.2 fun z hz => (hsymm z (hsph hz)).2.1)
  have hK₀ : ∀ i, p₀ i ∉ K := fun i ⟨z, hz, hzi⟩ => by
    obtain rfl := (hsymm z (hsph hz)).2.2 i hzi.symm
    rw [← hzi, e.right_inv (hsymm z (hsph hz)).1] at hc
    exact hr.ne' (by rw [← mem_sphere.1 hz, ← hc, dist_self])
  obtain ⟨M, hM⟩ := h.bounded K hK hK₀
  -- the numerators of the family are bounded by their values on the circle
  have hpole : Tendsto (fun a => e (p a j : C.carrier)) (u : Filter α) (𝓝 c) :=
    (e.continuousAt hje).tendsto.comp ((continuous_subtype_val.tendsto _).comp (h.tendsto_pole j))
  have hsrc : ∀ᶠ a in (u : Filter α), (p a j : C.carrier) ∈ e.source :=
    ((continuous_subtype_val.tendsto _).comp (h.tendsto_pole j)).eventually
      (e.open_source.mem_nhds hje)
  set K₂ : Set F.core := Subtype.val ⁻¹' (e.symm '' closedBall c r)
  have hK₂ : IsCompact K₂ := Topology.IsInducing.subtypeVal.isCompact_preimage'
    ((isCompact_closedBall _ _).image_of_continuousOn
      (e.continuousOn_symm.mono fun z hz => (hsymm z hz).1))
    (by simpa using image_subset_iff.2 fun z hz => (hsymm z hz).2.1)
  have hother : ∀ᶠ a in (u : Filter α), ∀ i, i ≠ j → p a i ∉ K₂ := by
    refine eventually_all.2 fun i => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun a hne => absurd hij hne
    · refine ((h.tendsto_pole i).eventually (hK₂.isClosed.isOpen_compl.mem_nhds ?_)).mono
        fun a ha _ => ha
      rintro ⟨z, hz, hzi⟩
      exact hij ((hsymm z hz).2.2 i hzi.symm)
  have hbound : ∀ z ∈ ball c r, z ≠ c →
      ‖(z - c) * coreLim u Φ (e.symm z)‖ ≤ 2 * r * max M 0 := by
    intro z hz hzc
    obtain ⟨hzt, hzcore, hzp⟩ := hsymm z (ball_subset_closedBall hz)
    have hlim : Tendsto (fun a => familyValue Φ a (e.symm z)) (u : Filter α)
        (𝓝 (coreLim u Φ (e.symm z))) := by
      obtain ⟨-, V, hV, hu⟩ := h.isHolomorphicFamily.exists_nhds_coreLim (x := ⟨_, hzcore⟩)
        fun i hi => hzc (by
          obtain rfl := hzp i (congrArg Subtype.val hi)
          rw [← e.right_inv hzt, ← show (p₀ i : C.carrier) = e.symm z from congrArg Subtype.val hi])
      exact ((hu.tendsto_at (mem_of_mem_nhds hV)).congr' (Eventually.of_forall fun a =>
        (familyValue_apply a ⟨e.symm z, hzcore⟩).symm))
    refine le_of_tendsto ((tendsto_const_nhds.sub hpole).mul hlim).norm ?_
    filter_upwards [hM, h.mem, hother, hsrc, hpole (isOpen_ball.mem_nhds (mem_ball_self hr)),
      hpole.eventually_ne (Ne.symm hzc)] with a ha hmem hoth hjs hca hne
    have := F.riemannSurface_carrier (w a) (hw a)
    obtain ⟨E, hE, hEeq⟩ := exists_coreChart (p a j) (IsManifold.chart_mem_maximalAtlas
      (p₀ j : C.carrier)) hjs (w a) (hw a)
    have hEsymm : ∀ v ∈ closedBall c r, ∃ hv : e.symm v ∈ F.core, v ∈ E.target ∧
        E.symm v = F.ofCore (w a) (hw a) ⟨e.symm v, hv⟩ := fun v hv => by
      obtain ⟨h₁, h₂, -⟩ := hsymm v hv
      obtain ⟨h₃, h₄⟩ := hEeq ⟨e.symm v, h₂⟩ (e.map_target h₁)
      rw [show e (e.symm v) = v from e.right_inv h₁] at h₄
      exact ⟨h₂, h₄ ▸ E.map_source h₃, by conv_lhs => rw [← h₄, E.left_inv h₃]⟩
    obtain ⟨hj₁, hj₂⟩ := hEeq (p a j) hjs
    have hunique : ∀ v ∈ closedBall c r, v ≠ e (p a j : C.carrier) →
        E.symm v ∉ range fun i => F.ofCore (w a) (hw a) (p a i) := by
      rintro v hv hvne ⟨i, hi⟩
      obtain ⟨hvc, -, hEv⟩ := hEsymm v hv
      have hvi : p a i = ⟨e.symm v, hvc⟩ :=
        (F.model (w a) (hw a)).inl_injective (hi.trans hEv)
      by_cases hij : i = j
      · subst hij
        exact hvne (by rw [hvi, e.right_inv (hsymm v hv).1])
      · exact hoth i hij ⟨v, hv, by rw [hvi]⟩
    -- on the closed disc the numerator is holomorphic
    have hcball : E (F.ofCore (w a) (hw a) (p a j)) ∈ ball c r := hj₂.symm ▸ hca
    obtain ⟨H, hH, hHeq⟩ := polarFunctions.exists_eq_div hmem hE hj₁ isOpen_ball hcball
      (fun v hv => (hEsymm v (ball_subset_closedBall hv)).2.1)
      (fun v hv hvne => hunique v (ball_subset_closedBall hv) (hj₂ ▸ hvne))
    rw [hj₂] at hHeq
    classical
    set N : ℂ → ℂ := fun v => if v ∈ ball c r then H v
      else (v - e (p a j : C.carrier)) * Φ a (E.symm v) with hN
    have hNval : ∀ v ∈ closedBall c r, v ≠ e (p a j : C.carrier) →
        N v = (v - e (p a j : C.carrier)) * Φ a (E.symm v) := fun v hv hvne => by
      simp only [hN]
      split_ifs with hvb
      · rw [hHeq v hvb hvne, mul_div_cancel₀ _ (sub_ne_zero.2 hvne)]
      · rfl
    have hNd : DiffContOnCl ℂ N (ball c r) := by
      refine ⟨hH.congr fun v hv => if_pos hv, fun v hv => ?_⟩
      have hv' := closure_ball_subset_closedBall hv
      by_cases hvb : v ∈ ball c r
      · refine ((hH.differentiableAt (isOpen_ball.mem_nhds hvb)).continuousAt.congr_of_eventuallyEq
          ?_).continuousWithinAt
        filter_upwards [isOpen_ball.mem_nhds hvb] with y hy using if_pos hy
      · have hvne : v ≠ e (p a j : C.carrier) := fun h0 => hvb (h0 ▸ hca)
        obtain ⟨-, hvt, -⟩ := hEsymm v hv'
        have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Φ a) (E.symm v) :=
          mdifferentiableAt_of_mem hmem fun i hi => hunique v hv' hvne ⟨i, hi⟩
        have hc' : ContinuousAt (fun y => (y - e (p a j : C.carrier)) * Φ a (E.symm y)) v :=
          (continuousAt_id.sub continuousAt_const).mul
            (hd.continuousAt.comp (E.continuousAt_symm hvt))
        refine (hc'.continuousWithinAt (s := closure (ball c r))).congr_of_eventuallyEq ?_
          (hNval v hv' hvne)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_ne_nhds hvne)]
          with y hy hyne using hNval y (closure_ball_subset_closedBall hy) hyne
    have hsphere : ∀ v ∈ frontier (ball c r), ‖N v‖ ≤ 2 * r * max M 0 := by
      rw [frontier_ball c hr.ne']
      intro v hv
      have hvne : v ≠ e (p a j : C.carrier) := fun h0 =>
        (mem_sphere.1 hv).not_lt (by rw [h0]; exact hca)
      obtain ⟨hvc, -, hEv⟩ := hEsymm v (hsph hv)
      rw [hNval v (hsph hv) hvne, hEv, norm_mul]
      refine mul_le_mul ?_ ((ha _ ⟨v, hv, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)
        (by linarith)
      rw [← dist_eq_norm]
      linarith [dist_triangle_right v (e (p a j : C.carrier)) c, mem_sphere.1 hv,
        mem_ball.1 hca]
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hNd hsphere
      (subset_closure hz)
    obtain ⟨hzc', -, hEz⟩ := hEsymm z (ball_subset_closedBall hz)
    rw [hNval z (ball_subset_closedBall hz) hne.symm, hEz] at hle
    rwa [familyValue_apply (x := ⟨_, hzc'⟩)]
  refine IsBigO.of_bound (2 * r * max M 0) ?_
  filter_upwards [nhdsWithin_le_nhds (e.open_source.mem_nhds hje),
    nhdsWithin_le_nhds ((e.continuousAt hje).preimage_mem_nhds (ball_mem_nhds c hr)),
    self_mem_nhdsWithin] with y hy hyb hyne
  have hb := hbound (e y) hyb fun h0 => hyne (e.injOn hy hje h0)
  rw [e.left_inv hy] at hb
  simpa using hb

/-- **Bounded families have limits of the same kind**, uniform on compact subsets of the core
away from the poles and of the models away from their punctures. -/
theorem exists_limit (h : IsBoundedFamily (u : Filter α) w₀ hw p p₀ Φ) (hw₀ : ‖w₀‖ < 1 / 8) :
    ∃ Ψ : F.Carrier w₀ hw₀ → ℂ,
      Ψ ∈ polarFunctions (F.node w₀ hw₀) (fun j => F.ofCore w₀ hw₀ (p₀ j)) ∧
      (∀ K : Set F.core, IsCompact K → (∀ j, p₀ j ∉ K) →
        TendstoUniformlyOn (fun a x => Φ a (F.ofCore (w a) (hw a) x))
          (fun x => Ψ (F.ofCore w₀ hw₀ x)) (u : Filter α) K) ∧
      ∀ (s : Cut F.crit C.nodes), ∀ K ⊆ modelCore w₀ s, IsCompact K →
        TendstoUniformlyOn (fun a z => Φ a (F.modelPoint (w a) (hw a) s z))
          (fun z => Ψ (F.modelPoint w₀ hw₀ s z)) (u : Filter α) K := by
  classical
  have := F.riemannSurface_carrier w₀ hw₀
  have hh := h.isHolomorphicFamily
  refine ⟨limitFun u Φ w₀ hw₀ p₀, ⟨fun P hP => (hh.mdifferentiableAt_limitFun
      fun j hj => hP ⟨j, hj⟩).mdifferentiableWithinAt, fun j => ?_, fun j => ?_, hh.limitFun_node⟩,
    fun K hK hK₀ => hh.tendstoUniformlyOn_limitFun hK hK₀,
    fun s K hKs hK => hh.tendstoUniformlyOn_limitFun_modelPoint hKs hK⟩
  · rw [limitFun_ofCore, if_pos (mem_range_self j)]
  · have hje : (p₀ j : C.carrier) ∈ (chartAt ℂ (p₀ j : C.carrier)).source := mem_chart_source ℂ _
    obtain ⟨E, hE, hEeq⟩ := exists_coreChart (p₀ j) (IsManifold.chart_mem_maximalAtlas
      (p₀ j : C.carrier)) hje w₀ hw₀
    refine polarFunctions.isBigO_mul_of_coordinate (IsManifold.chart_mem_maximalAtlas _) hE
      (mem_chart_source ℂ _) (hEeq _ hje).1 ?_
    have hemb : IsOpenEmbedding (F.ofCore w₀ hw₀) := (F.model w₀ hw₀).isOpenEmbedding_inl
    have hmap : 𝓝[≠] F.ofCore w₀ hw₀ (p₀ j) = map (F.ofCore w₀ hw₀) (𝓝[≠] (p₀ j)) := by
      rw [hemb.toIsEmbedding.map_nhdsWithin_eq, nhdsWithin, nhdsWithin]
      refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left _ (principal_mono.2 ?_))
      · refine le_principal_iff.2 ?_
        filter_upwards [mem_inf_of_left (hemb.isOpen_range.mem_nhds (mem_range_self _)),
          mem_inf_of_right (mem_principal_self _)] with P hP hne
        obtain ⟨y, rfl⟩ := hP
        exact ⟨y, fun hy => hne (by rw [show y = p₀ j from hy]; rfl), rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact fun he => hy (hemb.injective he)
    rw [hmap, isBigO_map]
    have hval : Tendsto (Subtype.val : F.core → C.carrier) (𝓝[≠] (p₀ j))
        (𝓝[≠] (p₀ j : C.carrier)) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_subtype_val.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun y hy hy' => hy (Subtype.ext hy')⟩
    refine ((h.isBigO_coreLim j).comp_tendsto hval).congr' ?_ EventuallyEq.rfl
    have hother : ((range p₀) \ {p₀ j})ᶜ ∈ 𝓝 (p₀ j) :=
      ((finite_range p₀).sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds
      (((chartAt ℂ (p₀ j : C.carrier)).open_source.preimage continuous_subtype_val).mem_nhds hje),
      nhdsWithin_le_nhds hother, self_mem_nhdsWithin] with y hy hy' hne
    simp only [comp_apply]
    rw [(hEeq y hy).2, (hEeq _ hje).2, limitFun_ofCore, if_neg fun hr => hy' ⟨hr, hne⟩]

end IsBoundedFamily

/-- **Unique normalised functions are continuous.**  Let the parameters, the poles and test
points in the core, and the values prescribed at these points, depend continuously on `q`, let
the functions `Φ q` be locally bounded and let there be only one function of the kind at `q₀`
with the prescribed values.  Then the value at a point of the core is continuous in both. -/
theorem continuousAt_of_unique {Q : Type*} [TopologicalSpace Q] [Finite ι] {κ : Type*}
    {v : Q → Param F.crit C.nodes n} {hv : ∀ q, ‖v q‖ < 1 / 8} {P : Q → ι → F.core}
    {y : Q → κ → F.core} {c : Q → κ → ℂ} {Ψ : ∀ q, F.Carrier (v q) (hv q) → ℂ} {q₀ : Q}
    (h : IsBoundedFamily (𝓝 q₀) (v q₀) hv P (P q₀) Ψ)
    (hy : ∀ i, ContinuousAt (fun q => y q i) q₀) (hyP : ∀ i j, P q₀ j ≠ y q₀ i)
    (hc : ∀ i, ContinuousAt (fun q => c q i) q₀)
    (hval : ∀ᶠ q in 𝓝 q₀, ∀ i, Ψ q (F.ofCore (v q) (hv q) (y q i)) = c q i)
    (huniq : ∀ G ∈ polarFunctions (F.node (v q₀) (hv q₀))
        (fun j => F.ofCore (v q₀) (hv q₀) (P q₀ j)),
      (∀ i, G (F.ofCore (v q₀) (hv q₀) (y q₀ i)) = c q₀ i) → G = Ψ q₀)
    {x₀ : F.core} (hx₀ : ∀ j, P q₀ j ≠ x₀) :
    ContinuousAt (fun r : Q × F.core => Ψ r.1 (F.ofCore (v r.1) (hv r.1) r.2)) (q₀, x₀) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun u hu => ?_
  have h₁ : Tendsto Prod.fst (u : Filter (Q × F.core)) (𝓝 q₀) :=
    (continuous_fst.tendsto (q₀, x₀)).mono_left hu
  have h₂ : Tendsto Prod.snd (u : Filter (Q × F.core)) (𝓝 x₀) :=
    (continuous_snd.tendsto (q₀, x₀)).mono_left hu
  have hfam : IsBoundedFamily (u : Filter (Q × F.core)) (v q₀) (fun r => hv r.1)
      (fun r => P r.1) (P q₀) (fun r => Ψ r.1) :=
    ⟨h.tendsto.comp h₁, fun j => (h.tendsto_pole j).comp h₁, h.injective, h.notMem_disc,
      h₁.eventually h.mem, fun K hK hK₀ =>
        let ⟨M, hM⟩ := h.bounded K hK hK₀
        ⟨M, h₁.eventually hM⟩⟩
  obtain ⟨G, hG, hcore, -⟩ := hfam.exists_limit (hv q₀)
  have hpt : ∀ (x : F.core) (z : Q × F.core → F.core), (∀ j, P q₀ j ≠ x) →
      Tendsto z (u : Filter (Q × F.core)) (𝓝 x) →
      Tendsto (fun r : Q × F.core => Ψ r.1 (F.ofCore (v r.1) (hv r.1) (z r)))
        (u : Filter (Q × F.core))
        (𝓝 (G (F.ofCore (v q₀) (hv q₀) x))) := by
    intro x z hx hz
    obtain ⟨K, hKn, hKc, hKsub⟩ : ∃ K, K ∈ 𝓝 x ∧ IsCompact K ∧ K ⊆ (range (P q₀))ᶜ := by
      have : LocallyCompactSpace F.core := ChartedSpace.locallyCompactSpace ℂ F.core
      obtain ⟨K, hK, hsub, hKc⟩ := local_compact_nhds
        ((finite_range (P q₀)).isClosed.isOpen_compl.mem_nhds fun ⟨j, hj⟩ => hx j hj)
      exact ⟨K, hK, hKc, hsub⟩
    have hcont : ContinuousAt (fun x => G (F.ofCore (v q₀) (hv q₀) x)) x := by
      have := F.riemannSurface_carrier (v q₀) (hv q₀)
      have hP : F.ofCore (v q₀) (hv q₀) x ∈
          (range fun j => F.ofCore (v q₀) (hv q₀) (P q₀ j))ᶜ :=
        fun ⟨j, hj⟩ => hx j ((F.model (v q₀) (hv q₀)).inl_injective hj)
      exact ((hG.1.continuousOn.continuousAt
        ((finite_range _).isClosed.isOpen_compl.mem_nhds hP))).comp
        (F.model (v q₀) (hv q₀)).continuous_inl.continuousAt
    exact (hcore K hKc fun j hj => hKsub hj (mem_range_self j)).tendsto_comp
      hcont.continuousWithinAt (tendsto_nhdsWithin_iff.2 ⟨hz, hz hKn⟩)
  obtain rfl : G = Ψ q₀ := huniq G hG fun i => tendsto_nhds_unique
    (hpt _ (fun r => y r.1 i) (fun j => hyP i j) ((hy i).tendsto.comp h₁))
    (((hc i).tendsto.comp h₁).congr' (h₁.eventually (hval.mono fun q hq => (hq i).symm)))
  exact hpt x₀ Prod.snd hx₀ h₂

end CoverDiscs

end StableMappingClass.Moduli
