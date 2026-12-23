import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphChart

/-!
# Gluing fibrewise submanifolds along closed covers of the parameters

A subset of a trivial bundle which is a fibrewise submanifold over each member of a finite closed
cover of the parameter space is a fibrewise submanifold. Near a point, the restrictions to the
members containing its parameter are graphs over one tangent space, so their sections fit together.
-/

open Set Filter
open scoped ContDiff Topology

namespace Canon.Bordism

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Q : Type*} [TopologicalSpace Q] {ι : Type*} [Finite ι]

/-- A map which, over each member of a finite closed cover of the parameters of a product of open
sets, coincides with a map smooth along fibres is smooth along fibres there. -/
theorem IsSmoothAlongFibres.of_closedCover {B : Set E} (hB : IsOpen B) {V : Set Q}
    {C : ι → Set Q} (hC : ∀ j, IsClosed (C j)) (hV : ∀ t ∈ V, ∃ j, t ∈ C j) {f : E × Q → F}
    {g : ∀ j, E × C j → F} (hg : ∀ j, IsSmoothAlongFibres (g j) {x | x.1 ∈ B ∧ x.2.1 ∈ V})
    (hfg : ∀ j (t : C j), t.1 ∈ V → ∀ e ∈ B, f (e, t.1) = g j (e, t)) :
    IsSmoothAlongFibres f (B ×ˢ V) := by
  have hev : ∀ j (t : C j), t.1 ∈ V → ∀ e ∈ B,
      (fun e ↦ f (e, t.1)) =ᶠ[𝓝 e] fun e ↦ g j (e, t) := fun j t ht e he ↦
    eventually_of_mem (hB.mem_nhds he) fun e he ↦ hfg j t ht e he
  refine ⟨fun q hq ↦ ?_, fun i ↦ continuousOn_iff_continuous_domRestrict.2 ?_⟩
  · obtain ⟨j, hj⟩ := hV _ hq.2
    exact ((hg j).1 (q.1, ⟨q.2, hj⟩) hq).congr_of_eventuallyEq (hev j ⟨q.2, hj⟩ hq.2 q.1 hq.1)
  · refine (locallyFinite_of_finite fun j ↦ {q : ↥(B ×ˢ V) | q.1.2 ∈ C j}).continuous
      (iUnion_eq_univ_iff.2 fun q ↦ hV _ q.2.2)
      (fun j ↦ (hC j).preimage (continuous_snd.comp continuous_subtype_val)) fun j ↦
        continuousOn_iff_continuous_domRestrict.2 ?_
    have hmap : Continuous fun x : {q : ↥(B ×ˢ V) | q.1.2 ∈ C j} ↦
        ((x.1.1.1, ⟨x.1.1.2, x.2⟩) : E × C j) :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
    refine (((hg j).2 i).comp_continuous hmap fun x ↦ ⟨x.1.2.1, x.1.2.2⟩).congr fun x ↦ ?_
    exact ((hev j ⟨x.1.1.2, x.2⟩ x.1.2.2 _ x.1.2.1).iteratedFDeriv ℝ i).eq_of_nhds.symm

variable [FiniteDimensional ℝ E] {d : ℕ}

/-- Being a fibrewise submanifold can be checked on the members of a finite closed cover of the
parameter space. -/
theorem IsFibrewiseSubmanifold.of_closedCover {C : ι → Set Q} (hC : ∀ j, IsClosed (C j))
    (hcov : ∀ t, ∃ j, t ∈ C j) {S : Set (E × Q)}
    (hS : ∀ j, IsFibrewiseSubmanifold d
      ((fun x : E × C j ↦ (x.1, (x.2 : Q))) ⁻¹' S)) :
    IsFibrewiseSubmanifold d S := by
  intro p hp
  set T : Submodule ℝ E := Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1)
  obtain ⟨j₀, hj₀⟩ := hcov p.2
  have hTd : Module.finrank ℝ T = d :=
    (hS j₀).finrank_span_tangentConeAt (p := (p.1, ⟨p.2, hj₀⟩)) hp
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  set π : E →L[ℝ] T := π₀.toContinuousLinearMap
  have hπ : ∀ x : T, π x = x := fun x ↦ DFunLike.congr_fun hπ₀ x
  let J := {j : ι // p.2 ∈ C j}
  choose O W σ hO hW hpW hσ hσS hσuniq using fun j : J ↦
    (hS j.1).exists_graph (p := (p.1, ⟨p.2, j.2⟩)) hp (T := T) rfl π hπ
  have hin : ∀ k : ι, Topology.IsInducing fun x : E × C k ↦ (x.1, (x.2 : Q)) := fun k ↦
    (Topology.IsInducing.id (X := E)).prodMap Topology.IsInducing.subtypeVal
  have hinT : ∀ k : ι, Topology.IsInducing fun x : T × C k ↦ (x.1, (x.2 : Q)) := fun k ↦
    (Topology.IsInducing.id (X := T)).prodMap Topology.IsInducing.subtypeVal
  choose W' hW' hWW' using fun j : J ↦ (hin j.1).isOpen_iff.1 (hW j)
  have hpO : ∀ j : J, (π p.1, (⟨p.2, j.2⟩ : C j.1)) ∈ O j ∧
      σ j (π p.1, ⟨p.2, j.2⟩) = p.1 := fun j ↦ hσuniq j _ (hpW j) hp
  have hpW' : ∀ j : J, p ∈ W' j := fun j ↦ (hWW' j).ge (hpW j)
  have hgood : ∀ j : J, ∀ᶠ x in 𝓝 (π p.1, p.2), ∀ h : x.2 ∈ C j.1,
      (x.1, (⟨x.2, h⟩ : C j.1)) ∈ O j ∧ ∀ k : J, (σ j (x.1, ⟨x.2, h⟩), x.2) ∈ W' k := by
    intro j
    have hn : ∀ᶠ y : T × C j.1 in 𝓝 (π p.1, ⟨p.2, j.2⟩),
        y ∈ O j ∧ ∀ k : J, (σ j y, (y.2 : Q)) ∈ W' k := by
      refine ((hO j).eventually_mem (hpO j).1).and (eventually_all.2 fun k ↦ ?_)
      have hc : ContinuousAt (fun y : T × C j.1 ↦ (σ j y, (y.2 : Q))) (π p.1, ⟨p.2, j.2⟩) :=
        ((hσ j).continuousOn.continuousAt ((hO j).mem_nhds (hpO j).1)).prodMk
          (continuous_subtype_val.comp continuous_snd).continuousAt
      refine hc.eventually ((hW' k).mem_nhds ?_)
      show (σ j (π p.1, ⟨p.2, j.2⟩), p.2) ∈ W' k
      rw [(hpO j).2]
      exact hpW' k
    rw [(hinT j.1).nhds_eq_comap, eventually_comap] at hn
    exact hn.mono fun x hx h ↦ hx (x.1, ⟨x.2, h⟩) rfl
  have hout : ∀ᶠ t in 𝓝 p.2, ∀ j, t ∈ C j → p.2 ∈ C j := eventually_all.2 fun j ↦ by
    by_cases hj : p.2 ∈ C j
    · exact Eventually.of_forall fun _ _ ↦ hj
    · exact ((hC j).isOpen_compl.eventually_mem hj).mono fun t ht h ↦ absurd h ht
  obtain ⟨pT, hpT, pQ, hpQ, hpp⟩ :=
    eventually_prod_iff.1 (by rw [← nhds_prod_eq]; exact eventually_all.2 hgood :
      ∀ᶠ x in 𝓝 (π p.1) ×ˢ 𝓝 p.2, ∀ (j : J) (h : x.2 ∈ C j.1),
        (x.1, (⟨x.2, h⟩ : C j.1)) ∈ O j ∧ ∀ k : J, (σ j (x.1, ⟨x.2, h⟩), x.2) ∈ W' k)
  obtain ⟨B, hBT, hB, hpB⟩ := eventually_nhds_iff.1 hpT
  obtain ⟨V, hVQ, hV, hpV⟩ := eventually_nhds_iff.1 (hpQ.and hout)
  have hVJ : ∀ t ∈ V, ∃ j : J, t ∈ C j.1 := fun t ht ↦ by
    obtain ⟨j, hj⟩ := hcov t
    exact ⟨⟨j, (hVQ t ht).2 j hj⟩, hj⟩
  have hdata : ∀ (j : J) (t : C j.1), t.1 ∈ V → ∀ x ∈ B,
      (x, t) ∈ O j ∧ ∀ k : J, (σ j (x, t), t.1) ∈ W' k := fun j t ht x hx ↦
    hpp (hBT x hx) (hVQ t ht).1 j t.2
  classical
  let τ : T × Q → E := fun x ↦
    if h : ∃ j : J, x.2 ∈ C j.1 then σ h.choose (x.1, ⟨x.2, h.choose_spec⟩) else 0
  have hτ : ∀ (j : J) (t : C j.1), t.1 ∈ V → ∀ x ∈ B, τ (x, t.1) = σ j (x, t) := by
    intro j t ht x hx
    have h : ∃ k : J, t.1 ∈ C k.1 := ⟨j, t.2⟩
    obtain ⟨hxj, hxW⟩ := hdata j t ht x hx
    obtain ⟨hmemS, hproj⟩ := hσS j _ hxj
    have hk : (σ j (x, t), (⟨t.1, h.choose_spec⟩ : C h.choose.1)) ∈ W h.choose :=
      (hWW' h.choose).le (hxW h.choose)
    have := (hσuniq h.choose _ hk hmemS).2
    rw [hproj] at this
    simpa [τ, dif_pos h] using this
  have hτsmooth : IsSmoothAlongFibres τ (B ×ˢ V) :=
    IsSmoothAlongFibres.of_closedCover hB (C := fun j : J ↦ C j.1) (fun j ↦ hC j.1) hVJ
      (g := σ) (fun j ↦ (hσ j).mono fun x hx ↦ (hdata j x.2 hx.2 x.1 hx.1).1) hτ
  have hτπ : ∀ x ∈ B, ∀ t ∈ V, π (τ (x, t)) = x ∧ (τ (x, t), t) ∈ S := fun x hx t ht ↦ by
    obtain ⟨j, hj⟩ := hVJ t ht
    rw [hτ j ⟨t, hj⟩ ht x hx]
    obtain ⟨h₁, h₂⟩ := hσS j _ (hdata j ⟨t, hj⟩ ht x hx).1
    exact ⟨h₂, h₁⟩
  let Z : Set (E × Q) := (fun q ↦ (π q.1, q.2)) ⁻¹' (B ×ˢ V)
  have hZ : IsOpen Z := (hB.prod hV).preimage (by fun_prop)
  let g : E × Q → E := fun q ↦ τ (π q.1, q.2) - (π q.1 : E)
  have hgs : IsSmoothAlongFibres g Z := by
    have h₁ : IsSmoothAlongFibres (fun q : E × Q ↦ τ (π q.1, q.2)) Z :=
      hτsmooth.comp_right (hB.prod hV) π
    have h₂ : IsSmoothAlongFibres (fun q : E × Q ↦ -(π q.1 : E)) Z :=
      IsSmoothAlongFibres.of_contDiff (g := fun e ↦ -(π e : E))
        (T.subtypeL.contDiff.comp π.contDiff).neg
    simpa [g, sub_eq_add_neg, Pi.add_def] using h₁.add h₂
  have hπg : ∀ q ∈ Z, π (g q) = 0 := fun q hq ↦ by
    simp only [g, map_sub, (hτπ _ hq.1 _ hq.2).1, hπ, sub_self]
  have hcoe : ∀ q : E × Q, (q ∈ Z) = (π q.1 ∈ B ∧ q.2 ∈ V) := fun q ↦ rfl
  let Φ₀ : OpenPartialHomeomorph (E × Q) (E × Q) :=
    { toFun := fun q ↦ (q.1 - g q, q.2)
      invFun := fun q ↦ (q.1 + g q, q.2)
      source := Z
      target := Z
      map_source' := fun q hq ↦ by
        rw [hcoe] at hq ⊢; simpa [map_sub, hπg q hq] using hq
      map_target' := fun q hq ↦ by
        rw [hcoe] at hq ⊢; simpa [map_add, hπg q hq] using hq
      left_inv' := fun q hq ↦ by
        ext1
        · simp [g, map_sub, hπg q hq]
        · rfl
      right_inv' := fun q hq ↦ by
        ext1
        · simp [g, map_add, hπg q hq]
        · rfl
      open_source := hZ
      open_target := hZ
      continuousOn_toFun :=
        (continuous_fst.continuousOn.sub hgs.continuousOn).prodMk continuous_snd.continuousOn
      continuousOn_invFun :=
        (continuous_fst.continuousOn.add hgs.continuousOn).prodMk continuous_snd.continuousOn }
  have hN : IsOpen (⋂ k : J, W' k) := isOpen_iInter_of_finite hW'
  refine ⟨Φ₀.restrOpen _ hN, T, ⟨⟨hpB, hpV⟩, mem_iInter.2 hpW'⟩, hTd, fun q _ ↦ rfl, ?_, ?_,
    fun q hq ↦ ?_⟩
  · refine IsSmoothAlongFibres.mono ?_ (inter_subset_left (t := ⋂ k : J, W' k))
    have hneg : IsSmoothAlongFibres (fun q ↦ -g q) Z :=
      hgs.comp_left (-ContinuousLinearMap.id ℝ E)
    simpa [Φ₀, sub_eq_add_neg, Pi.add_def] using
      (IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id (U := Z)).add hneg
  · refine IsSmoothAlongFibres.mono ?_ (inter_subset_left (t := Φ₀.symm ⁻¹' _))
    simpa [Φ₀, Pi.add_def] using
      (IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id (U := Z)).add hgs
  · obtain ⟨hqB, hqN⟩ := hq
    obtain ⟨hπτ, hτS⟩ := hτπ _ hqB.1 _ hqB.2
    show q ∈ S ↔ q.1 - g q ∈ T
    constructor
    · intro hqS
      obtain ⟨j, hj⟩ := hVJ _ hqB.2
      have hqW : (q.1, (⟨q.2, hj⟩ : C j.1)) ∈ W j := (hWW' j).le (mem_iInter.1 hqN j)
      have := hτ j ⟨q.2, hj⟩ hqB.2 _ hqB.1
      rw [(hσuniq j _ hqW hqS).2] at this
      simp [g, this]
    · intro hqT
      have h₀ : π (q.1 - g q) = π q.1 := by simp [hπg q hqB]
      have h₁ : q.1 - g q = (π q.1 : E) := by
        conv_rhs => rw [← h₀]
        exact (congrArg Subtype.val (hπ ⟨_, hqT⟩)).symm
      have : q.1 = τ (π q.1, q.2) := by
        rw [sub_eq_iff_eq_add] at h₁
        simpa [g] using h₁
      exact (Prod.ext this rfl : q = (τ (π q.1, q.2), q.2)) ▸ hτS

end Canon.Bordism
