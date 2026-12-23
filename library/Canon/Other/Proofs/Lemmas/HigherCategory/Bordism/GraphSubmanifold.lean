import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphChart

/-!
# Fibrewise submanifolds given by sections of projections

A set which near each of its points is the set of values of a fibrewise smooth section of a linear
projection onto a subspace is a fibrewise submanifold, tangent to the image of the derivative of
the section. The projection can be chosen to preserve a linear map that is onto on the tangent
space.

## Main results

* `Canon.Bordism.span_tangentConeAt_of_graph`: their tangent spaces.
* `Canon.Bordism.IsFibrewiseSubmanifold.exists_graph_preserving_map`,
  `Canon.Bordism.IsFibrewiseSubmanifold.exists_graph_preserving`: sections keeping a linear map
  or a linear form.
-/

open Set Filter
open scoped ContDiff Topology

namespace Canon.Bordism

universe u

namespace IsSmoothAlongFibres

variable {E F G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {P : Type*} [TopologicalSpace P]
  {U : Set (E × P)} {f : E × P → F}

/-- Maps smooth along fibres pair up. -/
theorem prodMk {g : E × P → G} (hf : IsSmoothAlongFibres f U) (hg : IsSmoothAlongFibres g U) :
    IsSmoothAlongFibres (fun q ↦ (f q, g q)) U :=
  isSmoothAlongFibres_iff_forall.2 fun k ↦
    (hf.contDiffAlongFibres k).prodMk (hg.contDiffAlongFibres k)

/-- A smooth map after a map smooth along fibres. -/
theorem comp_contDiff {g : F → G} (hg : ContDiff ℝ ∞ g) (hf : IsSmoothAlongFibres f U)
    (hU : IsOpen U) : IsSmoothAlongFibres (fun q ↦ g (f q)) U :=
  (IsSmoothAlongFibres.of_contDiff (P := P) (U := univ) hg).comp hf hU isOpen_univ
    (mapsTo_univ _ _)

/-- Maps smooth along fibres near each point of a set are smooth along fibres on it. -/
theorem of_local (hU : ∀ q ∈ U, ∃ W, IsOpen W ∧ q ∈ W ∧ IsSmoothAlongFibres f W) :
    IsSmoothAlongFibres f U := by
  refine ⟨fun q hq ↦ ?_, fun i q hq ↦ ?_⟩
  · obtain ⟨W, -, hqW, hW⟩ := hU q hq
    exact hW.1 q hqW
  · obtain ⟨W, hWo, hqW, hW⟩ := hU q hq
    exact ((hW.2 i).continuousAt (hWo.mem_nhds hqW)).continuousWithinAt

/-- The fibrewise derivative of a section of a linear map is a section of it. -/
theorem fibreDeriv_section (hU : IsOpen U) (hf : IsSmoothAlongFibres f U) (π : F →L[ℝ] G)
    {ι : E →L[ℝ] G} (hsec : ∀ x ∈ U, π (f x) = ι x.1) {q : E × P} (hq : q ∈ U) (v : E) :
    π (Bordism.fibreDeriv f q v) = ι v := by
  have h₁ : HasFDerivAt (fun e ↦ π (f (e, q.2))) (π.comp (Bordism.fibreDeriv f q)) q.1 :=
    π.hasFDerivAt.comp q.1 (hf.hasFDerivAt hq)
  have h₂ : HasFDerivAt (fun e ↦ π (f (e, q.2))) ι q.1 :=
    ι.hasFDerivAt.congr_of_eventuallyEq
      (eventually_of_mem ((hU.preimage (Continuous.prodMk_left q.2)).mem_nhds hq)
        fun e he ↦ hsec (e, q.2) he)
  exact DFunLike.congr_fun (h₁.unique h₂) v

end IsSmoothAlongFibres

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [TopologicalSpace P] {d : ℕ} {S : Set (E × P)}

/-- The chart straightening the values of a section `σ` of a projection `π` onto `T`. -/
noncomputable def graphChart (T : Submodule ℝ E) (π : E →L[ℝ] T) (hπ : ∀ x : T, π x = x)
    (O : Set (T × P)) (hO : IsOpen O) (σ : T × P → E) (hσ : IsSmoothAlongFibres σ O)
    (hsec : ∀ x ∈ O, π (σ x) = x.1) : OpenPartialHomeomorph (E × P) (E × P) where
  toFun q := (q.1 - (σ (π q.1, q.2) - (π q.1 : E)), q.2)
  invFun q := (q.1 + (σ (π q.1, q.2) - (π q.1 : E)), q.2)
  source := {q | (π q.1, q.2) ∈ O}
  target := {q | (π q.1, q.2) ∈ O}
  map_source' q hq := by
    show (π (q.1 - (σ (π q.1, q.2) - (π q.1 : E))), q.2) ∈ O
    rwa [map_sub, map_sub, hsec _ hq, hπ, sub_self, sub_zero]
  map_target' q hq := by
    show (π (q.1 + (σ (π q.1, q.2) - (π q.1 : E))), q.2) ∈ O
    rwa [map_add, map_sub, hsec _ hq, hπ, sub_self, add_zero]
  left_inv' q hq := by
    refine Prod.ext ?_ rfl
    show q.1 - (σ (π q.1, q.2) - (π q.1 : E)) + (σ (π (q.1 - (σ (π q.1, q.2) - (π q.1 : E))), q.2)
      - (π (q.1 - (σ (π q.1, q.2) - (π q.1 : E))) : E)) = q.1
    rw [map_sub, map_sub, hsec _ hq, hπ, sub_self, sub_zero, sub_add_cancel]
  right_inv' q hq := by
    refine Prod.ext ?_ rfl
    show q.1 + (σ (π q.1, q.2) - (π q.1 : E)) - (σ (π (q.1 + (σ (π q.1, q.2) - (π q.1 : E))), q.2)
      - (π (q.1 + (σ (π q.1, q.2) - (π q.1 : E))) : E)) = q.1
    rw [map_add, map_sub, hsec _ hq, hπ, sub_self, add_zero, add_sub_cancel_right]
  open_source := hO.preimage (by fun_prop)
  open_target := hO.preimage (by fun_prop)
  continuousOn_toFun :=
    (continuous_fst.continuousOn.sub
      ((hσ.continuousOn.comp ((π.continuous.comp continuous_fst).prodMk
        continuous_snd).continuousOn fun _ h ↦ h).sub
        (continuous_subtype_val.comp (π.continuous.comp continuous_fst)).continuousOn)).prodMk
        continuous_snd.continuousOn
  continuousOn_invFun :=
    (continuous_fst.continuousOn.add
      ((hσ.continuousOn.comp ((π.continuous.comp continuous_fst).prodMk
        continuous_snd).continuousOn fun _ h ↦ h).sub
        (continuous_subtype_val.comp (π.continuous.comp continuous_fst)).continuousOn)).prodMk
        continuous_snd.continuousOn

section Graph

variable {T : Submodule ℝ E} {π : E →L[ℝ] T} {hπ : ∀ x : T, π x = x} {O : Set (T × P)}
  {hO : IsOpen O} {σ : T × P → E} {hσ : IsSmoothAlongFibres σ O}
  {hsec : ∀ x ∈ O, π (σ x) = x.1}

omit [FiniteDimensional ℝ E] in
theorem isSmoothAlongFibres_graphChart :
    IsSmoothAlongFibres (fun q ↦ (graphChart T π hπ O hO σ hσ hsec q).1)
        (graphChart T π hπ O hO σ hσ hsec).source ∧
      IsSmoothAlongFibres (fun q ↦ ((graphChart T π hπ O hO σ hσ hsec).symm q).1)
        (graphChart T π hπ O hO σ hσ hsec).target := by
  have hs : IsSmoothAlongFibres (fun q : E × P ↦ σ (π q.1, q.2)) {q | (π q.1, q.2) ∈ O} :=
    hσ.comp_right hO π
  have hp : IsSmoothAlongFibres (fun q : E × P ↦ (π q.1 : E)) {q | (π q.1, q.2) ∈ O} :=
    IsSmoothAlongFibres.of_contDiff (g := fun e ↦ (π e : E))
      (T.subtypeL.contDiff.comp π.contDiff)
  have hi : IsSmoothAlongFibres (fun q : E × P ↦ q.1) {q | (π q.1, q.2) ∈ O} :=
    IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id
  have hd := hs.add (hp.comp_left (-ContinuousLinearMap.id ℝ E))
  have h₂ := hi.add hd
  have h₁ := hi.add (hd.comp_left (-ContinuousLinearMap.id ℝ E))
  constructor
  · simpa [graphChart, sub_eq_add_neg, Pi.add_def] using h₁
  · simpa [graphChart, sub_eq_add_neg, Pi.add_def] using h₂

omit [FiniteDimensional ℝ E] in
theorem graphChart_mem_iff {q : E × P} (hq : (π q.1, q.2) ∈ O) :
    (graphChart T π hπ O hO σ hσ hsec q).1 ∈ T ↔ σ (π q.1, q.2) = q.1 := by
  show q.1 - (σ (π q.1, q.2) - (π q.1 : E)) ∈ T ↔ _
  constructor
  · intro h
    have h₀ := congrArg Subtype.val (hπ ⟨_, h⟩)
    simp only [map_sub, hsec _ hq, hπ, sub_self, sub_zero] at h₀
    rw [eq_sub_iff_add_eq, add_sub_cancel] at h₀
    exact h₀
  · intro h
    simp [h, (π q.1).2]

end Graph

/-- The tangent space at a point of a set of values of a section is the image of the derivative
of the section. -/
theorem span_tangentConeAt_of_graph {T : Submodule ℝ E} (π : E →L[ℝ] T) (hπ : ∀ x : T, π x = x)
    {O : Set (T × P)} (hO : IsOpen O) {W : Set (E × P)} (hW : IsOpen W) {σ : T × P → E}
    (hσ : IsSmoothAlongFibres σ O) (hval : ∀ x ∈ O, (σ x, x.2) ∈ S ∧ π (σ x) = x.1)
    (huniq : ∀ q ∈ W, q ∈ S → (π q.1, q.2) ∈ O ∧ σ (π q.1, q.2) = q.1) {p : E × P}
    (hpW : p ∈ W) (hp : p ∈ S) :
    Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1) =
      (fibreDeriv σ (π p.1, p.2)).range := by
  have hsec : ∀ x ∈ O, π (σ x) = x.1 := fun x hx ↦ (hval x hx).2
  obtain ⟨hpO, hpσ⟩ := huniq p hpW hp
  let Φ := (graphChart T π hπ O hO σ hσ hsec).restrOpen W hW
  obtain ⟨hs, hs'⟩ := isSmoothAlongFibres_graphChart (hπ := hπ) (hO := hO) (hσ := hσ)
    (hsec := hsec)
  have h := (span_tangentConeAt_eq_map (Φ := Φ) (L := T) hp ⟨hpO, hpW⟩ (fun q _ ↦ rfl)
    (hs.mono inter_subset_left) (hs'.mono inter_subset_left) fun q hq ↦
      Iff.trans ⟨fun hqS ↦ (huniq q hq.2 hqS).2, fun hq' ↦
        (Prod.ext hq'.symm rfl : q = (σ (π q.1, q.2), q.2)) ▸ (hval _ hq.1).1⟩
        (graphChart_mem_iff (hπ := hπ) (hO := hO) (hσ := hσ) (hsec := hsec) hq.1).symm).1
  rw [h]
  set y := (Φ p).1
  have hΦp : Φ p = (y, p.2) := rfl
  have hy : y = (π p.1 : E) := by
    show p.1 - (σ (π p.1, p.2) - (π p.1 : E)) = _
    rw [hpσ]
    abel
  have hA : fibreDeriv (fun q ↦ (Φ.symm q).1) (Φ p) = ContinuousLinearMap.id ℝ E +
      ((fibreDeriv σ (π p.1, p.2)).comp π - T.subtypeL.comp π) := by
    rw [hΦp]
    refine HasFDerivAt.fderiv ?_
    have hπy : π y = π p.1 := by rw [hy, hπ]
    have h₁ : HasFDerivAt (fun e ↦ σ (π e, p.2)) ((fibreDeriv σ (π p.1, p.2)).comp π) y :=
      HasFDerivAt.comp (g := fun t ↦ σ (t, p.2)) y
        (hπy.symm ▸ hσ.hasFDerivAt hpO : HasFDerivAt (fun t ↦ σ (t, p.2))
          (fibreDeriv σ (π p.1, p.2)) (π y)) π.hasFDerivAt
    exact (hasFDerivAt_id y).add (h₁.sub (T.subtypeL.hasFDerivAt.comp y π.hasFDerivAt))
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨π w, ?_⟩
    show _ = fibreDeriv (fun q ↦ (Φ.symm q).1) (Φ p) w
    rw [hA]
    simp [congrArg Subtype.val (hπ ⟨w, hw⟩)]
  · rintro ⟨w, rfl⟩
    refine ⟨(w : E), w.2, ?_⟩
    show fibreDeriv (fun q ↦ (Φ.symm q).1) (Φ p) (w : E) = _
    rw [hA]
    simp [hπ]

/-- A linear map which is onto on a subspace has a projection onto the subspace preserving it. -/
theorem exists_projection_preserving (T : Submodule ℝ E) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (τ : E →L[ℝ] G) (hτ : ∀ w, ∃ v ∈ T, τ v = w) :
    ∃ π : E →L[ℝ] T, (∀ x : T, π x = x) ∧ ∀ e, τ (π e : E) = τ e := by
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  obtain ⟨f, hf⟩ := LinearMap.exists_rightInverse_of_surjective (τ.toLinearMap.comp T.subtype)
    (LinearMap.range_eq_top.2 fun w ↦ (hτ w).elim fun v hv ↦ ⟨⟨v, hv.1⟩, hv.2⟩)
  let π : E →ₗ[ℝ] T := π₀ + f.comp (τ.toLinearMap - (τ.toLinearMap.comp T.subtype).comp π₀)
  refine ⟨π.toContinuousLinearMap, fun x ↦ ?_, fun e ↦ ?_⟩
  · have : π₀ x = x := DFunLike.congr_fun hπ₀ x
    simp [π, this]
  · have := LinearMap.congr_fun hf (τ e - τ (π₀ e : E))
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.coe_subtype,
      LinearMap.id_apply] at this
    rw [map_sub, Submodule.coe_sub, map_sub] at this
    simp [π, this]

/-- Near a point where a linear map is onto to first order, a fibrewise submanifold consists of
the values of a section preserving that map. -/
theorem IsFibrewiseSubmanifold.exists_graph_preserving_map (hS : IsFibrewiseSubmanifold d S)
    {p : E × P} (hp : p ∈ S) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (τ : E →L[ℝ] G)
    (hτ : ∀ w, ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1), τ v = w) :
    ∃ (T : Submodule ℝ E) (π : E →L[ℝ] T) (O : Set (T × P)) (W : Set (E × P)) (σ : T × P → E),
      Module.finrank ℝ T = d ∧ (∀ x : T, π x = x) ∧ (∀ e, τ (π e : E) = τ e) ∧
        IsOpen O ∧ IsOpen W ∧ p ∈ W ∧ IsSmoothAlongFibres σ O ∧
        (∀ x ∈ O, (σ x, x.2) ∈ S ∧ π (σ x) = x.1) ∧
        ∀ q ∈ W, q ∈ S → (π q.1, q.2) ∈ O ∧ σ (π q.1, q.2) = q.1 := by
  obtain ⟨π, hπ, hπτ⟩ := exists_projection_preserving _ τ hτ
  obtain ⟨O, W, σ, hO, hW, hpW, hσ, hval, huniq⟩ := hS.exists_graph hp rfl π hπ
  exact ⟨_, π, O, W, σ, hS.finrank_span_tangentConeAt hp, hπ, hπτ, hO, hW, hpW, hσ, hval, huniq⟩

/-- Near a point where a linear form is not constant to first order, a fibrewise submanifold
consists of the values of a section preserving that form. -/
theorem IsFibrewiseSubmanifold.exists_graph_preserving (hS : IsFibrewiseSubmanifold d S)
    {p : E × P} (hp : p ∈ S) (τ : E →L[ℝ] ℝ)
    (hτ : ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1), τ v ≠ 0) :
    ∃ (T : Submodule ℝ E) (π : E →L[ℝ] T) (O : Set (T × P)) (W : Set (E × P)) (σ : T × P → E),
      Module.finrank ℝ T = d ∧ (∀ x : T, π x = x) ∧ (∀ e, τ (π e : E) = τ e) ∧
        IsOpen O ∧ IsOpen W ∧ p ∈ W ∧ IsSmoothAlongFibres σ O ∧
        (∀ x ∈ O, (σ x, x.2) ∈ S ∧ π (σ x) = x.1) ∧
        ∀ q ∈ W, q ∈ S → (π q.1, q.2) ∈ O ∧ σ (π q.1, q.2) = q.1 := by
  obtain ⟨v, hv, hτv⟩ := hτ
  exact hS.exists_graph_preserving_map hp τ fun w ↦
    ⟨(w * (τ v)⁻¹) • v, Submodule.smul_mem _ _ hv, by simp [hτv]⟩

end Canon.Bordism
