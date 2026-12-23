/-
The value of a relative band germ with a standard loop beside it.
-/
import Canon.Lemmas.Skein.Fibred.LoopShadow
import Canon.Lemmas.Skein.Fibred.StripTwist
import Canon.Lemmas.Skein.RelFibred.HalfTwist
import Canon.Lemmas.Skein.RelFibred.ShadowUnique

/-!
# A standard loop beside a relative band germ

Let `p : W → F` be smoothly fibred with a section over a surface with boundary, and let a
relative band germ `(b, a)` be given together with one more closed germ `c` which near its
centre line is the standard flat annulus of a fibre chart, around the circle of radius `3/2` of
the base chart, such that no centre line of `(b, a)` has a point over this circle.  Then the
shadow diagram of `(b, a)` is the shadow diagram of the system with `c` with a loop removed, the
two systems have the same half-twist number, and so the value of the system with `c` is
`-(A² + A⁻²)` times the value of `(b, a)`.

The germ `c` is put in front of the closed germs: the system with the loop is
`relGerm (Fin.append (fun _ : Fin 1 => c) b) a`.

## Main definitions

* `Skein.RelFibred.loopEmb n m`: the index in the system with one more closed germ in front of
  a germ of the given system.

## Main results

* `Skein.RelFibred.isLoopRemovalOf_of_loop`: the shadow diagram without the loop is the shadow
  diagram with the loop, with a loop removed.
* `Skein.RelFibred.IsHalfTwistNumberOn.eq_of_loop`: the loop does not change the half-twist
  number.
* `Skein.RelFibred.IsValueOn.eq_neg_smul_of_loop`: the value with the loop is `-(A² + A⁻²)`
  times the value without it.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram Diagram

/-! ### The system with one more closed germ -/

/-- The index, in the system with one more closed germ in front, of a germ of a system of `n`
closed germs and `m` rectangles. -/
def loopEmb (n m : ℕ) : Fin (n + m) → Fin (1 + n + m) :=
  Fin.addCases (fun i => Fin.castAdd m (Fin.natAdd 1 i)) fun j => Fin.natAdd (1 + n) j

variable {n m : ℕ}

/-- The index of a closed germ in the system with one more closed germ. -/
@[simp]
theorem loopEmb_castAdd (i : Fin n) :
    loopEmb n m (Fin.castAdd m i) = Fin.castAdd m (Fin.natAdd 1 i) :=
  Fin.addCases_left i

/-- The index of a rectangle in the system with one more closed germ. -/
@[simp]
theorem loopEmb_natAdd (j : Fin m) : loopEmb n m (Fin.natAdd n j) = Fin.natAdd (1 + n) j :=
  Fin.addCases_right j

/-- Different germs have different indices in the system with one more closed germ. -/
theorem loopEmb_injective : Function.Injective (loopEmb n m) := by
  intro x y h
  have hv := congrArg Fin.val h
  induction x using Fin.addCases with
  | left i =>
    induction y using Fin.addCases with
    | left i' =>
      simp only [loopEmb_castAdd, Fin.val_castAdd, Fin.val_natAdd] at hv
      exact congrArg _ (Fin.ext (by omega))
    | right j' =>
      simp only [loopEmb_castAdd, loopEmb_natAdd, Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
  | right j =>
    induction y using Fin.addCases with
    | left i' =>
      simp only [loopEmb_castAdd, loopEmb_natAdd, Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    | right j' =>
      simp only [loopEmb_natAdd, Fin.val_natAdd] at hv
      exact congrArg _ (Fin.ext (by omega))

/-- Every germ of the system with one more closed germ is the new germ or a germ of the given
system. -/
theorem eq_or_exists_loopEmb (x' : Fin (1 + n + m)) :
    x' = Fin.castAdd m (Fin.castAdd n 0) ∨ ∃ x, x' = loopEmb n m x := by
  induction x' using Fin.addCases with
  | left i' =>
    induction i' using Fin.addCases with
    | left i₀ => exact Or.inl (by rw [Fin.fin_one_eq_zero i₀])
    | right i => exact Or.inr ⟨Fin.castAdd m i, (loopEmb_castAdd i).symm⟩
  | right j => exact Or.inr ⟨Fin.natAdd n j, (loopEmb_natAdd j).symm⟩

/-! ### The twist function of one germ -/

section Congr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {N N' : ℕ} {g : Fin N → ℝ × ℝ → M}
  {g' : Fin N' → ℝ × ℝ → M} {x : Fin N} {x' : Fin N'}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The twist function along a centre line depends on the germ of this centre line only. -/
theorem twistDet_congr (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (h : g x = g' x') : twistDet p e g x = twistDet p e g' x' := by
  funext σ
  unfold twistDet
  rw [h]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The sign of a vertical point depends on the germ of its centre line only. -/
theorem twistSign_congr (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → M) (h : g x = g' x') (σ : ℝ) :
    twistSign p e ψ g x σ = twistSign p e ψ g' x' σ := by
  unfold twistSign twistLift
  rw [twistDet_congr p e h, h]

/-- Being vertical at a parameter depends on the germ of the centre line only. -/
theorem isVerticalAt_congr (o : Manifold.Orientation I M) (p : M → F) (h : g x = g' x') (σ : ℝ) :
    IsVerticalAt o p g x σ ↔ IsVerticalAt o p g' x' σ := by
  constructor
  · rintro ⟨e, ψ, hψ, hsrc, h0⟩
    exact ⟨e, ψ, hψ, h ▸ hsrc, by rw [← twistDet_congr p e h]; exact h0⟩
  · rintro ⟨e, ψ, hψ, hsrc, h0⟩
    exact ⟨e, ψ, hψ, h ▸ hsrc, by rw [twistDet_congr p e h]; exact h0⟩

end Congr

variable {W : Type*} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {c : ℝ × ℝ → W}

/-- The germs of the given system in the system with one more closed germ. -/
@[simp]
theorem relGerm_append_loopEmb (c : ℝ × ℝ → W) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W)
    (x : Fin (n + m)) :
    relGerm (Fin.append (fun _ : Fin 1 => c) b) a (loopEmb n m x) = relGerm b a x := by
  induction x using Fin.addCases with
  | left i => rw [loopEmb_castAdd, relGerm_castAdd, relGerm_castAdd, Fin.append_right]
  | right j => rw [loopEmb_natAdd, relGerm_natAdd, relGerm_natAdd]

/-- The new germ of the system with one more closed germ. -/
@[simp]
theorem relGerm_append_zero (c : ℝ × ℝ → W) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) :
    relGerm (Fin.append (fun _ : Fin 1 => c) b) a (Fin.castAdd m (Fin.castAdd n 0)) = c := by
  rw [relGerm_castAdd, Fin.append_left]

/-- The flags of the given system in the system with one more closed germ. -/
@[simp]
theorem relPer_loopEmb (x : Fin (n + m)) : relPer (1 + n) m (loopEmb n m x) = relPer n m x := by
  induction x using Fin.addCases with
  | left i => rw [loopEmb_castAdd, relPer_castAdd, relPer_castAdd]
  | right j => rw [loopEmb_natAdd, relPer_natAdd, relPer_natAdd]

/-- The windows of the given system in the system with one more closed germ. -/
theorem window_loopEmb (x : Fin (n + m)) :
    window (relPer (1 + n) m) (loopEmb n m x) = window (relPer n m) x := by
  rw [window, window, relPer_loopEmb]

/-- The parameters counted once of the given system in the system with one more closed germ. -/
theorem countWindow_loopEmb (x : Fin (n + m)) :
    countWindow (relPer (1 + n) m) (loopEmb n m x) = countWindow (relPer n m) x := by
  rw [countWindow, countWindow, relPer_loopEmb]

/-- Parameters of the given system name the same point in the system with one more closed germ
exactly when they do in the given system. -/
theorem sameParam_loopEmb_iff {x y : Fin (n + m)} {σ σ' : ℝ} :
    SameParam (relPer (1 + n) m) (loopEmb n m x) (loopEmb n m y) σ σ' ↔
      SameParam (relPer n m) x y σ σ' := by
  rw [SameParam, SameParam, relPer_loopEmb, loopEmb_injective.eq_iff]


/-! ### The loop -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ : ℝ}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → W}

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The shadows of the centre lines of the system with a standard loop are the shadows of the
centre lines of the given system together with the circle of radius `3/2` of the base chart. -/
theorem setOf_shadow_append_loop (hψ : IsFibreChart o p e ψ)
    (hloop : ∀ σ, ∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ), c r = ψ (tiltedBand 0 r)) :
    {y | ∃ x, ∃ σ ∈ window (relPer (1 + n) m) x,
        p (relGerm (Fin.append (fun _ : Fin 1 => c) b) a x (σ, 0)) = y} =
      {y | ∃ x, ∃ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) = y} ∪
        e.symm '' Metric.sphere 0 (3 / 2) := by
  have hl : IsLoopGerm o p e ψ 0 (fun i : Fin 0 => i.elim0) c := ⟨hψ, hloop, fun i => i.elim0⟩
  ext y
  constructor
  · rintro ⟨x', σ, hσ, rfl⟩
    rcases eq_or_exists_loopEmb x' with rfl | ⟨x, rfl⟩
    · refine Or.inr ?_
      rw [relGerm_append_zero, ← hl.range_proj_core]
      exact mem_range_self σ
    · rw [window_loopEmb] at hσ
      exact Or.inl ⟨x, σ, hσ, by rw [relGerm_append_loopEmb]⟩
  · rintro (⟨x, σ, hσ, rfl⟩ | hy)
    · exact ⟨loopEmb n m x, σ, by rwa [window_loopEmb], by rw [relGerm_append_loopEmb]⟩
    · rw [← hl.range_proj_core] at hy
      obtain ⟨σ, rfl⟩ := hy
      exact ⟨Fin.castAdd m (Fin.castAdd n 0), σ,
        by rw [window_eq_univ (relPer_castAdd _)]; exact mem_univ _,
        by rw [relGerm_append_zero]⟩

/-- **Removing a standard loop from the shadow diagram.**  Let `c` be a closed germ which near
its centre line is the standard flat annulus of a fibre chart, put in front of the closed germs
of a system `(b, a)` so that the whole is a relative band germ with regular shadows, and let no
centre line of `(b, a)` have a point over the circle of radius `3/2` of the base chart.  Then a
shadow diagram of `(b, a)` is a shadow diagram of the system with `c` with a loop removed: the
circle, which bounds a smooth disc. -/
theorem isLoopRemovalOf_of_loop [T2Space F] (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ) {T : Set F → Prop}
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    (hba : IsRelBandGerm I s χ δ (Fin.append (fun _ : Fin 1 => c) b) a)
    (hreg : IsRegularOverOn o p
      (fun x σ => relGerm (Fin.append (fun _ : Fin 1 => c) b) a x (σ, 0)) (relPer (1 + n) m) univ)
    (hψ : IsFibreChart o p e ψ)
    (hloop : ∀ σ, ∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ), c r = ψ (tiltedBand 0 r))
    (hfree : ∀ x, ∀ σ ∈ window (relPer n m) x,
      p (relGerm b a x (σ, 0)) ∉ e.symm '' Metric.sphere 0 (3 / 2))
    {Bd : Set F} {D D' : SurfaceDiagram Bd}
    (hD : IsShadowDiagramOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) D)
    (hD' : IsShadowDiagramOn o p
      (fun x σ => relGerm (Fin.append (fun _ : Fin 1 => c) b) a x (σ, 0)) (relPer (1 + n) m) D') :
    IsLoopRemovalOf T D' D := by
  have hpc : Continuous p := hps.contMDiff_proj.continuous
  have hl : IsLoopGerm o p e ψ 0 (fun i : Fin 0 => i.elim0) c := ⟨hψ, hloop, fun i => i.elim0⟩
  set S : Set F := e.symm '' Metric.sphere 0 (3 / 2) with hS
  have hcar : D.carrier = {y | ∃ x, ∃ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) = y} :=
    hD.1
  have hcar' : D'.carrier = D.carrier ∪ S := by
    rw [hD'.1, hcar]
    exact setOf_shadow_append_loop hψ hloop
  have hdisj : Disjoint D.carrier S := by
    rw [Set.disjoint_left, hcar]
    rintro y ⟨x, σ, hσ, rfl⟩
    exact hfree x σ hσ
  have hSc : IsClosed S := (hψ.isCompact_symm_image (isCompact_sphere _ _)).isClosed
  have hDc : IsClosed D.carrier := D.isCompact_carrier.isClosed
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
    simp only [Fintype.card_fin]
    exact_mod_cast (by norm_num : 1 < 2)
  have hSconn : IsConnected S :=
    (isConnected_sphere hrank 0 (by norm_num)).image _ hψ.continuous_symm.continuousOn
  obtain ⟨p₁, hp₁⟩ := hSconn.nonempty
  have hp₁' : p₁ ∈ D'.carrier := by
    rw [hcar']
    exact Or.inr hp₁
  -- the circle is a component of the diagram with the loop
  have hcomp : connectedComponentIn D'.carrier p₁ = S := by
    refine Subset.antisymm ?_ (hSconn.isPreconnected.subset_connectedComponentIn hp₁ (by
      rw [hcar']
      exact subset_union_right))
    have hpre : IsPreconnected (connectedComponentIn D'.carrier p₁) :=
      isPreconnected_connectedComponentIn
    have hsub : connectedComponentIn D'.carrier p₁ ⊆ D.carrier ∪ S :=
      hcar' ▸ connectedComponentIn_subset _ _
    intro y hy
    by_contra hyS
    have hyD : y ∈ D.carrier := (hsub hy).resolve_right hyS
    obtain ⟨z, -, hzD, hzS⟩ := isPreconnected_closed_iff.1 hpre D.carrier S hDc hSc hsub
      ⟨y, hy, hyD⟩ ⟨p₁, mem_connectedComponentIn hp₁', hp₁⟩
    exact Set.disjoint_left.1 hdisj hzD hzS
  -- the points of the system with the loop over the circle are the points of the loop
  have hinj : Function.Injective e.symm := by
    intro x x' hxx
    have hx : x ∈ e.target := by rw [hψ.target_eq]; exact mem_univ _
    have hx' : x' ∈ e.target := by rw [hψ.target_eq]; exact mem_univ _
    rw [← e.right_inv hx, ← e.right_inv hx', hxx]
  have hwin : ∀ σ : ℝ, window (relPer (1 + n) m) (Fin.castAdd m (Fin.castAdd n 0)) ∈ 𝓝 σ := by
    intro σ
    rw [window_eq_univ (relPer_castAdd _)]
    exact univ_mem
  -- the diagram with the loop is an arc at the points of the circle
  have harc : ∀ y ∈ S, IsArcAt D'.carrier y := by
    intro y hy
    have hy' := hy
    rw [hS, ← hl.range_proj_core] at hy'
    obtain ⟨σ, rfl⟩ := hy'
    have h1 := hba.isArcAt_shadow hp hpc hreg (hwin σ) (fun x' σ' hσ' hxx => ?_)
    · rw [← hD'.1, relGerm_append_zero] at h1
      exact h1
    · rcases eq_or_exists_loopEmb x' with rfl | ⟨x, rfl⟩
      · rw [relGerm_append_zero, hl.proj_core, hl.proj_core] at hxx
        exact ⟨rfl, Or.inr ⟨relPer_castAdd _,
          exists_int_of_shadowL_tiltedBand_zero_eq (hinj hxx).symm⟩⟩
      · rw [relGerm_append_loopEmb, relGerm_append_zero] at hxx
        rw [window_loopEmb] at hσ'
        exact absurd (hxx ▸ hy) (hfree x σ' hσ')
  -- off the circle the two diagrams agree
  have hover : IsShadowDiagramOnOver o p
      (fun x σ => relGerm (Fin.append (fun _ : Fin 1 => c) b) a x (σ, 0)) (relPer (1 + n) m)
      Sᶜ D := by
    refine ⟨?_, fun e₁ ψ₁ h₁ x' y' σ hσ σ' hσ' heq hsrc hU hne hlt => ?_⟩
    · rw [← hD'.1, hcar', union_inter_distrib_right, inter_compl_self, union_empty]
    · have hnot : ∀ τ : ℝ, p (c (τ, 0)) ∈ S := fun τ => by
        rw [hS, ← hl.range_proj_core]
        exact mem_range_self τ
      beta_reduce at heq hsrc hU hlt ⊢
      rcases eq_or_exists_loopEmb x' with rfl | ⟨x, rfl⟩
      · rw [relGerm_append_zero] at hU
        exact absurd (hnot σ) hU
      rcases eq_or_exists_loopEmb y' with rfl | ⟨y, rfl⟩
      · rw [heq, relGerm_append_zero] at hU
        exact absurd (hnot σ') hU
      simp only [relGerm_append_loopEmb] at heq hsrc hlt
      rw [window_loopEmb] at hσ hσ'
      rw [sameParam_loopEmb_iff] at hne
      rw [relGerm_append_loopEmb c b a x, relGerm_append_loopEmb c b a y]
      exact hD.2 e₁ ψ₁ h₁ x y σ hσ σ' hσ' heq hsrc hne hlt
  have hagree : D'.AgreeOn Sᶜ D :=
    IsShadowDiagramOn.agreeOn_of_forall_eq hp hps hst hba hreg hSc.isOpen_compl
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hD' hover
  refine ⟨p₁, hp₁', ?_, ?_, ?_, ?_⟩
  · rw [hcomp]
    exact hT _ (Surface.BoundsSmoothDisk.of_isSmoothChart_sphere (hp.2 e ψ hψ) (by norm_num) (by
      rw [hψ.target_eq]
      exact subset_univ _))
  · rw [hcomp, Set.disjoint_left]
    intro y hy hcr
    exact not_isCrossingAt_of_isArcAt (harc y hy) _ hcr
  · rw [hcomp, hcar', union_sdiff_right]
    exact hdisj.sdiff_eq_left.symm
  · funext y
    by_cases hy : y ∈ S
    · rw [D.mark_eq y fun hcr => Set.disjoint_left.1 hdisj hcr.mem hy,
        D'.mark_eq y fun hcr => not_isCrossingAt_of_isArcAt (harc y hy) _ hcr]
    · exact (hagree y hy).2.symm

/-! ### The half-twist number -/

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A standard loop in front of a relative band germ is nowhere vertical. -/
theorem not_isVerticalAt_append_zero
    (hba : IsRelBandGerm I s χ δ (Fin.append (fun _ : Fin 1 => c) b) a)
    (hψ : IsFibreChart o p e ψ)
    (hloop : ∀ σ, ∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ), c r = ψ (tiltedBand 0 r)) (σ : ℝ) :
    ¬ IsVerticalAt o p (relGerm (Fin.append (fun _ : Fin 1 => c) b) a)
      (Fin.castAdd m (Fin.castAdd n 0)) σ := by
  rintro ⟨e₁, ψ₁, h₁, hsrc₁, h0⟩
  have hl : IsLoopGerm o p e ψ 0 (fun i : Fin 0 => i.elim0) c := ⟨hψ, hloop, fun i => i.elim0⟩
  have hwin : window (relPer (1 + n) m) (Fin.castAdd m (Fin.castAdd n 0)) ∈ 𝓝 σ := by
    rw [window_eq_univ (relPer_castAdd _)]
    exact univ_mem
  have hsrc : p (relGerm (Fin.append (fun _ : Fin 1 => c) b) a
      (Fin.castAdd m (Fin.castAdd n 0)) (σ, 0)) ∈ e.source := by
    rw [relGerm_append_zero, hl.proj_core]
    exact e.map_target (by rw [hψ.target_eq]; exact mem_univ _)
  have h0' := hba.twistDet_eq_zero h₁ hψ hwin hsrc₁ hsrc h0
  have hev : ∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ), relGerm (Fin.append (fun _ : Fin 1 => c) b) a
      (Fin.castAdd m (Fin.castAdd n 0)) r = ψ (tiltedBand 0 (id r.1, 1 * r.2)) := by
    filter_upwards [hloop σ] with r hr
    rw [relGerm_append_zero, hr, one_mul]
    rfl
  have hd : DifferentiableAt ℝ (tiltedBand 0) (id σ, 0) :=
    (contDiff_tiltedBand_apply 0).differentiable (by simp) _
  rw [hψ.twistDet_eq_of_eventually_eq (θ := id) hd differentiableAt_id hev] at h0'
  simp only [deriv_id, one_mul, id] at h0'
  exact planeDet_fderiv_tiltedBand_ne_zero σ h0'

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- **A standard loop does not change the half-twist number.**  Let `c` be a closed germ which
near its centre line is the standard flat annulus of a fibre chart, put in front of the closed
germs of a system `(b, a)` so that the whole is a relative band germ.  Then the system with `c`
and the system `(b, a)` have the same half-twist number: the loop is nowhere vertical. -/
theorem IsHalfTwistNumberOn.eq_of_loop
    (hba : IsRelBandGerm I s χ δ (Fin.append (fun _ : Fin 1 => c) b) a)
    (hψ : IsFibreChart o p e ψ)
    (hloop : ∀ σ, ∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ), c r = ψ (tiltedBand 0 r)) {h h' : ℤ}
    (hh : IsHalfTwistNumberOn o p (relGerm b a) (relPer n m) h)
    (hh' : IsHalfTwistNumberOn o p (relGerm (Fin.append (fun _ : Fin 1 => c) b) a)
      (relPer (1 + n) m) h') : h = h' := by
  obtain ⟨V, τ, hV, hτ, rfl⟩ := hh
  obtain ⟨V', τ', hV', hτ', rfl⟩ := hh'
  have hvert : ∀ (x : Fin (n + m)) (σ : ℝ),
      IsVerticalAt o p (relGerm (Fin.append (fun _ : Fin 1 => c) b) a) (loopEmb n m x) σ ↔
        IsVerticalAt o p (relGerm b a) x σ := fun x σ =>
    isVerticalAt_congr o p (relGerm_append_loopEmb c b a x) σ
  refine Finset.sum_bij (fun x _ => (loopEmb n m x.1, x.2)) (fun x hx => ?_)
    (fun x _ y _ hxy => ?_) (fun x' hx' => ?_) fun x hx => ?_
  · rw [hV] at hx
    rw [hV']
    exact ⟨by rw [countWindow_loopEmb]; exact hx.1, (hvert x.1 x.2).2 hx.2⟩
  · have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    exact Prod.ext (loopEmb_injective h1) h2
  · rw [hV'] at hx'
    obtain ⟨x', σ⟩ := x'
    rcases eq_or_exists_loopEmb x' with rfl | ⟨x, rfl⟩
    · exact absurd hx'.2 (not_isVerticalAt_append_zero hba hψ hloop σ)
    · refine ⟨(x, σ), ?_, rfl⟩
      rw [hV]
      exact ⟨by rw [← countWindow_loopEmb]; exact hx'.1, (hvert x σ).1 hx'.2⟩
  · have hx₀ := hx
    rw [hV] at hx₀
    obtain ⟨e₁, ψ₁, h₁, hsrc₁, -⟩ := hx₀.2
    have hx' : (loopEmb n m x.1, x.2) ∈ V' := by
      rw [hV']
      exact ⟨by rw [countWindow_loopEmb]; exact hx₀.1, (hvert x.1 x.2).2 hx₀.2⟩
    rw [hτ x hx e₁ ψ₁ h₁ hsrc₁, hτ' _ hx' e₁ ψ₁ h₁ (by rw [relGerm_append_loopEmb]; exact hsrc₁)]
    exact (twistSign_congr p e₁ ψ₁ (relGerm_append_loopEmb c b a x.1) x.2).symm

/-! ### The value -/

/-- **The value of a relative band germ with a standard loop.**  Let `p : W → F` be smoothly
fibred with a section `s`, let the framed points be in standard position, and let `c` be a
closed germ which near its centre line is the standard flat annulus of a fibre chart, put in
front of the closed germs of a system `(b, a)` so that the whole is a relative band germ with
regular shadows.  If no centre line of `(b, a)` has a point over the circle of radius `3/2` of
the base chart, the value of the system with `c` is `-(A² + A⁻²)` times the value of
`(b, a)`. -/
theorem IsValueOn.eq_neg_smul_of_loop [T2Space F] (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ) {R : Type*} [CommRing R]
    {A : Rˣ} {T : Set F → Prop} (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    (hba : IsRelBandGerm I s χ δ (Fin.append (fun _ : Fin 1 => c) b) a)
    (hreg : IsRegularOverOn o p
      (fun x σ => relGerm (Fin.append (fun _ : Fin 1 => c) b) a x (σ, 0)) (relPer (1 + n) m) univ)
    (hψ : IsFibreChart o p e ψ)
    (hloop : ∀ σ, ∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ), c r = ψ (tiltedBand 0 r))
    (hfree : ∀ x, ∀ σ ∈ window (relPer n m) x,
      p (relGerm b a x (σ, 0)) ∉ e.symm '' Metric.sphere 0 (3 / 2))
    {Bd : Set F} {y y' : LoopSkein T R A Bd}
    (hy : IsValueOn R A T o p (relGerm b a) (relPer n m) y)
    (hy' : IsValueOn R A T o p (relGerm (Fin.append (fun _ : Fin 1 => c) b) a)
      (relPer (1 + n) m) y') :
    y' = (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) • y := by
  obtain ⟨D, h, hD, hh, rfl⟩ := hy
  obtain ⟨D', h', hD', hh', rfl⟩ := hy'
  have hrem : IsLoopRemovalOf T D' D :=
    isLoopRemovalOf_of_loop hp hps hst hT hba hreg hψ hloop hfree hD hD'
  obtain rfl : h = h' := hh.eq_of_loop hba hψ hloop hh'
  rw [LoopSkein.mk_eq_of_isLoopRemovalOf T R A hrem, smul_comm]

end Skein.RelFibred
