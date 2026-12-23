/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.PushFlat
import Canon.Lemmas.Skein.Fibred.PushTwist
import Canon.Lemmas.Skein.Fibred.PushGeneric
import Canon.Lemmas.Skein.Fibred.GermDiffeo
import Canon.Lemmas.Skein.Fibred.Fragmentation

/-!
# General position of band germs by ambient diffeomorphisms

Finitely many band germs in a fibred manifold are carried to regular band germs, with shadows of
the cores in general position and simple vertical points, by the end of one smooth family of
diffeomorphisms of the manifold which starts at the identity.  The family can be taken small, and
it fixes the points over a closed set of the surface near which the germs are regular already.

The proof goes chart by chart.  In one fibre chart the horizontal push with generic small
coefficients, damped by the cube of a function which is positive exactly over the open unit disc
of the base chart minus the closed set, makes the germs regular over this part of the disc and
keeps them regular where they were (the box step).  Finitely many discs cover the shadows of the
cores, and the chain of box steps is run through by one smooth family.

## Main definitions

* `Skein.Fibred.IsBoxStep`: a diffeomorphism is obtained from another one by a box step.

## Main results

* `Skein.Fibred.IsFibreChart.exists_diffeomorph_family_isRegularGermOver_union`: the box step;
* `Skein.Fibred.exists_chain_diffeomorph_isRegularGerm`: general position by a chain of box
  steps, along which regular band germs stay regular;
* `Skein.Fibred.exists_diffeomorph_family_isRegularGerm`: general position by one smooth family
  of diffeomorphisms, relative to a closed set;
* `Skein.Fibred.exists_diffeomorph_family_isRegularGerm'`: the absolute form.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory

noncomputable section

namespace Skein.Fibred

open Reidemeister Reidemeister.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-! ## Regularity of a band germ over a set -/

/-- A band germ which is regular over two sets is regular over their union. -/
theorem IsRegularGermOver.union {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}
    {g : Fin n → ℝ × ℝ → M} {A B : Set F} (hA : IsRegularGermOver o p g A)
    (hB : IsRegularGermOver o p g B) : IsRegularGermOver o p g (A ∪ B) := by
  refine ⟨⟨fun e ψ h i s hs => ?_, fun e ψ h i j s s' hs => ?_, fun i j k s s' s'' hs => ?_⟩,
    fun e ψ h i s hs => ?_⟩
  · rcases hs with hs | hs
    · exact hA.1.1 e ψ h i s hs
    · exact hB.1.1 e ψ h i s hs
  · rcases hs with hs | hs
    · exact hA.1.2.1 e ψ h i j s s' hs
    · exact hB.1.2.1 e ψ h i j s s' hs
  · rcases hs with hs | hs
    · exact hA.1.2.2 i j k s s' s'' hs
    · exact hB.1.2.2 i j k s s' s'' hs
  · rcases hs with hs | hs
    · exact hA.2 e ψ h i s hs
    · exact hB.2 e ψ h i s hs

/-- A band germ which is regular over a set is regular over every subset. -/
theorem IsRegularGermOver.mono {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}
    {g : Fin n → ℝ × ℝ → M} {A B : Set F} (hA : IsRegularGermOver o p g A) (hBA : B ⊆ A) :
    IsRegularGermOver o p g B :=
  ⟨⟨fun e ψ h i s hs => hA.1.1 e ψ h i s (hBA hs),
    fun e ψ h i j s s' hs => hA.1.2.1 e ψ h i j s s' (hBA hs),
    fun i j k s s' s'' hs => hA.1.2.2 i j k s s' s'' (hBA hs)⟩,
    fun e ψ h i s hs => hA.2 e ψ h i s (hBA hs)⟩


/-- A band germ which is regular over a set containing the shadows of its cores is regular. -/
theorem IsRegularGermOver.isRegularGerm {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}
    {g : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g) {S : Set F} (h : IsRegularGermOver o p g S)
    (hS : ∀ i s, p (g i (s, 0)) ∈ S) : IsRegularGerm o p g :=
  ⟨hg, ⟨fun e ψ he i s _ hs => h.1.1 e ψ he i s (hS i s) hs,
    fun e ψ he i j s s' _ => h.1.2.1 e ψ he i j s s' (hS i s),
    fun i j k s s' s'' _ => h.1.2.2 i j k s s' s'' (hS i s)⟩,
    fun e ψ he i s hs => h.2 e ψ he i s (hS i s) hs⟩

/-- A regular band germ is regular over the whole surface. -/
theorem IsRegularGerm.isRegularGermOver_univ {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}
    {g : Fin n → ℝ × ℝ → M} (h : IsRegularGerm o p g) : IsRegularGermOver o p g Set.univ :=
  ⟨h.2.1, fun e ψ he i s _ hs => h.2.2 e ψ he i s hs⟩

/-! ## The box step -/

/-- There is a smooth function of the height with compact support which is `1` near the heights,
in a fibre chart, of all the points of the cores of finitely many band germs which lie over the
closed unit disc of the base chart. -/
theorem IsFibreChart.exists_heightBump [T2Space F] {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsFibred o p) {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {ι : Type*} [Finite ι]
    {n : ι → ℕ} {g : ∀ j, Fin (n j) → ℝ × ℝ → M} (hg : ∀ j, IsBandGerm I (g j)) :
    ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ HasCompactSupport μ ∧
      ∀ j i s, p (g j i (s, 0)) ∈ e.symm '' Metric.closedBall 0 1 →
        ∀ᶠ z in 𝓝 (fibreInv ψ (g j i (s, 0)) 2), μ z = 1 := by
  have hD : IsClosed (e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (hψ.isCompact_symm_image (isCompact_closedBall 0 1)).isClosed
  -- a bound for the heights on each core
  have hbound : ∀ j (i : Fin (n j)), ∃ Z : ℝ, ∀ s,
      p (g j i (s, 0)) ∈ e.symm '' Metric.closedBall 0 1 → |fibreInv ψ (g j i (s, 0)) 2| ≤ Z := by
    intro j i
    have hσ : Continuous fun s : ℝ => g j i (s, 0) :=
      ((hg j).1 i).continuous.comp (continuous_id.prodMk continuous_const)
    have hpσ : Continuous fun s : ℝ => p (g j i (s, 0)) :=
      hp.continuous_comp hσ fun s => (hg j).2.2.2.2 i s
    set A : Set ℝ := Set.Icc (0 : ℝ) 1 ∩
      (fun s : ℝ => p (g j i (s, 0))) ⁻¹' (e.symm '' Metric.closedBall 0 1) with hA
    have hAc : IsCompact A := isCompact_Icc.inter_right (hD.preimage hpσ)
    have hcont : ContinuousOn (fun s : ℝ => fibreInv ψ (g j i (s, 0)) 2) A := by
      intro s hs
      have hsrc : p (g j i (s, 0)) ∈ e.source := by
        obtain ⟨y, -, hy⟩ := hs.2
        have hy' : e.symm y = p (g j i (s, 0)) := hy
        rw [← hy']
        exact e.map_target (by rw [hψ.target_eq]; exact Set.mem_univ _)
      have hr : g j i (s, 0) ∈ Set.range ψ := hψ.mem_range _ ((hg j).2.2.2.2 i s) hsrc
      have h1 : ContinuousAt (fun s : ℝ => fibreInv ψ (g j i (s, 0))) s :=
        ContinuousAt.comp (f := fun s : ℝ => g j i (s, 0)) (hψ.contMDiffAt_fibreInv hr).continuousAt
          hσ.continuousAt
      exact ((EuclideanSpace.proj (2 : Fin 3)).continuous.continuousAt.comp h1).continuousWithinAt
    obtain ⟨Z, hZ⟩ := hAc.exists_bound_of_continuousOn hcont
    refine ⟨Z, fun s hs => ?_⟩
    have hper : Function.Periodic (fun s : ℝ => g j i (s, 0)) 1 := fun s => (hg j).2.1 i s 0
    have hfr : g j i (Int.fract s, 0) = g j i (s, 0) := by
      have h2 := hper.int_mul ⌊s⌋ (Int.fract s)
      simp only [mul_one, Int.fract_add_floor] at h2
      exact h2.symm
    have hmem : Int.fract s ∈ A :=
      ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, by
        show p (g j i (Int.fract s, 0)) ∈ e.symm '' Metric.closedBall 0 1
        rw [hfr]
        exact hs⟩
    have h3 := hZ (Int.fract s) hmem
    simp only [hfr, Real.norm_eq_abs] at h3
    exact h3
  choose Z hZ using hbound
  have hZ1 : ∀ j, ∃ Zj : ℝ, ∀ i : Fin (n j), Z j i ≤ Zj := fun j =>
    ⟨_, fun i => le_ciSup (Set.finite_range (Z j)).bddAbove i⟩
  choose Z' hZ' using hZ1
  obtain ⟨Z₀, hZ₀⟩ : ∃ Z₀ : ℝ, ∀ j, Z' j ≤ Z₀ :=
    ⟨_, fun j => le_ciSup (Set.finite_range Z').bddAbove j⟩
  have hZpos : ∀ j (i : Fin (n j)) s,
      p (g j i (s, 0)) ∈ e.symm '' Metric.closedBall 0 1 → |fibreInv ψ (g j i (s, 0)) 2| ≤ Z₀ :=
    fun j i s hs => (hZ j i s hs).trans ((hZ' j i).trans (hZ₀ j))
  set r : ℝ := |Z₀| + 1 with hr
  have hrpos : 0 < r := by positivity
  let β : ContDiffBump (0 : ℝ) := ⟨r, r + 1, hrpos, by linarith⟩
  refine ⟨β, β.contDiff, β.hasCompactSupport, fun j i s hs => ?_⟩
  have h1 := hZpos j i s hs
  have h2 : fibreInv ψ (g j i (s, 0)) 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    have := le_abs_self Z₀
    linarith
  filter_upwards [Metric.isOpen_ball.mem_nhds h2] with z hz
  exact β.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)


/-- **General position over one more disc, by a family of diffeomorphisms** (the box step).
Let `(e, ψ)` be a fibre chart and `Q` a closed subset of the surface.  For finitely many band
germs `g j` there is a smooth family of diffeomorphisms `φ v` of `M`, starting at the identity,
which moves only points of a compact set `B` of interior points lying over the closed unit disc
of the base chart; the moved points lie over the open unit disc minus `Q` and stay over it; the
diffeomorphisms
`φ v` with `0 ≤ v ≤ 1` map given compact sets `K k` into given open sets `U k` containing them;
and whenever `g j` is regular over a set `R` of the surface, `φ 1 ∘ g j` is regular over `R`
together with the open unit disc minus `Q`. -/
theorem IsFibreChart.exists_diffeomorph_family_isRegularGermOver_union [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {ι : Type*} [Finite ι]
    {n : ι → ℕ} {g : ∀ j, Fin (n j) → ℝ × ℝ → M} (hg : ∀ j, IsBandGerm I (g j))
    {Q : Set F} (hQ : IsClosed Q) {κ : Type*} [Finite κ] {K U : κ → Set M}
    (hK : ∀ k, IsCompact (K k)) (hU : ∀ k, IsOpen (U k)) (hKU : ∀ k, K k ⊆ U k) :
    ∃ (φ : ℝ → M ≃ₘ⟮I, I⟯ M) (B : Set M), IsClosed B ∧
      (∀ x ∈ B, p x ∈ e.symm '' Metric.closedBall 0 1) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => φ q.1 q.2) ∧ (∀ x, φ 0 x = x) ∧
      (∀ v x, φ v x ≠ x → x ∈ B ∧ p x ∈ e.symm '' Metric.ball 0 1 \ Q ∧
        p (φ v x) ∈ e.symm '' Metric.ball 0 1 \ Q) ∧
      (∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ k, φ v '' K k ⊆ U k) ∧
      (∀ j (R : Set F), IsRegularGermOver o p (g j) R →
        IsRegularGermOver o p (fun i q => φ 1 (g j i q))
          (R ∪ (e.symm '' Metric.ball 0 1 \ Q))) ∧
      IsCompact B ∧ ∀ x ∈ B, I.IsInteriorPoint x := by
  classical
  -- the damping function of the shadow: positive exactly over the open disc minus `Q`
  have hsymm : Continuous e.symm := hψ.continuous_symm
  set O' : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1 ∩ e.symm ⁻¹' Qᶜ with hO'
  have hO'open : IsOpen O' := Metric.isOpen_ball.inter (hQ.isOpen_compl.preimage hsymm)
  obtain ⟨f, hfsupp, hf, -⟩ := hO'open.exists_contDiff_support_eq (n := ⊤)
  have hfsupp' : {x | f x ≠ 0} = O' := hfsupp
  have hf1 : ∀ x, f x ≠ 0 → x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun x hx =>
    (hfsupp' ▸ (show x ∈ {x | f x ≠ 0} from hx) : x ∈ O').1
  have hOeq : e.symm '' {x | f x ≠ 0} = e.symm '' Metric.ball 0 1 \ Q := by
    rw [hfsupp']
    ext y
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨⟨x, hx1, rfl⟩, hx2⟩
    · rintro ⟨⟨x, hx1, rfl⟩, hx2⟩
      exact ⟨x, ⟨hx1, hx2⟩, rfl⟩
  obtain ⟨μ, hμ, hμc, hμ1⟩ := hψ.exists_heightBump hp hg
  -- the choice of the coefficients
  have hev1 := hψ.eventually_exists_diffeomorph_pushMap hf hf1 hμ hμc
  have hev2 : ∀ᶠ b in 𝓝 (0 : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)),
      ∀ k, ∀ w ∈ Set.Icc (0 : ℝ) 1, pushMap ψ f μ (w • b) '' K k ⊆ U k :=
    Filter.eventually_all.2 fun k =>
      hψ.eventually_image_pushMap_subset hf hf1 hμ hμc (hK k) (hU k) (hKU k)
  have hae1 : ∀ᵐ b ∂(Measure.addHaar :
      Measure (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2))),
      ∀ j, ∀ Φ : M ≃ₘ⟮I, I⟯ M, (∀ x, Φ x = pushMap ψ f μ b x) →
        IsRegularOver o p (fun i s => Φ (g j i (s, 0))) (e.symm '' {x | f x ≠ 0}) :=
    ae_all_iff.2 fun j => hψ.ae_isRegularOver_pushMap hp (hg j) hf hf1 hμ (hμ1 j) Measure.addHaar
  have hae2 : ∀ᵐ b ∂(Measure.addHaar :
      Measure (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2))),
      ∀ j, ∀ Φ : M ≃ₘ⟮I, I⟯ M, (∀ x, Φ x = pushMap ψ f μ b x) →
        ∀ i s, p (g j i (s, 0)) ∈ e.symm '' {x | f x ≠ 0} →
          twistDet p e (fun i q => Φ (g j i q)) i s = 0 →
          deriv (twistDet p e (fun i q => Φ (g j i q)) i) s ≠ 0 :=
    ae_all_iff.2 fun j => hψ.ae_twistDet_pushMap hp (hg j) hf hf1 hμ (hμ1 j) Measure.addHaar
  obtain ⟨b, ⟨⟨φ, hφsm, hφ⟩, hsmall⟩, hgc, hgt⟩ :=
    exists_and_of_eventually_of_ae Measure.addHaar 0 (hev1.and hev2) (hae1.and hae2)
  have hφ1 : ∀ x, φ 1 x = pushMap ψ f μ b x := fun x => by
    rw [hφ, Real.smoothTransition.one, one_smul]
  have hφ0 : ∀ x, φ 0 x = x := fun x => by
    rw [hφ, Real.smoothTransition.zero, zero_smul]
    exact hψ.pushMap_zero f μ x
  -- the moved points lie over the set where `f` does not vanish, and stay there
  have hmove : ∀ v x, φ v x ≠ x → p x ∈ e.symm '' {y | f y ≠ 0} := by
    intro v x h
    by_contra hcon
    exact h (by rw [hφ]; exact hψ.pushMap_eq_self_of_proj_notMem hcon)
  have hstay : ∀ v x, p x ∈ e.symm '' {y | f y ≠ 0} → p (φ v x) ∈ e.symm '' {y | f y ≠ 0} := by
    intro v x hx
    by_contra hcon
    have h1 : φ v (φ v x) = φ v x := by
      by_contra h2
      exact hcon (hmove v _ h2)
    have h3 : φ v x = x := (φ v).injective h1
    rw [h3] at hcon
    exact hcon hx
  -- the closed set which contains the moved points
  have hBc : IsCompact (ψ '' pushCyl μ) :=
    (isCompact_pushCyl hμc).image hψ.contMDiff.continuous
  refine ⟨φ, ψ '' pushCyl μ, hBc.isClosed, ?_, hφsm, hφ0, ?_, ?_, ?_, hBc, ?_⟩
  · rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
    refine ⟨shadowL q, hq, ?_⟩
    show e.symm (shadowL q) = p (ψ q)
    rw [← hψ.chart_proj q, e.left_inv (hψ.proj_mem_source q)]
  · intro v x hvx
    have hmem := hmove v x hvx
    refine ⟨?_, hOeq ▸ hmem, hOeq ▸ hstay v x hmem⟩
    by_contra hx
    exact hvx (by rw [hφ]; exact hψ.pushMap_of_notMem_image hf1 _ hx)
  · intro v _ k
    rintro _ ⟨x, hx, rfl⟩
    rw [hφ]
    exact hsmall k (Real.smoothTransition v)
      ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩ ⟨x, hx, rfl⟩
  · intro j R hR
    have hgj' : IsBandGerm I fun i q => φ 1 (g j i q) := (hg j).comp_diffeomorph (φ 1)
    have hflat := hR.pushMap_diff hp hψ (hg j) hf hf1 hμ hμc (φ 1) hφ1
    have hcore := hgc j (φ 1) hφ1
    have hO : IsRegularGermOver o p (fun i q => φ 1 (g j i q)) (e.symm '' {x | f x ≠ 0}) := by
      refine isRegularGermOver_of_exists_isFibreChart hp hgj' hcore fun i s hs => ⟨e, ψ, hψ, ?_, ?_⟩
      · obtain ⟨y, -, hy⟩ := hs
        rw [← hy]
        exact e.map_target (by rw [hψ.target_eq]; exact Set.mem_univ _)
      · refine hgt j (φ 1) hφ1 i s ?_
        by_contra hcon
        have h1 : φ 1 (g j i (s, 0)) = g j i (s, 0) := by
          by_contra h2
          exact hcon (hmove 1 _ h2)
        have hs' : p (φ 1 (g j i (s, 0))) ∈ e.symm '' {x | f x ≠ 0} := hs
        rw [h1] at hs'
        exact hcon hs'
    have hun := hflat.union hO
    rw [Set.sdiff_union_self, hOeq] at hun
    exact hun
  · rintro _ ⟨q, -, rfl⟩
    exact hψ.isInteriorPoint q


/-! ## The chain of box steps -/

/-- The diffeomorphism `Θ'` of `M` is obtained from `Θ` by a **box step**: `Θ'` is `Θ` followed
by the end `φ 1` of a smooth family of diffeomorphisms `φ v` of `M` which starts at the
identity, moves only points of a compact set `B` of interior points lying over the closed unit
disc of the base chart of a fibre chart, fixes the points over `Q`, and for `0 ≤ v ≤ 1` maps the
images under `Θ` of the sets `K k` into the sets `U k`. -/
def IsBoxStep (o : Manifold.Orientation I M) (p : M → F) (Q : Set F) {κ : Type*}
    (K U : κ → Set M) (Θ Θ' : M ≃ₘ⟮I, I⟯ M) : Prop :=
  ∃ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → M) (B : Set M) (φ : ℝ → M ≃ₘ⟮I, I⟯ M),
    IsFibreChart o p e ψ ∧ IsClosed B ∧ (∀ x ∈ B, p x ∈ e.symm '' Metric.closedBall 0 1) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => φ q.1 q.2) ∧ (∀ x, φ 0 x = x) ∧
    (∀ v x, φ v x ≠ x → x ∈ B) ∧ (∀ v x, p x ∈ Q → φ v x = x) ∧
    (∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ k, φ v '' (Θ '' K k) ⊆ U k) ∧ (∀ x, Θ' x = φ 1 (Θ x)) ∧
    IsCompact B ∧ ∀ x ∈ B, I.IsInteriorPoint x

/-- The chain of box steps over a finite set of fibre charts: the band germs become regular over
the union of the discs of the charts minus `Q`, together with any set over which they were
regular. -/
theorem exists_chain_of_finset [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsFibred o p) {ι : Type*} [Finite ι] {n : ι → ℕ}
    {g : ∀ j, Fin (n j) → ℝ × ℝ → M} (hg : ∀ j, IsBandGerm I (g j)) {Q : Set F}
    (hQ : IsClosed Q) {κ : Type*} [Finite κ] {K U : κ → Set M} (hK : ∀ k, IsCompact (K k))
    (hU : ∀ k, IsOpen (U k)) (hKU : ∀ k, K k ⊆ U k) (S : Set F) {W : Set F}
    (hreg : ∀ j, IsRegularGermOver o p (g j) W)
    (s : Finset (OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) ×
      (EuclideanSpace ℝ (Fin 3) → M)))
    (hs : ∀ c ∈ s, IsFibreChart o p c.1 c.2 ∧ c.1.symm '' Metric.ball 0 1 \ Q ⊆ S) :
    ∃ (L : ℕ) (Θ : ℕ → M ≃ₘ⟮I, I⟯ M), (∀ x, Θ 0 x = x) ∧
      (∀ m < L, IsBoxStep o p Q K U (Θ m) (Θ (m + 1))) ∧
      (∀ m ≤ L, ∀ k, Θ m '' K k ⊆ U k) ∧
      (∀ m ≤ L, ∀ x, p x ∈ S → p (Θ m x) ∈ S) ∧
      (∀ j, IsRegularGermOver o p (fun i q => Θ L (g j i q))
        (W ∪ ⋃ c ∈ s, c.1.symm '' Metric.ball 0 1 \ Q)) ∧
      ∀ j, IsRegularGermOver o p (g j) Set.univ → ∀ m ≤ L,
        IsRegularGermOver o p (fun i q => Θ m (g j i q)) Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun _ => Diffeomorph.refl I M ∞, fun x => rfl, fun m hm => absurd hm (by omega),
      fun m _ k => ?_, fun m _ x hx => hx, fun j => ?_, fun j hj m _ => hj⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hKU k hx
    · exact (hreg j).mono (by simp)
  | insert c s hcs ih =>
    obtain ⟨L, Θ, hΘ0, hstep, hKm, hSm, hregL, hkeep⟩ :=
      ih fun c' hc' => hs c' (Finset.mem_insert_of_mem hc')
    obtain ⟨hc, hcS⟩ := hs c (Finset.mem_insert_self c s)
    obtain ⟨φ, B, hB, hBp, hφsm, hφ0, hmove, hφK, hφreg, hBcpt, hBint⟩ :=
      hc.exists_diffeomorph_family_isRegularGermOver_union hp
        (g := fun j i q => Θ L (g j i q)) (fun j => (hg j).comp_diffeomorph (Θ L)) hQ
        (K := fun k => Θ L '' K k) (U := U)
        (fun k => (hK k).image (Θ L).continuous) hU (fun k => hKm L le_rfl k)
    set Θ' : ℕ → M ≃ₘ⟮I, I⟯ M := Function.update Θ (L + 1) ((Θ L).trans (φ 1)) with hΘ'
    have hΘ'le : ∀ m ≤ L, Θ' m = Θ m := fun m hm =>
      Function.update_of_ne (by omega) _ _
    have hΘ'L : ∀ x, Θ' (L + 1) x = φ 1 (Θ L x) := fun x => by
      rw [hΘ', Function.update_self]
      rfl
    refine ⟨L + 1, Θ', fun x => by rw [hΘ'le 0 (Nat.zero_le L)]; exact hΘ0 x, fun m hm => ?_,
      fun m hm k => ?_, fun m hm x hx => ?_, fun j => ?_, fun j hj m hm => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm' | rfl
      · rw [hΘ'le m hm'.le, hΘ'le (m + 1) hm']
        exact hstep m hm'
      · rw [hΘ'le m le_rfl]
        refine ⟨c.1, c.2, B, φ, hc, hB, hBp, hφsm, hφ0, fun v x h => (hmove v x h).1,
          fun v x hx => ?_, hφK, hΘ'L, hBcpt, hBint⟩
        by_contra h
        exact (hmove v x h).2.1.2 hx
    · rcases Nat.le_succ_iff.1 hm with hm' | rfl
      · rw [hΘ'le m hm']
        exact hKm m hm' k
      · rintro _ ⟨x, hx, rfl⟩
        rw [hΘ'L]
        exact hφK 1 ⟨zero_le_one, le_rfl⟩ k ⟨Θ L x, ⟨x, hx, rfl⟩, rfl⟩
    · rcases Nat.le_succ_iff.1 hm with hm' | rfl
      · rw [hΘ'le m hm']
        exact hSm m hm' x hx
      · rw [hΘ'L]
        by_cases h : φ 1 (Θ L x) = Θ L x
        · rw [h]
          exact hSm L le_rfl x hx
        · exact hcS (hmove 1 _ h).2.2
    · have h1 := hφreg j _ (hregL j)
      refine IsRegularGermOver.mono (g := fun i q => Θ' (L + 1) (g j i q)) ?_ ?_
        (A := (W ∪ ⋃ c ∈ s, c.1.symm '' Metric.ball 0 1 \ Q) ∪
          (c.1.symm '' Metric.ball 0 1 \ Q))
      · have hfun : (fun i q => Θ' (L + 1) (g j i q)) = fun i q => φ 1 (Θ L (g j i q)) :=
          funext fun i => funext fun q => hΘ'L _
        rw [hfun]
        exact h1
      · rw [Finset.set_biUnion_insert]
        rintro y (hy | hy | hy)
        · exact Or.inl (Or.inl hy)
        · exact Or.inr hy
        · exact Or.inl (Or.inr hy)
    · rcases Nat.le_succ_iff.1 hm with hm' | rfl
      · rw [hΘ'le m hm']
        exact hkeep j hj m hm'
      · have h1 := hφreg j _ (hkeep j hj L le_rfl)
        have hfun : (fun i q => Θ' (L + 1) (g j i q)) = fun i q => φ 1 (Θ L (g j i q)) :=
          funext fun i => funext fun q => hΘ'L _
        rw [hfun]
        exact h1.mono (Set.subset_union_left)


/-- **General position by a chain of box steps.**  Let finitely many band
germs `g j` be regular over a set `W` of the surface which contains the closed set `Q`.  Then
there are diffeomorphisms `Θ 0 = id, Θ 1, …, Θ L` of `M`, each obtained from the preceding one
by a box step which fixes the points over `Q`, such that `Θ L` carries every `g j` to a regular
band germ; every `Θ m` maps given compact sets `K k` into given open sets `U k` containing
them; and a band germ `g j` which is regular stays regular all along the chain. -/
theorem exists_chain_diffeomorph_isRegularGerm [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p) {ι : Type*} [Finite ι]
    {n : ι → ℕ} {g : ∀ j, Fin (n j) → ℝ × ℝ → M} (hg : ∀ j, IsBandGerm I (g j))
    {Q W : Set F} (hQ : IsClosed Q) (hQW : Q ⊆ W) (hreg : ∀ j, IsRegularGermOver o p (g j) W)
    {κ : Type*} [Finite κ] {K U : κ → Set M} (hK : ∀ k, IsCompact (K k))
    (hU : ∀ k, IsOpen (U k)) (hKU : ∀ k, K k ⊆ U k) :
    ∃ (L : ℕ) (Θ : ℕ → M ≃ₘ⟮I, I⟯ M), (∀ x, Θ 0 x = x) ∧
      (∀ m < L, IsBoxStep o p Q K U (Θ m) (Θ (m + 1))) ∧
      (∀ m ≤ L, ∀ k, Θ m '' K k ⊆ U k) ∧
      (∀ j, IsRegularGerm o p fun i q => Θ L (g j i q)) ∧
      ∀ j, IsRegularGerm o p (g j) → ∀ m ≤ L, IsRegularGerm o p fun i q => Θ m (g j i q) := by
  classical
  -- a centred fibre chart at every point of a core
  have hch : ∀ j (i : Fin (n j)) (s : ℝ),
      ∃ c : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 3) → M),
        IsFibreChart o p c.1 c.2 ∧ p (g j i (s, 0)) ∈ c.1.symm '' Metric.ball 0 1 := by
    intro j i s
    obtain ⟨e, ψ, h, hsrc, h0⟩ := hp.exists_isFibreChart_eq_zero ((hg j).2.2.2.2 i s)
    refine ⟨(e, ψ), h, ⟨0, Metric.mem_ball_self one_pos, ?_⟩⟩
    show e.symm 0 = p (g j i (s, 0))
    rw [← h0, e.left_inv hsrc]
  choose c hc hcmem using hch
  -- finitely many of them cover each core
  have hfin : ∀ j (i : Fin (n j)), ∃ t : Finset ℝ, ∀ s : ℝ, ∃ s₀ ∈ t,
      p (g j i (s, 0)) ∈ (c j i s₀).1.symm '' Metric.ball 0 1 := by
    intro j i
    have hσ : Continuous fun s : ℝ => g j i (s, 0) :=
      ((hg j).1 i).continuous.comp (continuous_id.prodMk continuous_const)
    have hpσ : Continuous fun s : ℝ => p (g j i (s, 0)) :=
      hp.continuous_comp hσ fun s => (hg j).2.2.2.2 i s
    have hopen : ∀ s₀, IsOpen ((c j i s₀).1.symm '' Metric.ball 0 1) := fun s₀ =>
      (c j i s₀).1.symm.isOpen_image_of_subset_source Metric.isOpen_ball (by
        rw [OpenPartialHomeomorph.symm_source, (hc j i s₀).target_eq]
        exact Set.subset_univ _)
    obtain ⟨t, -, ht⟩ := isCompact_Icc.elim_nhds_subcover
      (fun s₀ => (fun s : ℝ => p (g j i (s, 0))) ⁻¹' ((c j i s₀).1.symm '' Metric.ball 0 1))
      (fun s₀ _ => ((hopen s₀).preimage hpσ).mem_nhds (hcmem j i s₀))
    refine ⟨t, fun s => ?_⟩
    have hper : Function.Periodic (fun s : ℝ => g j i (s, 0)) 1 := fun s => (hg j).2.1 i s 0
    have hfr : g j i (Int.fract s, 0) = g j i (s, 0) := by
      have h2 := hper.int_mul ⌊s⌋ (Int.fract s)
      simp only [mul_one, Int.fract_add_floor] at h2
      exact h2.symm
    have hmem : Int.fract s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    obtain ⟨s₀, hs₀, hs⟩ := Set.mem_iUnion₂.1 (ht hmem)
    refine ⟨s₀, hs₀, ?_⟩
    have hs' : p (g j i (Int.fract s, 0)) ∈ (c j i s₀).1.symm '' Metric.ball 0 1 := hs
    rwa [hfr] at hs'
  choose t ht using hfin
  -- the finite set of charts
  have : Fintype ι := Fintype.ofFinite ι
  set T : Finset (OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) ×
      (EuclideanSpace ℝ (Fin 3) → M)) :=
    Finset.univ.biUnion fun j => Finset.univ.biUnion fun i => (t j i).image fun s₀ => c j i s₀
    with hT
  set S : Set F := W ∪ ⋃ c' ∈ T, c'.1.symm '' Metric.ball 0 1 \ Q with hS
  have hTc : ∀ c' ∈ T, IsFibreChart o p c'.1 c'.2 ∧ c'.1.symm '' Metric.ball 0 1 \ Q ⊆ S := by
    intro c' hc'
    refine ⟨?_, fun y hy => Or.inr (Set.mem_biUnion hc' hy)⟩
    simp only [hT, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hc'
    obtain ⟨j, i, s₀, -, rfl⟩ := hc'
    exact hc j i s₀
  have hcover : ∀ j i s, p (g j i (s, 0)) ∈ S := by
    intro j i s
    by_cases hQs : p (g j i (s, 0)) ∈ Q
    · exact Or.inl (hQW hQs)
    · obtain ⟨s₀, hs₀, hs⟩ := ht j i s
      refine Or.inr (Set.mem_biUnion (x := c j i s₀) ?_ ⟨hs, hQs⟩)
      simp only [hT, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨j, i, s₀, hs₀, rfl⟩
  obtain ⟨L, Θ, hΘ0, hstep, hKm, hSm, hregL, hkeep⟩ :=
    exists_chain_of_finset hp hg hQ hK hU hKU S hreg T hTc
  refine ⟨L, Θ, hΘ0, hstep, hKm, fun j => ?_, fun j hj m hm => ?_⟩
  · exact (hregL j).isRegularGerm ((hg j).comp_diffeomorph (Θ L)) fun i s =>
      hSm L le_rfl _ (hcover j i s)
  · exact (hkeep j hj.isRegularGermOver_univ m hm).isRegularGerm
      ((hg j).comp_diffeomorph (Θ m)) fun _ _ => Set.mem_univ _


/-! ## One smooth family -/

/-- A chain of box steps is run through by one smooth family of diffeomorphisms: it is the
identity for `v ≤ 0` and the end of the chain for `v ≥ 1`, it fixes the points over `Q`, it maps
the sets `K k` into the sets `U k` at all times, and it moves only points of a compact set of
interior points. -/
theorem exists_family_of_isBoxStep {o : Manifold.Orientation I M} {p : M → F} {Q : Set F}
    {κ : Type*} {K U : κ → Set M} (hKU : ∀ k, K k ⊆ U k) {Θ : ℕ → M ≃ₘ⟮I, I⟯ M}
    (hΘ0 : ∀ x, Θ 0 x = x) (L : ℕ) (hstep : ∀ m < L, IsBoxStep o p Q K U (Θ m) (Θ (m + 1))) :
    ∃ Ψ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Ψ q.1 q.2) ∧
      (∀ v ≤ 0, ∀ x, Ψ v x = x) ∧ (∀ v, 1 ≤ v → ∀ x, Ψ v x = Θ L x) ∧
      (∀ v x, p x ∈ Q → Ψ v x = x) ∧ (∀ v k, Ψ v '' K k ⊆ U k) ∧
      ∃ C : Set M, IsCompact C ∧ (∀ x ∈ C, I.IsInteriorPoint x) ∧ ∀ v x, Ψ v x ≠ x → x ∈ C := by
  induction L with
  | zero =>
    refine ⟨fun _ => Diffeomorph.refl I M ∞, contMDiff_snd, fun v _ x => rfl,
      fun v _ x => (hΘ0 x).symm, fun v x _ => rfl, fun v k => ?_,
      ∅, isCompact_empty, fun x hx => absurd hx (Set.notMem_empty x), fun v x h => absurd rfl h⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hKU k hx
  | succ L ih =>
    obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨQ, hΨK, C, hCc, hCint, hCsupp⟩ :=
      ih fun m hm => hstep m (Nat.lt_succ_of_lt hm)
    obtain ⟨e, ψ, B, φ, -, -, -, hφ, hφ0, hφsupp, hφQ, hφK, hΘ, hBcpt, hBint⟩ :=
      hstep L (Nat.lt_succ_self L)
    have hb : ∀ v : ℝ, Real.smoothTransition (2 * v - 1) ∈ Set.Icc (0 : ℝ) 1 := fun v =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    refine ⟨fun v => (Ψ (2 * v)).trans (φ (Real.smoothTransition (2 * v - 1))), ?_,
      fun v hv x => ?_, fun v hv x => ?_, fun v x hx => ?_, fun v k => ?_,
      C ∪ B, hCc.union hBcpt, fun x hx => hx.elim (hCint x) (hBint x), fun v x hne => ?_⟩
    · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
          fun q : ℝ × M => (Real.smoothTransition (2 * q.1 - 1), Ψ (2 * q.1) q.2) := by
        refine ContMDiff.prodMk ?_ ?_
        · have h2 : ContDiff ℝ ∞ fun v : ℝ => Real.smoothTransition (2 * v - 1) :=
            Real.smoothTransition.contDiff.comp
              ((contDiff_const.mul contDiff_id).sub contDiff_const)
          exact h2.contMDiff.comp contMDiff_fst
        · have h3 : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
              fun q : ℝ × M => (2 * q.1, q.2) := by
            refine ContMDiff.prodMk ?_ contMDiff_snd
            have h4 : ContDiff ℝ ∞ fun v : ℝ => 2 * v := contDiff_const.mul contDiff_id
            exact h4.contMDiff.comp contMDiff_fst
          exact hΨ.comp h3
      exact hφ.comp h1
    · show φ (Real.smoothTransition (2 * v - 1)) (Ψ (2 * v) x) = x
      rw [hΨ0 (2 * v) (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith), hφ0]
    · show φ (Real.smoothTransition (2 * v - 1)) (Ψ (2 * v) x) = Θ (L + 1) x
      rw [hΨ1 (2 * v) (by linarith), Real.smoothTransition.one_of_one_le (by linarith), hΘ]
    · show φ (Real.smoothTransition (2 * v - 1)) (Ψ (2 * v) x) = x
      rw [hΨQ (2 * v) x hx, hφQ _ x hx]
    · rintro _ ⟨x, hx, rfl⟩
      show φ (Real.smoothTransition (2 * v - 1)) (Ψ (2 * v) x) ∈ U k
      rcases le_total (2 * v) 1 with hv | hv
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith), hφ0]
        exact hΨK (2 * v) k ⟨x, hx, rfl⟩
      · rw [hΨ1 (2 * v) hv]
        exact hφK _ (hb v) k ⟨Θ L x, ⟨x, hx, rfl⟩, rfl⟩
    · have hne' : φ (Real.smoothTransition (2 * v - 1)) (Ψ (2 * v) x) ≠ x := hne
      by_cases h : Ψ (2 * v) x = x
      · rw [h] at hne'
        exact Or.inr (hφsupp _ x hne')
      · exact Or.inl (hCsupp (2 * v) x h)

variable [ChartedSpace (EuclideanHalfSpace 2) F]

/-- **General position by ambient diffeomorphisms, relative form.**  For finitely many band
germs which are regular over an open set `W` of the surface containing the closed set `Q` there
is a smooth family of diffeomorphisms `Ψ v` of `M`, starting at the identity and fixing every
point over `Q`, such that `Ψ 1` carries each of them to a regular band germ; the diffeomorphisms
can be taken so small that they map given compact sets `K k` into given open sets `U k`
containing them, and they move only points of a compact set of interior points. -/
theorem exists_diffeomorph_family_isRegularGerm [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsSmoothlyFibred o p) {ι : Type*} [Finite ι]
    {n : ι → ℕ} {g : ∀ j, Fin (n j) → ℝ × ℝ → M} (hg : ∀ j, IsBandGerm I (g j))
    {Q W : Set F} (hQ : IsClosed Q) (_hW : IsOpen W) (hQW : Q ⊆ W)
    (hreg : ∀ j, IsRegularGermOver o p (g j) W)
    {κ : Type*} [Finite κ] {K U : κ → Set M} (hK : ∀ k, IsCompact (K k))
    (hU : ∀ k, IsOpen (U k)) (hKU : ∀ k, K k ⊆ U k) :
    ∃ Ψ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Ψ q.1 q.2) ∧
      (∀ x, Ψ 0 x = x) ∧ (∀ v x, p x ∈ Q → Ψ v x = x) ∧
      (∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ k, Ψ v '' K k ⊆ U k) ∧
      (∀ j, IsRegularGerm o p fun i q => Ψ 1 (g j i q)) ∧
      ∃ C : Set M, IsCompact C ∧ (∀ x ∈ C, I.IsInteriorPoint x) ∧ ∀ v x, Ψ v x ≠ x → x ∈ C := by
  obtain ⟨L, Θ, hΘ0, hstep, -, hregL, -⟩ :=
    exists_chain_diffeomorph_isRegularGerm hp.1 hg hQ hQW hreg hK hU hKU
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨQ, hΨK, hC⟩ := exists_family_of_isBoxStep hKU hΘ0 L hstep
  refine ⟨Ψ, hΨ, hΨ0 0 le_rfl, hΨQ, fun v _ k => hΨK v k, fun j => ?_, hC⟩
  have hfun : (fun i q => Ψ 1 (g j i q)) = fun i q => Θ L (g j i q) :=
    funext fun i => funext fun q => hΨ1 1 le_rfl _
  rw [hfun]
  exact hregL j

/-- **General position by ambient diffeomorphisms.**  Finitely many band germs are carried to
regular band germs by the end of one smooth family of diffeomorphisms of `M` starting at the
identity. -/
theorem exists_diffeomorph_family_isRegularGerm' [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsSmoothlyFibred o p) {ι : Type*} [Finite ι]
    {n : ι → ℕ} {g : ∀ j, Fin (n j) → ℝ × ℝ → M} (hg : ∀ j, IsBandGerm I (g j)) :
    ∃ Ψ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Ψ q.1 q.2) ∧
      (∀ x, Ψ 0 x = x) ∧ ∀ j, IsRegularGerm o p fun i q => Ψ 1 (g j i q) := by
  obtain ⟨Ψ, hΨ, h0, -, -, hreg, -⟩ := exists_diffeomorph_family_isRegularGerm hp hg
    (Q := ∅) (W := ∅) isClosed_empty isOpen_empty le_rfl
    (fun j => isRegularGermOver_empty o p (g j)) (κ := Empty)
    (K := fun k => k.elim) (U := fun k => k.elim) (fun k => k.elim) (fun k => k.elim)
    (fun k => k.elim)
  exact ⟨Ψ, hΨ, h0, hreg⟩

end Skein.Fibred
