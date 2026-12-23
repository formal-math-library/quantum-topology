/-
The families of tuples of series given by the functions of a nodal curve on its smoothings.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.NodeFunctions
import Canon.Lemmas.ConformalBlock.Factorisation.NodeForms
import Canon.Lemmas.ConformalBlock.Finiteness.GlobalTails
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.Convergence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.Monomials
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.SeriesConverse

/-!
# The functions of the smoothed curves as families

The points are two branches `some none`, `none` and others indexed by `ι`.  The series across the
node, read at the other points, are families of tuples of Laurent series with coefficients analytic
in the parameter.  At zero they are the functions of the nodal curve, at small non-zero values
all the functions which agree across the node, and they reach every monomial up to poles of
bounded order.

## Main definitions

* `FarTopology.ConformalBlocks.nodalFamilies`.

## Main results

* `FarTopology.ConformalBlocks.mem_nodeTuples_sup_one_iff`: the functions of the nodal curve.
* `FarTopology.ConformalBlocks.exists_nodalFamilies`: the three properties of the families.
* `FarTopology.ConformalBlocks.familyRelations_nodalFamilies_zero`: the relations at zero.
-/

open Set Filter Metric CFT CFT.Propagation
open scoped Manifold ContDiff Topology TensorProduct

noncomputable section

namespace FarTopology.ConformalBlocks

attribute [local instance] parameterCommRing

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {ι : Type*}
  (Q : InsertionData X (Option (Option ι)))

/-- The families of the sums of series across the node, read at the points other than the
branches. -/
def nodalFamilies (r S r₀ : ℝ) : Set (seriesFamilies (analyticFunctions r₀) ι) :=
  {c | ∃ u, IsNodalSeries Q (some none) none r S u ∧
    ∀ z i, c.1 z i = expansionSum Q u z (some (some i))}

/-- The tuple of expansions of a function at the points other than the branches. -/
def otherExpansions : markedFunctions Q →ₗ[ℂ] ι → LaurentSeries ℂ :=
  LinearMap.funLeft ℂ (LaurentSeries ℂ) (fun i => some (some i)) ∘ₗ expansionHom Q

@[simp]
theorem otherExpansions_apply (f : markedFunctions Q) (i : ι) :
    otherExpansions Q f i = expansionHom Q f (some (some i)) := rfl

/-- **The functions of the nodal curve**: those vanishing at the branches and the constants. -/
theorem mem_nodeTuples_sup_one_iff {c : ι → LaurentSeries ℂ} :
    c ∈ nodeTuples Q ⊔ ℂ ∙ 1 ↔
      ∃ f ∈ nodalFunctions Q (some none) none, otherExpansions Q f = c := by
  obtain ⟨one, hone⟩ := (mem_expansions_iff_expansionHom Q).1 Q.one_mem_expansions
  constructor
  · intro hc
    obtain ⟨d, ⟨e, ⟨full, hfull, hb, he⟩, ha, hd⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 hc
    obtain ⟨v, rfl⟩ := Submodule.mem_span_singleton.1 hw
    obtain ⟨f, rfl⟩ := (mem_expansions_iff_expansionHom Q).1 hfull
    rw [← he] at ha
    refine ⟨f + v • one, (mem_nodalFunctions_iff Q _ _).2 ⟨fun s j hj => ?_, ?_⟩,
      funext fun i => ?_⟩
    · cases s <;> simp [hone, hb j (by omega), ha j (by omega), HahnSeries.coeff_one, hj.ne]
    · simp [hone, hb 0 one_pos, ha 0 one_pos]
    · simp [hone, he, hd]
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨hlow, heq⟩ := (mem_nodalFunctions_iff Q _ _).1 hf
    set v := (expansionHom Q f none).coeff 0
    have h0 : ∀ s, VanishesBelow 1
        (expansionHom Q (f - v • one) (branchPoint (some none) none s)) := fun s j hj => by
      rcases (show j < 0 ∨ j = 0 by omega) with hj' | rfl
      · simp [hone, hlow s j hj', HahnSeries.coeff_one, hj'.ne]
      · cases s <;> simp [hone, heq, v]
    refine Submodule.mem_sup.2 ⟨otherExpansions Q (f - v • one), ⟨fun j =>
      expansionHom Q (f - v • one) (some j), ⟨_, (mem_expansions_iff_expansionHom Q).2 ⟨_, rfl⟩,
        h0 true, fun _ => rfl⟩, h0 false, fun _ => rfl⟩, v • 1,
      Submodule.mem_span_singleton.2 ⟨v, rfl⟩, funext fun i => ?_⟩
    simp [hone]

variable {Q} {r S r₀ : ℝ} {u : ℕ → markedFunctions Q}

/-- A series across the node is at zero its first term. -/
theorem IsNodalSeries.expansionSum_zero (hu : IsNodalSeries Q (some none) none r S u) (i : ι) :
    expansionSum Q u 0 (some (some i)) = otherExpansions Q (u 0) i := by
  refine HahnSeries.ext (funext fun j => ?_)
  rw [hu.coeff_expansionSum 0 (by simp) (by simp),
    tsum_eq_single 0 fun k hk => by simp [zero_pow hk]]
  simp

/-- A series across the node begins with a function of the nodal curve. -/
theorem IsNodalSeries.zero_mem_nodalFunctions (hu : IsNodalSeries Q (some none) none r S u) :
    u 0 ∈ nodalFunctions Q (some none) none :=
  (mem_nodalFunctions_iff Q _ _).2
    ⟨fun s j hj => hu.below s 0 j (by simpa using hj), by simpa using hu.matching 0 0⟩

/-- A series across the node gives one of the families. -/
theorem IsNodalSeries.exists_mem_nodalFamilies (hu : IsNodalSeries Q (some none) none r S u)
    (hr : IsDiscRadius Q r) (hS : 0 ≤ S) (hr₀S : r₀ * S < 1) :
    ∃ c ∈ nodalFamilies Q r S r₀, ∀ z i, c.1 z i = expansionSum Q u z (some (some i)) := by
  obtain ⟨n, hn⟩ := hu.poles
  refine ⟨⟨fun z i => expansionSum Q u z (some (some i)), ⟨-(n : ℤ), fun z i j hj => ?_⟩,
    fun i j => (hu.analyticOnNhd_coeff hr hS hr₀S (by simp) (by simp) j).1⟩,
    ⟨u, hu, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  rw [hu.coeff_expansionSum z (by simp) (by simp)]
  exact (tsum_congr fun k => by rw [hn k _ (by simp) (by simp) j hj, mul_zero]).trans tsum_zero

/-- The relations of the families at zero are those of the nodal curve, once each function of
the nodal curve begins a family. -/
theorem familyRelations_nodalFamilies_zero [Fintype ι] [DecidableEq ι] {g : Type*} [LieRing g]
    [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm}
    {ℓ : ℂ} {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    (ρ : ∀ i, LieAlgebra.AffineLaurent.LevelModule hκ hκs ℓ (H i))
    (hext : ∀ f ∈ nodalFunctions Q (some none) none,
      ∃ c ∈ nodalFamilies Q r S r₀, c.1 0 = otherExpansions Q f) :
    familyRelations ρ (nodalFamilies Q r S r₀) 0 = tupleRelations ρ (nodeTuples Q ⊔ ℂ ∙ 1) := by
  refine congrArg (Submodule.span ℂ) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨c, ⟨u, hu, hc⟩, x, v, rfl⟩
    exact ⟨_, (mem_nodeTuples_sup_one_iff Q).2 ⟨u 0, hu.zero_mem_nodalFunctions,
      funext fun i => ((hc 0 i).trans (hu.expansionSum_zero i)).symm⟩, x, v, rfl⟩
  · rintro ⟨d, hd, x, v, rfl⟩
    obtain ⟨f, hf, rfl⟩ := (mem_nodeTuples_sup_one_iff Q).1 hd
    obtain ⟨c, hc, h0⟩ := hext f hf
    exact ⟨c, hc, x, v, by rw [h0]⟩

variable [CompactSpace X] [Fintype ι] [DecidableEq ι]

/-- **Finitely many orders remain**: every monomial at a point other than the branches is, up to
poles of bounded order, the tuple of a function of the nodal curve. -/
theorem exists_nodalFunctions_monomial (Q : InsertionData X (Option (Option ι))) :
    ∃ n₀ : ℤ, n₀ ≤ 0 ∧ ∀ (i : ι) (k : ℤ), ∃ f ∈ nodalFunctions Q (some none) none,
      ∀ j, ∀ n < n₀, (monomialAt i k j - otherExpansions Q f j).coeff n = 0 := by
  classical
  obtain ⟨n₀, hn₀, h⟩ := exists_function_monomial Q {some none, none}
    (expansionCoeff Q (some none) 0 - expansionCoeff Q none 0)
    (W := nodalFunctions Q (some none) none) fun f hf hL =>
      (mem_nodalFunctions_iff Q _ _).2
        ⟨fun s => hf _ (by cases s <;> simp [branchPoint]), sub_eq_zero.1 hL⟩
  refine ⟨n₀, hn₀, fun i k => ?_⟩
  obtain ⟨f, hf, hfe⟩ := h (some (some i)) (by simp) k
  refine ⟨f, hf, fun j n hn => ?_⟩
  have := hfe (some (some j)) n hn
  by_cases hji : j = i
  · subst hji
    simpa [monomialAt] using this
  · simpa [monomialAt, hji] using this

/-- **The functions of the smoothed curves are families.**  With one rate of growth they reach
every monomial up to poles of bounded order, begin with every function of the nodal curve and
have all the functions which agree across the node at small parameters as values. -/
theorem exists_nodalFamilies (Q : InsertionData X (Option (Option ι)))
    (hx : ∀ y : X, ∃ i, Q.point (some (some i)) ∈ connectedComponent y)
    (hr : IsDiscRadius Q r) :
    ∃ (S t₀ : ℝ) (n₀ : ℤ), 0 < S ∧ 0 < t₀ ∧ t₀ * S < 1 ∧
      (∀ i, ∀ k < 0, ∃ c ∈ nodalFamilies Q r S t₀,
        ∀ z j, ∀ n < n₀, (monomialAt i k j - c.1 z j).coeff n = 0) ∧
      (∀ f ∈ nodalFunctions Q (some none) none,
        ∃ c ∈ nodalFamilies Q r S t₀, c.1 0 = otherExpansions Q f) ∧
      ∀ z ∈ ball (0 : ℂ) t₀, z ≠ 0 → ∀ d : ι → LaurentSeries ℂ,
        ((∃ c ∈ nodalFamilies Q r S t₀, c.1 z = d) ↔
          ∃ f, IsMatched Q (some none) none r z f ∧
            ∀ i, (d i).IsExpansionAtZero (f ∘ (Q.coord (some (some i))).symm)) := by
  have hab : (some none : Option (Option ι)) ≠ none := Option.some_ne_none _
  obtain ⟨n, M, R, g, hM, hR, hg⟩ := exists_branchFunctions hab
    (fun y => let ⟨i, hi⟩ := hx y; ⟨some (some i), by simp, by simp, hi⟩) hr 0
  obtain ⟨S, hS, hseries⟩ := exists_isNodalSeries hr hR fun s N hN =>
    ⟨fun s' j hj => (hg s N hN).1 s' j (by simpa using hj), (hg s N hN).2⟩
  obtain ⟨n₁, -, hmono⟩ := exists_nodalFunctions_monomial Q
  set ρ := 3 / 2 * r
  have hρ : r < ρ := by simp only [ρ]; linarith [hr.pos]
  have hρr : ρ < 2 * r := by simp only [ρ]; linarith [hr.pos]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t < r * r ∧ t * S < 1 ∧ t * (R / ρ) < 1 ∧
      2 * M * ((1 - t * (R / ρ))⁻¹ - 1) < 1 := by
    have hc : ContinuousAt (fun t : ℝ => 2 * M * ((1 - t * (R / ρ))⁻¹ - 1)) 0 := by
      fun_prop (disch := simp)
    refine ((eventually_lt_nhds (mul_pos hr.pos hr.pos)).and ?_)
    refine (((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul S)).eventually
      (eventually_lt_nhds one_pos)).and ?_
    refine (((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul (R / ρ))).eventually
      (eventually_lt_nhds one_pos)).and ?_
    exact hc.eventually_lt continuousAt_const (by simp)
  obtain ⟨t₀, ht₀, hsub⟩ := Metric.mem_nhds_iff.1 hev
  have hsmall : ∀ z : ℂ, ‖z‖ < t₀ → ‖z‖ < r * r ∧ ‖z‖ * S < 1 ∧ ‖z‖ * (R / ρ) < 1 ∧
      2 * M * ((1 - ‖z‖ * (R / ρ))⁻¹ - 1) < 1 := fun z hz =>
    hsub (mem_ball_zero_iff.2 (by rwa [norm_norm]))
  have ht₁ : t₀ / 2 * S < 1 := by
    have := (hsmall ((t₀ / 2 : ℝ) : ℂ) (by
      rw [Complex.norm_of_nonneg (half_pos ht₀).le]; linarith)).2.1
    rwa [Complex.norm_of_nonneg (half_pos ht₀).le] at this
  refine ⟨S, t₀ / 2, min n₁ (-(n : ℤ)), hS, half_pos ht₀, ht₁, fun i k hk => ?_, fun f hf => ?_,
    fun z hz hz0 d => ⟨?_, ?_⟩⟩
  · obtain ⟨f, hf, hfk⟩ := hmono i k
    obtain ⟨u, hu0, hu, hpoles, -⟩ := hseries f hf
    obtain ⟨c, hc, hcz⟩ := hu.exists_mem_nodalFamilies hr hS.le ht₁
    refine ⟨c, hc, fun z j m hm => ?_⟩
    have hm' := lt_min_iff.1 hm
    rw [hcz, HahnSeries.coeff_sub, hu.coeff_expansionSum z (by simp) (by simp),
      tsum_eq_single 0 fun l hl => by
        rw [hpoles l (Nat.one_le_iff_ne_zero.2 hl) _ (by simp) (by simp) m hm'.2, mul_zero]]
    simpa [hu0] using hfk j m hm'.1
  · obtain ⟨u, hu0, hu, -, -⟩ := hseries f hf
    obtain ⟨c, hc, hcz⟩ := hu.exists_mem_nodalFamilies hr hS.le ht₁
    exact ⟨c, hc, funext fun i => by rw [hcz, hu.expansionSum_zero, hu0]⟩
  · rintro ⟨c, ⟨u, hu, hcu⟩, rfl⟩
    obtain ⟨-, hzS, -, -⟩ := hsmall z ((mem_ball_zero_iff.1 hz).trans (half_lt_self ht₀))
    refine ⟨seriesFunction Q u z, hu.isMatched_seriesFunction hr hS.le hzS hz0, fun i => ?_⟩
    rw [hcu]
    exact hu.isExpansionAtZero_expansionSum hr hS.le hzS (by simp) (by simp)
  · rintro ⟨f, hf, hd⟩
    obtain ⟨hzr, hzS, hzR, hsm⟩ := hsmall z ((mem_ball_zero_iff.1 hz).trans (half_lt_self ht₀))
    have hg' : ∀ s N, 1 ≤ N →
        (∀ s', ∀ j ≤ (0 : ℤ),
          (expansionHom Q (g s N) (branchPoint (some none) none s')).coeff j =
            if s' = s ∧ j = -(N : ℤ) then 1 else 0) ∧
        (∀ i, i ≠ some none → i ≠ none → ∀ j < -(n : ℤ), (expansionHom Q (g s N) i).coeff j = 0) ∧
        ∀ y ∈ discExterior Q r, ‖(g s N).1 y‖ ≤ M * R ^ N := fun s N hN =>
      ⟨fun s' j hj => (hg s N hN).1 s' j (by simpa using hj), (hg s N hN).2⟩
    obtain ⟨f₀, hf₀, hsum⟩ := hf.exists_eq_expansionSum hg' hM (zero_le_one.trans hR) hr hρ hρr
      hzr hz0 hzR hab hS.le hzS hsm
    obtain ⟨u, hu0, hu, -, hspan⟩ := hseries f₀ hf₀
    obtain ⟨c, hc, hcz⟩ := hu.exists_mem_nodalFamilies hr hS.le ht₁
    exact ⟨c, hc, funext fun i => by
      rw [hcz, hsum u hu0 hu hspan _ (by simp) (by simp) (d i) (hd i)]⟩

end FarTopology.ConformalBlocks

end
