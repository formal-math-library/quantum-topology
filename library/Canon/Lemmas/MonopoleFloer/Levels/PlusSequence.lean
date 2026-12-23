/-
The plus complex of a Heegaard diagram and a sequence of families of complexes.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Coefficients
import Canon.Lemmas.MonopoleFloer.Levels.FieldHomology
import Canon.Lemmas.MonopoleFloer.Levels.LogSequences

/-!
# The plus complex and a sequence of families of complexes

In a sequence of families of complexes, whose levels agree up to factors near one, let some
complexes be close to such that contain large parts of the plus complex of a Heegaard diagram, up to
errors that tend to zero along the sequence.  Then the plus complex has the homology of the complex
from which the sequence starts.

## Main results

* `MonopoleFloer.LevelComplex.IsLogSequence.nonempty_levelHomology_equiv`: with the action.
* `MonopoleFloer.LevelComplex.IsLogSequence.nonempty_levelHomology_addEquiv`: the homology over a
  field, for complexes over another ring.
-/

open Filter HeegaardFloer Set
open scoped Polynomial Topology

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R R' : Type*} [CommRing R] [CommRing R']

/-- Larger errors. -/
private theorem IsCounterpart.of_le {G : Type*} {A : G → ℝ} {n : G → G → R} {d : G → ZMod N}
    {S S' : Set ℤ} {a η η' : ℝ} {K : LevelComplex N R} {w : G → K.Generator} {ε : G → Rˣ}
    (hS : S ⊆ S') (hη : η' ≤ η) (h : IsCounterpart A n d S' a η' K w ε) :
    IsCounterpart A n d S a η K w ε where
  injOn := h.injOn
  degree_eq := h.degree_eq
  abs_level_sub_le hm _ hk hd := (h.abs_level_sub_le hm (hS hk) hd).trans hη
  exists_eq hk _ hx hl := h.exists_eq (hS hk) hx (hl.trans (by linarith))
  differential_apply := h.differential_apply
  differential_eq_zero := h.differential_eq_zero

private theorem IsPlusPart.of_le {G : Type*} {A : G → ℝ} {c : G → G → ℤ → R} {d : G × ℕ → ZMod N}
    {S S' : Set ℤ} {a η η' : ℝ} {K : LevelComplex N R} {w : G × ℕ → K.Generator} {ε : G × ℕ → Rˣ}
    (hS : S ⊆ S') (hη : η' ≤ η) (h : IsPlusPart A c d S' a η' K w ε) :
    IsPlusPart A c d S a η K w ε :=
  ⟨h.toIsCounterpart.of_le hS hη, h.action_zero, h.action_succ⟩

/-- If the actions are not negative, then the levels are nearly positive. -/
private theorem IsCounterpart.lt_level {G : Type*} {A : G → ℝ} {n : G → G → R} {d : G → ZMod N}
    {S : Set ℤ} {a η : ℝ} {K : LevelComplex N R} {w : G → K.Generator} {ε : G → Rˣ}
    (h : IsCounterpart A n d S a η K w ε) (hA : ∀ x, 0 ≤ A x) (ha : 0 ≤ a) (hη : η < 1) {k : ℤ}
    (hk : k ∈ S) {x : K.Generator} (hx : K.degree x = k) : -1 < K.level x k := by
  by_contra! hl
  obtain ⟨m, hm, rfl⟩ := h.exists_eq hk hx (by linarith)
  have h1 := (abs_le.1 (h.abs_level_sub_le hm hk ((h.degree_eq hm).symm.trans hx))).1
  linarith [hA m]

/-- Families of complexes over another ring. -/
private theorem AreLogClose.map {D D' : ℝ → ℝ → Set (LevelComplex N R)} {s η : ℝ}
    (h : AreLogClose D D' s η) (φ : R →+* R') :
    AreLogClose (fun r δ => (fun K => (K.map φ).withoutAction) '' D r δ)
      (fun r δ => (fun K => (K.map φ).withoutAction) '' D' r δ) s η :=
  fun S hS a B ε hB hε => (h S hS a B ε hB hε).mono fun r ⟨δ, hδ, h⟩ => ⟨δ, hδ, by
    rintro _ ⟨K, hK, rfl⟩ _ ⟨K', hK', rfl⟩
    obtain ⟨h1, h2, h3⟩ := h K hK K' hK'
    exact ⟨h1, h2, h3.map (φ := φ)⟩⟩

namespace IsLogSequence

variable {K₀ : LevelComplex N R} {E : ℕ → ℝ → ℝ → Set (LevelComplex N R)} {θ a : ℕ → ℝ}
  (h : IsLogSequence K₀ E θ)
include h

/-- A sequence of families over another ring. -/
private theorem map (φ : R →+* R') : IsLogSequence (K₀.map φ).withoutAction
    (fun k r δ => (fun K => (K.map φ).withoutAction) '' E k r δ) θ where
  exists_abs_level_le := h.exists_abs_level_le
  exists_isClose S hS V := by
    obtain ⟨η, hη, h⟩ := h.exists_isClose S hS V
    refine ⟨η, hη, h.mono fun r ⟨δ, hδ, h⟩ => ⟨δ, hδ, ?_⟩⟩
    rintro _ ⟨K, hK, rfl⟩
    exact (h K hK).map
  eventually_nonempty k := (h.eventually_nonempty k).mono fun r h δ hδ => (h δ hδ).image _
  monotone k r δ δ' hδ := Set.image_mono (h.monotone k r hδ)
  nonneg := h.nonneg
  tendsto := h.tendsto
  areLogClose_self k := (h.areLogClose_self k).map φ
  areLogClose_succ k := (h.areLogClose_succ k).map φ

variable {G : Type} [Finite G] {A : G → ℝ} (hA : ∀ x, 0 ≤ A x) (ha0 : ∀ k, 0 ≤ a k)
  (ha : Tendsto (fun k => a k / Real.exp (2 * ∑ i ∈ Finset.range k, θ i)) atTop atTop) {ζ : ℕ → ℝ}
  (hζ : ∀ k, ζ k ∈ Icc 0 1) (hζ0 : Tendsto ζ atTop (𝓝 0))

omit h in
include ha0 ha hζ in
/-- The errors `ζ` do not matter. -/
private theorem tendsto_div_exp :
    Tendsto (fun k => a k / Real.exp (2 * (∑ i ∈ Finset.range k, θ i + ζ k))) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) (ha.atTop_div_const (Real.exp_pos 2))
  rw [div_div, ← Real.exp_add]
  exact div_le_div_of_nonneg_left (ha0 k) (Real.exp_pos _)
    (Real.exp_le_exp.2 (by linarith [(hζ k).2]))

omit hA ha0 ha hζ in
include hζ0 in
private theorem tendsto_add : Tendsto (fun k => ζ k + θ k + ζ (k + 1)) atTop (𝓝 0) := by
  simpa using (hζ0.add h.tendsto).add ((tendsto_add_atTop_iff_nat 1).2 hζ0)

include hA ha0 ha hζ hζ0

/-- The plus complex has the homology of the complex from which the sequence starts, if each family
has its own signs of the degrees. -/
private theorem nonempty_equiv_of_forall [Nontrivial R] [Fact (∀ u : Rˣ, u * u = 1)] [Finite Rˣ]
    {c : G → G → ℤ → R} (hc0 : ∀ x y n, n < 0 → c x y n = 0)
    (hc : ∀ x y n, c x y n ≠ 0 → A y < A x + n)
    (hE : ∀ k, ∃ (σ : ZMod N → Rˣ) (hσ : Function.Periodic σ 2) (d : G × ℕ → ZMod N),
      ∀ S : Set ℤ, S.Finite → ∀ η > 0, ∀ᶠ r in atTop, ∀ δ > 0, ∃ K ∈ E k r δ, ∃ K',
        (∀ q, IsClose S q (ζ k + η) K K') ∧ ∃ w ε, IsPlusPart A c d S (a k) η (K'.twist hσ) w ε) :
    Nonempty (levelHomology c Flavour.plus.levels ≃ₗ[R[X]]
      polynomialHomology K₀.action K₀.differential) := by
  choose σ hσ d hd using hE
  obtain ⟨D, hm, h0, h1, hD⟩ := h.exists_reduced (fun k => (hζ k).1)
    (Q := fun k S η K => ∃ w ε, IsPlusPart A c (d k) S (a k) η (K.twist (hσ k)) w ε)
    (fun hS hη ⟨w, ε, h⟩ => ⟨w, ε, h.of_le hS hη⟩)
    (fun hη ⟨w, ε, h⟩ j hj x hx => h.toIsCounterpart.lt_level (fun m => by
      have := hA m.1
      positivity) (ha0 _) hη hj hx) hd
  exact LevelComplex.nonempty_levelHomology_equiv hc0 hc h.exists_abs_level_le
    (h.eventually_nonempty 0) (h.monotone 0) h.exists_isClose hm
    (fun k => ⟨_, (abs_of_nonneg (Finset.sum_nonneg fun i _ => h.nonneg i)).trans_le
      (le_add_of_nonneg_right (hζ k).1), by linarith [(hζ k).2], h0 k⟩)
    (fun k => ⟨_, (abs_of_nonneg (h.nonneg k)).trans_le
      (by linarith [(hζ k).1, (hζ (k + 1)).1]), h1 k⟩) (h.tendsto_add hζ0)
    (tendsto_div_exp ha0 ha hζ) fun k => ⟨σ k, hσ k, d k, hD k⟩

/-- **The plus complex over a field has the homology of the complex** from which the sequence
starts. -/
theorem nonempty_levelHomology_addEquiv {F : Type*} [Field F] [Fact (∀ u : Fˣ, u * u = 1)]
    (φ : R →+* F) (hfin : ∀ r δ, ∀ K ∈ E 0 r δ, Finite K.Generator) {c : G → G → ℤ → F}
    (hc0 : ∀ x y n, n < 0 → c x y n = 0) (hc : ∀ x y n, c x y n ≠ 0 → A y < A x + n)
    {σ : ZMod N → Fˣ} (hσ : Function.Periodic σ 2)
    (hE : ∀ k, ∃ d : G × ℕ → ZMod N, ∀ S : Set ℤ, S.Finite → ∀ η > 0, ∀ᶠ r in atTop, ∀ δ > 0,
      ∃ K ∈ E k r δ, ∃ K' : LevelComplex N F, (∀ q, IsClose S q (ζ k + η) (K.map φ) K') ∧
        ∃ w ε, IsPlusPart A c d S (a k) η (K'.twist hσ) w ε) :
    Nonempty (levelHomology c Flavour.plus.levels ≃+ (K₀.map φ).totalHomology) := by
  have hn (p m : G × ℕ) (hpm : c p.1 m.1 (p.2 - m.2) ≠ 0) : A m.1 + m.2 < A p.1 + p.2 := by
    have h := hc _ _ _ hpm
    push_cast at h
    linarith
  choose d hd using hE
  obtain ⟨D, hm, h0, h1, hD⟩ := (h.map φ).exists_reduced (fun k => (hζ k).1)
    (Q := fun k S η K => ∃ w ε, IsPlusCounterpart A c (fun p => d k (p.1, 0) + 2 * (p.2 : ZMod N)) S
      (a k) η (K.twist hσ) w ε)
    (fun hS hη ⟨w, ε, h⟩ => ⟨w, ε, h.of_le hS hη⟩)
    (fun hη ⟨w, ε, h⟩ j hj x hx => h.lt_level (fun m => by
      have := hA m.1
      positivity) (ha0 _) hη hj hx) fun k S hS η hη => (hd k S hS η hη).mono fun r h δ hδ => by
        obtain ⟨K, hK, K', h, w, ε, h'⟩ := h δ hδ
        have h' := (h'.degree_add hn).toIsCounterpart
        exact ⟨_, ⟨K, hK, rfl⟩, K'.withoutAction, fun q => (h q).withoutAction, w, ε,
          h'.1, h'.2, h'.3, h'.4, h'.5, h'.6⟩
  refine LevelComplex.nonempty_levelHomology_addEquiv (K₀ := (K₀.map φ).withoutAction) hc0 hc hσ
    (h.map φ).exists_abs_level_le ((h.map φ).eventually_nonempty 0) ?_ ((h.map φ).monotone 0)
    (h.map φ).exists_isClose hm
    (fun k => ⟨_, (abs_of_nonneg (Finset.sum_nonneg fun i _ => h.nonneg i)).trans_le
      (le_add_of_nonneg_right (hζ k).1), by linarith [(hζ k).2], h0 k⟩)
    (fun k => ⟨_, (abs_of_nonneg (h.nonneg k)).trans_le
      (by linarith [(hζ k).1, (hζ (k + 1)).1]), h1 k⟩) (h.tendsto_add hζ0)
    (tendsto_div_exp ha0 ha hζ)
    fun k => ⟨fun x => d k (x, 0), hD k⟩
  rintro r δ _ ⟨K, hK, rfl⟩
  exact hfin r δ K hK

end IsLogSequence

/-- Countably many properties, each of which holds for the most large numbers of a filter, hold at
last along one function. -/
private theorem exists_tendsto_forall {ι : Type*} [Countable ι] {l : Filter ℝ} [l.NeBot]
    (hl : l ≤ atTop) {p : ι → ℝ → Prop} (h : ∀ i, ∀ᶠ r in l, p i r) :
    ∃ ρ : ℝ → ℝ, Tendsto ρ atTop atTop ∧ ∀ i, ∀ᶠ t in atTop, p i (ρ t) := by
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  have h1 (n : ℕ) : ∃ r : ℝ, n ≤ r ∧ ∀ i, f i ≤ n → p i r :=
    (((eventually_ge_atTop (n : ℝ)).filter_mono hl).and ((eventually_all_finite
      ((finite_Iic n).preimage hf.injOn)).2 fun i _ => h i)).exists
  choose r hr hp using h1
  exact ⟨fun t => r ⌊t⌋₊,
    (tendsto_atTop_mono hr tendsto_natCast_atTop_atTop).comp tendsto_nat_floor_atTop,
    fun i => (tendsto_nat_floor_atTop.eventually_ge_atTop (f i)).mono fun t ht => hp _ i ht⟩

/-- **The plus complex has the homology of the complex** from which the sequence starts.  The signs
of the degrees may change from complex to complex. -/
theorem IsLogSequence.nonempty_levelHomology_equiv {K₀ : LevelComplex N R}
    {E : ℕ → ℝ → ℝ → Set (LevelComplex N R)} {θ a : ℕ → ℝ} (h : IsLogSequence K₀ E θ)
    {G : Type} [Finite G] {A : G → ℝ} (hA : ∀ x, 0 ≤ A x) (ha0 : ∀ k, 0 ≤ a k)
    (ha : Tendsto (fun k => a k / Real.exp (2 * ∑ i ∈ Finset.range k, θ i)) atTop atTop)
    {ζ : ℕ → ℝ} (hζ : ∀ k, ζ k ∈ Icc 0 1) (hζ0 : Tendsto ζ atTop (𝓝 0)) [Nontrivial R]
    [Fact (∀ u : Rˣ, u * u = 1)] [Finite Rˣ] {c : G → G → ℤ → R}
    (hc0 : ∀ x y n, n < 0 → c x y n = 0) (hc : ∀ x y n, c x y n ≠ 0 → A y < A x + n)
    (hE : ∀ k, ∃ d : G × ℕ → ZMod N, ∀ S : Set ℤ, S.Finite → ∀ η > 0, ∀ᶠ r in atTop, ∀ δ > 0,
      ∃ K ∈ E k r δ, ∃ K', (∀ q, IsClose S q (ζ k + η) K K') ∧
        ∃ (σ : ZMod N → Rˣ) (hσ : Function.Periodic σ 2) (w : _) (ε : _),
          IsPlusPart A c d S (a k) η (K'.twist hσ) w ε) :
    Nonempty (levelHomology c Flavour.plus.levels ≃ₗ[R[X]]
      polynomialHomology K₀.action K₀.differential) := by
  have := finite_periodic (R := R) (N := N)
  choose d hd using hE
  let l : Ultrafilter ℝ := .of atTop
  have hl : (l : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  -- for each family the same signs for the most numbers
  have hσ (k : ℕ) : ∃ (σ : ZMod N → Rˣ) (hσ : Function.Periodic σ 2), ∀ S : Set ℤ, S.Finite →
      ∀ η > 0, ∀ᶠ r in l, ∀ δ > 0, ∃ K ∈ E k r δ, ∃ K', (∀ q, IsClose S q (ζ k + η) K K') ∧
        ∃ w ε, IsPlusPart A c (d k) S (a k) η (K'.twist hσ) w ε := by
    by_contra h1
    simp only [not_exists, not_forall, exists_prop, ← Ultrafilter.eventually_not] at h1
    choose S hS η hη h1 using fun σ : {σ : ZMod N → Rˣ // Function.Periodic σ 2} => h1 σ.1 σ.2
    have hmin {t : {σ : ZMod N → Rˣ // Function.Periodic σ 2} → ℝ} (ht : ∀ σ, 0 < t σ) :
        ∃ s > 0, ∀ σ, s ≤ t σ := by
      obtain ⟨s, hs, hs0⟩ := ((eventually_all.2 fun σ => Ioc_mem_nhdsGT (ht σ)).and
        self_mem_nhdsWithin).exists
      exact ⟨s, hs0, fun σ => (hs σ).2⟩
    obtain ⟨η₀, hη₀, hle⟩ := hmin hη
    obtain ⟨r, h2, h3⟩ := ((eventually_all.2 h1).and
      ((hd k _ (finite_iUnion hS) η₀ hη₀).filter_mono hl)).exists
    choose δ hδ h2 using h2
    obtain ⟨δ₀, hδ₀, hδle⟩ := hmin hδ
    obtain ⟨K, hK, K', h4, σ, hσ, w, ε, h5⟩ := h3 δ₀ hδ₀
    have hS' := subset_iUnion S ⟨σ, hσ⟩
    exact h2 ⟨σ, hσ⟩ K ⟨h.monotone k r (hδle _) hK, K',
      fun q => (h4 q).mono hS' le_rfl (by linarith [hle ⟨σ, hσ⟩]), w, ε, h5.of_le hS' (hle _)⟩
  choose σ hσ hd using hσ
  obtain ⟨ρ, hρ, h1⟩ := exists_tendsto_forall hl fun p : ℕ × ℕ =>
    hd p.1 (Icc (-p.2) p.2) (finite_Icc _ _) (1 / (p.2 + 1)) (by positivity)
  refine nonempty_equiv_of_forall (E := fun k r => E k (ρ r)) (θ := θ)
    { exists_abs_level_le := h.exists_abs_level_le
      exists_isClose := fun S hS V => (h.exists_isClose S hS V).imp fun η h =>
        ⟨h.1, hρ.eventually h.2⟩
      eventually_nonempty := fun k => hρ.eventually (h.eventually_nonempty k)
      monotone := fun k r => h.monotone k (ρ r)
      nonneg := h.nonneg
      tendsto := h.tendsto
      areLogClose_self := fun k S hS a B ε hB hε =>
        hρ.eventually (h.areLogClose_self k S hS a B ε hB hε)
      areLogClose_succ := fun k S hS a B ε hB hε =>
        hρ.eventually (h.areLogClose_succ k S hS a B ε hB hε) }
    hA ha0 ha hζ hζ0 hc0 hc fun k => ⟨σ k, hσ k, d k, fun S hS η hη => ?_⟩
  obtain ⟨m, hm⟩ := (hS.image Int.natAbs).bddAbove
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hη
  have hS' : S ⊆ Icc (-((max m j : ℕ) : ℤ)) (max m j : ℕ) := fun k hk => by
    have h2 : k.natAbs ≤ m := hm (mem_image_of_mem _ hk)
    exact ⟨by omega, by omega⟩
  have hη' : 1 / (((max m j : ℕ) : ℝ) + 1) ≤ η := (one_div_le_one_div_of_le (by positivity)
    (by gcongr; exact le_max_right m j)).trans hj.le
  refine (h1 (k, max m j)).mono fun r h δ hδ => ?_
  obtain ⟨K, hK, K', h2, w, ε, h3⟩ := h δ hδ
  exact ⟨K, hK, K', fun q => (h2 q).mono hS' le_rfl (by simpa using hη'), w, ε, h3.of_le hS' hη'⟩

end MonopoleFloer.LevelComplex
