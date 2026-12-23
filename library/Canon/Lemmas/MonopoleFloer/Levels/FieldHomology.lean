/-
The homology over a field of the plus complex of a Heegaard diagram that belongs to complexes of all
levels.
-/
import Canon.Lemmas.HeegaardFloer.PolynomialHomology.Additive
import Canon.Lemmas.MonopoleFloer.Levels.AllDegrees
import Canon.Lemmas.MonopoleFloer.Levels.FieldShift
import Canon.Lemmas.MonopoleFloer.Levels.PlusHomology

/-!
# The homology of the plus complex over a field

For a sequence of data some complexes of large perturbations contain parts of the plus complex of a
Heegaard diagram, up to levels that tend to infinity.  The distance of these complexes from one
complex grows more slowly.  Over a field the plus complex then has the homology of this complex,
even if nothing is known about the action on the other complexes.

## Main results

* `MonopoleFloer.LevelComplex.nonempty_levelHomology_addEquiv`
-/

open Filter HeegaardFloer Topology

namespace MonopoleFloer.LevelComplex

/-- Isomorphisms of the homology in fewer degrees. -/
private theorem IsHomologyEquiv.restrict {N : ℕ} {R : Type*} [CommRing R] {C K : LevelComplex N R}
    {S S' : Set ℤ} {a₁ a : ℝ} {T} (h : IsHomologyEquiv C K S' a₁ a T) (hS : S ⊆ S') :
    IsHomologyEquiv C K S a₁ a T where
  mem_chains hk := h.mem_chains (hS hk)
  map_differential hk hk' := h.map_differential (hS hk) (hS hk')
  map_action hk hk' hk'' := h.map_action (hS hk) (hS hk') (hS hk'')
  exists_below hk hk' hk'' := h.exists_below (hS hk) (hS hk') (hS hk'')
  range_iff hk hk' hk'' := h.range_iff (hS hk) (hS hk') (hS hk'')
  exists_sub_eq hk hk' hk'' := h.exists_sub_eq (hS hk) (hS hk') (hS hk'')

/-- **The homology of the plus complex over a field.**  The complexes `D j r δ`, `r` large and `δ`
small, contain the part of the plus complex of action at most `a j`, up to the signs of the degrees.
Their levels differ from those of `D₀` by factors up to `exp (θ j)`, much smaller than `a j`, and
from those of the next ones by factors near one. -/
theorem nonempty_levelHomology_addEquiv {N : ℕ} {F : Type*} [Field F] [Fact (∀ u : Fˣ, u * u = 1)]
    {G : Type} [Finite G] {A : G → ℝ} {c : G → G → ℤ → F} (hc0 : ∀ x y n, n < 0 → c x y n = 0)
    (hc : ∀ x y n, c x y n ≠ 0 → A y < A x + n) {σ : ZMod N → Fˣ} (hσ : Function.Periodic σ 2)
    {K₀ : LevelComplex N F}
    (hK₀ : ∀ S : Set ℤ, S.Finite → ∃ V, ∀ k ∈ S, ∀ x, K₀.degree x = k → |K₀.level x k| ≤ V)
    {D₀ : ℝ → ℝ → Set (LevelComplex N F)} (hD₀ : ∀ᶠ r in atTop, ∀ δ > 0, (D₀ r δ).Nonempty)
    (hfin : ∀ r δ, ∀ K ∈ D₀ r δ, Finite K.Generator) (hm₀ : ∀ r, Monotone (D₀ r))
    (hclose : ∀ S : Set ℤ, S.Finite → ∀ V, ∃ η ≥ 0, ∀ᶠ r in atTop, ∃ δ > 0, ∀ K ∈ D₀ r δ,
      IsClose S (V + 2 * η) η K₀ K) {D : ℕ → ℝ → ℝ → Set (LevelComplex N F)} {a : ℕ → ℝ}
    (hm : ∀ j r, Monotone (D j r)) {θ θ' : ℕ → ℝ}
    (h₀ : ∀ j, ∃ t, |t| ≤ θ j ∧ θ j ≤ t + 1 ∧ AreLogClose D₀ (D j) t (θ j))
    (h₁ : ∀ j, ∃ t, |t| ≤ θ' j ∧ AreLogClose (D j) (D (j + 1)) t (θ' j))
    (hθ' : Tendsto θ' atTop (𝓝 0))
    (ha : Tendsto (fun j => a j / Real.exp (2 * θ j)) atTop atTop)
    (h : ∀ j, ∃ d : G → ZMod N, ∀ S : Set ℤ, S.Finite → ∀ η > 0, ∀ᶠ r in atTop, ∀ δ > 0,
      ∃ K ∈ D j r δ, ∃ w ε, IsPlusCounterpart A c (fun p => d p.1 + 2 * (p.2 : ZMod N)) S (a j) η
        (K.twist hσ) w ε) :
    Nonempty (levelHomology c Flavour.plus.levels ≃+ K₀.totalHomology) := by
  have ha' : Tendsto a atTop atTop := tendsto_atTop_mono' _ ((ha.eventually_ge_atTop 0).mono
    fun j hj => by
      obtain ⟨t, ht, -⟩ := h₀ j
      exact div_le_self (by simpa using (le_div_iff₀ (Real.exp_pos _)).1 hj)
        (Real.one_le_exp (by linarith [abs_nonneg t]))) ha
  choose d' hd' using h
  obtain ⟨d, hd⟩ := exists_frequently_eq hc (fun _ => hσ) h₁ hθ' ha' hd'
  obtain ⟨C, ⟨e⟩, hU, hC, -, hbdd, B, hB0, hB⟩ :=
    exists_plusComplex (d := d) hc0 hc fun b => by
      obtain ⟨j, rfl, hjb⟩ := (hd.and_eventually (tendsto_atTop.1 ha' b)).exists
      obtain ⟨r, hr⟩ := (hd' j ∅ Set.finite_empty 1 one_pos).exists
      obtain ⟨K, -, w, ε, h⟩ := hr 1 one_pos
      exact ⟨a j, hjb, ∅, 1, _, w, ε, h⟩
  set K₁ := (K₀.twist hσ).withoutAction
  -- complexes that contain large parts of `C` and are close to the given one
  have key (S : Set ℤ) (hS : S.Finite) : ∃ (K : ℕ → LevelComplex N F) (b : ℕ → ℝ),
      (∀ i, ∃ J, IsCorrespondence C.withoutAction (K i) S (b i) J) ∧ ∀ V : ℝ, ∀ᶠ i in atTop,
        ∃ η ≥ 0, V + 2 * η ≤ b i ∧ IsClose S (V + 2 * η) η K₁ (K i) :=
    exists_forall_eventually_isClose (P := fun b K => ∃ J, IsCorrespondence C.withoutAction K S b J)
      hS (hK₀ S hS) hD₀ hm₀ (hclose S hS) hm h₀ ha hB0 <| hd.mono fun j hj =>
        (hd' j S hS 1 one_pos).mono fun r hr δ hδ => by
          obtain ⟨K, hK, w, ε, h⟩ := hr δ hδ
          subst hj
          obtain ⟨l, hl, J, hJ, -⟩ := hB S _ 1 _ w ε le_rfl h
          exact ⟨K, hK, withoutAction { K.twist hσ with level := l }, ⟨J, hJ⟩,
            fun b ζ h => ((h.twist hσ).of_abs_level_sub_le hB0 hl).withoutAction⟩
  have hV (S : Set ℤ) (hS : S.Finite) : ∃ V, ∀ k ∈ S, K₁.chains k ≤ K₁.chainsBelow k V :=
    (hK₀ S hS).imp fun V hV k hk => Finsupp.supported_mono fun x hx =>
      ⟨hx, le_of_abs_le (hV k hk x hx)⟩
  obtain ⟨e₁⟩ := PolynomialHomology.nonempty_addEquiv (LinearMap.ext C.action_differential)
  obtain ⟨e₂⟩ : Nonempty (C.withoutAction.totalHomology ≃ₗ[F] K₁.totalHomology) := by
    refine nonempty_totalHomology_equiv fun k => ?_
    have hS : (Set.Icc (k - 3) (k + N + 3)).Finite := Set.finite_Icc _ _
    have hkS : ({k - 1, k, k + 1} : Set ℤ) ⊆ Set.Icc (k - 3) (k + N + 3) := by
      rintro _ (rfl | rfl | rfl) <;> simp only [Set.mem_Icc] <;> omega
    obtain ⟨K, b, hJ, hK⟩ := key _ hS
    obtain rfl | hN := eq_or_ne N 0
    · obtain ⟨V, hV⟩ := hV _ hS
      choose v hv using hbdd rfl
      obtain ⟨v', hv'⟩ := (hS.image v).bddAbove
      have hC' j (hj : j ∈ Set.Icc (k - 3) (k + (0 : ℕ) + 3)) : C.chains j ≤ C.chainsBelow j v' :=
        (hv j).trans (C.chainsBelow_mono j (hv' ⟨j, hj, rfl⟩))
      obtain ⟨i, η, hη, hb, hcl⟩ := (hK (max V (v' + 1) + 1)).exists
      obtain ⟨J, hJ⟩ := hJ i
      have h2 := le_max_right V (v' + 1)
      obtain ⟨T, hT⟩ := hJ.exists_isHomologyEquiv hη
        (hcl.mono subset_rfl (by linarith) le_rfl)
        (fun k hk => (hV k hk).trans (chainsBelow_mono _ k (le_max_left _ _))) hC
        (by linarith) h2
        (fun k hk _ _ x hx => ⟨0, zero_mem _, by rw [map_zero, sub_zero]; exact hC' k hk hx.2⟩)
        fun k hk hk' hk'' x hx h => by
          obtain ⟨y, hy, rfl⟩ := exists_mem_chains_of_mem_range (C.chainsBelow_le _ _ hx) h
          exact ⟨y, C.chainsBelow_mono _ (by linarith) (hC' _ hk'' hy), rfl⟩
      exact (hT.restrict hkS).nonempty_homology_equiv (by linarith)
    · obtain ⟨η, -, h2⟩ := hclose _ hS 0
      obtain ⟨r, ⟨δ, hδ, h2⟩, h3⟩ := (h2.and hD₀).exists
      obtain ⟨L, hL⟩ := h3 δ hδ
      have : Finite (L.twist hσ).withoutAction.Generator := hfin r δ L hL
      obtain ⟨a₁, h4⟩ := hU.exists_isHomologyEquiv_of_field hN (fun l => by
        have h2 := Int.emod_nonneg (l - k) (Int.natCast_ne_zero.2 hN)
        have h3 := Int.emod_lt_of_pos (l - k) (Int.natCast_pos.2 (Nat.pos_of_ne_zero hN))
        refine ⟨k + (l - k) % N, ?_, by simp, ?_⟩ <;> simp only [Set.mem_Icc] <;> omega) (hV _ hS)
        ((h2 L hL).twist hσ).withoutAction hK hC (.of_forall hJ)
      obtain ⟨T, hT⟩ := h4 a₁
      exact (hT.restrict hkS).nonempty_homology_equiv le_rfl
  obtain ⟨e₃⟩ := K₀.nonempty_totalHomology_twist_equiv hσ
  exact ⟨(e.toAddEquiv.trans e₁.symm).trans (e₂.toAddEquiv.trans e₃.toAddEquiv)⟩

end MonopoleFloer.LevelComplex
