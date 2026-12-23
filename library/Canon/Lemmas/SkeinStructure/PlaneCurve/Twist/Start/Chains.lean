import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Start.Untwist
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.FixedFlag

/-!
# The chains at time zero

At `t = 0` a good chain is a lattice of the germ invariant under `x` and `x y`, followed by its
multiples by `x`, so the good chains are those of the good ideals of the twist.

## Main definitions

* `SkeinStructure.PlaneCurve.goodIdeals`: the ideals of the twist with a good pair.
* `SkeinStructure.PlaneCurve.idealChain`: the chain of an ideal.

## Main results

* `SkeinStructure.PlaneCurve.goodChains_zero`
-/

open Set Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- The ideals of colength `l` whose pair follows the pattern of `μ`. -/
def goodIdeals (g : Polynomial (PowerSeries ℂ)) (μ : YoungDiagram) (n l : ℕ) :
    Set (Submodule ℂ (Fin (l + 1) × Fin n → ℂ)) :=
  {W | (W ≤ W.comap (mulX (l + 1) n) ∧ W ≤ W.comap (mulY g (l + 1) n) ∧
    finrank ℂ W + l = (l + 1) * n) ∧
    IsGoodLattice μ (mulX (l + 1) n) (mulY g (l + 1) n) (topCoeff (l + 1) n) W}

variable {L n l : ℕ} {hL : l + n < L}

/-- The chain of an ideal of the twist: its lattice, then the multiples by `x`. -/
def idealChain (D : ℕ) (hL : l + n < L) (W : Submodule ℂ (Fin (l + 1) × Fin n → ℂ)) :
    Submodule ℂ (Fin D × (Fin L × Fin n) → ℂ) :=
  tupleSubspace fun u : Fin D =>
    if (u : ℕ) = 0 then untwist hL W else (untwist hL W).map (mulX L n)

/-- Below the period the lattices are the given ones. -/
theorem periodic_lt {D : ℕ} (F : Fin D → Submodule ℂ (Fin L × Fin n → ℂ)) {u : ℕ} (hu : u < D) :
    periodic L n D F u = F ⟨u, hu⟩ := by
  rw [periodic, dif_pos (by omega), Nat.div_eq_of_lt hu, pow_zero, Module.End.one_eq_id,
    Submodule.map_id]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt hu)

/-- After one period the first lattice is multiplied by `x`. -/
theorem periodic_self {D : ℕ} (F : Fin D → Submodule ℂ (Fin L × Fin n → ℂ)) (hD : 0 < D) :
    periodic L n D F D = (F ⟨0, hD⟩).map (mulX L n) := by
  rw [periodic, dif_pos hD, Nat.div_self hD, pow_one]
  congr 2
  exact Fin.ext (Nat.mod_self D)

/-- The lattice of an invariant subspace loses `n` dimensions under `x`. -/
theorem finrank_map_mulX_untwist (f g : Polynomial (PowerSeries ℂ))
    (hg : ∀ i < n, g.coeff i = PowerSeries.X ^ (n - i) * f.coeff i)
    {W : Submodule ℂ (Fin (l + 1) × Fin n → ℂ)} (hX : W ≤ W.comap (mulX (l + 1) n))
    (hY : W ≤ W.comap (mulY g (l + 1) n)) (hW : finrank ℂ W + l = (l + 1) * n) :
    finrank ℂ ((untwist hL W).map (mulX L n)) + n = finrank ℂ (untwist hL W) := by
  set F := untwist hL W
  have hker : LinearMap.ker (mulX L n) ≤ F := by
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
    rw [ker_mulX_eq_range_pow]
    rintro _ ⟨w, rfl⟩
    have e : (mulX (m + 1) n ^ m) w =
        (mulX (m + 1) n ^ l) ((mulX (m + 1) n ^ (m - l)) w) := by
      rw [← Module.End.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [e]
    refine mulX_pow_mem inf_le_left (untwist_le_comap hL f g hg hX hY).1
      (finrank_untwist_add hL hW) (by omega) (mem_admissible.2 fun q hq => ?_)
    rw [mulX_pow_apply, if_neg (by have := q.2.isLt; omega)]
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  have h := ((mulX (m + 1) n).domRestrict F).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe hker).finrank_eq, finrank_ker_mulX] at h
  exact h

variable (f : Polynomial (PowerSeries ℂ)) (μ : YoungDiagram) (D l : ℕ)

/-- A power of `x` in the chains is large enough. -/
theorem add_natDegree_lt_chainBound : l + f.natDegree < chainBound f.natDegree l := by
  have := Nat.le_mul_self f.natDegree
  unfold chainBound
  nlinarith

/-- The coefficients of the twist. -/
theorem coeff_twistPoly (i : ℕ) :
    (twistPoly f).coeff i = PowerSeries.X ^ (f.natDegree - i) * f.coeff i := by
  rw [twistPoly, Polynomial.coeff_scaleRoots, mul_comm]

variable {f μ D l}

/-- **The chains at time zero** are those of the ideals of the twist with a good pair. -/
theorem goodChains_zero (hf : f.Monic) (hn : 0 < f.natDegree)
    (hμ : μ.cells.card = f.natDegree) (hD : 0 < D) :
    goodChains f μ D 0 l = idealChain D (add_natDegree_lt_chainBound f l) ''
      goodIdeals (twistPoly f) μ f.natDegree l := by
  have hL : l + f.natDegree < chainBound f.natDegree l := add_natDegree_lt_chainBound f l
  have hg : ∀ i < f.natDegree, (twistPoly f).coeff i = PowerSeries.X ^ (f.natDegree - i) *
      f.coeff i :=
    fun i _ => coeff_twistPoly f i
  have hres : ∀ p, cellResidue D 0 p = 0 := fun p => by simp [cellResidue]
  have hshift : cellShift μ D 0 = 0 := by simp [cellShift]
  have hfilter : ∀ u, (μ.cells.filter fun p => cellResidue D 0 p = u).card = if u = 0 then
      f.natDegree else 0 :=
    fun u => by
      split_ifs with h
      · subst h
        rw [Finset.filter_true_of_mem fun p _ => hres p, hμ]
      · rw [Finset.filter_false_of_mem fun p _ => (hres p).trans_ne (Ne.symm h), Finset.card_empty]
  have hspan : ∀ (b : μ.cells → Fin (chainBound f.natDegree l) × Fin f.natDegree → ℂ) (u : ℕ),
      Submodule.span ℂ (b '' {p | cellResidue D 0 p.1 = u}) =
        if u = 0 then Submodule.span ℂ (range b) else ⊥ := fun b u => by
    split_ifs with h
    · subst h
      simp [hres, image_univ]
    · simp [hres, Ne.symm h]
  ext P
  constructor
  · rintro ⟨F, rfl, hmono, hz, htop, hdim, b, hb, hstep, hnext, hη⟩
    -- all the later members are the multiples of the first by `x`
    set F₀ := F ⟨0, hD⟩
    have hlast : ∀ k u, u + k = D → 0 < u → periodic (chainBound f.natDegree l) f.natDegree D F u
        = F₀.map (mulX (chainBound f.natDegree l) f.natDegree) := by
      intro k
      induction k with
      | zero =>
        rintro u rfl -
        exact periodic_self F hD
      | succ k ih =>
        intro u hu hpos
        rw [(hstep u (by omega)).1, hspan, if_neg (by omega), bot_sup_eq,
          ih (u + 1) (by omega) (by omega)]
    have hE0 : periodic (chainBound f.natDegree l) f.natDegree D F 0 = F₀ := periodic_lt F hD
    have hE1 : periodic (chainBound f.natDegree l) f.natDegree D F 1 =
        F₀.map (mulX (chainBound f.natDegree l) f.natDegree) := hlast (D - 1) 1 (by omega) one_pos
    have hF : F = fun u : Fin D => if (u : ℕ) = 0 then F₀ else
        F₀.map (mulX (chainBound f.natDegree l) f.natDegree) :=
      funext fun u => by
        split_ifs with h
        · exact congrArg F (Fin.ext h)
        · rw [← periodic_lt F u.isLt]
          exact hlast (D - u) u (by omega) (by omega)
    have hX : F₀ ≤ F₀.comap (mulX (chainBound f.natDegree l) f.natDegree) := by
      have := hmono 0 hD
      rwa [hE0, zero_add, hE1, Submodule.map_le_iff_le_comap] at this
    have hY : F₀ ≤ F₀.comap (mulX (chainBound f.natDegree l) f.natDegree *
        mulY f (chainBound f.natDegree l) f.natDegree) := by
      have := hz 0 hD
      rwa [add_zero, hE0, Submodule.map_le_iff_le_comap] at this
    have hadm : F₀ ≤ admissible (chainBound f.natDegree l) f.natDegree :=
      le_admissible (by omega) f hY fun v hv q h1 h2 => htop ⟨0, hD⟩ v hv q h1 (by simpa using h2)
    have hcodim : finrank ℂ F₀ + l + f.natDegree.choose 2 =
        chainBound f.natDegree l * f.natDegree := by
      rw [hE0, hshift, add_zero] at hdim
      exact_mod_cast hdim
    obtain ⟨W, hWX, hWY, hW, hFW⟩ := exists_eq_untwist hL f _ hg hadm hX hY hcodim
    refine ⟨W, ⟨⟨hWX, hWY, hW⟩, (isGoodLattice_untwist_iff hL hn μ f _ hg hWX hWY hW).1 ?_⟩,
      by rw [idealChain, ← hFW, hF]⟩
    rw [← hFW]
    refine ⟨b, fun p => ?_, ?_, fun p => ?_, fun p => ?_⟩
    · have := hb p
      rwa [hres, hE0] at this
    · have := (hstep 0 hD).1
      rwa [hE0, zero_add, hE1, hspan, if_pos rfl] at this
    · have := hnext p
      rw [hres, zero_add, zero_add, Nat.zero_div, pow_zero, Module.End.one_apply, hE1] at this
      exact this
    · exact hη p (hres _) (⟨f.natDegree - 1, by omega⟩, ⟨f.natDegree - 1, by omega⟩)
        (by simp only; omega) (by simp only; omega)
  · rintro ⟨W, ⟨⟨hWX, hWY, hW⟩, hgood⟩, rfl⟩
    set F₀ := untwist hL W
    obtain ⟨hX, hY⟩ := untwist_le_comap hL f _ hg hWX hWY
    obtain ⟨b, hb, hsup, hnext, hη⟩ := (isGoodLattice_untwist_iff hL hn μ f _ hg hWX hWY hW).2 hgood
    let F : Fin D → Submodule ℂ (Fin (chainBound f.natDegree l) × Fin f.natDegree → ℂ) :=
      fun u => if (u : ℕ) = 0 then F₀ else F₀.map (mulX (chainBound f.natDegree l) f.natDegree)
    have hE0 : periodic (chainBound f.natDegree l) f.natDegree D F 0 = F₀ := periodic_lt F hD
    have hlast : ∀ u, 0 < u → u ≤ D → periodic (chainBound f.natDegree l) f.natDegree D F u =
        F₀.map (mulX (chainBound f.natDegree l) f.natDegree) := by
      intro u h1 h2
      rcases h2.lt_or_eq with h | rfl
      · rw [periodic_lt F h]
        exact if_neg h1.ne'
      · rw [periodic_self F hD]
        rfl
    have hcomm : ∀ v, (mulX (chainBound f.natDegree l) f.natDegree *
          mulY f (chainBound f.natDegree l) f.natDegree)
            (mulX (chainBound f.natDegree l) f.natDegree v) =
        mulX (chainBound f.natDegree l) f.natDegree
          ((mulX (chainBound f.natDegree l) f.natDegree *
            mulY f (chainBound f.natDegree l) f.natDegree) v) := fun v => by
      simp only [Module.End.mul_apply, mulY_mulX hf]
    refine ⟨F, rfl, fun u hu => ?_, fun u hu => ?_, fun u v hv q h1 h2 => ?_, ?_,
      b, fun p => ?_, fun u hu => ?_, fun p => ?_, fun p _ q h1 h2 => ?_⟩
    · rw [hlast (u + 1) (by omega) hu]
      rcases Nat.eq_zero_or_pos u with rfl | h
      · rw [hE0]
        exact Submodule.map_le_iff_le_comap.2 hX
      · rw [hlast u h hu.le]
    · rw [add_zero]
      rcases Nat.eq_zero_or_pos u with rfl | h
      · rw [hE0]
        exact Submodule.map_le_iff_le_comap.2 hY
      · rw [hlast u h hu.le]
        rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨_, hY hv, (hcomm v).symm⟩
    · by_cases h0 : (u : ℕ) = 0
      · rw [show F u = F₀ from if_pos h0] at hv
        rw [if_pos h0] at h2
        exact mem_admissible.1 hv.1 q (by omega)
      · rw [show F u = F₀.map (mulX (chainBound f.natDegree l) f.natDegree) from if_neg h0] at hv
        rw [if_neg h0] at h2
        obtain ⟨w, hw, rfl⟩ := hv
        rw [← pow_one (mulX (chainBound f.natDegree l) f.natDegree), mulX_pow_apply]
        split_ifs
        · exact mem_admissible.1 hw.1 _ (by simp only; omega)
        · rfl
    · rw [hE0, hshift, add_zero]
      exact_mod_cast finrank_untwist_add hL hW
    · rw [hres, hE0]
      exact hb p
    · rw [hspan, hfilter, hlast (u + 1) (by omega) hu]
      rcases Nat.eq_zero_or_pos u with rfl | h
      · rw [hE0, if_pos rfl, if_pos rfl]
        exact ⟨hsup, (finrank_map_mulX_untwist f _ hg hWX hWY hW).symm⟩
      · rw [hlast u h hu.le, if_neg h.ne', if_neg h.ne', bot_sup_eq, add_zero]
        exact ⟨rfl, rfl⟩
    · rw [hres, zero_add, zero_add, Nat.zero_div, pow_zero, Module.End.one_apply,
        hlast 1 one_pos hD]
      exact hnext p
    · rw [← hη p, show q = (⟨f.natDegree - 1, by omega⟩, ⟨f.natDegree - 1, by omega⟩) from
        Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))]
      rfl

end SkeinStructure.PlaneCurve

end
