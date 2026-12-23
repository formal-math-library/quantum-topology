/-
Trivialisation of real polynomial families over an interval of the parameter.
-/
import Canon.Lemmas.RealAlgebraic.AlgebraicSet
import Canon.Lemmas.RealAlgebraic.RootSum
import Canon.Lemmas.RealAlgebraic.SortedRoots
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Trivialisation over an interval

Let finitely many real polynomials depend on a parameter.  Off finitely many values of the
parameter, over every interval of parameters there are homeomorphisms of the space, continuous in
the parameter, that carry the zero sets at a base parameter to those at the others.  They are
built coordinate by coordinate: on each line the real parts of all complex roots are carried
piecewise linearly to the moved ones, so that no root is born or lost discontinuously.

## Main definitions

* `RealAlgebraic.withParameter t s`: the point with parameter `t` and coordinates `s`.

## Main results

* `RealAlgebraic.exists_fibre_maps`: the maps of the lines over a trivialised base.
* `RealAlgebraic.exists_trivialisation`: the trivialisation.
-/

open Polynomial Set Topology

namespace RealAlgebraic

variable {n : ℕ}

/-- The point with parameter `t` and coordinates `s`. -/
def withParameter {σ : Type*} (t : ℝ) (s : σ → ℝ) : Option σ → ℝ :=
  fun o => o.elim t s

/-- The point depends continuously on parameter and coordinates. -/
theorem continuous_withParameter {σ : Type*} :
    Continuous fun z : ℝ × (σ → ℝ) => withParameter z.1 z.2 :=
  continuous_pi fun o => by
    cases o with
    | none => exact continuous_fst
    | some i =>
      show Continuous fun z : ℝ × (σ → ℝ) => z.2 i
      fun_prop

/-- The substitution `xᵢ = T vᵢ + (0, s)ᵢ`, the parameter left alone. -/
noncomputable def shearedParameter (v : Fin (n + 1) → ℝ) :
    MvPolynomial (Option (Fin (n + 1))) ℝ →+* (MvPolynomial (Option (Fin n)) ℝ)[X] :=
  ((Polynomial.mapRingHom
      (MvPolynomial.optionEquivRight ℝ (Fin n)).symm.toAlgHom.toRingHom).comp
    (sheared fun i => Polynomial.C (v i))).comp
      (MvPolynomial.optionEquivRight ℝ (Fin (n + 1))).toAlgHom.toRingHom

/-- A coefficient in the parameter alone takes its value at the parameter. -/
theorem eval_optionEquivRight_symm_C {σ : Type*} (g : ℝ[X]) (t : ℝ) (s : σ → ℝ) :
    MvPolynomial.eval (withParameter t s)
      ((MvPolynomial.optionEquivRight ℝ σ).symm (MvPolynomial.C g)) = g.eval t := by
  have h : ((MvPolynomial.eval (withParameter t s)).comp
      (MvPolynomial.optionEquivRight ℝ σ).symm.toAlgHom.toRingHom).comp MvPolynomial.C =
        Polynomial.evalRingHom t := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_
    · simp [MvPolynomial.optionEquivRight]
    · simp [MvPolynomial.optionEquivRight, withParameter]
  exact RingHom.congr_fun h g

/-- A coordinate stays a coordinate. -/
theorem eval_optionEquivRight_symm_X {σ : Type*} (i : σ) (t : ℝ) (s : σ → ℝ) :
    MvPolynomial.eval (withParameter t s)
      ((MvPolynomial.optionEquivRight ℝ σ).symm (MvPolynomial.X i)) = s i := by
  rw [← MvPolynomial.optionEquivRight_X_some ℝ σ i, AlgEquiv.symm_apply_apply]
  simp [withParameter]

/-- Evaluating the sheared polynomial is evaluating at `u • v + (0, s)`. -/
theorem eval_shearedParameter (v : Fin (n + 1) → ℝ) (p : MvPolynomial (Option (Fin (n + 1))) ℝ)
    (t u : ℝ) (s : Fin n → ℝ) :
    ((shearedParameter v p).map (MvPolynomial.eval (withParameter t s))).eval u =
      MvPolynomial.eval (withParameter t (u • v + Fin.cons (α := fun _ => ℝ) 0 s)) p := by
  have h : ((Polynomial.evalRingHom u).comp
      (Polynomial.mapRingHom (MvPolynomial.eval (withParameter t s)))).comp (shearedParameter v) =
        MvPolynomial.eval (withParameter t (u • v + Fin.cons (α := fun _ => ℝ) 0 s)) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp [shearedParameter, sheared]
    · rcases i with _ | i
      · simp [shearedParameter, sheared, withParameter]
      · refine Fin.cases ?_ (fun j => ?_) i <;> simp [shearedParameter, sheared, withParameter] <;>
          ring
  exact RingHom.congr_fun h p

/-- The leading coefficient in the direction `v`, a polynomial in the parameter alone. -/
noncomputable def leadingInDirection (v : Fin (n + 1) → ℝ)
    (p : MvPolynomial (Option (Fin (n + 1))) ℝ) : ℝ[X] :=
  MvPolynomial.eval (fun i => Polynomial.C (v i))
    (MvPolynomial.homogeneousComponent (MvPolynomial.optionEquivRight ℝ _ p).totalDegree
      (MvPolynomial.optionEquivRight ℝ _ p))

/-- Some direction is transverse and has nonzero leading coefficients for finitely many nonzero
polynomials. -/
theorem exists_direction (P : Finset (MvPolynomial (Option (Fin (n + 1))) ℝ)) :
    ∃ v : Fin (n + 1) → ℝ, v 0 ≠ 0 ∧ ∀ p ∈ P, p ≠ 0 → leadingInDirection v p ≠ 0 := by
  classical
  set Φ := MvPolynomial.optionEquivRight ℝ (Fin (n + 1))
  set H : MvPolynomial (Fin (n + 1)) ℝ[X] := MvPolynomial.X 0 *
    ∏ p ∈ P.filter (· ≠ 0), MvPolynomial.homogeneousComponent (Φ p).totalDegree (Φ p) with hH
  have hne : H ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun p hp =>
    homogeneousComponent_totalDegree_ne_zero
      ((map_ne_zero_iff _ Φ.injective).2 (Finset.mem_filter.1 hp).2))
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hne
  obtain ⟨t, ht⟩ : ∃ t, (H.coeff d).eval t ≠ 0 := by
    by_contra! h
    exact hd (Polynomial.funext fun x => by rw [h x, eval_zero])
  obtain ⟨v, hv⟩ : ∃ v : Fin (n + 1) → ℝ,
      MvPolynomial.eval v (MvPolynomial.map (Polynomial.evalRingHom t) H) ≠ 0 := by
    by_contra! h
    refine ht ?_
    have h0 : MvPolynomial.map (Polynomial.evalRingHom t) H = 0 :=
      MvPolynomial.funext fun x => by rw [h x, map_zero]
    simpa [MvPolynomial.coeff_map] using congrArg (MvPolynomial.coeff d) h0
  have key : MvPolynomial.eval (fun i => Polynomial.C (v i)) H ≠ 0 := fun h => hv <| by
    have hc : (Polynomial.evalRingHom t).comp (MvPolynomial.eval fun i => Polynomial.C (v i)) =
        (MvPolynomial.eval v).comp (MvPolynomial.map (Polynomial.evalRingHom t)) :=
      MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp
    have := RingHom.congr_fun hc H
    simpa [h] using this.symm
  rw [hH, map_mul, MvPolynomial.eval_X, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at key
  exact ⟨v, fun h => key.1 (by simp [h]), fun p hp hp0 =>
    key.2 p (Finset.mem_filter.2 ⟨hp, hp0⟩)⟩

/-- After scaling by a multiple `ℓ` of the leading coefficient the sheared polynomial is monic. -/
theorem exists_monic_sheared (v : Fin (n + 1) → ℝ)
    (p : MvPolynomial (Option (Fin (n + 1))) ℝ) {ℓ : ℝ[X]} (hℓ : leadingInDirection v p ∣ ℓ) :
    ∃ M : (MvPolynomial (Option (Fin n)) ℝ)[X], M.Monic ∧
      ∀ (t u : ℝ) (s : Fin n → ℝ), ℓ.eval t ≠ 0 →
        ((M.map (MvPolynomial.eval (withParameter t s))).eval (ℓ.eval t * u) = 0 ↔
          MvPolynomial.eval (withParameter t (u • v + Fin.cons (α := fun _ => ℝ) 0 s)) p = 0) := by
  obtain ⟨b, rfl⟩ := hℓ
  set a := leadingInDirection v p with ha
  set q := MvPolynomial.optionEquivRight ℝ _ p
  set D := q.totalDegree
  set ψ := (MvPolynomial.optionEquivRight ℝ (Fin n)).symm with hψ
  set N := shearedParameter v p with hN
  have hdeg : N.natDegree ≤ D ∧ N.coeff D = ψ (MvPolynomial.C a) := by
    obtain ⟨h1, h2⟩ := natDegree_sheared_le (fun i => Polynomial.C (v i)) q
    refine ⟨natDegree_map_le.trans h1, ?_⟩
    simp only [hN, shearedParameter, RingHom.comp_apply, coe_mapRingHom, coeff_map]
    exact congrArg ψ h2
  set c : Fin D → MvPolynomial (Option (Fin n)) ℝ := fun i =>
    ψ (MvPolynomial.C (b * (a * b) ^ (D - 1 - i))) * N.coeff i with hc
  refine ⟨X ^ D + ∑ i : Fin D, C (c i) * X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _),
    fun t u s ht => ?_⟩
  set ev := MvPolynomial.eval (withParameter t s) with hev
  rw [← eval_shearedParameter, ← hN,
    eval_eq_sum_range' (lt_of_le_of_lt (natDegree_map_le.trans hdeg.1) D.lt_succ_self),
    Finset.sum_range_succ, Finset.sum_range]
  simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum, Polynomial.map_mul,
    map_C, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, coeff_map, hdeg.2, hc,
    map_mul, hev, hψ, eval_optionEquivRight_symm_C]
  rw [eval_mul] at ht
  rcases Nat.eq_zero_or_pos D with hD | hD
  · have : IsEmpty (Fin D) := by rw [hD]; infer_instance
    simp [hD, left_ne_zero_of_mul ht]
  have key : ∀ x : ℝ, (x * u) ^ D = x ^ (D - 1) * x * u ^ D := fun x => by
    rw [← pow_succ, Nat.sub_add_cancel hD, mul_pow]
  refine Iff.trans (Eq.to_iff (congrArg (· = 0) ?_)) (mul_eq_zero_iff_left
    (mul_ne_zero (right_ne_zero_of_mul ht) (pow_ne_zero (D - 1) ht)))
  rw [key, mul_add, Finset.mul_sum, add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (by ring)
  have : (a.eval t * b.eval t) ^ (D - 1 - (i : ℕ)) * (a.eval t * b.eval t) ^ (i : ℕ) =
      (a.eval t * b.eval t) ^ (D - 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  simp only [mul_pow, ← this]
  ring

/-- **The maps of the lines.**  Let monic families `Q i` divide a monic family `W`, let `M` vanish
at the sums of two roots of `W`, and let `g z` and `g₀ z` lie in a connected set on which the
numbers of distinct complex roots of `M` and of the `Q i` are constant.  Then there are
homeomorphisms of the line, continuous in `z`, carrying the real roots at `g₀ z` to those at
`g z`. -/
theorem exists_fibre_maps {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {ι : Type*}
    {Q : ι → Y → ℝ[X]} (hQm : ∀ i y, (Q i y).Monic) {d : ι → ℕ}
    (hQd : ∀ i y, (Q i y).natDegree = d i) (hQc : ∀ i k, Continuous fun y => (Q i y).coeff k)
    {W : Y → ℝ[X]} (hWm : ∀ y, (W y).Monic) {N : ℕ} (hWd : ∀ y, (W y).natDegree = N + 1)
    (hWc : ∀ k, Continuous fun y => (W y).coeff k) (hQW : ∀ i y, Q i y ∣ W y)
    {M : Y → ℝ[X]} (hMm : ∀ y, (M y).Monic) {e : ℕ} (hMd : ∀ y, (M y).natDegree = e)
    (hMc : ∀ k, Continuous fun y => (M y).coeff k)
    (hM : ∀ y r r', ((W y).map (algebraMap ℝ ℂ)).IsRoot r →
      ((W y).map (algebraMap ℝ ℂ)).IsRoot r' → ((M y).map (algebraMap ℝ ℂ)).IsRoot (r + r'))
    {g g₀ : Z → Y} (hg : Continuous g) (hg₀ : Continuous g₀)
    (hC : ∀ z, ∃ C, IsPreconnected C ∧ g z ∈ C ∧ g₀ z ∈ C ∧
      ∀ x ∈ C, ∀ y ∈ C, rootCount (M x) = rootCount (M y) ∧
        ∀ i, rootCount (Q i x) = rootCount (Q i y)) :
    ∃ A B : Z → ℝ → ℝ, Continuous (fun w : Z × ℝ => A w.1 w.2) ∧
      Continuous (fun w : Z × ℝ => B w.1 w.2) ∧
      ∀ z, (∀ u, B z (A z u) = u ∧ A z (B z u) = u) ∧ (g z = g₀ z → ∀ u, A z u = u) ∧
        ∀ i u, (Q i (g z)).IsRoot (A z u) ↔ (Q i (g₀ z)).IsRoot u := by
  classical
  obtain ⟨α, hαc, hαm, hα⟩ := exists_continuous_sortedRe
    (Q := fun y => (W y).map (algebraMap ℝ ℂ)) (fun y => (hWm y).map _)
    (fun y => by rw [(hWm y).natDegree_map, hWd y])
    (fun k => by
      simp only [coeff_map]
      exact Complex.continuous_ofReal.comp (hWc k))
  have hroot : ∀ i y u, (Q i y).IsRoot u → ∃ j ≤ N, α y j = u := fun i y u hu =>
    (hα y u).2 ⟨u, isRoot_map_ofReal_iff.2 (hu.dvd (hQW i y)), Complex.ofReal_re u⟩
  -- along a connected set the equalities among the nodes and their being roots do not change
  have hconst : ∀ z, (∀ j < N, α (g₀ z) (j + 1) = α (g₀ z) j ↔ α (g z) (j + 1) = α (g z) j) ∧
      ∀ i, ∀ j ≤ N, (Q i (g₀ z)).IsRoot (α (g₀ z) j) ↔ (Q i (g z)).IsRoot (α (g z) j) := by
    intro z
    obtain ⟨C, hCc, hz, hz₀, hcnt⟩ := hC z
    obtain ⟨k, ξ, hξc, hξ⟩ := exists_continuous_roots hMm hMd hMc hCc
      (r := rootCount (M (g z))) fun y hy => (hcnt y hy _ hz).1
    have hind : ∀ j ≤ N, ∃ l, EqOn (fun y => 2 * α y j) (ξ l) C := fun j hj => by
      refine exists_eqOn_of_forall_exists hCc ⟨_, hz⟩ (continuousOn_const.mul (hαc j).continuousOn)
        hξc (fun y hy => (hξ y hy).1.injective) fun y hy => ?_
      obtain ⟨w, hw, hwre⟩ := (hα y _).1 ⟨j, hj, rfl⟩
      obtain ⟨l, hl⟩ := ((hξ y hy).2 (2 * α y j)).1 (isRoot_map_ofReal_iff.1 (by
        have := hM y w _ hw (isRoot_map_conj hw)
        rw [Complex.add_conj, hwre] at this
        exact_mod_cast this))
      exact ⟨l, hl.symm⟩
    choose K hK using hind
    have hKv : ∀ j (hj : j ≤ N), ∀ y ∈ C, 2 * α y j = ξ (K j hj) y := fun j hj y hy => hK j hj hy
    refine ⟨fun j hj => ?_, fun i j hj => ?_⟩
    · have : ∀ y ∈ C, (α y (j + 1) = α y j ↔ K (j + 1) hj = K j hj.le) := fun y hy => by
        rw [← mul_right_inj' (two_ne_zero (α := ℝ)), hKv _ hj y hy, hKv _ hj.le y hy]
        exact (hξ y hy).1.injective.eq_iff
      rw [this _ hz₀, this _ hz]
    · obtain ⟨k', η, hηc, hη⟩ := exists_continuous_roots (hQm i) (hQd i) (hQc i) hCc
        (r := rootCount (Q i (g z))) fun y hy => (hcnt y hy _ hz).2 i
      have hind' : ∀ l, ∃ l', EqOn (fun y => 2 * η l y) (ξ l') C := fun l => by
        refine exists_eqOn_of_forall_exists hCc ⟨_, hz⟩ (continuousOn_const.mul (hηc l))
          hξc (fun y hy => (hξ y hy).1.injective) fun y hy => ?_
        have hr : ((W y).map (algebraMap ℝ ℂ)).IsRoot (η l y : ℂ) :=
          isRoot_map_ofReal_iff.2 ((((hη y hy).2 _).2 ⟨l, rfl⟩).dvd (hQW i y))
        obtain ⟨l', hl'⟩ := ((hξ y hy).2 (2 * η l y)).1 (isRoot_map_ofReal_iff.1 (by
          have := hM y _ _ hr hr
          rw [← two_mul] at this
          exact_mod_cast this))
        exact ⟨l', hl'.symm⟩
      choose K' hK' using hind'
      have : ∀ y ∈ C, ((Q i y).IsRoot (α y j) ↔ ∃ l, K' l = K j hj) := fun y hy => by
        rw [(hη y hy).2]
        refine exists_congr fun l => ?_
        rw [← mul_right_inj' (two_ne_zero (α := ℝ)), hKv j hj y hy,
          show 2 * η l y = ξ (K' l) y from hK' l hy]
        exact (hξ y hy).1.injective.eq_iff
      rw [this _ hz₀, this _ hz]
  refine ⟨fun z u => stretch N (α (g₀ z)) (α (g z)) u, fun z u => stretch N (α (g z)) (α (g₀ z)) u,
    continuous_stretch (fun j => (hαc j).comp (hg₀.comp continuous_fst))
      (fun j => (hαc j).comp (hg.comp continuous_fst)) continuous_snd
      (fun w j hj h => ((hconst w.1).1 j hj).1 h),
    continuous_stretch (fun j => (hαc j).comp (hg.comp continuous_fst))
      (fun j => (hαc j).comp (hg₀.comp continuous_fst)) continuous_snd
      (fun w j hj h => ((hconst w.1).1 j hj).2 h), fun z => ?_⟩
  obtain ⟨hpat, hroots⟩ := hconst z
  have hpat' : ∀ j < N, α (g z) (j + 1) = α (g z) j ↔ α (g₀ z) (j + 1) = α (g₀ z) j :=
    fun j hj => (hpat j hj).symm
  refine ⟨fun u => ⟨stretch_stretch (hαm _) (hαm _) hpat u,
    stretch_stretch (hαm _) (hαm _) hpat' u⟩, fun h u => ?_, fun i u => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp only [h]
    exact stretch_self (hαm _) u
  · obtain ⟨j, hj, hju⟩ := hroot i _ _ h
    simp only at h hju
    have hu : u = α (g₀ z) j := by
      rw [← stretch_stretch (N := N) (hαm (g₀ z)) (hαm (g z)) hpat u, ← hju,
        stretch_node (hαm _) hpat' hj]
    rw [hu]
    exact (hroots i j hj).2 (hju ▸ h)
  · obtain ⟨j, hj, rfl⟩ := hroot i _ _ h
    show (Q i (g z)).IsRoot (stretch N _ _ _)
    rw [stretch_node (hαm _) hpat hj]
    exact (hroots i j hj).1 h

/-- **Trivialisation over an interval.**  Off finitely many values of the parameter the zero sets
of finitely many polynomials are moved to one another by homeomorphisms of the space that depend
continuously on the parameter, over every interval. -/
theorem exists_trivialisation (n : ℕ) (P : Finset (MvPolynomial (Option (Fin n)) ℝ)) :
    ∃ E : Finset ℝ, ∀ I : Set ℝ, IsPreconnected I → Disjoint I ↑E → ∀ c : I,
      ∃ F G : I → (Fin n → ℝ) → (Fin n → ℝ),
        Continuous (fun z : I × (Fin n → ℝ) => F z.1 z.2) ∧
        Continuous (fun z : I × (Fin n → ℝ) => G z.1 z.2) ∧
        (∀ t s, G t (F t s) = s ∧ F t (G t s) = s) ∧ (∀ s, F c s = s) ∧
        ∀ p ∈ P, ∀ (t : I) s, MvPolynomial.eval (withParameter t (F t s)) p = 0 ↔
          MvPolynomial.eval (withParameter c s) p = 0 := by
  classical
  induction n with
  | zero =>
    set f : MvPolynomial (Option (Fin 0)) ℝ → ℝ[X] := fun p =>
      MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) p with hf
    have hfe : ∀ p t (s : Fin 0 → ℝ), (f p).eval t = MvPolynomial.eval (withParameter t s) p := by
      intro p t s
      have h : (Polynomial.evalRingHom t).comp
          (MvPolynomial.eval₂Hom Polynomial.C fun _ : Option (Fin 0) => Polynomial.X) =
          MvPolynomial.eval (withParameter t s) := by
        refine MvPolynomial.ringHom_ext (fun r => by simp) fun o => ?_
        rcases o with _ | i
        · simp [withParameter]
        · exact i.elim0
      exact RingHom.congr_fun h p
    refine ⟨P.biUnion fun p => (f p).roots.toFinset, fun I _ hE c =>
      ⟨fun _ s => s, fun _ s => s, continuous_snd, continuous_snd, fun _ _ => ⟨rfl, rfl⟩,
        fun _ => rfl, fun p hp t s => ?_⟩⟩
    rw [← hfe, ← hfe]
    by_cases h0 : f p = 0
    · simp [h0]
    have : ∀ t : I, (f p).eval (t : ℝ) ≠ 0 := fun t h => Set.disjoint_left.1 hE t.2
      (Finset.mem_biUnion.2 ⟨p, hp, by rw [Multiset.mem_toFinset, mem_roots h0]; exact h⟩)
    simp [this]
  | succ n ih =>
    obtain ⟨v, hv0, hv⟩ := exists_direction P
    set P' := P.filter (· ≠ 0) with hP'
    set ℓ : ℝ[X] := ∏ p ∈ P', leadingInDirection v p with hℓ
    have hℓ0 : ℓ ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
      hv p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
    choose Mp hMpm hMp using fun p : P' =>
      exists_monic_sheared v p.1 (ℓ := ℓ) (Finset.dvd_prod_of_mem _ p.2)
    set W : (MvPolynomial (Option (Fin n)) ℝ)[X] := Polynomial.X * ∏ p, Mp p with hW
    have hWm : W.Monic := monic_X.mul (monic_prod_of_monic _ _ fun p _ => hMpm p)
    obtain ⟨N, hN⟩ : ∃ N, W.natDegree = N + 1 := Nat.exists_eq_succ_of_ne_zero <| by
      rw [hW, monic_X.natDegree_mul (monic_prod_of_monic _ _ fun p _ => hMpm p), natDegree_X]
      omega
    obtain ⟨S, hSm, hS⟩ := exists_rootSum_polynomial hWm
    obtain ⟨TS, hTS⟩ := exists_rootCount_polynomials hSm
    choose T hT using fun p : P' => exists_rootCount_polynomials (hMpm p)
    obtain ⟨E, hE⟩ := ih (TS ∪ Finset.univ.biUnion T)
    refine ⟨E ∪ ℓ.roots.toFinset, fun I hI hdis c => ?_⟩
    rw [Finset.coe_union, Set.disjoint_union_right] at hdis
    obtain ⟨F, G, hFc, hGc, hFG, hFid, hF⟩ := hE I hI hdis.1 c
    have hℓI : ∀ t : I, ℓ.eval (t : ℝ) ≠ 0 := fun t h => Set.disjoint_left.1 hdis.2 t.2
      (by rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hℓ0]; exact h)
    have : PreconnectedSpace I := Subtype.preconnectedSpace hI
    have hev : ∀ (R : (MvPolynomial (Option (Fin n)) ℝ)[X]) k,
        Continuous fun y : Option (Fin n) → ℝ => (R.map (MvPolynomial.eval y)).coeff k :=
      fun R k => by
        simp only [coeff_map]
        exact MvPolynomial.continuous_eval _
    have hmap : ∀ (R : (MvPolynomial (Option (Fin n)) ℝ)[X]) (y : Option (Fin n) → ℝ),
        (R.map (MvPolynomial.eval y)).map (algebraMap ℝ ℂ) =
          R.map ((algebraMap ℝ ℂ).comp (MvPolynomial.eval y)) := fun R y => Polynomial.map_map _ _ _
    obtain ⟨A, B, hAc, hBc, hAB⟩ := exists_fibre_maps
      (Q := fun (p : P') y => (Mp p).map (MvPolynomial.eval y)) (fun p y => (hMpm p).map _)
      (fun p y => (hMpm p).natDegree_map _) (fun p => hev _)
      (W := fun y => W.map (MvPolynomial.eval y)) (fun y => hWm.map _)
      (fun y => (hWm.natDegree_map _).trans hN) (hev W)
      (fun p y => Polynomial.map_dvd _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ p)).trans
        (dvd_mul_left _ _)))
      (M := fun y => S.map (MvPolynomial.eval y)) (fun y => hSm.map _)
      (fun y => hSm.natDegree_map _) (hev S)
      (fun y r r' hr hr' => by
        rw [hmap] at hr hr' ⊢
        exact hS _ r r' hr hr')
      (g := fun z : I × (Fin n → ℝ) => withParameter z.1 (F z.1 z.2))
      (g₀ := fun z : I × (Fin n → ℝ) => withParameter c z.2)
      (continuous_withParameter.comp ((continuous_subtype_val.comp continuous_fst).prodMk hFc))
      (continuous_withParameter.comp (continuous_const.prodMk continuous_snd))
      (fun z => ⟨range fun t : I => withParameter (t : ℝ) (F t z.2),
        isPreconnected_range (continuous_withParameter.comp (continuous_subtype_val.prodMk
          (hFc.comp (continuous_id.prodMk continuous_const)))), ⟨z.1, rfl⟩,
        ⟨c, by simp [hFid]⟩, by
        rintro _ ⟨t, rfl⟩ _ ⟨t', rfl⟩
        exact ⟨hTS _ _ fun q hq => (hF q (Finset.mem_union_left _ hq) t z.2).trans
            (hF q (Finset.mem_union_left _ hq) t' z.2).symm,
          fun p => hT p _ _ fun q hq => (hF q (Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨p, Finset.mem_univ p, hq⟩)) t z.2).trans
            (hF q (Finset.mem_union_right _
              (Finset.mem_biUnion.2 ⟨p, Finset.mem_univ p, hq⟩)) t' z.2).symm⟩⟩)
    let line : (Fin (n + 1) → ℝ) → ℝ := fun x => x 0 / v 0
    let base : (Fin (n + 1) → ℝ) → Fin n → ℝ := fun x i => x i.succ - x 0 / v 0 * v i.succ
    let join : ℝ → (Fin n → ℝ) → Fin (n + 1) → ℝ := fun u s =>
      u • v + Fin.cons (α := fun _ => ℝ) 0 s
    have hline : ∀ u s, line (join u s) = u := fun u s => by simp [line, join, hv0]
    have hbase : ∀ u s, base (join u s) = s := fun u s => funext fun i => by
      simp [base, join, hv0]
    have hjoin : ∀ x, join (line x) (base x) = x := fun x =>
      funext fun i => Fin.cases (by simp [line, base, join, hv0])
        (fun j => by simp [line, base, join]) i
    have hlc : Continuous line := by fun_prop
    have hbc : Continuous base := by fun_prop
    have hjc : ∀ {Y : Type} [TopologicalSpace Y] {f : Y → ℝ} {h : Y → Fin n → ℝ},
        Continuous f → Continuous h → Continuous fun y => join (f y) (h y) := by
      intro Y _ f h hf hh
      refine (hf.smul continuous_const).add (continuous_pi fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using continuous_const
      · simp only [Fin.cons_succ]
        exact (continuous_apply j).comp hh
    have hℓc : Continuous fun t : I => ℓ.eval (t : ℝ) :=
      ℓ.continuous.comp continuous_subtype_val
    refine ⟨fun t x => join (A (t, base x) (ℓ.eval (c : ℝ) * line x) / ℓ.eval (t : ℝ))
        (F t (base x)),
      fun t x => join (B (t, G t (base x)) (ℓ.eval (t : ℝ) * line x) / ℓ.eval (c : ℝ))
        (G t (base x)), ?_, ?_, fun t x => ⟨?_, ?_⟩, fun x => ?_, fun p hp t x => ?_⟩
    · exact hjc (((hAc.comp ((continuous_fst.prodMk (hbc.comp continuous_snd)).prodMk
        (continuous_const.mul (hlc.comp continuous_snd))))).div
          (hℓc.comp continuous_fst) fun z => hℓI z.1)
        (hFc.comp (continuous_fst.prodMk (hbc.comp continuous_snd)))
    · have hG' : Continuous fun z : I × (Fin (n + 1) → ℝ) => G z.1 (base z.2) :=
        hGc.comp (continuous_fst.prodMk (hbc.comp continuous_snd))
      exact hjc ((hBc.comp ((continuous_fst.prodMk hG').prodMk
        ((hℓc.comp continuous_fst).mul (hlc.comp continuous_snd)))).div_const _) hG'
    · simp only [hline, hbase, (hFG t _).1]
      rw [mul_div_cancel₀ _ (hℓI t), ((hAB _).1 _).1, mul_div_cancel_left₀ _ (hℓI c), hjoin]
    · simp only [hline, hbase, (hFG t _).2]
      rw [mul_div_cancel₀ _ (hℓI c), ((hAB _).1 _).2, mul_div_cancel_left₀ _ (hℓI t), hjoin]
    · simp only [hFid]
      rw [(hAB (c, base x)).2.1 (by simp [hFid]), mul_div_cancel_left₀ _ (hℓI c), hjoin]
    · by_cases hp0 : p = 0
      · simp [hp0]
      have hp' : p ∈ P' := Finset.mem_filter.2 ⟨hp, hp0⟩
      have h1 := hMp ⟨p, hp'⟩ t (A (t, base x) (ℓ.eval (c : ℝ) * line x) / ℓ.eval (t : ℝ))
        (F t (base x)) (hℓI t)
      rw [mul_div_cancel₀ _ (hℓI t)] at h1
      have h2 := hMp ⟨p, hp'⟩ c (line x) (base x) (hℓI c)
      rw [show (line x) • v + Fin.cons (α := fun _ => ℝ) 0 (base x) = x from hjoin x] at h2
      exact h1.symm.trans (((hAB (t, base x)).2.2 ⟨p, hp'⟩ _).trans h2)

end RealAlgebraic
