/-
A regular choice from pairs spanning the kernel of the circle algebra, over any field.
-/
import Canon.Lemmas.Dowlin.RegularPairs
import Canon.Lemmas.TopologicalTheories.KH.Unoriented.CircleField
import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# A regular choice from pairs, over any field

`Dowlin.exists_regular_picks` holds over every field.  The only step that used the characteristic
is the choice of one linear form from each pair: that the products add up to zero is used through
the derivation in the direction of a point in place of polarisation, so that no half is needed,
and that the ideal of the squares has no linear forms is read off from its coefficients.

## Main results

* `FarTopology.KH.exists_pick_span_field`, `FarTopology.KH.exists_regular_picks_field`.
* `FarTopology.KH.hasPairsHomology_circleKernel_field`.
-/

open MvPolynomial Module Dowlin

namespace FarTopology.KH

variable {K : Type*} [Field K] {σ C : Type*}

/-- **The largest span of one linear form from each pair** contains both forms of every pair, if
the products add up to zero. -/
theorem exists_pick_span_field [Fintype σ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Bool → ι → MvPolynomial σ K) (hf : ∀ b i, (f b i).IsHomogeneous 1)
    (hsum : ∑ i, f true i * f false i = 0) :
    ∃ b : ι → Bool, ∀ c i, f c i ∈ Submodule.span K (Set.range fun i => f (b i) i) := by
  obtain ⟨b, hb⟩ := Finite.exists_max fun b : ι → Bool =>
    finrank K ↥(Submodule.span K (Set.range fun i => f (b i) i))
  refine ⟨b, ?_⟩
  set W := Submodule.span K (Set.range fun i => f (b i) i)
  by_contra hne
  simp only [not_forall] at hne
  obtain ⟨c, i₀, hc⟩ := hne
  have hq : ∀ i, f (b i) i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  obtain rfl : c = !b i₀ := by
    by_contra h
    rw [Bool.eq_not] at h
    exact hc ((not_not.1 h) ▸ hq i₀)
  obtain ⟨lam, hlam, hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
  let v : σ → K := fun s => lam (X s)
  have hv : ∀ h : MvPolynomial σ K, h.IsHomogeneous 1 → eval v h = lam h := by
    intro h hh
    rw [eq_sum_of_isHomogeneous_one hh]
    simp [v, map_sum]
  have hqv : ∀ i, eval v (f (b i) i) = 0 := fun i => by
    rw [hv _ (hf _ _)]
    have := Submodule.mem_map_of_mem (f := lam) (hq i)
    rwa [hW, Submodule.mem_bot] at this
  have hsum' : ∑ i, f (b i) i * f (!b i) i = 0 := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun i _ => by cases b i <;> simp [mul_comm]
  have hrel : ∑ i, eval v (f (!b i) i) • f (b i) i = 0 := by
    let D : Derivation K (MvPolynomial σ K) (MvPolynomial σ K) :=
      mkDerivation K fun s => MvPolynomial.C (v s)
    have hD : ∀ h : MvPolynomial σ K, h.IsHomogeneous 1 → D h = MvPolynomial.C (eval v h) := by
      intro h hh
      rw [eq_sum_of_isHomogeneous_one hh]
      simp [D, mkDerivation_X, map_sum, smul_eq_C_mul]
    have h := congrArg D hsum'
    simpa [Derivation.leibniz, hD _ (hf _ _), hqv, smul_eq_C_mul, mul_comm] using h
  let b' := Function.update b i₀ (!b i₀)
  set W' := Submodule.span K (Set.range fun i => f (b' i) i)
  have hoff : ∀ i, i ≠ i₀ → f (b i) i ∈ W' := fun i hi =>
    Submodule.subset_span ⟨i, by simp [b', Function.update_of_ne hi]⟩
  have hnew : f (!b i₀) i₀ ∈ W' := Submodule.subset_span ⟨i₀, by simp [b']⟩
  have hold : f (b i₀) i₀ ∈ W' := by
    have hne0 : eval v (f (!b i₀) i₀) ≠ 0 := by rwa [hv _ (hf _ _)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_eq_zero_iff_eq_neg] at hrel
    rw [← W'.smul_mem_iff hne0, hrel]
    exact W'.neg_mem (W'.sum_mem fun i hi => W'.smul_mem _ (hoff i (Finset.ne_of_mem_erase hi)))
  have hle : W ≤ W' := Submodule.span_le.2 <| Set.range_subset_iff.2 fun i => by
    rcases eq_or_ne i i₀ with rfl | hi
    · exact hold
    · exact hoff i hi
  have : FiniteDimensional K ↥W' := FiniteDimensional.span_of_finite K (Set.finite_range _)
  exact absurd (hb b') (not_le.2
    (Submodule.finrank_lt_finrank_of_lt (hle.lt_of_not_ge fun h => hc (h hnew))))

variable [Fintype σ] [Fintype C] (φ : MvPolynomial σ K →ₐ[K] MvPolynomial C K)
  (hφ : ∀ s, (φ (X s)).IsHomogeneous 1) (hsurj : Function.Surjective φ)

variable [Nonempty C] [DecidableEq C]

include hφ hsurj in
/-- **A regular choice from the pairs.**  If the entries of pairs of degrees `(j, 2 - j)`, one
fewer than the variables, span the preimage of the squares and their products add up to zero,
some choice of one entry from each pair, in some order, is regular and spans it; an entry of
degree two is chosen from every quadratic pair.  There is one fewer quadratic pair than
circles. -/
theorem exists_regular_picks_field {l : List (MvPolynomial σ K × MvPolynomial σ K × ℤ)}
    (hdeg : ∀ p ∈ l, ∃ i : ℕ, i ≤ 2 ∧ p.2.2 = i ∧ p.1.IsHomogeneous i ∧
      p.2.1.IsHomogeneous (2 - i))
    (hmem : ∀ p ∈ l, φ p.1 ∈ squareIdeal K C ∧ φ p.2.1 ∈ squareIdeal K C)
    (hspan : (squareIdeal K C).comap φ ≤ Ideal.span {x | ∃ p ∈ l, x = p.1 ∨ x = p.2.1})
    (hlen : l.length + 1 = Fintype.card σ)
    (hsum : (l.map fun p => p.1 * p.2.1).sum = 0) :
    ∃ L : List (Pick (MvPolynomial σ K)), (L.map Prod.fst).Perm l ∧
      IsRegularPicks L (⊥ : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) ∧
      pickModule L (⊥ : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) =
        (squareIdeal K C).comap φ ∧
      (L.map pickShift).sum = 2 * (l.countP fun p => decide (p.2.2 = 2)) ∧
      (l.countP fun p => !decide (p.2.2 = 1)) + 1 = Fintype.card C := by
  classical
  -- the pairs of linear forms and the others
  set Ll := l.filter fun p => decide (p.2.2 = 1) with hLl
  set Lq := l.filter fun p => !decide (p.2.2 = 1) with hLq
  let quad : (MvPolynomial σ K × MvPolynomial σ K × ℤ) → Pick (MvPolynomial σ K) :=
    fun p => (p, decide (p.2.2 = 2))
  have hlin : ∀ p ∈ Ll, p.1.IsHomogeneous 1 ∧ p.2.1.IsHomogeneous 1 := by
    intro p hp
    obtain ⟨hpl, hj⟩ := List.mem_filter.1 hp
    obtain ⟨i, -, hji, h₁, h₂⟩ := hdeg p hpl
    obtain rfl : i = 1 := by simpa [hji] using hj
    exact ⟨h₁, h₂⟩
  have hquad : ∀ p ∈ Lq, (pickScalar (quad p)).IsHomogeneous 2 ∧
      φ (pickScalar (quad p)) ∈ squareIdeal K C ∧
      ∀ x, x = p.1 ∨ x = p.2.1 → x = 0 ∨ x = pickScalar (quad p) := by
    intro p hp
    obtain ⟨hpl, hj⟩ := List.mem_filter.1 hp
    obtain ⟨i, hi, hji, h₁, h₂⟩ := hdeg p hpl
    obtain ⟨m₁, m₂⟩ := hmem p hpl
    have hconst : ∀ x : MvPolynomial σ K, x.IsHomogeneous 0 → φ x ∈ squareIdeal K C → x = 0 := by
      intro x hx hxm
      rw [eq_C_of_isHomogeneous_zero hx] at hxm ⊢
      rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq] at hxm
      rw [eq_zero_of_C_mem hxm, map_zero]
    have hi1 : i ≠ 1 := by
      rintro rfl
      simp [hji] at hj
    rcases (show i = 0 ∨ i = 2 by omega) with rfl | rfl
    · have hq : pickScalar (quad p) = p.2.1 := by simp [quad, pickScalar, hji]
      rw [hq]
      refine ⟨h₂, m₂, ?_⟩
      rintro x (rfl | rfl)
      · exact Or.inl (hconst _ h₁ m₁)
      · exact Or.inr rfl
    · have hq : pickScalar (quad p) = p.1 := by simp [quad, pickScalar, hji]
      rw [hq]
      refine ⟨h₁, m₁, ?_⟩
      rintro x (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl (hconst _ h₂ m₂)
  have hsumLl : ∑ i : Fin Ll.length, (Ll.get i).1 * (Ll.get i).2.1 = 0 := by
    have hperm := ((List.filter_append_perm (fun p => decide (p.2.2 = 1)) l).map
      fun p => p.1 * p.2.1).sum_eq
    rw [List.map_append, List.sum_append, hsum] at hperm
    have hzero : (Lq.map fun p => p.1 * p.2.1).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨-, -, hz⟩ := hquad p hp
      rcases hz p.1 (Or.inl rfl) with h | h
      · rw [h, zero_mul]
      · rcases hz p.2.1 (Or.inr rfl) with h' | h'
        · rw [h', mul_zero]
        · obtain ⟨hpl, hj⟩ := List.mem_filter.1 hp
          obtain ⟨i, hi, hji, h₁, h₂⟩ := hdeg p hpl
          have hh := (hquad p hp).1
          by_contra hne
          obtain ⟨hn₁, hn₂⟩ := mul_ne_zero_iff.1 hne
          have e₁ := h₁.inj_right (h ▸ hh) hn₁
          have e₂ := h₂.inj_right (h' ▸ hh) hn₂
          omega
    rw [← hLl, ← hLq, hzero, add_zero] at hperm
    rw [← hperm]
    conv_rhs => rw [← List.ofFn_get Ll]
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  obtain ⟨b, hb⟩ := exists_pick_span_field (fun c i => cond c (Ll.get i).1 (Ll.get i).2.1)
    (fun c i => by
      obtain ⟨h₁, h₂⟩ := hlin _ (List.get_mem Ll i)
      cases c
      · exact h₂
      · exact h₁) hsumLl
  let Lp : List (Pick (MvPolynomial σ K)) := List.ofFn fun i => (Ll.get i, b i)
  let Qp : List (Pick (MvPolynomial σ K)) := Lq.map quad
  have hLpfst : Lp.map Prod.fst = Ll := by
    simp only [Lp, List.map_ofFn]
    exact List.ofFn_get Ll
  have hQpfst : Qp.map Prod.fst = Lq := by simp [Qp, quad, Function.comp_def]
  -- the linear choices
  set W := spanList K (Lp.map pickScalar) with hWdef
  have hWmem : ∀ p ∈ Ll, ∀ x, x = p.1 ∨ x = p.2.1 → x ∈ W := by
    intro p hp x hx
    obtain ⟨i, rfl⟩ := List.get_of_mem hp
    have hsub : Submodule.span K (Set.range fun i => cond (b i) (Ll.get i).1 (Ll.get i).2.1) ≤
        W := by
      refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact List.mem_map.2 ⟨(Ll.get i, b i), List.mem_ofFn.2 ⟨i, rfl⟩, rfl⟩
    rcases hx with rfl | rfl
    · exact hsub (hb true i)
    · exact hsub (hb false i)
  have hWle : W ≤ linearKernel φ := by
    rw [hWdef, Submodule.span_le]
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    obtain ⟨h₁, h₂⟩ := hlin _ (List.get_mem Ll i)
    have hm := hmem _ (List.mem_filter.1 (List.get_mem Ll i)).1
    have key : ∀ y : MvPolynomial σ K, y.IsHomogeneous 1 → φ y ∈ squareIdeal K C →
        y ∈ linearKernel φ := fun y hy hym =>
      ⟨hy, linear_eq_zero_of_mem (isHomogeneous_map φ hφ hy) hym⟩
    cases b i <;> simp only [pickScalar, cond_true, cond_false]
    · exact key _ h₂ hm.2
    · exact key _ h₁ hm.1
  have hG : ∀ x ∈ {x | ∃ p ∈ l, x = p.1 ∨ x = p.2.1},
      x ∈ W ∧ x.IsHomogeneous 1 ∨ x ∈ Qp.map pickScalar ∨ x = 0 := by
    rintro x ⟨p, hp, hx⟩
    by_cases hj : p.2.2 = 1
    · have hpL : p ∈ Ll := List.mem_filter.2 ⟨hp, by simpa using hj⟩
      exact Or.inl ⟨hWmem p hpL x hx, by rcases hx with rfl | rfl <;> simp [hlin p hpL]⟩
    · have hpL : p ∈ Lq := List.mem_filter.2 ⟨hp, by simpa using hj⟩
      rcases (hquad p hpL).2.2 x hx with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl (h ▸ List.mem_map_of_mem (List.mem_map_of_mem hpL)))
  have hQhom : ∀ x ∈ Qp.map pickScalar, x.IsHomogeneous 2 ∧ φ x ∈ squareIdeal K C := by
    intro x hx
    simp only [Qp, List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨(hquad p hp).1, (hquad p hp).2.1⟩
  have hkerW : linearKernel φ ≤ W := by
    intro x hx
    have hxspan : x ∈ Ideal.span {x | ∃ p ∈ l, x = p.1 ∨ x = p.2.1} :=
      hspan (show φ x ∈ squareIdeal K C by rw [show φ x = 0 from hx.2]; exact zero_mem _)
    have h := mem_span_of_mem_ideal_span (d := 1) (fun g hg => by
      rcases hG g hg with h | h | h
      · exact ⟨1, le_rfl, h.2⟩
      · exact ⟨2, one_le_two, (hQhom g h).1⟩
      · exact ⟨1, le_rfl, h ▸ isHomogeneous_zero σ K 1⟩) hx.1 hxspan
    refine (Submodule.span_le.2 ?_) h
    rintro g ⟨hg, hg1⟩
    rcases hG g hg with h | h | h
    · exact h.1
    · rcases eq_or_ne g 0 with rfl | hne
      · exact zero_mem _
      · exact absurd ((hQhom g h).1.inj_right hg1 hne) (by omega)
    · exact h ▸ zero_mem _
  have hWeq : W = linearKernel φ := le_antisymm hWle hkerW
  -- the quadratic choices, as combinations of squares
  have hu : ∀ x, ∃ u ∈ diffSpan K C, x ∈ Qp.map pickScalar → expand 2 u = φ x := by
    intro x
    by_cases hx : x ∈ Qp.map pickScalar
    · obtain ⟨u, hu, hux⟩ := exists_expand_eq_of_mem (isHomogeneous_map φ hφ (hQhom x hx).1)
        (hQhom x hx).2
      exact ⟨u, hu, fun _ => hux⟩
    · exact ⟨0, zero_mem _, fun h => absurd h hx⟩
  choose u hu hux using hu
  obtain ⟨a₀⟩ := ‹Nonempty C›
  let us := (Qp.map pickScalar).map u
  have hle : homogeneousSubmodule C K 1 ≤ spanList K (X a₀ :: us) := by
    rw [homogeneousSubmodule_one_eq_span_X, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    obtain ⟨sa, hsa, hsaφ⟩ := exists_linear_lift φ hφ hsurj (isHomogeneous_X K a)
    obtain ⟨s₀, hs₀, hs₀φ⟩ := exists_linear_lift φ hφ hsurj (isHomogeneous_X K a₀)
    have hx : sa ^ 2 - s₀ ^ 2 ∈ Ideal.span {x | ∃ p ∈ l, x = p.1 ∨ x = p.2.1} :=
      hspan (by simp [hsaφ, hs₀φ, sq_sub_sq_mem])
    have h := Ideal.mem_map_of_mem φ hx
    rw [Ideal.map_span] at h
    have hmem2 : (X a ^ 2 - X a₀ ^ 2 : MvPolynomial C K) ∈
        Submodule.span K {g | g ∈ {y | ∃ z ∈ Qp.map pickScalar, y = φ z} ∧ g.IsHomogeneous 2} := by
      refine mem_span_of_mem_ideal_span ?_ ((isHomogeneous_X_pow a 2).sub
        (isHomogeneous_X_pow a₀ 2)) ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨2, le_rfl, isHomogeneous_map φ hφ (hQhom z hz).1⟩
      · rw [map_sub, map_pow, map_pow, hsaφ, hs₀φ] at h
        refine (Ideal.span_le.2 ?_) h
        rintro _ ⟨z, hz, rfl⟩
        rcases hG z hz with h' | h' | h'
        · rw [show φ z = 0 from (hWle h'.1).2]
          exact zero_mem _
        · exact Ideal.subset_span ⟨z, h', rfl⟩
        · rw [h', map_zero]
          exact zero_mem _
    have hsub : Submodule.span K
        {g | g ∈ {y | ∃ z ∈ Qp.map pickScalar, y = φ z} ∧ g.IsHomogeneous 2} ≤
          (spanList K us).map (expand 2).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨z, hz, rfl⟩, -⟩
      exact ⟨u z, Submodule.subset_span (List.mem_map_of_mem hz), hux z hz⟩
    obtain ⟨w, hw, hwe⟩ := hsub hmem2
    have hweq : w = X a - X a₀ :=
      expand_injective (n := 2) (by norm_num) (by simpa using hwe)
    rw [SetLike.mem_coe, spanList_cons]
    refine Submodule.mem_sup.2 ⟨X a₀, Submodule.mem_span_singleton_self _, w, hw, ?_⟩
    rw [hweq, add_sub_cancel]
  -- counting
  have hcount : Ll.length + Lq.length + 1 = Fintype.card σ := by
    rw [← hlen, ← (List.filter_append_perm (fun p => decide (p.2.2 = 1)) l).length_eq,
      List.length_append]
  have hk := finrank_linearKernel φ hφ hsurj
  have hWdim : (Lp.map pickScalar).length ≤ finrank K ↥W ∧
      (X a₀ :: us).length ≤ finrank K ↥(spanList K (X a₀ :: us)) ∧
        Lq.length + 1 = Fintype.card C := by
    have h₁ := finrank_spanList_le (K := K) (Lp.map pickScalar)
    have h₂ := finrank_spanList_le (K := K) (X a₀ :: us)
    have : FiniteDimensional K ↥(spanList K (X a₀ :: us)) :=
      FiniteDimensional.span_of_finite K (List.finite_toSet _)
    have h₃ := Submodule.finrank_mono hle
    rw [finrank_homogeneousSubmodule_one] at h₃
    have hWk : finrank K ↥W = finrank K ↥(linearKernel φ) := by rw [hWeq]
    have e₁ : (Lp.map pickScalar).length = Ll.length := by simp [Lp]
    have e₂ : (X a₀ :: us).length = Lq.length + 1 := by simp [us, Qp]
    rw [← hWdef, e₁] at h₁
    rw [e₂] at h₂ ⊢
    rw [e₁]
    omega
  -- regularity
  have hregLp : ∀ L : List (Pick (MvPolynomial σ K)),
      spanList K (L.map pickScalar) ≤ homogeneousSubmodule σ K 1 →
      (L.map pickScalar).length ≤ finrank K ↥(spanList K (L.map pickScalar)) →
      IsRegularPicks L (⊥ : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) := by
    intro L
    induction L with
    | nil => exact fun _ _ => trivial
    | cons p L ih =>
      intro hH hdim
      rw [List.map_cons] at hH hdim
      obtain ⟨hp, hdim'⟩ := spanList_tail hdim
      have hH' : spanList K (L.map pickScalar) ≤ homogeneousSubmodule σ K 1 :=
        le_trans (Submodule.span_mono fun x hx => List.mem_cons_of_mem _ hx) hH
      refine ⟨fun v hv => ?_, ih hH' hdim'⟩
      rw [pickModule_bot, smul_eq_mul] at hv
      rw [pickModule_bot]
      have e : Ideal.span {x | x ∈ L.map pickScalar} =
          Ideal.span (spanList K (L.map pickScalar) : Set (MvPolynomial σ K)) :=
        (Submodule.span_span_of_tower K (MvPolynomial σ K) _).symm
      rw [e] at hv ⊢
      exact mem_span_of_linear_mul_mem hH' (hH (Submodule.subset_span List.mem_cons_self)) hp hv
  have hker : RingHom.ker φ ≤ Ideal.span {x | x ∈ Lp.map pickScalar} := by
    intro x hx
    have h := mem_span_linearKernel φ hφ hsurj hx
    rw [← hWeq] at h
    rwa [hWdef, spanList, Ideal.span, Submodule.span_span_of_tower] at h
  have hregQp : ∀ Q : List (Pick (MvPolynomial σ K)), (∀ p ∈ Q, p ∈ Qp) →
      ((Q.map pickScalar).map u).length ≤ finrank K ↥(spanList K ((Q.map pickScalar).map u)) →
      IsRegularPicks (Q ++ Lp) (⊥ : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) := by
    intro Q
    induction Q with
    | nil => exact fun _ _ => hregLp Lp ((hWle).trans inf_le_left) hWdim.1
    | cons p Q ih =>
      intro hQ hdim
      rw [List.map_cons, List.map_cons] at hdim
      obtain ⟨hp, hdim'⟩ := spanList_tail hdim
      have hQ' : ∀ q ∈ Q, q ∈ Qp := fun q hq => hQ q (List.mem_cons_of_mem _ hq)
      refine ⟨fun v hv => ?_, ih hQ' hdim'⟩
      have hdiff : diffSpan K C ≤ homogeneousSubmodule C K 1 := by
        rw [diffSpan, Submodule.span_le]
        rintro _ ⟨ab, rfl⟩
        exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)
      have hU : spanList K ((Q.map pickScalar).map u) ≤ homogeneousSubmodule C K 1 := by
        rw [spanList, Submodule.span_le]
        intro x hx
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
        exact hdiff (hu z)
      set J := pickModule (Q ++ Lp) (⊥ : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) with hJ
      have hmap : Ideal.map φ J = (Ideal.span (spanList K ((Q.map pickScalar).map u) :
          Set (MvPolynomial C K))).map (expand 2) := by
        rw [hJ, pickModule_bot, Ideal.map_span, spanList, Ideal.span, Ideal.span,
          Submodule.span_span_of_tower, ← Ideal.span, Ideal.map_span]
        refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
        · rintro _ ⟨x, hx, rfl⟩
          simp only [List.map_append, List.mem_append, Set.mem_ofPred_eq] at hx
          rcases hx with hx | hx
          · refine Ideal.subset_span ⟨u x, List.mem_map_of_mem hx, hux x ?_⟩
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
            exact List.mem_map_of_mem (hQ' q hq)
          · rw [show φ x = 0 from (hWle (Submodule.subset_span hx)).2]
            exact zero_mem _
        · rintro _ ⟨y, hy, rfl⟩
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
          refine Ideal.subset_span ⟨x, (by
            simp only [List.map_append, List.mem_append, Set.mem_ofPred_eq]
            exact Or.inl hx), ?_⟩
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          exact (hux _ (List.mem_map_of_mem (hQ' q hq))).symm
      have hJeq : (Ideal.map φ J).comap φ = J := by
        rw [Ideal.comap_map_of_surjective φ hsurj, sup_eq_left]
        refine le_trans (fun x hx => hker hx) ?_
        rw [hJ, pickModule_bot]
        exact Ideal.span_mono fun x hx => by
          simp only [List.map_append, List.mem_append, Set.mem_ofPred_eq]
          exact Or.inr hx
      have hv' : pickScalar p * v ∈ J := hv
      show v ∈ J
      rw [← hJeq, Ideal.mem_comap] at hv' ⊢
      rw [hmap, map_mul, ← hux _ (List.mem_map_of_mem (hQ p List.mem_cons_self))] at hv'
      rw [hmap]
      exact mem_span_expand_of_mul_mem hU (hdiff (hu _)) hp hv'
  refine ⟨Qp ++ Lp, ?_, hregQp Qp (fun _ h => h) ((spanList_tail hWdim.2.1).2), ?_,
    ?_, by rw [← hWdim.2.2, hLq, List.countP_eq_length_filter]⟩
  · rw [List.map_append, hLpfst, hQpfst]
    exact List.perm_append_comm.trans (List.filter_append_perm _ l)
  · rw [pickModule_bot]
    refine le_antisymm (Ideal.span_le.2 fun x hx => ?_) (hspan.trans (Ideal.span_le.2 ?_))
    · simp only [List.map_append, List.mem_append, Set.mem_ofPred_eq] at hx
      rcases hx with hx | hx
      · exact (hQhom x hx).2
      · show φ x ∈ squareIdeal K C
        rw [show φ x = 0 from (hWle (Submodule.subset_span hx)).2]
        exact zero_mem _
    · intro x hx
      rcases hG x hx with h | h | h
      · have h' := h.1
        rw [hWdef] at h'
        have hsub : spanList K (Lp.map pickScalar) ≤
            (Ideal.span {x | x ∈ (Qp ++ Lp).map pickScalar}).restrictScalars K := by
          rw [spanList, Submodule.span_le]
          intro y hy
          refine Ideal.subset_span ?_
          simp only [List.map_append, List.mem_append, Set.mem_ofPred_eq]
          exact Or.inr hy
        exact hsub h'
      · refine Ideal.subset_span ?_
        simp only [List.map_append, List.mem_append, Set.mem_ofPred_eq]
        exact Or.inl h
      · rw [h]
        exact zero_mem _
  · rw [List.map_append, List.sum_append]
    have hLz : (Lp.map pickShift).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      have : (Ll.get i).2.2 = 1 := by simpa using (List.mem_filter.1 (List.get_mem Ll i)).2
      rw [List.get_eq_getElem] at this
      cases b i <;> simp [pickShift, this]
    have hQ2 : ∀ m : List (MvPolynomial σ K × MvPolynomial σ K × ℤ),
        ((m.map quad).map pickShift).sum = 2 * m.countP fun p => decide (p.2.2 = 2) := by
      intro m
      induction m with
      | nil => simp
      | cons p m ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.countP_cons]
        by_cases hp : p.2.2 = 2
        · simp [quad, pickShift, hp]
          ring
        · simp [quad, pickShift, hp]
    rw [hLz, add_zero, hQ2]
    congr 2
    rw [hLq, List.countP_filter]
    refine List.countP_congr fun p _ => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega

include hφ hsurj in
/-- **The homology of the pairs over the ring itself** is the algebra of the circles, generated
by one, shifted by the quadratic pairs with first entry of degree two. -/
theorem hasPairsHomology_circleKernel_field
    {l : List (MvPolynomial σ K × MvPolynomial σ K × ℤ)}
    (hdeg : ∀ p ∈ l, ∃ i : ℕ, i ≤ 2 ∧ p.2.2 = i ∧ p.1.IsHomogeneous i ∧
      p.2.1.IsHomogeneous (2 - i))
    (hmem : ∀ p ∈ l, φ p.1 ∈ squareIdeal K C ∧ φ p.2.1 ∈ squareIdeal K C)
    (hspan : (squareIdeal K C).comap φ ≤ Ideal.span {x | ∃ p ∈ l, x = p.1 ∨ x = p.2.1})
    (hlen : l.length + 1 = Fintype.card σ)
    (hsum : (l.map fun p => p.1 * p.2.1).sum = 0)
    {π : ℤ → MvPolynomial σ K →+ MvPolynomial σ K} (hπ : ∀ d v, π d (π d v) = π d v)
    (hπdeg : ∀ p ∈ l, IsDegree π p.1 p.2.2 ∧ IsDegree π p.2.1 (2 - p.2.2)) {e : ℤ}
    (he : π e 1 = 1) :
    HasPairsHomology l (0 : MvPolynomial σ K →ₗ[MvPolynomial σ K] MvPolynomial σ K) π ⊥
      ((squareIdeal K C).comap φ) (e + 2 * l.countP fun p => decide (p.2.2 = 2)) := by
  obtain ⟨L, hperm, hreg, hpick, hshift, -⟩ :=
    exists_regular_picks_field φ hφ hsurj hdeg hmem hspan hlen hsum
  refine HasPairsHomology.perm ?_ hperm
  rw [← hshift]
  refine hasPairsHomology_of_picks hreg (by simp) (by simp) hπ (by simp)
    (fun p hp => hπdeg _ (hperm.subset (List.mem_map_of_mem hp))) (fun v => ?_) he ?_
  · have h := (hperm.map fun p => p.1 * p.2.1).sum_eq
    rw [hsum, List.map_map] at h
    simp [Function.comp_def] at h
    simp [h]
  · rw [hpick]
    refine ⟨by simp, fun v _ => ⟨v, by simp⟩, fun r => ?_⟩
    simp [LinearMap.range_zero]

end FarTopology.KH
