import Canon.Other.Proofs.Lemmas.FiniteType.Resolution.Grouped
import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension

/-!
# Homotopies by crossing changes in several independent parameters

A family of closed curves over a cube whose members are knots except at finitely many transversal
crossings, each of which happens at one value of one parameter, has alternating sum over the
corners zero on the invariants of order less than the dimension of the cube. The cube is cut until
each parameter passes one critical value; the middle is then a singular knot with one group of
double points for each parameter.

## Main results

* `Canon.IsVassiliev.sum_corners_eq_zero`
-/

noncomputable section

open scoped ContDiff Topology
open Set Function

namespace Canon

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The crossings in a family `H` of closed curves over the unit cube: at the value `value e` of
the parameter `coord e` the branches at the parameters `branch e false` and `branch e true` pass
through one another. Neither branch feels the other parameters, and there are no other meetings. -/
structure CrossingEvents {m : ℕ} (H : (Fin m → ℝ) → ℝ → Space) (E : Type*) where
  /-- The parameter in which the crossing happens. -/
  coord : E → Fin m
  /-- The value of the parameter at which it happens. -/
  value : E → ℝ
  /-- The two branches. -/
  branch : E → Bool → ℝ
  value_mem : ∀ e, value e ∈ Ioo (0 : ℝ) 1
  meet : ∀ s ∈ univ.pi (fun _ => Icc (0 : ℝ) 1), ∀ t t', H s t = H s t' →
    (t : UnitAddCircle) ≠ t' → ∃ e b, s (coord e) = value e ∧
      (t : UnitAddCircle) = branch e b ∧ (t' : UnitAddCircle) = branch e (!b)
  no_triple : ∀ s ∈ univ.pi (fun _ => Icc (0 : ℝ) 1), ∀ r t t', H s r = H s t → H s r = H s t' →
    (r : UnitAddCircle) = t ∨ (r : UnitAddCircle) = t' ∨ (t : UnitAddCircle) = t'
  apply_eq : ∀ e b s s', s (coord e) = s' (coord e) → H s (branch e b) = H s' (branch e b)
  crossing : ∀ e, ∀ s ∈ univ.pi (fun _ => Icc (0 : ℝ) 1), s (coord e) = value e →
    H s (branch e false) = H s (branch e true) ∧
      tripleProduct (deriv (H s) (branch e false)) (deriv (H s) (branch e true))
        (deriv (fun x => H (update s (coord e) x) (branch e false) -
          H (update s (coord e) x) (branch e true)) (value e)) ≠ 0

namespace CrossingEvents

variable {m : ℕ} {H : (Fin m → ℝ) → ℝ → Space} {E : Type*} (X : CrossingEvents H E)

/-- The displacement of the two branches of a crossing, in its parameter. -/
def gap (s : Fin m → ℝ) (e : E) (x : ℝ) : Space :=
  H (update s (X.coord e) x) (X.branch e false) - H (update s (X.coord e) x) (X.branch e true)

/-- The curves at regular parameters are knots. -/
theorem exists_knot (hH : ContDiff ℝ ∞ (uncurry H)) (hper : ∀ s, Periodic (H s) 1)
    (hreg : ∀ s ∈ univ.pi (fun _ => Icc (0 : ℝ) 1), ∀ t, deriv (H s) t ≠ 0) {s : Fin m → ℝ}
    (hs : s ∈ univ.pi fun _ => Icc (0 : ℝ) 1) (hne : ∀ e, s (X.coord e) ≠ X.value e) :
    ∃ K : Knot, K.curve = H s :=
  ⟨Knot.ofCurve (H s) (hH.comp (contDiff_const.prodMk contDiff_id)) (hper s) (hreg s hs)
    fun t t' h => by
      by_contra hn
      obtain ⟨e, b, he, -⟩ := X.meet s hs t t' h hn
      exact hne e he, rfl⟩

/-- Crossings at the same two branches happen in the same parameter. -/
theorem coord_eq (hper : ∀ s, Periodic (H s) 1) {e e' : E} {s : Fin m → ℝ}
    (hs : s ∈ univ.pi fun _ => Icc (0 : ℝ) 1) (he : s (X.coord e) = X.value e) {b : Bool}
    (hf : (X.branch e false : UnitAddCircle) = X.branch e' b)
    (ht : (X.branch e true : UnitAddCircle) = X.branch e' (!b)) :
    X.coord e' = X.coord e := by
  by_contra hne
  refine (X.crossing e s hs he).2 ?_
  have h : ∀ {x y : ℝ}, (x : UnitAddCircle) = y → ∀ u, H u x = H u y := fun {x y} hxy u => by
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hxy)
    simp at hj
    rw [show y = x + j by linarith]
    simpa using ((hper u).int_mul j x).symm
  have hc : (fun x => H (update s (X.coord e) x) (X.branch e false) -
      H (update s (X.coord e) x) (X.branch e true)) =
      fun _ => H s (X.branch e false) - H s (X.branch e true) := funext fun x => by
    rw [h hf, h ht, X.apply_eq e' b (update s (X.coord e) x) s (by simp [hne]),
      X.apply_eq e' (!b) (update s (X.coord e) x) s (by simp [hne]), h hf, h ht]
  rw [hc, deriv_const]
  simp [tripleProduct, Matrix.det_fin_three]

end CrossingEvents

/-- In a family of closed curves over a cube with finitely many crossings, each in one parameter,
an invariant of order less than the dimension has alternating sum zero over the corners. -/
theorem IsVassiliev.sum_corners_eq_zero {A : Type*} [AddCommGroup A] {v : KnotType → A} {k m : ℕ}
    (hv : IsVassiliev k v) (hm : k < m) {H : (Fin m → ℝ) → ℝ → Space}
    (hH : ContDiff ℝ ∞ (uncurry H)) (hper : ∀ s, Periodic (H s) 1)
    (hreg : ∀ s ∈ univ.pi (fun _ => Icc (0 : ℝ) 1), ∀ t, deriv (H s) t ≠ 0)
    {E : Type*} [Finite E] (X : CrossingEvents H E) (K : (Fin m → ℤˣ) → Knot)
    (hK : ∀ σ, (K σ).curve = H fun l => if σ l = 1 then 1 else 0) :
    ∑ σ : Fin m → ℤˣ, ((∏ l, σ l : ℤˣ) : ℤ) • v (K σ).type = 0 := by
  classical
  have := Fintype.ofFinite E
  set Q : Set (Fin m → ℝ) := univ.pi fun _ => Icc (0 : ℝ) 1 with hQ
  let F : (Fin m → ℝ) → A := fun s => if h : ∃ J : Knot, J.curve = H s then v h.choose.type else 0
  have hF : ∀ {s} {J : Knot}, J.curve = H s → F s = v J.type := fun {s J} hJ => by
    have h : ∃ J : Knot, J.curve = H s := ⟨J, hJ⟩
    simp only [F, dif_pos h]
    rw [Knot.type_eq_of_curve_eq (h.choose_spec.trans hJ.symm)]
  -- segments free of crossings keep the knot type
  have hconst : ∀ {s s'}, s ∈ Q → s' ∈ Q →
      (∀ e, X.value e ∉ uIcc (s (X.coord e)) (s' (X.coord e))) → F s = F s' := by
    intro s s' hs hs' hne
    let seg : ℝ → Fin m → ℝ := fun u l => (1 - u) * s l + u * s' l
    have hmem : ∀ u ∈ Icc (0 : ℝ) 1, seg u ∈ Q ∧
        ∀ l, seg u l ∈ uIcc (s l) (s' l) := fun u hu => by
      have h : ∀ l, seg u l ∈ uIcc (s l) (s' l) := fun l => by
        rw [← segment_eq_uIcc]
        exact ⟨1 - u, u, by linarith [hu.2], hu.1, by ring, by simp [seg]⟩
      exact ⟨fun l _ => (uIcc_subset_Icc (hs l trivial) (hs' l trivial)) (h l), h⟩
    have hk : ∀ u ∈ Icc (0 : ℝ) 1, ∃ J : Knot, J.curve = H (seg u) := fun u hu =>
      X.exists_knot hH hper hreg (hmem u hu).1 fun e he => hne e (he ▸ (hmem u hu).2 _)
    obtain ⟨J, hJ⟩ := hk 0 (left_mem_Icc.2 zero_le_one)
    obtain ⟨J', hJ'⟩ := hk 1 (right_mem_Icc.2 zero_le_one)
    have h0 : seg 0 = s := funext fun l => by simp [seg]
    have h1 : seg 1 = s' := funext fun l => by simp [seg]
    rw [hF (h0 ▸ hJ), hF (h1 ▸ hJ')]
    refine congrArg v (Knot.type_eq_of_family (H := fun u => H (seg u)) (a := 0) (b := 1)
      ?_ (fun u hu => hk u (by rwa [uIcc_of_le zero_le_one] at hu)) hJ hJ')
    refine hH.comp ((contDiff_pi.2 fun l => ?_).prodMk contDiff_snd)
    exact ((contDiff_const.sub contDiff_fst).mul contDiff_const).add
      (contDiff_fst.mul contDiff_const)
  let corner : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℤˣ) → Fin m → ℝ := fun lo hi σ l =>
    if σ l = 1 then hi l else lo l
  suffices key : ∀ (n : ℕ) (lo hi : Fin m → ℝ), lo ∈ Q → hi ∈ Q → (∀ l, lo l ≤ hi l) →
      (∀ e, X.value e ≠ lo (X.coord e) ∧ X.value e ≠ hi (X.coord e)) →
      (Finset.univ.filter fun e => X.value e ∈ Ioo (lo (X.coord e)) (hi (X.coord e))).card = n →
      ∑ σ : Fin m → ℤˣ, ((∏ l, σ l : ℤˣ) : ℤ) • F (corner lo hi σ) = 0 by
    simp only [← fun σ => hF (hK σ)]
    exact key _ 0 1 (fun _ _ => left_mem_Icc.2 zero_le_one) (fun _ _ => right_mem_Icc.2 zero_le_one)
      (fun _ => zero_le_one)
      (fun e => ⟨(X.value_mem e).1.ne', (X.value_mem e).2.ne⟩) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro lo hi hlo hhi hle hends hn
  have hcQ : ∀ σ, corner lo hi σ ∈ Q := fun σ l _ => by
    dsimp only [corner]; split_ifs
    exacts [hhi l trivial, hlo l trivial]
  by_cases hempty : ∃ l, ∀ e, X.coord e = l → X.value e ∉ Ioo (lo l) (hi l)
  · -- a parameter without crossings
    obtain ⟨l, hl⟩ := hempty
    refine sum_signs_eq_zero _ l fun σ hσ => hconst (hcQ σ) (hcQ _) fun e he => ?_
    by_cases hel : X.coord e = l
    · refine hl e hel ?_
      have hsub : uIcc (corner lo hi σ l) (corner lo hi (update σ l (-1)) l) ⊆ Icc (lo l) (hi l) :=
        uIcc_subset_Icc (by simp [corner, hσ, hle l])
          (by simp [corner, hle l])
      have h := hsub (hel ▸ he)
      exact ⟨h.1.lt_of_ne' (hel ▸ (hends e).1), h.2.lt_of_ne (hel ▸ (hends e).2)⟩
    · have hs : corner lo hi (update σ l (-1)) (X.coord e) = corner lo hi σ (X.coord e) := by
        simp [corner, hel]
      rw [hs, uIcc_self, mem_singleton_iff] at he
      dsimp only [corner] at he
      split_ifs at he
      exacts [(hends e).2 he, (hends e).1 he]
  push Not at hempty
  choose ev hev hevI using hempty
  by_cases htwo : ∃ e, X.value e ∈ Ioo (lo (X.coord e)) (hi (X.coord e)) ∧
      X.value e ≠ X.value (ev (X.coord e))
  · -- a parameter with two critical values is cut between them
    obtain ⟨e₀, he₀, hne₀⟩ := htwo
    set l := X.coord e₀ with hl
    obtain ⟨a₁, a₂, ha, h₁, h₂⟩ : ∃ e₁ e₂, X.value e₁ < X.value e₂ ∧
        (X.coord e₁ = l ∧ X.value e₁ ∈ Ioo (lo l) (hi l)) ∧
        (X.coord e₂ = l ∧ X.value e₂ ∈ Ioo (lo l) (hi l)) := by
      rcases hne₀.lt_or_gt with h | h
      exacts [⟨e₀, ev l, h, ⟨rfl, he₀⟩, hev l, hevI l⟩, ⟨ev l, e₀, h, ⟨hev l, hevI l⟩, rfl, he₀⟩]
    obtain ⟨x, ⟨hx1, hx2⟩, hxne⟩ :=
      ((Ioo_infinite ha).sdiff (finite_range X.value)).nonempty
    set mid₁ : Fin m → ℝ := update hi l x
    set mid₂ : Fin m → ℝ := update lo l x
    have hxI : x ∈ Icc (lo l) (hi l) := ⟨h₁.2.1.le.trans hx1.le, hx2.le.trans h₂.2.2.le⟩
    have hxQ : x ∈ Icc (0 : ℝ) 1 :=
      ⟨(hlo l trivial).1.trans hxI.1, hxI.2.trans (hhi l trivial).2⟩
    have hQ1 : mid₁ ∈ Q := fun j _ => by
      by_cases hj : j = l
      · subst hj; simpa [mid₁] using hxQ
      · simpa [mid₁, hj] using hhi j trivial
    have hQ2 : mid₂ ∈ Q := fun j _ => by
      by_cases hj : j = l
      · subst hj; simpa [mid₂] using hxQ
      · simpa [mid₂, hj] using hlo j trivial
    have hx' : ∀ e, X.value e ≠ x := fun e h => hxne ⟨e, h⟩
    have hb1 := ih _ ?_ lo mid₁ hlo hQ1 (fun j => ?_) (fun e => ?_) rfl
    rotate_left
    · rw [← hn]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun e => ?_).2 ⟨a₂, ?_, ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨h, h'⟩
        refine ⟨h, h'.trans_le ?_⟩
        by_cases hj : X.coord e = l <;> simp [mid₁, hj, hxI.2]
      · simpa [h₂.1] using h₂.2
      · simp [h₂.1, mid₁, hx2.le]
    · by_cases hj : j = l <;> simp [mid₁, hj, hle, hxI.1]
    · refine ⟨(hends e).1, ?_⟩
      by_cases hj : X.coord e = l <;> simp [mid₁, hj, hx', (hends e).2]
    have hb2 := ih _ ?_ mid₂ hi hQ2 hhi (fun j => ?_) (fun e => ?_) rfl
    rotate_left
    · rw [← hn]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun e => ?_).2 ⟨a₁, ?_, ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨h, h'⟩
        refine ⟨lt_of_le_of_lt ?_ h, h'⟩
        by_cases hj : X.coord e = l <;> simp [mid₂, hj, hxI.1]
      · simpa [h₁.1] using h₁.2
      · simp [h₁.1, mid₂, hx1.le]
    · by_cases hj : j = l <;> simp [mid₂, hj, hle, hxI.2]
    · refine ⟨?_, (hends e).2⟩
      by_cases hj : X.coord e = l <;> simp [mid₂, hj, hx', (hends e).1]
    have hsum : ∑ σ : Fin m → ℤˣ, ((∏ j, σ j : ℤˣ) : ℤ) •
        (F (corner lo hi σ) - F (corner lo mid₁ σ) - F (corner mid₂ hi σ)) = 0 := by
      refine sum_signs_eq_zero _ l fun τ hτ => ?_
      have a1 : corner lo hi τ = corner mid₂ hi τ := funext fun j => by
        by_cases hj : j = l <;> simp [corner, mid₂, hj, hτ]
      have a2 : corner lo hi (update τ l (-1)) = corner lo mid₁ (update τ l (-1)) := funext fun j =>
          by
        by_cases hj : j = l <;> simp [corner, mid₁, hj]
      have a3 : corner lo mid₁ τ = corner mid₂ hi (update τ l (-1)) := funext fun j => by
        by_cases hj : j = l <;> simp [corner, mid₁, mid₂, hj, hτ]
      rw [← a1, ← a2, a3]
      abel
    simp only [smul_sub, Finset.sum_sub_distrib, hb1, hb2, sub_zero] at hsum
    exact hsum
  -- one critical value in each parameter: the middle is a singular knot
  push Not at htwo
  set c : Fin m → ℝ := fun l => X.value (ev l) with hc
  have hcIoo : ∀ l, c l ∈ Ioo (lo l) (hi l) := hevI
  have hcQ' : c ∈ Q := fun l _ => ⟨(X.value_mem _).1.le, (X.value_mem _).2.le⟩
  have himg : ∀ {x y : ℝ}, (x : UnitAddCircle) = y → H c x = H c y := fun {x y} hxy => by
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hxy)
    simp at hj
    rw [show y = x + j by linarith]
    simpa using ((hper c).int_mul j x).symm
  have hder : ∀ {x y : ℝ}, (x : UnitAddCircle) = y → deriv (H c) x = deriv (H c) y :=
    fun {x y} hxy => by
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hxy)
    simp at hj
    have hp : Periodic (deriv (H c)) 1 := fun u => by
      rw [← deriv_comp_add_const, funext (hper c)]
    rw [show y = x + j by linarith]
    simpa using (hp.int_mul j x).symm
  have hdis : ∀ e, c (X.coord e) = X.value e →
      (X.branch e false : UnitAddCircle) ≠ X.branch e true := fun e he hcong => by
    refine (X.crossing e c hcQ' he).2 ?_
    rw [hder hcong]
    simp [tripleProduct, Matrix.det_fin_three]
    ring
  let S : SingularKnot :=
    { toFun := H c
      smooth := hH.comp (contDiff_const.prodMk contDiff_id)
      periodic := hper c
      deriv_ne_zero := hreg c hcQ'
      eq_or_eq := X.no_triple c hcQ'
      transverse := fun t t' h hne => by
        obtain ⟨e, b, he, ht, ht'⟩ := X.meet c hcQ' t t' h hne
        have hind := (linearIndependent_of_tripleProduct_ne_zero
          (X.crossing e c hcQ' he).2).comp ![0, 1] (by decide)
        have hpair : LinearIndependent ℝ
            ![deriv (H c) (X.branch e false), deriv (H c) (X.branch e true)] := by
          convert hind using 1
          funext i; fin_cases i <;> rfl
        rw [hder ht, hder ht']
        cases b
        · exact hpair
        · exact LinearIndependent.pair_symm_iff.1 hpair
      finite_doublePoints := (finite_range fun e => H c (X.branch e false)).subset
        fun p ⟨t, t', hne, hp, hp'⟩ => by
          obtain ⟨e, b, he, ht, -⟩ := X.meet c hcQ' t t' (hp.trans hp'.symm) hne
          refine ⟨e, ?_⟩
          rw [← hp, himg ht]
          cases b
          exacts [rfl, (X.crossing e c hcQ' he).1] }
  have hev' : ∀ p : S.doublePoints, ∃ e, c (X.coord e) = X.value e ∧
      H c (X.branch e false) = p := fun p => by
    obtain ⟨t, t', hne, hp, hp'⟩ := SingularKnot.mem_doublePoints.1 p.2
    obtain ⟨e, b, he, ht, -⟩ := X.meet c hcQ' t t' (hp.trans hp'.symm) hne
    refine ⟨e, he, ?_⟩
    rw [← hp, show S.toFun t = H c t from rfl, himg ht]
    cases b
    exacts [rfl, (X.crossing e c hcQ' he).1]
  choose ep hepc hepp using hev'
  let D : E → ℝ := fun e => tripleProduct (deriv (H c) (X.branch e false))
    (deriv (H c) (X.branch e true)) (deriv (X.gap c e) (X.value e))
  let sgn : S.doublePoints → ℤˣ := fun p => if 0 < D (ep p) then 1 else -1
  -- the two visits of a double point
  have hvisit : ∀ (p : S.doublePoints) t t', S.toFun t = p → S.toFun t' = p →
      (t : UnitAddCircle) ≠ t' → ∃ b, (t : UnitAddCircle) = X.branch (ep p) b ∧
        (t' : UnitAddCircle) = X.branch (ep p) (!b) := fun p t t' ht ht' hne => by
    have h0 : H c (X.branch (ep p) false) = p := hepp p
    have h1 : H c (X.branch (ep p) true) = p :=
      (X.crossing _ c hcQ' (hepc p)).1.symm.trans h0
    have hone : ∀ u, H c u = p →
        (u : UnitAddCircle) = X.branch (ep p) false ∨
          (u : UnitAddCircle) = X.branch (ep p) true := fun u hu => by
      rcases X.no_triple c hcQ' u _ _ (hu.trans h0.symm) (hu.trans h1.symm) with h | h | h
      exacts [.inl h, .inr h, absurd h (hdis _ (hepc p))]
    rcases hone t ht with h | h <;> rcases hone t' ht' with h' | h'
    exacts [absurd (h.trans h'.symm) hne, ⟨false, h, h'⟩, ⟨true, h, h'⟩,
      absurd (h.trans h'.symm) hne]
  have hknot : ∀ σ, ∃ J : Knot, J.curve = H (corner lo hi σ) := fun σ =>
    X.exists_knot hH hper hreg (hcQ σ) fun e he => by
      dsimp only [corner] at he
      split_ifs at he
      exacts [(hends e).2 he.symm, (hends e).1 he.symm]
  choose J hJ using hknot
  simp only [fun σ => hF (hJ σ)]
  refine hv.sum_grouped_eq_zero hm S (fun p => some (X.coord (ep p))) (fun l => ?_) sgn
    (fun σ => (J σ).type) fun σ => ?_
  · have he : c (X.coord (ev l)) = X.value (ev l) := by rw [hev l]
    have hp : H c (X.branch (ev l) false) ∈ S.doublePoints := SingularKnot.mem_doublePoints.2
      ⟨_, _, hdis _ he, rfl, (X.crossing _ c hcQ' he).1.symm⟩
    refine ⟨⟨_, hp⟩, congrArg some ?_⟩
    obtain ⟨b, hb, hb'⟩ := hvisit ⟨_, hp⟩ (X.branch (ev l) false) (X.branch (ev l) true) rfl
      (X.crossing _ c hcQ' he).1.symm (hdis _ he)
    exact (X.coord_eq hper hcQ' he hb hb').trans (hev l)
  · -- the straight path to the corner resolves
    let seg : ℝ → Fin m → ℝ := fun u l => (1 - u) * c l + u * corner lo hi σ l
    have hsegQ : ∀ u ∈ Icc (0 : ℝ) 1, seg u ∈ Q := fun u hu l _ =>
      (convex_Icc (0 : ℝ) 1) (hcQ' l trivial) (hcQ σ l trivial) (by linarith [hu.2]) hu.1 (by ring)
    refine ⟨fun u => H (seg u), ⟨?_, funext fun t => by simp [seg]; rfl, fun u hu => ?_, ?_⟩,
      J σ, (hJ σ).trans (congrArg H (funext fun l => by simp [seg])), rfl⟩
    · refine hH.comp ((contDiff_pi.2 fun l => ?_).prodMk contDiff_snd)
      exact ((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul contDiff_const)
    · refine X.exists_knot hH hper hreg (hsegQ u (Ioc_subset_Icc_self hu)) fun e he => ?_
      have h01 := hu.1
      by_cases hin : X.value e ∈ Ioo (lo (X.coord e)) (hi (X.coord e))
      · have hv : X.value e = c (X.coord e) := htwo e hin
        simp only [seg, hv] at he
        have hh : corner lo hi σ (X.coord e) ≠ c (X.coord e) := by
          dsimp only [corner]; split_ifs
          exacts [(hcIoo _).2.ne', (hcIoo _).1.ne]
        exact hh (mul_left_cancel₀ h01.ne' (by linarith))
      · refine hin (he ▸ ?_)
        have := hcIoo (X.coord e)
        dsimp only [seg, corner]; split_ifs
        · refine ⟨by nlinarith [this.1, this.2, hu.2], ?_⟩
          rcases hu.2.lt_or_eq with h | h
          · nlinarith [this.2]
          · exact absurd (he.symm.trans (by simp [seg, corner, *])) (hends e).2
        · refine ⟨?_, by nlinarith [this.1, this.2, hu.2]⟩
          rcases hu.2.lt_or_eq with h | h
          · nlinarith [this.1]
          · exact absurd (he.symm.trans (by simp [seg, corner, *])) (hends e).1
    intro p t t' ht ht' hne
    obtain ⟨b, hb, hb'⟩ := hvisit p t t' ht ht' hne
    set e := ep p
    set l := X.coord e
    set d := corner lo hi σ l - c l
    have hgap : ∀ x, X.gap c e x =
        H (update c l x) (X.branch e false) - H (update c l x) (X.branch e true) := fun _ => rfl
    have hgapd : DifferentiableAt ℝ (X.gap c e) (X.value e) := by
      have hu : ∀ b, Differentiable ℝ fun x => H (update c l x) (X.branch e b) := fun b =>
        (hH.differentiable (by simp)).comp
          (((contDiff_update 1 c l).differentiable (by simp)).prodMk (differentiable_const _))
      exact ((hu false).sub (hu true)).differentiableAt
    have hrel : ∀ u, H (seg u) (X.branch e false) - H (seg u) (X.branch e true) =
        X.gap c e (c l + u * d) := fun u => by
      have hl : seg u l = update c l (c l + u * d) l := by simp [seg, d]; ring
      rw [hgap, X.apply_eq e false _ _ hl, X.apply_eq e true _ _ hl]
    have hval : c l = X.value e := hepc p
    have hd : deriv (fun u => H (seg u) (X.branch e false) - H (seg u) (X.branch e true)) 0 =
        d • deriv (X.gap c e) (X.value e) := by
      simp only [hrel]
      refine HasDerivAt.deriv ?_
      exact hgapd.hasDerivAt.scomp_of_eq (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).mul_const d).const_add (c l) |>.congr_deriv (one_mul d))
        (by simp [hval])
    have hD : D e ≠ 0 := (X.crossing e c hcQ' hval).2
    have hpos : 0 < (((σ l * sgn p : ℤˣ) : ℤ) : ℝ) * (d * D e) := by
      have hσ : 0 < (((σ l : ℤˣ) : ℤ) : ℝ) * d := by
        have := hcIoo l
        rcases Int.units_eq_one_or (σ l) with h | h <;> simp [d, corner, h] <;> linarith
            [this.1, this.2]
      have hs : 0 < (((sgn p : ℤˣ) : ℤ) : ℝ) * D e := by
        by_cases h : 0 < D e
        · simp [sgn, e, h]
        · have : D e < 0 := lt_of_le_of_ne (not_lt.1 h) hD
          simp [sgn, e, h, this]
      push_cast
      nlinarith [mul_pos hσ hs]
    have hper' : ∀ u {x y : ℝ}, (x : UnitAddCircle) = y → H (seg u) x = H (seg u) y :=
      fun u {x y} hxy => by
      obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hxy)
      simp at hj
      rw [show y = x + j by linarith]
      simpa using ((hper (seg u)).int_mul j x).symm
    show 0 < (((σ l * sgn p : ℤˣ) : ℤ) : ℝ) * tripleProduct (deriv (H c) t) (deriv (H c) t')
      (deriv (fun u => H (seg u) t - H (seg u) t') 0)
    simp only [hper' _ hb, hper' _ hb', hder hb, hder hb']
    cases b
    · rw [Bool.not_false, hd, tripleProduct_smul]
      exact hpos
    · simp only [Bool.not_true]
      rw [show (fun u => H (seg u) (X.branch e true) - H (seg u) (X.branch e false)) =
        fun u => -(H (seg u) (X.branch e false) - H (seg u) (X.branch e true)) from
          funext fun u => (neg_sub _ _).symm]
      rw [deriv.fun_neg, tripleProduct_swap, hd,
        tripleProduct_smul]
      exact hpos

end Canon
