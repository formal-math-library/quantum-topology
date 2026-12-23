/-
One link diagram for all the resolutions of a singular knot.
-/
import Canon.Lemmas.Vassiliev.Height
import Canon.Lemmas.Vassiliev.CurveVal
import Canon.Lemmas.Knot.SingularLink
import Canon.Lemmas.Knot.Height
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsUnique
import Canon.Lemmas.Diagram.CrossingChanges

/-!
# A diagram for the resolutions of a singular knot

A singular knot in `ℝ³` with `k` double points has a complete resolution whose `2 ^ k` knots are
all presented by one oriented code with `k` chosen crossings: the knot of the sequence `ε` is
presented by the code in which the chosen crossings with `ε j` true are changed.

The resolution is the push-off of the singular knot along a regular direction `e`: near the first
of the two branches through the `j`-th double point the curve is moved by `u j` in the direction
`e`.  All the curves of this family have the same projection along `e`, and the two branches at
the `j`-th double point of the projection are one above the other in the order given by the sign
of `u j`.

## Main results

* `Vassiliev.isUnfolding_add_height`: the push-off along a regular direction is an unfolding.
* `Diagram.PD.IsMarking.crossingChanges`, `Diagram.PD.exists_presents_crossingChanges`: plane
  diagrams with the same curves have codes that differ by crossing changes.
* `Vassiliev.exists_isDiagramOf_resolution`: one code for all the knots of a resolution.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PD

variable {k : ℕ}

/-- **Markings and crossing changes.** Let the darts of the oriented code `(P, o)` be placed on
the plane diagram `D`, and let `D'` be a plane diagram with the same curves whose overcrossings
differ from those of `D` exactly at the crossings of a set `S` of crossings of `P`.  Then the same
placement puts the darts of the code with the crossings of `S` changed on `D'`. -/
theorem IsMarking.crossingChanges {P : PD} {o : P.Orientation} {D D' : PlaneDiagram k}
    {comp : P.Dart → Fin k} {par : P.Dart → ℝ} (h : P.IsMarking o D comp par)
    (hfun : ∀ i t, D' i t = D i t) (S : Finset P.Crossing)
    (hS : ∀ c, D'.IsOver (comp (c, 1)) (par (c, 1)) ↔
      (D.IsOver (comp (c, 1)) (par (c, 1)) ↔ c ∉ S)) :
    (P.crossingChanges S).IsMarking (o.crossingChanges S) D' comp par := by
  have hfun' : ∀ i, D' i = D i := fun i => funext (hfun i)
  have hcr : D'.crossings = D.crossings := by
    ext p
    simp only [PlaneDiagram.crossings, Set.mem_ofPred_eq, hfun]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, fun c => ?_, fun c => ?_, fun c => ?_, ?_, fun d hd => ?_, ?_⟩
  · rw [hfun, hfun]
    exact h2 c
  · rw [oddOver_crossingChanges, hS c, ← h3 c]
    by_cases hc : c ∈ S
    · simp [hc]
    · simp [hc]
  · rw [hfun', hfun']
    exact h4 c
  · rw [hcr]
    simp only [hfun]
    exact h5
  · obtain ⟨δ, hδ, h8, h9⟩ := h6 d hd
    refine ⟨δ, hδ, h8, fun θ hθ => ?_⟩
    rw [hcr, hfun]
    exact h9 θ hθ
  · rw [hcr]
    simp only [hfun]
    exact h7

/-- **One code for a cube of plane diagrams.** Let `D ε`, for the sequences `ε` of `k` truth
values, be plane knot diagrams with the same curve, and let `p j`, `q j` be the two parameters of
`k` different crossings.  Suppose that the branch through `p j` passes over in `D ε` exactly when
`ε j` is true, and that the overcrossings at the other crossings are the same in all `D ε`.  Then
there are an oriented code `(P, o)` and `k` different crossings `c j` of `P` such that the code
with the crossings `c j`, `ε j` true, changed is a code of `D ε`, for every `ε`. -/
theorem exists_presents_crossingChanges (D : (Fin k → Bool) → PlaneDiagram 1) (p q : Fin k → ℝ)
    (hfun : ∀ ε i t, D ε i t = D (fun _ => false) i t)
    (hpq : ∀ j, D (fun _ => false) 0 (p j) = D (fun _ => false) 0 (q j) ∧
      ¬ SameParam (0 : Fin 1) 0 (p j) (q j))
    (hinj : ∀ j j', D (fun _ => false) 0 (p j) = D (fun _ => false) 0 (p j') → j = j')
    (hover : ∀ ε j, (D ε).IsOver 0 (p j) ↔ ε j = true)
    (hrest : ∀ ε s, (∀ j, D (fun _ => false) 0 s ≠ D (fun _ => false) 0 (p j)) →
      ((D ε).IsOver 0 s ↔ (D fun _ => false).IsOver 0 s)) :
    ∃ (P : PD) (o : P.Orientation) (c : Fin k → P.Crossing), Function.Injective c ∧
      ∀ ε : Fin k → Bool,
        (P.crossingChanges ((Finset.univ.filter fun j => ε j = true).image c)).Presents
          (o.crossingChanges ((Finset.univ.filter fun j => ε j = true).image c)) (D ε) := by
  classical
  obtain ⟨P, o, comp, par, hm⟩ := exists_marking (D fun _ => false)
  have hmark : P.IsMarking o (D fun _ => false) comp par := hm
  have hcomp : ∀ d, comp d = 0 := fun d => Subsingleton.elim _ _
  -- the crossing of the code at the `j`-th double point
  have hex : ∀ j, ∃ c : P.Crossing,
      D (fun _ => false) (comp (c, 0)) (par (c, 0)) = D (fun _ => false) 0 (p j) := by
    intro j
    have hmem : D (fun _ => false) 0 (p j) ∈ (D fun _ => false).crossings :=
      ⟨0, 0, p j, q j, rfl, (hpq j).1.symm, (hpq j).2⟩
    obtain ⟨c, -, hc⟩ := hmark.bijOn.surjOn hmem
    exact ⟨c, hc⟩
  choose c hc using hex
  have hcinj : Function.Injective c := by
    intro j j' hjj
    apply hinj
    rw [← hc j, ← hc j', hjj]
  have huniq : ∀ (x : P.Crossing) (j : Fin k),
      D (fun _ => false) (comp (x, 0)) (par (x, 0)) = D (fun _ => false) 0 (p j) → x = c j :=
    fun x j hx => hmark.bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) (hx.trans (hc j).symm)
  refine ⟨P, o, c, hcinj, fun ε =>
    ⟨comp, par, hmark.crossingChanges (fun i t => hfun ε i t) _ fun x => ?_⟩⟩
  have hx1 := hmark.apply_eq x
  rw [hcomp (x, 1)] at hx1 ⊢
  by_cases hj : ∃ j, D (fun _ => false) 0 (par (x, 1)) = D (fun _ => false) 0 (p j)
  · obtain ⟨j, hj⟩ := hj
    have hxc : x = c j := huniq x j (hx1.trans hj)
    have hmemS : x ∉ (Finset.univ.filter fun j => ε j = true).image c ↔ ε j = false := by
      rw [hxc, Finset.mem_image]
      constructor
      · intro h
        by_contra h'
        exact h ⟨j, by simpa using h', rfl⟩
      · rintro h ⟨j', hj', hcc⟩
        have hjj := hcinj hcc
        subst hjj
        simp [h] at hj'
    rw [hmemS]
    rcases (D fun _ => false).no_triple hj (hpq j).1 with h3 | h3 | h3
    · have e1 : ∀ ε' : Fin k → Bool, (D ε').IsOver 0 (par (x, 1)) ↔ ε' j = true := fun ε' =>
        ((D ε').over_iff_of_sameParam h3).trans (hover ε' j)
      rw [e1 ε, e1 fun _ => false]
      cases ε j <;> simp
    · exact absurd h3 (hpq j).2
    · have e1 : ∀ ε' : Fin k → Bool, (D ε').IsOver 0 (par (x, 1)) ↔ ε' j = false := fun ε' => by
        rw [(D ε').over_iff_of_sameParam h3]
        have hxor := (D ε').isOver_xor (i := 0) (j := 0) (s := q j) (t := p j)
          (by rw [hfun ε' 0 (q j), hfun ε' 0 (p j)]; exact (hpq j).1.symm)
            (fun h => (hpq j).2 h.symm)
        rw [hxor, hover]
        cases ε' j <;> simp
      rw [e1 ε, e1 fun _ => false]
      cases ε j <;> simp
  · rw [not_exists] at hj
    have hmemS : x ∉ (Finset.univ.filter fun j => ε j = true).image c := by
      rw [Finset.mem_image]
      rintro ⟨j, -, rfl⟩
      refine hj j (hx1.symm.trans ?_)
      exact hc j
    rw [hrest ε _ hj]
    simp [hmemS]

end PD

end Diagram

namespace Vassiliev

open Knot Diagram

variable {k : ℕ}

/-- The parametrization of a singular knot in `ℝ³` is a singular closed curve, with the double
points at the parameters of the two preimages of each double point of the knot. -/
theorem isSingCurve_singularLink
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    IsSingCurve (K 0) (fun j => (K.branch j true).2) fun j => (K.branch j false).2 := by
  refine ⟨K.contDiff 0, K.deriv_ne_zero 0, fun s t => ?_, fun j => ?_⟩
  · have h1 := K.eq_iff (0, s) (0, t)
    simp only at h1
    rw [h1, sameParam_iff_samePt]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨j, c, h2, h3⟩
      refine ⟨j, ?_⟩
      cases c
      · exact Or.inr ⟨h2.2, h3.2⟩
      · exact Or.inl ⟨h2.2, h3.2⟩
    · rintro ⟨j, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
      · exact ⟨j, true, ⟨Subsingleton.elim _ _, h2⟩, ⟨Subsingleton.elim _ _, h3⟩⟩
      · exact ⟨j, false, ⟨Subsingleton.elim _ _, h2⟩, ⟨Subsingleton.elim _ _, h3⟩⟩
  · have h1 := K.linearIndependent_deriv j
    have e1 : (K.branch j true).1 = 0 := Subsingleton.elim _ _
    have e2 : (K.branch j false).1 = 0 := Subsingleton.elim _ _
    rw [e1, e2] at h1
    exact h1

/-- **Bump functions off the crossings.** For a regular direction `e` of a singular closed curve,
there are periodic bump functions `ζ l`, one for each double point, such that `ζ l` equals `1` at
the first parameter of the `l`-th double point and vanishes at the other parameters of double
points and at all parameters of pairs of points of the curve that differ by a nonzero multiple of
`e`. -/
theorem exists_crossing_bumps {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    (hκ : IsSingCurve κ a b) (hab : IsChordParams a b) {e : EuclideanSpace ℝ (Fin 3)}
    (he : IsRegularDir κ a b e) :
    ∃ ζ : Fin k → ℝ → ℝ, (∀ l, ContDiff ℝ ∞ (ζ l)) ∧ (∀ l t, ζ l (t + 2 * Real.pi) = ζ l t) ∧
      (∀ l, ζ l (a l) = 1) ∧ (∀ l j, j ≠ l → ζ l (a j) = 0) ∧ (∀ l j, ζ l (b j) = 0) ∧
      ∀ (l : Fin k) (s t r : ℝ), r ≠ 0 → κ s - κ t = r • e → ζ l s = 0 ∧ ζ l t = 0 := by
  classical
  obtain ⟨C, hC, hCall⟩ := exists_finset_crossings hκ he
  have hbump : ∀ l : Fin k, ∃ γ : ℝ → ℝ, ContDiff ℝ ∞ γ ∧ (∀ t, γ (t + 2 * Real.pi) = γ t) ∧
      γ (a l) = 1 ∧ ∀ x ∈ (Finset.univ.erase l).image a ∪ Finset.univ.image b ∪
        C.image Prod.fst ∪ C.image Prod.snd, γ x = 0 := by
    intro l
    refine exists_bump_of_finset (a l) _ fun x hx => ?_
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
      true_and] at hx
    rcases hx with ((⟨j, hj, rfl⟩ | ⟨j, rfl⟩) | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
    · exact fun h => hj (hab.1 j l h)
    · exact fun h => hab.2.2 l j h.symm
    · obtain ⟨r, hr, hcr⟩ := hC c hc
      intro h
      refine he.2.2.2.1 c.2 l (-r) (neg_ne_zero.2 hr) ?_
      rw [← h.apply_eq hκ.periodic, neg_smul, ← hcr]
      abel
    · obtain ⟨r, hr, hcr⟩ := hC c hc
      intro h
      refine he.2.2.2.1 c.1 l r hr ?_
      rw [← h.apply_eq hκ.periodic]
      exact hcr
  choose ζ h1 h2 h3 h4 using hbump
  refine ⟨ζ, h1, h2, h3, fun l j hj => ?_, fun l j => ?_, fun l s t r hr hst => ?_⟩
  · refine h4 l _ ?_
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
      true_and]
    exact Or.inl (Or.inl (Or.inl ⟨j, hj, rfl⟩))
  · refine h4 l _ ?_
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
      true_and]
    exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
  · obtain ⟨c, hc, hs, ht⟩ := hCall s t r hr hst
    constructor
    · rw [hs.apply_eq (h2 l)]
      refine h4 l _ ?_
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨c, hc, rfl⟩)
    · rw [ht.apply_eq (h2 l)]
      refine h4 l _ ?_
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨c, hc, rfl⟩

/-- The height added by the push-off at the first parameter of a double point. -/
theorem sum_mul_bump_eq {ζ : Fin k → ℝ → ℝ} {a : Fin k → ℝ} (h3 : ∀ l, ζ l (a l) = 1)
    (h4 : ∀ l j, j ≠ l → ζ l (a j) = 0) (u : Fin k → ℝ) (j : Fin k) :
    ∑ l, u l * ζ l (a j) = u j := by
  rw [Finset.sum_eq_single j]
  · rw [h3, mul_one]
  · intro l _ hl
    rw [h4 l j (Ne.symm hl), mul_zero]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- The height added by the push-off at a parameter that is the same point of the circle. -/
theorem sum_mul_eq_of_samePt {ζ : Fin k → ℝ → ℝ} (h2 : ∀ l t, ζ l (t + 2 * Real.pi) = ζ l t)
    (u : Fin k → ℝ) {s t : ℝ} (h : SamePt s t) : ∑ l, u l * ζ l s = ∑ l, u l * ζ l t :=
  Finset.sum_congr rfl fun l _ => by rw [h.apply_eq (h2 l)]

/-- **The push-off along a regular direction.** Let `e` be a regular direction of a singular knot
`K` in `ℝ³` and let `ζ l` be bump functions as in `Vassiliev.exists_crossing_bumps`.  The curves
`K 0 t + (∑ l, u l * ζ l t) • e`, in which the first branch through the `l`-th double point is
moved by `u l` in the direction `e`, unfold `K`.  All of them have the same projection along
`e`. -/
theorem isUnfolding_add_height
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k)
    {e : EuclideanSpace ℝ (Fin 3)}
    (he : IsRegularDir (K 0) (fun j => (K.branch j true).2) (fun j => (K.branch j false).2) e)
    {ζ : Fin k → ℝ → ℝ} (h1 : ∀ l, ContDiff ℝ ∞ (ζ l))
    (h2 : ∀ l t, ζ l (t + 2 * Real.pi) = ζ l t) (h3 : ∀ l, ζ l (K.branch l true).2 = 1)
    (h4 : ∀ l j, j ≠ l → ζ l (K.branch j true).2 = 0) (h5 : ∀ l j, ζ l (K.branch j false).2 = 0)
    (h6 : ∀ (l : Fin k) (s t r : ℝ), r ≠ 0 → K 0 s - K 0 t = r • e → ζ l s = 0 ∧ ζ l t = 0) :
    K.IsUnfolding fun u _ t => K 0 t + (∑ l, u l * ζ l t) • e := by
  have hsum : ∀ u : Fin k → ℝ, ContDiff ℝ ∞ fun t : ℝ => ∑ l, u l * ζ l t := fun u =>
    ContDiff.sum fun l _ => contDiff_const.mul (h1 l)
  -- the heights at the preimages of the double points
  have hA : ∀ (u : Fin k → ℝ) (j : Fin k), ∑ l, u l * ζ l (K.branch j true).2 = u j :=
    sum_mul_bump_eq h3 h4
  have hB : ∀ (u : Fin k → ℝ) (j : Fin k), ∑ l, u l * ζ l (K.branch j false).2 = 0 := by
    intro u j
    exact Finset.sum_eq_zero fun l _ => by rw [h5, mul_zero]
  have hbr : ∀ (u : Fin k → ℝ) (j : Fin k) (c : Bool) (s : ℝ),
      SameParam ((0 : Fin 1), s) (K.branch j c) →
      ∑ l, u l * ζ l s = if c then u j else 0 := by
    intro u j c s hs
    rw [sum_mul_eq_of_samePt h2 u ((sameParam_iff_samePt _ _).1 hs)]
    cases c
    · exact hB u j
    · exact hA u j
  refine MarkedSingularLink.isUnfolding_of_contDiff K _ (fun _ => ?_) (fun i t => ?_)
    (fun u _ t => ?_)
    (fun u p q => ?_) fun u j hu => ?_
  · exact ((K.contDiff 0).comp contDiff_snd).add ((ContDiff.sum fun l _ =>
      ((contDiff_apply ℝ ℝ l).comp contDiff_fst).mul ((h1 l).comp contDiff_snd)).smul
      contDiff_const)
  · simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_smul, add_zero]
    rw [Subsingleton.elim i 0]
  · rw [deriv_add_height (K.contDiff 0) (hsum u)]
    intro h0
    have h7 := LinearIndependent.pair_iff.1 (he.1 t) 1 (deriv (fun t => ∑ l, u l * ζ l t) t)
      (by rw [one_smul]; exact h0)
    exact one_ne_zero h7.1
  · have hp : p = (0, p.2) := Prod.ext (Subsingleton.elim _ _) rfl
    have hq : q = (0, q.2) := Prod.ext (Subsingleton.elim _ _) rfl
    constructor
    · intro h
      have hsub : K 0 p.2 - K 0 q.2 = (∑ l, u l * ζ l q.2 - ∑ l, u l * ζ l p.2) • e := by
        rw [sub_smul, ← sub_eq_zero]
        have h' := sub_eq_zero.2 h
        rw [← h']
        abel
      have hz : ∑ l, u l * ζ l q.2 - ∑ l, u l * ζ l p.2 = 0 := by
        by_contra hne
        have h8 := fun l => h6 l p.2 q.2 _ hne hsub
        apply hne
        rw [Finset.sum_eq_zero fun l _ => by rw [(h8 l).2, mul_zero],
          Finset.sum_eq_zero fun l _ => by rw [(h8 l).1, mul_zero], sub_zero]
      rw [hz, zero_smul, sub_eq_zero] at hsub
      have h9 := (K.eq_iff (0, p.2) (0, q.2)).1 hsub
      rw [← hp, ← hq] at h9
      rcases h9 with h9 | ⟨j, c, h10, h11⟩
      · exact Or.inl h9
      · refine Or.inr ⟨j, c, ?_, h10, h11⟩
        have e1 := hbr u j c p.2 (hp ▸ h10)
        have e2 := hbr u j (!c) q.2 (hq ▸ h11)
        rw [e1, e2] at hz
        cases c
        · simpa using hz
        · simpa using hz
    · rintro (h | ⟨j, c, hu, h10, h11⟩)
      · have h' : SamePt p.2 q.2 := (sameParam_iff_samePt _ _).1 h
        show K 0 p.2 + (∑ l, u l * ζ l p.2) • e = K 0 q.2 + (∑ l, u l * ζ l q.2) • e
        rw [sum_mul_eq_of_samePt h2 u h', h'.apply_eq (K.periodic 0)]
      · have e1 := hbr u j c p.2 (hp ▸ h10)
        have e2 := hbr u j (!c) q.2 (hq ▸ h11)
        have e3 : K 0 p.2 = K 0 q.2 := by
          have := (K.eq_iff p q).2 (Or.inr ⟨j, c, h10, h11⟩)
          rw [hp, hq] at this
          exact this
        show K 0 p.2 + (∑ l, u l * ζ l p.2) • e = K 0 q.2 + (∑ l, u l * ζ l q.2) • e
        rw [e1, e2, e3, hu]
        cases c <;> simp
  · have e1 : (K.branch j true).1 = 0 := Subsingleton.elim _ _
    have e2 : (K.branch j false).1 = 0 := Subsingleton.elim _ _
    have d1 : deriv (fun s : ℝ => K 0 (K.branch j true).2 +
        (∑ l, Function.update u j s l * ζ l (K.branch j true).2) • e) 0 = e := by
      have h7 : (fun s : ℝ => K 0 (K.branch j true).2 +
          (∑ l, Function.update u j s l * ζ l (K.branch j true).2) • e) =
          fun s : ℝ => K 0 (K.branch j true).2 + s • e := by
        funext s
        rw [hA, Function.update_self]
      rw [h7]
      have h8 := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (K 0 (K.branch j true).2)
      rw [one_smul] at h8
      exact h8.deriv
    have d2 : deriv (fun s : ℝ => K 0 (K.branch j false).2 +
        (∑ l, Function.update u j s l * ζ l (K.branch j false).2) • e) 0 = 0 := by
      have h7 : (fun s : ℝ => K 0 (K.branch j false).2 +
          (∑ l, Function.update u j s l * ζ l (K.branch j false).2) • e) =
          fun _ : ℝ => K 0 (K.branch j false).2 := by
        funext s
        rw [hB, zero_smul, add_zero]
      rw [h7, deriv_const]
    rw [d1, d2, sub_zero, deriv_add_height (K.contDiff 0) (hsum u),
      deriv_add_height (K.contDiff 0) (hsum u)]
    refine linearIndependent_of_tripleProduct_ne_zero ?_
    rw [tripleProduct_add_smul_add_smul]
    exact tripleProduct_ne_zero_of_linearIndependent (he.2.1 j)

/-! ### Projection along a direction -/

/-- For a linear isometry `A` that carries the vector `e` to the vertical unit vector, two points
of `ℝ³` have images with the same vertical projection exactly when they differ by a multiple of
`e`. -/
theorem vertProj_isometry_eq_iff
    {A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)} {e : EuclideanSpace ℝ (Fin 3)}
    (hA : A e = EuclideanSpace.single 2 1) (x y : EuclideanSpace ℝ (Fin 3)) :
    vertProj (A x) = vertProj (A y) ↔ ∃ r : ℝ, x - y = r • e := by
  have hv : ∀ (z : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
      vertProj (A (z + r • e)) = vertProj (A z) := by
    intro z r
    rw [map_add, map_smul, hA]
    unfold vertProj
    simp
  have h2 : ∀ (z : EuclideanSpace ℝ (Fin 3)) (r : ℝ), (A (z + r • e)) 2 = (A z) 2 + r := by
    intro z r
    rw [map_add, map_smul, hA]
    simp
  constructor
  · intro h
    refine ⟨(A x) 2 - (A y) 2, ?_⟩
    have h3 : A x = A (y + ((A x) 2 - (A y) 2) • e) :=
      eq_of_vertProj_eq_of_apply_two_eq (h.trans (hv y _).symm) (by rw [h2]; ring)
    exact sub_eq_of_eq_add' (A.injective h3)
  · rintro ⟨r, hr⟩
    have hx : x = y + r • e := by
      rw [← hr]
      abel
    rw [hx, hv]

/-- The projections of two vectors that are linearly independent of each other and of the
direction of projection are linearly independent. -/
theorem linearIndependent_vertProj_isometry
    {A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)} {e : EuclideanSpace ℝ (Fin 3)}
    (hA : A e = EuclideanSpace.single 2 1) {v w : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![v, w, e]) :
    LinearIndependent ℝ ![vertProj (A v), vertProj (A w)] := by
  rw [LinearIndependent.pair_iff]
  intro α β hαβ
  have h1 : vertProj (A (α • v + β • w)) = vertProj (A 0) := by
    rw [← vertProjL_apply, ← vertProjL_apply, map_add, map_smul, map_smul, map_add, map_smul,
      map_smul, map_zero, map_zero, vertProjL_apply, vertProjL_apply]
    exact hαβ
  obtain ⟨r, hr⟩ := (vertProj_isometry_eq_iff hA _ _).1 h1
  rw [sub_zero] at hr
  rw [Fintype.linearIndependent_iff] at h
  have h4 := h ![α, β, -r] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [hr, neg_smul, add_neg_cancel])
  have e0 := h4 0
  have e1 := h4 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
  exact ⟨e0, e1⟩

/-- The projection of a vector that is not parallel to the direction of projection is not
zero. -/
theorem vertProj_isometry_ne_zero
    {A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)} {e : EuclideanSpace ℝ (Fin 3)}
    (hA : A e = EuclideanSpace.single 2 1) {v : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![v, e]) : vertProj (A v) ≠ 0 := by
  intro h0
  have h1 : vertProj (A v) = vertProj (A 0) := by
    rw [h0, map_zero]
    unfold vertProj
    ext i
    fin_cases i <;> simp
  obtain ⟨r, hr⟩ := (vertProj_isometry_eq_iff hA _ _).1 h1
  rw [sub_zero] at hr
  have h2 := LinearIndependent.pair_iff.1 h 1 (-r) (by rw [one_smul, hr, neg_smul, add_neg_cancel])
  exact one_ne_zero h2.1

/-! ### Coincidences of the projection along a regular direction -/

/-- A parameter that is the same point of the circle as an end of the `j`-th chord is mapped to
the `j`-th double point. -/
theorem IsSingCurve.apply_eq_of_samePt {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    (hκ : IsSingCurve κ a b) {s : ℝ} {j : Fin k} (h : SamePt s (a j) ∨ SamePt s (b j)) :
    κ s = κ (a j) := by
  rcases h with h | h
  · exact h.apply_eq hκ.periodic
  · rw [h.apply_eq hκ.periodic, hκ.apply_eq j]

/-- Two parameters whose points on a singular curve coincide, without being the same point of the
circle, are mapped to one of the double points. -/
theorem IsSingCurve.exists_apply_eq_of_eq {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    (hκ : IsSingCurve κ a b) {s t : ℝ} (h : κ s = κ t) (hne : ¬ SamePt s t) :
    ∃ j, κ s = κ (a j) := by
  rcases (hκ.2.2.1 s t).1 h with h1 | ⟨j, ⟨h1, -⟩ | ⟨h1, -⟩⟩
  · exact absurd h1 hne
  · exact ⟨j, hκ.apply_eq_of_samePt (Or.inl h1)⟩
  · exact ⟨j, hκ.apply_eq_of_samePt (Or.inr h1)⟩

/-- For a regular direction `e`, two points of the curve that differ by a multiple of `e`, at
parameters that are not the same point of the circle, have velocities linearly independent of each
other and of `e`. -/
theorem IsRegularDir.linearIndependent_of_sub_eq {κ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {a b : Fin k → ℝ} {e : EuclideanSpace ℝ (Fin 3)} (he : IsRegularDir κ a b e)
    (hκ : IsSingCurve κ a b) {s t r : ℝ} (h : κ s - κ t = r • e) (hne : ¬ SamePt s t) :
    LinearIndependent ℝ ![deriv κ s, deriv κ t, e] := by
  by_cases hr : r = 0
  · subst hr
    rw [zero_smul, sub_eq_zero] at h
    rcases (hκ.2.2.1 s t).1 h with h1 | ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact absurd h1 hne
    · rw [hκ.deriv_eq_of_samePt h1, hκ.deriv_eq_of_samePt h2]
      exact he.2.1 j
    · rw [hκ.deriv_eq_of_samePt h1, hκ.deriv_eq_of_samePt h2]
      have h3 := (he.2.1 j).comp (Equiv.swap (0 : Fin 3) 1) (Equiv.injective _)
      convert h3 using 1
      funext i
      fin_cases i <;> rfl
  · exact he.2.2.1 s t r hr h

/-- For a regular direction `e`, no point of the curve differs from a double point by a nonzero
multiple of `e`, in either order. -/
theorem IsRegularDir.ne_of_apply_eq {κ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {a b : Fin k → ℝ} {e : EuclideanSpace ℝ (Fin 3)} (he : IsRegularDir κ a b e) {s t r : ℝ}
    (hr : r ≠ 0) (h : κ s - κ t = r • e) (j : Fin k) : κ s ≠ κ (a j) ∧ κ t ≠ κ (a j) := by
  constructor
  · intro hs
    refine he.2.2.2.1 t j (-r) (neg_ne_zero.2 hr) ?_
    rw [← hs, neg_smul, ← h]
    abel
  · intro ht
    refine he.2.2.2.1 s j r hr ?_
    rw [← ht]
    exact h

/-- **No triple points.** For a regular direction `e` of a singular curve, of three parameters
whose points differ by multiples of `e`, two are the same point of the circle. -/
theorem IsRegularDir.samePt_of_sub_eq {κ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {a b : Fin k → ℝ} {e : EuclideanSpace ℝ (Fin 3)} (he : IsRegularDir κ a b e)
    (hκ : IsSingCurve κ a b) (hab : IsChordParams a b) {s t u r r' : ℝ}
    (h : κ s - κ t = r • e) (h' : κ t - κ u = r' • e) :
    SamePt s t ∨ SamePt t u ∨ SamePt s u := by
  by_cases hr : r = 0
  · subst hr
    rw [zero_smul, sub_eq_zero] at h
    by_cases hst : SamePt s t
    · exact Or.inl hst
    obtain ⟨j, hj⟩ := hκ.exists_apply_eq_of_eq h hst
    by_cases hr' : r' = 0
    · subst hr'
      rw [zero_smul, sub_eq_zero] at h'
      rcases (hκ.2.2.1 t u).1 h' with h1 | ⟨j', hcp'⟩
      · exact Or.inr (Or.inl h1)
      · rcases (hκ.2.2.1 s t).1 h with h2 | ⟨j₁, hcp⟩
        · exact Or.inl h2
        · refine Or.inr (Or.inr ?_)
          rcases hcp with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rcases hcp' with ⟨ht', hu⟩ | ⟨ht', hu⟩
          · exact absurd (ht'.symm.trans ht) (hab.2.2 j' j₁)
          · have hjj := hab.2.1 j₁ j' (ht.symm.trans ht')
            subst hjj
            exact hs.trans hu.symm
          · have hjj := hab.1 j₁ j' (ht.symm.trans ht')
            subst hjj
            exact hs.trans hu.symm
          · exact absurd (ht.symm.trans ht') (hab.2.2 j₁ j')
    · exact absurd (h ▸ hj) (he.ne_of_apply_eq hr' h' j).1
  · by_cases hr' : r' = 0
    · subst hr'
      rw [zero_smul, sub_eq_zero] at h'
      by_cases htu : SamePt t u
      · exact Or.inr (Or.inl htu)
      obtain ⟨j, hj⟩ := hκ.exists_apply_eq_of_eq h' htu
      exact absurd hj (he.ne_of_apply_eq hr h j).2
    · by_cases hrr : r + r' = 0
      · have hsu : κ s = κ u := by
          have h3 : κ s - κ u = (r + r') • e := by
            rw [add_smul, ← h, ← h']
            abel
          rw [hrr, zero_smul, sub_eq_zero] at h3
          exact h3
        by_cases hsu' : SamePt s u
        · exact Or.inr (Or.inr hsu')
        obtain ⟨j, hj⟩ := hκ.exists_apply_eq_of_eq hsu hsu'
        exact absurd hj (he.ne_of_apply_eq hr h j).1
      · exact absurd h' (he.2.2.2.2 s t u r r' hr hr' hrr h)

/-! ### One diagram for all the resolutions -/

/-- **A resolution with one shadow.** Every singular knot `K` in `ℝ³` with `k` double points has
a complete resolution `T` whose knots have plane diagrams `D ε` with the same curve.  The two
parameters `p j`, `q j` of the `j`-th double point of `K` are the parameters of a crossing of this
curve, a different one for each `j`; the branch through `p j` passes over in `D ε` exactly when
`ε j` is true, and the overcrossings at the other crossings are the same in all `D ε`. -/
theorem exists_resolution_planeDiagram
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    ∃ (T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (D : (Fin k → Bool) → PlaneDiagram 1) (p q : Fin k → ℝ),
      K.IsUnsignedResolution T ∧ (∀ ε, (D ε).IsDiagramOf (T ε)) ∧
      (∀ ε i t, D ε i t = D (fun _ => false) i t) ∧
      (∀ j, D (fun _ => false) 0 (p j) = D (fun _ => false) 0 (q j) ∧
        ¬ Diagram.SameParam (0 : Fin 1) 0 (p j) (q j)) ∧
      (∀ j j', D (fun _ => false) 0 (p j) = D (fun _ => false) 0 (p j') → j = j') ∧
      (∀ ε j, (D ε).IsOver 0 (p j) ↔ ε j = true) ∧
      ∀ ε s, (∀ j, D (fun _ => false) 0 s ≠ D (fun _ => false) 0 (p j)) →
        ((D ε).IsOver 0 s ↔ (D fun _ => false).IsOver 0 s) := by
  classical
  have hκ := isSingCurve_singularLink K
  have hab := isChordParams_branch K
  obtain ⟨e, he1, he⟩ := exists_isRegularDir hκ
  obtain ⟨ζ, z1, z2, z3, z4, z5, z6⟩ := exists_crossing_bumps hκ hab he
  have hF := isUnfolding_add_height K he z1 z2 z3 z4 z5 z6
  obtain ⟨A, hA, hiso⟩ := exists_isometry_apply_eq_vertical e he1
  have hsum : ∀ u : Fin k → ℝ, ContDiff ℝ ∞ fun t : ℝ => ∑ l, u l * ζ l t := fun u =>
    ContDiff.sum fun l _ => contDiff_const.mul (z1 l)
  -- the knots of the resolution, turned so that `e` is vertical
  have hLex : ∀ ε : Fin k → Bool,
      ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ i t, L' i t = A (K 0 t + (∑ l, (if ε l then (1 : ℝ) else -1) * ζ l t) • e)) ∧
      (hF.link (fun j => if ε j then 1 else -1)
        (MarkedSingularLink.IsUnfolding.corner_ne_zero ε)).IsotopicB L' := fun ε =>
    ⟨(hF.link (fun j => if ε j then 1 else -1)
      (MarkedSingularLink.IsUnfolding.corner_ne_zero ε)).mapEquiv A.toContinuousLinearEquiv,
      fun i t => by
        rw [Link.mapEquiv_apply, MarkedSingularLink.IsUnfolding.link_apply]
        rfl,
      hiso _⟩
  choose L hLapp hLiso using hLex
  have hvp : ∀ (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
      vertProj (A (x + r • e)) = vertProj (A x) := fun x r =>
    (vertProj_isometry_eq_iff hA _ _).2 ⟨r, add_sub_cancel_left _ _⟩
  have hproj : ∀ ε i t, vertProj (L ε i t) = vertProj (A (K 0 t)) := fun ε i t => by
    rw [hLapp, hvp]
  have hheight : ∀ ε i t, L ε i t 2 =
      inner ℝ e (K 0 t) + ∑ l, (if ε l then (1 : ℝ) else -1) * ζ l t := by
    intro ε i t
    rw [hLapp, isometry_apply_two hA, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he1]
    ring
  have hderiv : ∀ ε i t, deriv (L ε i) t = A (deriv (K 0) t +
      deriv (fun t => ∑ l, (if ε l then (1 : ℝ) else -1) * ζ l t) t • e) := by
    intro ε i t
    have h1 : HasDerivAt (fun t => K 0 t + (∑ l, (if ε l then (1 : ℝ) else -1) * ζ l t) • e)
        (deriv (K 0) t + deriv (fun t => ∑ l, (if ε l then (1 : ℝ) else -1) * ζ l t) t • e) t :=
      ((K.contDiff 0).differentiable (by simp) t).hasDerivAt.add
        (((hsum _).differentiable (by simp) t).hasDerivAt.smul_const e)
    have h2 := A.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t h1
    have h3 : L ε i = fun t => A (K 0 t + (∑ l, (if ε l then (1 : ℝ) else -1) * ζ l t) • e) :=
      funext fun t => hLapp ε i t
    rw [h3]
    exact h2.deriv
  have hsp : ∀ (i j : Fin 1) (s t : ℝ), Diagram.SameParam i j s t ↔ SamePt s t :=
    fun i j s t => ⟨fun h => h.2, fun h => ⟨Subsingleton.elim _ _, h⟩⟩
  have hπ : ∀ s t, vertProj (A (K 0 s)) = vertProj (A (K 0 t)) ↔
      ∃ r : ℝ, K 0 s - K 0 t = r • e := fun s t => vertProj_isometry_eq_iff hA _ _
  -- the knots are in general position with respect to the vertical direction
  have himm : ∀ ε i t, vertProj (deriv (L ε i) t) ≠ 0 := by
    intro ε i t
    rw [hderiv, hvp]
    exact vertProj_isometry_ne_zero hA (he.1 t)
  have htrans : ∀ ε i j s t, vertProj (L ε i s) = vertProj (L ε j t) →
      ¬ Diagram.SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (L ε i) s), vertProj (deriv (L ε j) t)] := by
    intro ε i j s t h hne
    rw [hproj, hproj] at h
    obtain ⟨r, hr⟩ := (hπ s t).1 h
    rw [hderiv, hderiv, hvp, hvp]
    exact linearIndependent_vertProj_isometry hA
      (he.linearIndependent_of_sub_eq hκ hr fun h' => hne ((hsp i j s t).2 h'))
  have htriple : ∀ ε i j l s t u, vertProj (L ε i s) = vertProj (L ε j t) →
      vertProj (L ε j t) = vertProj (L ε l u) →
      Diagram.SameParam i j s t ∨ Diagram.SameParam j l t u ∨ Diagram.SameParam i l s u := by
    intro ε i j l s t u h h'
    rw [hproj, hproj] at h h'
    obtain ⟨r, hr⟩ := (hπ s t).1 h
    obtain ⟨r', hr'⟩ := (hπ t u).1 h'
    simp only [hsp]
    exact he.samePt_of_sub_eq hκ hab hr hr'
  -- their plane diagrams
  obtain ⟨D, hDapp, hDproj, hDover⟩ : ∃ D : (Fin k → Bool) → PlaneDiagram 1,
      (∀ ε i t, D ε i t = vertProj (A (K 0 t))) ∧ (∀ ε, (D ε).IsProjectionOf (L ε)) ∧
      ∀ ε i s, (D ε).IsOver i s ↔ ∃ j t, vertProj (L ε i s) = vertProj (L ε j t) ∧
        ¬ Diagram.SameParam i j s t ∧ L ε j t 2 < L ε i s 2 :=
    ⟨fun ε => PlaneDiagram.ofLink (L ε) (himm ε) (htrans ε) (htriple ε),
      fun ε i t => hproj ε i t, fun ε => PlaneDiagram.isProjectionOf_ofLink _ _ _ _,
      fun ε i s => Iff.rfl⟩
  refine ⟨fun ε => hF.link _ (MarkedSingularLink.IsUnfolding.corner_ne_zero ε), D,
    fun j => (K.branch j true).2, fun j => (K.branch j false).2, hF.isUnsignedResolution,
    fun ε => ⟨L ε, hLiso ε, hDproj ε⟩, fun ε i t => by rw [hDapp, hDapp], fun j => ⟨?_, ?_⟩,
    fun j j' h => ?_, fun ε j => ?_, fun ε s hs => ?_⟩
  · rw [hDapp, hDapp, hκ.apply_eq j]
  · exact fun h => hab.2.2 j j ((hsp _ _ _ _).1 h)
  · rw [hDapp, hDapp] at h
    obtain ⟨r, hr⟩ := (hπ _ _).1 h
    by_cases hr0 : r = 0
    · subst hr0
      rw [zero_smul, sub_eq_zero] at hr
      rcases (hκ.2.2.1 _ _).1 hr with h1 | ⟨l, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact hab.1 j j' h1
      · exact absurd h2 (hab.2.2 j' l)
      · exact absurd h1 (hab.2.2 j l)
    · exact absurd rfl (he.ne_of_apply_eq hr0 hr j').2
  · have h1 := (hDproj ε).2 0 0 (K.branch j true).2 (K.branch j false).2
      (by rw [hDapp, hDapp, hκ.apply_eq j]) (fun h => hab.2.2 j j ((hsp _ _ _ _).1 h))
    rw [h1, hheight, hheight, sum_mul_bump_eq z3 z4,
      Finset.sum_eq_zero (fun l _ => by rw [z5, mul_zero]), hκ.apply_eq j]
    cases ε j <;> simp
  · have hzero : ∀ t, vertProj (A (K 0 s)) = vertProj (A (K 0 t)) → ¬ SamePt s t →
        ∀ u : Fin k → ℝ, ∑ l, u l * ζ l s = 0 ∧ ∑ l, u l * ζ l t = 0 := by
      intro t h hne u
      obtain ⟨r, hr⟩ := (hπ s t).1 h
      have hr0 : r ≠ 0 := by
        rintro rfl
        rw [zero_smul, sub_eq_zero] at hr
        obtain ⟨j, hj⟩ := hκ.exists_apply_eq_of_eq hr hne
        exact hs j (by rw [hDapp, hDapp, hj])
      exact ⟨Finset.sum_eq_zero fun l _ => by rw [(z6 l s t r hr0 hr).1, mul_zero],
        Finset.sum_eq_zero fun l _ => by rw [(z6 l s t r hr0 hr).2, mul_zero]⟩
    rw [hDover, hDover]
    constructor
    · rintro ⟨j, t, h1, h2, h3⟩
      rw [hproj, hproj] at h1
      have hz := hzero t h1 fun h => h2 ((hsp _ _ _ _).2 h)
      refine ⟨j, t, by rw [hproj, hproj]; exact h1, h2, ?_⟩
      rw [hheight, hheight, (hz fun l => if ε l then (1 : ℝ) else -1).1,
        (hz fun l => if ε l then (1 : ℝ) else -1).2] at h3
      rw [hheight, hheight, (hz fun l => if (false : Bool) then (1 : ℝ) else -1).1,
        (hz fun l => if (false : Bool) then (1 : ℝ) else -1).2]
      exact h3
    · rintro ⟨j, t, h1, h2, h3⟩
      rw [hproj, hproj] at h1
      have hz := hzero t h1 fun h => h2 ((hsp _ _ _ _).2 h)
      refine ⟨j, t, by rw [hproj, hproj]; exact h1, h2, ?_⟩
      rw [hheight, hheight, (hz fun l => if (false : Bool) then (1 : ℝ) else -1).1,
        (hz fun l => if (false : Bool) then (1 : ℝ) else -1).2] at h3
      rw [hheight, hheight, (hz fun l => if ε l then (1 : ℝ) else -1).1,
        (hz fun l => if ε l then (1 : ℝ) else -1).2]
      exact h3

/-- **One code for all the resolutions of a singular knot.** Every singular knot `K` in `ℝ³` with
`k` double points has a complete resolution `T`, an oriented code `(P, o)` and `k` different
crossings `c j` of `P` such that, for every sequence `ε` of truth values, the code with the
crossings `c j`, `ε j` true, changed is a diagram of the knot `T ε`. -/
theorem exists_isDiagramOf_resolution
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    ∃ (T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (P : PD) (o : P.Orientation) (c : Fin k → P.Crossing),
      K.IsUnsignedResolution T ∧ Function.Injective c ∧ ∀ ε : Fin k → Bool,
        (P.crossingChanges ((Finset.univ.filter fun j => ε j = true).image c)).IsDiagramOf
          (o.crossingChanges ((Finset.univ.filter fun j => ε j = true).image c)) (T ε) := by
  obtain ⟨T, D, p, q, hT, hD, hfun, hpq, hinj, hover, hrest⟩ := exists_resolution_planeDiagram K
  obtain ⟨P, o, c, hc, hP⟩ := PD.exists_presents_crossingChanges D p q hfun hpq hinj hover hrest
  exact ⟨T, P, o, c, hT, hc, fun ε => ⟨D ε, hP ε, hD ε⟩⟩

end Vassiliev
