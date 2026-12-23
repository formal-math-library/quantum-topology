/-
Struts of the new colour moved across the junctions of the pieces of a skeleton.
-/
import Canon.Lemmas.Jacobi.Wheeling.Graft
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.JoinColours
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Push

/-!
# Struts at the junctions of joined pieces

The pieces of every strand of a skeleton are joined end to end and carry numbers `w z` with sum
zero on every component.  After joining, a product with powers of `∑ z, w z • X_z` is the same as
the conjugation by struts whose weight at a piece is minus the sum of the numbers before it.

## Main definitions

* `SkeinStructure.LoopExpansion.Beads.colourWinding k κ w`: the sum `∑ z, w z • X_z`.

## Main results

* `SkeinStructure.LoopExpansion.Beads.joinColours_colourStrut_junction`: one junction.
* `SkeinStructure.LoopExpansion.Beads.joinColours_mul_colourWinding_pow`: all junctions.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.TangleDiagram Finset
open scoped Nat

namespace SkeinStructure.LoopExpansion.Beads

section commute

variable (k : Type*) [CommRing k] {S : Type} [DecidableEq S] (κ : S → SiteKind)
  [hκ : Fact (∀ s, withColour κ s = SiteKind.interval ∨ withColour κ s = SiteKind.asterisk)]

/-- Struts to the new colour from two strands commute. -/
theorem commute_colourStrut (z z' : S) :
    Commute (colourStrut k κ z) (colourStrut k κ z') := by
  by_cases hz : z = z'
  · rw [hz]
  have h : Iso (withColour κ) ((colourStrutDiagram z).stack (colourStrutDiagram z'))
      ((colourStrutDiagram z').stack (colourStrutDiagram z)) := by
    refine ⟨Equiv.sumComm _ _, Equiv.sumComm _ _, sum_comm _ _, ?_⟩
    rintro (_ | t)
    · change List.Perm _ _
      refine List.Perm.trans ?_ (List.Perm.of_eq (legs_sumComm _ _).symm)
      exact List.perm_append_comm
    · refine SiteKind.SameLegs.of_eq _ (Eq.trans ?_ (legs_sumComm _ _).symm)
      refine stack_legs_comm_of_nil _ _ ?_
      by_cases ht : t = z
      · exact Or.inr (struts_legs_of_ne _ _ _ _ (fun h => hz (ht ▸ Option.some.inj h))
          (Option.some_ne_none t))
      · exact Or.inl (struts_legs_of_ne _ _ _ _ (fun h => ht (Option.some.inj h))
          (Option.some_ne_none t))
  rw [Commute, SemiconjBy, colourStrut, colourStrut, TangleSpace.of_mul_of, TangleSpace.of_mul_of]
  exact (TangleSpace.of_iso h).symm

end commute

variable {k : Type*} [Field k] {S : Type} [Fintype S] [DecidableEq S] {κ : S → SiteKind}
  [hκ : Fact (∀ s, withColour κ s = SiteKind.interval ∨ withColour κ s = SiteKind.asterisk)]
  {R : Type} {κ' : R → SiteKind} {ĉ : R → List (Option S)}

omit [Fintype S] in
/-- **One junction.** A strut at the end of a piece is a strut at the beginning of the next. -/
theorem joinColours_colourStrut_junction (hc : IsColouredJoining (withColour κ) κ' ĉ) {r : R}
    {s t : S} {u v : List (Option S)} (hr : ĉ r = u ++ some s :: some t :: v)
    (f : TangleSpace k (withColour κ)) :
    joinColours k hc (f * colourStrut k κ s) = joinColours k hc (colourStrut k κ t * f) := by
  induction f using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [add_mul, mul_add, map_add, map_add, ha, hb]
  | hsmul c a ha => rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, ha]
  | hof D =>
    rw [colourStrut, colourStrut, TangleSpace.of_mul_of, TangleSpace.of_mul_of, joinColours_of,
      joinColours_of]
    refine (TangleSpace.of_iso ⟨Equiv.sumComm _ _, Equiv.sumComm _ _, ?_, ?_⟩).symm
    · exact sum_comm D.graph (colourStrutDiagram s).graph
    · intro r'
      change (κ' r').SameLegs
        ((ĉ r').flatMap fun p => ((colourStrutDiagram t).legs p).map Sum.inl ++
          (D.legs p).map Sum.inr)
        (((ĉ r').flatMap fun p => (D.legs p).map Sum.inl ++
          ((colourStrutDiagram s).legs p).map Sum.inr).map (Equiv.sumComm _ _))
      have e : ∀ p, ((D.legs p).map Sum.inl ++
          ((colourStrutDiagram s).legs p).map Sum.inr).map (Equiv.sumComm _ _) =
          (D.legs p).map Sum.inr ++ ((colourStrutDiagram s).legs p).map Sum.inl := fun p =>
        legs_sumComm _ _
      refine (congrArg (SiteKind.SameLegs (κ' r') _)
        (Eq.trans List.map_flatMap (List.flatMap_congr fun p _ => e p))).mpr ?_
      have hst : s ≠ t := fun h => by
        have := hc.toIsCutting.nodup r
        rw [hr, h] at this
        exact absurd this fun hn =>
          (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1 List.mem_cons_self
      have hnil : ∀ p, p ≠ some s → p ≠ some t → p ≠ none →
          (colourStrutDiagram s).legs p = [] ∧ (colourStrutDiagram t).legs p = [] :=
        fun p h1 h2 h3 => ⟨struts_legs_of_ne _ _ _ _ h1 h3, struts_legs_of_ne _ _ _ _ h2 h3⟩
      by_cases hn : none ∈ ĉ r'
      · rcases hc.2 r' with ⟨p, hp, hκ', -⟩ | ⟨hp, -⟩
        · rw [hp, List.mem_singleton] at hn
          subst hn
          rw [hp, hκ']
          simp only [List.flatMap_singleton]
          change List.Perm _ _
          rw [struts_legs_right, struts_legs_right]
          exact List.perm_append_comm
        · exact absurd (hp none hn) (fun h => by cases h)
      · have hnone : ∀ p ∈ ĉ r', p ≠ none := fun p hp h => hn (h ▸ hp)
        refine SiteKind.SameLegs.of_eq _ ?_
        by_cases hrr : r' = r
        · subst hrr
          rw [hr]
          have hnd := hc.toIsCutting.nodup r'
          rw [hr] at hnd
          have hu : ∀ p ∈ u, p ≠ some s ∧ p ≠ some t := fun p hp =>
            ⟨(List.nodup_append.1 hnd).2.2 p hp _ List.mem_cons_self,
              (List.nodup_append.1 hnd).2.2 p hp _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
          have hv : ∀ p ∈ v, p ≠ some s ∧ p ≠ some t := fun p hp => by
            have h2 := (List.nodup_append.1 hnd).2.1
            rw [List.nodup_cons, List.nodup_cons] at h2
            exact ⟨fun h => h2.1 (h ▸ List.mem_cons_of_mem _ hp), fun h => h2.2.1 (h ▸ hp)⟩
          simp only [List.flatMap_append, List.flatMap_cons]
          rw [struts_legs_left, struts_legs_left,
            struts_legs_of_ne _ _ _ _ (Option.some_injective S |>.ne hst) (Option.some_ne_none _),
            struts_legs_of_ne _ _ _ _ (Option.some_injective S |>.ne (Ne.symm hst))
              (Option.some_ne_none _)]
          have hrest : ∀ l : List (Option S),
              (∀ p ∈ l, p ∈ ĉ r' ∧ p ≠ some s ∧ p ≠ some t) →
              l.flatMap (fun p => ((colourStrutDiagram t).legs p).map Sum.inl ++
                (D.legs p).map Sum.inr) =
              l.flatMap (fun p => (D.legs p).map Sum.inr ++
                ((colourStrutDiagram s).legs p).map Sum.inl) := fun l hl =>
            List.flatMap_congr fun p hp => by
              obtain ⟨h1, h2⟩ := hnil p (hl p hp).2.1 (hl p hp).2.2 (hnone p (hl p hp).1)
              rw [h1, h2]
              exact (List.nil_append _).trans (List.append_nil _).symm
          rw [hrest u fun p hp => ⟨hr ▸ List.mem_append_left _ hp, hu p hp⟩,
            hrest v fun p hp => ⟨hr ▸ List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)), hv p hp⟩]
          simp only [List.map_nil, List.nil_append, List.append_nil, List.append_assoc]
          rfl
        · refine List.flatMap_congr fun p hp => ?_
          have hd := hc.toIsCutting.disjoint r' r hrr hp
          obtain ⟨h1, h2⟩ := hnil p (fun h => hd (by rw [hr, h]; simp))
            (fun h => hd (by rw [hr, h]; simp)) (hnone p hp)
          rw [h1, h2]
          exact (List.nil_append _).trans (List.append_nil _).symm

/-- The struts to the new colour weighted by `w`. -/
def colourWinding (k : Type*) [Field k] (κ : S → SiteKind) (w : S → k) :
    TangleSpace k (withColour κ) :=
  ∑ z, w z • colourStrut k κ z

/-- The weighted struts commute with every strut. -/
theorem commute_colourStrut_colourWinding (z : S) (w : S → k) :
    Commute (colourStrut k κ z) (colourWinding k κ w) :=
  Commute.sum_right _ _ _ fun z' _ => (commute_colourStrut k κ z z').smul_right (w z')

variable [CharZero k] (P : S → k)

omit [CharZero k] in
/-- The commutator kills the weighted struts, so passes powers of them. -/
theorem colourAd_mul_colourWinding_pow (w : S → k) (g : TangleSpace k (withColour κ)) (N : ℕ) :
    colourAd k κ P (g * colourWinding k κ w ^ N) = colourAd k κ P g * colourWinding k κ w ^ N := by
  simp only [colourAd, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [smul_mul_assoc, sub_mul, mul_assoc g,
      ← ((commute_colourStrut_colourWinding z w).pow_right N).eq,
    ← mul_assoc, ← mul_assoc]

variable {P} {ι : Type} [Fintype ι] {c : ι → List S} {e : ι → R} {w : S → k}

omit [Fintype S] [DecidableEq S] [CharZero k] [Fintype ι] in
/-- The telescope along the pieces of one component. -/
theorem sum_map_telescope {M : Type*} [AddCommGroup M] [Module k M] (g h : S → M) (i : ι)
    (hP : ∀ u z v, c i = u ++ z :: v → P z = -(u.map w).sum) (hw : ((c i).map w).sum = 0)
    (hgh : ∀ u a b v, c i = u ++ a :: b :: v → g a = h b) :
    ((c i).map fun z => w z • g z).sum = ((c i).map fun z => P z • (g z - h z)).sum := by
  have key : ∀ v u a, c i = u ++ a :: v →
      (((a :: v).map fun z => w z • g z).sum) + (-(P a • h a)) =
        ((a :: v).map fun z => P z • (g z - h z)).sum := by
    intro v
    induction v with
    | nil =>
      intro u a hl
      have h1 := hP u a [] hl
      have h2 : P a = w a := by
        rw [hl, List.map_append, List.sum_append] at hw
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hw
        rw [h1]
        exact neg_eq_of_add_eq_zero_right hw
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [← h2, smul_sub, sub_eq_add_neg]
    | cons b v ih =>
      intro u a hl
      have h1 := hP u a (b :: v) hl
      have hl' : c i = (u ++ [a]) ++ b :: v := by rw [hl]; simp
      have h2 : P b = P a - w a := by
        rw [hP (u ++ [a]) b v hl', h1]
        simp [sub_eq_add_neg, add_comm]
      have h3 := ih (u ++ [a]) b hl'
      have h4 := hgh u a b v hl
      simp only [List.map_cons, List.sum_cons] at h3 ⊢
      rw [← h3, ← h4, h2, smul_sub, sub_smul]
      abel
  rcases hl : c i with _ | ⟨a, v⟩
  · rfl
  · have h0 : P a = 0 := by simpa using hP [] a v (by simpa using hl)
    simpa [h0] using key v [] a (by simpa using hl)

omit [CharZero k] in
/-- **Struts moved across all junctions.** Joined, a product with the `N`-th power of the struts
weighted by the windings `w` is `N !` times the conjugation with the weights `P`. -/
theorem joinColours_mul_colourWinding_pow (hc : IsColouredJoining (withColour κ) κ' ĉ)
    (hcut : IsCutting c) (he : ∀ i, ĉ (e i) = (c i).map some)
    (hP : ∀ i u z v, c i = u ++ z :: v → P z = -(u.map w).sum)
    (hw : ∀ i, ((c i).map w).sum = 0) (f : TangleSpace k (withColour κ)) (N : ℕ) :
    joinColours k hc (f * ((N ! : k)⁻¹ • colourWinding k κ w ^ N)) =
      joinColours k hc (colourLift k κ P N f) := by
  classical
  have hsum : ∀ {M : Type _} [AddCommMonoid M] (F : S → M), ∑ z, F z =
      ∑ i, ((c i).map F).sum := fun {M} _ F => by
    have hu : (Finset.univ : Finset S) = Finset.univ.biUnion fun i => (c i).toFinset := by
      ext z
      simpa using hcut.cover z
    rw [hu, Finset.sum_biUnion fun i _ i' _ h => by
      simpa [Function.onFun, List.disjoint_toFinset_iff_disjoint] using hcut.disjoint i i' h]
    exact Finset.sum_congr rfl fun i _ => List.sum_toFinset _ (hcut.nodup i)
  have hone : ∀ g, joinColours k hc (g * colourWinding k κ w) =
      -joinColours k hc (colourAd k κ P g) := fun g => by
    simp only [colourWinding, colourAd, Finset.mul_sum, mul_smul_comm, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, map_sub, ← Finset.sum_neg_distrib]
    rw [hsum, hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := sum_map_telescope (fun z => joinColours k hc (g * colourStrut k κ z))
      (fun z => joinColours k hc (colourStrut k κ z * g)) i (hP i) (hw i) fun u a b v hl =>
        joinColours_colourStrut_junction hc (r := e i) (u := u.map some) (v := v.map some)
          (by rw [he, hl]; simp) g
    refine h.trans (congrArg List.sum (List.map_congr_left fun z _ => ?_))
    rw [← smul_neg, neg_sub]
  have hpow : ∀ M : ℕ, ∀ g, joinColours k hc (g * colourWinding k κ w ^ M) =
      (-1 : k) ^ M • joinColours k hc ((colourAd k κ P ^ M) g) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      intro g
      rw [pow_succ, ← mul_assoc, hone, colourAd_mul_colourWinding_pow, ih, pow_succ, pow_succ,
        Module.End.mul_apply, mul_neg_one, neg_smul]
  rw [mul_smul_comm, map_smul, hpow, colourLift, LinearMap.smul_apply, map_smul, smul_smul,
    mul_comm]

end SkeinStructure.LoopExpansion.Beads

end
