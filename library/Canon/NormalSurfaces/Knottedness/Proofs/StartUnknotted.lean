import Canon.Lemmas.NormalSurfaces.Knottedness.Start.Invariants
import Canon.NormalSurfaces.Knottedness.Proofs.PatternFlags
import Canon.NormalSurfaces.Knottedness.Proofs.StageComplex

/-!
# A disc shows that the first stage is not useful

Let a connected acyclic pattern on the tetrahedra of a first stage meet the edges dual to a
function mod 2 on pairs of vertices, adding up on the boundary triangles, oddly often. Its
boundary arcs give closed walks in the lakes that are null in the complex, as the surface of the
pattern is simply connected, and one of them is odd for the function, so not null in the faces.

## Main results

* `Knottedness.IsStageData.not_isPiUseful_start_of_pattern`.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles Stage PatternedComplex Canon Canon.TetraComplex

/-- A sum over a period may be shifted by one. -/
theorem sum_range_shift {A : Type*} [AddCommMonoid A] (g : ℕ → A) {P : ℕ} (h : g P = g 0) :
    ∑ k ∈ Finset.range P, g (k + 1) = ∑ k ∈ Finset.range P, g k := by
  cases P with
  | zero => rfl
  | succ P => rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun k => g k), h]

/-- Where a sum of values mod 2 over two involutions is one, some class of the two has a start
from which the values along the walk and at the partners along it add up to one. -/
theorem exists_walk_sum {X : Type*} [Fintype X] [DecidableEq X] {a b : Perm X}
    (ha : ∀ x, a (a x) = x) (ha' : ∀ x, a x ≠ x) (hb : ∀ x, b (b x) = x) (hb' : ∀ x, b x ≠ x)
    {f : X → ZMod 2} (hf : ∑ x, f x = 1) :
    ∃ x P, (⇑(b * a))^[P] x = x ∧
      ∑ k ∈ Finset.range P, (f (a ((⇑(b * a))^[k] x)) + f ((⇑(b * a))^[k + 1] x)) = 1 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, ∑ y with circleSetoid a b x y, f y ≠ 0 := by
    by_contra! hno
    rw [← Finset.sum_fiberwise Finset.univ (Quotient.mk (circleSetoid a b)) f,
      Finset.sum_eq_zero fun Q _ => ?_] at hf
    · exact zero_ne_one hf
    obtain ⟨x, rfl⟩ := Quotient.exists_rep Q
    rw [← hno x]
    refine Finset.sum_congr (Finset.filter_congr fun y _ => ?_) fun _ _ => rfl
    exact ⟨fun e => Setoid.symm' _ (Quotient.exact e),
      fun e => (Quotient.sound e).symm⟩
  set π : X → X := ⇑(b * a) with hπ
  set P := Function.minimalPeriod π x with hPdef
  have hper : π^[P] x = x := Function.iterate_minimalPeriod
  have hpos : 0 < P := by
    obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (b * a))
    exact Function.IsPeriodicPt.minimalPeriod_pos hm (by
      show π^[m] x = x
      rw [hπ, ← Perm.coe_pow, e, Perm.one_apply])
  let O := (Finset.range P).image fun k => π^[k] x
  have hO : ∀ k, π^[k] x ∈ O := fun k => Finset.mem_image.2
    ⟨k % P, Finset.mem_range.2 (Nat.mod_lt _ hpos), Function.iterate_mod_minimalPeriod_eq⟩
  have hdisj : Disjoint O (O.image a) := by
    refine Finset.disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨z, hz, e⟩ := Finset.mem_image.1 hy'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    refine apply_ne_iterate ha ha' hb hb' (j + (P - i)) (π^[i] x) ?_
    rw [← hπ, ← Function.iterate_add_apply, show j + (P - i) + i = j + P by
      have := Finset.mem_range.1 hi; omega, Function.iterate_add_apply, hper]
    exact e
  have hset : ({y | circleSetoid a b x y} : Finset X) = O ∪ O.image a := by
    refine Finset.Subset.antisymm (fun y hy => ?_) fun y hy => ?_
    · have hstepa : ∀ z, z ∈ O ∪ O.image a → a z ∈ O ∪ O.image a := fun z hz => by
        rcases Finset.mem_union.1 hz with h | h
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem a h)
        · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 h
          rw [ha]
          exact Finset.mem_union_left _ ho
      have hstepb : ∀ z, z ∈ O ∪ O.image a → b z ∈ O ∪ O.image a := fun z hz => by
        rcases Finset.mem_union.1 hz with h | h
        · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
          refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨π^[k + (P - 1)] x, hO _, ?_⟩)
          have : π (π^[k + (P - 1)] x) = π^[k] x := by
            rw [← Function.iterate_succ_apply' π, show (k + (P - 1)).succ = k + P by omega,
              Function.iterate_add_apply, hper]
          rw [← this, hπ, Perm.mul_apply, hb]
        · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 h
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ho
          refine Finset.mem_union_left _ ?_
          show π (π^[k] x) ∈ O
          rw [← Function.iterate_succ_apply' π]
          exact hO _
      let s : Setoid X := Setoid.ker fun z => decide (z ∈ O ∪ O.image a)
      have hle : circleSetoid a b ≤ s := circleSetoid_le
        (fun z => decide_eq_decide.2 ⟨hstepa z, fun hz => ha z ▸ hstepa _ hz⟩)
        fun z => decide_eq_decide.2 ⟨hstepb z, fun hz => hb z ▸ hstepb _ hz⟩
      exact (decide_eq_decide.1 (hle (Finset.mem_filter.1 hy).2)).1
        (Finset.mem_union_left _ (hO 0))
    · have hk : ∀ k, circleSetoid a b x (π^[k] x) := by
        intro k
        induction k with
        | zero => exact Setoid.refl' _ _
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact Setoid.trans' _ ih (Setoid.trans' _ (circleSetoid_left a b _)
            (circleSetoid_right a b _))
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.1 hy with h | h
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
        exact hk k
      · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 h
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ho
        exact Setoid.trans' _ (hk k) (circleSetoid_left a b _)
  have hinj : Set.InjOn (fun k => π^[k] x) (Finset.range P : Set ℕ) := fun i hi j hj =>
    Function.iterate_injOn_Iio_minimalPeriod (by simpa using hi) (by simpa using hj)
  refine ⟨x, P, hper, ?_⟩
  rw [hset, Finset.sum_union hdisj, Finset.sum_image (a.injective.injOn),
    Finset.sum_image hinj, Finset.sum_image hinj] at hx
  have h2 : ∀ r : ZMod 2, r ≠ 0 → r = 1 := by decide
  rw [Finset.sum_add_distrib, sum_range_shift (fun k => f (π^[k] x)) (by simp [hper]),
    add_comm]
  exact h2 _ hx

/-- Walks that follow a map one step at a time follow it any number of steps. -/
theorem exists_iterate_walk {C : PatternedComplex} {X : Type*} (π : X → X)
    (L : X → List (Fin C.size)) (e : X → Fin C.size) (u : X → C.Pi)
    (W : Fin C.size → Multiplicative (ZMod 2)) (f : X → ZMod 2)
    (hk : ∀ q, ∀ d ∈ L q, C.kind d = .lake) (hp : ∀ q, C.IsPath (e q) (L q) (e (π q)))
    (hv : ∀ q, C.piValue (L q) = (u q)⁻¹ * u (π q))
    (hw : ∀ q, (C.walkValue W (L q)).toAdd = f q) (q₀ : X) (N : ℕ) :
    ∃ l, (∀ d ∈ l, C.kind d = .lake) ∧ C.IsPath (e q₀) l (e (π^[N] q₀)) ∧
      C.piValue l = (u q₀)⁻¹ * u (π^[N] q₀) ∧
      (C.walkValue W l).toAdd = ∑ k ∈ Finset.range N, f (π^[k] q₀) := by
  induction N with
  | zero =>
    refine ⟨[], by simp, ?_, by simp [piValue], by simp⟩
    simp only [isPath_nil, Function.iterate_zero, id_eq]
    exact Perm.SameCycle.refl _ _
  | succ j ih =>
    obtain ⟨l, hk', hp', hv', hw'⟩ := ih
    refine ⟨l ++ L (π^[j] q₀), fun d hd => (List.mem_append.1 hd).elim (hk' d) (hk _ d),
      ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply']
      exact hp'.append (hp _)
    · rw [piValue, walkValue_append, ← piValue, ← piValue, hv', hv, Function.iterate_succ_apply']
      group
    · rw [walkValue_append, toAdd_mul, hw', hw, Finset.sum_range_succ]

namespace IsStageData

variable {V : Type*} [LinearOrder V] {n : ℕ} {v : Fin n → Fin 4 → V} (h : IsStageData v)
  {K : TetraComplex V} (hv : IsListing v K)
include h hv

omit hv in
/-- Long darts at one boundary triangle are at one face. -/
theorem facePlace_eq_of_boundary (hv : IsListing v K) {d d' : Fin (n * 36)} {F : Finset V}
    (hF : K.IsBoundaryTriangle F) (hf : faceOf v d = F) (hf' : faceOf v d' = F) :
    facePlace d' = facePlace d := by
  have hm : ∀ {e}, faceOf v e = F →
      Finset.univ.image (v (facePlace e).1) ∈ K.tetsAt F := fun {e} he =>
    he ▸ (h.mem_tetsAt_faceSet hv (facePlace e)).1
  exact h.faceSet_injective (hv.inj (Finset.card_le_one.1 hF.2.le _ (hm hf') _ (hm hf)))
    (hf'.trans hf.symm)

/-- The edge potentials read by tetrahedron and edge, and their quotients along the sides of a
pattern. -/
theorem exists_tetPotential {H : Type*} [Group H] (c : h.start.Cochain H)
    (hK : K.IsPseudoManifold) :
    ∃ (ψ : Fin (n * 36) → H) (Ψ : Finset V → Finset V → H),
      (∀ d, IsLong n d → ψ (reverse n d) = ψ d) ∧
      (∀ d, IsLong n d → kindOf v (dartEquiv n d) = .glued →
        ψ d = c.cross (h.oldDart d) * ψ (gluePerm h d)) ∧
      (∀ d, IsLong n d → Ψ (Finset.univ.image (v (dartEquiv n d).1)) (edgeSet v d) = ψ d) ∧
      ∀ F e e', F ∈ K.triangles → e ⊆ F → e' ⊆ F → e.card = 2 → e'.card = 2 →
        ∀ s ∈ K.tetsAt F, ∀ t ∈ K.tetsAt F,
          (Ψ t e)⁻¹ * Ψ t e' = (Ψ s e)⁻¹ * Ψ s e' := by
  classical
  obtain ⟨ψ, hflip, hglue⟩ := h.exists_edgePotential c (h.hasOpenEdges hv hK)
  let Q : Finset V → Finset V → Fin (n * 36) → Prop := fun s e d =>
    IsLong n d ∧ Finset.univ.image (v (dartEquiv n d).1) = s ∧ edgeSet v d = e
  let Ψ : Finset V → Finset V → H := fun s e => if hx : ∃ d, Q s e d then ψ hx.choose else 1
  have hΨ : ∀ d, IsLong n d →
      Ψ (Finset.univ.image (v (dartEquiv n d).1)) (edgeSet v d) = ψ d := fun d hd => by
    have hx : ∃ d', Q (Finset.univ.image (v (dartEquiv n d).1)) (edgeSet v d) d' :=
      ⟨d, hd, rfl, rfl⟩
    simp only [Ψ, dif_pos hx]
    obtain ⟨h₁, h₂, h₃⟩ := hx.choose_spec
    rcases (h.eq_or_eq_reverse hd h₁ (hv.inj h₂) h₃).1 with e | e
    · rw [e]
    · rw [e, hflip d hd]
  refine ⟨ψ, Ψ, hflip, hglue, hΨ, fun F e e' hF he he' h2 h2' s hs t ht => ?_⟩
  by_cases hst : t = s
  · rw [hst]
  obtain ⟨p, hps, rfl⟩ := h.exists_faceSet_eq hv hs (card_of_mem_triangles hF)
  obtain ⟨q, hq, rfl⟩ := h.exists_matched hv ht (hps ▸ hst)
  obtain ⟨d, hd, hdp, rfl⟩ := exists_long_of_subset he h2
  obtain ⟨d', hd', hdp', rfl⟩ := exists_long_of_subset he' h2'
  have key : ∀ {y : Fin (n * 36)}, IsLong n y → facePlace y = p →
      Ψ s (edgeSet v y) = ψ y ∧ Ψ (Finset.univ.image (v q.1)) (edgeSet v y) = ψ (gluePerm h y) ∧
        kindOf v (dartEquiv n y) = .glued := by
    intro y hy hyp
    have hk : kindOf v (dartEquiv n y) = .glued := by
      rw [kindOf_eq_of_long hy, hyp, (partner_eq_some_iff h).2 hq]
      simp
    have hm := h.facePlace_gluePerm hk hy
    rw [hyp] at hm
    refine ⟨?_, ?_, hk⟩
    · rw [← hps, ← hyp]
      exact hΨ y hy
    · rw [h.matched_unique _ _ _ hq hm, ← h.edgeSet_gluePerm hk hy]
      exact hΨ _ (h.isLong_gluePerm hk hy)
  obtain ⟨a₁, a₂, ak⟩ := key hd hdp
  obtain ⟨b₁, b₂, bk⟩ := key hd' hdp'
  rw [a₁, a₂, b₁, b₂, hglue d hd ak, hglue d' hd' bk,
    h.cross_oldDart_eq c hd hd' (hdp'.trans hdp.symm)]
  group

/-- From one boundary triangle at an edge in the boundary to the other runs a path in the lakes,
weighed by the values at the two rims. -/
theorem exists_rimPath {w : V → V → ZMod 2}
    (hw : ∀ F, K.IsBoundaryTriangle F → ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, w a b + w b c = w a c)
    {ψ : Fin (n * 36) → h.start.Pi} (hflip : ∀ d, IsLong n d → ψ (reverse n d) = ψ d)
    (hglue : ∀ d, IsLong n d → kindOf v (dartEquiv n d) = .glued →
      ψ d = h.start.piCochain.cross (h.oldDart d) * ψ (gluePerm h d))
    {d : Fin (n * 36)} (hd : IsLong n d) (hk : kindOf v (dartEquiv n d) ≠ .glued)
    (hb : K.IsBoundaryTriangle (faceOf v d)) :
    ∃ m, IsLong n m ∧ m ≠ d ∧ (stage v h).boundaryMate d = m ∧
      edgeSet v m = edgeSet v d ∧ K.IsBoundaryTriangle (faceOf v m) ∧
      ∃ l, (∀ e ∈ l, h.start.kind e = .lake) ∧
        h.start.IsPath (h.oldDart d) l (h.oldDart m) ∧
        h.start.piValue l = ψ d * (ψ m)⁻¹ ∧
        (h.start.walkValue (fun u => Multiplicative.ofAdd (h.weightAt w u)) l).toAdd =
          rimValue w (faceOf v d) (edgeSet v d) + rimValue w (faceOf v m) (edgeSet v d) := by
  obtain ⟨m, hne, hml, hmk, hmate, hfar, htail, l, hlk, hp, hval, hq⟩ :=
    h.exists_edgePath h.start.piCochain hflip hglue hd hk
  have hme : edgeSet v m = (edgeSet v d) := by
    rw [edgeSet, edgeSet, hfar, htail, Finset.pair_comm]
  have hmb : K.IsBoundaryTriangle (faceOf v m) := by
    rw [faceOf, h.isBoundaryTriangle_faceSet_iff hv]
    rw [kindOf_eq_of_long hml] at hmk
    simpa using hmk
  refine ⟨m, hml, hne, hmate, hme, hmb, l, hlk, hp, hval, ?_⟩
  rw [hq _ fun a b hab hvab => by rw [h.weightAt_congr hab hvab]]
  rw [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, CharTwo.neg_eq]
  have hx₁ : h.cornerVertex (h.oldDart (d)) = tailVertex v (d) :=
    (h.cornerVertex_oldDart hd).1
  have hm₁ : h.cornerVertex (h.start.next (h.oldDart m)) = tailVertex v (d) := by
    rw [next_apply, h.cornerVertex_rot, (h.cornerVertex_oldDart hml).2, hfar]
  simp only [weightAt, h.regionSet_next, h.regionSet_oldDart hd,
    h.regionSet_oldDart hml, hx₁, hm₁]
  have hG : edgeSet v d ⊆ faceOf v m := hme ▸ edgeSet_subset_faceOf hml
  have hi := edgeSet_subset_faceOf (v := v) hd
  have he : (edgeSet v d).Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  rw [rimValue_eq w (he.mono hi) he, rimValue_eq w (he.mono hG) he]
  have hp₀ : tailVertex v (d) ∈ (edgeSet v d) := Finset.mem_insert_self _ _
  have hp₁ := (edgeSet v d).min'_mem he
  generalize tailVertex v (d) = p, (edgeSet v d).min' he = p' at hp₀ hp₁ ⊢
  have h₁ := hw _ hb _ ((faceOf v d).min'_mem (he.mono hi)) p (hi hp₀) p' (hi hp₁)
  have h₂ := hw _ hmb _ ((faceOf v m).min'_mem (he.mono hG)) p (hG hp₀) p' (hG hp₁)
  linear_combination h₁ + h₂ - CharTwo.add_self_eq_zero (w p p')

/-- A boundary incidence of a pattern has a long dart that is not glued. -/
theorem exists_long_of_incidence {P : K.Pattern} {F : Finset V} {x}
    (hi : P.IsIncidence F x) (hb : K.IsBoundaryTriangle F) :
    ∃ d, IsLong n d ∧ faceOf v d = F ∧ edgeSet v d = x.1 ∧
      kindOf v (dartEquiv n d) ≠ .glued := by
  obtain ⟨s, hs⟩ := tetsAt_nonempty hi.1
  obtain ⟨p, -, hp⟩ := h.exists_faceSet_eq hv hs (card_of_mem_triangles hi.1)
  obtain ⟨d, hd, hdp, hde⟩ := exists_long_of_subset (v := v) (p := p) (e := x.1)
    (hp ▸ hi.2.2) (P.card_fst hi.2.1)
  refine ⟨d, hd, by rw [faceOf, hdp, hp], hde, ?_⟩
  rw [kindOf_eq_of_long hd, hdp, (h.isBoundaryTriangle_faceSet_iff hv p).1 (hp ▸ hb)]
  simp

omit h hv in
/-- An odd count on the edges of a cap needs an incidence on the boundary. -/
theorem exists_boundary_incidence_of_odd {P : K.Pattern} {w : V → V → ZMod 2}
    (hodd : (P.countOn (K.capEdges w) : ZMod 2) = 1) :
    ∃ F x, P.IsIncidence F x ∧ (K.tetsAt F).card = 1 := by
  by_contra hno
  have : P.boundaryIncidences = ∅ := Finset.eq_empty_of_forall_notMem fun q hq =>
    hno ⟨_, _, (Pattern.mem_boundaryIncidences.1 hq).1,
      (Pattern.mem_boundaryIncidences.1 hq).2.2⟩
  rw [Pattern.countOn_capEdges, this, Finset.sum_empty] at hodd
  exact zero_ne_one hodd

/-- **A disc with an odd boundary shows that the first stage is not useful.** -/
theorem not_isPiUseful_start_of_pattern (hK : K.IsPseudoManifold) {w : V → V → ZMod 2}
    (hw : ∀ F, K.IsBoundaryTriangle F → ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, w a b + w b c = w a c)
    {P : K.Pattern} (hP : P.IsAcyclic) (hc : P.IsConnected)
    (hodd : (P.countOn (K.capEdges w) : ZMod 2) = 1) : ¬ h.start.IsPiUseful := by
  classical
  intro huse
  obtain ⟨ψ, Ψ, hflip, hglue, hΨ, hside⟩ := h.exists_tetPotential hv h.start.piCochain hK
  let X := {q // q ∈ P.boundaryIncidences}
  have hX (q : X) : P.IsIncidence q.1.1 q.1.2 ∧ K.IsBoundaryTriangle q.1.1 :=
    Pattern.mem_boundaryIncidences.1 q.2
  have hex : ∀ q : X, ∃ d, IsLong n d ∧ faceOf v d = q.1.1 ∧ edgeSet v d = q.1.2.1 ∧
      kindOf v (dartEquiv n d) ≠ .glued := fun q => h.exists_long_of_incidence hv (hX q).1 (hX q).2
  choose D hDl hDf hDe hDk using hex
  have huniq : ∀ (q : X) d, IsLong n d → faceOf v d = q.1.1 → edgeSet v d = q.1.2.1 → d = D q :=
      fun q d hd hf he => by
    have hp := h.facePlace_eq_of_boundary hv (hX q).2 (hDf q) hf
    exact (h.eq_or_eq_reverse (hDl q) hd (congrArg Prod.fst hp :) (he.trans (hDe q).symm)).2 hp
  have hpath : ∀ q : X, ∃ m, IsLong n m ∧ m ≠ D q ∧ (stage v h).boundaryMate (D q) = m ∧
      edgeSet v m = q.1.2.1 ∧ K.IsBoundaryTriangle (faceOf v m) ∧
      ∃ l, (∀ e ∈ l, h.start.kind e = .lake) ∧
        h.start.IsPath (h.oldDart (D q)) l (h.oldDart m) ∧
        h.start.piValue l = ψ (D q) * (ψ m)⁻¹ ∧
        (h.start.walkValue (fun u => Multiplicative.ofAdd (h.weightAt w u)) l).toAdd =
          rimValue w q.1.1 q.1.2.1 + rimValue w (faceOf v m) q.1.2.1 := by
    intro q
    have := h.exists_rimPath hv hw hflip hglue (hDl q) (hDk q) ((hDf q).symm ▸ (hX q).2)
    rwa [hDe q, hDf q] at this
  choose M hMl hMne hMmate hMe hMb L hLk hLp hLv hLw using hpath
  let bfun : X → X := fun q => ⟨(faceOf v (M q), q.1.2), Pattern.mem_boundaryIncidences.2
    ⟨⟨(hMb q).1, (hX q).1.2.1, show q.1.2.1 ⊆ faceOf v (M q) from
      hMe q ▸ edgeSet_subset_faceOf (hMl q)⟩, hMb q⟩⟩
  have hDb : ∀ q, D (bfun q) = M q := fun q => (huniq (bfun q) _ (hMl q) rfl (hMe q)).symm
  have hbb : Function.Involutive bfun := fun q => by
    refine Subtype.ext (Prod.ext ?_ rfl)
    show faceOf v (M (bfun q)) = q.1.1
    rw [← hMmate, hDb, ← hMmate]
    erw [boundaryMate_boundaryMate]
    exact hDf q
  let afun : X → X := fun q => ⟨(q.1.1, P.partner q.1.1 q.1.2),
    Pattern.mem_boundaryIncidences.2 ⟨(hX q).1.partner, (hX q).2⟩⟩
  have haa : Function.Involutive afun := fun q =>
    Subtype.ext (Prod.ext rfl (hX q).1.partner_partner)
  let a := haa.toPerm afun
  let b := hbb.toPerm bfun
  have hbne : ∀ q, b q ≠ q := fun q e => hMne q ((hDb q).symm.trans (congrArg D e))
  have hane : ∀ q, a q ≠ q := fun q e => (hX q).1.partner_ne (congrArg (·.1.2) e)
  let tet : X → Finset V := fun q => Finset.univ.image (v (dartEquiv n (D q)).1)
  have hfa (q) := h.facePlace_eq_of_boundary hv (hX q).2 (hDf q) (hDf (a q))
  have hta : ∀ q, tet (a q) = tet q := fun q =>
    congrArg (fun p : Fin n × Fin 4 => Finset.univ.image (v p.1)) (hfa q)
  have hpsi : ∀ q, Ψ (tet q) q.1.2.1 = ψ (D q) := fun q => hDe q ▸ hΨ _ (hDl q)
  have hb₀ := exists_boundary_incidence_of_odd hodd
  obtain ⟨φ, hφ⟩ := exists_pointPotential hK hP hc hb₀ Ψ fun F x hi s hs t ht =>
    hside F x.1 (P.partner F x).1 hi.1 hi.2.2 hi.partner.2.2 (P.card_fst hi.2.1)
      (P.card_fst hi.partner.2.1) s hs t ht
  let u : X → h.start.Pi := fun q => φ q.1.2 * (Ψ (tet q) q.1.2.1)⁻¹
  have hua : ∀ q, u (a q) = u q := fun q => by
    have hs : tet q ∈ K.tetsAt q.1.1 :=
      hDf q ▸ (h.mem_tetsAt_faceSet hv (facePlace (D q))).1
    have e := hφ q.1.1 q.1.2 (hX q).1 (tet q) hs
    have : φ (a q).1.2 = φ q.1.2 * ((Ψ (tet q) q.1.2.1)⁻¹ * Ψ (tet q) (a q).1.2.1) :=
      inv_mul_eq_iff_eq_mul.1 e
    simp only [u, hta, this]
    group
  have hseg : ∀ q, h.start.piValue (L (a q)) = (u q)⁻¹ * u (b (a q)) := fun q => by
    rw [hLv, ← hua]
    simp only [u, hpsi]
    rw [show D (b (a q)) = M (a q) from hDb (a q), show (b (a q)).1.2 = (a q).1.2 from rfl]
    group
  obtain ⟨q₀, N, hN, hsum⟩ := exists_walk_sum (a := a) (b := b)
    (f := fun q : X => rimValue w q.1.1 q.1.2.1) haa hane hbb hbne (by
      rw [← hodd, Pattern.countOn_capEdges]
      exact Finset.sum_coe_sort P.boundaryIncidences fun q => rimValue w q.1 q.2.1)
  set π : X → X := ⇑(b * a)
  obtain ⟨l, hk, hp, hv', hw'⟩ := exists_iterate_walk π (fun q => L (a q))
    (fun q => h.oldDart (D q)) u (fun x => Multiplicative.ofAdd (h.weightAt w x))
    (fun q => rimValue w (a q).1.1 (a q).1.2.1 + rimValue w (π q).1.1 (π q).1.2.1)
    (fun q => hLk (a q)) (fun q => by
      rw [show D (π q) = M (a q) from hDb (a q)]
      exact (hLp (a q)).congr_left (h.sameRegion_oldDart (hDl q) (hDl (a q)) (hfa q)))
    hseg (fun q => hLw (a q)) q₀ N
  simp only [← Function.iterate_succ_apply' π] at hw'
  rw [hN] at hp hv'
  have hmark (e) : h.start.mark e ≠ true := by simp [h.mark_start]
  have htriv := huse l (isWalk_iff.2 ⟨hk, Or.inr ⟨_, hp⟩⟩)
    (by rw [List.countP_eq_zero.2 fun e _ => hmark e]; omega)
    (hv'.trans (inv_mul_cancel _))
  cases htriv with
  | null _ hnull =>
    have hw₀ : IsFaceCocycle v w := fun p hp =>
      hw _ ((h.isBoundaryTriangle_faceSet_iff hv p).2 hp)
    have := congrArg (h.faceWeight hw₀).hom hnull
    simp only [faceValue, map_walkValue, FaceCochain.hom_corner, map_one] at this
    rw [hsum, show (h.faceWeight hw₀).corner = fun x => Multiplicative.ofAdd (h.weightAt w x)
      from rfl] at *
    rw [this, toAdd_one] at hw'
    exact zero_ne_one hw'
  | line _ _ hd => exact hmark _ hd
  | tripod _ d _ _ _ _ _ hd => exact hmark _ (hd 0)

end IsStageData

end NormalSurfaces.Knottedness
