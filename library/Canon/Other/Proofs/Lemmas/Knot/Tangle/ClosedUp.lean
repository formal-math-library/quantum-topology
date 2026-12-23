import Canon.Other.Proofs.Lemmas.Knot.Tangle.InnerPart
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ProjectionCode

/-!
# Links that close up tangles

A closed-up tangle is a link in which the tangle with its projection lies inside a disc, one
further component runs round the rim of the disc above the ends of the arcs, in the order of the
boundary points, and everything else lies outside. Its marked code has the code of the tangle as
inner part.
-/

noncomputable section

open Set

namespace Canon

namespace Tangle

variable {n m : ℕ} (T : Tangle n m)

/-- A parameter of the tangle that is not an end of an arc. -/
def IsInside (p : T.Component × ℝ) : Prop :=
  p.2 ∈ T.domain p.1 ∧ ∀ i, p ≠ T.boundaryParam i

/-- The parameter in a closed-up tangle: arcs run through the first half of their circles. -/
def liftParam {κ : Type*} (comp : Option T.Component → κ) (p : T.Component × ℝ) : κ × ℝ :=
  (comp (some p.1), Sum.elim (fun _ => p.2 / 2) (fun _ => p.2) p.1)

/-- The link `L`, with crossings marked by `μ`, closes up `T`: the components of `T` and the rim
are numbered by `comp`, the rim passes over the ends at the positions `rimPos`. -/
structure IsClosedUp (L : Link) (μ : Fin L.numComponents × ℝ → TangleMark (n + m))
    (comp : Option T.Component ≃ Fin L.numComponents) (rimPos : Fin (n + m) → ℝ) : Prop where
  invariant : ∀ p q, SameParam p q → μ p = μ q
  strictMono_rimPos : StrictMono rimPos
  rimPos_mem : ∀ i, rimPos i ∈ Ico (0 : ℝ) 1
  meets_iff : ∀ p q : T.Component × ℝ, p.2 ∈ T.domain p.1 → q.2 ∈ T.domain q.1 →
    (L.shadow (T.liftParam comp p).1 (T.liftParam comp p).2 =
      L.shadow (T.liftParam comp q).1 (T.liftParam comp q).2 ↔ T.Meets p q)
  height_lt_iff : ∀ p q : T.Component × ℝ, p.2 ∈ T.domain p.1 → q.2 ∈ T.domain q.1 → T.Meets p q →
    (L.curve (T.liftParam comp q).1 (T.liftParam comp q).2 2 <
      L.curve (T.liftParam comp p).1 (T.liftParam comp p).2 2 ↔ T.IsOver p q)
  sign_iff : ∀ p q : T.Component × ℝ, p.2 ∈ T.domain p.1 → q.2 ∈ T.domain q.1 →
    T.Meets p q → T.IsOver p q →
    (0 < Link.planeCross (deriv (L.shadow (T.liftParam comp p).1) (T.liftParam comp p).2)
        (deriv (L.shadow (T.liftParam comp q).1) (T.liftParam comp q).2) ↔
      0 < Link.planeCross (deriv (T.shadow p.1) p.2) (deriv (T.shadow q.1) q.2))
  inside_meet : ∀ p : T.Component × ℝ, T.IsInside p → ∀ q,
    L.shadow q.1 q.2 = L.shadow (T.liftParam comp p).1 (T.liftParam comp p).2 →
      ∃ p', T.IsInside p' ∧ SameParam q (T.liftParam comp p')
  seam : ∀ i, L.shadow (comp none) (rimPos i) =
      L.shadow (T.liftParam comp (T.boundaryParam i)).1
        (T.liftParam comp (T.boundaryParam i)).2 ∧
    L.curve (T.liftParam comp (T.boundaryParam i)).1
        (T.liftParam comp (T.boundaryParam i)).2 2 < L.curve (comp none) (rimPos i) 2 ∧
    (0 < Link.planeCross (deriv (L.shadow (comp none)) (rimPos i))
        (deriv (L.shadow (T.liftParam comp (T.boundaryParam i)).1)
          (T.liftParam comp (T.boundaryParam i)).2) ↔ (T.boundaryParam i).2 = 0)
  rim_meet : ∀ t (q : Fin L.numComponents × ℝ), L.shadow q.1 q.2 = L.shadow (comp none) t →
    ¬ SameParam q (comp none, t) →
      ∃ i, SameParam (comp none, rimPos i) (comp none, t)
  mark_inner : ∀ p q : Fin L.numComponents × ℝ, L.shadow p.1 p.2 = L.shadow q.1 q.2 →
    L.curve q.1 q.2 2 < L.curve p.1 p.2 2 →
      (μ q = .inner ↔ ∃ p', T.IsInside p' ∧ SameParam (T.liftParam comp p') q)
  mark_seam : ∀ p q : Fin L.numComponents × ℝ, L.shadow p.1 p.2 = L.shadow q.1 q.2 →
    L.curve q.1 q.2 2 < L.curve p.1 p.2 2 →
      ∀ i, μ q = .seam i ↔ SameParam (T.liftParam comp (T.boundaryParam i)) q

variable {T}

lemma IsInside.eq_of_eq_add {p q : T.Component × ℝ} (hp : T.IsInside p) (hq : T.IsInside q)
    (h₁ : q.1 = p.1) {k : ℤ} (h₂ : p.2 = q.2 + k) : p = q := by
  obtain ⟨c, t⟩ := p
  obtain ⟨d, s⟩ := q
  dsimp only at h₁ h₂
  subst h₁
  refine Prod.ext rfl (T.eq_of_mem_domain hp.1 hq.1 h₂ fun a ha => ?_)
  subst ha
  have h : ∀ t : ℝ, T.IsInside (Sum.inl a, t) → t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    have hb : ∀ b : Fin 2, t ≠ ((b : ℕ) : ℝ) := fun b e =>
      ht.2 (stripBoundaryEquiv n m (T.endpoint (a, b))) (by simp [boundaryParam, e])
    exact ⟨lt_of_le_of_ne ht.1.1 fun e => hb 0 (by simp [← e]),
      lt_of_le_of_ne ht.1.2 fun e => hb 1 (by simp [e])⟩
  obtain ⟨h0, h1⟩ := h t hp
  obtain ⟨g0, g1⟩ := h s hq
  have a₁ := Int.cast_lt.1 (show ((-1 : ℤ) : ℝ) < k by push_cast; linarith)
  have a₂ := Int.cast_lt.1 (show (k : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith)
  omega

lemma isInside_of_isDoublePoint {p : T.Component × ℝ} (h : p.2 ∈ T.domain p.1)
    (hd : T.IsDoublePoint p) : T.IsInside p :=
  ⟨h, fun i e => T.not_isDoublePoint_boundaryParam i (e ▸ hd)⟩

lemma sameParam_liftParam {k : ℕ} {comp : Option T.Component ≃ Fin k} {p q : T.Component × ℝ}
    (hp : p.2 ∈ T.domain p.1) (hq : q.2 ∈ T.domain q.1)
    (h : SameParam (T.liftParam comp p) (T.liftParam comp q)) : p = q := by
  obtain ⟨c, t⟩ := p
  obtain ⟨d, s⟩ := q
  obtain ⟨h₁, j, hj⟩ := h
  obtain rfl : c = d := Option.some_injective _ (comp.injective h₁)
  rcases c with a | a <;> simp only [liftParam, Sum.elim_inl, Sum.elim_inr] at hj
  · simp only [domain, Sum.elim_inl, mem_Icc] at hp hq
    have a₁ := Int.cast_lt.1 (show ((-1 : ℤ) : ℝ) < j by push_cast; linarith)
    have a₂ := Int.cast_lt.1 (show (j : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith)
    obtain rfl : j = 0 := by omega
    simp only [Int.cast_zero, add_zero] at hj
    exact Prod.ext rfl (by linarith)
  · simp only [domain, Sum.elim_inr, mem_Ico] at hp hq
    have a₁ := Int.cast_lt.1 (show ((-1 : ℤ) : ℝ) < j by push_cast; linarith)
    have a₂ := Int.cast_lt.1 (show (j : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith)
    obtain rfl : j = 0 := by omega
    simp only [Int.cast_zero, add_zero] at hj
    exact Prod.ext rfl hj.symm

end Tangle

namespace VirtualTangleDiagram

variable {n m : ℕ} {D : VirtualTangleDiagram (n + m)} {T : Tangle n m} {L : Link}
  {μ : Fin L.numComponents × ℝ → TangleMark (n + m)}
  {comp : Option T.Component ≃ Fin L.numComponents} {rimPos : Fin (n + m) → ℝ}
  {X : MarkedCode (TangleMark (n + m))}

/-- The marked code of a closed-up tangle has the code of the tangle as its inner part. -/
theorem IsProjectionOf.isInnerPart (hD : D.IsProjectionOf T)
    (hL : T.IsClosedUp L μ comp rimPos) (hX : X.IsProjectionOf L μ) : X.IsInnerPart D := by
  classical
  obtain ⟨-, v, hlist, hv, hfree, hsign, hmark⟩ := hX
  obtain ⟨-, strand, hinj, hrange, hcross, hinward, hpos, hfreeD⟩ := hD
  have hdp : ∀ x, (strand x).2 ∈ T.domain (strand x).1 ∧ T.IsDoublePoint (strand x) := fun x =>
    (hrange _).1 ⟨x, rfl⟩
  have hins : ∀ x, T.IsInside (strand x) := fun x =>
    Tangle.isInside_of_isDoublePoint (hdp x).1 (hdp x).2
  have hι : ∀ c, ∃ d, SameParam (v (d, true)) (T.liftParam comp (strand (c, true))) ∧
      SameParam (v (d, false)) (T.liftParam comp (strand (c, false))) := fun c =>
    hlist.exists_of_meet _ _ ((hL.meets_iff _ _ (hins _).1 (hins _).1).2 (hcross c).1)
      ((hL.height_lt_iff _ _ (hins _).1 (hins _).1 (hcross c).1).2 (hcross c).2.1)
  choose ι hιT hιF using hι
  have hιv : ∀ c β, SameParam (v (ι c, β)) (T.liftParam comp (strand (c, β))) := fun c β => by
    cases β
    exacts [hιF c, hιT c]
  choose σ hσT hσF using fun i => hlist.exists_of_meet (comp none, rimPos i)
    (T.liftParam comp (T.boundaryParam i)) (hL.seam i).1 (hL.seam i).2.1
  have hinjv : ∀ x y, SameParam (v x) (v y) → x = y := hlist.eq_of_sameParam
  have hmeet : ∀ z : Fin X.diagram.numCrossings × Bool,
      L.shadow (v (z.1, !z.2)).1 (v (z.1, !z.2)).2 = L.shadow (v z).1 (v z).2 := by
    rintro ⟨c, _ | _⟩
    exacts [hlist.shadow_eq c, (hlist.shadow_eq c).symm]
  -- a visit at an inner parameter is a visit of the tangle
  have hvisit : ∀ z p, T.IsInside p → SameParam (v z) (T.liftParam comp p) →
      T.IsDoublePoint p := by
    intro z p hp hz
    obtain ⟨p', hp', hs⟩ := hL.inside_meet p hp (v (z.1, !z.2))
      ((hmeet z).trans (L.shadow_eq_of_sameParam hz).symm)
    refine ⟨p', hp'.1, fun ⟨h₁, k, h₂⟩ => ?_, ?_⟩
    · obtain rfl := hp.eq_of_eq_add hp' h₁ h₂
      exact absurd (congrArg Prod.snd (hinjv _ _ (hs.trans hz.symm))) (by simp)
    · refine (hL.meets_iff _ _ hp'.1 hp.1).1 ?_
      rw [L.shadow_eq_of_sameParam hs, hmeet z, L.shadow_eq_of_sameParam hz]
  have hσsign : ∀ i, X.diagram.isPositive (σ i) = D.isInward i := fun i => by
    rw [Bool.eq_iff_iff, hsign, hinward, ← L.deriv_shadow_eq_of_sameParam (hσT i),
      ← L.deriv_shadow_eq_of_sameParam (hσF i)]
    exact (hL.seam i).2.2
  have hιsign : ∀ c, X.diagram.isPositive (ι c) = D.isPositive c := fun c => by
    rw [Bool.eq_iff_iff, hsign, (hcross c).2.2, ← L.deriv_shadow_eq_of_sameParam (hιT c),
      ← L.deriv_shadow_eq_of_sameParam (hιF c)]
    exact hL.sign_iff _ _ (hins _).1 (hins _).1 (hcross c).1 (hcross c).2.1
  refine ⟨ι, σ, fun c d h => ?_, fun c => ?_, fun c i => ?_, hιsign, ?_, fun i j hij => ?_, ?_⟩
  · have := hιT d
    rw [← h] at this
    exact congrArg Prod.fst (hinj (Tangle.sameParam_liftParam (hins _).1 (hins _).1
      ((hιT c).symm.trans this)))
  · rw [hmark, hL.mark_inner _ _ (hlist.shadow_eq c) (hlist.height_lt c)]
    constructor
    · rintro ⟨p, hp, hs⟩
      obtain ⟨⟨d, β⟩, rfl⟩ := (hrange p).2 ⟨hp.1, hvisit _ p hp hs.symm⟩
      exact ⟨d, (congrArg Prod.fst (hinjv _ _ (hs.symm.trans (hιv d β).symm))).symm⟩
    · rintro ⟨d, rfl⟩
      exact ⟨_, hins _, (hιF d).symm⟩
  · rw [hmark, hL.mark_seam _ _ (hlist.shadow_eq c) (hlist.height_lt c)]
    refine ⟨fun h => congrArg Prod.fst (hinjv _ _ (h.symm.trans (hσF i).symm)), ?_⟩
    rintro rfl
    exact (hσF i).symm
  · -- the edges inside the disc
    set place := X.innerPlace D ι σ
    let visit : (Fin D.numCrossings × Fin 4) ⊕ Fin (n + m) → Fin X.diagram.numCrossings × Bool :=
      Sum.elim (fun y => (ι y.1, decide ((y.2 : ℕ) % 2 = 1))) fun i => (σ i, false)
    have hvp : ∀ x, SameParam (v (visit x)) (T.liftParam comp (D.placeParam T strand x)) := by
      rintro (y | i)
      exacts [hιv _ _, hσF i]
    have hslot : ∀ x, place x = ((visit x).1, if D.isOutgoing x
        then X.diagram.outSlot (visit x).1 (visit x).2
        else X.diagram.inSlot (visit x).1 (visit x).2) := by
      rintro (⟨c, s⟩ | i)
      · refine Prod.ext rfl ?_
        show s = _
        simp only [visit, Sum.elim_inl, isOutgoing, LinkDiagram.outSlot, LinkDiagram.inSlot,
          hιsign]
        generalize D.isPositive c = q
        fin_cases s <;> cases q <;> simp
      · refine Prod.ext rfl ?_
        show MarkedCode.seamSlot (D.isInward i) = _
        simp only [visit, Sum.elim_inr, isOutgoing, MarkedCode.seamSlot, LinkDiagram.outSlot,
          LinkDiagram.inSlot, hσsign]
        cases hb : D.isInward i <;> simp
    have hdom : ∀ x, (D.placeParam T strand x).2 ∈ T.domain (D.placeParam T strand x).1 := by
      rintro (y | i)
      exacts [(hins _).1, T.boundaryParam_mem_domain i]
    suffices key : ∀ x, D.isOutgoing x = true → X.diagram.edge (place x) = place (D.edge x) by
      intro x
      cases hx : D.isOutgoing x with
      | true => exact key x hx
      | false =>
        have h := key (D.edge x) (by rw [isOutgoing_edge, hx]; rfl)
        rw [D.edge_edge] at h
        rw [← h, X.diagram.edge_edge]
    intro x hx
    have hy : D.isOutgoing (D.edge x) = false := by rw [isOutgoing_edge, hx]; rfl
    simp only [hslot, hx, hy, if_true, Bool.false_eq_true, if_false]
    obtain ⟨hc, δ, k, hδ, hδ1, hk, hk0, hgap⟩ := hpos x hx
    change (D.placeParam T strand (D.edge x)).1 = (D.placeParam T strand x).1 at hc
    change (D.placeParam T strand x).2 + δ = (D.placeParam T strand (D.edge x)).2 + k at hk
    change ∀ a, (D.placeParam T strand x).1 = Sum.inl a → k = 0 at hk0
    change ∀ u ∈ Ioo (D.placeParam T strand x).2 ((D.placeParam T strand x).2 + δ),
      ¬ T.IsDoublePoint ((D.placeParam T strand x).1, u) at hgap
    have hxd := hdom x
    have hyd := hdom (D.edge x)
    have hvx := hvp x
    have hvy := hvp (D.edge x)
    obtain ⟨c, s, hcs⟩ : ∃ c s, D.placeParam T strand x = (c, s) := ⟨_, _, rfl⟩
    obtain ⟨c', t, hct⟩ : ∃ c t, D.placeParam T strand (D.edge x) = (c, t) := ⟨_, _, rfl⟩
    simp only [hcs, hct] at hc hk hk0 hgap hxd hyd hvx hvy
    subst hc
    obtain ⟨hx₁, lx, hlx⟩ := hvx
    obtain ⟨hy₁, ly, hly⟩ := hvy
    refine hv.edge_eq (hy₁.trans hx₁.symm) fun z hz hzne => ?_
    -- the next visit is not before the end of the edge
    by_contra hlt
    rw [not_lt] at hlt
    set g := circleGap (v (visit x)).2 (v z).2
    have hg0 := circleGap_pos (v (visit x)).2 (v z).2
    obtain ⟨l, hl⟩ := exists_add_circleGap (v (visit x)).2 (v z).2
    set ρ : ℝ := (T.liftParam comp (c', s)).2
    set ρ' : ℝ := (T.liftParam comp (c', t)).2
    have hgy : circleGap (v (visit x)).2 (v (visit (D.edge x))).2 = circleGap ρ ρ' := by
      rw [hlx, hly, circleGap_add_int_left, circleGap_add_int_right]
    rw [hgy] at hlt
    have hz' : SameParam (v z) (comp (some c'), ρ + g) :=
      ⟨(hz.trans hx₁ :), l + lx, by
        show ρ + g = (v z).2 + ((l + lx : ℤ) : ℝ)
        simp only [ρ] at hlx ⊢
        push_cast
        linarith⟩
    rcases c' with a | i
    · obtain rfl : k = 0 := hk0 a rfl
      simp only [Int.cast_zero, add_zero] at hk
      simp only [Tangle.domain, Sum.elim_inl, mem_Icc] at hxd hyd
      have hρ : circleGap ρ ρ' = δ / 2 := circleGap_eq (half_pos hδ) (by linarith)
        ⟨0, by simp [ρ, ρ', Tangle.liftParam]; linarith⟩
      rw [hρ] at hlt
      rcases hlt.lt_or_eq with hlt | heq
      · have hg : s + 2 * g ∈ Ioo s (s + δ) := ⟨by linarith, by linarith⟩
        have hin : T.IsInside (Sum.inl a, s + 2 * g) := by
          refine ⟨⟨by linarith, by linarith⟩, fun i e => ?_⟩
          have h2 : (T.boundaryParam i).2 = 0 ∨ (T.boundaryParam i).2 = 1 := by
            simp only [Tangle.boundaryParam]
            generalize (T.endpoint.symm _).2 = b
            fin_cases b <;> simp
          rw [← e] at h2
          rcases h2 with h2 | h2 <;> linarith [hg.1, hg.2]
        refine hgap _ hg (hvisit z _ hin ?_)
        convert hz' using 1
        simp [Tangle.liftParam, ρ]
        ring
      · refine hzne (hinjv _ _ (hz'.trans (SameParam.symm (p := v (visit (D.edge x)))
          (q := (comp (some (Sum.inl a)), ρ + g)) ⟨hy₁, ly, ?_⟩)))
        simp only [ρ, ρ', Tangle.liftParam, Sum.elim_inl] at hly ⊢
        linarith
    · have hρ : circleGap ρ ρ' = δ := circleGap_eq hδ hδ1
        ⟨k, by simp [ρ, ρ', Tangle.liftParam]; linarith⟩
      rw [hρ] at hlt
      rcases hlt.lt_or_eq with hlt | heq
      · have hg : s + g ∈ Ioo s (s + δ) := ⟨by linarith, by linarith⟩
        have hin : T.IsInside (Sum.inr i, Int.fract (s + g)) :=
          ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
            fun j e => by simp [Tangle.boundaryParam] at e⟩
        refine hgap _ hg ?_
        have h := hvisit z _ hin (hz'.trans ?_)
        · rwa [← T.isDoublePoint_add_int i (Int.fract (s + g)) ⌊s + g⌋,
            Int.fract_add_floor] at h
        · refine ⟨rfl, -⌊s + g⌋, ?_⟩
          simp only [ρ, Tangle.liftParam, Sum.elim_inr, Int.fract]
          push_cast
          ring
      · refine hzne (hinjv _ _ (hz'.trans (SameParam.symm (p := v (visit (D.edge x)))
          (q := (comp (some (Sum.inr i)), ρ + g)) ⟨hy₁, ly + k, ?_⟩)))
        simp only [ρ, ρ', Tangle.liftParam, Sum.elim_inr] at hly ⊢
        push_cast
        linarith
  · -- the edges round the rim
    have hji : ((i : ℕ) + (n + m - 1)) % (n + m) = j := by
      simpa [UnorientedVirtualTangleDiagram.turn] using congrArg (Sum.elim (fun _ => 0) Fin.val) hij
    have hθ := hL.rimPos_mem
    have hedge : X.diagram.edge (σ j, X.diagram.outSlot (σ j) true) =
        (σ i, X.diagram.inSlot (σ i) true) := by
      obtain ⟨hj₁, lj, hlj⟩ := hσT j
      obtain ⟨hi₁, li, hli⟩ := hσT i
      refine hv.edge_eq (hi₁.trans hj₁.symm) fun z hz hzne => ?_
      obtain ⟨l, hl⟩ : ∃ l, SameParam (comp none, rimPos l) (v z) := by
        have hz₁ : (v z).1 = comp none := hz.trans hj₁
        obtain ⟨l, hl⟩ := hL.rim_meet (v z).2 (v (z.1, !z.2))
          (by rw [← hz₁]; exact hmeet z)
          fun h => absurd (congrArg Prod.snd (hinjv _ z (by rwa [← hz₁] at h))) (by simp)
        exact ⟨l, by rwa [← hz₁] at hl ⊢⟩
      obtain rfl : z = (σ l, true) := hinjv _ _ (hl.symm.trans (hσT l).symm)
      obtain ⟨-, ll, hll⟩ := hσT l
      have hil : l ≠ i := fun e => hzne (by rw [e])
      simp only at hlj hli hll
      rw [show circleGap (v (σ j, true)).2 (v (σ i, true)).2 = circleGap (rimPos j) (rimPos i) by
          rw [hlj, hli, circleGap_add_int_left, circleGap_add_int_right],
        show circleGap (v (σ j, true)).2 (v (σ l, true)).2 = circleGap (rimPos j) (rimPos l) by
          rw [hlj, hll, circleGap_add_int_left, circleGap_add_int_right]]
      have gap : ∀ a c, circleGap (rimPos a) (rimPos c) =
          rimPos c - rimPos a + if a < c then 0 else 1 := fun a c => by
        rcases lt_or_ge a c with h | h
        · rw [if_pos h, add_zero]
          exact circleGap_eq (sub_pos.2 (hL.strictMono_rimPos h))
            (by linarith [(hθ a).1, (hθ c).2]) ⟨0, by simp⟩
        · rw [if_neg h.not_gt]
          exact circleGap_eq (by linarith [(hθ a).2, (hθ c).1])
            (by linarith [hL.strictMono_rimPos.monotone h]) ⟨1, by push_cast; ring⟩
      have hfacts : ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = n + m) ∨ (j : ℕ) + 1 = i := by
        rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
        · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by have := i.pos; omega)] at hji
          exact Or.inl ⟨h, by have := i.pos; omega⟩
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hji
          exact Or.inr (by omega)
      have hlb := l.isLt
      have hlt' : ∀ a c : Fin (n + m), (a : ℕ) < c → rimPos a < rimPos c := fun a c h =>
        hL.strictMono_rimPos h
      rw [gap, gap]
      have hil' : (l : ℕ) ≠ i := fun e => hil (Fin.ext e)
      rcases hfacts with ⟨h₁, h₂⟩ | h₁
      · rw [if_neg (show ¬ j < i by rw [Fin.lt_def]; omega)]
        have := hlt' i l (by omega)
        rw [if_neg (show ¬ j < l by rw [Fin.lt_def]; omega)]
        linarith
      · rw [if_pos (show j < i by rw [Fin.lt_def]; omega)]
        rcases lt_or_ge (j : ℕ) l with h | h
        · rw [if_pos (show j < l from h)]
          linarith [hlt' i l (by omega)]
        · rw [if_neg (show ¬ j < l by rw [Fin.lt_def]; omega)]
          linarith [(hθ i).2, (hθ l).1]
    have hslot : ∀ k, X.diagram.inSlot (σ k) true = MarkedCode.seamSlot (D.isInward k) + 1 ∧
        X.diagram.outSlot (σ k) true = MarkedCode.seamSlot (D.isInward k) + 3 := fun k => by
      unfold LinkDiagram.inSlot LinkDiagram.outSlot MarkedCode.seamSlot
      rw [hσsign]
      cases D.isInward k <;> decide
    rw [← (hslot j).2, ← (hslot i).1, ← hedge, X.diagram.edge_edge]
  · -- the circles without crossings
    rw [hfree, hfreeD]
    have harc : ∀ a, ¬ ∀ x, (v x).1 ≠ comp (some (.inl a)) := fun a h => by
      refine h (σ (stripBoundaryEquiv n m (T.endpoint (a, 0))), false) ((hσF _).1.trans ?_)
      simp [Tangle.liftParam, Tangle.boundaryParam]
    have hcirc : ∀ i, (∀ x, (v x).1 ≠ comp (some (.inr i))) ↔
        ∀ x, (strand x).1 ≠ Sum.inr i := fun i => by
      refine ⟨fun h x e => h (ι x.1, x.2) ((hιv x.1 x.2).1.trans ?_), fun h z e => ?_⟩
      · simp [Tangle.liftParam, e]
      · have hin : T.IsInside (Sum.inr i, Int.fract (v z).2) :=
          ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, fun j e => by simp [Tangle.boundaryParam] at e⟩
        obtain ⟨x, hx⟩ := (hrange (Sum.inr i, Int.fract (v z).2)).2 ⟨hin.1, hvisit z _ hin
          ⟨e, -⌊(v z).2⌋, by
            simp only [Tangle.liftParam, Sum.elim_inr, Int.fract]
            push_cast
            ring⟩⟩
        exact h x (by rw [hx])
    have hrim : (∀ x, (v x).1 ≠ comp none) ↔ n + m = 0 := by
      refine ⟨fun h => by_contra fun hne => h (σ ⟨0, Nat.pos_of_ne_zero hne⟩, true) (hσT _).1,
        fun h z e => ?_⟩
      obtain ⟨l, -⟩ := hL.rim_meet (v z).2 (v (z.1, !z.2)) (by rw [← e]; exact hmeet z)
        fun h' => absurd (congrArg Prod.snd (hinjv _ z (by rwa [← e] at h'))) (by simp)
      exact absurd l.isLt (by omega)
    let comp' : T.Component ⊕ PUnit.{1} ≃ Fin L.numComponents :=
      (Equiv.optionEquivSumPUnit T.Component).symm.trans comp
    rw [← Nat.card_congr (Equiv.subtypeEquiv comp' fun s => Iff.rfl :
        {s : T.Component ⊕ PUnit.{1} // ∀ x, (v x).1 ≠ comp' s} ≃ _),
      Nat.card_congr Equiv.subtypeSum, Nat.card_sum, Nat.card_congr Equiv.subtypeSum,
      Nat.card_sum]
    change _ = Nat.card {a // ∀ x, (v x).1 ≠ comp (some (.inl a))} +
        Nat.card {i // ∀ x, (v x).1 ≠ comp (some (.inr i))} +
      Nat.card {_u : PUnit.{1} // ∀ x, (v x).1 ≠ comp none}
    rw [Nat.card_congr (Equiv.subtypeEquivRight hcirc)]
    have h0 : Nat.card {a // ∀ x, (v x).1 ≠ comp (some (.inl a))} = 0 :=
      Nat.card_eq_zero.2 (Or.inl ⟨fun a => harc a.1 a.2⟩)
    rw [h0, Nat.zero_add]
    congr 1
    split_ifs with h
    · exact (Nat.card_eq_one_iff_exists.2 ⟨⟨(), hrim.2 h⟩, fun _ => rfl⟩).symm
    · exact (Nat.card_eq_zero.2 (Or.inl ⟨fun a => h (hrim.1 a.2)⟩)).symm

end VirtualTangleDiagram

end Canon
