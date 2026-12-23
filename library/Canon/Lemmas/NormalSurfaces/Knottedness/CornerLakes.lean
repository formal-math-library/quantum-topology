/-
Three lakes at a corner are not all crossed by one curve of a least surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BandSplit
import Canon.Lemmas.NormalSurfaces.Knottedness.NearBand
import Canon.Lemmas.NormalSurfaces.Knottedness.VertexDisc

/-!
# Three lakes at a corner

Suppose that one curve of a least surface crosses the three lakes at a tail. Among such curves the
innermost faces the disc that cuts off the corner in each of the three lakes, and three bands
between them give a surface of no more cost. Either one of the bands joins a component to itself,
so that the cost is less than before, or three components are left, and the one of non-zero class
ranks lower.

## Main results

* `PatternedComplex.Pattern.exists_facing_triple`: the innermost curve.
* `PatternedComplex.Pattern.IsCornerUnion.false_of_meets`: no curve meets all three lakes.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex}

/-- Three different points of a region keep their order when turned round. -/
theorem between_rotate {count : Fin C.size → ℕ} {x y z : Point count}
    (hy : C.SameRegion x.1 y.1) (hxy : x ≠ y) (hzy : z ≠ y)
    (h : Between x.place y.place z.place) : Between z.place x.place y.place := by
  have hz : C.SameRegion x.1 z.1 := h.sameRegion
  have hx : C.SameRegion x.1 x.1 := Perm.SameCycle.refl _ _
  have inj : ∀ {v w : Point count}, C.SameRegion x.1 v.1 → C.SameRegion x.1 w.1 → v ≠ w →
      rimPos x.1 v ≠ rimPos x.1 w := fun hv hw hne e =>
    hne (Pattern.place_injective
      ((rimPlace_rimPos hv).symm.trans ((congrArg _ e).trans (rimPlace_rimPos hw))))
  have := inj hx hy hxy
  have := inj hz hy hzy
  rw [between_place_iff hx hy hz] at h
  rw [between_place_iff hz hx hy]
  omega

namespace Pattern

open Classical in
/-- **The innermost curve**: of the curves of a set that meet the regions of three points of one
curve outside it, one faces all three. -/
theorem exists_facing_triple {U : C.Pattern} (hC : C.IsSpherical) {a : Fin 3 → Point U.count}
    {K : Point U.count → Prop} (hk : ∀ k, C.kind (a k).1 = .lake)
    (hcurve : ∀ k l, U.SameCurve (a k) (a l)) (hKa : ∀ k, ¬ K (a k))
    (hKc : ∀ x y, U.SameCurve x y → (K x ↔ K y))
    (honce : ∀ x y, K x → C.kind x.1 = .lake → C.SameRegion x.1 y.1 → x ≠ y →
      U.SameCurve x y → U.arc x = y)
    (hin : ∀ k q x, K q → C.SameRegion (a k).1 q.1 → Between (a k).place q.place x.place → K x)
    {q : Point U.count} (hq : K q)
    (hmeet : ∀ k, ∃ x, U.SameCurve q x ∧ C.SameRegion (a k).1 x.1) :
    ∃ i : Fin 3 → Point U.count, (∀ k, K (i k)) ∧ (∀ k l, U.SameCurve (i k) (i l)) ∧
      (∀ k, Facing U.arc (a k) (i k)) ∧
      ∀ k x, U.SameCurve (i k) x → ¬ Between (a k).place (i k).place x.place := by
  let size : Fin 3 → Point U.count → ℕ := fun k y =>
    (Finset.univ.filter fun x : Point U.count => Between (a k).place y.place x.place).card
  have hlt : ∀ k y x, C.SameRegion (a k).1 y.1 → Between (a k).place y.place x.place →
      size k x < size k y := fun k y x hy hx => by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).2 ⟨x, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact (between_trans hy hx).1 hz
    · simpa using hx
    · simpa using not_between_right (p := a k) (q := x) hx.sameRegion
  let Q : Finset (Point U.count) := Finset.univ.filter fun y => K y ∧
    C.SameRegion (a 0).1 y.1 ∧ ∀ k, ∃ x, U.SameCurve y x ∧ C.SameRegion (a k).1 x.1
  obtain ⟨x₀, hx₀, hx₀'⟩ := hmeet 0
  have hx₀Q : x₀ ∈ Q := Finset.mem_filter.2 ⟨Finset.mem_univ _, (hKc q x₀ hx₀).1 hq, hx₀',
    fun k => (hmeet k).imp fun x hx => ⟨hx₀.symm.trans hx.1, hx.2⟩⟩
  obtain ⟨i₀, hi₀, hmin⟩ := Q.exists_min_image (size 0) ⟨x₀, hx₀Q⟩
  obtain ⟨hK₀, hr₀, hall⟩ := (Finset.mem_filter.1 hi₀).2
  let S : Fin 3 → Finset (Point U.count) := fun k => Finset.univ.filter fun x =>
    U.SameCurve i₀ x ∧ C.SameRegion (a k).1 x.1
  have hS : ∀ k, (S k).Nonempty := fun k =>
    (hall k).imp fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
  choose i hi himin using fun k => (S k).exists_min_image (size k) (hS k)
  have hic : ∀ k, U.SameCurve i₀ (i k) ∧ C.SameRegion (a k).1 (i k).1 := fun k =>
    (Finset.mem_filter.1 (hi k)).2
  have hK : ∀ k, K (i k) := fun k => (hKc _ _ (hic k).1).1 hK₀
  have hno : ∀ k x, U.SameCurve (i k) x → ¬ Between (a k).place (i k).place x.place :=
    fun k x hx hb => absurd (himin k x (Finset.mem_filter.2
      ⟨Finset.mem_univ _, (hic k).1.trans hx, hb.sameRegion⟩))
      (not_le.2 (hlt k _ x (hic k).2 hb))
  refine ⟨i, hK, fun k l => (hic k).1.symm.trans (hic l).1, fun k => ?_, hno⟩
  -- a curve parting the point from the innermost one would be further in
  have hclosed : ∀ r, Between (a k).place (i k).place r.place →
      Between (a k).place (i k).place (U.arc r).place := by
    intro r hr
    by_contra har
    have hrK : K r := hin k _ r (hK k) (hic k).2 hr
    let T := U.SameCurve r
    have hTa : ∀ x, T (U.arc x) ↔ T x := fun x =>
      ⟨fun e => e.trans (U.sameCurve_arc x).symm, fun e => e.trans (U.sameCurve_arc x)⟩
    have hTf : ∀ x, T (U.flipPoint x) ↔ T x := fun x =>
      ⟨fun e => e.trans (U.sameCurve_flipPoint x).symm,
        fun e => e.trans (U.sameCurve_flipPoint x)⟩
    obtain ⟨ℓ, hℓ⟩ := exists_isSideLabel hC hTa hTf
    have hTA : ∀ l, ¬ T (a l) := fun l e => hKa l ((hKc _ _ e).1 hrK)
    have hTI : ∀ l, ¬ T (i l) := fun l e =>
      hno k r ((hic k).1.symm.trans ((hic l).1.trans e.symm)) hr
    have hsome : ∀ l, ∃ x, T x ∧ Between (a l).place (i l).place x.place := fun l => by
      by_contra hnone
      push Not at hnone
      have e := hℓ.eq_of_no_between (hic l).2 (fun e => hKa l (e ▸ hK l)) hnone
      rw [if_neg (hTI l), add_zero, hℓ.eq_of_sameCurve hTa hTf (hTA k) (hcurve k l),
        hℓ.eq_of_sameCurve hTa hTf (hTI k) ((hic k).1.symm.trans (hic l).1)] at e
      obtain ⟨x, hxr, hx, hxb⟩ :=
        hℓ.exists_other_between (hic k).2 (hTI k) (SameCurve.refl r) e hr
      have hlake : C.kind r.1 = .lake := (C.kind_eq_of_sameRegion hr.sameRegion).trans (hk k)
      exact har (honce r x hrK hlake (hr.sameRegion.symm.trans hxb.sameRegion) hxr.symm hx ▸ hxb)
    obtain ⟨x, hx, hxb⟩ := hsome 0
    have hxQ : x ∈ Q := Finset.mem_filter.2 ⟨Finset.mem_univ _, (hKc r x hx).1 hrK,
      hxb.sameRegion, fun l => (hsome l).imp fun y hy => ⟨hx.symm.trans hy.1, hy.2.sameRegion⟩⟩
    have h₁ := hmin x hxQ
    have h₂ := hlt 0 _ x (hic 0).2 hxb
    have h₃ := himin 0 i₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, SameCurve.refl _, hr₀⟩)
    omega
  have hne : a k ≠ i k := fun e => hKa k (e ▸ hK k)
  have harc : U.arc (a k) ≠ i k := fun e =>
    hKa k ((hKc _ _ (U.sameCurve_arc (a k))).2 (e ▸ hK k))
  refine ⟨(hic k).2, hne, harc, fun r r₁ r₂ r₃ r₄ => ?_, ?_⟩
  · by_cases hr : C.SameRegion (a k).1 r.1
    · refine between_pair_comm (hic k).2 hr (hr.trans (U.sameRegion_arc r)) r₁ r₃
        (fun e => r₂ (by rw [← e, U.arc_arc])) (fun e => r₄ (by rw [← e, U.arc_arc])) hne
        (U.arc_ne r).symm ⟨hclosed r, fun h => ?_⟩
      simpa [U.arc_arc] using hclosed (U.arc r) h
    · exact iff_of_false (fun h => hr h.sameRegion.symm)
        fun h => hr ((hic k).2.trans h.sameRegion.symm)
  · refine iff_of_false (fun hb => ?_) (hno k _ (U.sameCurve_arc (i k)))
    exact hKa k ((hKc _ _ (U.sameCurve_arc (a k))).2 (hin k _ _ (hK k) (hic k).2 hb))

/-- The points faced on one curve are crossed alike. -/
theorem sign_eq_of_facing_triple {U : C.Pattern} (hC : C.IsSpherical)
    {σ : Point U.count → Bool} (hσ : U.IsCoorientation σ) {a i : Fin 3 → Point U.count}
    (hcurve : ∀ k l, U.SameCurve (a k) (a l)) (hi : ∀ k l, U.SameCurve (i k) (i l))
    (hne : ∀ k, ¬ U.SameCurve (i 0) (a k)) (hreg : ∀ k, C.SameRegion (a k).1 (i k).1)
    (hno : ∀ k x, U.SameCurve (i k) x → ¬ Between (a k).place (i k).place x.place)
    (k : Fin 3) : σ (i k) = σ (i 0) := by
  classical
  let S := U.SameCurve (i 0)
  have hSa : ∀ x, S (U.arc x) ↔ S x := fun x =>
    ⟨fun e => e.trans (U.sameCurve_arc x).symm, fun e => e.trans (U.sameCurve_arc x)⟩
  have hSf : ∀ x, S (U.flipPoint x) ↔ S x := fun x =>
    ⟨fun e => e.trans (U.sameCurve_flipPoint x).symm, fun e => e.trans (U.sameCurve_flipPoint x)⟩
  obtain ⟨ℓ, hℓ⟩ := exists_isSideLabel hC hSa hSf
  have step : ∀ l, ℓ (i l).place = ℓ (a 0).place + 1 := fun l => by
    rw [hℓ.eq_of_no_between (hreg l) (fun e => hne l (e ▸ hi 0 l))
      fun x hx hb => hno l x ((hi l 0).trans hx) hb, if_pos (show S (i l) from hi 0 l),
      hℓ.eq_of_sameCurve hSa hSf (hne 0) (hcurve 0 l)]
  have e := hℓ.add_sign_eq hSa hSf hσ (SameCurve.refl (i 0)) (hi 0 k)
  rw [step, step, add_right_inj] at e
  revert e
  cases σ (i k) <;> cases σ (i 0) <;> decide

/-- A surface beside the disc at a corner of three lakes, with the points `a` of the disc at the
tail and the points `K` of the surface. -/
structure IsCornerUnion (P U : C.Pattern) (a : Fin 3 → Point U.count) (K : Point U.count → Prop)
    (σ : Bool → Point U.count → Bool) : Prop where
  /-- The points are first on their darts. -/
  first : ∀ k, (a k).2.1 = 0
  /-- The darts are those at one tail. -/
  rot : ∀ k, (a (k + 1)).1 = C.rot (a k).1
  /-- Their regions are lakes. -/
  lake : ∀ k, C.kind (a k).1 = .lake
  /-- Their regions differ. -/
  region : ∀ k l, C.SameRegion (a k).1 (a l).1 → k = l
  /-- The short arcs pass the corner. -/
  arc : ∀ k, U.arc (a (k + 1)) = U.flipPoint (a k)
  /-- The points at the corner are of the disc. -/
  notMem : ∀ k, ¬ K (a k)
  /-- The disc has one curve. -/
  curve : ∀ k x, ¬ K x → U.SameCurve (a k) x
  /-- The surface is a union of components. -/
  closed : ∀ x y, U.Joined x y → (K x ↔ K y)
  /-- The surface is connected. -/
  connected : ∀ x y, K x → K y → U.Joined x y
  /-- Between the corner and the surface there is only the surface. -/
  between : ∀ k q x, K q → C.SameRegion (a k).1 q.1 → Between (a k).place q.place x.place → K x
  /-- A curve of the surface has one arc in a lake. -/
  once : ∀ x y, K x → C.kind x.1 = .lake → C.SameRegion x.1 y.1 → x ≠ y → U.SameCurve x y →
    U.arc x = y
  /-- The signs are coorientations. -/
  coorientation : ∀ c, U.IsCoorientation (σ c)
  /-- The class is not zero. -/
  notNull : ∀ c, ¬ C.IsNull (U.signedCount (σ c))
  /-- The sign of the disc at the tail. -/
  sign_corner : ∀ c k, σ c (a k) = c
  /-- The surface keeps its sign. -/
  sign_mem : ∀ c x, K x → σ c x = σ false x
  /-- The cost is that of the surface and the marks at the tail. -/
  cost : U.cost = P.cost + ∑ k, (if C.mark (a k).1 then 1 else 0 : ℤ)
  /-- Not exactly one edge at the tail is marked. -/
  marks : ∑ k, (if C.mark (a k).1 then 1 else 0 : ℤ) ≠ 1
  /-- Six points more at most. -/
  total : ∑ e, U.count e ≤ ∑ e, P.count e + 6
  /-- No more points in glued regions. -/
  glued : ∀ e, C.kind e = .glued → U.count e = P.count e

variable {P : C.Pattern}

open Classical in
/-- **Three components at a corner rank lower than a least surface**: one of them has non-zero
class. -/
theorem IsLeastSurface.false_of_three_components (h : P.IsLeastSurface) (hG : C.IsGoodStage)
    {U : C.Pattern} {σ : Point U.count → Bool} (hσ : U.IsCoorientation σ)
    (hn : ¬ C.IsNull (U.signedCount σ)) {a : Fin 3 → Point U.count}
    (hk : ∀ k, C.kind (a k).1 = .lake)
    (hcost : U.cost ≤ P.cost + ∑ k, (if C.mark (a k).1 then 1 else 0 : ℤ))
    (hmarks : ∑ k, (if C.mark (a k).1 then 1 else 0 : ℤ) ≠ 1)
    (htotal : ∑ e, U.count e ≤ ∑ e, P.count e + 6)
    (hglued : ∀ e, C.kind e = .glued → U.count e = P.count e)
    (hcover : ∀ x, ∃ k, U.Joined (a k) x) (hdis : ∀ k l, U.Joined (a k) (a l) → k = l)
    (hfour : ∀ k, 4 ≤ (Finset.univ.filter (U.Joined (a k))).card) : False := by
  have hK : ∀ k, U.IsPartition (U.Joined (a k)) := fun k => isPartition_joined (a k)
  have hnull : ∃ k, ¬ C.IsNull ((part (hK k)).signedCount (σ ∘ oldPoint (U.Joined (a k)))) := by
    by_contra hno
    push Not at hno
    refine hn ?_
    have e : U.signedCount σ = (part (hK 0)).signedCount (σ ∘ oldPoint (U.Joined (a 0))) +
        ((part (hK 1)).signedCount (σ ∘ oldPoint (U.Joined (a 1))) +
          (part (hK 2)).signedCount (σ ∘ oldPoint (U.Joined (a 2)))) := by
      funext e
      simp only [Pi.add_apply, signedCount_part, Finset.sum_filter,
        ← Finset.sum_add_distrib]
      show ∑ i, sideSign (σ ⟨e, i⟩) = _
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨k, hkx⟩ := hcover ⟨e, i⟩
      have hl : ∀ l, l ≠ k → ¬ U.Joined (a l) ⟨e, i⟩ := fun l hlk hlx =>
        hlk (hdis l k (Setoid.trans' _ hlx (Setoid.symm' _ hkx)))
      rcases fin3_cases k with rfl | rfl | rfl
      · rw [if_pos hkx, if_neg (hl 1 (by decide)), if_neg (hl 2 (by decide))]
        simp
      · rw [if_neg (hl 0 (by decide)), if_pos hkx, if_neg (hl 2 (by decide))]
        simp
      · rw [if_neg (hl 0 (by decide)), if_neg (hl 1 (by decide)), if_pos hkx]
        simp
    rw [e]
    exact (hno 0).add ((hno 1).add (hno 2))
  obtain ⟨k, hkn⟩ := hnull
  let b : Fin 3 → ℤ := fun j => if C.mark (a j).1 then 1 else 0
  obtain ⟨l, n, hlk, hnk, hln, hb⟩ : ∃ l n : Fin 3,
      l ≠ k ∧ n ≠ k ∧ l ≠ n ∧ ∑ j, b j = b k + b l + b n := by
    rcases fin3_cases k with rfl | rfl | rfl
    · exact ⟨1, 2, by decide, by decide, by decide, Fin.sum_univ_three b⟩
    · exact ⟨0, 2, by decide, by decide, by decide, by rw [Fin.sum_univ_three]; ring⟩
    · exact ⟨0, 1, by decide, by decide, by decide, by rw [Fin.sum_univ_three]; ring⟩
  have hl' : ¬ U.Joined (a k) (a l) := fun e => hlk (hdis k l e).symm
  have hn' : ¬ U.Joined (a k) (a n) := fun e => hnk (hdis k n e).symm
  obtain ⟨u, hu⟩ := exists_oldPoint (fun x => ¬ U.Joined (a k) x) hl'
  obtain ⟨v, hv⟩ := exists_oldPoint (fun x => ¬ U.Joined (a k) x) hn'
  have hu₁ : u.1 = (a l).1 := congrArg Sigma.fst hu
  have hv₁ : v.1 = (a n).1 := congrArg Sigma.fst hv
  have hrest := hG.two_mul_le_cost (part (hK k).compl) (x := u) (y := v) (hu₁ ▸ hk l)
    (hv₁ ▸ hk n) fun e => hln (hdis l n (by simpa only [hu, hv] using joined_oldPoint _ e))
  rw [hu₁, hv₁] at hrest
  have hadd := cost_eq_add (hK k)
  have hb₁ : ∀ j, 0 ≤ b j ∧ b j ≤ 1 := fun j => by
    simp only [b]
    split_ifs <;> omega
  have := hb₁ k
  have := hb₁ l
  have := hb₁ n
  change U.cost ≤ P.cost + ∑ j, b j at hcost
  change ∑ j, b j ≠ 1 at hmarks
  change 2 * b l + 2 * b n ≤ _ at hrest
  rw [hb] at hcost hmarks
  have hc : (part (hK k)).cost ≤ P.cost := by omega
  refine h.false_of_rank_lt (hσ.part (hK k)) hkn (rank_lt_of_weights_lt hc ?_)
  have hsub : ∀ e, C.kind e = .glued → (part (hK k)).count e ≤ P.count e := fun e he => by
    have := count_eq_add (keep := U.Joined (a k)) e
    have := hglued e he
    show partCount (U.Joined (a k)) e ≤ _
    omega
  have hall : ∑ e, (part (hK k)).count e < ∑ e, P.count e := by
    have e₁ : ∑ e, U.count e = ∑ e, (part (hK k)).count e + ∑ e, (part (hK k).compl).count e := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => count_eq_add e
    have e₂ := card_kept (hK k).compl
    have hsplit : Finset.univ.filter (U.Joined (a l)) ∪ Finset.univ.filter (U.Joined (a n)) ⊆
        Finset.univ.filter (fun x => ¬ U.Joined (a k) x) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with hx | hx <;> intro hkx
      · exact hl' (Setoid.trans' _ hkx (Setoid.symm' _ hx))
      · exact hn' (Setoid.trans' _ hkx (Setoid.symm' _ hx))
    have hdisj : Disjoint (Finset.univ.filter (U.Joined (a l)))
        (Finset.univ.filter (U.Joined (a n))) :=
      Finset.disjoint_filter.2 fun x _ hx hx' =>
        hln (hdis l n (Setoid.trans' _ hx (Setoid.symm' _ hx')))
    have := Finset.card_le_card hsplit
    rw [Finset.card_union_of_disjoint hdisj] at this
    have := hfour l
    have := hfour n
    omega
  refine Prod.Lex.toLex_lt_toLex.2 ?_
  rcases (Finset.sum_le_sum fun e he => hsub e (Finset.mem_filter.1 he).2.1 :
      ∑ e with C.IsBridge e, (part (hK k)).count e ≤ _).lt_or_eq with h₁ | h₁
  · exact Or.inl h₁
  refine Or.inr ⟨h₁, Prod.Lex.toLex_lt_toLex.2 ?_⟩
  rcases (Finset.sum_le_sum fun e he => hsub e (Finset.mem_filter.1 he).2 :
      ∑ e with C.kind e = .glued, (part (hK k)).count e ≤ _).lt_or_eq with h₂ | h₂
  · exact Or.inl h₂
  exact Or.inr ⟨h₂, hall⟩

/-- **The third band is along one curve**: else the curve at the disc would part the corner from
itself. -/
theorem IsCornerUnion.sameCurve_third_band {U : C.Pattern} {a : Fin 3 → Point U.count}
    {K : Point U.count → Prop} {σ : Bool → Point U.count → Bool} (hU : P.IsCornerUnion U a K σ)
    (hC : C.IsSpherical) {i : Fin 3 → Point U.count}
    (hreg : ∀ k, C.SameRegion (a k).1 (i k).1) (hiK : ∀ k, K (i k))
    (hi : ∀ k l, U.SameCurve (i k) (i l))
    (hno : ∀ k x, U.SameCurve (i k) x → ¬ Between (a k).place (i k).place x.place)
    (hb₀ : U.IsBandable (a 0) (i 0)) (hb₁ : (band hb₀).IsBandable (a 1) (i 1))
    (hn : ¬ (band hb₁).SameCurve (a 2) (a 0))
    (hor : (band hb₁).SameCurve (a 2) (i 2) ∨ (band hb₁).SameCurve (i 2) (a 0)) :
    (band hb₁).SameCurve (a 2) (i 2) := by
  classical
  by_contra hne₂
  have hi₂ := hor.resolve_left hne₂
  set U₂ := band hb₁
  have hk : ∀ k, C.kind (a k).1 ≠ .glued := fun k => by
    rw [hU.lake k]
    decide
  have hKc : ∀ x y, U.SameCurve x y → (K x ↔ K y) := fun x y e =>
    hU.closed x y e.joined
  let S := U₂.SameCurve (a 2)
  have hSa : ∀ x, S (U₂.arc x) ↔ S x := fun x =>
    ⟨fun e => e.trans (U₂.sameCurve_arc x).symm, fun e => e.trans (U₂.sameCurve_arc x)⟩
  have hSf : ∀ x, S (U₂.flipPoint x) ↔ S x := fun x =>
    ⟨fun e => e.trans (U₂.sameCurve_flipPoint x).symm,
      fun e => e.trans (U₂.sameCurve_flipPoint x)⟩
  obtain ⟨ℓ, hℓ⟩ := exists_isSideLabel hC hSa hSf
  -- the curve runs through the old ones only
  let G : Point U.count → Prop := fun x => U.SameCurve (a 0) x ∨ U.SameCurve (i 0) x
  have hG' : ∀ {x y}, U.SameCurve x y → G x = G y := fun e => propext
    ⟨fun o => o.imp (fun o => o.trans e) fun o => o.trans e,
      fun o => o.imp (fun o => o.trans e.symm) fun o => o.trans e.symm⟩
  have hGa : ∀ k, G (a k) := fun k => Or.inl (hU.curve 0 _ (hU.notMem k))
  have hGi : ∀ k, G (i k) := fun k => Or.inr (hi 0 k)
  have hG₁ := step_of_band hb₀ (hk 0) (r := Setoid.ker G) (fun x => hG' (U.sameCurve_arc x))
    (propext (iff_of_true (hGa 0) (hGi 0)))
  have hG₂ := step_of_band hb₁ (hk 1) (r := Setoid.ker G) hG₁
    (propext (iff_of_true (hGa 1) (hGi 1)))
  have hSG : ∀ x, S x → G x := fun x hx => by
    have e := circleSetoid_le (r := Setoid.ker G) hG₂
      (fun y => hG' (U.sameCurve_flipPoint y)) hx
    exact Eq.mp (show G (a 2) = G x from e) (hGa 2)
  have e₂ := hℓ.eq_of_no_between (hreg 2) (fun e => hU.notMem 2 (e ▸ hiK 2)) fun x hx hb => by
    have hxK := hU.between 2 _ x (hiK 2) (hreg 2) hb
    rcases hSG x hx with e | e
    · exact hU.notMem 0 ((hKc _ _ e).2 hxK)
    · exact hno 2 x ((hi 2 0).trans e) hb
  rw [if_neg hne₂, add_zero, ← hℓ.eq_of_sameCurve hSa hSf hne₂ hi₂] at e₂
  have hgap : ∀ k, U₂.gapBefore (a k) = ⟨(a k).1, 0⟩ := fun k =>
    Place.ext_val rfl (hU.first k)
  have hturn : ∀ e, ℓ ⟨C.rot e, 0⟩ = ℓ ⟨e, 0⟩ := fun e => by
    rw [← hℓ.flip_tail e, ← hℓ.corner (C.flip e), next_flip]
  rw [hℓ.cross (a 2) (SameCurve.refl _), hℓ.pass (a 0) hn, hgap, hgap,
    show (a 2).1 = C.rot (C.rot (a 0).1) from (hU.rot 1).trans (congrArg C.rot (hU.rot 0)),
    hturn, hturn] at e₂
  exact one_ne_zero (add_eq_left.1 e₂.symm)

omit P in
/-- A relation of three corners that joins no two of them is equality. -/
theorem eq_of_corners {r : Fin 3 → Fin 3 → Prop} (hsymm : ∀ x y, r x y → r y x) (h₁₀ : ¬ r 1 0)
    (h₂₀ : ¬ r 2 0) (h₂₁ : ¬ r 2 1) {k l : Fin 3} (e : r k l) : k = l := by
  by_contra hkl
  rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases l with rfl | rfl | rfl
  all_goals first
    | exact hkl rfl
    | exact h₁₀ e
    | exact h₁₀ (hsymm _ _ e)
    | exact h₂₀ e
    | exact h₂₀ (hsymm _ _ e)
    | exact h₂₁ e
    | exact h₂₁ (hsymm _ _ e)

omit P in
open Classical in
/-- Two joined points on different sides of a set and their partners are four points of one
component. -/
theorem four_le_card_joined {α : Type*} [Fintype α] {K : α → Prop} (J : Setoid α) (f : Equiv.Perm α)
    {x y : α} (hfx : f x ≠ x) (hfy : f y ≠ y) (hx : ¬ K x) (hy : K y) (hK : ∀ z, K (f z) ↔ K z)
    (hJf : ∀ z, J z (f z)) (hxy : J x y) : 4 ≤ (Finset.univ.filter (J x)).card := by
  refine le_trans (le_of_eq ?_) (Finset.card_le_card (show ({x, f x, y, f y} : Finset α) ⊆ _ from
    fun z hz => ?_))
  · exact (Finset.card_eq_four.2 ⟨x, f x, y, f y, hfx.symm, fun e => hx (e ▸ hy),
      fun e => hx (e ▸ (hK _).2 hy), fun e => hx ((hK _).1 (e ▸ hy)),
      fun e => hx (f.injective e ▸ hy), hfy.symm, rfl⟩).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases hz with rfl | rfl | rfl | rfl
    exacts [Setoid.refl' _ _, hJf _, hxy, Setoid.trans' _ hxy (hJf _)]

omit P in
/-- After two bands at the corner every point is joined to one of its three points. -/
theorem exists_joined_band_band {U : C.Pattern} {a i : Fin 3 → Point U.count} {x : Point U.count}
    (hb₁ : U.IsBandable (a 1) (i 1)) (hb₂ : (band hb₁).IsBandable (a 2) (i 2))
    (hk₁ : C.kind (a 1).1 ≠ .glued) (hk₂ : C.kind (a 2).1 ≠ .glued) (hx : U.Joined (a 1) x)
    (e₁₁ : U.arc (a 1) = U.flipPoint (a 0))
    (e₂₂ : (band hb₁).arc (a 2) = U.flipPoint (a 1))
    (h₂₁ : (band hb₁).SameCurve (a 2) (a 1)) (h₁₀ : ¬ (band hb₂).Joined (a 1) (a 0))
    (h₂₀ : ¬ (band hb₂).Joined (a 2) (a 0)) : ∃ k, (band hb₂).Joined (a k) x := by
  let U₂ := band hb₁
  let U₃ := band hb₂
  have h₂cases : U₂.Joined (a 1) x ∨ U₂.Joined (a 0) x := by
    refine (joined_band_or hb₁ hk₁ hx).imp id fun e => ?_
    rw [e₁₁] at e
    exact Setoid.trans' _ ((U₂.sameCurve_flipPoint (a 0)).joined) e
  rcases h₂cases with e | e
  · rcases joined_band_or hb₂ hk₂ (Setoid.trans' _ h₂₁.joined e) with e' | e'
    · exact ⟨2, e'⟩
    · rw [e₂₂] at e'
      exact ⟨1, Setoid.trans' _ ((U₃.sameCurve_flipPoint (a 1)).joined) e'⟩
  · refine ⟨0, joined_band_of_not hb₂ hk₂ e (fun o => h₂₀ (Setoid.symm' _ o)) fun o => ?_⟩
    rw [e₂₂] at o
    exact h₁₀ (Setoid.symm' _
      (Setoid.trans' _ o (Setoid.symm' _ ((U₃.sameCurve_flipPoint (a 1)).joined))))

/-- The cost of the union is at most three more than that of the surface. -/
theorem IsCornerUnion.cost_le {U : C.Pattern} {a : Fin 3 → Point U.count}
    {K : Point U.count → Prop} {σ : Bool → Point U.count → Bool}
    (hU : P.IsCornerUnion U a K σ) : U.cost ≤ P.cost + 3 := by
  have := hU.cost
  rw [Fin.sum_univ_three] at this
  split_ifs at this <;> omega

/-- The first band joins the disc to the surface. -/
theorem IsCornerUnion.joined_first_band {U : C.Pattern} {a i : Fin 3 → Point U.count}
    {K : Point U.count → Prop} {σ : Bool → Point U.count → Bool}
    (hU : P.IsCornerUnion U a K σ) (hiK : ∀ k, K (i k)) (hi : ∀ k l, U.SameCurve (i k) (i l))
    (hneI : ∀ l k, ¬ U.SameCurve (i l) (a k)) (hb₀ : U.IsBandable (a 0) (i 0))
    (hk₀ : C.kind (a 0).1 ≠ .glued) :
    (∀ k l, (band hb₀).SameCurve (a k) (i l)) ∧ ∀ x, (band hb₀).Joined (a 0) x := by
  classical
  let U₁ := band hb₀
  obtain ⟨hj₁, hkeep⟩ : U₁.SameCurve (a 0) (U.arc (a 0)) ∧
      ∀ {x y : Point U.count}, U.SameCurve x y → U₁.SameCurve x y :=
    sameCurve_band_of_not hb₀ hk₀ fun e => hneI 0 0 e.symm
  have hai : U₁.SameCurve (a 0) (i 0) := sameCurve_band_self hb₀ hk₀
  have hsame : ∀ k l, U₁.SameCurve (a k) (i l) := fun k l =>
    (hkeep (hU.curve k _ (hU.notMem 0))).trans (hai.trans (hkeep (hi 0 l)))
  have hall : ∀ x, U₁.Joined (a 0) x := fun x => by
    have hle := joined_le_band hb₀ hk₀ hj₁.joined
    by_cases hx : K x
    · exact Setoid.trans' _ hai.joined (hle (hU.connected _ _ (hiK 0) hx))
    · exact hle ((hU.curve 0 x hx).joined)
  exact ⟨hsame, hall⟩

/-- The sign opposite to that of the surface tells the corner from the surface. -/
theorem IsCornerUnion.sign_ne {U : C.Pattern} {a i : Fin 3 → Point U.count}
    {K : Point U.count → Prop} {σ : Bool → Point U.count → Bool}
    (hU : P.IsCornerUnion U a K σ) (hC : C.IsSpherical) (hcurve : ∀ k l, U.SameCurve (a k) (a l))
    (hiK : ∀ k, K (i k)) (hi : ∀ k l, U.SameCurve (i k) (i l))
    (hne : ∀ k, ¬ U.SameCurve (i 0) (a k)) (hfac : ∀ k, Facing U.arc (a k) (i k))
    (hno : ∀ k x, U.SameCurve (i k) x → ¬ Between (a k).place (i k).place x.place) (k : Fin 3) :
    σ (!σ false (i 0)) (a k) ≠ σ (!σ false (i 0)) (i k) := by
  rw [hU.sign_corner _ k, sign_eq_of_facing_triple hC (hU.coorientation _) hcurve hi hne
    (fun k => (hfac k).sameRegion) hno k, hU.sign_mem (!σ false (i 0)) _ (hiK 0)]
  simp

open Classical in
/-- **No curve faces the disc at a corner in all three lakes.** -/
theorem IsCornerUnion.false_of_meets {U : C.Pattern} {a : Fin 3 → Point U.count}
    {K : Point U.count → Prop} {σ : Bool → Point U.count → Bool}
    (hU : P.IsCornerUnion U a K σ) (h : P.IsLeastSurface) (hG : C.IsGoodStage)
    {q : Point U.count} (hq : K q)
    (hmeet : ∀ k, ∃ x, U.SameCurve q x ∧ C.SameRegion (a k).1 x.1) : False := by
  classical
  have hC := hG.spherical
  have hKc : ∀ x y, U.SameCurve x y → (K x ↔ K y) := fun x y e =>
    hU.closed x y e.joined
  have hcurve : ∀ k l, U.SameCurve (a k) (a l) := fun k l => hU.curve k _ (hU.notMem l)
  obtain ⟨i, hiK, hi, hfac, hno⟩ :=
    exists_facing_triple hC hU.lake hcurve hU.notMem hKc hU.once hU.between hq hmeet
  have hneI : ∀ l k, ¬ U.SameCurve (i l) (a k) := fun l k e =>
    hU.notMem k ((hKc _ _ e).1 (hiK l))
  let c : Bool := !σ false (i 0)
  let s := σ c
  have hs : U.IsCoorientation s := hU.coorientation c
  have hsign : ∀ k, s (a k) ≠ s (i k) := hU.sign_ne hC hcurve hiK hi (hneI 0) hfac hno
  have hk : ∀ k, C.kind (a k).1 ≠ .glued := fun k => by
    rw [hU.lake k]
    decide
  have hreg : ∀ k l, k ≠ l → ¬ C.SameRegion (a k).1 (a l).1 := fun k l hkl e =>
    hkl (hU.region k l e)
  -- the first band joins the disc to the surface
  have hb₀ : U.IsBandable (a 0) (i 0) := ⟨hfac 0, fun e => absurd e (hk 0)⟩
  let U₁ := band hb₀
  have hc₁ : U₁.cost ≤ U.cost := cost_band_le_of_not_connected hb₀ (hk 0) fun e =>
    hU.notMem 0 ((hU.closed _ _ e).2 (hiK 0))
  have hs₁ : U₁.IsCoorientation s := isCoorientation_band hs hb₀ (hsign 0)
  obtain ⟨hsame, hall⟩ := hU.joined_first_band hiK hi hneI hb₀ (hk 0)
  -- the second band makes two curves
  have hb₁ : U₁.IsBandable (a 1) (i 1) :=
    IsBandable.band hb₀ (hk 0) (hk 1) (hfac 1) (hreg 0 1 (by decide))
  have hb₁' : U₁.IsBandable (a 2) (i 2) :=
    IsBandable.band hb₀ (hk 0) (hk 2) (hfac 2) (hreg 0 2 (by decide))
  let U₂ := band hb₁
  have hc₂ : U₂.cost ≤ U₁.cost := cost_band_le_of_sameCurve hs₁ hb₁ (hsame 1 1) (hsign 1)
  have hs₂ : U₂.IsCoorientation s := isCoorientation_band hs₁ hb₁ (hsign 1)
  have hbound : U.cost ≤ P.cost + 3 := hU.cost_le
  have e₁₁ : U₁.arc (a 1) = U.flipPoint (a 0) :=
    (band_arc_of_not_sameRegion hb₀ (hk 0) (hreg 0 1 (by decide))).trans (hU.arc 0)
  have hn₂ : ¬ U₂.Joined (a 1) (a 0) := fun e => by
    have hj : U₂.Joined (a 1) (U₁.arc (a 1)) := e₁₁ ▸
      Setoid.trans' _ e ((U₂.sameCurve_flipPoint (a 0)).joined)
    have hfour : U₂.cost + 4 ≤ U₁.cost :=
      cost_band_add_four_le hs₁ hb₁ (hk 1) (hsame 1 1) (hsign 1) hj
    refine h.false_of_rank_lt hs₂ ?_ (rank_lt_of_cost_lt (Q := U₂) (by omega))
    exact fun o => hU.notNull c (Eq.mp (congrArg C.IsNull
      ((signedCount_band hb₁ s).trans (signedCount_band hb₀ s))) o)
  have e₂₂ : U₂.arc (a 2) = U.flipPoint (a 1) :=
    ((band_arc_of_not_sameRegion hb₁ (hk 1) (hreg 1 2 (by decide))).trans
      (band_arc_of_not_sameRegion hb₀ (hk 0) (hreg 0 2 (by decide)))).trans (hU.arc 1)
  have h₂₁ : U₂.SameCurve (a 2) (a 1) :=
    (e₂₂ ▸ U₂.sameCurve_arc (a 2)).trans (U₂.sameCurve_flipPoint (a 1)).symm
  have e₂₀ : U₂.arc (a 0) = i 0 :=
    (band_arc_of_not_sameRegion hb₁ (hk 1) (hreg 1 0 (by decide))).trans
      (arc_band_of_lake hb₀ (hk 0)).1
  have hsame₂ : U₂.SameCurve (a 2) (i 2) :=
    hU.sameCurve_third_band hC (fun k => (hfac k).sameRegion) hiK hi hno hb₀ hb₁
      (fun e => hn₂ ((h₂₁.symm.trans e).joined)) <| by
      rcases (sameCurve_band_cases hb₁ (hk 1) (hsame 1 2)).elim Or.inl And.right with e | e
      · exact Or.inl (h₂₁.trans e)
      · rw [e₁₁] at e
        exact Or.inr (e.symm.trans (U₂.sameCurve_flipPoint (a 0)).symm)
  -- the third band
  have hb₂ : U₂.IsBandable (a 2) (i 2) :=
    IsBandable.band hb₁ (hk 1) (hk 2) hb₁'.facing (hreg 1 2 (by decide))
  let U₃ := band hb₂
  have hc₃ : U₃.cost ≤ U₂.cost := cost_band_le_of_sameCurve hs₂ hb₂ hsame₂ (hsign 2)
  have hs₃ : U₃.IsCoorientation s := isCoorientation_band hs₂ hb₂ (hsign 2)
  have hnull₃ : ¬ C.IsNull (U₃.signedCount s) := fun o => hU.notNull c (Eq.mp (congrArg C.IsNull
    (((signedCount_band hb₂ s).trans (signedCount_band hb₁ s)).trans (signedCount_band hb₀ s))) o)
  have hn₃ : ¬ U₃.Joined (a 2) (a 1) := fun e => by
    have hj : U₃.Joined (a 2) (U₂.arc (a 2)) := e₂₂ ▸
      Setoid.trans' _ e ((U₃.sameCurve_flipPoint (a 1)).joined)
    have hfour : U₃.cost + 4 ≤ U₂.cost :=
      cost_band_add_four_le hs₂ hb₂ (hk 2) hsame₂ (hsign 2) hj
    exact h.false_of_rank_lt hs₃ hnull₃ (rank_lt_of_cost_lt (Q := U₃) (by omega))
  have hle₃ := band_joined_le hb₂ (hk 2) hsame₂.joined
  have h₁₀ : ¬ U₃.Joined (a 1) (a 0) := fun e => hn₂ (hle₃ e)
  have h₂₀ : ¬ U₃.Joined (a 2) (a 0) := fun e =>
    hn₂ (Setoid.trans' _ h₂₁.symm.joined (hle₃ e))
  refine h.false_of_three_components hG (U := U₃) hs₃ hnull₃ (a := a) hU.lake
    (by have := hU.cost; omega) hU.marks hU.total hU.glued (fun x => ?_) (fun k l => ?_)
    fun k => ?_
  · -- every point is in one of the three components
    exact exists_joined_band_band hb₁ hb₂ (hk 1) (hk 2)
      (Setoid.trans' _ (Setoid.symm' _ (hall (a 1))) (hall x)) e₁₁ e₂₂ h₂₁ h₁₀ h₂₀
  · intro e
    exact eq_of_corners (r := fun x y => U₃.Joined (a x) (a y)) (fun _ _ o => Setoid.symm' _ o)
      h₁₀ h₂₀ hn₃ e
  · have harc : U₃.arc (a k) = i k := by
      rcases fin3_cases k with rfl | rfl | rfl
      · exact (band_arc_of_not_sameRegion hb₂ (hk 2) (hreg 2 0 (by decide))).trans e₂₀
      · exact (band_arc_of_not_sameRegion hb₂ (hk 2) (hreg 2 1 (by decide))).trans
          (arc_band_of_lake hb₁ (hk 1)).1
      · exact (arc_band_of_lake hb₂ (hk 2)).1
    have hKf : ∀ x, K (U.flipPoint x) ↔ K x := fun x =>
      (hKc _ _ (U.sameCurve_flipPoint x)).symm
    have hai₃ : U₃.Joined (a k) (i k) := harc ▸ (U₃.sameCurve_arc (a k)).joined
    refine le_trans (four_le_card_joined (α := Point U.count) (K := K) U₃.Joined U.flipPoint
      (U.flipPoint_ne _) (U.flipPoint_ne _) (hU.notMem k) (hiK k) hKf
      (fun z => (U₃.sameCurve_flipPoint z).joined) hai₃) (Finset.card_le_card fun z hz => ?_)
    exact (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hz).2⟩

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
