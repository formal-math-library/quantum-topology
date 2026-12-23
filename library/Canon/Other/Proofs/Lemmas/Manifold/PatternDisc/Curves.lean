import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Normal
import Canon.Other.Proofs.Lemmas.Manifold.PatternDisc.Place

/-!
# The curves of a reduced pattern on one tetrahedron, placed

On a tetrahedron every other curve lies on one side of a given curve. A curve cutting off a vertex
is filled by its triangle, one cutting off two vertices by two triangles on the diagonal that
bends them towards the part cut off; the planes of these triangles then separate different curves.

## Main definitions

* `Canon.TetraComplex.Pattern.IsTriangulation`: the triangles filling a curve.
* `Canon.TetraComplex.Pattern.IsBeside`: a point on the given side of a curve.
-/

namespace Canon.TetraComplex

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern} {s : Finset V}
  {C C' : Finset (Finset V × ℤ)}

namespace Pattern

/-- The points and edges of a curve of a reduced pattern: it has exactly one point on each edge
that its part separates, and none on the others. -/
theorem IsReduced.curve_edges (hR : P.IsReduced) (hs : s ∈ K.tets) (hC : C ∈ P.curvesIn s) :
    (∀ y ∈ C, y ∈ P.pts ∧ y.1 ⊆ s) ∧ (∀ y ∈ C, ∀ z ∈ C, y.1 = z.1 → y = z) ∧
      curvePart s C ∈ discParts s ∧
      ∀ {p q : V}, p ∈ s → q ∈ s → p ≠ q →
        ((∃ y ∈ C, y.1 = {p, q}) ↔ ¬ (p ∈ curvePart s C ↔ q ∈ curvePart s C)) := by
  obtain ⟨x, rfl⟩ := (mem_curvesIn hs).1 hC
  have hcl := isClosedIn_curve hs x
  refine ⟨fun y hy => ⟨hcl.mem_pts y hy, hcl.subset y hy⟩, fun y hy z hz e => ?_,
    hR.curvePart_mem hs x, fun {p q} hp hq hpq => ?_⟩
  · obtain ⟨hy', hxy⟩ := mem_curve.1 hy
    obtain ⟨hz', hxz⟩ := mem_curve.1 hz
    exact congrArg Subtype.val (hR s hs ⟨y, hy'⟩ ⟨z, hz'⟩
      (Equiv.Perm.SameCycle.trans (Equiv.Perm.SameCycle.symm hxy) hxz) e)
  · rw [hR.exists_mem_curve_iff hs x hp hq hpq, ← separates_curvePart_iff _ hp hq hpq,
      card_inter_pair_eq_one hpq]

/-- A function on the points of a tetrahedron that agrees along its arcs is constant on a
curve. -/
theorem eq_on_curve {α : Type*} (hs : s ∈ K.tets) (hC : C ∈ P.curvesIn s)
    (f : Finset V × ℤ → α)
    (hf : ∀ y ∈ C, ∀ F ∈ K.trianglesAt y.1, F ⊆ s → f (P.partner F y) = f y)
    {y z : Finset V × ℤ} (hy : y ∈ C) (hz : z ∈ C) : f y = f z := by
  obtain ⟨x, rfl⟩ := (mem_curvesIn hs).1 hC
  suffices h : ∀ {w}, w ∈ P.curve hs x → f w = f x by rw [h hy, h hz]
  intro w hw
  obtain ⟨hw', hxw⟩ := mem_curve.1 hw
  obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hxw
  suffices key : ∀ n : ℕ, f ((P.nextPoint hs ^ n) x) = f x by
    have := key n
    rwa [hn] at this
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
    obtain ⟨hF, hFs, -⟩ := exitFace_spec hs 1 ((P.nextPoint hs ^ n) x)
    exact hf _ (mem_curve.2 ⟨Subtype.property _,
      Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)⟩) _ hF hFs

/-- Two curves of a tetrahedron with a common point are equal. -/
theorem curve_unique (hs : s ∈ K.tets) (hC : C ∈ P.curvesIn s) (hC' : C' ∈ P.curvesIn s)
    {y : Finset V × ℤ} (hy : y ∈ C) (hy' : y ∈ C') : C = C' := by
  obtain ⟨x, rfl⟩ := (mem_curvesIn hs).1 hC
  obtain ⟨x', rfl⟩ := (mem_curvesIn hs).1 hC'
  obtain ⟨h, e⟩ := curve_eq_of_mem hs hy
  obtain ⟨h', e'⟩ := curve_eq_of_mem hs hy'
  exact e.symm.trans e'

/-- A point lies on the side of the vertices `W` of a curve: its edge lies in `W`, or it is nearer
than the curve to the end in `W` of its edge. -/
def IsBeside (C : Finset (Finset V × ℤ)) (W : Finset V) (y : Finset V × ℤ) : Prop :=
  y.1 ⊆ W ∨ ∃ u w c, u ∈ W ∧ w ∉ W ∧ c ∈ C ∧ y.1 = {u, w} ∧ c.1 = {u, w} ∧
    place y w * place c u < place c w * place y u

/-- On a tetrahedron every other curve is on one side of a given curve. -/
theorem IsReduced.exists_side (hR : P.IsReduced) (hs : s ∈ K.tets) (hC : C ∈ P.curvesIn s)
    (hC' : C' ∈ P.curvesIn s) (hne : C ≠ C') :
    ∃ W, (W = curvePart s C ∨ W = s \ curvePart s C) ∧ ∀ y ∈ C', IsBeside C W y := by
  obtain ⟨hmem, huniq, -, hedge⟩ := hR.curve_edges hs hC
  have hmem' := (hR.curve_edges hs hC').1
  have hcl : P.IsClosedIn s C := by
    obtain ⟨x, rfl⟩ := (mem_curvesIn hs).1 hC
    exact isClosedIn_curve hs x
  have hnot : ∀ y ∈ C', y ∉ C := fun y hy hy' => hne (curve_unique hs hC hC' hy' hy)
  have hconst : ∀ y ∈ C', ∀ z ∈ C', pointColour s C y = pointColour s C z := fun y hy z hz =>
    eq_on_curve hs hC' (pointColour s C) (fun y hy F hF hFs => hcl.pointColour_partner hs
      (isIncidence_of_mem_trianglesAt (hmem' y hy).1 hF) hFs (hnot y hy)) hy hz
  obtain ⟨y₀, hy₀⟩ : C'.Nonempty := by
    obtain ⟨x, rfl⟩ := (mem_curvesIn hs).1 hC'
    exact ⟨x, self_mem_curve hs x⟩
  set κ := pointColour s C y₀ with hκ
  let W := {u ∈ s | vertexColour s C u = κ}
  refine ⟨W, ?_, fun y hy => ?_⟩
  · have hU : ∀ v : V, v ∈ curvePart s C ↔ v ∈ s ∧ (vertexColour s C v = 0 ↔
        {u ∈ s | vertexColour s C u = 0}.card ≠ 3) := fun v => by
      simp only [curvePart]
      split_ifs with h
      · simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, h, ne_eq, not_true, iff_false]
        exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
      · simp [h]
    by_cases h3 : {u ∈ s | vertexColour s C u = 0}.card = 3 <;>
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) κ with e | e
    all_goals
      simp only [h3, ne_eq, not_true, not_false_iff, iff_false, iff_true] at hU
    · exact Or.inr (by
        ext v
        simp only [W, hU, e, Finset.mem_filter, Finset.mem_sdiff]
        tauto)
    · exact Or.inl (by
        ext v
        simp only [W, hU, e, Finset.mem_filter]
        exact and_congr_right fun _ =>
          ((by decide : ∀ t : ZMod 2, t = 1 ↔ ¬ t = 0) _))
    · exact Or.inl (by ext v; simp [W, hU, e])
    · exact Or.inr (by
        ext v
        simp only [W, hU, e, Finset.mem_filter, Finset.mem_sdiff, not_and]
        exact and_congr_right fun hv => ((by decide : ∀ t : ZMod 2, t = 1 ↔ ¬ t = 0) _).trans
          ⟨fun h _ => h, fun h => h hv⟩)
  obtain ⟨hyP, hys⟩ := hmem' y hy
  obtain ⟨p, q, hpq', hpq⟩ := Finset.card_eq_two.1 (P.card_fst hyP)
  wlog hlt : p < q generalizing p q
  · exact this q p hpq'.symm (hpq.trans (Finset.pair_comm p q))
      ((not_lt.1 hlt).lt_of_ne hpq'.symm)
  have hp : p ∈ s := hys (by simp [hpq])
  have hq : q ∈ s := hys (by simp [hpq])
  have hmin : ∀ h : y.1.Nonempty, y.1.min' h = p := fun h =>
    le_antisymm (Finset.min'_le _ _ (by simp [hpq]))
      (Finset.le_min' _ _ _ (by simp [hpq, hlt.le]))
  have hk := hconst y hy y₀ hy₀
  rw [← hκ, pointColour, dif_pos (show y.1.Nonempty from ⟨p, by simp [hpq]⟩), hmin, hpq] at hk
  have hadd := hcl.vertexColour_add hs hp hq hlt
  by_cases hsep : ∃ c ∈ C, c.1 = {p, q}
  · obtain ⟨c, hc, hce⟩ := hsep
    have hset : {z ∈ C | z.1 = {p, q}} = {c} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => huniq z h.1 c hc (h.2.trans hce.symm), fun h => by simp [h, hc, hce]⟩
    have hbelow : {z ∈ C | z.1 = {p, q} ∧ z.2 < y.2} = if c.2 < y.2 then {c} else ∅ := by
      rw [← Finset.filter_filter, hset, Finset.filter_singleton]
    rw [hset, Finset.card_singleton, Nat.cast_one] at hadd
    rw [hbelow] at hk
    have hne2 : c.2 ≠ y.2 := fun e =>
      hnot y hy ((Prod.ext (hpq.trans hce.symm) e.symm : y = c) ▸ hc)
    right
    rcases lt_or_gt_of_ne hne2 with hl | hl
    · rw [if_pos hl, Finset.card_singleton, Nat.cast_one] at hk
      refine ⟨q, p, c, ?_, ?_, hc, hpq.trans (Finset.pair_comm p q),
        hce.trans (Finset.pair_comm p q), ?_⟩
      · simp [W, hq, ← hk, hadd]
      · simp [W, ← hk]
      · have := place_mul_lt hlt hce hpq hl
        linarith
    · rw [if_neg hl.not_gt, Finset.card_empty, Nat.cast_zero, add_zero] at hk
      exact ⟨p, q, c, by simp [W, hp, hk], by simp [W, ← hk, ← hadd], hc, hpq, hce,
        place_mul_lt hlt hpq hce hl⟩
  · have hnone : {z ∈ C | z.1 = {p, q}} = ∅ :=
      Finset.filter_eq_empty_iff.2 fun z hz e => hsep ⟨z, hz, e⟩
    have hbelow : {z ∈ C | z.1 = {p, q} ∧ z.2 < y.2} = ∅ :=
      Finset.filter_eq_empty_iff.2 fun z hz e => hsep ⟨z, hz, e.1⟩
    rw [hbelow, Finset.card_empty, Nat.cast_zero, add_zero] at hk
    rw [hnone, Finset.card_empty, Nat.cast_zero, add_zero] at hadd
    left
    simp [W, hpq, Finset.insert_subset_iff, hp, hq, hk, ← hadd]

/-- The triangles filling a curve: one when it cuts off a vertex; when it cuts off two, two on the
diagonal that bends them towards these. -/
inductive IsTriangulation (s : Finset V) (C : Finset (Finset V × ℤ)) :
    Finset (Finset (Finset V × ℤ)) → Prop
  | triangle {a b c d : V} {x y z : Finset V × ℤ} (hnd : [a, b, c, d].Nodup)
      (hs : s = {a, b, c, d}) (hx : x.1 = {a, b}) (hy : y.1 = {a, c}) (hz : z.1 = {a, d})
      (hC : C = {x, y, z}) (hU : curvePart s C = {a}) : IsTriangulation s C {C}
  | quadrilateral {a b c d : V} {p q r u : Finset V × ℤ} (hnd : [a, b, c, d].Nodup)
      (hs : s = {a, b, c, d}) (hp : p.1 = {a, c}) (hq : q.1 = {a, d}) (hr : r.1 = {b, c})
      (hu : u.1 = {b, d}) (hC : C = {p, q, r, u}) (hU : curvePart s C = {a, b})
      (hbend : place p a * place r c * (place q d * place u b) ≤
        place q a * place u d * (place p c * place r b)) :
      IsTriangulation s C {{p, q, u}, {p, r, u}}

/-- Every curve of a reduced pattern is filled. -/
theorem IsReduced.exists_triangulation (hR : P.IsReduced) (hs : s ∈ K.tets)
    (hC : C ∈ P.curvesIn s) : ∃ T, IsTriangulation s C T := by
  obtain ⟨hmem, huniq, hU, hedge⟩ := hR.curve_edges hs hC
  set U := curvePart s C with hUdef
  obtain ⟨hUs, hcard⟩ := Finset.mem_filter.1 hU
  rw [Finset.mem_powerset] at hUs
  have h4 := K.card_of_mem s hs
  have key : ∀ e ∈ C, ∃ u w, u ∈ U ∧ w ∈ s \ U ∧ e.1 = {u, w} := fun e he => by
    obtain ⟨heP, hes⟩ := hmem e he
    obtain ⟨u, w, hne, huw⟩ := Finset.card_eq_two.1 (P.card_fst heP)
    have hu : u ∈ s := hes (by simp [huw])
    have hw : w ∈ s := hes (by simp [huw])
    have := (hedge hu hw hne).1 ⟨e, he, huw⟩
    by_cases huU : u ∈ U
    · exact ⟨u, w, huU, Finset.mem_sdiff.2 ⟨hw, fun h => this (iff_of_true huU h)⟩, huw⟩
    · exact ⟨w, u, by_contra fun h => this (iff_of_false huU h),
        Finset.mem_sdiff.2 ⟨hu, huU⟩, huw.trans (Finset.pair_comm u w)⟩
  have cross : ∀ {u w}, u ∈ U → w ∈ s \ U → ∃ e ∈ C, e.1 = {u, w} := fun {u w} hu hw => by
    rw [Finset.mem_sdiff] at hw
    exact (hedge (hUs hu) hw.1 fun e => hw.2 (e ▸ hu)).2 fun h => hw.2 (h.1 hu)
  rcases hcard with h1 | ⟨h2, -⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
    obtain ⟨b, c, d, hbc, hbd, hcd, hbcd⟩ := Finset.card_eq_three.1
      (show (s \ U).card = 3 by rw [Finset.card_sdiff_of_subset hUs]; omega)
    have hdis : ∀ w ∈ s \ U, w ≠ a := fun w hw e => by
      simp [ha, e] at hw
    obtain ⟨x, hx, hx'⟩ := cross (show a ∈ U by simp [ha]) (show b ∈ s \ U by simp [hbcd])
    obtain ⟨y, hy, hy'⟩ := cross (show a ∈ U by simp [ha]) (show c ∈ s \ U by simp [hbcd])
    obtain ⟨z, hz, hz'⟩ := cross (show a ∈ U by simp [ha]) (show d ∈ s \ U by simp [hbcd])
    refine ⟨_, .triangle (a := a) (b := b) (c := c) (d := d) ?_ ?_ hx' hy' hz' ?_ ha⟩
    · simp [hbc, hbd, hcd, (hdis b (by simp [hbcd])).symm, (hdis c (by simp [hbcd])).symm,
        (hdis d (by simp [hbcd])).symm]
    · rw [← Finset.union_sdiff_of_subset hUs, hbcd, ha]; rfl
    · ext e
      refine ⟨fun he => ?_, fun he => ?_⟩
      · obtain ⟨u, w, hu, hw, huw⟩ := key e he
        simp only [ha, Finset.mem_singleton] at hu
        simp only [hbcd, Finset.mem_insert, Finset.mem_singleton] at hw
        subst hu
        rcases hw with rfl | rfl | rfl
        · simp [huniq e he x hx (huw.trans hx'.symm)]
        · simp [huniq e he y hy (huw.trans hy'.symm)]
        · simp [huniq e he z hz (huw.trans hz'.symm)]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> assumption
  · obtain ⟨a, b, hab, hab'⟩ := Finset.card_eq_two.1 h2
    obtain ⟨c, d, hcd, hcd'⟩ := Finset.card_eq_two.1
      (show (s \ U).card = 2 by rw [Finset.card_sdiff_of_subset hUs]; omega)
    obtain ⟨p, hp, hp'⟩ := cross (show a ∈ U by simp [hab']) (show c ∈ s \ U by simp [hcd'])
    obtain ⟨q, hq, hq'⟩ := cross (show a ∈ U by simp [hab']) (show d ∈ s \ U by simp [hcd'])
    obtain ⟨r, hr, hr'⟩ := cross (show b ∈ U by simp [hab']) (show c ∈ s \ U by simp [hcd'])
    obtain ⟨u, hu, hu'⟩ := cross (show b ∈ U by simp [hab']) (show d ∈ s \ U by simp [hcd'])
    have hne : ∀ v ∈ U, ∀ w ∈ s \ U, v ≠ w := fun v hv w hw e =>
      (Finset.mem_sdiff.1 hw).2 (e ▸ hv)
    have hnd : [a, b, c, d].Nodup ∧ [a, b, d, c].Nodup := by
      simp [hab, hcd, hcd.symm, hne a (by simp [hab']) c (by simp [hcd']),
        hne a (by simp [hab']) d (by simp [hcd']), hne b (by simp [hab']) c (by simp [hcd']),
        hne b (by simp [hab']) d (by simp [hcd'])]
    have hs' : s = {a, b, c, d} := by
      rw [← Finset.union_sdiff_of_subset hUs, hcd', hab']
      ext v
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hC' : C = {p, q, r, u} := by
      ext e
      refine ⟨fun he => ?_, fun he => ?_⟩
      · obtain ⟨v, w, hv, hw, hvw⟩ := key e he
        simp only [hab', Finset.mem_insert, Finset.mem_singleton] at hv
        simp only [hcd', Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
        · simp [huniq e he p hp (hvw.trans hp'.symm)]
        · simp [huniq e he q hq (hvw.trans hq'.symm)]
        · simp [huniq e he r hr (hvw.trans hr'.symm)]
        · simp [huniq e he u hu (hvw.trans hu'.symm)]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> assumption
    rcases le_total (place p a * place r c * (place q d * place u b))
        (place q a * place u d * (place p c * place r b)) with h | h
    · exact ⟨_, .quadrilateral hnd.1 hs' hp' hq' hr' hu' hC' hab' h⟩
    · refine ⟨_, .quadrilateral hnd.2 ?_ hq' hp' hu' hr' ?_ hab' (by linarith)⟩
      · rw [hs', Finset.pair_comm c d]
      · rw [hC']
        ext e
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto

end Pattern

end Canon.TetraComplex
