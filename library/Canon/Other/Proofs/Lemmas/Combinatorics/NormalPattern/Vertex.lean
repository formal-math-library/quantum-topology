import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Least
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.MinimalFlow
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.OfVector

/-!
# Vertex coordinates

In a connected reduced pattern suppose that for every flow of least support two regions jump
exactly along its strips and together hold as many points on each edge as the pattern. Then every
integer solution of the matching equations carried by the coordinates is congruent mod 2 to a
multiple of them, and by halving proportional to them. As the Euler characteristic of a disc is
one, they are primitive too. So from an essential pattern one gets a primitive vertex of the
admissible coordinates whose pattern is essential.

## Main definitions

* `Canon.TetraComplex.Pattern.partCount`: the curves of a region, by the part cut off.

## Main results

* `Canon.TetraComplex.Pattern.IsReduced.isVertexVector_coord`: the coordinates are a vertex.
* `Canon.TetraComplex.exists_isVertexVector_isEssential`: a vertex with essential pattern.
-/

namespace Canon.TetraComplex

variable {V : Type*} [LinearOrder V] {K : TetraComplex V}

omit [LinearOrder V] in
/-- Two sides of a triangle meet in a corner. -/
theorem exists_corner [DecidableEq V] {F e e' : Finset V} (hF : F.card = 3) (he : e ⊆ F)
    (he2 : e.card = 2) (he' : e' ⊆ F) (he'2 : e'.card = 2) (hne : e ≠ e') :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ F = {a, b, c} ∧ e = {a, b} ∧ e' = {a, c} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hF
  rcases (Pattern.subset_three_iff hxy hxz hyz he2).1 he with rfl | rfl | rfl <;>
    rcases (Pattern.subset_three_iff hxy hxz hyz he'2).1 he' with rfl | rfl | rfl
  all_goals first | exact absurd rfl hne | skip
  · exact ⟨y, x, z, hxy.symm, hyz, hxz, by rw [Finset.insert_comm], Finset.pair_comm x y, rfl⟩
  · exact ⟨x, y, z, hxy, hxz, hyz, rfl, rfl, rfl⟩
  · exact ⟨y, z, x, hyz, hxy.symm, hxz.symm,
      by ext; simp; tauto, rfl, Finset.pair_comm x y⟩
  · exact ⟨z, y, x, hyz.symm, hxz.symm, hxy.symm,
      by ext; simp; tauto, Finset.pair_comm y z, Finset.pair_comm x z⟩
  · exact ⟨x, z, y, hxz, hxy, hyz.symm, by rw [Finset.pair_comm y z], rfl, rfl⟩
  · exact ⟨z, x, y, hxz.symm, hyz.symm, hxy,
      by ext; simp; tauto, Finset.pair_comm x z, Finset.pair_comm y z⟩

/-- The arcs left by coordinates, as integers. -/
theorem arcTotal_natCast (v : Finset V → Finset V → ℕ) (s F : Finset V) (a : V) :
    arcTotal (fun s U => (v s U : ℤ)) s F a = arcCount v s F a := by
  simp [arcTotal, arcCount]

/-- Coordinates with a single point on some edge are primitive. -/
theorem isPrimitive_of_crossing_eq_one {v : Finset V → Finset V → ℕ} {t e : Finset V}
    (ht : t ∈ K.tets) (h1 : crossing v t e = 1) : K.IsPrimitive v := fun _ hd =>
  Nat.dvd_one.1 (h1 ▸ Finset.dvd_sum fun U hU => hd t ht U (Finset.mem_filter.1 hU).1)

/-- Primitive coordinates on an extremal ray are no sum of two admissible non-zero ones. -/
theorem IsVertexVector.eq_zero_or_eq_zero {v : Finset V → Finset V → ℕ} (hv : K.IsVertexVector v)
    (hprim : K.IsPrimitive v)
    {u u' : Finset V → Finset V → ℕ} (hu : K.IsAdmissible u)
    (hadd : ∀ s ∈ K.tets, ∀ U ∈ discParts s, u s U + u' s U = v s U) :
    (∀ s ∈ K.tets, ∀ U ∈ discParts s, u s U = 0) ∨
      ∀ s ∈ K.tets, ∀ U ∈ discParts s, u' s U = 0 := by
  obtain ⟨t, ht, W, hW, hb⟩ : ∃ t ∈ K.tets, ∃ W ∈ discParts t, v t W ≠ 0 := by
    by_contra! h
    exact absurd (hprim 0 fun s hs U hU => (h s hs U hU).symm ▸ dvd_rfl) zero_ne_one
  have hmul : ∀ s ∈ K.tets, ∀ U ∈ discParts s, u s U * v t W = u t W * v s U := fun s hs U hU => by
    exact_mod_cast hv (fun s U => (u s U : ℤ))
      (fun s hs U hU h => by have := hadd s hs U hU; omega)
      (fun s hs r hr F hF hFs hFr a ha => by
        rw [arcTotal_natCast, arcTotal_natCast, hu.matching s hs r hr F hF hFs hFr a ha])
      s hs U hU t ht W hW
  have hpos := Nat.gcd_pos_of_pos_right (u t W) (Nat.pos_of_ne_zero hb)
  obtain ⟨a, d, hcop, ha, hd⟩ := Nat.exists_coprime (u t W) (v t W)
  set g := Nat.gcd (u t W) (v t W)
  obtain rfl : d = 1 := hprim d fun s hs U hU => hcop.symm.dvd_of_dvd_mul_left ⟨u s U, by
    have h := hmul s hs U hU
    rw [ha, hd] at h
    exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)⟩
  have hle := hadd t ht W hW
  rcases Nat.lt_or_ge a 1 with h0 | h1
  · refine Or.inl fun s hs U hU => (Nat.mul_eq_zero.1 ((hmul s hs U hU).trans ?_)).resolve_right hb
    simp [ha, Nat.lt_one_iff.1 h0]
  · have he : u t W = v t W :=
      le_antisymm (by omega) (by rw [ha, hd]; exact Nat.mul_le_mul_right g h1)
    refine Or.inr fun s hs U hU => ?_
    have h := hmul s hs U hU
    rw [he, mul_comm] at h
    have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hb) h
    have := hadd s hs U hU
    omega

namespace Pattern

variable {P : K.Pattern} {s : Finset V} {X Y : Finset V → Finset V × ℤ → ZMod 2}

/-- A region has one value on each curve. -/
theorem region_eq_of_mem_curve (hX : X ∈ P.regions) (hs : s ∈ K.tets) (x : P.ptsIn s)
    {y : Finset V × ℤ} (hy : y ∈ P.curve hs x) : X s y = X s x := by
  have hcl : P.IsClosedIn s {z ∈ P.ptsIn s | X s z = X s x} := by
    refine ⟨fun z hz => (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).1,
      fun z hz => (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).2, fun z hz F hF hFs => ?_⟩
    obtain ⟨hz, hzx⟩ := Finset.mem_filter.1 hz
    exact Finset.mem_filter.2 ⟨isClosedIn_ptsIn.partner_mem z hz F hF hFs,
      (hX.2 s F z hs (isIncidence_of_mem_trianglesAt (Finset.mem_filter.1 hz).1 hF) hFs).trans hzx⟩
  exact (Finset.mem_filter.1 (hcl.curve_subset hs (Finset.mem_filter.2 ⟨x.2, rfl⟩) hy)).2

/-- A curve lies in a region as soon as one of its points does. -/
theorem forall_mem_curve_iff (hX : X ∈ P.regions) (hs : s ∈ K.tets) (x : P.ptsIn s) :
    (∀ p ∈ P.curve hs x, X s p = 1) ↔ X s x = 1 :=
  ⟨fun h => h _ (self_mem_curve hs x), fun h _ hp => (region_eq_of_mem_curve hX hs x hp).trans h⟩

/-- The curves of a region, by the part cut off. -/
noncomputable def partCount (P : K.Pattern) (X : Finset V → Finset V × ℤ → ZMod 2)
    (s U : Finset V) : ℕ :=
  {C ∈ P.curvesIn s | curvePart s C = U ∧ ∀ p ∈ C, X s p = 1}.card

/-- A region holds at most all curves. -/
theorem partCount_le_coord (X : Finset V → Finset V × ℤ → ZMod 2) (s U : Finset V) :
    P.partCount X s U ≤ P.coord s U :=
  Finset.card_le_card fun _ hC =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hC).1, (Finset.mem_filter.1 hC).2.1⟩

/-- The points of a region on an edge are given by its curves. -/
theorem IsReduced.card_region_on_edge (hR : P.IsReduced) (hX : X ∈ P.regions) (hs : s ∈ K.tets)
    {e : Finset V} (hes : e ⊆ s) (he : e.card = 2) :
    {x ∈ P.pts | x.1 = e ∧ X s x = 1}.card = crossing (P.partCount X) s e :=
  hR.card_on_edge hs hes he (R := fun x => X s x = 1) (R' := fun C => ∀ p ∈ C, X s p = 1)
    fun x _ => (forall_mem_curve_iff hX hs x).symm

/-- The points of a region in a block are given by its curves round the corner. -/
theorem IsReduced.card_region_in_block (hR : P.IsReduced) (hX : X ∈ P.regions) (hs : s ∈ K.tets)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hF : ({a, b, c} : Finset V) ∈ K.triangles) (hFs : ({a, b, c} : Finset V) ⊆ s) :
    {x ∈ P.block {a, b, c} {a, b} {a, c} | X s x = 1}.card =
      arcCount (P.partCount X) s {a, b, c} a := by
  have has : a ∈ s := hFs (by simp)
  have hbs : b ∈ s := hFs (by simp)
  have hcs : c ∈ s := hFs (by simp)
  have key := hR.card_on_edge hs (e := {a, b}) (by simp [Finset.insert_subset_iff, has, hbs])
    (Finset.card_pair hab) (R := fun x => (P.partner {a, b, c} x).1 = {a, c} ∧ X s x = 1)
    (R' := fun C => (curvePart s C ∩ {a, c}).card = 1 ∧ ∀ p ∈ C, X s p = 1) fun x hxe => by
      rw [forall_mem_curve_iff hX hs x, separates_curvePart_iff _ has hcs hac,
        ← hR.exists_mem_curve_iff hs x has hcs hac]
      refine and_congr_left fun _ => ?_
      have hi : P.IsIncidence {a, b, c} (x : Finset V × ℤ) :=
        ⟨hF, (Finset.mem_filter.1 x.2).1, by simp [hxe, Finset.insert_subset_iff]⟩
      have hw := (isClosedIn_curve hs x).partner_mem x (self_mem_curve hs x) {a, b, c}
        (Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩) hFs
      refine ⟨fun h => ⟨_, hw, h⟩, fun h => ?_⟩
      rcases (subset_three_iff hab hac hbc (P.card_fst hi.partner.2.1)).1 hi.partner.2.2
        with e | e | e
      · exact absurd (e.trans hxe.symm) (hR.partner_fst_ne hi)
      · exact absurd ⟨(hR.exists_mem_curve_iff hs x has hbs hab).1 ⟨_, self_mem_curve hs x, hxe⟩,
          (hR.exists_mem_curve_iff hs x hbs hcs hbc).1 ⟨_, hw, e⟩,
          (hR.exists_mem_curve_iff hs x has hcs hac).1 h⟩
          ((by decide : ∀ p q r : ZMod 2, ¬ (p ≠ q ∧ q ≠ r ∧ p ≠ r)) _ _ _)
      · exact e
  have hblock : {x ∈ P.block {a, b, c} {a, b} {a, c} | X s x = 1} =
      {x ∈ P.pts | x.1 = {a, b} ∧ (P.partner {a, b, c} x).1 = {a, c} ∧ X s x = 1} := by
    ext x
    simp only [block, Finset.mem_filter]
    tauto
  rw [hblock, key, arcCount, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun U _ => ?_
  simp only [card_inter_pair_eq_one hab, inter_three_iff hab hac hbc]
  by_cases hab' : a ∈ U ↔ b ∈ U
  · rw [if_neg (not_not.2 hab'), if_neg (by tauto)]
  rw [if_pos hab']
  by_cases hac' : a ∈ U ↔ c ∈ U
  · rw [if_neg (by tauto), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro C - ⟨rfl, h, -⟩
    exact (card_inter_pair_eq_one hac _).1 h hac'
  · rw [if_pos (by tauto), partCount]
    refine congrArg Finset.card (Finset.filter_congr fun C _ =>
      ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ?_, h.2⟩⟩)
    rw [h.1]
    exact (card_inter_pair_eq_one hac _).2 hac'

/-- The curves of a region mod 2 add up any function of the curves that gives its values. -/
theorem natCast_partCount (hX : X ∈ P.regions) (hs : s ∈ K.tets)
    {H : Finset (Finset V × ℤ) → ZMod 2} (hH : ∀ x : P.ptsIn s, X s x = H (P.curve hs x))
    (U : Finset V) :
    (P.partCount X s U : ZMod 2) = ∑ C ∈ P.curvesIn s with curvePart s C = U, H C := by
  rw [partCount, ← Finset.filter_filter, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun C hC => ?_
  obtain ⟨x, rfl⟩ := (mem_curvesIn hs).1 (Finset.mem_filter.1 hC).1
  rw [← hH x, if_congr (forall_mem_curve_iff hX hs x) rfl rfl]
  exact (by decide : ∀ t : ZMod 2, (if t = 1 then 1 else 0) = t) _

/-- The curves of a sum of regions, mod 2. -/
theorem natCast_partCount_add (hX : X ∈ P.regions) (hY : Y ∈ P.regions) (hs : s ∈ K.tets)
    (U : Finset V) :
    (P.partCount (X + Y) s U : ZMod 2) = P.partCount X s U + P.partCount Y s U := by
  classical
  let H := fun (Z : Finset V → Finset V × ℤ → ZMod 2) (C : Finset (Finset V × ℤ)) =>
    if ∀ p ∈ C, Z s p = 1 then (1 : ZMod 2) else 0
  have hH : ∀ {Z}, Z ∈ P.regions → ∀ x : P.ptsIn s, Z s x = H Z (P.curve hs x) := fun hZ x => by
    simp only [H, forall_mem_curve_iff hZ hs x]
    exact ((by decide : ∀ t : ZMod 2, (if t = 1 then 1 else 0) = t) _).symm
  rw [natCast_partCount (add_mem hX hY) hs (H := fun C => H X C + H Y C)
      (fun x => by rw [Pi.add_apply, Pi.add_apply, ← hH hX x, ← hH hY x]) U,
    natCast_partCount hX hs (hH hX) U, natCast_partCount hY hs (hH hY) U,
    Finset.sum_add_distrib]

open Classical in
/-- The coordinates of a connected reduced pattern are a vertex when for every flow of least
support two regions jump along its strips and together hold as many points on each edge as the
pattern. -/
theorem IsReduced.isVertexVector_coord (hR : P.IsReduced) (hK : K.IsPseudoManifold)
    (hc : P.IsConnected)
    (key : ∀ z, P.IsMinimalFlow z → ∃ X ∈ P.regions, ∃ Y ∈ P.regions,
      (∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
        P.frontier X F x + P.frontier Y F x = P.sides z F x) ∧
      ∀ s ∈ K.tets, ∀ e ⊆ s, e.card = 2 →
        {x ∈ P.pts | x.1 = e ∧ X s x = 1}.card + {x ∈ P.pts | x.1 = e ∧ Y s x = 1}.card =
          P.count e) :
    K.IsVertexVector P.coord := by
  -- mod 2 a solution is a multiple of the coordinates
  have parity : ∀ x : Finset V → Finset V → ℤ,
      (∀ s ∈ K.tets, ∀ U ∈ discParts s, P.coord s U = 0 → x s U = 0) →
      (∀ s ∈ K.tets, ∀ t ∈ K.tets, ∀ F : Finset V, F.card = 3 → F ⊆ s → F ⊆ t → ∀ a ∈ F,
        arcTotal x s F a = arcTotal x t F a) →
      ∃ l : ZMod 2, ∀ s ∈ K.tets, ∀ U ∈ discParts s, (x s U : ZMod 2) = l * P.coord s U := by
    intro x hsupp hmatch
    let mark : Finset V → Finset V → Finset (Finset V × ℤ) := fun s U =>
      if h : ∃ C ∈ P.curvesIn s, curvePart s C = U then h.choose else ∅
    let val : Finset V → Finset (Finset V × ℤ) → ZMod 2 := fun s C =>
      if C = mark s (curvePart s C) then (x s (curvePart s C) : ZMod 2) else 0
    let g : Finset V → Finset V × ℤ → ZMod 2 := fun s p =>
      if h : s ∈ K.tets ∧ p ∈ P.ptsIn s then val s (P.curve h.1 ⟨p, h.2⟩) else 0
    have hgval : ∀ s (hs : s ∈ K.tets) (p : P.ptsIn s), g s p = val s (P.curve hs p) :=
      fun s hs p => dif_pos ⟨hs, p.2⟩
    have hg : g ∈ P.regions := by
      refine ⟨fun s p h => dif_neg (by tauto), fun s F p hs hi hFs => ?_⟩
      have hp : p ∈ P.ptsIn s := Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans hFs⟩
      obtain ⟨hq, e⟩ := curve_eq_of_mem hs ((isClosedIn_curve hs ⟨p, hp⟩).partner_mem p
        (self_mem_curve hs ⟨p, hp⟩) F (Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩) hFs)
      rw [hgval s hs ⟨_, hq⟩, hgval s hs ⟨p, hp⟩, e]
    have hpc : ∀ s ∈ K.tets, ∀ U ∈ discParts s, (P.partCount g s U : ZMod 2) = x s U := by
      intro s hs U hU
      rw [natCast_partCount hg hs (hgval s hs) U]
      by_cases h : ∃ C ∈ P.curvesIn s, curvePart s C = U
      · have hm : mark s U = h.choose := dif_pos h
        rw [Finset.sum_eq_single h.choose]
        · simp only [val, h.choose_spec.2, hm, if_true]
        · intro C hC hne
          simp only [val, (Finset.mem_filter.1 hC).2, hm, if_neg hne]
        · exact fun h' => absurd (Finset.mem_filter.2 h.choose_spec) h'
      · have he : {C ∈ P.curvesIn s | curvePart s C = U} = ∅ :=
          Finset.filter_eq_empty_iff.2 fun C hC e => h ⟨C, hC, e⟩
        rw [he, Finset.sum_empty, hsupp s hs U hU (by rw [coord, he, Finset.card_empty]),
          Int.cast_zero]
    have hbal : P.IsBalanced (P.frontier g) := by
      intro F hFb e e' hF
      rcases (P.block F e e').eq_empty_or_nonempty with h | ⟨p, hp⟩
      · rw [h, Finset.sum_empty]
      obtain ⟨hpp, hpe, hpe'⟩ := Finset.mem_filter.1 hp
      obtain ⟨hFt, heF⟩ := Finset.mem_filter.1 hF
      have hi : P.IsIncidence F p := ⟨hFt, hpp, hpe ▸ heF⟩
      obtain ⟨a, b, c, hab, hac, hbc, rfl, rfl, rfl⟩ := exists_corner (card_of_mem_triangles hFt)
        heF (hpe ▸ P.card_fst hpp) (hpe' ▸ hi.partner.2.2) (hpe' ▸ P.card_fst hi.partner.2.1)
        (hpe ▸ hpe' ▸ (hR.partner_fst_ne hi).symm)
      obtain ⟨u, w, huw, hpair⟩ := Finset.card_eq_two.1 (hK.card_tetsAt_eq hFt hFb)
      have total : ∀ r ∈ K.tetsAt {a, b, c}, ∑ q ∈ P.block {a, b, c} {a, b} {a, c}, g r q =
          (arcTotal x r {a, b, c} a : ZMod 2) := by
        intro r hr
        obtain ⟨hr, hFr⟩ := Finset.mem_filter.1 hr
        rw [Finset.sum_congr rfl fun q _ =>
            ((by decide : ∀ t : ZMod 2, (if t = 1 then 1 else 0) = t) (g r q)).symm,
          Finset.sum_boole, hR.card_region_in_block hg hr hab hac hbc hFt hFr]
        simp only [arcCount, arcTotal, Nat.cast_sum, Int.cast_sum]
        exact Finset.sum_congr rfl fun U hU => hpc r hr U (Finset.mem_filter.1 hU).1
      have hfr : ∀ q ∈ P.block {a, b, c} {a, b} {a, c},
          P.frontier g {a, b, c} q = g u q + g w q := fun q hq => by
        rw [frontier_apply ⟨hFt, (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2.1 ▸ heF⟩,
          hpair, Finset.sum_pair huw]
      have hu : u ∈ K.tetsAt {a, b, c} := by simp [hpair]
      have hw : w ∈ K.tetsAt {a, b, c} := by simp [hpair]
      rw [Finset.sum_congr rfl hfr, Finset.sum_add_distrib, total u hu, total w hw,
        hmatch u (Finset.mem_filter.1 hu).1 w (Finset.mem_filter.1 hw).1 _
          (card_of_mem_triangles hFt) (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hw).2 a
          (by simp)]
      exact CharTwo.add_self_eq_zero _
    have hflow : P.stripFlow (P.frontier g) ∈ P.flows :=
      stripFlow_mem_flows hR (frontier_mem_cycles hg).1 hbal fun p _ _ =>
        congrFun (LinearMap.mem_ker.1 (frontier_mem_cycles hg).2) p
    obtain ⟨Z, hZ, hZs, r, hZc⟩ := flows_induction
      (Q := fun z => ∃ Z ∈ P.regions, (∀ F p, P.IsIncidence F p → ¬ K.IsBoundaryTriangle F →
        P.frontier Z F p = P.sides z F p) ∧ ∃ r : ZMod 2, ∀ s ∈ K.tets, ∀ U ∈ discParts s,
          (P.partCount Z s U : ZMod 2) = r * P.coord s U)
      ⟨0, zero_mem _, fun F p _ _ => by simp, 0, fun s hs U _ => by
        rw [natCast_partCount (zero_mem _) hs (H := fun _ => 0) fun _ => rfl]; simp⟩
      (fun z hz => by
        obtain ⟨X, hX, Y, hY, hXY, hcount⟩ := key z hz
        refine ⟨X + Y, add_mem hX hY, fun F p hi hb => ?_, 1, fun s hs U hU => ?_⟩
        · rw [map_add]; exact hXY F p hi hb
        · rw [natCast_partCount_add hX hY hs, one_mul, ← Nat.cast_add]
          refine congrArg _ (eq_of_crossing_eq (K.card_of_mem s hs)
            (v := fun s U => P.partCount X s U + P.partCount Y s U) ?_
            (fun _ hU _ hW => hR.coord_quad hs hU hW) (fun e hes he => ?_) U hU)
          · intro U hU W hW hU2 hW2 hU0 hW0
            refine hR.coord_quad hs hU hW hU2 hW2 ?_ ?_
            · have := partCount_le_coord (P := P) X s U
              have := partCount_le_coord (P := P) Y s U
              omega
            · have := partCount_le_coord (P := P) X s W
              have := partCount_le_coord (P := P) Y s W
              omega
          · rw [← hR.count_eq_crossing hs hes he, ← hcount s hs e hes he,
              hR.card_region_on_edge hX hs hes he, hR.card_region_on_edge hY hs hes he]
            simp only [crossing, Finset.sum_add_distrib])
      (fun z z' ⟨Z, hZ, h₁, r, h₂⟩ ⟨Z', hZ', h₁', r', h₂'⟩ =>
        ⟨Z + Z', add_mem hZ hZ', fun F p hi hb => by
          simp only [map_add, Pi.add_apply, h₁ F p hi hb, h₁' F p hi hb],
          r + r', fun s hs U hU => by
          rw [natCast_partCount_add hZ hZ' hs, h₂ s hs U hU, h₂' s hs U hU, add_mul]⟩)
      _ hflow
    obtain ⟨t, ht⟩ := eq_zero_or_one_of_frontier_eq_zero hK hc (add_mem hg hZ) fun F p hi hb => by
      rw [map_add, Pi.add_apply, Pi.add_apply, hZs F p hi hb, sides_stripFlow hR hbal hi hb]
      exact CharTwo.add_self_eq_zero _
    refine ⟨t + r, fun s hs U hU => ?_⟩
    have h := natCast_partCount (add_mem hg hZ) hs (H := fun _ => t) (fun p => ht s hs p p.2) U
    rw [natCast_partCount_add hg hZ hs, hpc s hs U hU, hZc s hs U hU, Finset.sum_const,
      nsmul_eq_mul] at h
    exact (by decide : ∀ a r v t : ZMod 2, a + r * v = v * t → a = (t + r) * v) _ _ _ _ h
  -- so the cross products are divisible by every power of two
  have descend : ∀ k : ℕ, ∀ x : Finset V → Finset V → ℤ,
      (∀ s ∈ K.tets, ∀ U ∈ discParts s, P.coord s U = 0 → x s U = 0) →
      (∀ s ∈ K.tets, ∀ t ∈ K.tets, ∀ F : Finset V, F.card = 3 → F ⊆ s → F ⊆ t → ∀ a ∈ F,
        arcTotal x s F a = arcTotal x t F a) →
      ∀ s ∈ K.tets, ∀ U ∈ discParts s, ∀ t ∈ K.tets, ∀ W ∈ discParts t,
        (2 : ℤ) ^ k ∣ x s U * P.coord t W - x t W * P.coord s U := by
    intro k
    induction k with
    | zero => intros; simp
    | succ k ih =>
      intro x hsupp hmatch s hs U hU t ht W hW
      obtain ⟨l, hl⟩ := parity x hsupp hmatch
      let y : Finset V → Finset V → ℤ := fun s U => (x s U - l.val * P.coord s U) / 2
      have hxy : ∀ s ∈ K.tets, ∀ U ∈ discParts s, x s U = l.val * P.coord s U + 2 * y s U := by
        intro s hs U hU
        have hdvd : (2 : ℤ) ∣ x s U - l.val * P.coord s U := by
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
          simp [hl s hs U hU]
        rw [Int.mul_ediv_cancel' hdvd]
        ring
      have htotal : ∀ s ∈ K.tets, ∀ (F : Finset V) (a : V), arcTotal x s F a =
          l.val * arcCount P.coord s F a + 2 * arcTotal y s F a := by
        intro s hs F a
        rw [← arcTotal_natCast]
        simp only [arcTotal, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun U hU => hxy s hs U (Finset.mem_filter.1 hU).1
      have h := ih y (fun s hs U hU h0 => by
          have e := hxy s hs U hU
          rw [hsupp s hs U hU h0, h0] at e
          push_cast at e
          omega)
        (fun s hs t ht F hF hFs hFt a ha => by
          have e := hmatch s hs t ht F hF hFs hFt a ha
          rw [htotal s hs, htotal t ht,
            hR.isAdmissible_coord.matching s hs t ht F hF hFs hFt a ha] at e
          omega)
        s hs U hU t ht W hW
      obtain ⟨m, hm⟩ := h
      refine ⟨m, ?_⟩
      rw [hxy s hs U hU, hxy t ht W hW, pow_succ]
      linear_combination 2 * hm
  intro x hsupp hmatch s hs U hU t ht W hW
  refine sub_eq_zero.1 (by_contra fun hne => ?_)
  set d := x s U * P.coord t W - x t W * P.coord s U
  have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hne)
    (Int.natAbs_dvd_natAbs.2 (descend d.natAbs x hsupp hmatch s hs U hU t ht W hW))
  rw [Int.natAbs_pow] at hle
  exact absurd hle (Nat.lt_two_pow_self).not_ge

end Pattern

namespace Pattern

variable {P : K.Pattern}

/-- The coordinates of a disc are primitive: dividing them by a divisor divides the Euler
characteristic, which is one. -/
theorem IsReduced.isPrimitive_coord (hR : P.IsReduced) (hK : K.IsPseudoManifold)
    (hne : P.pts.Nonempty) (hχ : P.eulerChar = 1) : K.IsPrimitive P.coord := by
  intro d hd
  obtain ⟨z, hz⟩ := hne
  obtain ⟨t, ht, hzt, hz2⟩ := K.mem_edges.1 (P.mem_edges z hz)
  have hd0 : d ≠ 0 := fun h0 => by
    have h := hR.count_eq_crossing ht hzt hz2
    rw [show crossing P.coord t z.1 = 0 from Finset.sum_eq_zero fun U hU =>
      Nat.eq_zero_of_zero_dvd (h0 ▸ hd t ht U (Finset.mem_filter.1 hU).1)] at h
    have hmem : z ∈ {x ∈ P.pts | x.1 = z.1} := Finset.mem_filter.2 ⟨hz, rfl⟩
    exact Finset.notMem_empty z (Finset.card_eq_zero.1 h ▸ hmem)
  let w (s U : Finset V) : ℕ := P.coord s U / d
  have hw : ∀ s ∈ K.tets, ∀ U ∈ discParts s, P.coord s U = d * w s U := fun s hs U hU =>
    (Nat.mul_div_cancel' (hd s hs U hU)).symm
  have hadm : K.IsAdmissible w := by
    refine ⟨fun s hs U hU W hW hU2 hW2 h h' => hR.isAdmissible_coord.quad s hs U hU W hW hU2 hW2
      (fun e => h (by simp [w, e])) fun e => h' (by simp [w, e]),
        fun s hs r hr F hF hFs hFr a ha => ?_⟩
    have arcs : ∀ s ∈ K.tets, arcCount P.coord s F a = d * arcCount w s F a := fun s hs => by
      simp only [arcCount, Finset.mul_sum]
      exact Finset.sum_congr rfl fun U hU => hw s hs U (Finset.mem_filter.1 hU).1
    have h := hR.isAdmissible_coord.matching s hs r hr F hF hFs hFr a ha
    rw [arcs s hs, arcs r hr] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) h
  let Q := ofVector hK hadm
  have hcount : ∀ e ∈ K.edges, P.count e = d * Q.count e := fun e he => by
    obtain ⟨s, hs, hes, he2⟩ := K.mem_edges.1 he
    rw [count_ofVector hK hadm he, hadm.edgeWeight_eq hK hs hes he2,
      hR.count_eq_crossing hs hes he2]
    simp only [crossing, Finset.mul_sum]
    exact Finset.sum_congr rfl fun U hU => hw s hs U (Finset.mem_filter.1 hU).1
  have hpts : P.pts.card = d * Q.pts.card := by
    rw [card_pts_eq_sum_count, card_pts_eq_sum_count, Finset.mul_sum]
    exact Finset.sum_congr rfl hcount
  have harcs : P.arcs.card = d * Q.arcs.card := Nat.eq_of_mul_eq_mul_left two_pos <| by
    rw [mul_left_comm, two_mul_card_arcs P, two_mul_card_arcs Q, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he => by rw [hcount e he, mul_assoc]
  have hcurves : ∑ s ∈ K.tets, (P.curvesIn s).card = d * ∑ s ∈ K.tets, (Q.curvesIn s).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hR.card_curvesIn hs, (isReduced_ofVector hK hadm).card_curvesIn hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun U hU =>
      (hw s hs U hU).trans (congrArg _ (coord_ofVector hK hadm hs hU).symm)
  have h : (d : ℤ) * Q.eulerChar = 1 := by
    simp only [← hχ, eulerChar, ← Nat.cast_sum, hpts, harcs, hcurves, Nat.cast_mul]
    ring
  exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg d) h

end Pattern

open Pattern in
/-- From an essential pattern a primitive vertex of the admissible coordinates whose pattern is
essential and connected. -/
theorem exists_isVertexVector_isEssential (hK : K.IsPseudoManifold)
    {M U : Finset (Finset (Finset V))} (hM : K.HasEqualParity M) (hne : M.Nonempty)
    (h : ∃ P : K.Pattern, P.IsEssential M U)
    (key : ∀ P : K.Pattern, P.IsLeast M U → ∀ z, P.IsMinimalFlow z →
      ∃ X ∈ P.regions, ∃ Y ∈ P.regions,
        (∀ F x, P.IsIncidence F x → ¬ K.IsBoundaryTriangle F →
          P.frontier X F x + P.frontier Y F x = P.sides z F x) ∧
        ∀ s ∈ K.tets, ∀ e ⊆ s, e.card = 2 →
          {x ∈ P.pts | x.1 = e ∧ X s x = 1}.card + {x ∈ P.pts | x.1 = e ∧ Y s x = 1}.card =
            P.count e) :
    ∃ v, ∃ hv : K.IsAdmissible v, K.IsVertexVector v ∧ K.IsPrimitive v ∧
      (ofVector hK hv).IsEssential M U ∧ (ofVector hK hv).IsConnected := by
  obtain ⟨P, hL⟩ := exists_isLeast h
  have hR := hL.isReduced hK
  have hc := hL.isConnected hM hne
  have hvv := hR.isVertexVector_coord hK hc (key P hL)
  have hv := hR.isAdmissible_coord
  have hχ := (hc.isAcyclic_iff_eulerChar_eq_one hK (hL.1.exists_boundary_incidence hM hne)).1
    hL.1.isAcyclic
  have hprim := hR.isPrimitive_coord hK hc.1 hχ
  refine ⟨P.coord, hv, hvv, hprim, ?_⟩
  set Q := ofVector hK hv
  have hQR : Q.IsReduced := isReduced_ofVector hK hv
  have hcount : ∀ e ∈ K.edges, Q.count e = P.count e := fun e he => by
    obtain ⟨s, hs, hes, he2⟩ := K.mem_edges.1 he
    rw [count_ofVector hK hv he, hv.edgeWeight_eq hK hs hes he2,
      hR.count_eq_crossing hs hes he2]
  have hon : ∀ μ ∈ M, Q.countOn μ = P.countOn μ := fun μ hμ => by
    rw [countOn_eq_sum_count, countOn_eq_sum_count]
    exact Finset.sum_congr rfl fun e he => hcount e (hM.mem_edges μ hμ e he)
  have hodd : ∀ μ ∈ M, (Q.countOn μ : ZMod 2) = 1 := fun μ hμ => by rw [hon μ hμ, hL.1.odd μ hμ]
  obtain ⟨μ, hμ⟩ := hne
  obtain ⟨z, hzp, hzμ⟩ : ∃ z ∈ Q.pts, z.1 ∈ μ := by
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero (n := Q.countOn μ) fun e => by
      simpa [e] using hodd μ hμ)
    exact ⟨z, Finset.mem_filter.1 hz⟩
  have hQc : Q.IsConnected := hQR.isConnected_of_indecomposable ⟨z, hzp⟩
    fun u u' hu _ hadd => hvv.eq_zero_or_eq_zero hprim hu fun s hs U hU =>
      (hadd s hs U hU).trans (coord_ofVector hK hv hs hU)
  obtain ⟨F, hF, hone⟩ := hM.isBoundaryEdge μ hμ z.1 hzμ
  refine ⟨⟨(hQc.isAcyclic_iff_eulerChar_eq_one hK
    ⟨F, z, isIncidence_of_mem_trianglesAt hzp hF, hone⟩).2 ?_, hodd,
    fun μ hμ hU => (hon μ hμ).trans (hL.1.single μ hμ hU)⟩, hQc⟩
  rw [← hχ]
  have hpts : Q.pts.card = P.pts.card := by
    rw [card_pts_eq_sum_count, card_pts_eq_sum_count]
    exact Finset.sum_congr rfl hcount
  have harcs : Q.arcs.card = P.arcs.card := by
    have e₁ := two_mul_card_arcs Q
    have e₂ := two_mul_card_arcs P
    rw [Finset.sum_congr rfl fun e he => by rw [hcount e he]] at e₁
    omega
  rw [eulerChar, eulerChar, hpts, harcs]
  refine congrArg _ (Finset.sum_congr rfl fun s hs => congrArg Nat.cast ?_)
  rw [hQR.card_curvesIn hs, hR.card_curvesIn hs]
  exact Finset.sum_congr rfl fun U hU => coord_ofVector hK hv hs hU

end Canon.TetraComplex
