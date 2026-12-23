import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Normal

/-!
# The reduced pattern of admissible coordinates

Admissible coordinates leave on each edge equally many points from every tetrahedron at it. In a
triangle the arcs round a corner join the points at equal distances from that corner. The pattern
so drawn is reduced, since the copies of the discs label its points compatibly with the arcs, and
its coordinates are the given ones.

## Main definitions

* `Canon.TetraComplex.edgeWeight`: the points that admissible coordinates leave on an edge.
* `Canon.TetraComplex.reflectPartner`: the other end of an arc, computed from those numbers.
* `Canon.TetraComplex.ofVector`: the pattern of admissible coordinates.
-/

namespace Canon.TetraComplex

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {v : Finset V → Finset V → ℕ}

variable (K) in
/-- The number of points that coordinates leave on an edge. -/
def edgeWeight (v : Finset V → Finset V → ℕ) (e : Finset V) : ℕ :=
  (K.tetsAt e).sup fun s => crossing v s e

/-- The points on a side of a face are the arcs round its two ends. -/
theorem crossing_eq_arcCount_add (v : Finset V → Finset V → ℕ) (s : Finset V) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    crossing v s {a, b} = arcCount v s {a, b, c} a + arcCount v s {a, b, c} b := by
  have h₁ := crossing_add_crossing v s hab hac hbc
  have h₂ := crossing_add_crossing v s hab.symm hbc hac
  rw [Finset.pair_comm b a, Finset.insert_comm b a {c}] at h₂
  omega

/-- Admissible coordinates leave equally many points on an edge from every tetrahedron at it. -/
theorem IsAdmissible.crossing_eq (hK : K.IsPseudoManifold) (hv : K.IsAdmissible v)
    {s t e : Finset V} (hs : s ∈ K.tetsAt e) (ht : t ∈ K.tetsAt e) (he : e.card = 2) :
    crossing v t e = crossing v s e := by
  classical
  obtain ⟨hs', hes⟩ := Finset.mem_filter.1 hs
  have h := hK.star_connected e (K.mem_edges.2 ⟨s, hs', hes, he⟩)
    (fun u => if crossing v u e = crossing v s e then 1 else 0) ?_ s hs t ht
  · simpa using h
  intro F hF u hu w hw
  obtain ⟨hF', heF⟩ := Finset.mem_filter.1 hF
  obtain ⟨hu', hFu⟩ := Finset.mem_filter.1 hu
  obtain ⟨hw', hFw⟩ := Finset.mem_filter.1 hw
  suffices crossing v u e = crossing v w e by simp only [this]
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he
  have hF3 : F.card = 3 := let ⟨_, _, _, h⟩ := K.mem_triangles.1 hF'; h
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (show (F \ {a, b}).card = 1 by
    rw [Finset.card_sdiff_of_subset heF, hF3, Finset.card_pair hab])
  obtain rfl : F = {a, b, c} := by
    rw [← Finset.union_sdiff_of_subset heF, hc]
    ext x
    simp
  have hc' : c ∈ ({a, b, c} : Finset V) \ {a, b} := by rw [hc]; simp
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc'
  rw [crossing_eq_arcCount_add v u hab (Ne.symm hc'.2.1) (Ne.symm hc'.2.2),
    crossing_eq_arcCount_add v w hab (Ne.symm hc'.2.1) (Ne.symm hc'.2.2),
    hv.matching u hu' w hw' _ hF3 hFu hFw a (by simp),
    hv.matching u hu' w hw' _ hF3 hFu hFw b (by simp)]

/-- The points on an edge, counted in any tetrahedron at it. -/
theorem IsAdmissible.edgeWeight_eq (hK : K.IsPseudoManifold) (hv : K.IsAdmissible v)
    {s e : Finset V} (hs : s ∈ K.tets) (hes : e ⊆ s) (he : e.card = 2) :
    K.edgeWeight v e = crossing v s e := by
  have hs' : s ∈ K.tetsAt e := Finset.mem_filter.2 ⟨hs, hes⟩
  exact le_antisymm (Finset.sup_le fun t ht => (hv.crossing_eq hK hs' ht he).le)
    (Finset.le_sup (f := fun t => crossing v t e) hs')

/-- The arcs round the corner `p` of a triangle on `p`, `q`, `r` with `w` points on the edges. -/
def cornerArcs (w : Finset V → ℕ) (p q r : V) : ℕ := (w {p, q} + w {p, r} - w {q, r}) / 2

/-- The point at a distance from the end `p` of the edge to `r`. -/
def placeFrom (w : Finset V → ℕ) (p r : V) (k : ℤ) : Finset V × ℤ :=
  ({p, r}, if p < r then k else (w {p, r} : ℤ) - 1 - k)

/-- The other end of an arc, when arcs round each corner join points at equal distances from it. -/
def reflectPartner (w : Finset V → ℕ) (F : Finset V) (x : Finset V × ℤ) : Finset V × ℤ :=
  if h : x.1.Nonempty ∧ (F \ x.1).Nonempty then
    if x.2 < cornerArcs w (x.1.min' h.1) (x.1.max' h.1) ((F \ x.1).min' h.2) then
      placeFrom w (x.1.min' h.1) ((F \ x.1).min' h.2) x.2
    else placeFrom w (x.1.max' h.1) ((F \ x.1).min' h.2) ((w x.1 : ℤ) - 1 - x.2)
  else x

/-- The other end on an edge given by its ends and the opposite corner. -/
theorem reflectPartner_eq (w : Finset V → ℕ) {p q r : V} (hpq : p < q) (hrp : r ≠ p) (hrq : r ≠ q)
    (i : ℤ) : reflectPartner w {p, q, r} ({p, q}, i) =
      if i < cornerArcs w p q r then placeFrom w p r i
      else placeFrom w q r ((w {p, q} : ℤ) - 1 - i) := by
  have hsdiff : ({p, q, r} : Finset V) \ {p, q} = {r} := by
    ext x
    by_cases hxr : x = r <;> by_cases hxp : x = p <;> by_cases hxq : x = q <;> simp_all
  have hne : ({p, q} : Finset V).Nonempty := by simp
  have hmin : ({p, q} : Finset V).min' hne = p :=
    le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ (by simp [hpq.le]))
  have hmax : ({p, q} : Finset V).max' hne = q :=
    le_antisymm (Finset.max'_le _ _ _ (by simp [hpq.le])) (Finset.le_max' _ _ (by simp))
  simp only [reflectPartner, hsdiff, hne, Finset.singleton_nonempty, and_self, dite_true, hmin,
    hmax, Finset.min'_singleton]

/-- Three vertices in increasing order. -/
theorem exists_three {F : Finset V} (hF : F.card = 3) :
    ∃ a b c : V, a < b ∧ b < c ∧ F = {a, b, c} := by
  refine ⟨F.orderEmbOfFin hF 0, F.orderEmbOfFin hF 1, F.orderEmbOfFin hF 2,
    (F.orderEmbOfFin hF).strictMono (by decide), (F.orderEmbOfFin hF).strictMono (by decide),
    Finset.ext fun x => ?_⟩
  have hx : x ∈ F ↔ ∃ i, F.orderEmbOfFin hF i = x := by
    rw [← Set.mem_range, Finset.range_orderEmbOfFin, Finset.mem_coe]
  simp [hx, Fin.exists_fin_succ, eq_comm]

/-- The arcs of admissible coordinates on a triangle, round its three corners. -/
theorem IsAdmissible.exists_arcs (hK : K.IsPseudoManifold) (hv : K.IsAdmissible v) {a b c : V}
    (hab : a < b) (hbc : b < c) (hF : ({a, b, c} : Finset V) ∈ K.triangles) :
    ∃ A B C : ℕ,
      cornerArcs (K.edgeWeight v) a b c = A ∧ cornerArcs (K.edgeWeight v) a c b = A ∧
      cornerArcs (K.edgeWeight v) b c a = B ∧
      K.edgeWeight v {a, b} = A + B ∧ K.edgeWeight v {b, c} = B + C ∧
      K.edgeWeight v {a, c} = A + C := by
  obtain ⟨s, hs, hFs, -⟩ := K.mem_triangles.1 hF
  have hac := hab.trans hbc
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hFs
  have e₁ := hv.edgeWeight_eq hK hs (by simp [Finset.insert_subset_iff, hFs] : {a, b} ⊆ s)
    (Finset.card_pair hab.ne)
  have e₂ := hv.edgeWeight_eq hK hs (by simp [Finset.insert_subset_iff, hFs] : {b, c} ⊆ s)
    (Finset.card_pair hbc.ne)
  have e₃ := hv.edgeWeight_eq hK hs (by simp [Finset.insert_subset_iff, hFs] : {a, c} ⊆ s)
    (Finset.card_pair hac.ne)
  have h₁ := crossing_add_crossing v s hab.ne hac.ne hbc.ne
  have h₂ := crossing_add_crossing v s hab.ne' hbc.ne hac.ne
  have h₃ := crossing_add_crossing v s hac.ne' hbc.ne' hab.ne
  simp only [cornerArcs, Finset.pair_comm b a, Finset.pair_comm c b, Finset.pair_comm c a,
    e₁, e₂, e₃] at *
  exact ⟨arcCount v s {a, b, c} a, arcCount v s {b, a, c} b, arcCount v s {c, a, b} c,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The place of a point along the rim, as one integer. -/
def rimPlace (w : Finset V → ℕ) (a b c : V) (x : Finset V × ℤ) : ℤ :=
  if x.1 = {a, b} then x.2 else if x.1 = {b, c} then (w {a, b} : ℤ) + x.2
    else (w {a, b} : ℤ) + w {b, c} + ((w {a, c} : ℤ) - 1 - x.2)

/-- Reflection in the three blocks of the rim. -/
def reflect (A B C t : ℤ) : ℤ :=
  if t < A ∨ A + 2 * B + C + C ≤ t then 2 * A + 2 * B + 2 * C - 1 - t
  else if t < A + 2 * B then 2 * A + 2 * B - 1 - t
  else 2 * A + 4 * B + 2 * C - 1 - t

/-- Two reflected pairs do not interleave. -/
theorem reflect_noncrossing {A B C t u : ℤ} (hB : 0 ≤ B) (hC : 0 ≤ C) (h₁ : u ≠ t)
    (h₂ : u ≠ reflect A B C t) :
    (if t < u then (1 : ZMod 2) else 0) + (if reflect A B C t < u then 1 else 0) +
      (if t < reflect A B C u then 1 else 0) +
      (if reflect A B C t < reflect A B C u then 1 else 0) = 0 := by
  unfold reflect at *
  split_ifs at * <;> first | omega | rfl

/-- A point of the drawn pattern, by its edge and range. -/
theorem mem_edgePoints {w : Finset V → ℕ} {x : Finset V × ℤ} :
    x ∈ K.edges.biUnion (fun e => (Finset.range (w e)).image fun k : ℕ => (e, (k : ℤ))) ↔
      x.1 ∈ K.edges ∧ 0 ≤ x.2 ∧ x.2 < w x.1 := by
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨e, he, k, hk, rfl⟩
    exact ⟨he, by simp, by simpa using hk⟩
  · rintro ⟨he, h₀, h₁⟩
    exact ⟨x.1, he, x.2.toNat, by omega, Prod.ext rfl (by simp [h₀])⟩

/-- The edge and range conditions of a point on a triangle. -/
def IsOnRim (w : Finset V → ℕ) (a b c : V) (x : Finset V × ℤ) : Prop :=
  (x.1 = {a, b} ∨ x.1 = {b, c} ∨ x.1 = {a, c}) ∧ 0 ≤ x.2 ∧ x.2 < w x.1

/-- On a triangle the other end is on the rim, at the reflected place, and places are faithful. -/
theorem IsAdmissible.reflectPartner_spec (hK : K.IsPseudoManifold) (hv : K.IsAdmissible v)
    {a b c : V} (hab : a < b) (hbc : b < c) (hF : ({a, b, c} : Finset V) ∈ K.triangles) :
    ∃ A B C : ℤ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ ∀ x, IsOnRim (K.edgeWeight v) a b c x →
      0 ≤ rimPlace (K.edgeWeight v) a b c x ∧
      rimPlace (K.edgeWeight v) a b c x < 2 * A + 2 * B + 2 * C ∧
      IsOnRim (K.edgeWeight v) a b c (reflectPartner (K.edgeWeight v) {a, b, c} x) ∧
      rimPlace (K.edgeWeight v) a b c (reflectPartner (K.edgeWeight v) {a, b, c} x) =
        reflect A B C (rimPlace (K.edgeWeight v) a b c x) ∧
      ∀ z, IsOnRim (K.edgeWeight v) a b c z →
        (rimPlace (K.edgeWeight v) a b c x = rimPlace (K.edgeWeight v) a b c z → x = z) ∧
        (rimKey {a, b, c} x < rimKey {a, b, c} z ↔
          rimPlace (K.edgeWeight v) a b c x < rimPlace (K.edgeWeight v) a b c z) := by
  have hac := hab.trans hbc
  obtain ⟨A, B, C, hA, hA', hB, hwab, hwbc, hwac⟩ := hv.exists_arcs hK hab hbc hF
  refine ⟨A, B, C, by simp, by simp, by simp, ?_⟩
  have ne₁ : ({b, c} : Finset V) ≠ {a, b} := fun e => by
    have : c ∈ ({a, b} : Finset V) := e ▸ by simp
    simp [hac.ne', hbc.ne'] at this
  have ne₂ : ({a, c} : Finset V) ≠ {a, b} := fun e => by
    have : c ∈ ({a, b} : Finset V) := e ▸ by simp
    simp [hac.ne', hbc.ne'] at this
  have ne₃ : ({a, c} : Finset V) ≠ {b, c} := fun e => by
    have : a ∈ ({b, c} : Finset V) := e ▸ by simp
    simp [hab.ne, hac.ne] at this
  have pab : ∀ i : ℤ, reflectPartner (K.edgeWeight v) {a, b, c} ({a, b}, i) =
      if i < A then ({a, c}, i) else ({b, c}, (A : ℤ) + B - 1 - i) := by
    intro i
    rw [reflectPartner_eq _ hab hac.ne' hbc.ne', hA, hwab]
    simp [placeFrom, hac, hbc]
  have pbc : ∀ i : ℤ, reflectPartner (K.edgeWeight v) {a, b, c} ({b, c}, i) =
      if i < B then ({a, b}, (A : ℤ) + B - 1 - i) else ({a, c}, (A : ℤ) + C - 1 -
        ((B : ℤ) + C - 1 - i)) := by
    intro i
    rw [show ({a, b, c} : Finset V) = {b, c, a} by ext x; simp; tauto,
      reflectPartner_eq _ hbc hab.ne hac.ne, hB, hwbc]
    simp only [placeFrom, hab.not_gt, hac.not_gt, if_false, Finset.pair_comm b a,
      Finset.pair_comm c a, hwab, hwac]
    split_ifs <;> simp
  have pac : ∀ i : ℤ, reflectPartner (K.edgeWeight v) {a, b, c} ({a, c}, i) =
      if i < A then ({a, b}, i) else ({b, c}, (B : ℤ) + C - 1 - ((A : ℤ) + C - 1 - i)) := by
    intro i
    rw [show ({a, b, c} : Finset V) = {a, c, b} by ext x; simp; tauto,
      reflectPartner_eq _ hac hab.ne' hbc.ne, hA', hwac]
    simp only [placeFrom, hab, hbc.not_gt, if_true, if_false, Finset.pair_comm c b, hwbc]
    split_ifs <;> simp
  have key : ∀ c' : Finset V × ℤ, (c'.1 = {a, b} → rimKey {a, b, c} c' = toLex (0, c'.2)) ∧
      (c'.1 = {b, c} → rimKey {a, b, c} c' = toLex (1, c'.2)) ∧
      (c'.1 = {a, c} → rimKey {a, b, c} c' = toLex (2, -c'.2)) := by
    intro c'
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      simp [rimKey, h, hab.ne, hac.ne, hbc.ne, hab.ne', hac.ne', hbc.ne', hab.le, hac.le, hbc.le,
        hab.not_ge, hac.not_ge, hbc.not_ge]
  rintro ⟨e, i⟩ ⟨he, hi₀, hi₁⟩
  rcases he with rfl | rfl | rfl <;> simp only [hwab, hwbc, hwac, Nat.cast_add] at hi₁ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | (simp [rimPlace, ne₁, ne₂, ne₃, hwab, hwbc, hwac]; omega)
    | (rintro ⟨e', j⟩ ⟨he', hj₀, hj₁⟩
       rcases he' with rfl | rfl | rfl <;>
         simp only [hwab, hwbc, hwac, Nat.cast_add] at hj₁ <;>
         refine ⟨?_, ?_⟩ <;>
         simp [rimPlace, ne₁, ne₂, ne₃, ne₁.symm, ne₂.symm, ne₃.symm, hwab, hwbc, hwac,
           (key _).1, (key _).2.1, (key _).2.2, Prod.Lex.lt_iff] <;> omega)
    | (simp only [pab, pbc, pac, IsOnRim, rimPlace, reflect, ne₁, ne₂, ne₃, if_true, if_false]
       split_ifs <;>
         simp [ne₁, ne₂, ne₃, ne₁.symm, ne₂.symm, ne₃.symm, hwab, hwbc, hwac] at * <;> omega)

/-- A point over a triangle lies on its rim. -/
theorem isOnRim_of_subset {w : Finset V → ℕ} {a b c : V} (hab : a < b) (hbc : b < c)
    {x : Finset V × ℤ} (hx : x.1 ∈ K.edges ∧ 0 ≤ x.2 ∧ x.2 < w x.1)
    (hsub : x.1 ⊆ {a, b, c}) : IsOnRim w a b c x :=
  ⟨(Pattern.subset_three_iff hab.ne (hab.trans hbc).ne hbc.ne
    (let ⟨_, _, _, h⟩ := K.mem_edges.1 hx.1; h)).1 hsub, hx.2⟩

/-- A point of a rim is over the triangle. -/
theorem mem_of_isOnRim {w : Finset V → ℕ} {a b c : V} (hab : a < b) (hbc : b < c)
    (hF : ({a, b, c} : Finset V) ∈ K.triangles) {x : Finset V × ℤ} (hx : IsOnRim w a b c x) :
    (x.1 ∈ K.edges ∧ 0 ≤ x.2 ∧ x.2 < w x.1) ∧ x.1 ⊆ {a, b, c} := by
  obtain ⟨s, hs, hFs, -⟩ := K.mem_triangles.1 hF
  have hsub : x.1 ⊆ {a, b, c} := by
    rcases hx.1 with h | h | h <;> simp [h, Finset.insert_subset_iff]
  refine ⟨⟨K.mem_edges.2 ⟨s, hs, hsub.trans hFs, ?_⟩, hx.2⟩, hsub⟩
  rcases hx.1 with h | h | h <;> rw [h]
  exacts [Finset.card_pair hab.ne, Finset.card_pair hbc.ne, Finset.card_pair (hab.trans hbc).ne]

/-- The pattern of admissible coordinates: on each edge the places from zero up, in each triangle
the arcs round a corner at equal distances from it. -/
def ofVector (hK : K.IsPseudoManifold) (hv : K.IsAdmissible v) : K.Pattern where
  pts := K.edges.biUnion fun e =>
    (Finset.range (K.edgeWeight v e)).image fun k : ℕ => (e, (k : ℤ))
  partner := reflectPartner (K.edgeWeight v)
  mem_edges x hx := (mem_edgePoints.1 hx).1
  partner_mem F hF x hx hxF := by
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_three (card_of_mem_triangles hF)
    obtain ⟨A, B, C, -, -, -, h⟩ := hv.reflectPartner_spec hK hab hbc hF
    exact mem_edgePoints.2
      (mem_of_isOnRim hab hbc hF (h x (isOnRim_of_subset hab hbc
        (mem_edgePoints.1 hx) hxF)).2.2.1).1
  partner_subset F hF x hx hxF := by
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_three (card_of_mem_triangles hF)
    obtain ⟨A, B, C, -, -, -, h⟩ := hv.reflectPartner_spec hK hab hbc hF
    exact (mem_of_isOnRim hab hbc hF
      (h x (isOnRim_of_subset hab hbc (mem_edgePoints.1 hx) hxF)).2.2.1).2
  partner_partner F hF x hx hxF := by
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_three (card_of_mem_triangles hF)
    obtain ⟨A, B, C, hA, hB, hC, h⟩ := hv.reflectPartner_spec hK hab hbc hF
    have hr := isOnRim_of_subset hab hbc (mem_edgePoints.1 hx) hxF
    obtain ⟨h₀, h₁, hy, hxy, hinj⟩ := h x hr
    obtain ⟨-, -, hz, hyz, -⟩ := h _ hy
    refine ((hinj _ hz).1 ?_).symm
    rw [hyz, hxy]
    simp only [reflect]
    split_ifs <;> omega
  partner_ne F hF x hx hxF := by
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_three (card_of_mem_triangles hF)
    obtain ⟨A, B, C, hA, hB, hC, h⟩ := hv.reflectPartner_spec hK hab hbc hF
    obtain ⟨h₀, h₁, hy, hxy, -⟩ := h x (isOnRim_of_subset hab hbc (mem_edgePoints.1 hx) hxF)
    intro e
    rw [e] at hxy
    simp only [reflect] at hxy
    split_ifs at hxy <;> omega
  noncrossing F hF x hx hxF z hz hzF hzx hzy := by
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_three (card_of_mem_triangles hF)
    obtain ⟨A, B, C, hA, hB, hC, h⟩ := hv.reflectPartner_spec hK hab hbc hF
    obtain ⟨h₀, h₁, hy, hxy, hkx⟩ := h x (isOnRim_of_subset hab hbc (mem_edgePoints.1 hx) hxF)
    obtain ⟨g₀, g₁, hw, hzw, hkz⟩ := h z (isOnRim_of_subset hab hbc (mem_edgePoints.1 hz) hzF)
    obtain ⟨-, -, -, -, hky⟩ := h _ hy
    have hr := isOnRim_of_subset hab hbc (mem_edgePoints.1 hz) hzF
    simp only [before, (hkx z hr).2, (hky z hr).2, (hkx _ hw).2, (hky _ hw).2, hxy, hzw]
    refine reflect_noncrossing hB hC (fun e => hzx ((hkx z hr).1 e.symm).symm)
      fun e => hzy ((hky z hr).1 (by rw [hxy, e])).symm

/-- The pattern of admissible coordinates has the prescribed points on every edge. -/
theorem count_ofVector (hK : K.IsPseudoManifold) (hv : K.IsAdmissible v) {e : Finset V}
    (he : e ∈ K.edges) : (ofVector hK hv).count e = K.edgeWeight v e := by
  rw [← Finset.card_range (K.edgeWeight v e)]
  refine Finset.card_bij' (fun x _ => x.2.toNat) (fun k _ => (e, (k : ℤ))) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx', hxe⟩ := Finset.mem_filter.1 hx
    have := mem_edgePoints.1 hx'
    rw [hxe] at this
    exact Finset.mem_range.2 (by omega)
  · intro k hk
    exact Finset.mem_filter.2 ⟨mem_edgePoints.2 ⟨he, by simp, by simpa using hk⟩, rfl⟩
  · intro x hx
    obtain ⟨hx', hxe⟩ := Finset.mem_filter.1 hx
    exact Prod.ext hxe.symm (by simp [(mem_edgePoints.1 hx').2.1])
  · simp

/-- The part of the quadrilaterals present in a tetrahedron. -/
def quadPart (v : Finset V → Finset V → ℕ) (s : Finset V) : Finset V :=
  {U ∈ discParts s | U.card = 2 ∧ v s U ≠ 0}.biUnion id

/-- The number of quadrilaterals in a tetrahedron. -/
def quadCount (v : Finset V → Finset V → ℕ) (s : Finset V) : ℕ :=
  ∑ U ∈ discParts s with U.card = 2, v s U

/-- A sum over parts splits into the corners and the quadrilateral present. -/
theorem IsAdmissible.sum_discParts (hv : K.IsAdmissible v) {s : Finset V} (hs : s ∈ K.tets)
    (p : Finset V → Prop) [DecidablePred p] :
    ∑ U ∈ discParts s with p U, v s U =
      (∑ u ∈ s with p {u}, v s {u}) + if p (quadPart v s) then quadCount v s else 0 := by
  classical
  have split : ∀ U ∈ discParts s, ¬ U.card = 2 → U.card = 1 := by
    intro U hU h
    rcases (Finset.mem_filter.1 hU).2 with h' | h'
    exacts [h', absurd h'.1 h]
  rw [← Finset.sum_filter_add_sum_filter_not {U ∈ discParts s | p U} (fun U => U.card = 2),
    add_comm, Finset.filter_filter, Finset.filter_filter]
  congr 1
  · refine (Finset.sum_bij (fun u _ => ({u} : Finset V)) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro u hu
      obtain ⟨hu, hp⟩ := Finset.mem_filter.1 hu
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        (Finset.singleton_subset_iff.2 hu), Or.inl rfl⟩, hp, by simp⟩
    · intro u _ u' _ h
      exact Finset.singleton_injective h
    · intro U hU
      obtain ⟨hU, hp, h2⟩ := Finset.mem_filter.1 hU
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 (split U hU h2)
      exact ⟨u, Finset.mem_filter.2 ⟨Finset.singleton_subset_iff.1
        (Finset.mem_powerset.1 (Finset.mem_filter.1 hU).1), hp⟩, rfl⟩
  · by_cases hall : ∀ U ∈ discParts s, U.card = 2 → v s U = 0
    · rw [quadCount, Finset.sum_eq_zero, Finset.sum_eq_zero, ite_self] <;>
        intro U hU <;> simp only [Finset.mem_filter] at hU
      exacts [hall U hU.1 hU.2, hall U hU.1 hU.2.2]
    · push Not at hall
      obtain ⟨U, hU, hU2, hne⟩ := hall
      have huniq : ∀ W ∈ discParts s, W.card = 2 → W ≠ U → v s W = 0 := fun W hW hW2 hWU => by
        by_contra hW0
        exact hWU (hv.quad s hs W hW U hU hW2 hU2 hW0 hne)
      have hq : quadPart v s = U := by
        rw [quadPart, show {W ∈ discParts s | W.card = 2 ∧ v s W ≠ 0} = {U} by
          refine Finset.eq_singleton_iff_unique_mem.2
            ⟨Finset.mem_filter.2 ⟨hU, hU2, hne⟩, fun W hW => ?_⟩
          by_contra hWU
          obtain ⟨hW, hW2, hW0⟩ := Finset.mem_filter.1 hW
          exact hW0 (huniq W hW hW2 hWU)]
        simp
      have hc : quadCount v s = v s U := Finset.sum_eq_single U
        (fun W hW hWU => huniq W (Finset.mem_filter.1 hW).1 (Finset.mem_filter.1 hW).2 hWU)
        (fun h => absurd (Finset.mem_filter.2 ⟨hU, hU2⟩) h)
      rw [hq, hc]
      split_ifs with hp
      · exact Finset.sum_eq_single U
          (fun W hW hWU => huniq W (Finset.mem_filter.1 hW).1 (Finset.mem_filter.1 hW).2.2 hWU)
          (fun h => absurd (Finset.mem_filter.2 ⟨hU, hp, hU2⟩) h)
      · refine Finset.sum_eq_zero fun W hW => ?_
        obtain ⟨hW, hpW, hW2⟩ := Finset.mem_filter.1 hW
        exact huniq W hW hW2 fun e => hp (e ▸ hpW)

/-- The points on an edge of a tetrahedron: corners at its ends, and the quadrilateral. -/
theorem IsAdmissible.crossing_pair (hv : K.IsAdmissible v) {s : Finset V} (hs : s ∈ K.tets)
    {p q : V} (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q) :
    crossing v s {p, q} = v s {p} + v s {q} +
      if (p ∈ quadPart v s ↔ q ∈ quadPart v s) then 0 else quadCount v s := by
  rw [crossing, hv.sum_discParts hs,
    show {u ∈ s | (({u} : Finset V) ∩ {p, q}).card = 1} = {p, q} by
      ext u
      by_cases h : u ∈ ({p, q} : Finset V)
      · simp [Finset.singleton_inter_of_mem h, h]
        rcases Finset.mem_insert.1 h with rfl | h'
        · exact hp
        · rw [Finset.mem_singleton.1 h']; exact hq
      · simp [Finset.singleton_inter_of_notMem h, h],
    Finset.sum_pair hpq]
  simp only [card_inter_pair_eq_one hpq, ite_not]

/-- Which copy of a disc passes through a point, given by its distance from the end `p`. -/
def layer (v : Finset V → Finset V → ℕ) (w : Finset V → ℕ) (s : Finset V) (p q : V) (k : ℤ) :
    Finset V × ℤ :=
  if k < v s {p} then ({p}, k)
  else if (w {p, q} : ℤ) - 1 - k < v s {q} then ({q}, (w {p, q} : ℤ) - 1 - k)
  else (∅, if p ∈ quadPart v s then k - v s {p} else (w {p, q} : ℤ) - 1 - k - v s {q})

/-- The copy does not depend on the end from which the distance is read. -/
theorem IsAdmissible.layer_comm (hK : K.IsPseudoManifold) (hv : K.IsAdmissible v) {s : Finset V}
    (hs : s ∈ K.tets) {p q : V} (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q) {k : ℤ} :
    layer v (K.edgeWeight v) s q p ((K.edgeWeight v {p, q} : ℤ) - 1 - k) =
      layer v (K.edgeWeight v) s p q k := by
  have hw := (hv.edgeWeight_eq hK hs (by simp [Finset.insert_subset_iff, hp, hq])
    (Finset.card_pair hpq)).trans (hv.crossing_pair hs hp hq hpq)
  simp only [layer, Finset.pair_comm q p, sub_sub_cancel]
  by_cases hpU : p ∈ quadPart v s <;> by_cases hqU : q ∈ quadPart v s <;>
    simp only [hpU, hqU, iff_true, iff_false, if_true, if_false, not_true] at hw ⊢ <;>
    split_ifs <;> first | rfl | omega

/-- An arc round a corner stays in one copy. -/
theorem IsAdmissible.layer_eq_layer (hK : K.IsPseudoManifold) (hv : K.IsAdmissible v)
    {s : Finset V} (hs : s ∈ K.tets) {a b c : V} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {k : ℤ}
    (hk' : k < cornerArcs (K.edgeWeight v) a b c) :
    layer v (K.edgeWeight v) s a b k = layer v (K.edgeWeight v) s a c k := by
  have hsub : ∀ {x y : V}, x ∈ s → y ∈ s → ({x, y} : Finset V) ⊆ s := fun hx hy => by
    simp [Finset.insert_subset_iff, hx, hy]
  have e₁ := hv.edgeWeight_eq hK hs (hsub ha hb) (Finset.card_pair hab)
  have e₂ := hv.edgeWeight_eq hK hs (hsub ha hc) (Finset.card_pair hac)
  have e₃ := hv.edgeWeight_eq hK hs (hsub hb hc) (Finset.card_pair hbc)
  simp only [cornerArcs, e₁, e₂, e₃] at hk'
  simp only [layer, e₁, e₂]
  rw [hv.crossing_pair hs ha hb hab, hv.crossing_pair hs ha hc hac,
    hv.crossing_pair hs hb hc hbc] at *
  by_cases hU : a ∈ quadPart v s <;> by_cases hU' : b ∈ quadPart v s <;>
    by_cases hU'' : c ∈ quadPart v s <;>
    simp only [hU, hU', hU'', iff_true, iff_false, if_true, if_false, not_true,
      Nat.cast_add, Nat.cast_zero] at hk' ⊢ <;>
    split_ifs <;> first | rfl | omega | (refine Prod.ext rfl ?_; simp; omega)

/-- The copy at a point, read from the lower end of its edge. -/
def pointLayer (v : Finset V → Finset V → ℕ) (w : Finset V → ℕ) (s : Finset V)
    (x : Finset V × ℤ) : Finset V × ℤ :=
  if h : x.1.Nonempty then layer v w s (x.1.min' h) (x.1.max' h) x.2 else x

/-- The copy at a point placed by its distance from either end. -/
theorem IsAdmissible.pointLayer_placeFrom (hK : K.IsPseudoManifold) (hv : K.IsAdmissible v)
    {s : Finset V} (hs : s ∈ K.tets) {p r : V} (hp : p ∈ s) (hr : r ∈ s) (hpr : p ≠ r) (k : ℤ) :
    pointLayer v (K.edgeWeight v) s (placeFrom (K.edgeWeight v) p r k) =
      layer v (K.edgeWeight v) s p r k := by
  have hne : ({p, r} : Finset V).Nonempty := by simp
  rcases hpr.lt_or_gt with h | h
  · have hmin : ({p, r} : Finset V).min' hne = p :=
      le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ (by simp [h.le]))
    have hmax : ({p, r} : Finset V).max' hne = r :=
      le_antisymm (Finset.max'_le _ _ _ (by simp [h.le])) (Finset.le_max' _ _ (by simp))
    simp [pointLayer, placeFrom, h, hmin, hmax]
  · have hmin : ({p, r} : Finset V).min' hne = r :=
      le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ (by simp [h.le]))
    have hmax : ({p, r} : Finset V).max' hne = p :=
      le_antisymm (Finset.max'_le _ _ _ (by simp [h.le])) (Finset.le_max' _ _ (by simp))
    simp only [pointLayer, placeFrom, h.not_gt, if_false, hne, dite_true, hmin, hmax]
    exact hv.layer_comm hK hs hp hr hpr

/-- Every arc stays in one copy. -/
theorem IsAdmissible.pointLayer_partner (hK : K.IsPseudoManifold) (hv : K.IsAdmissible v)
    {s F : Finset V} (hs : s ∈ K.tets) {x : Finset V × ℤ}
    (hi : (ofVector hK hv).IsIncidence F x) (hFs : F ⊆ s) :
    pointLayer v (K.edgeWeight v) s ((ofVector hK hv).partner F x) =
      pointLayer v (K.edgeWeight v) s x := by
  obtain ⟨e, i⟩ := x
  obtain ⟨hF, hx, he⟩ := hi
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 ((ofVector hK hv).card_fst hx)
  wlog hlt : p < q generalizing p q
  · rw [Finset.pair_comm p q] at hx he ⊢
    exact this q p hpq.symm hx he ((not_lt.1 hlt).lt_of_ne hpq.symm)
  obtain ⟨r, hr⟩ := Finset.card_eq_one.1 (show (F \ {p, q}).card = 1 by
    rw [Finset.card_sdiff_of_subset he, card_of_mem_triangles hF, Finset.card_pair hpq])
  have hr' : r ∈ F \ {p, q} := by rw [hr]; simp
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hr'
  obtain rfl : F = {p, q, r} := by
    rw [← Finset.union_sdiff_of_subset he, hr]
    ext x
    simp
  have hrange := (mem_edgePoints.1 hx).2
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hFs
  have hx₀ : ({p, q}, i) = placeFrom (K.edgeWeight v) p q i := by simp [placeFrom, hlt]
  show pointLayer v _ s (reflectPartner _ _ _) = _
  rw [reflectPartner_eq _ hlt hr'.2.1 hr'.2.2, hx₀,
    hv.pointLayer_placeFrom hK hs hFs.1 hFs.2.1 hpq]
  split_ifs with h
  · rw [hv.pointLayer_placeFrom hK hs hFs.1 hFs.2.2 (Ne.symm hr'.2.1)]
    exact (hv.layer_eq_layer hK hs hFs.1 hFs.2.1 hFs.2.2 hpq (Ne.symm hr'.2.1)
      (Ne.symm hr'.2.2) h).symm
  · rw [hv.pointLayer_placeFrom hK hs hFs.2.1 hFs.2.2 (Ne.symm hr'.2.2),
      ← hv.layer_eq_layer hK hs hFs.2.1 hFs.1 hFs.2.2 hpq.symm (Ne.symm hr'.2.2)
        (Ne.symm hr'.2.1)]
    · exact hv.layer_comm hK hs hFs.1 hFs.2.1 hpq
    · have h₁ := crossing_add_crossing v s hpq (Ne.symm hr'.2.1) (Ne.symm hr'.2.2)
      have h₂ := crossing_add_crossing v s hpq.symm (Ne.symm hr'.2.2) (Ne.symm hr'.2.1)
      have e₁ := hv.edgeWeight_eq hK hs
        (by simp [Finset.insert_subset_iff, hFs] : {p, q} ⊆ s) (Finset.card_pair hpq)
      have e₂ := hv.edgeWeight_eq hK hs
        (by simp [Finset.insert_subset_iff, hFs] : {p, r} ⊆ s) (Finset.card_pair (Ne.symm hr'.2.1))
      have e₃ := hv.edgeWeight_eq hK hs
        (by simp [Finset.insert_subset_iff, hFs] : {q, r} ⊆ s) (Finset.card_pair (Ne.symm hr'.2.2))
      simp only [cornerArcs, Finset.pair_comm q p, e₁, e₂, e₃] at h h₂ hrange ⊢
      omega

/-- The copy is faithful on each edge. -/
theorem pointLayer_inj {w : Finset V → ℕ} {s : Finset V} {x y : Finset V × ℤ}
    (hx : x.1.card = 2) (he : x.1 = y.1) (h : pointLayer v w s x = pointLayer v w s y) :
    x = y := by
  obtain ⟨e, i⟩ := x
  obtain ⟨e', j⟩ := y
  obtain rfl : e = e' := he
  have hne : e.Nonempty := Finset.card_pos.1 (by simp only at hx; omega)
  have hlt : e.min' hne < e.max' hne := e.min'_lt_max'_of_card (by simp only at hx; omega)
  simp only [pointLayer, hne, dite_true, layer] at h
  refine Prod.ext rfl ?_
  have hd : ({e.min' hne} : Finset V) ≠ {e.max' hne} := fun h' =>
    hlt.ne (Finset.singleton_injective h')
  split_ifs at h <;>
    simp [hd, hd.symm, (Finset.singleton_ne_empty _).symm] at h <;>
    simp only <;> omega

/-- The pattern of admissible coordinates is reduced. -/
theorem isReduced_ofVector (hK : K.IsPseudoManifold) (hv : K.IsAdmissible v) :
    (ofVector hK hv).IsReduced := by
  intro s hs x y hxy he
  let C := {z ∈ (ofVector hK hv).ptsIn s |
    pointLayer v (K.edgeWeight v) s z = pointLayer v (K.edgeWeight v) s x}
  have hC : (ofVector hK hv).IsClosedIn s C := by
    refine ⟨fun z hz => (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).1,
      fun z hz => (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).2, fun z hz F hF hFs => ?_⟩
    obtain ⟨hz, hzl⟩ := Finset.mem_filter.1 hz
    exact Finset.mem_filter.2 ⟨Pattern.isClosedIn_ptsIn.partner_mem z hz F hF hFs,
      (hv.pointLayer_partner hK hs
        (Pattern.isIncidence_of_mem_trianglesAt (Finset.mem_filter.1 hz).1 hF) hFs).trans hzl⟩
  have hy := (Finset.mem_filter.1 (hC.curve_subset hs (Finset.mem_filter.2 ⟨x.2, rfl⟩)
    (Pattern.mem_curve.2 ⟨y.2, hxy⟩))).2
  exact Subtype.ext (pointLayer_inj
    ((ofVector hK hv).card_fst (Finset.mem_filter.1 x.2).1) he hy.symm)

/-- The coordinates of the pattern of admissible coordinates are the given ones. -/
theorem coord_ofVector (hK : K.IsPseudoManifold) (hv : K.IsAdmissible v) {s : Finset V}
    (hs : s ∈ K.tets) {U : Finset V} (hU : U ∈ discParts s) :
    (ofVector hK hv).coord s U = v s U :=
  eq_of_crossing_eq (K.card_of_mem s hs)
    (fun _ hU _ hW => (isReduced_ofVector hK hv).coord_quad hs hU hW) (hv.quad s hs)
    (fun e hes he => by
      rw [← (isReduced_ofVector hK hv).count_eq_crossing hs hes he,
        count_ofVector hK hv (K.mem_edges.2 ⟨s, hs, hes, he⟩), hv.edgeWeight_eq hK hs hes he])
    U hU

end Canon.TetraComplex
