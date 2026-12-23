/-
Fans of triangles carried onto convex polygons.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ConvexCycle
import Mathlib.Algebra.BigOperators.Fin

/-!
# Fans carried onto convex polygons

Weights on the vertices are placed in the plane by their combination.  The triangles of an apex
and the sides of a convex polygon, the apex being a corner or the mean of the corners, are carried
bijectively onto the polygon.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.combo`, `weightsOn`, `trianglesSpace`, `sidesFrom`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.bijOn_union`: bijections that meet well glue.
* `LowDimensionalTopology.Tower.Bundle.bijOn_combo_fan`: the fan with an apex inside.
* `LowDimensionalTopology.Tower.Bundle.bijOn_combo_cornerFan`: the fan from a corner.
-/

open Set Jordan LowDimensionalTopology.Tower.Plane

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

attribute [local simp] chordSide_left chordSide_right

/-- Bijections onto two sets glue if the common part is the image of the common part. -/
theorem bijOn_union {α β : Type*} {f : α → β} {A B : Set α} {P Q : Set β} (hA : BijOn f A P)
    (hB : BijOn f B Q) (h : P ∩ Q ⊆ f '' (A ∩ B)) : BijOn f (A ∪ B) (P ∪ Q) := by
  refine hA.union hB ?_
  intro x hx y hy e
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hA.injOn hx hy e
  · obtain ⟨z, hz, hze⟩ := h ⟨hA.mapsTo hx, e ▸ hB.mapsTo hy⟩
    exact (hA.injOn hz.1 hx hze).symm.trans (hB.injOn hz.2 hy (hze.trans e))
  · obtain ⟨z, hz, hze⟩ := h ⟨e ▸ hA.mapsTo hy, hB.mapsTo hx⟩
    exact (hB.injOn hz.2 hx hze).symm.trans (hA.injOn hz.1 hy (hze.trans e))
  · exact hB.injOn hx hy e

/-- The pairs of successive members of a list. -/
def sidesFrom {V : Type*} (l : List V) : List (V × V) :=
  l.zip l.tail

theorem sidesFrom_cons {V : Type*} (a b : V) (l : List V) :
    sidesFrom (a :: b :: l) = (a, b) :: sidesFrom (b :: l) := rfl

theorem fst_mem_of_mem_sidesFrom {V : Type*} {l : List V} {e : V × V} (h : e ∈ sidesFrom l) :
    e.1 ∈ l ∧ e.2 ∈ l :=
  ⟨(List.of_mem_zip h).1, List.mem_of_mem_tail (List.of_mem_zip h).2⟩

/-- Successive members are a sublist, before the members after them. -/
theorem sidesFrom_split {V : Type*} : ∀ {l : List V} {e : V × V}, e ∈ sidesFrom l →
    ∃ l₁ l₂, l = l₁ ++ e.1 :: e.2 :: l₂
  | [], e, h => by simp [sidesFrom] at h
  | [a], e, h => by simp [sidesFrom] at h
  | a :: b :: l, e, h => by
    rw [sidesFrom_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[], l, rfl⟩
    · obtain ⟨l₁, l₂, he⟩ := sidesFrom_split h
      exact ⟨a :: l₁, l₂, by rw [he, List.cons_append]⟩

theorem mem_sidesFrom_append {V : Type*} : ∀ (l₁ : List V) (a b : V) (l₂ : List V),
    (a, b) ∈ sidesFrom (l₁ ++ a :: b :: l₂)
  | [], _, _, _ => List.mem_cons_self
  | [_], _, _, _ => List.mem_cons_of_mem _ List.mem_cons_self
  | _ :: d :: l₁, a, b, l₂ => List.mem_cons_of_mem _ (mem_sidesFrom_append (d :: l₁) a b l₂)

/-- A number that starts non-negative and ends non-positive changes sign at a side. -/
theorem exists_sign_change {V : Type*} (f : V → ℝ) : ∀ {l : List V} {z : V}, l ≠ [] →
    0 ≤ f (l.headD z) → (∃ c ∈ l.tail, f c ≤ 0) →
      ∃ e ∈ sidesFrom l, 0 ≤ f e.1 ∧ f e.2 ≤ 0
  | [], _, h, _, _ => absurd rfl h
  | [a], _, _, _, h => by simp at h
  | a :: b :: l, z, _, ha, ⟨c, hc, hc'⟩ => by
    rw [sidesFrom_cons]
    by_cases hb : f b ≤ 0
    · exact ⟨(a, b), List.mem_cons_self, ha, hb⟩
    obtain ⟨e, he, h⟩ := exists_sign_change f (z := z) (List.cons_ne_nil b l) (not_le.1 hb).le
      (by
        rcases List.mem_cons.1 hc with rfl | hc
        · exact absurd hc' hb
        · exact ⟨c, hc, hc'⟩)
    exact ⟨e, List.mem_cons_of_mem _ he, h⟩

variable {V : Type*} [Fintype V] {p : V → ℂ}

/-- The combination of the places with given weights. -/
def combo (p : V → ℂ) (x : V → ℝ) : ℂ :=
  ∑ v, x v • p v

/-- The weights on a set of vertices. -/
def weightsOn (σ : Finset V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∀ v ∉ σ, x v = 0}

/-- The weights on the sets of a family. -/
def trianglesSpace (K : Set (Finset V)) : Set (V → ℝ) :=
  ⋃ σ ∈ K, weightsOn σ

theorem trianglesSpace_union (K L : Set (Finset V)) :
    trianglesSpace (K ∪ L) = trianglesSpace K ∪ trianglesSpace L :=
  biUnion_union K L _

/-- The signed area of a combination is the combination of the signed areas. -/
theorem chordSide_sum (a b : ℂ) {x : V → ℝ} (hx : ∑ v, x v = 1) :
    chordSide a b (combo p x) = ∑ v, x v * chordSide a b (p v) := by
  simp only [combo, chordSide_eq, Complex.re_sum, Complex.im_sum, Complex.smul_re, Complex.smul_im,
    smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib, mul_left_comm (x _), ← Finset.mul_sum, ← Finset.sum_mul, hx,
    one_mul]

/-- The combination of weights on a set is in the hull of its places. -/
theorem combo_mem_convexHull {σ : Finset V} {x : V → ℝ} (hx : x ∈ weightsOn σ) :
    combo p x ∈ convexHull ℝ (p '' σ) := by
  obtain ⟨h0, h1, hz⟩ := hx
  rw [combo, ← Finset.sum_subset (Finset.subset_univ σ) fun v _ hv => by rw [hz v hv, zero_smul]]
  refine (convex_convexHull ℝ _).sum_mem (fun v _ => h0 v) ?_ fun v hv =>
    subset_convexHull ℝ _ (mem_image_of_mem p hv)
  rwa [Finset.sum_subset (Finset.subset_univ σ) fun v _ hv => hz v hv]

section Fan

variable [DecidableEq V] {v : V} {S : List (V × V)}

/-- The triangles of an apex and sides. -/
def fanTriangles (v : V) (S : List (V × V)) : Set (Finset V) :=
  {σ | ∃ e ∈ S, σ = {v, e.1, e.2}}

theorem sum_weightsOn_triple {a b : V} (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b) {x : V → ℝ}
    (hx : x ∈ weightsOn {v, a, b}) {M : Type*} [AddCommMonoid M] [Module ℝ M] (g : V → M) :
    ∑ u, x u • g u = x v • g v + x a • g a + x b • g b := by
  rw [← Finset.sum_subset (Finset.subset_univ {v, a, b}) fun u _ hu => by
    rw [hx.2.2 u hu, zero_smul], Finset.sum_insert (by simp [hva, hvb]),
    Finset.sum_insert (by simp [hab]), Finset.sum_singleton, ← add_assoc]

/-- **A fan is carried onto a set** if every side has the other ends strictly inside and every
point of the set is in the sector of a side. -/
theorem bijOn_combo_of_sectors {H : Set (ℂ)} (hH : Convex ℝ H) (hv : p v ∈ H) 
    (hpos : ∀ e ∈ S, 0 < chordSide (p v) (p e.1) (p e.2))
    (hends : ∀ e ∈ S, p e.1 ∈ H ∧ p e.2 ∈ H)
    (hstrict : ∀ e ∈ S, ∀ e' ∈ S, ∀ u, u = e'.1 ∨ u = e'.2 → u ≠ e.1 → u ≠ e.2 →
      0 < chordSide (p e.1) (p e.2) (p u))
    (hside : ∀ e ∈ S, ∀ x ∈ H, 0 ≤ chordSide (p e.1) (p e.2) x)
    (hcover : ∀ x ∈ H, ∃ e ∈ S, 0 ≤ chordSide (p v) (p e.1) x ∧ chordSide (p v) (p e.2) x ≤ 0) :
    BijOn (combo p) (trianglesSpace (fanTriangles v S)) H := by
  have hne3 : ∀ e ∈ S, v ≠ e.1 ∧ v ≠ e.2 ∧ e.1 ≠ e.2 := fun e he => by
    have h := hpos e he
    refine ⟨fun e' => ?_, fun e' => ?_, fun e' => ?_⟩ <;>
      (simp [e', chordSide_eq] at h; try linarith)
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun z hz => ?_⟩
  · simp only [trianglesSpace, mem_iUnion₂] at hx
    obtain ⟨_, ⟨e, he, rfl⟩, hx⟩ := hx
    refine convexHull_min ?_ hH (combo_mem_convexHull hx)
    simp [insert_subset_iff, hv, hends e he]
  · simp only [trianglesSpace, mem_iUnion₂] at hx hy
    obtain ⟨_, ⟨e, he, rfl⟩, hx⟩ := hx
    obtain ⟨_, ⟨f, hf, rfl⟩, hy⟩ := hy
    obtain ⟨h1, h2, h3⟩ := hne3 e he
    obtain ⟨g1, g2, g3⟩ := hne3 f hf
    -- the weight at the apex is the least one
    have key : ∀ {e f : V × V} {x y : V → ℝ}, e ∈ S → f ∈ S → x ∈ weightsOn {v, e.1, e.2} →
        y ∈ weightsOn {v, f.1, f.2} → combo p x = combo p y →
          y v ≤ x v ∧ (x v = y v → y ∈ weightsOn {v, e.1, e.2}) := by
      intro e f x y he hf hx hy hxy
      obtain ⟨h1, h2, h3⟩ := hne3 e he
      have hC : 0 < chordSide (p e.1) (p e.2) (p v) := by rw [chordSide_rotate]; exact hpos e he
      have ex : chordSide (p e.1) (p e.2) (combo p x) = x v * chordSide (p e.1) (p e.2) (p v) := by
        rw [chordSide_sum _ _ hx.2.1]
        simp only [← smul_eq_mul]
        rw [sum_weightsOn_triple h1 h2 h3 hx fun u => chordSide (p e.1) (p e.2) (p u)]
        simp
      have hnn : ∀ u, u ≠ v → 0 ≤ y u * chordSide (p e.1) (p e.2) (p u) := fun u hu => by
        by_cases hyu : y u = 0
        · simp [hyu]
        have hu' : u = f.1 ∨ u = f.2 := by
          have : u ∈ ({v, f.1, f.2} : Finset V) := by_contra fun h => hyu (hy.2.2 u h)
          simpa [hu] using this
        refine mul_nonneg (hy.1 u) ?_
        by_cases hu1 : u = e.1
        · simp [hu1]
        by_cases hu2 : u = e.2
        · simp [hu2]
        exact (hstrict e he f hf u hu' hu1 hu2).le
      have ey : chordSide (p e.1) (p e.2) (combo p y) = y v * chordSide (p e.1) (p e.2) (p v) +
          ∑ u ∈ Finset.univ.erase v, y u * chordSide (p e.1) (p e.2) (p u) := by
        rw [chordSide_sum _ _ hy.2.1, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      rw [← hxy, ex] at ey
      have hsum := Finset.sum_nonneg (s := Finset.univ.erase v) fun u hu =>
        hnn u (Finset.ne_of_mem_erase hu)
      refine ⟨le_of_mul_le_mul_right (by linarith) hC, fun e' => ⟨hy.1, hy.2.1, fun u hu => ?_⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      obtain ⟨huv, hu1, hu2⟩ := hu
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun u hu =>
        hnn u (Finset.ne_of_mem_erase hu)).1 (by rw [e'] at ey; linarith) u (by simp [huv])
      by_contra hyu
      have hu' : u = f.1 ∨ u = f.2 := by
        have : u ∈ ({v, f.1, f.2} : Finset V) := by_contra fun h => hyu (hy.2.2 u h)
        simpa [huv] using this
      exact hyu ((mul_eq_zero.1 h0).resolve_right (hstrict e he f hf u hu' hu1 hu2).ne')
    have hle := key he hf hx hy hxy
    have hy' := hle.2 ((key hf he hy hx hxy.symm).1.antisymm hle.1)
    -- in one triangle the weights are read from the signed areas
    have hread : ∀ {z : V → ℝ}, z ∈ weightsOn {v, e.1, e.2} →
        z v * chordSide (p e.1) (p e.2) (p v) = chordSide (p e.1) (p e.2) (combo p z) ∧
        z e.1 * chordSide (p v) (p e.1) (p e.2) = -chordSide (p v) (p e.2) (combo p z) ∧
        z e.2 * chordSide (p v) (p e.1) (p e.2) = chordSide (p v) (p e.1) (combo p z) :=
        fun {z} hz => by
      simp only [chordSide_sum _ _ hz.2.1, ← smul_eq_mul]
      rw [sum_weightsOn_triple h1 h2 h3 hz, sum_weightsOn_triple h1 h2 h3 hz,
        sum_weightsOn_triple h1 h2 h3 hz]
      simp only [smul_eq_mul, chordSide_eq]
      refine ⟨by ring, by ring, by ring⟩
    obtain ⟨x1, x2, x3⟩ := hread hx
    obtain ⟨y1, y2, y3⟩ := hread hy'
    rw [← hxy] at y1 y2 y3
    have hC := hpos e he
    have hC' : chordSide (p e.1) (p e.2) (p v) ≠ 0 := by rw [chordSide_rotate]; exact hC.ne'
    funext u
    by_cases huv : u = v
    · exact huv ▸ mul_right_cancel₀ hC' (x1.trans y1.symm)
    by_cases hu1 : u = e.1
    · exact hu1 ▸ mul_right_cancel₀ hC.ne' (x2.trans y2.symm)
    by_cases hu2 : u = e.2
    · exact hu2 ▸ mul_right_cancel₀ hC.ne' (x3.trans y3.symm)
    rw [hx.2.2 u (by simp [huv, hu1, hu2]), hy'.2.2 u (by simp [huv, hu1, hu2])]
  · obtain ⟨e, he, ha, hb⟩ := hcover z hz
    obtain ⟨h1, h2, h3⟩ := hne3 e he
    have hC := hpos e he
    set C := chordSide (p v) (p e.1) (p e.2) with hCd
    set x : V → ℝ := fun u => if u = v then chordSide (p e.1) (p e.2) z / C else
      if u = e.1 then -chordSide (p v) (p e.2) z / C else
        if u = e.2 then chordSide (p v) (p e.1) z / C else 0 with hx
    have hxv : x v = chordSide (p e.1) (p e.2) z / C := by simp [hx]
    have hx1 : x e.1 = -chordSide (p v) (p e.2) z / C := by simp [hx, h1.symm]
    have hx2 : x e.2 = chordSide (p v) (p e.1) z / C := by simp [hx, h2.symm, h3.symm]
    have hsum : chordSide (p e.1) (p e.2) z + -chordSide (p v) (p e.2) z +
        chordSide (p v) (p e.1) z = C := by
      simp only [hCd, chordSide_eq]; ring
    have hmem : x ∈ weightsOn {v, e.1, e.2} := by
      refine ⟨fun u => ?_, ?_, fun u hu => ?_⟩
      · simp only [hx]
        have := hside e he z hz
        split_ifs <;> first | exact le_rfl | exact div_nonneg (by linarith) hC.le
      · rw [← Finset.sum_subset (Finset.subset_univ {v, e.1, e.2}) fun u _ hu => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu; simp [hx, hu],
          Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]),
          Finset.sum_singleton, hxv, hx1, hx2]
        field_simp
        linarith
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        simp [hx, hu]
    refine ⟨x, mem_iUnion₂.2 ⟨_, ⟨e, he, rfl⟩, hmem⟩, ?_⟩
    rw [combo, sum_weightsOn_triple h1 h2 h3 hmem, hxv, hx1, hx2]
    have hC0 : C ≠ 0 := hC.ne'
    refine Complex.ext ?_ ?_ <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
      field_simp <;> simp only [hCd, chordSide_eq] <;> ring

end Fan

variable [DecidableEq V] {v a : V} {l : List V}

omit [Fintype V] [DecidableEq V] in
/-- A side of a convex polygon has the other corners strictly inside. -/
theorem IsConvexCycle.chordSide_pos_of_side (h : IsConvexCycle p l) {e : V × V}
    (he : e ∈ sidesFrom (l ++ l.take 1)) {u : V} (hu : u ∈ l) (h1 : u ≠ e.1) (h2 : u ≠ e.2) :
    0 < chordSide (p e.1) (p e.2) (p u) := by
  obtain ⟨l₁, l₂, hl⟩ := sidesFrom_split he
  rcases l with _ | ⟨a, l⟩
  · simp at hu
  rcases l₂.eq_nil_or_concat with rfl | ⟨l₃, c, rfl⟩
  · -- the closing side
    obtain ⟨hl', he2⟩ : a :: l = l₁ ++ [e.1] ∧ a = e.2 := by
      have := List.append_inj' (s₁ := a :: l) (t₁ := [a]) (s₂ := l₁ ++ [e.1]) (t₂ := [e.2])
        (by simpa using hl) rfl
      simpa using this
    have hu' : u ∈ l₁ ∧ u ≠ a := by
      rw [hl'] at hu
      simp only [List.mem_append, List.mem_singleton] at hu
      exact ⟨hu.resolve_right h1, he2 ▸ h2⟩
    rw [← chordSide_rotate (p e.1) (p e.2), ← he2]
    refine h _ _ _ ?_
    rcases l₁ with _ | ⟨a', l₁⟩
    · simp at hu'
    obtain ⟨rfl, rfl⟩ : a = a' ∧ l = l₁ ++ [e.1] := by simpa using hl'
    exact (List.Sublist.append (List.singleton_sublist.2
      ((List.mem_cons.1 hu'.1).resolve_left hu'.2)) (List.Sublist.refl [e.1])).cons_cons a
  · obtain ⟨hl', -⟩ := List.append_inj' (s₁ := a :: l) (t₁ := [a])
      (s₂ := l₁ ++ e.1 :: e.2 :: l₃) (t₂ := [c]) (by simpa using hl) rfl
    rw [hl'] at h hu
    simp only [List.mem_append, List.mem_cons] at hu
    rcases hu with hu | rfl | rfl | hu
    · rw [← chordSide_rotate (p e.1) (p e.2), ← chordSide_rotate (p e.2) (p u)]
      exact h _ _ _ ((List.singleton_sublist.2 hu).append
        (((List.nil_sublist l₃).cons_cons e.2).cons_cons e.1))
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact h _ _ _ ((((List.singleton_sublist.2 hu).cons_cons e.2).cons_cons e.1).trans
        (List.sublist_append_right l₁ _))

omit [Fintype V] [DecidableEq V] in
/-- The polygon is on the inner side of each of its sides. -/
theorem IsConvexCycle.chordSide_nonneg_of_side (h : IsConvexCycle p l) {e : V × V}
    (he : e ∈ sidesFrom (l ++ l.take 1)) {x : ℂ} (hx : x ∈ polygonOf p l) :
    0 ≤ chordSide (p e.1) (p e.2) x :=
  polygonOf_subset (convex_nonneg_chordSide _ _) (fun u hu => by
    show 0 ≤ chordSide (p e.1) (p e.2) (p u)
    by_cases h1 : u = e.1
    · simp [h1]
    by_cases h2 : u = e.2
    · simp [h2]
    exact (h.chordSide_pos_of_side he hu h1 h2).le) hx

/-- **A fan with the mean of the corners as apex.** -/
theorem bijOn_combo_fan (h : IsConvexCycle p l) (hnd : l.Nodup) (hlen : 3 ≤ l.length)
    (hp : (l.length : ℝ) • p v = (l.map p).sum) :
    BijOn (combo p) (trianglesSpace (fanTriangles v (sidesFrom (l ++ l.take 1))))
      (polygonOf p l) := by
  obtain ⟨a, b, c, t, rfl⟩ : ∃ a b c t, l = a :: b :: c :: t := by
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp at hlen
    exact ⟨a, b, c, t, rfl⟩
  set l := a :: b :: c :: t with hl
  have hn : (0 : ℝ) < l.length := by positivity
  have hsum : ∀ x y, (l.map fun u => chordSide x y (p u)).sum = l.length * chordSide x y (p v) := by
    intro x y
    have key : ∀ m : List V, (m.map fun u => chordSide x y (p u)).sum =
        (y.re - x.re) * ((m.map p).sum.im - m.length * x.im) -
          (y.im - x.im) * ((m.map p).sum.re - m.length * x.re) := by
      intro m
      induction m with
      | nil => simp
      | cons u m ih =>
        rw [List.map_cons, List.sum_cons, ih]
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
          Complex.add_re, Complex.add_im, chordSide_eq]
        ring
    rw [key, ← hp]
    simp only [chordSide_eq, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have hmem : ∀ e ∈ sidesFrom (l ++ l.take 1), e.1 ∈ l ∧ e.2 ∈ l := fun e he => by
    obtain ⟨h1, h2⟩ := fst_mem_of_mem_sidesFrom he
    simp only [List.mem_append] at h1 h2
    exact ⟨h1.elim id List.mem_of_mem_take, h2.elim id List.mem_of_mem_take⟩
  have hv : p v ∈ polygonOf p l := by
    have : p v = ∑ i : Fin l.length, (l.length : ℝ)⁻¹ • p l[i] := by
      rw [← Finset.smul_sum]
      simp only [Fin.getElem_fin, Fin.sum_univ_fun_getElem, ← hp, inv_smul_smul₀ hn.ne']
    rw [this]
    exact (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) (by simp)
      fun i _ => mem_hullOf (List.getElem_mem _)
  refine bijOn_combo_of_sectors (convex_convexHull ℝ _) hv ?_
    (fun e he => ⟨mem_hullOf (hmem e he).1, mem_hullOf (hmem e he).2⟩)
    (fun e he e' he' u hu h1 h2 => h.chordSide_pos_of_side he
      (by rcases hu with rfl | rfl; exacts [(hmem e' he').1, (hmem e' he').2]) h1 h2)
    (fun e he x hx => h.chordSide_nonneg_of_side he hx) ?_
  · intro e he
    have hpos : 0 < (l.map fun u => chordSide (p e.1) (p e.2) (p u)).sum := by
      have hnn : ∀ u ∈ l, 0 ≤ chordSide (p e.1) (p e.2) (p u) := fun u hu =>
        h.chordSide_nonneg_of_side he (mem_hullOf hu)
      have hne12 : ∃ u ∈ l, u ≠ e.1 ∧ u ≠ e.2 := by
        by_contra hno
        push Not at hno
        have hs : l.toFinset ⊆ {e.1, e.2} := fun u hu => by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact or_iff_not_imp_left.2 (hno u (List.mem_toFinset.1 hu))
        have h3 := (Finset.card_le_card hs).trans Finset.card_le_two
        rw [List.toFinset_card_of_nodup hnd] at h3
        omega
      obtain ⟨u, hu, h1, h2⟩ := hne12
      refine lt_of_lt_of_le (h.chordSide_pos_of_side he hu h1 h2) (List.single_le_sum ?_ _ ?_)
      · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        exact hnn
      · exact List.mem_map_of_mem hu
    rw [hsum] at hpos
    rw [← chordSide_rotate (p v)]
    exact pos_of_mul_pos_right hpos hn.le
  · intro x hx
    set f := fun u => chordSide (p v) (p u) x with hf
    have hf0 : (l.map f).sum = 0 := by
      have : f = fun u => chordSide x (p v) (p u) := funext fun u => by
        rw [hf, ← chordSide_rotate x (p v) (p u)]
      rw [this, hsum, chordSide_right, mul_zero]
    obtain ⟨u, hu, hu0⟩ : ∃ u ∈ l, 0 ≤ f u := by
      by_contra hno
      push Not at hno
      have := List.sum_lt_sum_of_ne_nil (l := l) (by simp [hl]) f (fun _ => 0) hno
      simp [hf0] at this
    obtain ⟨w, hw, hw0⟩ : ∃ w ∈ l, f w ≤ 0 := by
      by_contra hno
      push Not at hno
      have := List.sum_lt_sum_of_ne_nil (l := l) (by simp [hl]) (fun _ => 0) f hno
      simp [hf0] at this
    by_cases ha : 0 ≤ f a
    · refine exists_sign_change f (z := a) (by simp [hl]) (by simpa [hl] using ha) ?_
      rcases List.mem_cons.1 hw with rfl | hw
      · exact ⟨w, by simp [hl], hw0⟩
      · exact ⟨w, by simp only [hl, List.take, List.cons_append, List.tail_cons] at hw ⊢
                     exact List.mem_append_left _ hw, hw0⟩
    · -- start at a non-negative corner
      obtain ⟨m₁, m₂, hm⟩ := List.append_of_mem hu
      have hm₁ : l ++ l.take 1 = m₁ ++ u :: (m₂ ++ [a]) := by
        rw [show l.take 1 = [a] from rfl, hm]; simp
      obtain ⟨e, he, he'⟩ := exists_sign_change f (l := u :: (m₂ ++ [a])) (z := a) (by simp)
        (by simpa using hu0) ⟨a, by simp, (not_le.1 ha).le⟩
      refine ⟨e, ?_, he'⟩
      rw [hm₁]
      obtain ⟨r₁, r₂, hr⟩ := sidesFrom_split he
      rw [hr, ← List.append_assoc]
      exact mem_sidesFrom_append _ _ _ _

/-- **A fan from a corner.** -/
theorem bijOn_combo_cornerFan (h : IsConvexCycle p (v :: l)) (hnd : (v :: l).Nodup)
    (hlen : 2 ≤ l.length) :
    BijOn (combo p) (trianglesSpace (fanTriangles v (sidesFrom l))) (polygonOf p (v :: l)) := by
  obtain ⟨a, b, t, rfl⟩ : ∃ a b t, l = a :: b :: t := by
    rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp at hlen
    exact ⟨a, b, t, rfl⟩
  set l := a :: b :: t with hl
  have hmem : ∀ e ∈ sidesFrom l, e.1 ∈ l ∧ e.2 ∈ l := fun e he => fst_mem_of_mem_sidesFrom he
  have hclose : ∀ e ∈ sidesFrom l, e ∈ sidesFrom ((v :: l) ++ (v :: l).take 1) := fun e he => by
    obtain ⟨r₁, r₂, hr⟩ := sidesFrom_split he
    rw [show (v :: l) ++ (v :: l).take 1 = (v :: r₁) ++ e.1 :: e.2 :: (r₂ ++ [v]) by simp [hr]]
    exact mem_sidesFrom_append _ _ _ _
  refine bijOn_combo_of_sectors (convex_convexHull ℝ _) (mem_hullOf List.mem_cons_self)
    (fun e he => ?_)
    (fun e he => ⟨mem_hullOf (List.mem_cons_of_mem _ (hmem e he).1),
      mem_hullOf (List.mem_cons_of_mem _ (hmem e he).2)⟩)
    (fun e he e' he' u hu h1 h2 => h.chordSide_pos_of_side (hclose e he)
      (List.mem_cons_of_mem _ (by
        rcases hu with rfl | rfl; exacts [(hmem e' he').1, (hmem e' he').2]))
      h1 h2)
    (fun e he x hx => h.chordSide_nonneg_of_side (hclose e he) hx) ?_
  · obtain ⟨r₁, r₂, hr⟩ := sidesFrom_split he
    refine h _ _ _ (List.Sublist.cons_cons v ?_)
    rw [hr]
    exact (((List.nil_sublist r₂).cons_cons e.2).cons_cons e.1).trans
      (List.sublist_append_right r₁ _)
  · intro x hx
    have h₁ : 0 ≤ chordSide (p v) (p a) x := h.chordSide_nonneg_of_side (e := (v, a)) (by
      rw [show (v :: l) ++ (v :: l).take 1 = ([] : List V) ++ v :: a :: (b :: t ++ [v]) by
        simp [hl]]
      exact mem_sidesFrom_append _ _ _ _) hx
    obtain ⟨m, z, hz⟩ : ∃ m z, b :: t = m ++ [z] :=
      ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil b t)).symm⟩
    have h₂ : 0 ≤ chordSide (p z) (p v) x := h.chordSide_nonneg_of_side (e := (z, v)) (by
      rw [show (v :: l) ++ (v :: l).take 1 = (v :: a :: m) ++ z :: v :: [] by simp [hl, hz]]
      exact mem_sidesFrom_append _ _ _ _) hx
    refine exists_sign_change (fun u => chordSide (p v) (p u) x) (z := a) (List.cons_ne_nil _ _)
      (by simpa [hl] using h₁) ⟨z, by simp [hl, hz], ?_⟩
    rw [chordSide_swap] at h₂
    linarith

end LowDimensionalTopology.Tower.Bundle
