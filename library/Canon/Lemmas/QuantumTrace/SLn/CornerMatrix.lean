/-
The transport matrices are the values of the triangle map on the corner arcs.
-/
import Canon.Lemmas.QuantumTrace.SLn.TransportIdentities
import Canon.QuantumTrace.SLn.TriangleMap

/-!
# The corner values are entries of transport matrices

Seen from the corner `a`, a small vertex `b` of the triangle is the lattice point
`(n - b (a + 1), b (a + 2))` (`SLnTriangle.cornerPoint`).  So a family on the exponents of the
small vertices that multiplies by the matrix of the quiver gives three monomial families, one for
each corner, cyclically permuted by the rotation (`SLnTriangle.cornerFamily_comp_rotate`).

## Main results

* `SLnTriangle.latticeForm_eq_sum_triangleQuiver`: the form of the lattice is that of the quiver.
* `SLnTriangle.topMatrix_cornerFamily_apply`, `SLnTriangle.bottomMatrix_cornerFamily_apply`: the
  entries of the transport matrices at a corner as sums over climbing paths.
* `SLnTriangle.slnCornerValue_eq_topMatrix`, `SLnTriangle.slnReverseCornerValue_eq_bottomMatrix`:
  the values of the triangle map on corner arcs are entries of the transport matrices.
-/

open Finset

namespace SLnTriangle

open Surface

variable {n : ℕ}

/-- The sum of the coordinates of a small vertex, read from the corner `a`. -/
theorem coord_sum (a : Fin 3) (v : SmallVertex n) :
    (v.1 a : ℕ) + v.1 (a + 1) + v.1 (a + 2) = n := by
  have h := v.2
  fin_cases a <;> simp <;> omega

/-- The sums of `1` and `2` modulo three. -/
theorem fin_three_add (a : Fin 3) :
    a + 1 + 1 = a + 2 ∧ a + 1 + 2 = a ∧ a + 2 + 1 = a ∧ a + 2 + 2 = a + 1 := by
  revert a
  decide

/-- The corner two steps on differs from the corner and from the next. -/
theorem fin_three_ne (a : Fin 3) : a + 2 ≠ a ∧ a + 2 ≠ a + 1 := by
  revert a
  decide

/-- Every corner is the given one, the next or the one after. -/
theorem fin_three_cases (a c : Fin 3) : c = a ∨ c = a + 1 ∨ c = a + 2 := by
  revert a c
  decide

/-- The coordinates of the lattice point of a small vertex seen from the corner `a`. -/
def cornerPair (a : Fin 3) (b : SmallVertex n) : ℕ × ℕ := (n - b.1 (a + 1), b.1 (a + 2))

/-- The lattice point of a small vertex seen from the corner `a`. -/
def cornerPoint (a : Fin 3) (b : SmallVertex n) : Point n :=
  ⟨cornerPair a b, by
    have := coord_sum a b
    simp only [cornerPair]
    omega⟩

/-- The rotation on pairs. -/
def rotatePair (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (n - p.2, p.1 - p.2)

/-- The rotation takes the pair seen from a corner to the pair seen from the next. -/
theorem cornerPair_succ (a : Fin 3) (b : SmallVertex n) :
    rotatePair n (cornerPair a b) = cornerPair (a + 1) b := by
  obtain ⟨h1, h2, -, -⟩ := fin_three_add a
  have := coord_sum a b
  simp only [rotatePair, cornerPair, h1, h2, Prod.mk.injEq, true_and]
  omega

/-- The rotation takes the point seen from a corner to the point seen from the next. -/
theorem rotate_cornerPoint (a : Fin 3) (b : SmallVertex n) :
    rotate n (cornerPoint a b) = cornerPoint (a + 1) b :=
  Subtype.ext (cornerPair_succ a b)

/-- The three corners as pairs. -/
def corners (n : ℕ) : Finset (ℕ × ℕ) := {(0, 0), (n, 0), (n, n)}

/-- The corners are the three pairs `(0, 0)`, `(n, 0)` and `(n, n)`. -/
theorem mem_corners {p : ℕ × ℕ} :
    p ∈ corners n ↔ p = (0, 0) ∨ p = (n, 0) ∨ p = (n, n) := by
  simp [corners]

/-- The rotation permutes the corners. -/
theorem rotatePair_mem_corners {p : ℕ × ℕ} (h : p ∈ corners n) :
    rotatePair n p ∈ corners n := by
  rw [mem_corners] at h ⊢
  rcases h with rfl | rfl | rfl <;> simp [rotatePair]

/-- Two small vertices with the same lattice point coincide. -/
theorem cornerPair_injective (a : Fin 3) :
    Function.Injective (cornerPair (n := n) a) := by
  intro v w h
  simp only [cornerPair, Prod.mk.injEq] at h
  have hv := coord_sum a v
  have hw := coord_sum a w
  refine Subtype.ext (funext fun c => Fin.ext ?_)
  rcases fin_three_cases a c with rfl | rfl | rfl <;> omega

/-- The lattice points that are not corners come from small vertices. -/
theorem exists_cornerPair (a : Fin 3) {M j : ℕ} (h : j ≤ M) (h' : M ≤ n)
    (hc : (M, j) ∉ corners n) : ∃ v, cornerPair (n := n) a v = (M, j) := by
  simp only [mem_corners, Prod.mk.injEq, not_or] at hc
  let g : Fin 3 → Fin n := fun c =>
    if c = a then ⟨M - j, by omega⟩ else if c = a + 1 then ⟨n - M, by omega⟩ else ⟨j, by omega⟩
  have h0 : (g a : ℕ) = M - j := by simp [g]
  have h1 : (g (a + 1) : ℕ) = n - M := by simp [g]
  have h2 : (g (a + 2) : ℕ) = j := by
    simp only [g]
    rw [if_neg (fin_three_ne a).1, if_neg (fin_three_ne a).2]
  refine ⟨⟨g, ?_⟩, ?_⟩
  · fin_cases a <;> simp at h0 h1 h2 <;> omega
  · simp only [cornerPair, h1, h2, Prod.mk.injEq, and_true]
    omega

/-- A sum over the arrows parallel to the side `a` is a sum over the small triangles. -/
theorem sum_arrow (a : Fin 3) (H : ℕ × ℕ → ℕ × ℕ → ℤ)
    (hH : ∀ p q, p ∈ corners n ∨ q ∈ corners n → H p q = 0) :
    ∑ v : SmallVertex n, ∑ w : SmallVertex n,
        (if v.IsArrow a w then H (cornerPair a v) (cornerPair a w) else 0) =
      ∑ m ∈ range n, ∑ j ∈ range (m + 1), H (m + 1, j) (m, j) := by
  rw [← Finset.sum_product', ← Finset.sum_filter, sum_sigma',
    ← Finset.sum_filter_of_ne (p := fun p : Σ _ : ℕ, ℕ =>
      (p.1 + 1, p.2) ∉ corners n ∧ (p.1, p.2) ∉ corners n) (s := (range n).sigma _) fun p _ hp =>
      ⟨fun h => hp (hH _ _ (Or.inl h)), fun h => hp (hH _ _ (Or.inr h))⟩]
  refine sum_bij (fun x _ => ⟨n - x.2.1 (a + 1), x.2.1 (a + 2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨v, w⟩ hx
    simp only [mem_filter, mem_product, mem_univ, true_and] at hx
    obtain ⟨e1, e2, e3⟩ := hx
    have := coord_sum a w
    have := coord_sum a v
    have := (w.1 (a + 1)).2
    have := (w.1 (a + 2)).2
    have := (v.1 a).2
    have := (w.1 a).2
    simp only [mem_filter, mem_sigma, mem_range, mem_corners, Prod.mk.injEq]
    omega
  · rintro ⟨v, w⟩ hx ⟨v', w'⟩ hx' h
    simp only [mem_filter, mem_product, mem_univ, true_and] at hx hx'
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨e1, e2, e3⟩ := hx
    obtain ⟨g1, g2, g3⟩ := hx'
    have hw : w = w' := cornerPair_injective a (Prod.ext h.1 h.2)
    subst hw
    have := coord_sum a v
    have := coord_sum a v'
    refine Prod.ext (cornerPair_injective a ?_) rfl
    simp only [cornerPair, Prod.mk.injEq]
    omega
  · rintro ⟨m, j⟩ hp
    simp only [mem_filter, mem_sigma, mem_range] at hp
    obtain ⟨⟨hm, hj⟩, hc, hc'⟩ := hp
    obtain ⟨v, hv⟩ := exists_cornerPair a (show j ≤ m + 1 by omega) hm hc
    obtain ⟨w, hw⟩ := exists_cornerPair a (show j ≤ m by omega) hm.le hc'
    have := coord_sum a v
    have := coord_sum a w
    simp only [cornerPair, Prod.mk.injEq] at hv hw
    refine ⟨(v, w), ?_, ?_⟩
    · simp only [mem_filter, mem_product, mem_univ, true_and]
      simp only [SmallVertex.IsArrow]
      omega
    · simp only [Sigma.mk.injEq, heq_eq_eq]
      omega
  · rintro ⟨v, w⟩ hx
    simp only [mem_filter, mem_product, mem_univ, true_and] at hx
    obtain ⟨e1, e2, e3⟩ := hx
    have := (w.1 (a + 1)).2
    have := coord_sum a w
    have := coord_sum a v
    simp only [cornerPair]
    congr 2 <;> omega

/-- **The form of the lattice is that of the quiver of the triangle.** -/
theorem latticeForm_eq_sum_triangleQuiver (a : Fin 3) {k k' : Point n → ℤ}
    (hk : VanishesAtCorners n (extend n k)) (hk' : VanishesAtCorners n (extend n k')) :
    latticeForm n k k' = ∑ v : SmallVertex n, ∑ w : SmallVertex n,
      triangleQuiver v w * k (cornerPoint a v) * k' (cornerPoint a w) := by
  obtain ⟨h1, h2, -, h4⟩ := fin_three_add a
  let F : ℕ × ℕ → ℤ := fun p => extend n k p.1 p.2
  let F' : ℕ × ℕ → ℤ := fun p => extend n k' p.1 p.2
  have hF : ∀ v, k (cornerPoint a v) = F (cornerPair a v) := fun v => by
    simp only [F, extend]
    rw [dif_pos (show (cornerPair a v).2 ≤ (cornerPair a v).1 ∧ (cornerPair a v).1 ≤ n
      from (cornerPoint a v).2)]
    rfl
  have hF' : ∀ v, k' (cornerPoint a v) = F' (cornerPair a v) := fun v => by
    simp only [F', extend]
    rw [dif_pos (show (cornerPair a v).2 ≤ (cornerPair a v).1 ∧ (cornerPair a v).1 ≤ n
      from (cornerPoint a v).2)]
    rfl
  let P : ℕ × ℕ → ℕ × ℕ → ℤ := fun p q => F p * F' q - F q * F' p
  have hP : ∀ p q, p ∈ corners n ∨ q ∈ corners n → P p q = 0 := by
    obtain ⟨a1, a2, a3⟩ := hk
    obtain ⟨b1, b2, b3⟩ := hk'
    intro p q h
    simp only [mem_corners] at h
    rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
      simp [P, F, F', a1, a2, a3, b1, b2, b3]
  let A : Fin 3 → ℤ := fun d => ∑ v : SmallVertex n, ∑ w : SmallVertex n,
    if v.IsArrow d w then SmallVertex.weight d v * P (cornerPair a v) (cornerPair a w) else 0
  have hsplit : ∑ v : SmallVertex n, ∑ w : SmallVertex n,
      triangleQuiver v w * k (cornerPoint a v) * k' (cornerPoint a w) = ∑ d, A d := by
    let T : Fin 3 → SmallVertex n → SmallVertex n → ℤ := fun d v w =>
      (if v.IsArrow d w then SmallVertex.weight d v else 0) * F (cornerPair a v) *
        F' (cornerPair a w)
    let U : Fin 3 → SmallVertex n → SmallVertex n → ℤ := fun d v w =>
      (if v.IsArrow d w then SmallVertex.weight d v else 0) * F (cornerPair a w) *
        F' (cornerPair a v)
    calc _ = ∑ d : Fin 3, ((∑ v : SmallVertex n, ∑ w : SmallVertex n, T d v w) -
            ∑ w : SmallVertex n, ∑ v : SmallVertex n, U d v w) := by
          simp only [hF, hF', triangleQuiver, sum_mul, ← sum_sub_distrib]
          rw [sum_comm (s := (univ : Finset (Fin 3)))]
          refine sum_congr rfl fun v _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun d _ => sum_congr rfl fun w _ => ?_
          simp only [T, U]
          ring
      _ = ∑ d, A d := by
          refine sum_congr rfl fun d _ => ?_
          rw [sum_comm (f := fun w v => U d v w)]
          simp only [A, ← sum_sub_distrib]
          refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
          simp only [T, U, P]
          split_ifs <;> ring
  rw [hsplit, ← Equiv.sum_comp (Equiv.addLeft a), Fin.sum_univ_three]
  simp only [Equiv.coe_addLeft, add_zero]
  -- the arrows parallel to the left side
  have e0 : A a = ∑ m ∈ range n, ∑ j ∈ range (m + 1), leftWeight j * P (m + 1, j) (m, j) := by
    rw [← sum_arrow a (fun p q => leftWeight p.2 * P p q)
      fun p q h => by rw [hP p q h, mul_zero]]
    rfl
  -- the arrows parallel to the bottom side
  have e1 : A (a + 1) =
      ∑ m ∈ range n, ∑ j ∈ range (m + 1), bottomWeight m j * P (m, j) (m + 1, j + 1) := by
    have hc : ∀ v : SmallVertex n,
        cornerPair a v = rotatePair n (rotatePair n (cornerPair (a + 1) v)) := fun v => by
      rw [cornerPair_succ, h1, cornerPair_succ, (fin_three_add a).2.2.1]
    have hA : A (a + 1) = ∑ v : SmallVertex n, ∑ w : SmallVertex n,
        if v.IsArrow (a + 1) w then (fun p q => bottomWeight (rotatePair n (rotatePair n p)).1
            (rotatePair n (rotatePair n p)).2 *
          P (rotatePair n (rotatePair n p)) (rotatePair n (rotatePair n q)))
            (cornerPair (a + 1) v) (cornerPair (a + 1) w) else 0 := by
      refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
      simp only [← hc]
      refine if_congr Iff.rfl ?_ rfl
      congr 1
      have := coord_sum a v
      simp only [SmallVertex.weight, bottomWeight, cornerPair, h2]
      split_ifs <;> omega
    rw [hA]
    refine (sum_arrow (a + 1) (fun p q => bottomWeight (rotatePair n (rotatePair n p)).1
      (rotatePair n (rotatePair n p)).2 *
        P (rotatePair n (rotatePair n p)) (rotatePair n (rotatePair n q))) fun p q h => by
      rw [hP _ _ (h.imp (fun h => rotatePair_mem_corners (rotatePair_mem_corners h))
        fun h => rotatePair_mem_corners (rotatePair_mem_corners h)), mul_zero]).trans ?_
    rw [sum_strip_reindex]
    refine sum_congr rfl fun m hm => sum_congr rfl fun j hj => ?_
    rw [mem_range] at hm hj
    rw [show rotatePair n (rotatePair n (n - 1 - j + 1, m - j)) = (m, j) from
        Prod.ext (by simp [rotatePair]; omega) (by simp [rotatePair]; omega),
      show rotatePair n (rotatePair n (n - 1 - j, m - j)) = (m + 1, j + 1) from
        Prod.ext (by simp [rotatePair]; omega) (by simp [rotatePair]; omega)]
  -- the arrows parallel to the right side
  have e2 : A (a + 2) = ∑ m ∈ range n, ∑ j ∈ range (m + 1),
      lineWeight n m * P (m + 1, j + 1) (m + 1, j) := by
    have hc : ∀ v : SmallVertex n, cornerPair a v = rotatePair n (cornerPair (a + 2) v) :=
      fun v => by rw [cornerPair_succ, (fin_three_add a).2.2.1]
    have hA : A (a + 2) = ∑ v : SmallVertex n, ∑ w : SmallVertex n,
        if v.IsArrow (a + 2) w then (fun p q => (if (rotatePair n p).1 = n then (1 : ℤ) else 2) *
          P (rotatePair n p) (rotatePair n q)) (cornerPair (a + 2) v) (cornerPair (a + 2) w)
        else 0 := by
      refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
      simp only [← hc]
      refine if_congr Iff.rfl ?_ rfl
      congr 1
      have := coord_sum a v
      simp only [SmallVertex.weight, cornerPair, h4]
      split_ifs <;> omega
    rw [hA]
    refine (sum_arrow (a + 2) (fun p q => (if (rotatePair n p).1 = n then (1 : ℤ) else 2) *
      P (rotatePair n p) (rotatePair n q)) fun p q h => by
        rw [hP _ _ (h.imp rotatePair_mem_corners rotatePair_mem_corners), mul_zero]).trans ?_
    rw [sum_strip_reindex, sum_strip_reindex]
    refine sum_congr rfl fun m hm => sum_congr rfl fun j hj => ?_
    rw [mem_range] at hm hj
    rw [show rotatePair n (n - 1 - (m - j) + 1, n - 1 - j - (m - j)) = (m + 1, j + 1) from
        Prod.ext (by simp [rotatePair]; omega) (by simp [rotatePair]; omega),
      show rotatePair n (n - 1 - (m - j), n - 1 - j - (m - j)) = (m + 1, j) from
        Prod.ext (by simp [rotatePair]; omega) (by simp [rotatePair]; omega)]
    rfl
  rw [e0, e1, e2]
  simp only [latticeForm, form, strip, P, F, F', ← sum_add_distrib]
  exact sum_congr rfl fun m _ => sum_congr rfl fun j _ => by ring

/-! ### The monomial families of the corners -/

section Family

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B] {ω : Rˣ}

/-- A family on the exponents of the small vertices multiplies like the monomials of the torus
of the quiver of the triangle. -/
structure IsQuiverFamily (n : ℕ) (ω : Rˣ) (z : (SmallVertex n → ℤ) → B) : Prop where
  /-- The monomial of the zero exponent is `1`. -/
  map_zero : z 0 = 1
  /-- The product of two monomials. -/
  map_mul : ∀ a b, z a * z b =
    ((ω ^ ∑ v : SmallVertex n, ∑ w : SmallVertex n, triangleQuiver v w * a v * b w : Rˣ) : R) •
      z (a + b)

/-- The family on the lattice seen from the corner `a`. -/
def cornerFamily (z : (SmallVertex n → ℤ) → B) (a : Fin 3) (k : Point n → ℤ) : B :=
  z fun b => k (cornerPoint a b)

/-- The corner families multiply like monomials of the lattice. -/
theorem IsQuiverFamily.isMonomialFamily {z : (SmallVertex n → ℤ) → B}
    (hz : IsQuiverFamily n ω z) (a : Fin 3) : IsMonomialFamily n ω (cornerFamily z a) :=
  ⟨hz.map_zero, fun k k' hk hk' => by
    simp only [cornerFamily]
    rw [hz.map_mul, latticeForm_eq_sum_triangleQuiver a hk hk']
    rfl⟩

omit [Ring B] in
/-- Rotating the lattice passes to the next corner. -/
theorem cornerFamily_comp_rotate (z : (SmallVertex n → ℤ) → B) (a : Fin 3) :
    (fun k => cornerFamily z a (k ∘ rotate n)) = cornerFamily z (a + 1) := by
  funext k
  simp only [cornerFamily, Function.comp_apply, rotate_cornerPoint]

/-- The monomials of the torus of a triangulation by one face form a quiver family. -/
theorem isQuiverFamily_triangleExponent {D : Type*} [TopologicalSpace D] {F E : Type*}
    [Fintype F] (w : Rˣ) (τ : IdealTriangulation D F E) (f : F) (hf : ∀ g, g = f)
    (hinj : Function.Injective (τ.smallVertex (n := n) f)) :
    IsQuiverFamily n w fun k =>
      Skein.QuantumTorus.e w (τ.nForm n) (Skein.triangleExponent τ f k) := by
  classical
  have hval : ∀ (k : SmallVertex n → ℤ) (v : SmallVertex n),
      Skein.triangleExponent τ f k (τ.smallVertex f v) = k v := fun k v => by
    rw [Skein.triangleExponent, sum_eq_single v]
    · exact if_pos rfl
    · exact fun b _ hb => if_neg fun h => hb (hinj h)
    · simp
  have hadd : ∀ a b : SmallVertex n → ℤ,
      Skein.triangleExponent τ f a + Skein.triangleExponent τ f b =
      Skein.triangleExponent τ f (a + b) := fun a b => by
    funext v
    simp only [Skein.triangleExponent, Pi.add_apply, ← sum_add_distrib, ite_add_ite, add_zero]
  refine ⟨?_, fun a b => ?_⟩
  · have h0 : Skein.triangleExponent τ f (0 : SmallVertex n → ℤ) = 0 := by
      funext v
      simp [Skein.triangleExponent]
    rw [h0, Skein.QuantumTorus.e_zero]
  · rw [Skein.QuantumTorus.e_mul_e, hadd]
    congr 3
    simp only [IdealTriangulation.nForm, AddMonoidHom.mk'_apply]
    rw [Fintype.sum_eq_single f fun g hg => absurd (hf g) hg]
    simp only [hval]

end Family

/-! ### The climbing paths -/

/-- A finite family of exponents that runs once through the exponents of the regions of an entry
gives that entry. -/
theorem sum_eq_transportSum {ι B : Type*} [AddCommMonoid B] {I J : ℕ} (hn : 0 < n)
    (hI : I < 2 * n) (hJ : J < n) (y : (Point n → ℤ) → B) (P : Finset ι) (G : ι → Point n → ℤ)
    (hinj : ∀ p ∈ P, ∀ p' ∈ P, G p = G p' → p = p')
    (hmem : ∀ v, (∃ p ∈ P, G p = v) ↔ ∃ χ, IsRegion n I J χ ∧ regionExponent n I χ = v) :
    ∑ p ∈ P, y (G p) = ((pathExponents n I J).map y).sum := by
  classical
  rw [← List.sum_toFinset y (nodup_pathExponents hn hI hJ), ← sum_image hinj]
  congr 1
  ext v
  rw [mem_image, List.mem_toFinset, mem_pathExponents_iff hn hI hJ, hmem]

/-- Equal exponents come from equal regions. -/
theorem iff_of_regionExponent_eq (hn : 0 < n) {I : ℕ} {χ χ' : Point n → Prop}
    (h : regionExponent n I χ = regionExponent n I χ') (q : Point n) : χ q ↔ χ' q := by
  have h' := congrFun h q
  simp only [regionExponent] at h'
  split_ifs at h' <;> first | omega | tauto

/-- The points left of a climbing path from the side `a` to the side `a + 2`. -/
def cornerRegion (n : ℕ) (s t : Fin n) (p : Fin n → Fin n) (q : Point n) : Prop :=
  n ≤ (t : ℕ) + (q.1.1 - q.1.2) ∨ ∃ d : Fin n, (d : ℕ) + (q.1.1 - q.1.2) = n ∧ (t : ℕ) + 1 ≤ d ∧
    (d : ℕ) < (s : ℕ) + 1 ∧ q.1.2 < p d

/-- The points left of a climbing path form a region. -/
theorem isRegion_cornerRegion {s t : Fin n} (hts : t ≤ s) {p : Fin n → Fin n}
    (hp : p ∈ Skein.climbingPaths ((t : ℕ) + 1) ((s : ℕ) + 1) true) :
    IsRegion n s t (cornerRegion n s t p) := by
  simp only [Skein.climbingPaths, mem_filter, mem_univ, true_and, cond_true] at hp
  have hts' : (t : ℕ) ≤ s := hts
  have hs := s.2
  refine ⟨fun M j h h' hq => ?_, fun M j h h' hq => ?_, fun M h => ?_, fun M h => ?_, fun j h => ?_⟩
  all_goals simp only [cornerRegion] at *
  · rcases hq with hq | ⟨d, hd, hL, hR, hj⟩
    · exact Or.inl (by omega)
    · by_cases hd' : (d : ℕ) ≤ (t : ℕ) + 1
      · exact Or.inl (by omega)
      · refine Or.inr ⟨⟨(d : ℕ) - 1, by omega⟩, by simp; omega, by simp; omega, by simp; omega, ?_⟩
        have h0 := hp ⟨(d : ℕ) - 1, by omega⟩
        rw [if_pos ⟨by simp; omega, by simp; omega⟩] at h0
        have h2 : (p d : ℕ) ≤ p ⟨(d : ℕ) - 1, by omega⟩ :=
          h0.2.2 d (show (d : ℕ) - 1 < d by omega) hR
        omega
  · rcases hq with hq | ⟨d, hd, hL, hR, hj⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨d, by omega, hL, hR, by omega⟩
  · constructor
    · rintro (hq | ⟨d, hd, hL, hR, hj⟩) <;> omega
    · intro hM
      by_cases hd : n ≤ (t : ℕ) + M
      · exact Or.inl (by omega)
      · refine Or.inr ⟨⟨n - M, by omega⟩, by simp; omega, by simp; omega, by simp; omega, ?_⟩
        have h0 := hp ⟨n - M, by omega⟩
        rw [if_pos ⟨by simp; omega, by simp; omega⟩] at h0
        exact h0.1
  · constructor
    · rintro (hq | ⟨d, hd, hL, hR, hj⟩) <;> omega
    · intro hM
      omega
  · constructor
    · rintro (hq | ⟨d, hd, hL, hR, hj⟩)
      · omega
      · have h0 := hp d
        rw [if_pos ⟨hL, hR⟩] at h0
        omega
    · intro hj
      exact Or.inl (by omega)

/-- A climbing path is determined by the exponent of its region. -/
theorem cornerRegion_injective (hn : 0 < n) {s t : Fin n} {p p' : Fin n → Fin n}
    (hp : p ∈ Skein.climbingPaths ((t : ℕ) + 1) ((s : ℕ) + 1) true)
    (hp' : p' ∈ Skein.climbingPaths ((t : ℕ) + 1) ((s : ℕ) + 1) true)
    (h : regionExponent n s (cornerRegion n s t p) =
      regionExponent n s (cornerRegion n s t p')) : p = p' := by
  simp only [Skein.climbingPaths, mem_filter, mem_univ, true_and, cond_true] at hp hp'
  funext d
  have h1 := hp d
  have h2 := hp' d
  by_cases hd : (t : ℕ) + 1 ≤ d ∧ (d : ℕ) < (s : ℕ) + 1
  · rw [if_pos hd] at h1 h2
    refine Fin.ext ?_
    by_contra hne
    have key : ∀ {r r' : Fin n → Fin n}, (r d : ℕ) < r' d → (r d : ℕ) ≤ d →
        ∀ (hq : (r d : ℕ) ≤ n - d + r d ∧ n - (d : ℕ) + r d ≤ n),
        (cornerRegion n s t r' ⟨(n - d + r d, r d), hq⟩) ∧
          ¬ cornerRegion n s t r ⟨(n - d + r d, r d), hq⟩ := by
      intro r r' hlt _ hq
      have := d.2
      refine ⟨Or.inr ⟨d, by simp, hd.1, hd.2, by simpa using hlt⟩, ?_⟩
      rintro (hc | ⟨e, he, -, -, hj⟩)
      · simp at hc
        omega
      · obtain rfl : e = d := Fin.ext (by simp at he; omega)
        simp at hj
    have := d.2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨k1, k2⟩ := key hlt h1.2.1 ⟨by omega, by omega⟩
      exact k2 ((iff_of_regionExponent_eq hn h _).2 k1)
    · obtain ⟨k1, k2⟩ := key hlt h2.2.1 ⟨by omega, by omega⟩
      exact k2 ((iff_of_regionExponent_eq hn h _).1 k1)
  · rw [if_neg hd] at h1 h2
    exact Fin.ext (h1.trans h2.symm)

/-- Every region of an entry of the top matrix is that of a climbing path. -/
theorem exists_cornerRegion {s t : Fin n} (hts : t ≤ s) {χ : Point n → Prop}
    (hχ : IsRegion n s t χ) :
    ∃ p ∈ Skein.climbingPaths ((t : ℕ) + 1) ((s : ℕ) + 1) true,
      χ = cornerRegion n s t p := by
  classical
  have hn : 0 < n := by have := s.2; omega
  have hts' : (t : ℕ) ≤ s := hts
  let σ : ℕ → ℕ → Prop := fun d l => ∃ h : l ≤ n - d + l ∧ n - d + l ≤ n, χ ⟨(n - d + l, l), h⟩
  have hstep : ∀ d l, l + 1 ≤ d → d ≤ n → σ d (l + 1) → σ d l := by
    rintro d l hl hd ⟨h, hq⟩
    exact ⟨⟨by omega, by omega⟩, hχ.pred_mem (n - d + l) l h _ hq⟩
  have hdown : ∀ d l, l ≤ d → d + 1 ≤ n → σ (d + 1) l → σ d l := by
    rintro d l hl hd ⟨h, hq⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have := hχ.succ_mem _ _ h ⟨by omega, by omega⟩ hq
    convert this using 1
    exact Subtype.ext (Prod.ext (by simp; omega) rfl)
  have htop : ∀ d, d ≤ n → (σ d d ↔ d ≤ t) := by
    intro d hd
    have hr := hχ.right_iff d ⟨hd, le_rfl⟩
    constructor
    · rintro ⟨h, hq⟩
      refine hr.1 ?_
      convert hq using 1
      exact Subtype.ext (Prod.ext (by simp; omega) rfl)
    · intro hd'
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      convert hr.2 hd' using 1
      exact Subtype.ext (Prod.ext (by simp; omega) rfl)
  have hzero : ∀ d, d ≤ n → (σ d 0 ↔ d ≤ s) := by
    intro d hd
    have hl := hχ.left_iff (n - d) ⟨Nat.zero_le _, Nat.sub_le n d⟩
    constructor
    · rintro ⟨h, hq⟩
      have := hl.1 hq
      omega
    · exact fun hd' => ⟨⟨by omega, by omega⟩, hl.2 (by omega)⟩
  have hex : ∀ d, ∃ l, d ≤ l ∨ ¬ σ d l := fun d => ⟨d, Or.inl le_rfl⟩
  have hmem : ∀ d l, d ≤ n → l ≤ d → (t : ℕ) < d → (σ d l ↔ l < Nat.find (hex d)) := by
    intro d l hd hl ht
    constructor
    · intro hq
      by_contra hlt
      have key : ∀ k, Nat.find (hex d) + k ≤ d → σ d (Nat.find (hex d) + k) → False := by
        intro k
        induction k with
        | zero =>
          intro _ hq
          rcases Nat.find_spec (hex d) with h | h
          · have := Nat.find_le (h := hex d) (Or.inl le_rfl)
            rw [Nat.add_zero, le_antisymm this h, htop d hd] at hq
            omega
          · exact h hq
        | succ k ih => exact fun hk hq => ih (by omega) (hstep d _ hk hd hq)
      refine key (l - Nat.find (hex d)) (by omega) ?_
      rwa [show Nat.find (hex d) + (l - Nat.find (hex d)) = l by omega]
    · intro hlt
      by_contra hnot
      exact Nat.find_min (hex d) hlt (Or.inr hnot)
  have hle : ∀ d, Nat.find (hex d) ≤ d := fun d => Nat.find_le (Or.inl le_rfl)
  let p : Fin n → Fin n := fun d => if (t : ℕ) + 1 ≤ d ∧ (d : ℕ) < (s : ℕ) + 1 then
    ⟨Nat.find (hex d), lt_of_le_of_lt (hle d) d.2⟩ else ⟨0, hn⟩
  have hpv : ∀ d : Fin n, (t : ℕ) + 1 ≤ d → (d : ℕ) < (s : ℕ) + 1 →
      (p d : ℕ) = Nat.find (hex d) := fun d h1 h2 => by simp only [p, if_pos (And.intro h1 h2)]
  refine ⟨p, ?_, ?_⟩
  · simp only [Skein.climbingPaths, mem_filter, mem_univ, true_and, cond_true]
    intro d
    have hd := d.2
    split_ifs with h
    · obtain ⟨hL, hR⟩ := h
      rw [hpv d hL hR]
      have h0 := (hmem d 0 hd.le (Nat.zero_le _) (by omega)).1 ((hzero d hd.le).2 (by omega))
      refine ⟨h0, hle d, fun d' hdd' hd'R => ?_⟩
      have hdd : (d : ℕ) < d' := hdd'
      rw [Fin.le_def, hpv d' (by omega) hd'R, hpv d hL hR]
      by_contra hlt
      have hsig := (hmem d' (Nat.find (hex d)) d'.2.le (by have := hle d; omega) (by omega)).2
        (by omega)
      have key : ∀ k, (d : ℕ) + k ≤ d' → σ (d + k) (Nat.find (hex d)) →
          σ d (Nat.find (hex d)) := by
        intro k
        induction k with
        | zero => exact fun _ h => h
        | succ k ih =>
          intro hk hq
          exact ih (by omega) (hdown _ _ (by have := hle d; omega) (by omega) hq)
      have h1 := key ((d' : ℕ) - d) (by omega)
        (by rwa [show (d : ℕ) + ((d' : ℕ) - d) = d' by omega])
      exact lt_irrefl _ ((hmem d _ hd.le (hle d) (by omega)).1 h1)
    · simp only [p, if_neg h]
  · funext q
    obtain ⟨⟨M, j⟩, hj, hM⟩ := q
    dsimp only at hj hM
    obtain ⟨d, hd, rfl⟩ : ∃ d, d ≤ n ∧ M = n - d + j := ⟨n - (M - j), by omega, by omega⟩
    have hjd : j ≤ d := by omega
    have hiff : χ ⟨(n - d + j, j), hj, hM⟩ ↔ σ d j := ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => h⟩
    refine propext (hiff.trans ?_)
    simp only [cornerRegion]
    by_cases hdt : d ≤ t
    · refine iff_of_true ?_ (Or.inl (by omega))
      have key : ∀ k, j + k ≤ d → σ d (j + k) → σ d j := by
        intro k
        induction k with
        | zero => exact fun _ h => h
        | succ k ih => exact fun hk h => ih (by omega) (hstep d _ hk hd h)
      exact key (d - j) (by omega) (by rw [show j + (d - j) = d by omega]; exact (htop d hd).2 hdt)
    · by_cases hds : d ≤ s
      · rw [hmem d j hd hjd (by omega)]
        have hdn : d < n := lt_of_le_of_lt hds s.2
        constructor
        · intro h
          refine Or.inr ⟨⟨d, hdn⟩, by simp; omega, by simp; omega, by simp; omega, ?_⟩
          rw [hpv ⟨d, hdn⟩ (by simp; omega) (by simp; omega)]
          exact h
        · rintro (h | ⟨e, he, hL, hR, hje⟩)
          · omega
          · obtain rfl : (e : ℕ) = d := by omega
            rwa [hpv e hL hR] at hje
      · refine iff_of_false (fun h => hds ?_) ?_
        · have key : ∀ k, k ≤ j → σ d (j - k) := by
            intro k
            induction k with
            | zero => exact fun _ => h
            | succ k ih =>
              intro hk
              refine hstep d _ (by omega) hd ?_
              rw [show j - (k + 1) + 1 = j - k by omega]
              exact ih (by omega)
          exact (hzero d hd).1 (by simpa using key j le_rfl)
        · rintro (h' | ⟨e, he, hL, hR, hje⟩) <;> omega

/-- The points left of a climbing path from the side `a + 2` to the side `a`, seen from the
corner `a + 1`. -/
def reverseRegion (n : ℕ) (s t : Fin n) (p : Fin n → Fin n) (q : Point n) : Prop :=
  q.1.2 ≤ (t : ℕ) ∨ ∃ d : Fin n, (d : ℕ) + q.1.2 = n ∧ n - (s : ℕ) ≤ d ∧
    (d : ℕ) < n - (t : ℕ) ∧ n - q.1.1 < p d

/-- The points left of a descending path, seen from the next corner, form a region. -/
theorem isRegion_reverseRegion {s t : Fin n} (hts : t ≤ s) {p : Fin n → Fin n}
    (hp : p ∈ Skein.climbingPaths (n - (s : ℕ)) (n - (t : ℕ)) false) :
    IsRegion n (n + t) s (reverseRegion n s t p) := by
  simp only [Skein.climbingPaths, mem_filter, mem_univ, true_and, cond_false] at hp
  have hts' : (t : ℕ) ≤ s := hts
  have hs := s.2
  refine ⟨fun M j h h' hq => ?_, fun M j h h' hq => ?_, fun M h => ?_, fun M h => ?_, fun j h => ?_⟩
  all_goals simp only [reverseRegion] at *
  · rcases hq with hq | ⟨d, hd, hL, hR, hj⟩
    · exact Or.inl hq
    · exact Or.inr ⟨d, hd, hL, hR, by omega⟩
  · rcases hq with hq | ⟨d, hd, hL, hR, hj⟩
    · exact Or.inl (by omega)
    · by_cases hd' : j ≤ (t : ℕ)
      · exact Or.inl hd'
      · refine Or.inr ⟨⟨(d : ℕ) + 1, by omega⟩, by simp; omega, by simp; omega, by simp; omega, ?_⟩
        have h0 := hp d
        rw [if_pos ⟨hL, hR⟩] at h0
        have h2 : (p d : ℕ) < p ⟨(d : ℕ) + 1, by omega⟩ :=
          h0.2.2 ⟨(d : ℕ) + 1, by omega⟩ (show (d : ℕ) < d + 1 by omega) (by simp; omega)
        omega
  · refine iff_of_true (Or.inl (Nat.zero_le _)) (by omega)
  · constructor
    · rintro (hq | ⟨d, hd, hL, hR, hj⟩)
      · omega
      · have h0 := hp d
        rw [if_pos ⟨hL, hR⟩] at h0
        omega
    · intro hM
      exact Or.inl (by omega)
  · constructor
    · rintro (hq | ⟨d, hd, hL, hR, hj⟩) <;> omega
    · intro hj
      by_cases hd : j ≤ (t : ℕ)
      · exact Or.inl hd
      · refine Or.inr ⟨⟨n - j, by omega⟩, by simp; omega, by simp; omega, by simp; omega, ?_⟩
        have h0 := hp ⟨n - j, by omega⟩
        rw [if_pos ⟨by simp; omega, by simp; omega⟩] at h0
        omega

/-- A descending path is determined by the exponent of its region. -/
theorem reverseRegion_injective (hn : 0 < n) {s t : Fin n} {p p' : Fin n → Fin n}
    (hp : p ∈ Skein.climbingPaths (n - (s : ℕ)) (n - (t : ℕ)) false)
    (hp' : p' ∈ Skein.climbingPaths (n - (s : ℕ)) (n - (t : ℕ)) false)
    (h : regionExponent n (n + t) (reverseRegion n s t p) =
      regionExponent n (n + t) (reverseRegion n s t p')) : p = p' := by
  simp only [Skein.climbingPaths, mem_filter, mem_univ, true_and, cond_false] at hp hp'
  funext d
  have h1 := hp d
  have h2 := hp' d
  by_cases hd : n - (s : ℕ) ≤ d ∧ (d : ℕ) < n - (t : ℕ)
  · rw [if_pos hd] at h1 h2
    refine Fin.ext ?_
    by_contra hne
    have key : ∀ {r r' : Fin n → Fin n}, (r d : ℕ) < r' d →
        ∀ (hq : n - (d : ℕ) ≤ n - r d ∧ n - (r d : ℕ) ≤ n),
        (reverseRegion n s t r' ⟨(n - r d, n - d), hq⟩) ∧
          ¬ reverseRegion n s t r ⟨(n - r d, n - d), hq⟩ := by
      intro r r' hlt hq
      have := d.2
      have := (r d).2
      refine ⟨Or.inr ⟨d, by simp, hd.1, hd.2, by simp; omega⟩, ?_⟩
      rintro (hc | ⟨e, he, -, -, hj⟩)
      · simp at hc
        omega
      · obtain rfl : e = d := Fin.ext (by simp at he; omega)
        simp at hj
        omega
    have := d.2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨k1, k2⟩ := key hlt ⟨by omega, by omega⟩
      exact k2 ((iff_of_regionExponent_eq hn h _).2 k1)
    · obtain ⟨k1, k2⟩ := key hlt ⟨by omega, by omega⟩
      exact k2 ((iff_of_regionExponent_eq hn h _).1 k1)
  · rw [if_neg hd] at h1 h2
    exact Fin.ext (h1.trans h2.symm)

/-- An entry of the bottom matrix below the diagonal has no region. -/
theorem le_of_isRegion_bottom {s t : Fin n} {χ : Point n → Prop}
    (hχ : IsRegion n (n + t) s χ) : t ≤ s := by
  have ht := t.2
  have key : ∀ k, (h : (t : ℕ) ≤ t + k ∧ (t : ℕ) + k ≤ n) → χ ⟨(t + k, t), h⟩ := by
    intro k
    induction k with
    | zero => exact fun h => (hχ.bottom_iff t h).2 (by omega)
    | succ k ih =>
      exact fun h => hχ.succ_mem (t + k) t ⟨by omega, by omega⟩ h (ih ⟨by omega, by omega⟩)
  have h := key (n - t) ⟨by omega, by omega⟩
  refine Fin.le_def.2 ((hχ.right_iff t ⟨ht.le, le_rfl⟩).1 ?_)
  convert h using 1
  exact Subtype.ext (Prod.ext (by simp) rfl)

/-- Every region of an entry of the bottom matrix is that of a climbing path. -/
theorem exists_reverseRegion {s t : Fin n} {χ : Point n → Prop}
    (hχ : IsRegion n (n + t) s χ) :
    ∃ p ∈ Skein.climbingPaths (n - (s : ℕ)) (n - (t : ℕ)) false,
      χ = reverseRegion n s t p := by
  classical
  have hn : 0 < n := by have := s.2; omega
  have hts' : (t : ℕ) ≤ s := le_of_isRegion_bottom hχ
  let σ : ℕ → ℕ → Prop := fun d l => ∃ h : n - d ≤ n - l ∧ n - l ≤ n, χ ⟨(n - l, n - d), h⟩
  have hstep : ∀ d l, l + 1 ≤ d → d ≤ n → σ d (l + 1) → σ d l := by
    rintro d l hl hd ⟨h, hq⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have := hχ.succ_mem _ _ h ⟨by omega, by omega⟩ hq
    convert this using 1
    exact Subtype.ext (Prod.ext (by simp; omega) rfl)
  have hdiag : ∀ d l, l ≤ d → d + 1 ≤ n → σ d l → σ (d + 1) (l + 1) := by
    rintro d l hl hd ⟨h, hq⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have e : (⟨(n - l, n - d), h⟩ : Point n) =
        ⟨(n - (l + 1) + 1, n - (d + 1) + 1), by omega, by omega⟩ :=
      Subtype.ext (Prod.ext (by simp; omega) (by simp; omega))
    rw [e] at hq
    exact hχ.pred_mem _ _ _ _ hq
  have htop : ∀ d, d ≤ n → (σ d d ↔ n ≤ d + t) := by
    intro d hd
    have hb := hχ.bottom_iff (n - d) ⟨le_rfl, Nat.sub_le n d⟩
    constructor
    · rintro ⟨h, hq⟩
      have := hb.1 hq
      omega
    · exact fun hd' => ⟨⟨le_rfl, Nat.sub_le n d⟩, hb.2 (by omega)⟩
  have hzero : ∀ d, d ≤ n → (σ d 0 ↔ n ≤ d + s) := by
    intro d hd
    have hr := hχ.right_iff (n - d) ⟨Nat.sub_le n d, le_rfl⟩
    constructor
    · rintro ⟨h, hq⟩
      have := hr.1 hq
      omega
    · exact fun hd' => ⟨⟨Nat.sub_le n d, le_rfl⟩, hr.2 (by omega)⟩
  have hex : ∀ d, ∃ l, d ≤ l ∨ ¬ σ d l := fun d => ⟨d, Or.inl le_rfl⟩
  have hmem : ∀ d l, d + t < n → l ≤ d → (σ d l ↔ l < Nat.find (hex d)) := by
    intro d l hd hl
    constructor
    · intro hq
      by_contra hlt
      have key : ∀ k, Nat.find (hex d) + k ≤ d → σ d (Nat.find (hex d) + k) → False := by
        intro k
        induction k with
        | zero =>
          intro _ hq
          rcases Nat.find_spec (hex d) with h | h
          · have := Nat.find_le (h := hex d) (Or.inl le_rfl)
            rw [Nat.add_zero, le_antisymm this h, htop d (by omega)] at hq
            omega
          · exact h hq
        | succ k ih => exact fun hk hq => ih (by omega) (hstep d _ hk (by omega) hq)
      refine key (l - Nat.find (hex d)) (by omega) ?_
      rwa [show Nat.find (hex d) + (l - Nat.find (hex d)) = l by omega]
    · intro hlt
      by_contra hnot
      exact Nat.find_min (hex d) hlt (Or.inr hnot)
  have hle : ∀ d, Nat.find (hex d) ≤ d := fun d => Nat.find_le (Or.inl le_rfl)
  let p : Fin n → Fin n := fun d => if n - (s : ℕ) ≤ d ∧ (d : ℕ) < n - (t : ℕ) then
    ⟨Nat.find (hex d), lt_of_le_of_lt (hle d) d.2⟩ else ⟨0, hn⟩
  have hpv : ∀ d : Fin n, n - (s : ℕ) ≤ d → (d : ℕ) < n - (t : ℕ) →
      (p d : ℕ) = Nat.find (hex d) := fun d h1 h2 => by simp only [p, if_pos (And.intro h1 h2)]
  refine ⟨p, ?_, ?_⟩
  · simp only [Skein.climbingPaths, mem_filter, mem_univ, true_and, cond_false]
    intro d
    have hd := d.2
    split_ifs with h
    · obtain ⟨hL, hR⟩ := h
      rw [hpv d hL hR]
      have h0 := (hmem d 0 (by omega) (Nat.zero_le _)).1 ((hzero d hd.le).2 (by omega))
      refine ⟨h0, hle d, fun d' hdd' hd'R => ?_⟩
      have hdd : (d : ℕ) < d' := hdd'
      rw [Fin.lt_def, hpv d hL hR, hpv d' (by omega) hd'R]
      have hsig := (hmem d (Nat.find (hex d) - 1) (by omega) (by have := hle d; omega)).2 (by omega)
      have key : ∀ k, (d : ℕ) + k ≤ d' → σ (d + k) (Nat.find (hex d) - 1 + k) := by
        intro k
        induction k with
        | zero => exact fun _ => hsig
        | succ k ih =>
          intro hk
          exact hdiag ((d : ℕ) + k) (Nat.find (hex d) - 1 + k) (by have := hle d; omega) (by omega)
            (ih (by omega))
      have h1 := key ((d' : ℕ) - d) (by omega)
      rw [show (d : ℕ) + ((d' : ℕ) - d) = d' by omega] at h1
      have := (hmem d' _ (by omega) (by have := hle d; omega)).1 h1
      omega
    · simp only [p, if_neg h]
  · funext q
    obtain ⟨⟨M, j⟩, hj, hM⟩ := q
    dsimp only at hj hM
    obtain ⟨d, hd, rfl⟩ : ∃ d, d ≤ n ∧ j = n - d := ⟨n - j, by omega, by omega⟩
    obtain ⟨l, hl, rfl⟩ : ∃ l, l ≤ d ∧ M = n - l := ⟨n - M, by omega, by omega⟩
    have hiff : χ ⟨(n - l, n - d), hj, hM⟩ ↔ σ d l := ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => h⟩
    refine propext (hiff.trans ?_)
    simp only [reverseRegion]
    by_cases hdt : n ≤ d + t
    · refine iff_of_true ?_ (Or.inl (by omega))
      have key : ∀ k, l + k ≤ d → σ d (l + k) → σ d l := by
        intro k
        induction k with
        | zero => exact fun _ h => h
        | succ k ih => exact fun hk h => ih (by omega) (hstep d _ hk hd h)
      exact key (d - l) (by omega) (by rw [show l + (d - l) = d by omega]; exact (htop d hd).2 hdt)
    · by_cases hds : n ≤ d + s
      · rw [hmem d l (by omega) hl]
        have hdn : d < n := by omega
        constructor
        · intro h
          refine Or.inr ⟨⟨d, hdn⟩, by simp; omega, by simp; omega, by simp; omega, ?_⟩
          rw [hpv ⟨d, hdn⟩ (by simp; omega) (by simp; omega)]
          simp only
          omega
        · rintro (h | ⟨e, he, hL, hR, hje⟩)
          · omega
          · obtain rfl : (e : ℕ) = d := by omega
            rw [hpv e hL hR] at hje
            omega
      · refine iff_of_false (fun h => hds ?_) ?_
        · have key : ∀ k, k ≤ l → σ d (l - k) := by
            intro k
            induction k with
            | zero => exact fun _ => h
            | succ k ih =>
              intro hk
              refine hstep d _ (by omega) hd ?_
              rw [show l - (k + 1) + 1 = l - k by omega]
              exact ih (by omega)
          exact (hzero d hd).1 (by simpa using key l le_rfl)
        · rintro (h' | ⟨e, he, hL, hR, hje⟩) <;> omega

section Values

variable {B : Type*} [Ring B]

open Classical in
/-- The entries of the top matrix at a corner are sums over climbing paths. -/
theorem topMatrix_cornerFamily_apply (z : (SmallVertex n → ℤ) → B) (a : Fin 3) (s t : Fin n) :
    topMatrix n (cornerFamily z a) s t =
      if t ≤ s then ∑ p ∈ Skein.climbingPaths ((t : ℕ) + 1) ((s : ℕ) + 1) true,
        z (fun b => (if n ≤ (t : ℕ) + b.1 a ∨
          Skein.IsWestOfPath ((t : ℕ) + 1) ((s : ℕ) + 1) p a b then (n : ℤ) else 0) - (b.1 a : ℤ))
      else 0 := by
  symm
  have hn : 0 < n := by have := s.2; omega
  split_ifs with hts
  · rw [topMatrix, Matrix.of_apply, transportSum,
      ← sum_eq_transportSum hn (show (s : ℕ) < 2 * n by omega) t.2 _
        (Skein.climbingPaths ((t : ℕ) + 1) ((s : ℕ) + 1) true)
        (fun p => regionExponent n s (cornerRegion n s t p))
        (fun p hp p' hp' h => cornerRegion_injective hn hp hp' h) fun v => ?_]
    · refine sum_congr rfl fun p _ => ?_
      simp only [cornerFamily]
      congr 2
      funext b
      have hs := coord_sum a b
      have e : n - (b.1 (a + 1) : ℕ) - b.1 (a + 2) = b.1 a := by omega
      simp only [regionExponent, cornerRegion, cornerPoint, cornerPair, Skein.IsWestOfPath, e]
      rw [if_neg (show ¬ n ≤ (s : ℕ) by omega), Nat.cast_sub (by omega : (b.1 (a + 1) : ℕ) ≤ n)]
      have hz : ((b.1 a : ℕ) : ℤ) = (n : ℤ) - (b.1 (a + 1) : ℕ) - (b.1 (a + 2) : ℕ) := by omega
      rw [sub_zero, ← hz]
      congr 1
      exact ite_congr (by rfl) (fun _ => rfl) (fun _ => rfl)
    · constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, isRegion_cornerRegion hts hp, rfl⟩
      · rintro ⟨χ, hχ, rfl⟩
        obtain ⟨p, hp, rfl⟩ := exists_cornerRegion hts hχ
        exact ⟨p, hp, rfl⟩
  · rw [topMatrix_eq_zero_of_lt _ (not_le.1 hts)]

open Classical in
/-- The entries of the bottom matrix at a corner are sums over climbing paths. -/
theorem bottomMatrix_cornerFamily_apply (z : (SmallVertex n → ℤ) → B) (a : Fin 3) (s t : Fin n) :
    bottomMatrix n (cornerFamily z (a + 1)) t s =
      if t ≤ s then ∑ p ∈ Skein.climbingPaths (n - (s : ℕ)) (n - (t : ℕ)) false,
        z (fun b => (if (b.1 a : ℕ) ≤ t ∨
          Skein.IsWestOfPath (n - (s : ℕ)) (n - (t : ℕ)) p a b then (n : ℤ) else 0) -
            ((n : ℤ) - b.1 a))
      else 0 := by
  symm
  have hn : 0 < n := by have := s.2; omega
  obtain ⟨h1, h2, -, -⟩ := fin_three_add a
  split_ifs with hts
  · rw [bottomMatrix, Matrix.of_apply, transportSum,
      ← sum_eq_transportSum hn (show n + (t : ℕ) < 2 * n by omega) s.2 _
        (Skein.climbingPaths (n - (s : ℕ)) (n - (t : ℕ)) false)
        (fun p => regionExponent n (n + t) (reverseRegion n s t p))
        (fun p hp p' hp' h => reverseRegion_injective hn hp hp' h) fun v => ?_]
    · refine sum_congr rfl fun p _ => ?_
      simp only [cornerFamily]
      congr 2
      funext b
      have hs := coord_sum a b
      simp only [regionExponent, reverseRegion, cornerPoint, cornerPair, Skein.IsWestOfPath, h1, h2,
        Nat.sub_sub_self (by omega : (b.1 (a + 2) : ℕ) ≤ n)]
      rw [if_pos (show n ≤ n + (t : ℕ) by omega), Nat.cast_sub (by omega : (b.1 (a + 2) : ℕ) ≤ n),
        sub_sub]
      congr 1
      · exact ite_congr (by rfl) (fun _ => rfl) (fun _ => rfl)
      · ring
    · constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, isRegion_reverseRegion hts hp, rfl⟩
      · rintro ⟨χ, hχ, rfl⟩
        obtain ⟨p, hp, rfl⟩ := exists_reverseRegion hχ
        exact ⟨p, hp, rfl⟩
  · have hnil : pathExponents n (n + t) s = [] := List.eq_nil_iff_forall_not_mem.2 fun v hv => by
      obtain ⟨χ, hχ, -⟩ := (mem_pathExponents_iff hn (by omega) s.2 v).1 hv
      exact hts (le_of_isRegion_bottom hχ)
    simp [bottomMatrix, transportSum, hnil]

variable {R : Type*} [CommRing R] {D : Type*} [TopologicalSpace D] {F E : Type*} [Fintype F]

/-- **The value on an arc with the corner on its left is an entry of a top matrix.** -/
theorem slnCornerValue_eq_topMatrix (w : Rˣ) (τ : IdealTriangulation D F E) (f : F) (a : Fin 3)
    (s t : Fin n) :
    Skein.slnCornerValue w τ f a s t = topMatrix n (cornerFamily
      (fun k => Skein.QuantumTorus.e w (τ.nForm n) (Skein.triangleExponent τ f k)) a) s t :=
  (topMatrix_cornerFamily_apply
    (fun k => Skein.QuantumTorus.e w (τ.nForm n) (Skein.triangleExponent τ f k)) a s t).symm

/-- **The value on an arc with the corner on its right is an entry of a bottom matrix.** -/
theorem slnReverseCornerValue_eq_bottomMatrix (w : Rˣ) (τ : IdealTriangulation D F E) (f : F)
    (a : Fin 3) (s t : Fin n) :
    Skein.slnReverseCornerValue w τ f a s t = bottomMatrix n (cornerFamily
      (fun k => Skein.QuantumTorus.e w (τ.nForm n) (Skein.triangleExponent τ f k)) (a + 1)) t s :=
  (bottomMatrix_cornerFamily_apply
    (fun k => Skein.QuantumTorus.e w (τ.nForm n) (Skein.triangleExponent τ f k)) a s t).symm

end Values

end SLnTriangle
