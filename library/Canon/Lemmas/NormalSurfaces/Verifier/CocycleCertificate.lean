/-
Certificates that every edge cocycle modulo a prime is exact.
-/
import Canon.Lemmas.NormalSurfaces.Cocycle.Cover
import Canon.Lemmas.NormalSurfaces.Verifier.SpanCertificate

/-!
# Certificates for the exactness of edge cocycles

A certificate gives for every corner a linear form on cochains, the potential of the corner, and
writes as combinations of the cocycle conditions the difference of every edge value and the
difference of its two potentials, and the difference of the potentials of two glued corners.
Then every cocycle is exact, and modulo a prime such a certificate exists as soon as this is so.

## Main definitions and results

* `NormalSurfaces.isExactnessCertificate`: the check, computed in polynomial time by
  `NormalSurfaces.polyTime_isExactnessCertificate`.
* `NormalSurfaces.isExactCocycle_of_certificate`: a certificate makes every cocycle exact.
* `NormalSurfaces.exists_exactnessCertificate`: the certificate of a gluing without cohomology.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

open Complexity Complexity.PCode NormalSurface

/-- The coefficient at `k` of the form that reads the entry `m`. -/
def unitCoef (m k : ℕ) : ℕ := if k = m then 1 else 0

/-- The cocycle conditions read from the list of a gluing: the coefficient at the end pair `k` of
the condition `r`.  The first `64 n` conditions add up the sides of triangles, the next `64 n`
compare glued edges; `p - 1` stands for minus one. -/
def cocycleCoef (p : ℕ) (c : List ℕ) (r k : ℕ) : ℕ :=
  if r < 64 * c.headI then
    unitCoef (pairCode (r / 64) (r / 16 % 4) (r / 4 % 4)) k +
      unitCoef (pairCode (r / 64) (r / 4 % 4) (r % 4)) k +
      (p - 1) * unitCoef (pairCode (r / 64) (r / 16 % 4) (r % 4)) k
  else
    let q := r - 64 * c.headI
    if (q / 16 % 4 == q / 4 % 4 || q / 16 % 4 == q % 4) = true then 0
    else
      unitCoef (pairCode (partnerAt c (q / 64) (q / 16 % 4))
        (imageAt c (q / 64) (q / 16 % 4) (q / 4 % 4))
        (imageAt c (q / 64) (q / 16 % 4) (q % 4))) k +
        (p - 1) * unitCoef (pairCode (q / 64) (q / 4 % 4) (q % 4)) k

/-- The coefficient at `k` of the potential of the corner `i` of the tetrahedron `t`. -/
def potentialCoef (P : List (List ℕ)) (t i k : ℕ) : ℕ := (P.getD (4 * t + i) []).getD k 0

/-- The form of the end pair `e`: its value less the difference of the potentials of its ends. -/
def edgeCoef (p : ℕ) (P : List (List ℕ)) (e k : ℕ) : ℕ :=
  unitCoef e k + (p - 1) * potentialCoef P (e / 16) (e % 4) k +
    potentialCoef P (e / 16) (e / 4 % 4) k

/-- The form of the corner `q % 4` at the face `q / 4 % 4` of the tetrahedron `q / 16`: the
difference of the potentials of the corner and of the corner glued to it. -/
def cornerCoef (p : ℕ) (c : List ℕ) (P : List (List ℕ)) (q k : ℕ) : ℕ :=
  if (q / 4 % 4 == q % 4) = true then 0
  else
    potentialCoef P (partnerAt c (q / 16) (q / 4 % 4))
      (imageAt c (q / 16) (q / 4 % 4) (q % 4)) k +
      (p - 1) * potentialCoef P (q / 16) (q % 4) k

/-- The check of a certificate: the potentials, the combinations for the end pairs and those for
the glued corners. -/
def isExactnessCertificate (p : ℕ) (c : List ℕ)
    (w : List (List ℕ) × List (List ℕ) × List (List ℕ)) : Bool :=
  allBelow (16 * c.headI) fun e =>
    isCombination p (16 * c.headI) (128 * c.headI) (cocycleCoef p c) (edgeCoef p w.1 e)
        (w.2.1.getD e []) &&
      isCombination p (16 * c.headI) (128 * c.headI) (cocycleCoef p c) (cornerCoef p c w.1 e)
        (w.2.2.getD e [])

section PolyTime

variable {α : Type} [PCode α] {c : α → List ℕ} {P : α → List (List ℕ)} {t i k m : α → ℕ}

/-- The coefficients of a reading form are computed in polynomial time. -/
@[fun_prop]
theorem polyTime_unitCoef (hm : PolyTime m) (hk : PolyTime k) :
    PolyTime fun x => unitCoef (m x) (k x) :=
  PolyTime.ite (hk.natEq hm) (polyTime_const 1) (polyTime_const 0)

/-- The coefficients of a potential are read in polynomial time. -/
@[fun_prop]
theorem polyTime_potentialCoef (hP : PolyTime P) (ht : PolyTime t) (hi : PolyTime i)
    (hk : PolyTime k) : PolyTime fun x => potentialCoef (P x) (t x) (i x) (k x) :=
  polyTime_getD_nat (polyTime_getD_nat hP (((polyTime_const 4).mul ht).add hi)) hk

/-- The coefficients of the cocycle conditions are computed in polynomial time. -/
theorem polyTime_cocycleCoef (p : ℕ) (hc : PolyTime c) {r : α → ℕ} (hr : PolyTime r)
    (hk : PolyTime k) : PolyTime fun x => cocycleCoef p (c x) (r x) (k x) := by
  have hn : PolyTime fun x => 64 * (c x).headI := (polyTime_const 64).mul (polyTime_headI hc)
  have hq := hr.natSub hn
  have digit := fun {u : α → ℕ} (hu : PolyTime u) (d : ℕ) =>
    PolyTime.natMod (PolyTime.natDiv hu (polyTime_const d)) (polyTime_const 4)
  have low := fun {u : α → ℕ} (hu : PolyTime u) => PolyTime.natMod hu (polyTime_const 4)
  have tet := fun {u : α → ℕ} (hu : PolyTime u) => PolyTime.natDiv hu (polyTime_const 64)
  have minus := fun {u : α → ℕ} (hu : PolyTime u) => (polyTime_const (p - 1)).mul hu
  refine PolyTime.ite (hr.natLT hn) ?_ (PolyTime.ite
    (((polyTime_natBeq (digit hq 16) (digit hq 4)).bor
      (polyTime_natBeq (digit hq 16) (low hq))).congr fun x => Bool.decide_eq_true.symm)
    (polyTime_const 0) ?_)
  · exact ((polyTime_unitCoef (polyTime_pairCode (tet hr) (digit hr 16) (digit hr 4)) hk).add
      (polyTime_unitCoef (polyTime_pairCode (tet hr) (digit hr 4) (low hr)) hk)).add
      (minus (polyTime_unitCoef (polyTime_pairCode (tet hr) (digit hr 16) (low hr)) hk))
  · exact (polyTime_unitCoef (polyTime_pairCode (polyTime_partnerAt hc (tet hq) (digit hq 16))
      (polyTime_imageAt hc (tet hq) (digit hq 16) (digit hq 4))
      (polyTime_imageAt hc (tet hq) (digit hq 16) (low hq))) hk).add
      (minus (polyTime_unitCoef (polyTime_pairCode (tet hq) (digit hq 4) (low hq)) hk))

/-- **Certificates of exactness are checked in polynomial time.** -/
theorem polyTime_isExactnessCertificate (p : ℕ)
    {w : α → List (List ℕ) × List (List ℕ) × List (List ℕ)} (hc : PolyTime c) (hw : PolyTime w)
    (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => isExactnessCertificate p (c x) (w x) := by
  have hn := polyTime_unary_headI hc hle
  have hN := (polyTime_unary_mul 16 hn).comp (PolyTime.fst' (α := α) (β := ℕ))
  have hR := (polyTime_unary_mul 128 hn).comp (PolyTime.fst' (α := α) (β := ℕ))
  have hrel : PolyTime fun q : ((α × ℕ) × ℕ) × ℕ => cocycleCoef p (c q.1.1.1) q.2 q.1.2 :=
    polyTime_cocycleCoef p (hc.comp (PolyTime.fst'.comp (PolyTime.fst'.comp PolyTime.fst')))
      PolyTime.snd' (PolyTime.snd'.comp PolyTime.fst')
  -- the variables are `(x, e), k`
  have hx : PolyTime fun q : (α × ℕ) × ℕ => q.1.1 := PolyTime.fst'.comp PolyTime.fst'
  have he : PolyTime fun q : (α × ℕ) × ℕ => q.1.2 := PolyTime.snd'.comp PolyTime.fst'
  have hk : PolyTime fun q : (α × ℕ) × ℕ => q.2 := PolyTime.snd'
  have hP : PolyTime fun q : (α × ℕ) × ℕ => (w q.1.1).1 := (hw.comp hx).fst
  have ht := PolyTime.natDiv he (polyTime_const 16)
  have ha := PolyTime.natMod (PolyTime.natDiv he (polyTime_const 4)) (polyTime_const 4)
  have hb := PolyTime.natMod he (polyTime_const 4)
  have minus := fun {u : (α × ℕ) × ℕ → ℕ} (hu : PolyTime u) => (polyTime_const (p - 1)).mul hu
  have hedge : PolyTime fun q : (α × ℕ) × ℕ => edgeCoef p (w q.1.1).1 q.1.2 q.2 :=
    ((polyTime_unitCoef he hk).add (minus (polyTime_potentialCoef hP ht hb hk))).add
      (polyTime_potentialCoef hP ht ha hk)
  have hcorner : PolyTime fun q : (α × ℕ) × ℕ =>
      cornerCoef p (c q.1.1) (w q.1.1).1 q.1.2 q.2 :=
    PolyTime.ite ((polyTime_natBeq ha hb).congr fun _ => Bool.decide_eq_true.symm)
      (polyTime_const 0)
      ((polyTime_potentialCoef hP (polyTime_partnerAt (hc.comp hx) ht ha)
        (polyTime_imageAt (hc.comp hx) ht ha hb) hk).add
        (minus (polyTime_potentialCoef hP ht hb hk)))
  have hfac := fun {u : α → List (List ℕ)} (hu : PolyTime u) =>
    polyTime_getD_nat (d := ([] : List ℕ)) (hu.comp (PolyTime.fst' (β := ℕ))) PolyTime.snd'
  exact polyTime_allBelow (polyTime_unary_mul 16 hn)
    ((polyTime_isCombination p hN hR hrel hedge (hfac hw.snd.fst)).band
      (polyTime_isCombination p hN hR hrel hcorner (hfac hw.snd.snd)))

end PolyTime

variable {n p : ℕ} (g : TetrahedralGluing (Fin n))

/-- The sum that a reading form takes on a vector. -/
theorem sum_unitCoef_mul {N : ℕ} {m : ℕ} (hm : m < N) (v : ℕ → ZMod p) :
    ∑ k ∈ Finset.range N, (unitCoef m k : ZMod p) * v k = v m := by
  rw [Finset.sum_eq_single m (fun k _ hk => by simp [unitCoef, hk])
    (fun h => absurd (Finset.mem_range.2 hm) h)]
  simp [unitCoef]

/-- Minus one times a number modulo `p`. -/
theorem natCast_pred_mul [NeZero p] (a : ℕ) : (((p - 1) * a : ℕ) : ZMod p) = -a := by
  rw [Nat.cast_mul, Nat.cast_sub (NeZero.pos p), ZMod.natCast_self]
  simp

/-- The values of a cochain at the numbers of the end pairs. -/
def cochainVector (u : Fin n → Fin 4 → Fin 4 → ZMod p) (k : ℕ) : ZMod p :=
  if hk : k < 16 * n then
    let e := TetrahedralGluing.codePair ⟨k, hk⟩
    u e.1 e.2.1 e.2.2
  else 0

/-- The value at the number of an end pair. -/
theorem cochainVector_pairCode (u : Fin n → Fin 4 → Fin 4 → ZMod p) (t : Fin n) (i j : Fin 4) :
    cochainVector u (pairCode t i j) = u t i j := by
  rw [cochainVector, dif_pos (TetrahedralGluing.pairCode_lt (t, i, j))]
  change (fun e : Fin n × Fin 4 × Fin 4 => u e.1 e.2.1 e.2.2)
    (TetrahedralGluing.codePair (TetrahedralGluing.pairIndex (t, i, j))) = _
  rw [TetrahedralGluing.codePair_pairIndex]

/-- The cochain of a vector. -/
def vectorCochain (v : ℕ → ZMod p) (t : Fin n) (i j : Fin 4) : ZMod p := v (pairCode t i j)

variable [NeZero p]

/-- The value of a condition that adds up the sides of a triangle. -/
theorem sum_cocycleCoef_add (t : Fin n) (i j l : Fin 4) (v : ℕ → ZMod p) :
    ∑ k ∈ Finset.range (16 * n),
      (cocycleCoef p g.numberList (64 * t + 16 * i + 4 * j + l) k : ZMod p) * v k =
      vectorCochain v t i j + vectorCochain v t j l - vectorCochain v t i l := by
  have h : (64 * (t : ℕ) + 16 * i + 4 * j + l) < 64 * n := by omega
  simp only [cocycleCoef, g.headI_numberList, if_pos h,
    show (64 * (t : ℕ) + 16 * i + 4 * j + l) / 64 = t by omega,
    show (64 * (t : ℕ) + 16 * i + 4 * j + l) / 16 % 4 = i by omega,
    show (64 * (t : ℕ) + 16 * i + 4 * j + l) / 4 % 4 = j by omega,
    show (64 * (t : ℕ) + 16 * i + 4 * j + l) % 4 = l by omega,
    Nat.cast_add, natCast_pred_mul, add_mul, neg_mul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, sum_unitCoef_mul (TetrahedralGluing.pairCode_lt (t, i, j)),
    sum_unitCoef_mul (TetrahedralGluing.pairCode_lt (t, j, l)),
    sum_unitCoef_mul (TetrahedralGluing.pairCode_lt (t, i, l)), vectorCochain]
  ring

/-- The value of a condition that compares two glued edges. -/
theorem sum_cocycleCoef_glued (t : Fin n) {a i j : Fin 4} (hi : i ≠ a) (hj : j ≠ a)
    (v : ℕ → ZMod p) :
    ∑ k ∈ Finset.range (16 * n),
      (cocycleCoef p g.numberList (64 * n + (64 * t + 16 * a + 4 * i + j)) k : ZMod p) * v k =
      vectorCochain v (g.partner (t, a)).1 (g.vertexMap (t, a) i) (g.vertexMap (t, a) j) -
        vectorCochain v t i j := by
  have h : ¬(64 * n + (64 * (t : ℕ) + 16 * a + 4 * i + j) < 64 * n) := by omega
  have hai : ¬((a : ℕ) = i) := fun e => hi (Fin.ext e.symm)
  have haj : ¬((a : ℕ) = j) := fun e => hj (Fin.ext e.symm)
  simp only [cocycleCoef, g.headI_numberList, if_neg h,
    Nat.add_sub_cancel_left, show (64 * (t : ℕ) + 16 * a + 4 * i + j) / 64 = t by omega,
    show (64 * (t : ℕ) + 16 * a + 4 * i + j) / 16 % 4 = a by omega,
    show (64 * (t : ℕ) + 16 * a + 4 * i + j) / 4 % 4 = i by omega,
    show (64 * (t : ℕ) + 16 * a + 4 * i + j) % 4 = j by omega,
    Bool.or_eq_true, beq_iff_eq, hai, haj, or_self, if_false, g.partnerAt_numberList,
    g.imageAt_numberList, Nat.cast_add, natCast_pred_mul, add_mul, neg_mul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib,
    sum_unitCoef_mul (TetrahedralGluing.pairCode_lt
      ((g.partner (t, a)).1, g.vertexMap (t, a) i, g.vertexMap (t, a) j)),
    sum_unitCoef_mul (TetrahedralGluing.pairCode_lt (t, i, j)), vectorCochain]
  ring

/-- A vector killed by all conditions is that of a cocycle. -/
theorem isEdgeCocycle_vectorCochain {v : ℕ → ZMod p}
    (hv : ∀ r < 128 * n,
      ∑ k ∈ Finset.range (16 * n), (cocycleCoef p g.numberList r k : ZMod p) * v k = 0) :
    IsEdgeCocycle g (vectorCochain v) where
  add t i j l := sub_eq_zero.1
    ((sum_cocycleCoef_add g t i j l v).symm.trans (hv _ (by omega)))
  glued f i j hi hj := sub_eq_zero.1
    ((sum_cocycleCoef_glued g f.1 hi hj v).symm.trans (hv _ (by omega)))

/-- The vector of a cocycle is killed by all conditions. -/
theorem IsEdgeCocycle.sum_cocycleCoef_eq_zero {u : Fin n → Fin 4 → Fin 4 → ZMod p}
    (hu : IsEdgeCocycle g u) (r : ℕ) (hr : r < 128 * n) :
    ∑ k ∈ Finset.range (16 * n),
      (cocycleCoef p g.numberList r k : ZMod p) * cochainVector u k = 0 := by
  have hvec : vectorCochain (cochainVector u) = u :=
    funext fun t => funext fun i => funext fun j => cochainVector_pairCode u t i j
  rcases lt_or_ge r (64 * n) with h | h
  · have := sum_cocycleCoef_add g ⟨r / 64, by omega⟩ ⟨r / 16 % 4, by omega⟩ ⟨r / 4 % 4, by omega⟩
      ⟨r % 4, by omega⟩ (cochainVector u)
    rw [show 64 * (r / 64) + 16 * (r / 16 % 4) + 4 * (r / 4 % 4) + r % 4 = r by omega, hvec,
      hu.add, sub_self] at this
    exact this
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
    by_cases ha : q / 16 % 4 = q / 4 % 4 ∨ q / 16 % 4 = q % 4
    · simp [cocycleCoef, g.headI_numberList, ha]
    · have := sum_cocycleCoef_glued g ⟨q / 64, by omega⟩ (a := ⟨q / 16 % 4, by omega⟩)
        (i := ⟨q / 4 % 4, by omega⟩) (j := ⟨q % 4, by omega⟩)
        (fun e => ha (Or.inl (congrArg Fin.val e).symm))
        (fun e => ha (Or.inr (congrArg Fin.val e).symm)) (cochainVector u)
      rw [show 64 * (q / 64) + 16 * (q / 16 % 4) + 4 * (q / 4 % 4) + q % 4 = q by omega, hvec,
        hu.glued (_, _) _ _ (fun e => ha (Or.inl (congrArg Fin.val e).symm))
          (fun e => ha (Or.inr (congrArg Fin.val e).symm)), sub_self] at this
      exact this

/-- The digits of the number of an end pair. -/
theorem pairCode_digits (t : Fin n) (i j : Fin 4) :
    pairCode t i j / 16 = t ∧ pairCode t i j / 4 % 4 = i ∧ pairCode t i j % 4 = j := by
  simp only [pairCode]
  omega

/-- The value of the form of an end pair. -/
theorem sum_edgeCoef (P : List (List ℕ)) (t : Fin n) (i j : Fin 4) (v : ℕ → ZMod p) :
    ∑ k ∈ Finset.range (16 * n), (edgeCoef p P (pairCode t i j) k : ZMod p) * v k =
      vectorCochain v t i j -
        ∑ k ∈ Finset.range (16 * n), (potentialCoef P t j k : ZMod p) * v k +
        ∑ k ∈ Finset.range (16 * n), (potentialCoef P t i k : ZMod p) * v k := by
  obtain ⟨e₁, e₂, e₃⟩ := pairCode_digits t i j
  simp only [edgeCoef, e₁, e₂, e₃,
    Nat.cast_add, natCast_pred_mul, add_mul, neg_mul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, sum_unitCoef_mul (TetrahedralGluing.pairCode_lt (t, i, j)),
    vectorCochain]
  ring

/-- The value of the form of a glued corner. -/
theorem sum_cornerCoef (P : List (List ℕ)) (t : Fin n) {a i : Fin 4} (hi : i ≠ a)
    (v : ℕ → ZMod p) :
    ∑ k ∈ Finset.range (16 * n),
      (cornerCoef p g.numberList P (pairCode t a i) k : ZMod p) * v k =
      (∑ k ∈ Finset.range (16 * n), (potentialCoef P (g.partner (t, a)).1
          (g.vertexMap (t, a) i) k : ZMod p) * v k) -
        ∑ k ∈ Finset.range (16 * n), (potentialCoef P t i k : ZMod p) * v k := by
  have hai : ¬((a : ℕ) = i) := fun e => hi (Fin.ext e.symm)
  obtain ⟨e₁, e₂, e₃⟩ := pairCode_digits t a i
  simp only [cornerCoef, e₁, e₂, e₃, beq_iff_eq, hai, if_false,
    g.partnerAt_numberList, g.imageAt_numberList, Nat.cast_add, natCast_pred_mul, add_mul,
    neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- **A certificate makes every cocycle exact.** -/
theorem isExactCocycle_of_certificate {w : List (List ℕ) × List (List ℕ) × List (List ℕ)}
    (h : isExactnessCertificate p g.numberList w = true)
    {u : Fin n → Fin 4 → Fin 4 → ZMod p} (hu : IsEdgeCocycle g u) : IsExactCocycle g u := by
  simp only [isExactnessCertificate, g.headI_numberList, allBelow_iff, Bool.and_eq_true] at h
  have hv : ∀ r < 128 * n, ∑ k ∈ Finset.range (16 * n),
      (cocycleCoef p g.numberList r k : ZMod p) * cochainVector u k = 0 :=
    hu.sum_cocycleCoef_eq_zero g
  refine ⟨fun t i => ∑ k ∈ Finset.range (16 * n),
    (potentialCoef w.1 t i k : ZMod p) * cochainVector u k, fun f i hi => ?_, fun t i j => ?_⟩
  · exact sub_eq_zero.1 ((sum_cornerCoef g w.1 f.1 hi _).symm.trans
      (sum_mul_eq_zero_of_isCombination
        (h _ (TetrahedralGluing.pairCode_lt (f.1, f.2, i))).2 _ hv))
  · have := (sum_edgeCoef (p := p) w.1 t i j (cochainVector u)).symm.trans
      (sum_mul_eq_zero_of_isCombination (h _ (TetrahedralGluing.pairCode_lt (t, i, j))).1 _ hv)
    rw [vectorCochain, cochainVector_pairCode] at this
    linear_combination this

/-- The cochains that are edge cocycles. -/
def cocycleSubmodule : Submodule (ZMod p) (Fin n → Fin 4 → Fin 4 → ZMod p) where
  carrier := {u | IsEdgeCocycle g u}
  zero_mem' := ⟨fun _ _ _ _ => add_zero 0, fun _ _ _ _ _ => rfl⟩
  add_mem' {u v} hu hv :=
    ⟨fun t i j k => by
      simp only [Pi.add_apply, ← hu.add t i j k, ← hv.add t i j k]
      abel,
    fun f i j hi hj => by simp only [Pi.add_apply, hu.glued f i j hi hj, hv.glued f i j hi hj]⟩
  smul_mem' a u hu :=
    ⟨fun t i j k => by simp only [Pi.smul_apply, ← hu.add t i j k, smul_add],
    fun f i j hi hj => by simp only [Pi.smul_apply, hu.glued f i j hi hj]⟩

/-- The functions on the corners that agree across faces. -/
def potentialSubmodule : Submodule (ZMod p) (Fin n → Fin 4 → ZMod p) where
  carrier := {u | ∀ f : Fin n × Fin 4, ∀ i, i ≠ f.2 →
    u (g.partner f).1 (g.vertexMap f i) = u f.1 i}
  zero_mem' _ _ _ := rfl
  add_mem' hu hv f i hi := by simp only [Pi.add_apply, hu f i hi, hv f i hi]
  smul_mem' a _ hu f i hi := by simp only [Pi.smul_apply, hu f i hi]

/-- The coboundary of a function on the corners. -/
def coboundary : (Fin n → Fin 4 → ZMod p) →ₗ[ZMod p] Fin n → Fin 4 → Fin 4 → ZMod p where
  toFun u t i j := u t j - u t i
  map_add' _ _ := by ext; simp only [Pi.add_apply]; abel
  map_smul' _ _ := by ext; simp only [Pi.smul_apply, RingHom.id_apply, smul_sub]

/-- The cochain of a vector of fixed length. -/
def readVector : (Fin (16 * n) → ZMod p) →ₗ[ZMod p] Fin n → Fin 4 → Fin 4 → ZMod p where
  toFun v t i j := v (TetrahedralGluing.pairIndex (t, i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [NeZero p] in
/-- The coboundary of a function on the corners that agrees across faces is a cocycle. -/
theorem coboundary_mem {u : Fin n → Fin 4 → ZMod p} (hu : u ∈ potentialSubmodule g) :
    coboundary u ∈ cocycleSubmodule g :=
  ⟨fun t i j k => sub_add_sub_cancel' _ _ _, fun f i j hi hj => by
    simp only [coboundary, LinearMap.coe_mk, AddHom.coe_mk, hu f i hi, hu f j hj]⟩

omit [NeZero p] in
/-- When every cocycle modulo a prime is exact, the potentials depend linearly on the cochain. -/
theorem exists_linear_potential [Fact p.Prime]
    (h : ∀ u : Fin n → Fin 4 → Fin 4 → ZMod p, IsEdgeCocycle g u → IsExactCocycle g u) :
    ∃ π : (Fin n → Fin 4 → Fin 4 → ZMod p) →ₗ[ZMod p] Fin n → Fin 4 → ZMod p,
      ∀ u, IsEdgeCocycle g u → π u ∈ potentialSubmodule g ∧ coboundary (π u) = u := by
  let δ : potentialSubmodule (p := p) g →ₗ[ZMod p] cocycleSubmodule (p := p) g :=
    coboundary.restrict fun _ hu => coboundary_mem g hu
  have hδ : LinearMap.range δ = ⊤ := by
    refine LinearMap.range_eq_top.2 fun ⟨u, hu⟩ => ?_
    obtain ⟨w, hw, huw⟩ := h u hu
    exact ⟨⟨w, hw⟩, Subtype.ext (funext fun t => funext fun i => funext fun j => (huw t i j).symm)⟩
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective δ hδ
  obtain ⟨π, hπ⟩ := LinearMap.exists_extend
    ((potentialSubmodule (p := p) g).subtype ∘ₗ σ)
  refine ⟨π, fun u hu => ?_⟩
  have he : π u = (σ ⟨u, hu⟩ : Fin n → Fin 4 → ZMod p) := LinearMap.congr_fun hπ ⟨u, hu⟩
  refine ⟨he ▸ (σ ⟨u, hu⟩).2, ?_⟩
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hσ ⟨u, hu⟩)

/-- The rows of the potentials that depend linearly on the cochain. -/
def potentialRows (π : (Fin n → Fin 4 → Fin 4 → ZMod p) →ₗ[ZMod p] Fin n → Fin 4 → ZMod p) :
    List (List ℕ) :=
  List.ofFn fun q : Fin (4 * n) => List.ofFn fun k : Fin (16 * n) =>
    (π (readVector (Pi.single k 1)) ⟨q.val / 4, by omega⟩ ⟨q.val % 4, by omega⟩).val

/-- The value of a row of potentials. -/
theorem sum_potentialRows
    (π : (Fin n → Fin 4 → Fin 4 → ZMod p) →ₗ[ZMod p] Fin n → Fin 4 → ZMod p) (t : Fin n)
    (i : Fin 4) (v : ℕ → ZMod p) :
    ∑ k ∈ Finset.range (16 * n), (potentialCoef (potentialRows π) t i k : ZMod p) * v k =
      π (vectorCochain v) t i := by
  have hv : vectorCochain v = readVector fun k : Fin (16 * n) => v k := rfl
  conv_rhs => rw [hv, pi_eq_sum_univ' fun k : Fin (16 * n) => v k]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hq : 4 * (t : ℕ) + i < 4 * n := by omega
  rw [potentialCoef, potentialRows, List.getD_eq_getElem _ ([] : List ℕ) (by simpa using hq),
    List.getElem_ofFn, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn,
    ZMod.natCast_rightInverse _, mul_comm]
  simp only [show (4 * (t : ℕ) + i) / 4 = t by omega, show (4 * (t : ℕ) + i) % 4 = i by omega,
    Fin.eta]

/-- **The certificate of a gluing all of whose cocycles are exact.**  It has at most `16 n` rows,
each with at most `128 n` entries, all smaller than the prime. -/
theorem exists_exactnessCertificate [Fact p.Prime]
    (h : ∀ u : Fin n → Fin 4 → Fin 4 → ZMod p, IsEdgeCocycle g u → IsExactCocycle g u) :
    ∃ w : List (List ℕ) × List (List ℕ) × List (List ℕ),
      isExactnessCertificate p g.numberList w = true ∧
        ∀ L ∈ [w.1, w.2.1, w.2.2], L.length ≤ 16 * n ∧
          ∀ l ∈ L, l.length ≤ 128 * n ∧ ∀ x ∈ l, x < p := by
  obtain ⟨π, hπ⟩ := exists_linear_potential g h
  have hkill : ∀ tgt : ℕ → ℕ,
      (∀ v : ℕ → ZMod p, IsEdgeCocycle g (vectorCochain v) →
        ∑ k ∈ Finset.range (16 * n), (tgt k : ZMod p) * v k = 0) →
      ∃ f : List ℕ, (f.length = 128 * n ∧ ∀ x ∈ f, x < p) ∧
        isCombination p (16 * n) (128 * n) (cocycleCoef p g.numberList) tgt f = true :=
    fun tgt htgt => by
    obtain ⟨f, h₁, h₂, h₃⟩ := exists_isCombination (rel := cocycleCoef p g.numberList)
      fun v hv => htgt v (isEdgeCocycle_vectorCochain g hv)
    exact ⟨f, ⟨h₁, h₂⟩, h₃⟩
  have hedge : ∀ e : Fin (16 * n), ∃ f : List ℕ, (f.length = 128 * n ∧ ∀ x ∈ f, x < p) ∧
      isCombination p (16 * n) (128 * n) (cocycleCoef p g.numberList)
        (edgeCoef p (potentialRows π) e) f = true := fun e => by
    obtain ⟨⟨t, i, j⟩, rfl⟩ := Function.RightInverse.surjective
      (TetrahedralGluing.pairIndex_codePair (n := n)) e
    refine hkill _ fun v hv => ?_
    rw [show ((TetrahedralGluing.pairIndex (t, i, j) : Fin (16 * n)) : ℕ) = pairCode t i j from rfl,
      sum_edgeCoef, sum_potentialRows, sum_potentialRows]
    have := congrFun (congrFun (congrFun (hπ _ hv).2 t) i) j
    simp only [coboundary, LinearMap.coe_mk, AddHom.coe_mk] at this
    linear_combination -this
  have hcorner : ∀ e : Fin (16 * n), ∃ f : List ℕ, (f.length = 128 * n ∧ ∀ x ∈ f, x < p) ∧
      isCombination p (16 * n) (128 * n) (cocycleCoef p g.numberList)
        (cornerCoef p g.numberList (potentialRows π) e) f = true := fun e => by
    obtain ⟨⟨t, a, i⟩, rfl⟩ := Function.RightInverse.surjective
      (TetrahedralGluing.pairIndex_codePair (n := n)) e
    refine hkill _ fun v hv => ?_
    rw [show ((TetrahedralGluing.pairIndex (t, a, i) : Fin (16 * n)) : ℕ) = pairCode t a i from rfl]
    rcases eq_or_ne i a with rfl | hia
    · simp [cornerCoef, (pairCode_digits t i i).2.1, (pairCode_digits t i i).2.2]
    · rw [sum_cornerCoef g _ t hia, sum_potentialRows, sum_potentialRows,
        (hπ _ hv).1 (t, a) i hia, sub_self]
  choose E hE hE' using hedge
  choose K hK hK' using hcorner
  refine ⟨(potentialRows π, List.ofFn E, List.ofFn K), ?_, ?_⟩
  · rw [isExactnessCertificate, g.headI_numberList, allBelow_iff_forall_fin]
    intro e
    rw [Bool.and_eq_true, List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp),
      List.getElem_ofFn, List.getElem_ofFn]
    exact ⟨hE' e, hK' e⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by simp [potentialRows]; omega, ?_⟩, ⟨by simp, ?_⟩, ⟨by simp, ?_⟩⟩
    · simp only [potentialRows, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
      exact fun q => ⟨by simp; omega, fun k => ZMod.val_lt _⟩
    · simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
      exact fun q => ⟨(hE q).1.le, (hE q).2⟩
    · simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
      exact fun q => ⟨(hK q).1.le, (hK q).2⟩

end NormalSurfaces
