/-
The monodromy as the product of the corner values of the cut surface.
-/
import Canon.Lemmas.QuantumTrace.SLn.SnakeCorner
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# The monodromy and the faces of the cut surface

Split the root of every small vertex of the surface into roots of its lifts to the faces.  The
edge matrix of a crossing is then the leaving matrix of the face left behind times the entering
matrix of the next, so the trace of the monodromy of a closed itinerary is the trace of the
product of the steps through the faces.

## Main results

* `Skein.SnakePaths.crossingMatrix_eq_mul`: the edge matrix of a crossing factors.
* `Skein.SnakePaths.trace_monodromy`: the trace of the monodromy as a product of steps.
-/

open Finset Surface Surface.IdealTriangulation

noncomputable section

namespace Skein.SnakePaths

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {A : Type*} [CommRing A] {n : ℕ}

/-- The coordinate in a face is that of the roots at its small vertices. -/
theorem coordinateAt_eq (x : lam.smallVertices n → Aˣ) (f : F) (c : Fin 3 → ℕ) :
    lam.coordinateAt x f c = coord (fun b => x (lam.smallVertex f b)) c :=
  rfl

/-- The small vertex of a side with the given coordinate at its first end. -/
def sideVertex (k : Fin 3) (j : ℕ) (h0 : 0 < j) (hj : j < n) : SmallVertex n :=
  ⟨fun i => if i = k then ⟨j, hj⟩ else if i = k + 1 then ⟨n - j, by omega⟩ else ⟨0, by omega⟩,
    by fin_cases k <;> simp <;> omega⟩

/-- The barycentric coordinates of a vertex on a side. -/
theorem sideVertex_apply (k : Fin 3) (j : ℕ) (h0 : 0 < j) (hj : j < n) (i : Fin 3) :
    (((sideVertex k j h0 hj).1 i : Fin n) : ℕ) =
      if i = k then j else if i = k + 1 then n - j else 0 := by
  rw [sideVertex]
  simp only
  split_ifs <;> rfl

variable [Fintype F]

open Classical in
/-- The two lifts of a small vertex of an interior edge. -/
theorem filter_smallVertex_eq {f g : F} {e a : Fin 3} (hside : lam.side f e = lam.side g a)
    (hne : (f, e) ≠ (g, a)) {j : ℕ} (h0 : 0 < j) (hj : j < n) :
    (univ.filter fun p : F × SmallVertex n =>
        lam.smallVertex p.1 p.2 = lam.smallVertex g (sideVertex a j h0 hj)) =
      {(g, sideVertex a j h0 hj), (f, sideVertex e (n - j) (by omega) (by omega))} := by
  set b := sideVertex a j h0 hj
  set b' := sideVertex e (n - j) (by omega : 0 < n - j) (by omega : n - j < n)
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hne3 : ∀ k : Fin 3, k + 2 ≠ k ∧ k + 2 ≠ k + 1 ∧ k + 1 ≠ k := by decide
  have hpt : ∀ (v : SmallVertex n) (k : Fin 3), (v.point : Fin 3 → ℝ) k = (v.1 k : ℕ) / n :=
    fun v k => rfl
  have hinj : ∀ v w : SmallVertex n, v.point = w.point → v = w := fun v w h => by
    refine Subtype.ext (funext fun k => Fin.ext ?_)
    have := congrFun (congrArg Subtype.val h) k
    rw [hpt, hpt, div_left_inj' hn.ne'] at this
    exact_mod_cast this
  have hb0 : ((b.1 (a + 2) : Fin n) : ℕ) = 0 := by
    simp [b, sideVertex_apply, hne3 a]
  have glue : SideGlued lam.side ⟨g, b.point⟩ ⟨f, b'.point⟩ := by
    refine ⟨a, e, hne.symm, hside.symm, ?_, ?_, ?_, ?_⟩ <;>
      simp [hpt, b, b', sideVertex_apply, hne3, hn.ne']
    rw [Nat.cast_sub hj.le, sub_sub_cancel]
  ext ⟨h, v⟩
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
  refine ⟨fun heq => ?_, ?_⟩
  · rcases (lam.faceMap_eq_faceMap_iff).1 (congrArg Subtype.val heq).symm with
      ⟨rfl, hv⟩ | ⟨k, l, hkl, hs, hk, hl, hl0, hl1⟩
    · exact Or.inl ⟨rfl, (hinj _ _ hv).symm⟩
    · right
      have hkpt : (b.point : Fin 3 → ℝ) (a + 2) = 0 := by simp [hpt, hb0]
      have hka : k = a := side_unique b.point.2 hk hkpt
      subst hka
      rcases lam.side_le_two (h, l) (g, k) (f, e) hs.symm hside.symm with h1 | h1 | h1
      · exact absurd h1.symm hkl
      · exact absurd h1.symm hne
      · simp only [Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        refine ⟨rfl, hinj _ _ (Subtype.ext (fin3_ext_cyclic l ?_ ?_ ?_))⟩
        · rw [hl0]
          simp [hpt, b, b', sideVertex_apply, hne3]
        · rw [hl1]
          simp [hpt, b, b', sideVertex_apply, hne3]
          rw [Nat.cast_sub hj.le, sub_sub_cancel]
        · rw [hl]
          simp [hpt, b', sideVertex_apply, hne3]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Subtype.ext ((lam.faceMap_eq_faceMap_iff).2 (Or.inr glue)).symm

open Classical in
/-- **The edge matrix of a crossing factors** into the two faces of the edge. -/
theorem crossingMatrix_eq_mul (x : lam.smallVertices n → Aˣ) (y : F → SmallVertex n → Aˣ)
    (hy : ∀ v, x v = ∏ p ∈ univ.filter (fun p : F × SmallVertex n =>
      lam.smallVertex p.1 p.2 = v), y p.1 p.2)
    {f g : F} {e a : Fin 3} (hside : lam.side f e = lam.side g a) (hne : (f, e) ≠ (g, a)) :
    lam.crossingMatrix x g a = leaveMatrix (y f) e * enterMatrix (y g) a := by
  have hx : lam.crossingMatrix x g a = enterMatrix (fun b => x (lam.smallVertex g b)) a := rfl
  rw [hx, enterMatrix_eq, enterMatrix_eq, leaveMatrix_eq, Matrix.diagonal_mul_diagonal]
  refine congrArg _ (funext fun r => ?_)
  rw [← Units.val_mul, stripWeight, stripWeight, stripWeight, ← prod_mul_distrib]
  refine congrArg Units.val (prod_congr rfl fun j _ => ?_)
  simp only [Fin.is_lt, if_true, pathFactor]
  rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
  · simp [h0]
  rw [← mul_zpow]
  congr 1
  have hj := j.isLt
  have h1 : ∀ k : Fin 3, k + 1 ≠ k := by decide
  rw [coord_apply _ (sideVertex a j h0 hj) (fun k => (sideVertex_apply a j h0 hj k).symm),
    coord_apply _ (sideVertex a j h0 hj) (fun k => (sideVertex_apply a j h0 hj k).symm),
    coord_apply _ (sideVertex e (n - j) (by omega) (by omega)) (fun k => ?_),
    hy, filter_smallVertex_eq hside hne h0 hj, prod_pair (fun h => ?_), mul_comm]
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    refine hne (Prod.ext rfl ?_)
    have hae : a ≠ e := fun e' => hne (Prod.ext rfl e'.symm)
    have h3 := congrArg (fun v : SmallVertex n => ((v.1 (e + 2) : Fin n) : ℕ)) h2
    have he : ∀ k : Fin 3, k + 2 ≠ k ∧ k + 2 ≠ k + 1 := by decide
    simp only [sideVertex_apply, if_neg (he e).1, if_neg (he e).2] at h3
    have hcase : ∀ a e : Fin 3, a ≠ e → e + 2 = a ∨ e + 2 = a + 1 := by decide
    rcases hcase a e hae with h4 | h4
    · rw [if_pos h4] at h3
      omega
    · rw [if_neg (fun e' => h1 a (h4 ▸ e')), if_pos h4] at h3
      omega
  · rw [sideVertex_apply, Nat.sub_sub_self hj.le]
    rcases eq_or_ne k e with rfl | hke
    · simp [(h1 k).symm]
    · simp [hke]

/-- The leaving matrix is invertible. -/
theorem isUnit_leaveMatrix (y : SmallVertex n → Aˣ) (e : Fin 3) :
    IsUnit (leaveMatrix y e : Matrix (Fin n) (Fin n) A) := by
  rw [leaveMatrix_eq, Matrix.isUnit_diagonal]
  exact ⟨⟨fun r => _, fun r => ↑(stripWeight (fun j => coord y fun k =>
    if k = e + 1 then j else if k = e then n - j else 0) n r)⁻¹,
    funext fun r => Units.mul_inv _, funext fun r => Units.inv_mul _⟩, rfl⟩

open Classical in
/-- The turn matrix of a face only sees its own lifts. -/
theorem turnMatrix_eq_insideMatrix (x : lam.smallVertices n → Aˣ) (y : F → SmallVertex n → Aˣ)
    (hy : ∀ v, x v = ∏ p ∈ univ.filter (fun p : F × SmallVertex n =>
      lam.smallVertex p.1 p.2 = v), y p.1 p.2) (f : F) (a : Fin 3) (left : Bool) :
    lam.turnMatrix x f a left = insideMatrix (y f) a left := by
  refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
  refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
  rw [List.mem_reverse, List.mem_range] at hi
  rw [List.mem_range] at hj
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · cases left <;> ext r c <;> simp [leftSnake, rightSnake, not_le.2 r.isLt]
  · rw [coordinateAt_eq]
    set c : Fin 3 → ℕ := fun k => if k = a + 2 then n - 1 - i
      else if k = (bif left then a else a + 1) then j else i + 1 - j
    have hpos : ∀ k, 0 < c k ∧ c k < n := fun k => by
      simp only [c]
      split_ifs <;> omega
    have hsum : c 0 + c 1 + c 2 = n := by
      cases left <;> fin_cases a <;> simp [c] <;> omega
    let b : SmallVertex n := ⟨fun k => ⟨c k, (hpos k).2⟩, hsum⟩
    rw [coord_apply _ b (fun k => rfl), coord_apply _ b (fun k => rfl), hy,
      prod_eq_single (f, b) (fun p hp hne => ?_) (fun h => absurd (by simp) h)]
    rw [mem_filter] at hp
    have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    obtain ⟨h1, h2⟩ := lam.eq_of_faceMap_eq_of_pos (x := b.point)
      (fun k => div_pos (by exact_mod_cast (hpos k).1) hn) (congrArg Subtype.val hp.2).symm
    refine absurd (Prod.ext h1.symm (Subtype.ext (funext fun k => Fin.ext ?_))) hne
    have := congrFun (congrArg Subtype.val h2) k
    change ((b.1 k : ℕ) : ℝ) / n = ((p.2.1 k : ℕ) : ℝ) / n at this
    rw [div_left_inj' hn.ne'] at this
    exact_mod_cast this.symm

open Classical in
/-- The edge matrices and turns of a chain of steps, closed by the last leaving matrix. -/
theorem prod_mul_leaveMatrix (x : lam.smallVertices n → Aˣ) (y : F → SmallVertex n → Aˣ)
    (hy : ∀ v, x v = ∏ p ∈ univ.filter (fun p : F × SmallVertex n =>
      lam.smallVertex p.1 p.2 = v), y p.1 p.2) :
    ∀ (s : F × Fin 3 × Bool) (l : List (F × Fin 3 × Bool)),
      List.IsChain (fun s s' : F × Fin 3 × Bool =>
        lam.side s.1 (exitSide s.2.1 s.2.2) = lam.side s'.1 s'.2.1 ∧
          (s.1, exitSide s.2.1 s.2.2) ≠ (s'.1, s'.2.1)) (s :: l) →
      (l.map fun t => lam.crossingMatrix x t.1 t.2.1 * lam.turnMatrix x t.1 t.2.1 t.2.2).prod *
          leaveMatrix (y ((s :: l).getLast (List.cons_ne_nil s l)).1)
            (exitSide ((s :: l).getLast (List.cons_ne_nil s l)).2.1
              ((s :: l).getLast (List.cons_ne_nil s l)).2.2) =
        leaveMatrix (y s.1) (exitSide s.2.1 s.2.2) *
          (l.map fun t => stepMatrix (y t.1) t.2.1 t.2.2).prod
  | s, [], _ => by simp
  | s, t :: l, h => by
    rw [List.isChain_cons_cons] at h
    have ih := prod_mul_leaveMatrix x y hy t l h.2
    simp only [List.map_cons, List.prod_cons, List.getLast_cons (List.cons_ne_nil t l)]
    rw [mul_assoc, ih, crossingMatrix_eq_mul x y hy h.1.1 h.1.2,
      turnMatrix_eq_insideMatrix x y hy, stepMatrix]
    simp only [mul_assoc]

open Classical in
/-- **The monodromy and the cut surface.**  If the root of every small vertex is the product of
the roots `y` of its lifts, then the trace of the monodromy of a closed itinerary is the trace of
the product of the steps through the faces. -/
theorem trace_monodromy (x : lam.smallVertices n → Aˣ) (y : F → SmallVertex n → Aˣ)
    (hy : ∀ v, x v = ∏ p ∈ univ.filter (fun p : F × SmallVertex n =>
      lam.smallVertex p.1 p.2 = v), y p.1 p.2)
    (l : List (F × Fin 3 × Bool))
    (hl : ∀ (i : ℕ) (hi : i < l.length),
      lam.side l[i].1 (exitSide l[i].2.1 l[i].2.2) =
          lam.side (l[(i + 1) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))).1
            (l[(i + 1) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))).2.1 ∧
        (l[i].1, exitSide l[i].2.1 l[i].2.2) ≠
          ((l[(i + 1) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))).1,
            (l[(i + 1) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))).2.1)) :
    (lam.monodromy n x (l.map fun s => (s.1, s.2.1, some s.2.2, 0))).trace =
      ((l.map fun t => stepMatrix (y t.1) t.2.1 t.2.2).prod).trace := by
  rcases l.eq_nil_or_concat with rfl | ⟨l', t, rfl⟩
  · simp [monodromy]
  · rw [List.concat_eq_append] at hl ⊢
    have hchain : List.IsChain (fun s s' : F × Fin 3 × Bool =>
        lam.side s.1 (exitSide s.2.1 s.2.2) = lam.side s'.1 s'.2.1 ∧
          (s.1, exitSide s.2.1 s.2.2) ≠ (s'.1, s'.2.1)) (t :: (l' ++ [t])) := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_cons, List.length_append, List.length_nil] at hi
      rcases i with _ | i
      · have := hl l'.length (by simp)
        simpa using this
      · have := hl i (by simp; omega)
        have hmod : (i + 1) % (l' ++ [t]).length = i + 1 :=
          Nat.mod_eq_of_lt (by simp; omega)
        simp only [hmod] at this
        simpa using this
    have h := prod_mul_leaveMatrix x y hy t (l' ++ [t]) hchain
    have hlast : (t :: (l' ++ [t])).getLast (List.cons_ne_nil _ _) = t := by simp
    rw [hlast] at h
    obtain ⟨u, hu⟩ := isUnit_leaveMatrix (A := A) (y t.1) (exitSide t.2.1 t.2.2)
    rw [← hu] at h
    rw [monodromy_turns]
    rw [← Matrix.trace_units_conj u ((l' ++ [t]).map fun t => stepMatrix (y t.1) t.2.1 t.2.2).prod,
      ← h, mul_assoc, Units.mul_inv, mul_one]

end Skein.SnakePaths
