import Canon.Lemmas.StatementNotions.Supercohomology.PointClass

/-!
# Homotopies between supercohomology classes of a point

A homotopy is a cocycle on the product of the homotopy quotient of the source by fermion parity with
an interval.  If the source is a point and the Majorana and fermion layers vanish at both ends, the
Majorana layer of the homotopy vanishes, and its fermion layer is one of five cocycles.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat

namespace StatementNotions

open Supercocycle Supersimplex

variable {X : Superspace.{0}} [SSet.KanComplex supercohomologySpace.X]

/-- A simplex of the product of a superspace with the universal space. -/
def cell (x : X.X _⦋0⦌) {n : ℕ} (v : Fin (n + 1) → Fin (n + 1) → ZMod 2) :
    (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X) _⦋n⦌ :=
  (fun i => word (v i), X.X.map (⦋n⦌.const ⦋0⦌ 0).op x)

/-- The value of an edge of the space of maps on a simplex of a prism. -/
def over (u : (Superspace.mapSpace X supercohomologySpace) _⦋1⦌) (x : X.X _⦋0⦌) {n : ℕ} (k : ℕ)
    (v : Fin (n + 1) → Fin (n + 1) → ZMod 2) : Supersimplex (Fin (n + 1)) :=
  u.1.app (op ⦋n⦌) (step n k).op (cell x v)

variable (u : (Superspace.mapSpace X supercohomologySpace) _⦋1⦌) (x : X.X _⦋0⦌)

theorem over_map {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) {k l : ℕ}
    (h : ∀ i, (φ ≫ step n k).toOrderHom i = (step m l).toOrderHom i)
    (v : Fin (n + 1) → Fin (n + 1) → ZMod 2) :
    pullback φ.toOrderHom (over u x k v) =
      over u x l fun i j => v (φ.toOrderHom i) (φ.toOrderHom j) := by
  rw [over, over, ← hom_eq h]
  refine (ihom_app_map u.1 (step n k).op φ.op (cell x v)).symm.trans (congrArg (u.1.app _ _) ?_)
  refine Prod.ext rfl ?_
  exact (Functor.map_comp_apply X.X (⦋n⦌.const ⦋0⦌ 0).op φ.op x).symm

/-- The layers of a cocycle. -/
def Supersimplex.layers {ι : Type} (y : Supersimplex ι) :
    (ι → ι → ι → ZMod 2) × (ι → ι → ι → ι → ZMod 2) × (ι → ι → ι → ι → ι → ℂˣ) :=
  (y.majorana, y.fermion, y.phase)

/-- The layers on a face depend only on its twist. -/
theorem layers_over (hX : ∀ n, Subsingleton (X.X _⦋n⦌)) {m n k l : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌)
    (h : ∀ i, (φ ≫ step n k).toOrderHom i = (step m l).toOrderHom i)
    (v : Fin (n + 1) → Fin (n + 1) → ZMod 2) {w : Fin (m + 1) → Fin (m + 1) → ZMod 2}
    (hw : ∀ i j, w i j = twist v (φ.toOrderHom 0) (φ.toOrderHom i) (φ.toOrderHom j)) :
    layers (pullback φ.toOrderHom (over u x k v)) = layers (over u x l w) := by
  let p (i : Fin (m + 1)) : ZMod 2 := v (φ.toOrderHom 0) (φ.toOrderHom i)
  let v' (i j : Fin (m + 1)) : ZMod 2 := v (φ.toOrderHom i) (φ.toOrderHom j)
  have h1 : over u x l w = translate (potential (word p)) (over u x l v') := by
    refine Eq.trans (congrArg (u.1.app _ _) (Prod.ext (funext fun i => ?_) ((hX m).elim _ _)))
      (u.2 _ _ (word p) (cell x v'))
    refine Eq.trans (word_eq fun a b => ?_) (mulApp_word p (v' i)).symm
    simp only [Pi.add_apply, hw, twist, p, v']
    ring
  rw [over_map u x φ h, h1]
  rfl

/-- A triangle with a given twist. -/
def triangle (a : ZMod 2) : Fin 3 → Fin 3 → ZMod 2 := ![![0, 0, 0], ![0, 0, a], ![0, a, 0]]

/-- A tetrahedron whose faces at the first vertex have given twists. -/
def tetrahedron (a b c : ZMod 2) : Fin 4 → Fin 4 → ZMod 2 :=
  ![![0, 0, 0, 0], ![0, 0, a, b], ![0, a, 0, c], ![0, b, c, 0]]

/-- A simplex of dimension four whose faces at the first vertex have given twists. -/
def pentachoron (w : Fin 6 → ZMod 2) : Fin 5 → Fin 5 → ZMod 2 :=
  ![![0, 0, 0, 0, 0], ![0, 0, w 0, w 1, w 2], ![0, w 0, 0, w 3, w 4], ![0, w 1, w 3, 0, w 5],
    ![0, w 2, w 4, w 5, 0]]

section Symmetric

omit [SSet.KanComplex supercohomologySpace.X] in
/-- The twist of a symmetric matrix is symmetric, and it vanishes on degenerate triangles. -/
theorem twist_symm {ι : Type} {v : ι → ι → ZMod 2} (hv : ∀ i, v i i = 0)
    (hv' : ∀ i j, v i j = v j i) (a b : ι) : 0 = twist v a a b ∧ 0 = twist v a b a ∧
      0 = twist v a b b ∧ ∀ c, twist v a b c = twist v a c b := by
  have h (z : ZMod 2) : z + z = 0 := CharTwo.add_self_eq_zero z
  refine ⟨by simp [twist, hv, h], by simp [twist, hv, hv' b a, h], by simp [twist, hv, h],
    fun c => ?_⟩
  rw [twist, twist, hv' b c]
  ring

variable (hX : ∀ n, Subsingleton (X.X _⦋n⦌)) {n k l : ℕ} {v : Fin (n + 1) → Fin (n + 1) → ZMod 2}
  (hv : ∀ i, v i i = 0) (hv' : ∀ i j, v i j = v j i)

include hX hv hv'

theorem majorana_over (φ : ⦋2⦌ ⟶ ⦋n⦌)
    (h : ∀ i, (φ ≫ step n k).toOrderHom i = (step 2 l).toOrderHom i) :
    let φ := φ.toOrderHom
    (over u x k v).majorana (φ 0) (φ 1) (φ 2) =
      (over u x l (triangle (twist v (φ 0) (φ 1) (φ 2)))).majorana 0 1 2 := by
  refine congrArg (fun y => y.1 0 1 2) (layers_over u x hX φ h v fun i j => ?_)
  have h := twist_symm hv hv' (φ.toOrderHom 0)
  fin_cases i <;> fin_cases j <;> first
    | exact (h _).1 | exact (h _).2.1 | exact (h _).2.2.1 | rfl | exact (h _).2.2.2 _

theorem fermion_over (φ : ⦋3⦌ ⟶ ⦋n⦌)
    (h : ∀ i, (φ ≫ step n k).toOrderHom i = (step 3 l).toOrderHom i) :
    let φ := φ.toOrderHom
    (over u x k v).fermion (φ 0) (φ 1) (φ 2) (φ 3) =
      (over u x l (tetrahedron (twist v (φ 0) (φ 1) (φ 2)) (twist v (φ 0) (φ 1) (φ 3))
        (twist v (φ 0) (φ 2) (φ 3)))).fermion 0 1 2 3 := by
  refine congrArg (fun y => y.2.1 0 1 2 3) (layers_over u x hX φ h v fun i j => ?_)
  have h := twist_symm hv hv' (φ.toOrderHom 0)
  fin_cases i <;> fin_cases j <;> first
    | exact (h _).1 | exact (h _).2.1 | exact (h _).2.2.1 | rfl | exact (h _).2.2.2 _

theorem phase_over (φ : ⦋4⦌ ⟶ ⦋n⦌)
    (h : ∀ i, (φ ≫ step n k).toOrderHom i = (step 4 l).toOrderHom i) :
    let φ := φ.toOrderHom
    let t := twist v (φ 0)
    (over u x k v).phase (φ 0) (φ 1) (φ 2) (φ 3) (φ 4) =
      (over u x l (pentachoron ![t (φ 1) (φ 2), t (φ 1) (φ 3), t (φ 1) (φ 4), t (φ 2) (φ 3),
        t (φ 2) (φ 4), t (φ 3) (φ 4)])).phase 0 1 2 3 4 := by
  refine congrArg (fun y => y.2.2 0 1 2 3 4) (layers_over u x hX φ h v fun i j => ?_)
  have h := twist_symm hv hv' (φ.toOrderHom 0)
  fin_cases i <;> fin_cases j <;> first
    | exact (h _).1 | exact (h _).2.1 | exact (h _).2.2.1 | rfl | exact (h _).2.2.2 _

end Symmetric

/-- The number of the first `k` vertices that remain when a vertex is removed. -/
def remaining (k i : ℕ) : ℕ := if i < k then k - 1 else k

variable {u}

/-- The Majorana layer of a homotopy between maps with zero Majorana layers vanishes if the source
is a point. -/
theorem majorana_over_eq_zero (hX : ∀ n, Subsingleton (X.X _⦋n⦌))
    (h0 : ∀ a, (over u x 0 (triangle a)).majorana 0 1 2 = 0)
    (h3 : ∀ a, (over u x 3 (triangle a)).majorana 0 1 2 = 0) (k : Fin 4) (a : ZMod 2) :
    (over u x k (triangle a)).majorana 0 1 2 = 0 := by
  let m (k : ℕ) (a : ZMod 2) := (over u x k (triangle a)).majorana 0 1 2
  have h (k : Fin 5) (a b c : ZMod 2) :
      let t := twist (tetrahedron a b c)
      m (remaining k 0) (t 1 2 3) + m (remaining k 1) (t 0 2 3) + m (remaining k 2) (t 0 1 3) +
        m (remaining k 3) (t 0 1 2) = 0 := by
    have hv : ∀ a b c i j, tetrahedron a b c i i = 0 ∧
        tetrahedron a b c i j = tetrahedron a b c j i := by decide
    have e (i : Fin 4) := majorana_over u x hX (fun i => (hv a b c i i).1)
      (fun i j => (hv a b c i j).2) (SimplexCategory.δ i) (k := k) (l := remaining k i)
      (by revert i k; decide)
    exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (e 0).symm (e 1).symm)
      (e 2).symm) (e 3).symm).trans ((over u x k (tetrahedron a b c)).majorana_coboundary 0 1 2 3)
  have e1 : ∀ f : ZMod 2 → ZMod 2, (∀ a b c, let t := twist (tetrahedron a b c)
      0 + f (t 0 2 3) + f (t 0 1 3) + f (t 0 1 2) = 0) → ∀ a, f a = 0 := by decide
  have e2 : ∀ f : ZMod 2 → ZMod 2, (∀ a b c, let t := twist (tetrahedron a b c)
      f (t 1 2 3) + f (t 0 2 3) + f (t 0 1 3) + 0 = 0) → ∀ a, f a = 0 := by decide
  fin_cases k
  · exact h0 a
  · exact e1 (m 1) (fun a b c => h0 (twist (tetrahedron a b c) 1 2 3) ▸ h 1 a b c) a
  · exact e2 (m 2) (fun a b c => h3 (twist (tetrahedron a b c) 0 1 2) ▸ h 3 a b c) a
  · exact h3 a

/-- The cocycles of degree three on the product of the source with an interval that vanish on both
ends. -/
def relative (c : Fin 5 → ZMod 2) (a b d : ZMod 2) : ℕ → ZMod 2
  | 1 => c 0 + c 1 * (a + b + d)
  | 2 => c 2 * (a + b)
  | 3 => c 3 + c 4 * a
  | _ => 0

/-- The fermion layer of a homotopy between maps with zero fermion layers. -/
theorem exists_relative (hX : ∀ n, Subsingleton (X.X _⦋n⦌))
    (hM : ∀ (k : Fin 4) a, (over u x k (triangle a)).majorana 0 1 2 = 0)
    (h0 : ∀ a b c, (over u x 0 (tetrahedron a b c)).fermion 0 1 2 3 = 0)
    (h4 : ∀ a b c, (over u x 4 (tetrahedron a b c)).fermion 0 1 2 3 = 0) :
    ∃ c, ∀ (k : Fin 5) a b d,
      (over u x k (tetrahedron a b d)).fermion 0 1 2 3 = relative c a b d k := by
  let m (k : ℕ) (a b c : ZMod 2) := (over u x k (tetrahedron a b c)).fermion 0 1 2 3
  have h (k : Fin 6) (w : Fin 6 → ZMod 2) :
      let t := twist (pentachoron w)
      m (remaining k 0) (t 1 2 3) (t 1 2 4) (t 1 3 4) +
        m (remaining k 1) (t 0 2 3) (t 0 2 4) (t 0 3 4) +
        m (remaining k 2) (t 0 1 3) (t 0 1 4) (t 0 3 4) +
        m (remaining k 3) (t 0 1 2) (t 0 1 4) (t 0 2 4) +
        m (remaining k 4) (t 0 1 2) (t 0 1 3) (t 0 2 3) = 0 := by
    have hv (i) : pentachoron w i i = 0 := by fin_cases i <;> rfl
    have hv' (i j) : pentachoron w i j = pentachoron w j i := by fin_cases i <;> fin_cases j <;> rfl
    have e' := majorana_over u x hX hv hv' (SimplexCategory.mkHom ⟨![2, 3, 4], by decide⟩) (k := k)
      (l := k - 2) (by revert k; decide)
    have e (i : Fin 5) := fermion_over u x hX hv hv' (SimplexCategory.δ i) (k := k)
      (l := remaining k i) (by clear e'; revert i k; decide)
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (e 0).symm
      (e 1).symm) (e 2).symm) (e 3).symm) (e 4).symm).trans
        (((over u x k (pentachoron w)).coboundary_fermion 0 1 2 3 4).trans ?_)
    exact (congrArg _ (e'.trans (hM ⟨k - 2, by omega⟩ _))).trans (mul_zero _)
  have e1 : ∀ f : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2, (∀ w, let t := twist (pentachoron w)
      0 + f (t 0 2 3) (t 0 2 4) (t 0 3 4) + f (t 0 1 3) (t 0 1 4) (t 0 3 4) +
        f (t 0 1 2) (t 0 1 4) (t 0 2 4) + f (t 0 1 2) (t 0 1 3) (t 0 2 3) = 0) →
      ∃ p q, ∀ a b c, f a b c = p + q * (a + b + c) := by
    decide +kernel
  have e3 : ∀ f : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2, (∀ w, let t := twist (pentachoron w)
      f (t 1 2 3) (t 1 2 4) (t 1 3 4) + f (t 0 2 3) (t 0 2 4) (t 0 3 4) +
        f (t 0 1 3) (t 0 1 4) (t 0 3 4) + f (t 0 1 2) (t 0 1 4) (t 0 2 4) + 0 = 0) →
      ∃ p q, ∀ a b c, f a b c = p + q * a := by
    decide +kernel
  have e2 : ∀ f : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2, (∀ w, let t := twist (pentachoron w)
      f (t 0 1 3) (t 0 1 4) (t 0 3 4) + f (t 0 1 2) (t 0 1 4) (t 0 2 4) +
        f (t 0 1 2) (t 0 1 3) (t 0 2 3) = 0 ∧
      f (t 1 2 3) (t 1 2 4) (t 1 3 4) + f (t 0 2 3) (t 0 2 4) (t 0 3 4) +
        f (t 0 1 3) (t 0 1 4) (t 0 3 4) = 0) →
      ∃ p, ∀ a b c, f a b c = p * (a + b) := by
    decide +kernel
  have z1 : ∀ p q w, let t := twist (pentachoron w)
      p + q * (t 1 2 3 + t 1 2 4 + t 1 3 4) + (p + q * (t 0 2 3 + t 0 2 4 + t 0 3 4)) = 0 := by
    decide +kernel
  let t (w : Fin 6 → ZMod 2) := twist (pentachoron w)
  obtain ⟨p, q, h1⟩ := e1 (m 1) fun w => h0 (t w 1 2 3) (t w 1 2 4) (t w 1 3 4) ▸ h 1 w
  obtain ⟨r, s, h3⟩ := e3 (m 3) fun w => h4 (t w 0 1 2) (t w 0 1 3) (t w 0 2 3) ▸ h 4 w
  obtain ⟨l, h2⟩ := e2 (m 2) fun w => ⟨by
    have h5 : m 1 (t w 1 2 3) (t w 1 2 4) (t w 1 3 4) + m 1 (t w 0 2 3) (t w 0 2 4) (t w 0 3 4) +
      m 2 _ _ _ + m 2 _ _ _ + m 2 _ _ _ = 0 := h 2 w
    rw [h1, h1, z1, zero_add] at h5
    exact h5, by
    have h5 : m 2 _ _ _ + m 2 _ _ _ + m 2 _ _ _ + m 3 (t w 0 1 2) (t w 0 1 4) (t w 0 2 4) +
      m 3 (t w 0 1 2) (t w 0 1 3) (t w 0 2 3) = 0 := h 3 w
    rw [h3, h3, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h5
    exact h5⟩
  refine ⟨![p, q, l, r, s], fun k a b d => ?_⟩
  fin_cases k
  exacts [h0 a b d, h1 a b d, h2 a b d, h3 a b d, h4 a b d]

end StatementNotions
