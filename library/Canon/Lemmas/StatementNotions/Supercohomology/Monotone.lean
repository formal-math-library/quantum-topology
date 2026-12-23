import Canon.StatementNotions.SupercohomologySpace
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Supercohomology cocycles on finite sequences of vertices

A simplicial map to the superspace of supercohomology gives a cocycle for every finite sequence of
vertices, compatible with monotone maps of sequences.  The values on the sequences themselves form a
cocycle on the set of all vertices, and a homotopy leads from the given cocycles to this one.
-/

namespace StatementNotions.Supersimplex

open Supercocycle

/-- Cocycles for all finite sequences in a set, compatible with monotone maps of sequences. -/
structure MonotoneFamily (V : Type) where
  /-- The cocycle of a sequence. -/
  val {n : ℕ} (v : Fin (n + 1) → V) : Supersimplex (Fin (n + 1))
  /-- Monotone maps of sequences pull the cocycles back. -/
  val_comp {m n : ℕ} (v : Fin (n + 1) → V) {φ : Fin (m + 1) → Fin (n + 1)} (hφ : Monotone φ) :
    val (v ∘ φ) = pullback φ (val v)

namespace MonotoneFamily

variable {V W : Type} (R : MonotoneFamily V)

theorem parity_apply {n : ℕ} (v : Fin (n + 1) → V) {i j : Fin (n + 1)} (h : i ≤ j) :
    (R.val ![v i, v j]).parity 0 1 = (R.val v).parity i j := by
  have h1 : ![v i, v j] = v ∘ ![i, j] := by funext k; fin_cases k <;> rfl
  have h2 : Monotone ![i, j] := Fin.monotone_iff_le_succ.2 fun k => by fin_cases k; exact h
  rw [h1, R.val_comp v h2]
  rfl

theorem majorana_apply {n : ℕ} (v : Fin (n + 1) → V) {i j k : Fin (n + 1)} (h : i ≤ j)
    (h' : j ≤ k) : (R.val ![v i, v j, v k]).majorana 0 1 2 = (R.val v).majorana i j k := by
  have h1 : ![v i, v j, v k] = v ∘ ![i, j, k] := by funext l; fin_cases l <;> rfl
  have h2 : Monotone ![i, j, k] := Fin.monotone_iff_le_succ.2 fun l => by
    fin_cases l
    exacts [h, h']
  rw [h1, R.val_comp v h2]
  rfl

theorem fermion_apply {n : ℕ} (v : Fin (n + 1) → V) {i j k l : Fin (n + 1)} (h : i ≤ j)
    (h' : j ≤ k) (h'' : k ≤ l) :
    (R.val ![v i, v j, v k, v l]).fermion 0 1 2 3 = (R.val v).fermion i j k l := by
  have h1 : ![v i, v j, v k, v l] = v ∘ ![i, j, k, l] := by funext a; fin_cases a <;> rfl
  have h2 : Monotone ![i, j, k, l] := Fin.monotone_iff_le_succ.2 fun a => by
    fin_cases a
    exacts [h, h', h'']
  rw [h1, R.val_comp v h2]
  rfl

theorem phase_apply {n : ℕ} (v : Fin (n + 1) → V) {i j k l m : Fin (n + 1)} (h : i ≤ j)
    (h' : j ≤ k) (h'' : k ≤ l) (h''' : l ≤ m) :
    (R.val ![v i, v j, v k, v l, v m]).phase 0 1 2 3 4 = (R.val v).phase i j k l m := by
  have h1 : ![v i, v j, v k, v l, v m] = v ∘ ![i, j, k, l, m] := by funext a; fin_cases a <;> rfl
  have h2 : Monotone ![i, j, k, l, m] := Fin.monotone_iff_le_succ.2 fun a => by
    fin_cases a
    exacts [h, h', h'', h''']
  rw [h1, R.val_comp v h2]
  rfl

/-- The values on the sequences themselves, as a cocycle on the set of all vertices. -/
def cocycle : Supersimplex V where
  parity a b := (R.val ![a, b]).parity 0 1
  twistCocycle := _
  twist_coboundary := twist_closed _
  twistCocycle_eq := rfl
  majorana a b c := (R.val ![a, b, c]).majorana 0 1 2
  fermion a b c d := (R.val ![a, b, c, d]).fermion 0 1 2 3
  phase a b c d e := (R.val ![a, b, c, d, e]).phase 0 1 2 3 4
  majorana_coboundary a b c d := by
    let v := ![a, b, c, d]
    have h1 (i j k : Fin 4) (h : i ≤ j) (h' : j ≤ k) := R.majorana_apply v h h'
    have h := (R.val v).majorana_coboundary 0 1 2 3
    simp (disch := decide) only [← h1] at h
    exact h
  fermion_coboundary a b c d e := by
    let v := ![a, b, c, d, e]
    have h0 (i j : Fin 5) (h : i ≤ j) := R.parity_apply v h
    have h1 (i j k : Fin 5) (h : i ≤ j) (h' : j ≤ k) := R.majorana_apply v h h'
    have h2 (i j k l : Fin 5) (h : i ≤ j) (h' : j ≤ k) (h'' : k ≤ l) := R.fermion_apply v h h' h''
    have h := (R.val v).coboundary_fermion 0 1 2 3 4
    simp only [fermionCoboundary, twist] at h ⊢
    simp (disch := decide) only [← h0, ← h1, ← h2] at h
    exact h
  phase_coboundary a b c d e f := by
    let v := ![a, b, c, d, e, f]
    have h0 (i j : Fin 6) (h : i ≤ j) := R.parity_apply v h
    have h1 (i j k : Fin 6) (h : i ≤ j) (h' : j ≤ k) := R.majorana_apply v h h'
    have h2 (i j k l : Fin 6) (h : i ≤ j) (h' : j ≤ k) (h'' : k ≤ l) := R.fermion_apply v h h' h''
    have h3 (i j k l m : Fin 6) (h : i ≤ j) (h' : j ≤ k) (h'' : k ≤ l) (h''' : l ≤ m) :=
      R.phase_apply v h h' h'' h'''
    have h := (R.val v).coboundary_phase 0 1 2 3 4 5
    simp only [phaseCoboundary, cupOneSelf, cupTwo, fermionCoboundary, twist] at h ⊢
    simp (disch := decide) only [← h0, ← h1, ← h2, ← h3] at h
    exact h

/-- The family on another set of vertices. -/
def comap (v : W → V) : MonotoneFamily W where
  val w := R.val (v ∘ w)
  val_comp w _ hφ := R.val_comp (v ∘ w) hφ

theorem cocycle_comap (v : W → V) : (R.comap v).cocycle = pullback v R.cocycle := by
  have h2 (a b : W) : v ∘ ![a, b] = ![v a, v b] := by funext i; fin_cases i <;> rfl
  have h3 (a b c : W) : v ∘ ![a, b, c] = ![v a, v b, v c] := by funext i; fin_cases i <;> rfl
  have h4 (a b c d : W) : v ∘ ![a, b, c, d] = ![v a, v b, v c, v d] := by
    funext i; fin_cases i <;> rfl
  have h5 (a b c d e : W) : v ∘ ![a, b, c, d, e] = ![v a, v b, v c, v d, v e] := by
    funext i; fin_cases i <;> rfl
  ext a b c : 4
  · exact congrArg (fun w => (R.val w).parity 0 1) (h2 a b)
  · exact congrArg (fun w => (R.val w).majorana 0 1 2) (h3 a b c)
  · exact funext fun d => congrArg (fun w => (R.val w).fermion 0 1 2 3) (h4 a b c d)
  · exact funext fun d => funext fun e =>
      congrArg (fun w => (R.val w).phase 0 1 2 3 4) (h5 a b c d e)

/-- The family of pullbacks of a cocycle. -/
def ofCocycle (x : Supersimplex V) : MonotoneFamily V where
  val v := pullback v x
  val_comp _ _ _ := rfl

theorem cocycle_ofCocycle (x : Supersimplex V) : (ofCocycle x).cocycle = x :=
  Supersimplex.ext rfl rfl rfl rfl

theorem cocycle_congr {R R' : MonotoneFamily V}
    (h : ∀ {n : ℕ} (v : Fin (n + 1) → V), R.val v = R'.val v) : R.cocycle = R'.cocycle := by
  ext a b c : 4
  · exact congrArg (fun x => x.parity 0 1) (h ![a, b])
  · exact congrArg (fun x => x.majorana 0 1 2) (h ![a, b, c])
  · exact funext fun d => congrArg (fun x => x.fermion 0 1 2 3) (h ![a, b, c, d])
  · exact funext fun d => funext fun e =>
      congrArg (fun x => x.phase 0 1 2 3 4) (h ![a, b, c, d, e])

/-! ### The homotopy -/

/-- The sequence `v` followed by its entries at the indices `a`. -/
def extend {m n : ℕ} (v : Fin (n + 1) → V) (a : Fin (m + 1) → Fin (n + 1)) :
    Fin (n + 1 + m + 1) → V :=
  fun i => v (Fin.append (m := n + 1) (n := m + 1) id a i)

theorem extend_left {m n : ℕ} (v : Fin (n + 1) → V) (a : Fin (m + 1) → Fin (n + 1))
    (i : Fin (n + 1)) : extend v a (Fin.castAdd (m + 1) i) = v i :=
  congrArg v (Fin.append_left _ _ _)

theorem extend_right {m n : ℕ} (v : Fin (n + 1) → V) (a : Fin (m + 1) → Fin (n + 1))
    (i : Fin (m + 1)) : extend v a (Fin.natAdd (n + 1) i) = v (a i) :=
  congrArg v (Fin.append_right _ _ _)

/-- The places of the entries at the indices `a` in the extended sequence: in the first part if `w`
is `0`, in the second part otherwise. -/
def place {m n : ℕ} (w : Fin (n + 1) → Fin 2) (a : Fin (m + 1) → Fin (n + 1)) (i : Fin (m + 1)) :
    Fin (n + 1 + m + 1) :=
  if w (a i) = 0 then Fin.castAdd (m + 1) (a i) else Fin.natAdd (n + 1) i

/-- The map of extended sequences given by one of the second parts. -/
def extendMap {l m : ℕ} (n : ℕ) (φ : Fin (l + 1) → Fin (m + 1)) :
    Fin (n + 1 + l + 1) → Fin (n + 1 + m + 1) :=
  Fin.append (m := n + 1) (n := l + 1) (Fin.castAdd (m + 1)) fun i => Fin.natAdd (n + 1) (φ i)

theorem monotone_extendMap {l m n : ℕ} {φ : Fin (l + 1) → Fin (m + 1)} (hφ : Monotone φ) :
    Monotone (extendMap n φ) := by
  intro i j h
  induction i using Fin.addCases (m := n + 1) (n := l + 1) with
  | left i =>
    induction j using Fin.addCases (m := n + 1) (n := l + 1) with
    | left j =>
      simp only [extendMap, Fin.append_left]
      exact h
    | right j =>
      simp only [extendMap, Fin.append_left, Fin.append_right]
      exact Fin.le_def.2 (by simp; omega)
  | right i =>
    induction j using Fin.addCases (m := n + 1) (n := l + 1) with
    | left j =>
      have := Fin.le_def.1 h
      simp at this
      omega
    | right j =>
      simp only [extendMap, Fin.append_right]
      have := hφ (a := i) (b := j) (by simpa using h)
      simpa using this

theorem extend_comp {l m n : ℕ} (v : Fin (n + 1) → V) (a : Fin (m + 1) → Fin (n + 1))
    (φ : Fin (l + 1) → Fin (m + 1)) : extend v (a ∘ φ) = extend v a ∘ extendMap n φ := by
  funext i
  refine congrArg v ?_
  induction i using Fin.addCases (m := n + 1) (n := l + 1) with
  | left i => simp [extendMap]
  | right i => simp [extendMap]

theorem extendMap_place {l m n : ℕ} (w : Fin (n + 1) → Fin 2) (a : Fin (m + 1) → Fin (n + 1))
    (φ : Fin (l + 1) → Fin (m + 1)) (i : Fin (l + 1)) :
    extendMap n φ (place w (a ∘ φ) i) = place w a (φ i) := by
  unfold place extendMap
  dsimp only [Function.comp_apply]
  split_ifs
  · exact Fin.append_left _ _ _
  · exact Fin.append_right _ _ _

/-- The family of a sequence that leads from its cocycle, where `w` is `0`, to that of all
vertices. -/
def mixed {n : ℕ} (v : Fin (n + 1) → V) (w : Fin (n + 1) → Fin 2) :
    MonotoneFamily (Fin (n + 1)) where
  val a := pullback (place w a) (R.val (extend v a))
  val_comp {l m} a φ hφ := by
    rw [extend_comp, R.val_comp _ (monotone_extendMap hφ)]
    exact congrArg (fun p => pullback p (R.val (extend v a))) (funext (extendMap_place w a φ))

/-- The homotopy from the cocycles of sequences to the cocycle on all vertices. -/
def homotopy {n : ℕ} (v : Fin (n + 1) → V) (w : Fin (n + 1) → Fin 2) : Supersimplex (Fin (n + 1)) :=
  (R.mixed v w).cocycle

theorem homotopy_zero {n : ℕ} (v : Fin (n + 1) → V) : R.homotopy v 0 = R.val v := by
  refine (cocycle_congr (R' := ofCocycle (R.val v)) fun {m} a => ?_).trans (cocycle_ofCocycle _)
  have h : Monotone (Fin.castAdd (m + 1) : Fin (n + 1) → Fin (n + 1 + (m + 1))) := fun i j h => h
  have h' : extend v a ∘ Fin.castAdd (m + 1) = v := funext fun i => congrArg v (by simp)
  have h'' := R.val_comp (extend v a) h
  rw [h'] at h''
  exact (congrArg (pullback a) h'').symm

theorem homotopy_one {n : ℕ} (v : Fin (n + 1) → V) : R.homotopy v 1 = pullback v R.cocycle := by
  refine (cocycle_congr fun {m} a => ?_).trans (R.cocycle_comap v)
  have h : Monotone (Fin.natAdd (n + 1) : Fin (m + 1) → Fin (n + 1 + (m + 1))) := fun i j h => by
    simpa using h
  have h' : extend v a ∘ Fin.natAdd (n + 1) = v ∘ a := funext fun i => congrArg v (by simp)
  have h'' := R.val_comp (extend v a) h
  rw [h'] at h''
  exact h''.symm

/-- The map of extended sequences given by one of the first parts. -/
def extendMapFirst {m n : ℕ} (k : ℕ) (θ : Fin (m + 1) → Fin (n + 1)) :
    Fin (m + 1 + k + 1) → Fin (n + 1 + k + 1) :=
  Fin.append (m := m + 1) (n := k + 1) (fun i => Fin.castAdd (k + 1) (θ i)) (Fin.natAdd (n + 1))

theorem monotone_extendMapFirst {k m n : ℕ} {θ : Fin (m + 1) → Fin (n + 1)} (hθ : Monotone θ) :
    Monotone (extendMapFirst k θ) := by
  intro i j h
  induction i using Fin.addCases (m := m + 1) (n := k + 1) with
  | left i =>
    induction j using Fin.addCases (m := m + 1) (n := k + 1) with
    | left j =>
      simp only [extendMapFirst, Fin.append_left]
      exact hθ (a := i) (b := j) h
    | right j =>
      simp only [extendMapFirst, Fin.append_left, Fin.append_right]
      exact Fin.le_def.2 (by simp; omega)
  | right i =>
    induction j using Fin.addCases (m := m + 1) (n := k + 1) with
    | left j =>
      have := Fin.le_def.1 h
      simp at this
      omega
    | right j =>
      simp only [extendMapFirst, Fin.append_right]
      simpa using h

theorem homotopy_comp {m n : ℕ} (v : Fin (n + 1) → V) (w : Fin (n + 1) → Fin 2)
    {θ : Fin (m + 1) → Fin (n + 1)} (hθ : Monotone θ) :
    R.homotopy (v ∘ θ) (w ∘ θ) = pullback θ (R.homotopy v w) := by
  refine (cocycle_congr fun {k} a => ?_).trans (cocycle_comap _ θ)
  have h1 : extend (v ∘ θ) a = extend v (θ ∘ a) ∘ extendMapFirst k θ := by
    funext i
    refine congrArg v ?_
    induction i using Fin.addCases (m := m + 1) (n := k + 1) with
    | left i => simp [extendMapFirst]
    | right i => simp [extendMapFirst]
  have h2 (i : Fin (k + 1)) : extendMapFirst k θ (place (w ∘ θ) a i) = place w (θ ∘ a) i := by
    unfold place extendMapFirst
    dsimp only [Function.comp_apply]
    split_ifs
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
  have h3 := R.val_comp (extend v (θ ∘ a)) (monotone_extendMapFirst (k := k) hθ)
  rw [← h1] at h3
  exact (congrArg (pullback (place (w ∘ θ) a)) h3).trans
    (congrArg (fun p => pullback p (R.val (extend v (θ ∘ a)))) (funext h2))

theorem cocycle_translate {R R' : MonotoneFamily V} {p : V → ZMod 2}
    (h : ∀ {n : ℕ} (v : Fin (n + 1) → V), R'.val v = translate (p ∘ v) (R.val v)) :
    R'.cocycle = translate p R.cocycle := by
  ext a b c : 4
  · exact congrArg (fun x => x.parity 0 1) (h ![a, b])
  · exact congrArg (fun x => x.majorana 0 1 2) (h ![a, b, c])
  · exact funext fun d => congrArg (fun x => x.fermion 0 1 2 3) (h ![a, b, c, d])
  · exact funext fun d => funext fun e =>
      congrArg (fun x => x.phase 0 1 2 3 4) (h ![a, b, c, d, e])

theorem homotopy_translate {R' : MonotoneFamily W} {n : ℕ} {v : Fin (n + 1) → V}
    {v' : Fin (n + 1) → W} {p : Fin (n + 1) → ZMod 2}
    (h : ∀ {m : ℕ} (a : Fin (m + 1) → Fin (n + 1)),
      R'.val (v' ∘ a) = translate (p ∘ a) (R.val (v ∘ a))) (w : Fin (n + 1) → Fin 2) :
    R'.homotopy v' w = translate p (R.homotopy v w) := by
  refine cocycle_translate fun {m} a => ?_
  have h1 := h (m := n + 1 + m) (Fin.append (m := n + 1) (n := m + 1) id a)
  refine (congrArg (pullback (place w a)) h1).trans ?_
  refine congrArg (fun q => translate q (pullback (place w a) (R.val (extend v a))))
    (funext fun i => congrArg p ?_)
  unfold place
  split_ifs
  · exact Fin.append_left _ _ _
  · exact Fin.append_right _ _ _

end MonotoneFamily

/-! ### Homotopies -/

/-- Cocycles for all finite sequences in a set together with a monotone map of indices to `{0, 1}`,
compatible with monotone maps of sequences. -/
structure EdgeFamily (V : Type) where
  /-- The cocycle of a sequence. -/
  val {n : ℕ} (v : Fin (n + 1) → V) (b : Fin (n + 1) →o Fin 2) : Supersimplex (Fin (n + 1))
  /-- Monotone maps of sequences pull the cocycles back. -/
  val_comp {m n : ℕ} (v : Fin (n + 1) → V) (b : Fin (n + 1) →o Fin 2)
    (φ : Fin (m + 1) →o Fin (n + 1)) : val (v ∘ φ) (b.comp φ) = pullback φ (val v b)

namespace EdgeFamily

open MonotoneFamily

variable {V : Type} (R : EdgeFamily V)

/-- The map of a doubled sequence to `{0, 1}`. -/
def half (n : ℕ) : Fin (n + 1 + n + 1) →o Fin 2 where
  toFun := Fin.append (m := n + 1) (n := n + 1) (fun _ => 0) fun _ => 1
  monotone' i j h := by
    induction i using Fin.addCases (m := n + 1) (n := n + 1) with
    | left i => simp
    | right i =>
      induction j using Fin.addCases (m := n + 1) (n := n + 1) with
      | left j =>
        have := Fin.le_def.1 h
        simp at this
        omega
      | right j =>
        simp only [Fin.append_right]
        exact le_rfl

/-- A monotone map of sequences on both parts of the doubled sequences. -/
def twice {m n : ℕ} (φ : Fin (m + 1) →o Fin (n + 1)) :
    Fin (m + 1 + m + 1) →o Fin (n + 1 + n + 1) where
  toFun := Fin.append (m := m + 1) (n := m + 1) (fun i => Fin.castAdd (n + 1) (φ i))
    fun i => Fin.natAdd (n + 1) (φ i)
  monotone' i j h := by
    induction i using Fin.addCases (m := m + 1) (n := m + 1) with
    | left i =>
      induction j using Fin.addCases (m := m + 1) (n := m + 1) with
      | left j =>
        simp only [Fin.append_left]
        exact φ.monotone (a := i) (b := j) h
      | right j =>
        simp only [Fin.append_left, Fin.append_right]
        exact Fin.le_def.2 (by simp; omega)
    | right i =>
      induction j using Fin.addCases (m := m + 1) (n := m + 1) with
      | left j =>
        have := Fin.le_def.1 h
        simp at this
        omega
      | right j =>
        simp only [Fin.append_right]
        have := φ.monotone (a := i) (b := j) (by simpa using h)
        simpa using this

theorem half_left (n : ℕ) (i : Fin (n + 1)) : half n (Fin.castAdd (n + 1) i) = 0 :=
  Fin.append_left (m := n + 1) (n := n + 1) (fun _ => (0 : Fin 2)) (fun _ => 1) i

theorem half_right (n : ℕ) (i : Fin (n + 1)) : half n (Fin.natAdd (n + 1) i) = 1 :=
  Fin.append_right (m := n + 1) (n := n + 1) (fun _ => (0 : Fin 2)) (fun _ => 1) i

theorem twice_left {m n : ℕ} (φ : Fin (m + 1) →o Fin (n + 1)) (i : Fin (m + 1)) :
    twice φ (Fin.castAdd (m + 1) i) = Fin.castAdd (n + 1) (φ i) :=
  Fin.append_left (m := m + 1) (n := m + 1) (fun i => Fin.castAdd (n + 1) (φ i))
    (fun i => Fin.natAdd (n + 1) (φ i)) i

theorem twice_right {m n : ℕ} (φ : Fin (m + 1) →o Fin (n + 1)) (i : Fin (m + 1)) :
    twice φ (Fin.natAdd (m + 1) i) = Fin.natAdd (n + 1) (φ i) :=
  Fin.append_right (m := m + 1) (n := m + 1) (fun i => Fin.castAdd (n + 1) (φ i))
    (fun i => Fin.natAdd (n + 1) (φ i)) i

/-- The cocycles of sequences in `V × {0, 1}`. -/
def family : MonotoneFamily (V × Fin 2) where
  val {n} v := pullback (place (fun i => (v i).2) id)
    (R.val (extend (fun i => (v i).1) id) (half n))
  val_comp {m n} v φ hφ := by
    let φ' : Fin (m + 1) →o Fin (n + 1) := ⟨φ, hφ⟩
    have h1 : extend (fun i => (v (φ i)).1) id = extend (fun i => (v i).1) id ∘ twice φ' := by
      funext i
      induction i using Fin.addCases (m := m + 1) (n := m + 1) with
      | left i =>
        exact (extend_left _ _ i).trans ((extend_left (fun i => (v i).1) id (φ i)).symm.trans
          (congrArg (extend (fun i => (v i).1) id) (twice_left φ' i).symm))
      | right i =>
        exact (extend_right _ _ i).trans ((extend_right (fun i => (v i).1) id (φ i)).symm.trans
          (congrArg (extend (fun i => (v i).1) id) (twice_right φ' i).symm))
    have h2 : half m = (half n).comp (twice φ') := by
      refine OrderHom.ext _ _ (funext fun i => ?_)
      induction i using Fin.addCases (m := m + 1) (n := m + 1) with
      | left i => exact (half_left m i).trans ((half_left n (φ i)).symm.trans
          (congrArg _ (twice_left φ' i).symm))
      | right i => exact (half_right m i).trans ((half_right n (φ i)).symm.trans
          (congrArg _ (twice_right φ' i).symm))
    have h3 (i : Fin (m + 1)) : twice φ' (place (fun i => (v (φ i)).2) id i) =
        place (fun i => (v i).2) id (φ i) := by
      unfold place
      dsimp only [id]
      split_ifs
      exacts [twice_left φ' i, twice_right φ' i]
    have h4 := R.val_comp (extend (fun i => (v i).1) id) (half n) (twice φ')
    rw [← h1, ← h2] at h4
    exact (congrArg (pullback (place (fun i => (v (φ i)).2) id)) h4).trans
      (congrArg (fun p => pullback p (R.val (extend (fun i => (v i).1) id) (half n))) (funext h3))

/-- The cocycle on `V × {0, 1}` of a family. -/
def cocycle : Supersimplex (V × Fin 2) := R.family.cocycle

/-- The family at an end. -/
def atEnd (j : Fin 2) : MonotoneFamily V where
  val v := R.val v (OrderHom.const _ j)
  val_comp v φ hφ := R.val_comp v (OrderHom.const _ j) ⟨φ, hφ⟩

theorem pullback_cocycle (j : Fin 2) :
    pullback (fun v => (v, j)) R.cocycle = (R.atEnd j).cocycle := by
  refine (R.family.cocycle_comap _).symm.trans (cocycle_congr fun {n} v => ?_)
  have h : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases h j with rfl | rfl
  · exact (R.val_comp (extend v id) (half n) ⟨Fin.castAdd (n + 1), fun i j h => h⟩).symm.trans
      (congrArg₂ R.val (funext (extend_left v id))
        (OrderHom.ext _ (OrderHom.const _ 0) (funext (half_left n))))
  · let φ : Fin (n + 1) →o Fin (n + 1 + n + 1) :=
      ⟨Fin.natAdd (n + 1), fun i j h => by simpa using h⟩
    have h1 : (half n).comp φ = OrderHom.const _ 1 := OrderHom.ext _ _ (funext (half_right n))
    exact (R.val_comp (extend v id) (half n) φ).symm.trans
      (congrArg₂ R.val (funext (extend_right v id)) h1)

end EdgeFamily

end StatementNotions.Supersimplex
