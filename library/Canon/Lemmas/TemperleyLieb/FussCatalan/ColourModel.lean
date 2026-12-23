/-
The Fuss–Catalan diagrams seen in one colour.
-/
import Canon.Lemmas.PlanarAlgebra.TensorOperations
import Canon.Lemmas.TemperleyLieb.Rainbow
import Canon.TemperleyLieb.FussCatalan.Trace
import Mathlib.Tactic

/-!
# Fuss–Catalan diagrams seen in one colour

A block of places holds one place of each colour, so the strands of one colour of a doubled
tangle form that tangle itself. A diagram on blocks gives for each colour `i` a matrix between
two-colourings of the blocks: the colourings of the strands of colour `i`, all other strands
being given the colour `false`.

* `TemperleyLiebB.FussCatalan.ColourModel.mat`: this matrix;
* `mat_comp`: stacking multiplies the matrices, up to a factor `2` for each loop of the colour;
* `eq_of_forall_mat`: the matrices of all colours determine a diagram and the factors.
-/

namespace TemperleyLiebB.FussCatalan.ColourModel

open Sum PlanarAlgebraB

variable {k : ℕ} [NeZero k] (i : Fin k)

/-- The colouring of places that gives the places of colour `i` the colour of their block and
all other places the colour `false`. -/
def ext (X : ℕ → Bool) : ℕ → Bool :=
  fun x => if colour k x = i then X (x / k) else false

/-- The colouring `ext` at a place inside a given block. -/
theorem ext_block (X : ℕ → Bool) (s : ℕ) {r : ℕ} (hr : r < k) :
    ext i X (s * k + r) = if colour k (s * k + r) = i then X s else false := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h : (s * k + r) / k = s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr, Nat.zero_add]
  unfold ext
  rw [h]

/-- Every block holds a place of each colour. -/
theorem exists_colour_eq (s : ℕ) : ∃ r, r < k ∧ colour k (s * k + r) = i := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hd : ∀ r, r < k → (s * k + r) / k = s := fun r hr => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr, Nat.zero_add]
  have hm : ∀ r, r < k → (s * k + r) % k = r := fun r hr => by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  by_cases hs : Even s
  · refine ⟨i, i.2, Fin.ext ?_⟩
    rw [colour_of_even k (by rwa [hd _ i.2]), hm _ i.2]
  · have hr : k - 1 - (i : ℕ) < k := by omega
    refine ⟨k - 1 - i, hr, Fin.ext ?_⟩
    rw [colour_of_odd k (by rwa [hd _ hr]), hm _ hr]
    omega

/-- For an even shift of blocks the colouring `ext` moves with the blocks. -/
theorem ext_shift {s : ℕ} (hs : Even s) (X : ℕ → Bool) :
    (fun t => ext i X (s * k + t)) = ext i fun u => X (s + u) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  funext t
  unfold ext
  rw [colour_add_mul_of_even hs, Nat.add_comm (s * k) t, Nat.add_mul_div_right _ _ hk,
    Nat.add_comm (t / k) s]

/-- Two rows of blocks whose colours agree place by place have the same colouring `ext` exactly
when their blocks have the same colours. -/
theorem ext_eq_iff {X Y : ℕ → Bool} {s s' q : ℕ}
    (hcol : ∀ t, colour k (s * k + t) = colour k (s' * k + t)) :
    (∀ t < q * k, ext i X (s * k + t) = ext i Y (s' * k + t)) ↔
      ∀ u < q, X (s + u) = Y (s' + u) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have key : ∀ (Z : ℕ → Bool) (r t : ℕ), ext i Z (r * k + t) =
      if colour k (r * k + t) = i then Z (r + t / k) else false := by
    intro Z r t
    unfold ext
    rw [Nat.add_comm (r * k) t, Nat.add_mul_div_right _ _ hk, Nat.add_comm (t / k) r]
  constructor
  · intro h u hu
    obtain ⟨r, hr, hc⟩ := exists_colour_eq i (s + u)
    have hlt : u * k + r < q * k := by
      have h1 : (u + 1) * k ≤ q * k := Nat.mul_le_mul_right k hu
      rw [Nat.succ_mul] at h1
      omega
    have h1 := h _ hlt
    have hdiv : (u * k + r) / k = u := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr, Nat.zero_add]
    rw [Nat.add_mul, Nat.add_assoc] at hc
    rw [key, key, if_pos hc, if_pos (by rw [← hcol]; exact hc), hdiv] at h1
    exact h1
  · intro h t ht
    rw [key, key, ← hcol t]
    split_ifs
    · exact h _ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
    · rfl

/-- The colourings of the two edges of a diagram are constant on its arcs. -/
def Rel {m n : ℕ} (D : Diagram m n) (X Y : ℕ → Bool) : Prop :=
  Compat D.1 (Sum.elim (colRestr m X) (colRestr n Y))

/-- The relation of a diagram does not change when its numbers of points are rewritten. -/
theorem rel_cast {ι : Type*} {col : ℕ → ι} {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (D : ColouredDiagram col m n) (X Y : ℕ → Bool) :
    Rel (ColouredDiagram.cast hm hn D).1 X Y ↔ Rel D.1 X Y := by
  subst hm
  subst hn
  rfl

/-- The relation of two diagrams side by side. -/
theorem rel_tensor {m n m' n' : ℕ} (D : Diagram m n) (D' : Diagram m' n') (X Y : ℕ → Bool) :
    Rel (D.tensor D') X Y ↔ Rel D X Y ∧ Rel D' (fun t => X (m + t)) fun t => Y (n + t) :=
  forall_tensorPartner_elim_iff D.1 D'.1 (colRestr (m + m') X) (colRestr (n + n') Y)

/-- The relation of vertical strands. -/
theorem rel_id (n : ℕ) (X Y : ℕ → Bool) : Rel (Diagram.id n) X Y ↔ ∀ t < n, X t = Y t :=
  (forall_idPartner_iff (Sum.elim (colRestr n X) (colRestr n Y))).trans
    ⟨fun h t ht => h ⟨t, ht⟩, fun h t => h t t.2⟩

/-- The relation of a diagram reflected in a horizontal line. -/
theorem rel_flip {m n : ℕ} (D : Diagram m n) (X Y : ℕ → Bool) : Rel D.flip X Y ↔ Rel D Y X := by
  have key : ∀ z : Fin m ⊕ Fin n, Sum.elim (colRestr n X) (colRestr m Y) z.swap =
      Sum.elim (colRestr m Y) (colRestr n X) z := by
    rintro (z | z) <;> rfl
  constructor
  · intro h w
    have h1 := h w.swap
    change Sum.elim (colRestr n X) (colRestr m Y) (Sum.swap (D.1 (Sum.swap w.swap))) = _ at h1
    rwa [Sum.swap_swap, key, key] at h1
  · intro h w
    show Sum.elim (colRestr n X) (colRestr m Y) (Sum.swap (D.1 (Sum.swap w))) = _
    conv_rhs => rw [← Sum.swap_swap w]
    rw [key, key]
    exact h _

open Classical in
/-- The matrix of a diagram in the colour `i`, between two-colourings of `c` blocks on the top
and of `b` blocks on the bottom. -/
noncomputable def mat {m n : ℕ} (c b : ℕ) (D : Diagram m n) :
    Matrix (Fin c → Bool) (Fin b → Bool) ℤ :=
  fun α β => if Rel D (ext i (colExt β)) (ext i (colExt α)) then 1 else 0

/-- The two colourings that are `false` everywhere are compatible with every diagram. -/
theorem mat_false {m n : ℕ} (c b : ℕ) (D : Diagram m n) :
    mat i c b D (fun _ => false) (fun _ => false) = 1 := by
  have h0 : ∀ {d : ℕ}, ext i (colExt fun _ : Fin d => false) = fun _ => false := by
    intro d
    funext x
    unfold ext colExt
    split_ifs <;> rfl
  unfold mat
  rw [if_pos]
  rw [h0, h0]
  intro w
  rcases w with w | w <;> rcases D.1 _ with v | v <;> rfl

/-- The matrix of the vertical strands is the identity. -/
theorem mat_id (c : ℕ) : mat i c c (Diagram.id (c * k)) = 1 := by
  classical
  ext α β
  unfold mat
  rw [Matrix.one_apply]
  have h := (rel_id (c * k) (ext i (colExt β)) (ext i (colExt α))).trans
    ((by simp : (∀ t < c * k, ext i (colExt β) t = ext i (colExt α) t) ↔
      ∀ t < c * k, ext i (colExt β) (0 * k + t) = ext i (colExt α) (0 * k + t)).trans
      (ext_eq_iff i (s := 0) (s' := 0) fun _ => rfl))
  refine if_congr (h.trans ⟨fun h => funext fun t => ?_, fun h u _ => by rw [h]⟩) rfl rfl
  have h1 := h t t.2
  rw [Nat.zero_add, colExt_apply _ t.2, colExt_apply _ t.2] at h1
  exact h1.symm

/-- Stacking multiplies the matrices in the colour `i`, up to `2` to the number of the loops of
that colour. -/
theorem mat_comp {l m p : ℕ} {D : Diagram (l * k) (m * k)} {D' : Diagram (m * k) (p * k)}
    (hD : D.IsColoured (colour k)) (hD' : D'.IsColoured (colour k)) :
    mat i p m D' * mat i m l D =
      (2 : ℤ) ^ D.colouredLoops (colour k) i D' • mat i p l (D.comp D') := by
  classical
  let κ : ∀ d, Fin (d * k) → Bool := fun d x => decide (colour k x = i)
  let e : ∀ d, (Fin d → Bool) → Fin (d * k) → Bool := fun d X => colRestr (d * k) (ext i (colExt X))
  have hsupp : ∀ (d : ℕ) (X : Fin d → Bool) x, κ d x = false → e d X x = false := by
    intro d X x hx
    simp only [κ, decide_eq_false_iff_not] at hx
    simp only [e, colRestr, ext, if_neg hx]
  have hM : ∀ {d d' : ℕ} (E : Diagram (d * k) (d' * k)) (α : Fin d' → Bool) (β : Fin d → Bool),
      mat i d' d E α β = (markedMatrix (κ d) (κ d') E.1 (e d β) (e d' α) : ℤ) := by
    intro d d' E α β
    unfold mat markedMatrix
    by_cases h : Rel E (ext i (colExt β)) (ext i (colExt α))
    · rw [if_pos h, if_pos ⟨h, hsupp d β, hsupp d' α⟩]
      rfl
    · rw [if_neg h, if_neg fun h' => h h'.1]
      rfl
  ext α β
  have key := congrFun (congrFun (markedMatrix_mul D.isPairing D'.isPairing (hD.compat_decide i)
    (hD'.compat_decide i)) (e l β)) (e p α)
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at key
  have hinj : Function.Injective (e m) := by
    intro X X' hX
    funext u
    obtain ⟨r, hr, hc⟩ := exists_colour_eq i (u : ℕ)
    have hlt : (u : ℕ) * k + r < m * k := by
      have h1 : ((u : ℕ) + 1) * k ≤ m * k := Nat.mul_le_mul_right k u.2
      rw [Nat.succ_mul] at h1
      omega
    have h1 := congrFun hX ⟨_, hlt⟩
    simpa only [e, colRestr, ext_block i _ _ hr, if_pos hc, colExt_apply _ u.2] using h1
  have hsum : (∑ Y : Fin (m * k) → Bool, markedMatrix (κ l) (κ m) D.1 (e l β) Y *
        markedMatrix (κ m) (κ p) D'.1 Y (e p α)) =
      ∑ X : Fin m → Bool, markedMatrix (κ l) (κ m) D.1 (e l β) (e m X) *
        markedMatrix (κ m) (κ p) D'.1 (e m X) (e p α) := by
    refine (Fintype.sum_of_injective (e m) hinj _ _ (fun Y hY => ?_) fun X => rfl).symm
    by_cases hs : ∀ x, κ m x = false → Y x = false
    · refine absurd ?_ hY
      have hlt : ∀ u : Fin m, ∀ r < k, (u : ℕ) * k + r < m * k := fun u r hr => by
        have h1 : ((u : ℕ) + 1) * k ≤ m * k := Nat.mul_le_mul_right k u.2
        rw [Nat.succ_mul] at h1
        omega
      refine ⟨fun u => Y ⟨(u : ℕ) * k + (exists_colour_eq i (u : ℕ)).choose,
        hlt u _ (exists_colour_eq i (u : ℕ)).choose_spec.1⟩, funext fun x => ?_⟩
      have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
      have hxm : (x : ℕ) / k < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.2 (Nat.mul_comm m k))
      simp only [e, colRestr, ext, colExt_apply _ hxm]
      by_cases hc : colour k (x : ℕ) = i
      · rw [if_pos hc]
        congr 1
        apply Fin.ext
        obtain ⟨hr, hcr⟩ := (exists_colour_eq i ((x : ℕ) / k)).choose_spec
        refine colour_injOn_block k ?_ (hcr.trans hc.symm)
        show ((x : ℕ) / k * k + _) / k = _
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr, Nat.zero_add]
      · rw [if_neg hc]
        exact (hs x (by simp [κ, hc])).symm
    · have h0 : markedMatrix (κ l) (κ m) D.1 (e l β) Y = 0 := by
        unfold markedMatrix
        rw [if_neg fun h => hs h.2.2]
      rw [h0, Nat.zero_mul]
  rw [hsum] at key
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [hM]
  have key' := congrArg (fun z : ℕ => (z : ℤ)) key
  push_cast at key'
  rw [Finset.sum_congr rfl fun X _ => mul_comm _ _, key']
  rfl

/-- The matrices of all the colours determine a coloured diagram and the powers of `2` in front
of them. -/
theorem eq_of_forall_mat {b c : ℕ} {D D' : ColouredDiagram (colour k) (b * k) (c * k)}
    {e e' : Fin k → ℕ}
    (h : ∀ i, (2 : ℤ) ^ e i • mat i c b D.1 = (2 : ℤ) ^ e' i • mat i c b D'.1) :
    D = D' ∧ e = e' := by
  classical
  have he : e = e' := by
    funext i
    have h1 := congrFun (congrFun (h i) fun _ => false) fun _ => false
    simp only [Matrix.smul_apply, mat_false, smul_eq_mul, mul_one] at h1
    exact Nat.pow_right_injective le_rfl (by exact_mod_cast h1)
  refine ⟨Subtype.ext (Subtype.ext ?_), he⟩
  have hrel : ∀ (i : Fin k) (X : Fin b → Bool) (Y : Fin c → Bool),
      Rel D.1 (ext i (colExt X)) (ext i (colExt Y)) ↔
        Rel D'.1 (ext i (colExt X)) (ext i (colExt Y)) := by
    intro i X Y
    have h1 := h i
    rw [he] at h1
    have h2 := congrFun (congrFun h1 Y) X
    simp only [Matrix.smul_apply, smul_eq_mul, mat] at h2
    have h3 := mul_left_cancel₀ (pow_ne_zero _ (two_ne_zero : (2 : ℤ) ≠ 0)) h2
    by_cases hR : Rel D.1 (ext i (colExt X)) (ext i (colExt Y)) <;>
      by_cases hR' : Rel D'.1 (ext i (colExt X)) (ext i (colExt Y)) <;> simp_all
  -- a colouring is compatible when its parts in the different colours are
  have split : ∀ (E : ColouredDiagram (colour k) (b * k) (c * k)) (U : Fin (b * k) → Bool)
      (V : Fin (c * k) → Bool), Compat E.1.1 (Sum.elim U V) ↔
        ∀ i, Compat E.1.1 fun w => if boundaryColour (colour k) w = i then Sum.elim U V w
          else false := by
    intro E U V
    constructor
    · intro hc i w
      show (if boundaryColour (colour k) (E.1.1 w) = i then Sum.elim U V (E.1.1 w) else false) = _
      rw [E.2 w, hc w]
    · intro hc w
      have h1 := hc (boundaryColour (colour k) w) w
      simpa only [E.2 w, if_true] using h1
  have part : ∀ (i : Fin k) (U : Fin (b * k) → Bool) (V : Fin (c * k) → Bool),
      ∃ (X : Fin b → Bool) (Y : Fin c → Bool), (fun w => if boundaryColour (colour k) w = i then
        Sum.elim U V w else false) = Sum.elim (colRestr (b * k) (ext i (colExt X)))
          (colRestr (c * k) (ext i (colExt Y))) := by
    intro i U V
    have aux : ∀ (d : ℕ) (U : Fin (d * k) → Bool), ∃ X : Fin d → Bool, ∀ x : Fin (d * k),
        (if colour k x = i then U x else false) = ext i (colExt X) x := by
      intro d U
      have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
      refine ⟨fun u => U ⟨(u : ℕ) * k + (exists_colour_eq i (u : ℕ)).choose, ?_⟩, fun x => ?_⟩
      · have h1 : ((u : ℕ) + 1) * k ≤ d * k := Nat.mul_le_mul_right k u.2
        have h2 := (exists_colour_eq i (u : ℕ)).choose_spec.1
        rw [Nat.succ_mul] at h1
        omega
      have hxm : (x : ℕ) / k < d := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.2 (Nat.mul_comm d k))
      simp only [ext, colExt_apply _ hxm]
      by_cases hc : colour k (x : ℕ) = i
      · rw [if_pos hc, if_pos hc]
        congr 1
        apply Fin.ext
        obtain ⟨hr, hcr⟩ := (exists_colour_eq i ((x : ℕ) / k)).choose_spec
        refine colour_injOn_block k ?_ (hc.trans hcr.symm)
        show _ = ((x : ℕ) / k * k + _) / k
        rw [Nat.add_comm ((x : ℕ) / k * k), Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr,
          Nat.zero_add]
      · rw [if_neg hc, if_neg hc]
    obtain ⟨X, hX⟩ := aux b U
    obtain ⟨Y, hY⟩ := aux c V
    refine ⟨X, Y, funext ?_⟩
    rintro (w | w)
    · exact hX w
    · exact hY w
  refine colMatrix_injective D.1.isPairing D'.1.isPairing ?_
  ext U V
  unfold colMatrix wt
  refine if_congr ((split D U V).trans (Iff.trans (forall_congr' fun i => ?_)
    (split D' U V).symm)) rfl rfl
  obtain ⟨X, Y, hXY⟩ := part i U V
  rw [hXY]
  exact hrel i X Y

end TemperleyLiebB.FussCatalan.ColourModel
