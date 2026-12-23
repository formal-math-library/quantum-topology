/-
The closure loops of one colour of a Fuss–Catalan diagram, and the reflection and the inclusion,
seen in the colour matrices.
-/
import Canon.Lemmas.TemperleyLieb.FussCatalan.ColourModel
import Canon.Lemmas.TemperleyLieb.MarkovTrace

/-!
# The trace, the reflection and the inclusion in the colour matrices

The trace of the matrix of a diagram in one colour is `2` to the number of the closure loops of
that colour. With `eq_of_forall_mat` this turns identities of matrices into identities of basis
diagrams of the Fuss–Catalan algebras.

## Main results

* `TemperleyLiebB.FussCatalan.trace_mat`: the colour formula for the closure.
* `TemperleyLiebB.FussCatalan.basis_mul_basis_of_mat`: products of diagrams from their matrices.
* `TemperleyLiebB.FussCatalan.markovTrace_mul_comm`: the closure trace is a trace.
* `TemperleyLiebB.FussCatalan.adjoint_mul`, `incl_mul`: reflection and inclusion respect products.
-/

namespace TemperleyLiebB

open Sum

/-- The colourings supported on marked points that are constant on the arcs of a closed-up
pairing are counted by the marked loops of its closure. -/
theorem sum_markedMatrix_diag {n : ℕ} {κ : Fin n → Bool} {f : Fin n ⊕ Fin n → Fin n ⊕ Fin n}
    (hf : IsPairing f ∅) (hκ : Compat f (Sum.elim κ κ)) :
    ∑ c : Fin n → Bool, markedMatrix κ κ f c c =
      2 ^ (markedLoops (Fin.append κ fun t => κ t.rev)
          (Sum.map id Fin.rev : Fin 0 ⊕ Fin (n + n) → Fin 0 ⊕ Fin (n + n))
          (tensorPartner f (idPartner n)) +
        markedLoops (Fin.append κ fun t => κ t.rev)
          (stack (Sum.map id Fin.rev : Fin 0 ⊕ Fin (n + n) → Fin 0 ⊕ Fin (n + n))
            (tensorPartner f (idPartner n))).1
          (Sum.map Fin.rev id : Fin (n + n) ⊕ Fin 0 → Fin (n + n) ⊕ Fin 0)) := by
  classical
  set κ' : Fin (n + n) → Bool := Fin.append κ fun t => κ t.rev with hκ'
  have hU := isPairing_map_id_rev n
  have hV := isPairing_map_rev_id n
  have hT := isPairing_tensorPartner hf (isPairing_idPartner n)
  have hs := isPairing_stack hU hT
  have hsym : ∀ j, κ' j.rev = κ' j := (forall_rev_eq_iff n κ').2 <| funext fun i => by
    simp only [hκ', Fin.append_right, Fin.append_left]
  have cU : Compat (Sum.map id Fin.rev : Fin 0 ⊕ Fin (n + n) → Fin 0 ⊕ Fin (n + n))
      (Sum.elim (fun _ : Fin 0 => false) κ') := by
    rintro (i | j)
    exacts [i.elim0, hsym j]
  have cV : Compat (Sum.map Fin.rev id : Fin (n + n) ⊕ Fin 0 → Fin (n + n) ⊕ Fin 0)
      (Sum.elim κ' fun _ : Fin 0 => false) := by
    rintro (i | j)
    exacts [hsym i, j.elim0]
  have cT : Compat (tensorPartner f (idPartner n)) (Sum.elim κ' κ') := by
    refine (forall_tensorPartner_elim_iff f (idPartner n) κ' κ').2 ⟨?_, ?_⟩
    · simp only [hκ', Fin.append_left]
      exact hκ
    · exact (forall_idPartner_iff _).2 fun i => rfl
  have e1 := markedMatrix_mul hU hT cU cT
  have e2 := markedMatrix_mul hs hV (compat_stack hU hT cU cT) cV
  have e3 : (markedMatrix (fun _ : Fin 0 => false) κ'
      (Sum.map id Fin.rev : Fin 0 ⊕ Fin (n + n) → Fin 0 ⊕ Fin (n + n)) *
      markedMatrix κ' κ' (tensorPartner f (idPartner n)) *
      markedMatrix κ' (fun _ : Fin 0 => false)
        (Sum.map Fin.rev id : Fin (n + n) ⊕ Fin 0 → Fin (n + n) ⊕ Fin 0))
        (fun _ => false) (fun _ => false) =
      2 ^ (markedLoops κ' (Sum.map id Fin.rev : Fin 0 ⊕ Fin (n + n) → Fin 0 ⊕ Fin (n + n))
          (tensorPartner f (idPartner n)) +
        markedLoops κ'
          (stack (Sum.map id Fin.rev : Fin 0 ⊕ Fin (n + n) → Fin 0 ⊕ Fin (n + n))
            (tensorPartner f (idPartner n))).1
          (Sum.map Fin.rev id : Fin (n + n) ⊕ Fin 0 → Fin (n + n) ⊕ Fin 0)) := by
    rw [e1, Matrix.smul_mul, e2, smul_smul, Matrix.smul_apply, markedMatrix_false, smul_eq_mul,
      mul_one, pow_add]
  rw [← e3, Matrix.mul_apply]
  simp only [Matrix.mul_apply]
  -- the arcs above and below allow the symmetric marked colourings
  have hzero : ∀ Y Z : Fin (n + n) → Bool, (¬ ∀ x, κ' x = false → Y x = false) ∨
      (¬ ∀ x, κ' x = false → Z x = false) →
      markedMatrix κ' κ' (tensorPartner f (idPartner n)) Y Z = 0 := fun Y Z h =>
    if_neg fun h' => h.elim (fun g => g h'.2.1) fun g => g h'.2.2
  have hrow : ∀ Y Z : Fin (n + n) → Bool, markedMatrix (fun _ : Fin 0 => false) κ'
      (Sum.map id Fin.rev : Fin 0 ⊕ Fin (n + n) → Fin 0 ⊕ Fin (n + n)) (fun _ => false) Y *
        markedMatrix κ' κ' (tensorPartner f (idPartner n)) Y Z =
      (if ∀ j, Y j.rev = Y j then 1 else 0) *
        markedMatrix κ' κ' (tensorPartner f (idPartner n)) Y Z := fun Y Z => by
    by_cases hY : ∀ x, κ' x = false → Y x = false
    · congr 1
      refine if_congr ⟨fun h j => h.1 (inr j), fun h => ⟨?_, fun x => x.elim0, hY⟩⟩ rfl rfl
      rintro (i | j)
      exacts [i.elim0, h j]
    · rw [hzero Y Z (Or.inl hY), mul_zero, mul_zero]
  have k1 : ∀ Z : Fin (n + n) → Bool,
      ∑ Y : Fin (n + n) → Bool, (if ∀ j, Y j.rev = Y j then 1 else 0) *
        markedMatrix κ' κ' (tensorPartner f (idPartner n)) Y Z =
      ∑ c : Fin n → Bool, markedMatrix κ' κ' (tensorPartner f (idPartner n))
        (Fin.append c fun i => c i.rev) Z :=
    fun Z => sum_symmetric n fun Y => markedMatrix κ' κ' (tensorPartner f (idPartner n)) Y Z
  simp only [hrow, k1]
  have hcol : ∀ Z : Fin (n + n) → Bool,
      (∑ c : Fin n → Bool, markedMatrix κ' κ' (tensorPartner f (idPartner n))
        (Fin.append c fun i => c i.rev) Z) * markedMatrix κ' (fun _ : Fin 0 => false)
          (Sum.map Fin.rev id : Fin (n + n) ⊕ Fin 0 → Fin (n + n) ⊕ Fin 0) Z (fun _ => false) =
      (if ∀ j, Z j.rev = Z j then 1 else 0) * ∑ c : Fin n → Bool,
        markedMatrix κ' κ' (tensorPartner f (idPartner n)) (Fin.append c fun i => c i.rev) Z := by
    intro Z
    rw [mul_comm]
    by_cases hZ : ∀ x, κ' x = false → Z x = false
    · congr 1
      refine if_congr ⟨fun h j => h.1 (inl j), fun h => ⟨?_, hZ, fun x => x.elim0⟩⟩ rfl rfl
      rintro (i | j)
      exacts [h i, j.elim0]
    · rw [Finset.sum_eq_zero fun c _ => hzero _ _ (Or.inr hZ), mul_zero, mul_zero]
  simp only [hcol]
  rw [sum_symmetric (C := Bool) n fun Z => ∑ c : Fin n → Bool,
    markedMatrix κ' κ' (tensorPartner f (idPartner n)) (Fin.append c fun i => c i.rev) Z,
    Finset.sum_comm]
  -- side by side with strands, the pairing is constant on the closing arcs
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsupp : ∀ c : Fin n → Bool, (∀ x, κ' x = false → Fin.append c (fun i => c i.rev) x = false)
      ↔ ∀ x, κ x = false → c x = false := fun c => by
    constructor
    · intro h x hx
      simpa [hκ'] using h (Fin.castAdd n x) (by simp [hκ', hx])
    · intro h x
      induction x using Fin.addCases with
      | left t => simpa [hκ'] using h t
      | right t =>
        rw [hκ', Fin.append_right, Fin.append_right]
        exact h t.rev
  have htens : ∀ c' : Fin n → Bool,
      Compat (tensorPartner f (idPartner n)) (Sum.elim (Fin.append c fun i => c i.rev)
        (Fin.append c' fun i => c' i.rev)) ↔ Compat f (Sum.elim c c) ∧ c' = c := fun c' => by
    refine (forall_tensorPartner_elim_iff f (idPartner n) _ _).trans ?_
    simp only [Fin.append_left, Fin.append_right, forall_idPartner_iff, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨h1, h2⟩
      obtain rfl : c' = c := funext fun i => by simpa using (h2 i.rev).symm
      exact ⟨h1, rfl⟩
    · rintro ⟨h1, rfl⟩
      exact ⟨h1, fun _ => rfl⟩
  rw [Finset.sum_eq_single c]
  · exact if_congr ⟨fun h => ⟨(htens c).2 ⟨h.1, rfl⟩, (hsupp c).2 h.2.1, (hsupp c).2 h.2.2⟩,
      fun h => ⟨((htens c).1 h.1).1, (hsupp c).1 h.2.1, (hsupp c).1 h.2.2⟩⟩ rfl rfl
  · intro c' _ hne
    exact if_neg fun h => hne ((htens c').1 h.1).2
  · simp

namespace FussCatalan

open ColourModel

variable {k : ℕ} [NeZero k] {n : ℕ}

/-- The trace of the matrix in the colour `i` counts the closure loops of that colour. -/
theorem trace_mat (i : Fin k) {D : Diagram (n * k) (n * k)} (hD : D.IsColoured (colour k)) :
    (mat i n n D).trace = (2 : ℤ) ^ D.colouredClosureLoops (colour k) i := by
  classical
  let κ : Fin (n * k) → Bool := fun x => decide (colour k x = i)
  let e : (Fin n → Bool) → Fin (n * k) → Bool := fun X => colRestr (n * k) (ext i (colExt X))
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hlt : ∀ u : Fin n, ∀ r < k, (u : ℕ) * k + r < n * k := fun u r hr => by
    have h1 : ((u : ℕ) + 1) * k ≤ n * k := Nat.mul_le_mul_right k u.2
    rw [Nat.succ_mul] at h1
    omega
  have hinj : Function.Injective e := by
    intro X X' hX
    funext u
    obtain ⟨r, hr, hc⟩ := exists_colour_eq i (u : ℕ)
    have h1 := congrFun hX ⟨_, hlt u r hr⟩
    simpa only [e, colRestr, ext_block i _ _ hr, if_pos hc, colExt_apply _ u.2] using h1
  have hsupp : ∀ (X : Fin n → Bool) x, κ x = false → e X x = false := fun X x hx => by
    simp only [κ, decide_eq_false_iff_not] at hx
    simp only [e, colRestr, ext, if_neg hx]
  have hM : ∀ X, mat i n n D X X = (markedMatrix κ κ D.1 (e X) (e X) : ℤ) := fun X => by
    unfold mat markedMatrix
    by_cases h : Rel D (ext i (colExt X)) (ext i (colExt X))
    · rw [if_pos h, if_pos ⟨h, hsupp X, hsupp X⟩]
      rfl
    · rw [if_neg h, if_neg fun h' => h h'.1]
      rfl
  have hsum : ∑ Y : Fin (n * k) → Bool, markedMatrix κ κ D.1 Y Y =
      ∑ X : Fin n → Bool, markedMatrix κ κ D.1 (e X) (e X) := by
    refine (Fintype.sum_of_injective e hinj _ _ (fun Y hY => ?_) fun X => rfl).symm
    refine if_neg fun hc => hY ?_
    refine ⟨fun u => Y ⟨(u : ℕ) * k + (exists_colour_eq i (u : ℕ)).choose,
      hlt u _ (exists_colour_eq i (u : ℕ)).choose_spec.1⟩, funext fun x => ?_⟩
    have hxm : (x : ℕ) / k < n := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.2 (Nat.mul_comm n k))
    simp only [e, colRestr, ext, colExt_apply _ hxm]
    by_cases hcx : colour k (x : ℕ) = i
    · rw [if_pos hcx]
      congr 1
      apply Fin.ext
      obtain ⟨hr, hcr⟩ := (exists_colour_eq i ((x : ℕ) / k)).choose_spec
      refine colour_injOn_block k ?_ (hcr.trans hcx.symm)
      show ((x : ℕ) / k * k + _) / k = _
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr, Nat.zero_add]
    · rw [if_neg hcx]
      exact (hc.2.1 x (by simp [κ, hcx])).symm
  simp only [Matrix.trace, Matrix.diag]
  rw [Finset.sum_congr rfl fun X _ => hM X, ← Nat.cast_sum, ← hsum,
    sum_markedMatrix_diag D.isPairing (hD.compat_decide i)]
  push_cast
  rfl

/-- The matrix of a reflected diagram is the transposed matrix. -/
theorem mat_flip_eq_transpose (i : Fin k) {m l : ℕ} (D : Diagram (m * k) (l * k)) :
    mat i m l D.flip = (mat i l m D).transpose := by
  classical
  ext α β
  exact if_congr (rel_flip D _ _) rfl rfl

variable {K : Type*} [CommRing K] {a : Fin k → K}

/-- A product of basis diagrams is read off from their matrices. -/
theorem basis_mul_basis_of_mat {x y D : ColouredDiagram (colour k) (n * k) (n * k)} {e : Fin k → ℕ}
    (h : ∀ i, mat i n n x.1 * mat i n n y.1 = (2 : ℤ) ^ e i • mat i n n D.1) :
    basis K a n x * basis K a n y = (∏ i, a i ^ e i) • basis K a n D := by
  obtain ⟨h1, h2⟩ := eq_of_forall_mat (D := y.comp x) (D' := D)
    (e := fun i => y.1.colouredLoops (colour k) i x.1) (e' := e) fun i => by
      rw [← h i, mat_comp i y.2 x.2]
      rfl
  rw [basis_mul_basis, h1, ← h2]

/-- A product of three basis diagrams is read off from their matrices. -/
theorem basis_mul_basis_mul_basis_of_mat {x y z D : ColouredDiagram (colour k) (n * k) (n * k)}
    {e : Fin k → ℕ}
    (h : ∀ i, mat i n n x.1 * mat i n n y.1 * mat i n n z.1 = (2 : ℤ) ^ e i • mat i n n D.1) :
    basis K a n x * basis K a n y * basis K a n z = (∏ i, a i ^ e i) • basis K a n D := by
  obtain ⟨h1, h2⟩ := eq_of_forall_mat (D := z.comp (y.comp x)) (D' := D)
    (e := fun i => y.1.colouredLoops (colour k) i x.1 +
      z.1.colouredLoops (colour k) i (y.comp x).1) (e' := e) fun i => by
      rw [← h i, mat_comp i y.2 x.2, Matrix.smul_mul]
      erw [mat_comp i z.2 (y.comp x).2]
      rw [smul_smul, ← pow_add]
      rfl
  rw [basis_mul_basis, smul_mul_assoc, basis_mul_basis, smul_smul, ← Finset.prod_mul_distrib, h1,
    ← h2]
  simp only [pow_add]

/-- Two products of basis diagrams with the same matrices are equal. -/
theorem basis_mul_basis_congr {x y x' y' : ColouredDiagram (colour k) (n * k) (n * k)}
    (h : ∀ i : Fin k, mat i n n x.1 * mat i n n y.1 = mat i n n x'.1 * mat i n n y'.1) :
    basis K a n x * basis K a n y = basis K a n x' * basis K a n y' := by
  rw [basis_mul_basis_of_mat (e := fun i => y'.1.colouredLoops (colour k) i x'.1)
    (D := y'.comp x') fun i => by rw [h i]; exact mat_comp i y'.2 x'.2, basis_mul_basis x' y']

/-- The trace of a basis diagram is the product of the loop values of its closure. -/
theorem markovTrace_basis_apply (D : ColouredDiagram (colour k) (n * k) (n * k)) :
    markovTrace a n (basis K a n D) = ∏ i, a i ^ D.1.colouredClosureLoops (colour k) i :=
  (basis K a n).constr_basis K _ D

/-- The closure trace does not see the order of a product. -/
theorem markovTrace_mul_comm (x y : FussCatalan K a n) :
    markovTrace a n (x * y) = markovTrace a n (y * x) := by
  have h : (LinearMap.mul K (FussCatalan K a n)).compr₂ (markovTrace a n) =
      ((LinearMap.mul K (FussCatalan K a n)).compr₂ (markovTrace a n)).flip := by
    refine LinearMap.ext_basis (basis K a n) (basis K a n) fun p q => ?_
    show markovTrace a n (basis K a n p * basis K a n q) =
      markovTrace a n (basis K a n q * basis K a n p)
    simp only [basis_mul_basis, map_smul, markovTrace_basis_apply, smul_eq_mul,
      ← Finset.prod_mul_distrib, ← pow_add]
    refine Finset.prod_congr rfl fun i _ => congrArg _ (Nat.pow_right_injective le_rfl ?_)
    have h1 := congrArg Matrix.trace (mat_comp i q.2 p.2)
    have h2 := congrArg Matrix.trace (mat_comp i p.2 q.2)
    rw [Matrix.trace_smul, trace_mat i (q.2.comp p.2), smul_eq_mul, ← pow_add] at h1
    rw [Matrix.trace_smul, trace_mat i (p.2.comp q.2), smul_eq_mul, ← pow_add,
      Matrix.trace_mul_comm, h1] at h2
    exact_mod_cast h2
  exact LinearMap.congr_fun₂ h x y

/-- The identity has the trace `(∏ i, a i) ^ n`. -/
theorem markovTrace_one : markovTrace a n (1 : FussCatalan K a n) = (∏ i, a i) ^ n := by
  rw [← basis_id, markovTrace_basis_apply, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => congrArg _ (Nat.pow_right_injective le_rfl ?_)
  have h1 := trace_mat i (n := n) (ColouredDiagram.id (colour k) (n * k)).2
  rw [show (ColouredDiagram.id (colour k) (n * k)).1 = Diagram.id (n * k) from rfl, mat_id,
    Matrix.trace_one] at h1
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
  exact_mod_cast h1.symm

/-- The matrix of a diagram with one block of strands added on the right. -/
theorem mat_incl (i : Fin k) (D : ColouredDiagram (colour k) (n * k) (n * k))
    (α β : Fin (n + 1) → Bool)
    (hcol : (D.1.tensor (Diagram.id k)).IsColoured (colour k)) :
    mat i (n + 1) (n + 1) (ColouredDiagram.cast (Nat.succ_mul n k).symm (Nat.succ_mul n k).symm
        ⟨D.1.tensor (Diagram.id k), hcol⟩).1 α β =
      if α (Fin.last n) = β (Fin.last n) then
        mat i n n D.1 (α ∘ Fin.castSucc) (β ∘ Fin.castSucc) else 0 := by
  classical
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hleft : ∀ γ : Fin (n + 1) → Bool, colRestr (n * k) (ext i (colExt γ)) =
      colRestr (n * k) (ext i (colExt (γ ∘ Fin.castSucc))) := fun γ => funext fun t => by
    have h1 : (t : ℕ) / k < n := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.2 (Nat.mul_comm n k))
    simp only [colRestr, ext, colExt_apply _ h1, colExt_apply _ (h1.trans n.lt_succ_self)]
    rfl
  have hright : (∀ t < k, ext i (colExt β) (n * k + t) = ext i (colExt α) (n * k + t)) ↔
      α (Fin.last n) = β (Fin.last n) := by
    have h := ext_eq_iff i (X := colExt β) (Y := colExt α) (s := n) (s' := n) (q := 1)
      fun _ => rfl
    rw [one_mul] at h
    rw [h]
    constructor
    · intro g
      have := g 0 one_pos
      rw [add_zero, colExt_apply _ n.lt_succ_self, colExt_apply _ n.lt_succ_self] at this
      exact this.symm
    · intro g u hu
      obtain rfl : u = 0 := by omega
      rw [add_zero, colExt_apply _ n.lt_succ_self, colExt_apply _ n.lt_succ_self]
      exact g.symm
  have h1 : Rel (ColouredDiagram.cast (Nat.succ_mul n k).symm (Nat.succ_mul n k).symm
      ⟨D.1.tensor (Diagram.id k), hcol⟩).1 (ext i (colExt β)) (ext i (colExt α)) ↔
      Rel D.1 (ext i (colExt (β ∘ Fin.castSucc))) (ext i (colExt (α ∘ Fin.castSucc))) ∧
        α (Fin.last n) = β (Fin.last n) := by
    rw [rel_cast, rel_tensor, rel_id, hright]
    simp only [ColourModel.Rel, hleft]
  unfold mat
  by_cases h : α (Fin.last n) = β (Fin.last n)
  · rw [if_pos h]
    exact if_congr (h1.trans (and_iff_left h)) rfl rfl
  · rw [if_neg h, if_neg fun g => h (h1.1 g).2]

/-- The inclusion takes a diagram to the diagram with one block of strands added. -/
theorem incl_basis (D : ColouredDiagram (colour k) (n * k) (n * k)) :
    ∃ D' : ColouredDiagram (colour k) ((n + 1) * k) ((n + 1) * k),
      incl a n (basis K a n D) = basis K a (n + 1) D' ∧
      ∀ (i : Fin k) (α β : Fin (n + 1) → Bool),
        mat i (n + 1) (n + 1) D'.1 α β = if α (Fin.last n) = β (Fin.last n) then
          mat i n n D.1 (α ∘ Fin.castSucc) (β ∘ Fin.castSucc) else 0 :=
  ⟨_, (basis K a n).constr_basis K _ D, fun i α β => mat_incl i D α β _⟩

/-- The inclusion fixes the unit. -/
theorem incl_one : incl a n (1 : FussCatalan K a n) = 1 := by
  classical
  obtain ⟨D', h1, h2⟩ := incl_basis (K := K) (a := a) (ColouredDiagram.id (colour k) (n * k))
  rw [← basis_id, h1, ← basis_id]
  refine congrArg _ (eq_of_forall_mat (e := 0) (e' := 0) fun i => ?_).1
  simp only [Pi.zero_apply, pow_zero, one_smul]
  ext α β
  show _ = mat i (n + 1) (n + 1) (Diagram.id _) α β
  rw [h2, mat_id, show (ColouredDiagram.id (colour k) (n * k)).1 = Diagram.id (n * k) from rfl,
    mat_id, Matrix.one_apply, Matrix.one_apply, ← ite_and]
  refine if_congr ⟨fun ⟨h, g⟩ => funext fun t => ?_, fun h => by simp [h]⟩ rfl rfl
  induction t using Fin.lastCases with
  | last => exact h
  | cast t => exact congrFun g t

/-- The inclusion respects products. -/
theorem incl_mul (x y : FussCatalan K a n) : incl a n (x * y) = incl a n x * incl a n y := by
  classical
  have h : (LinearMap.mul K (FussCatalan K a n)).compr₂ (incl a n) =
      (LinearMap.mul K (FussCatalan K a (n + 1))).compl₁₂ (incl a n) (incl a n) := by
    refine LinearMap.ext_basis (basis K a n) (basis K a n) fun p q => ?_
    show incl a n (basis K a n p * basis K a n q) =
      incl a n (basis K a n p) * incl a n (basis K a n q)
    obtain ⟨p', hp, hp'⟩ := incl_basis (K := K) (a := a) p
    obtain ⟨q', hq, hq'⟩ := incl_basis (K := K) (a := a) q
    obtain ⟨c', hc, hc'⟩ := incl_basis (K := K) (a := a) (q.comp p)
    rw [basis_mul_basis, map_smul, hc, hp, hq]
    refine (basis_mul_basis_of_mat fun i => ?_).symm
    ext α γ
    rw [Matrix.mul_apply, Matrix.smul_apply]
    let e : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) :=
      ((Fin.snocEquiv fun _ : Fin (n + 1) => Bool).symm.trans (Equiv.prodComm _ _)).symm
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [hp', hq', hc']
    have hrow := congrFun (congrFun (mat_comp i q.2 p.2) (α ∘ Fin.castSucc)) (γ ∘ Fin.castSucc)
    rw [Matrix.mul_apply, Matrix.smul_apply] at hrow
    have he : ∀ Z b, e (Z, b) ∘ Fin.castSucc = Z ∧ e (Z, b) (Fin.last n) = b := fun Z b =>
      ⟨funext fun t => by simp [e, Fin.snocEquiv], by simp [e, Fin.snocEquiv]⟩
    simp only [(he _ _).1, (he _ _).2]
    by_cases hαγ : α (Fin.last n) = γ (Fin.last n)
    · rw [if_pos hαγ]
      refine (Finset.sum_congr rfl fun Z _ => ?_).trans hrow
      rw [Fintype.sum_bool, ← hαγ]
      cases α (Fin.last n) <;> simp
    · rw [if_neg hαγ, smul_zero]
      refine Finset.sum_eq_zero fun Z _ => ?_
      rw [Fintype.sum_bool]
      cases hA : α (Fin.last n) <;> cases hC : γ (Fin.last n) <;> simp_all
  exact LinearMap.congr_fun₂ h x y

/-- The reflection of a multiple of a diagram. -/
theorem adjoint_smul_basis_apply [StarRing K] (c : K)
    (D : ColouredDiagram (colour k) (n * k) (n * k)) :
    adjoint a n (c • basis K a n D) = star c • basis K a n (ColouredDiagram.flip D) := by
  rw [map_smulₛₗ]
  congr 1
  show Finsupp.mapDomain ColouredDiagram.flip (Finsupp.mapRange _ _
    ((basis K a n D : FussCatalan K a n) :
      ColouredDiagram (colour k) (n * k) (n * k) →₀ K)) = _
  rw [basis_apply]
  erw [Finsupp.mapRange_single, Finsupp.mapDomain_single]
  rw [map_one, basis_apply]
  rfl

/-- The reflection of a diagram. -/
theorem adjoint_basis [StarRing K] (D : ColouredDiagram (colour k) (n * k) (n * k)) :
    adjoint a n (basis K a n D) = basis K a n (ColouredDiagram.flip D) := by
  simpa using adjoint_smul_basis_apply (a := a) (1 : K) D

/-- The reflection is an involution. -/
theorem adjoint_adjoint [StarRing K] (x : FussCatalan K a n) :
    adjoint a n (adjoint a n x) = x := by
  have h : ∀ x ∈ Submodule.span K (Set.range (basis K a n)), adjoint a n (adjoint a n x) = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hD =>
      obtain ⟨D, rfl⟩ := hD
      rw [adjoint_basis, adjoint_basis]
      exact congrArg _ (Subtype.ext (Subtype.ext (funext fun w => by
        show Sum.swap (Sum.swap (D.1.1 (Sum.swap (Sum.swap w)))) = D.1.1 w
        rw [Sum.swap_swap, Sum.swap_swap])))
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul c _ _ hx => simp [map_smulₛₗ, hx]
  exact h x (by rw [(basis K a n).span_eq]; trivial)

/-- For real loop values the reflection reverses products. -/
theorem adjoint_mul [StarRing K] (ha : ∀ i, star (a i) = a i) (x y : FussCatalan K a n) :
    adjoint a n (x * y) = adjoint a n y * adjoint a n x := by
  have hb : ∀ p q, adjoint a n (basis K a n p * basis K a n q) =
      adjoint a n (basis K a n q) * adjoint a n (basis K a n p) := fun p q => by
    rw [basis_mul_basis, adjoint_smul_basis_apply, adjoint_basis, adjoint_basis,
      show star (∏ i, a i ^ q.1.colouredLoops (colour k) i p.1) =
        ∏ i, a i ^ q.1.colouredLoops (colour k) i p.1 by simp [star_prod, star_pow, ha]]
    refine (basis_mul_basis_of_mat fun i => ?_).symm
    show mat i n n q.1.flip * mat i n n p.1.flip = _ • mat i n n (q.1.comp p.1).flip
    rw [mat_flip_eq_transpose, mat_flip_eq_transpose, mat_flip_eq_transpose,
      ← Matrix.transpose_mul, mat_comp i q.2 p.2, Matrix.transpose_smul]
  have hx : ∀ x ∈ Submodule.span K (Set.range (basis K a n)),
      ∀ y ∈ Submodule.span K (Set.range (basis K a n)),
        adjoint a n (x * y) = adjoint a n y * adjoint a n x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hp =>
      obtain ⟨p, rfl⟩ := hp
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ hq => obtain ⟨q, rfl⟩ := hq; exact hb p q
      | zero => simp
      | add _ _ _ _ hy hz => rw [mul_add, map_add, map_add, hy, hz, add_mul]
      | smul c _ _ hy => rw [mul_smul_comm, map_smulₛₗ, map_smulₛₗ, hy, smul_mul_assoc]
    | zero => simp
    | add _ _ _ _ hx hz =>
      intro y hy
      rw [add_mul, map_add, map_add, hx y hy, hz y hy, mul_add]
    | smul c _ _ hx =>
      intro y hy
      rw [smul_mul_assoc, map_smulₛₗ, map_smulₛₗ, hx y hy, mul_smul_comm]
  exact hx x (by rw [(basis K a n).span_eq]; trivial) y (by rw [(basis K a n).span_eq]; trivial)

end FussCatalan

end TemperleyLiebB
