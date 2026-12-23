import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SmoothTuple
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The local sign of two word maps is well defined on classes

For two maps into the tuples satisfying the surface relation that commute with conjugation, the
sign at a meeting does not depend on the frames that test it and is constant along conjugation.
Families of words that satisfy the surface relation in the free group give such maps.

## Main results

* `Canon.CassonHeegaard.isSignDefinedAt_restriction`
* `Canon.CassonHeegaard.HasLocalSign.unique`
* `Canon.CassonHeegaard.HasLocalSign.conj`
-/

noncomputable section

open Matrix Topology

namespace Canon.CassonHeegaard

open CharacterVariety (ofCoords toCoords toCoords_ofCoords ofCoords_add ofCoords_smul
  isSUTwoMatrix_ofCoords star_mul_self_suTwo self_mul_star_suTwo suTwo_apply)

variable {g : ℕ}

/-- The product of the commutators as a word map to one factor. -/
theorem relatorDifferential_eq (x : SUTwoTuple (Fin g × Fin 2)) (l : Fin 3)
    (c : (Fin g × Fin 2) × Fin 3) :
    relatorDifferential x l c =
      differentialMatrix (wordMap fun _ : Unit => SurfaceWord.orientableWord g) x ((), l) c :=
  rfl

/-- Words satisfying the surface relation give tuples satisfying it. -/
theorem relatorValue_restriction {w : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hw : FreeGroup.lift w (SurfaceWord.orientableWord g) = 1) (u : SUTwoTuple (Fin g)) :
    relatorValue (restriction w u) = 1 := by
  have h : FreeGroup.lift (restriction w u) = (FreeGroup.lift u).comp (FreeGroup.lift w) :=
    FreeGroup.ext_hom (f := FreeGroup.lift (restriction w u))
      (g := (FreeGroup.lift u).comp (FreeGroup.lift w)) fun j => by simp [restriction]
  rw [relatorValue, h, MonoidHom.comp_apply, hw, map_one]

/-- The relation kills the differential of words satisfying it. -/
theorem relatorDifferential_mul_differentialMatrix {w : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hw : FreeGroup.lift w (SurfaceWord.orientableWord g) = 1) (u : SUTwoTuple (Fin g)) :
    relatorDifferential (restriction w u) * differentialMatrix (restriction w) u = 0 := by
  ext l c
  have h := congrFun (congrFun (differentialMatrix_comp
    (fun _ : Unit => SurfaceWord.orientableWord g) w u) ((), l)) c
  have h1 : (fun x => wordMap (fun _ : Unit => SurfaceWord.orientableWord g) (wordMap w x)) =
      fun _ => (fun _ => 1 : SUTwoTuple Unit) :=
    funext fun x => funext fun _ => relatorValue_restriction hw x
  rw [h1] at h
  simp only [Matrix.mul_apply, relatorDifferential_eq]
  refine h.symm.trans ?_
  simp only [differentialMatrix, Matrix.of_apply, Matrix.zero_apply]
  exact (velocity_eq (D := fun _ => 0) (fun _ => hasTangent_const 1) () l).trans
    (by simp [map_zero])

/-- The relation kills the conjugation orbit of a tuple satisfying it. -/
theorem relatorDifferential_mul_orbitMatrix {x : SUTwoTuple (Fin g × Fin 2)}
    (hx : relatorValue x = 1) : relatorDifferential x * orbitMatrix x = 0 := by
  ext l c
  have h := congrFun (congrFun (differentialMatrix_mul_orbitMatrix
    (fun _ : Unit => SurfaceWord.orientableWord g) x) ((), l)) c
  simp only [Matrix.mul_apply, relatorDifferential_eq]
  refine h.trans ?_
  rw [orbitMatrix_eq, show wordMap _ x () = relatorValue x from rfl, hx, inv_one, adMatrix_one]
  simp

/-- The position of a slot of the surface in the order `a₁, b₁, a₂, b₂, …`. -/
def position (c : (Fin g × Fin 2) × Fin 3) : ℕ := 2 * (c.1.1 : ℕ) + c.1.2

theorem position_lt (c : (Fin g × Fin 2) × Fin 3) : position c < 2 * g := by
  obtain ⟨⟨i, b⟩, l⟩ := c
  simp only [position]
  omega

/-- The slot at a position. -/
def slot (m : ℕ) (h : m < 2 * g) : Fin g × Fin 2 :=
  (⟨m / 2, by omega⟩, ⟨m % 2, Nat.mod_lt _ two_pos⟩)

theorem position_slot (m : ℕ) (h : m < 2 * g) (l : Fin 3) : position (slot m h, l) = m := by
  simp only [position, slot]
  omega

theorem eq_of_position {c c' : (Fin g × Fin 2) × Fin 3} (h : position c = position c')
    (hl : c.2 = c'.2) : c = c' := by
  obtain ⟨⟨i, b⟩, l⟩ := c
  obtain ⟨⟨i', b'⟩, l'⟩ := c'
  simp only [position] at h
  simp only [Prod.mk.injEq, Fin.ext_iff] at hl ⊢
  omega

/-- The column of the frame to which a column of the first framing goes, the last to the orbit. -/
def slotLeft (p : Fin g × Fin 3) : (Fin g × Fin 2) × Fin 3 :=
  if (p.1 : ℕ) + 1 < g then (slot p.1 (by omega), p.2)
  else (slot (2 * g - 2) (by have := p.1.isLt; omega), p.2)

/-- The column of the frame to which a column of the second framing goes, the last to the orbit. -/
def slotRight (p : Fin g × Fin 3) : (Fin g × Fin 2) × Fin 3 :=
  (slot (g + p.1 - 1) (by have := p.1.isLt; omega), p.2)

/-- The block of a column of the frame: orbit, first framing, second framing, normal. -/
def blockKey (c : (Fin g × Fin 2) × Fin 3) : ℕ :=
  if position c + 1 < g then 1 else if position c + 2 < 2 * g then 2
  else if position c + 2 = 2 * g then 0 else 3

theorem position_slotLeft (p : Fin g × Fin 3) :
    position (slotLeft p) = if (p.1 : ℕ) + 1 < g then (p.1 : ℕ) else 2 * g - 2 := by
  unfold slotLeft
  split_ifs <;> exact position_slot _ _ _

theorem position_slotRight (p : Fin g × Fin 3) : position (slotRight p) = g + p.1 - 1 :=
  position_slot _ _ _

theorem snd_slotLeft (p : Fin g × Fin 3) : (slotLeft p).2 = p.2 := by
  unfold slotLeft
  split_ifs <;> rfl

variable {D E : Matrix ((Fin g × Fin 2) × Fin 3) (Fin g × Fin 3) ℝ}
  {A B : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ}
  {J N : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ}

/-- The columns of the frame by blocks. -/
theorem intersectionFrame_apply (r c : (Fin g × Fin 2) × Fin 3) :
    intersectionFrame D E A B J N r c =
      if h : position c + 1 < g then (D * A) r (⟨position c, by omega⟩, c.2)
      else if h' : position c + 2 < 2 * g then (E * B) r (⟨position c + 1 - g, by omega⟩, c.2)
      else if position c + 2 = 2 * g then J r c.2 else N r c.2 := by
  unfold intersectionFrame
  exact Matrix.of_apply ..

theorem intersectionFrame_slotLeft (hJ : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g →
    (D * A) r (i, l) = J r l) (r : (Fin g × Fin 2) × Fin 3) (p : Fin g × Fin 3) :
    intersectionFrame D E A B J N r (slotLeft p) = (D * A) r p := by
  obtain ⟨i, l⟩ := p
  rw [intersectionFrame_apply]
  have hp := position_slotLeft (i, l)
  simp only at hp
  by_cases h : (i : ℕ) + 1 < g
  · rw [if_pos h] at hp
    rw [dif_pos (by omega)]
    exact congrArg _ (Prod.ext (Fin.ext hp) (snd_slotLeft _))
  · rw [if_neg h] at hp
    rw [dif_neg (by omega), dif_neg (by omega), if_pos (by omega), hJ r l i (by omega),
      snd_slotLeft]

theorem intersectionFrame_slotRight (hJ : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g →
    (E * B) r (i, l) = J r l) (r : (Fin g × Fin 2) × Fin 3) (p : Fin g × Fin 3) :
    intersectionFrame D E A B J N r (slotRight p) = (E * B) r p := by
  obtain ⟨i, l⟩ := p
  have hi : (i : ℕ) < g := i.isLt
  have hp : position (slotRight (i, l)) = g + i - 1 := position_slotRight _
  rw [intersectionFrame_apply, dif_neg (by omega)]
  by_cases h : (i : ℕ) + 1 < g
  · rw [dif_pos (by omega)]
    exact congrArg _ (Prod.ext (Fin.ext (show _ + 1 - g = (i : ℕ) by omega)) rfl)
  · rw [dif_neg (by omega), if_pos (by omega), hJ r l i (by omega)]
    rfl

/-- An equation of a matrix with a framing whose last columns are the orbit. -/
theorem mul_last_eq {O : Matrix (Fin g × Fin 3) (Fin 3) ℝ}
    (hA : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → A r (i, l) = O r l)
    (r : (Fin g × Fin 2) × Fin 3) (l : Fin 3) (i : Fin g) (hi : (i : ℕ) + 1 = g) :
    (D * A) r (i, l) = (D * O) r l := by
  simp only [Matrix.mul_apply, hA _ l i hi]

/-- The determinant of a block triangular matrix, over any set containing the blocks. -/
theorem det_eq_prod_blocks {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {X : Matrix n n R} {b : n → ℕ}
    (h : X.BlockTriangular b) (S : Finset ℕ) (hS : ∀ i, b i ∈ S) :
    X.det = ∏ a ∈ S, (X.toSquareBlock b a).det := by
  rw [h.det]
  refine Finset.prod_subset (Finset.image_subset_iff.2 fun i _ => hS i) fun a _ ha => ?_
  have : IsEmpty {i // b i = a} := ⟨fun i => ha (Finset.mem_image.2 ⟨i.1, Finset.mem_univ _, i.2⟩)⟩
  exact Matrix.det_isEmpty

/-- The change between two framings with the same last columns has the determinant of its first
block. -/
theorem det_change_eq {X : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ}
    (hX : ∀ p q : Fin g × Fin 3, (q.1 : ℕ) + 1 = g → X p q = (1 : Matrix _ _ ℝ) p q) :
    X.det = (X.toSquareBlock (fun p => if (p.1 : ℕ) + 1 < g then 1 else 0) 1).det := by
  classical
  let b : Fin g × Fin 3 → ℕ := fun p => if (p.1 : ℕ) + 1 < g then 1 else 0
  have htri : X.BlockTriangular b := fun p q h => by
    simp only [b] at h
    split_ifs at h with h1 h2 <;> try omega
    rw [hX p q (by omega), Matrix.one_apply_ne]
    rintro rfl
    omega
  have h0 : (X.toSquareBlock b 0).det = 1 := by
    have e : X.toSquareBlock b 0 = 1 := by
      ext ⟨p, hp⟩ ⟨q, hq⟩
      simp only [b] at hp hq
      rw [Matrix.toSquareBlock_def, Matrix.of_apply, hX p q (by split_ifs at hq; omega)]
      simp [Matrix.one_apply]
    rw [e, Matrix.det_one]
  rw [det_eq_prod_blocks htri {0, 1} fun p => by simp only [b]; split_ifs <;> simp]
  rw [Finset.prod_pair (by norm_num), h0, one_mul]

/-- The matrix that takes a frame to that of changed framings. -/
def changeMatrix (X Y : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ)
    (W : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ) :
    Matrix ((Fin g × Fin 2) × Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ :=
  Matrix.of fun r c =>
    if h : position c + 1 < g then
      ∑ p, (if slotLeft p = r then X p (⟨position c, by omega⟩, c.2) else 0)
    else if h' : position c + 2 < 2 * g then
      ∑ p, (if slotRight p = r then Y p (⟨position c + 1 - g, by omega⟩, c.2) else 0)
    else if position c + 2 = 2 * g then (1 : Matrix _ _ ℝ) r c else W r c.2

variable {X Y : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ}
  {W : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ}

theorem blockTriangular_changeMatrix : (changeMatrix X Y W).BlockTriangular blockKey := by
  intro r c hrc
  simp only [changeMatrix, Matrix.of_apply]
  have hrlt := position_lt r
  have hclt := position_lt c
  split_ifs with h h' h''
  · refine Finset.sum_eq_zero fun p _ => if_neg fun e => ?_
    subst e
    have hp := position_slotLeft p
    simp only [blockKey, hp] at hrc
    have := p.1.isLt
    split_ifs at hrc hp <;> omega
  · refine Finset.sum_eq_zero fun p _ => if_neg fun e => ?_
    subst e
    have hp := position_slotRight p
    simp only [blockKey, hp] at hrc
    have := p.1.isLt
    split_ifs at hrc <;> omega
  · exact Matrix.one_apply_ne fun e => by subst e; exact lt_irrefl _ hrc
  · exfalso
    simp only [blockKey] at hrc
    split_ifs at hrc <;> omega

theorem det_changeMatrix_block_zero :
    ((changeMatrix X Y W).toSquareBlock blockKey 0).det = 1 := by
  have e : (changeMatrix X Y W).toSquareBlock blockKey 0 = 1 := by
    ext ⟨r, hr⟩ ⟨c, hc⟩
    rw [Matrix.toSquareBlock_def, Matrix.of_apply]
    simp only [blockKey] at hc
    have := position_lt c
    simp only [changeMatrix, Matrix.of_apply]
    split_ifs at hc ⊢
    first | omega | simp [Matrix.one_apply, Subtype.ext_iff]
  rw [e, Matrix.det_one]

theorem det_changeMatrix_block_one
    (hX1 : ∀ p q : Fin g × Fin 3, (q.1 : ℕ) + 1 = g → X p q = (1 : Matrix _ _ ℝ) p q) :
    ((changeMatrix X Y W).toSquareBlock blockKey 1).det = X.det := by
  rw [det_change_eq hX1]
  let e : {p : Fin g × Fin 3 // (if (p.1 : ℕ) + 1 < g then 1 else 0) = 1} →
      {c : (Fin g × Fin 2) × Fin 3 // blockKey c = 1} := fun p => ⟨slotLeft p.1, by
    have hp := p.2
    simp only [blockKey, position_slotLeft]
    split_ifs at hp ⊢
    omega⟩
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨p, hp⟩ ⟨q, hq⟩ h
      have h1 := congrArg (fun z => position z.1) h
      have h2 := congrArg (fun z => z.1.2) h
      simp only [e, position_slotLeft, snd_slotLeft] at h1 h2
      split_ifs at hp hq h1
      first | omega | exact Subtype.ext (Prod.ext (Fin.ext h1) h2)
    · rintro ⟨c, hc⟩
      simp only [blockKey] at hc
      have hc' : position c + 1 < g := by split_ifs at hc <;> omega
      refine ⟨⟨(⟨position c, by omega⟩, c.2), by simp [hc']⟩, Subtype.ext
        (eq_of_position ?_ (snd_slotLeft _))⟩
      simp [e, position_slotLeft, hc']
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective e he)]
  congr 1
  ext ⟨p, hp⟩ ⟨q, hq⟩
  have hq' : (q.1 : ℕ) + 1 < g := by split_ifs at hq; assumption
  have hp' : (p.1 : ℕ) + 1 < g := by split_ifs at hp; assumption
  have hpos : position (slotLeft q) = q.1 := by rw [position_slotLeft, if_pos hq']
  simp only [Matrix.submatrix_apply, Matrix.toSquareBlock_def, Matrix.of_apply,
    Equiv.ofBijective_apply, e, changeMatrix, dif_pos (show position (slotLeft q) + 1 < g by omega)]
  rw [Finset.sum_eq_single p]
  · rw [if_pos rfl]
    exact congrArg _ (Prod.ext (Fin.ext hpos) (snd_slotLeft q))
  · intro n _ hn
    refine if_neg fun h => hn ?_
    have h1 := congrArg position h
    have h2 := congrArg Prod.snd h
    rw [position_slotLeft, position_slotLeft, if_pos hp'] at h1
    rw [snd_slotLeft, snd_slotLeft] at h2
    have := n.1.isLt
    split_ifs at h1 <;> first | omega | exact Prod.ext (Fin.ext h1) h2
  · simp

theorem det_changeMatrix_block_two
    (hY1 : ∀ p q : Fin g × Fin 3, (q.1 : ℕ) + 1 = g → Y p q = (1 : Matrix _ _ ℝ) p q) :
    ((changeMatrix X Y W).toSquareBlock blockKey 2).det = Y.det := by
  rw [det_change_eq hY1]
  let e : {p : Fin g × Fin 3 // (if (p.1 : ℕ) + 1 < g then 1 else 0) = 1} →
      {c : (Fin g × Fin 2) × Fin 3 // blockKey c = 2} := fun p => ⟨slotRight p.1, by
    have hp := p.2
    simp only [blockKey, position_slotRight]
    split_ifs at hp ⊢ <;> omega⟩
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨p, hp⟩ ⟨q, hq⟩ h
      have h1 := congrArg (fun z => position z.1) h
      have h2 : p.2 = q.2 := congrArg (fun z => z.1.2) h
      simp only [e] at h1
      rw [position_slotRight, position_slotRight] at h1
      replace h1 : g + (p.1 : ℕ) - 1 = g + (q.1 : ℕ) - 1 := h1
      have := p.1.isLt
      have := q.1.isLt
      exact Subtype.ext (Prod.ext (Fin.ext (show (p.1 : ℕ) = q.1 by omega)) h2)
    · rintro ⟨c, hc⟩
      simp only [blockKey] at hc
      have hc' : g ≤ position c + 1 ∧ position c + 2 < 2 * g := by
        split_ifs at hc <;> omega
      refine ⟨⟨(⟨position c + 1 - g, by omega⟩, c.2),
        if_pos (by show position c + 1 - g + 1 < g; omega)⟩, Subtype.ext (eq_of_position ?_ rfl)⟩
      simp only [e, position_slotRight]
      omega
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective e he)]
  congr 1
  ext ⟨p, hp⟩ ⟨q, hq⟩
  have hq' : (q.1 : ℕ) + 1 < g := by split_ifs at hq; assumption
  have hpos := position_slotRight q
  have := q.1.isLt
  simp only [Matrix.submatrix_apply, Matrix.toSquareBlock_def, Matrix.of_apply,
    Equiv.ofBijective_apply, e, changeMatrix, dif_neg (show ¬ position (slotRight q) + 1 < g by
        omega),
    dif_pos (show position (slotRight q) + 2 < 2 * g by omega)]
  rw [Finset.sum_eq_single p]
  · rw [if_pos rfl]
    exact congrArg _ (Prod.ext (Fin.ext (show _ + 1 - g = (q.1 : ℕ) by omega)) rfl)
  · intro n _ hn
    refine if_neg fun h => hn ?_
    have h1 := congrArg position h
    have h2 : n.2 = p.2 := (congrArg Prod.snd h :)
    rw [position_slotRight, position_slotRight] at h1
    exact Prod.ext (Fin.ext (by omega)) h2
  · simp

theorem det_changeMatrix_block_three {P : Matrix (Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ}
    {N' : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ} (hg : 0 < g)
    (hPD : P * D = 0) (hPE : P * E = 0) (hPJ : P * J = 0)
    (hFW : intersectionFrame D E A B J N * W = N') :
    (P * N).det * ((changeMatrix X Y W).toSquareBlock blockKey 3).det = (P * N').det := by
  let F := intersectionFrame D E A B J N
  let e : Fin 3 → {c : (Fin g × Fin 2) × Fin 3 // blockKey c = 3} := fun l =>
    ⟨(slot (2 * g - 1) (by omega), l), by
      simp only [blockKey, position_slot]
      split_ifs <;> omega⟩
  have hk : ∀ c : (Fin g × Fin 2) × Fin 3, blockKey c = 3 → position c = 2 * g - 1 :=
    fun c hc => by
      have := position_lt c
      simp only [blockKey] at hc
      split_ifs at hc <;> omega
  have he : Function.Bijective e := ⟨fun l m h => congrArg (fun z => z.1.2) h,
    fun ⟨c, hc⟩ => ⟨c.2, Subtype.ext (eq_of_position
      ((position_slot _ _ _).trans (hk c hc).symm) rfl)⟩⟩
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective e he), ← Matrix.det_mul]
  congr 1
  ext l m
  rw [← hFW, Matrix.mul_apply, ← Matrix.mul_assoc, Matrix.mul_apply]
  have hPDA : ∀ r p, (P * (D * A)) r p = 0 := fun r p => by
    rw [← Matrix.mul_assoc, hPD]; simp
  have hPEB : ∀ r p, (P * (E * B)) r p = 0 := fun r p => by
    rw [← Matrix.mul_assoc, hPE]; simp
  have hPF : ∀ r : Fin 3, ∀ c, blockKey c ≠ 3 → (P * F) r c = 0 := fun r c hc => by
    have := position_lt c
    simp only [F, Matrix.mul_apply, intersectionFrame_apply]
    simp only [blockKey] at hc
    split_ifs at hc ⊢ <;> first
      | omega
      | exact hPDA _ _
      | exact hPEB _ _
      | exact (congrFun (congrFun hPJ r) c.2)
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun c => blockKey c = 3)
    (Finset.subset_univ _) fun c _ hc => by
      rw [hPF l c (by simpa using hc), zero_mul]]
  refine Finset.sum_bij (fun n _ => (e n).1) (fun n _ => by simp [(e n).2])
    (fun a _ b _ h => congrArg Prod.snd h) (fun c hc => ?_) fun n _ => ?_
  · obtain ⟨n, hn⟩ := he.2 ⟨c, (Finset.mem_filter.1 hc).2⟩
    exact ⟨n, Finset.mem_univ _, congrArg Subtype.val hn⟩
  · have hpn : ∀ n : Fin 3, position (e n).1 = 2 * g - 1 := fun n => position_slot _ _ _
    congr 1
    · simp only [Matrix.mul_apply, intersectionFrame_apply, hpn]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega)]
    · simp only [Matrix.submatrix_apply, Matrix.toSquareBlock_def, Matrix.of_apply,
        Equiv.ofBijective_apply, changeMatrix, hpn]
      rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega)]

/-- Changes of the framings keep the sign of the frame. -/
theorem det_intersectionFrame_pos {A' B' : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ}
    {N' : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ}
    {O Q : Matrix (Fin g × Fin 3) (Fin 3) ℝ} {P : Matrix (Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ}
    (hg : 0 < g) (hA : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → A r (i, l) = O r l)
    (hA' : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → A' r (i, l) = O r l)
    (hB : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → B r (i, l) = Q r l)
    (hB' : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → B' r (i, l) = Q r l)
    (hDO : D * O = J) (hEQ : E * Q = J) (hPD : P * D = 0) (hPE : P * E = 0) (hPJ : P * J = 0)
    (dA : 0 < A.det) (dA' : 0 < A'.det) (dB : 0 < B.det) (dB' : 0 < B'.det)
    (dN : 0 < (P * N).det) (dN' : 0 < (P * N').det)
    (hd : (intersectionFrame D E A B J N).det ≠ 0) :
    ∃ t > 0, (intersectionFrame D E A' B' J N').det = (intersectionFrame D E A B J N).det * t := by
  classical
  let F := intersectionFrame D E A B J N
  let X := A⁻¹ * A'
  let Y := B⁻¹ * B'
  let W := F⁻¹ * N'
  let T := changeMatrix X Y W
  have hAX : A * X = A' := Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 dA.ne')
  have hBY : B * Y = B' := Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 dB.ne')
  have hFW : F * W = N' := Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 hd)
  have hFT : F * T = intersectionFrame D E A' B' J N' := by
    ext x c
    rw [intersectionFrame_apply, Matrix.mul_apply]
    simp only [T, changeMatrix, Matrix.of_apply]
    split_ifs with h h' h''
    · simp only [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, F,
        intersectionFrame_slotLeft fun r l i hi => (mul_last_eq hA r l i hi).trans (by rw [hDO]),
        ← Matrix.mul_apply, Matrix.mul_assoc, hAX]
    · simp only [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, F,
        intersectionFrame_slotRight fun r l i hi => (mul_last_eq hB r l i hi).trans (by rw [hEQ]),
        ← Matrix.mul_apply, Matrix.mul_assoc, hBY]
    · rw [← Matrix.mul_apply, Matrix.mul_one]
      simp only [F, intersectionFrame_apply, dif_neg h, dif_neg h', if_pos h'']
    · rw [← Matrix.mul_apply, hFW]
  have hX1 : ∀ p q : Fin g × Fin 3, (q.1 : ℕ) + 1 = g → X p q = (1 : Matrix _ _ ℝ) p q :=
    fun p q hq => by
      rw [← Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 dA.ne')]
      simp only [X, Matrix.mul_apply, hA _ q.2 q.1 hq, hA' _ q.2 q.1 hq]
  have hY1 : ∀ p q : Fin g × Fin 3, (q.1 : ℕ) + 1 = g → Y p q = (1 : Matrix _ _ ℝ) p q :=
    fun p q hq => by
      rw [← Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.2 dB.ne')]
      simp only [Y, Matrix.mul_apply, hB _ q.2 q.1 hq, hB' _ q.2 q.1 hq]
  have hXpos : 0 < X.det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    positivity
  have hYpos : 0 < Y.det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    positivity
  have hb3 := det_changeMatrix_block_three (X := X) (Y := Y) hg hPD hPE hPJ hFW
  refine ⟨T.det, ?_, by rw [← hFT, Matrix.det_mul]⟩
  rw [det_eq_prod_blocks blockTriangular_changeMatrix {0, 1, 2, 3} fun c => by
      simp only [blockKey]; split_ifs <;> simp,
    Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_pair (by norm_num),
    det_changeMatrix_block_zero, one_mul, det_changeMatrix_block_one hX1,
    det_changeMatrix_block_two hY1]
  have h3 : 0 < ((changeMatrix X Y W).toSquareBlock blockKey 3).det :=
    (pos_iff_pos_of_mul_pos (hb3 ▸ dN')).1 dN
  positivity

/-- No sign exists in genus zero, as the relation has no image. -/
theorem HasLocalSign.pos {f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}
    {u v : SUTwoTuple (Fin g)} {s : ℤ} (H : HasLocalSign f h u v s) : 0 < g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · obtain ⟨-, -, A, B, N, -, -, hN, -⟩ := H
    have : relatorDifferential (h v) * N = 0 := by
      ext r c
      simp [Matrix.mul_apply]
    rw [this, Matrix.det_zero] at hN
    exact absurd hN (lt_irrefl 0)
  · exact hg

/-- What a map of tuples needs at `u` for its signs there to be well defined: it is differentiable
along the orbit of `u`, its value satisfies the relation, which kills its differential, and it and
its differential commute with conjugation. -/
structure IsSignDefinedAt (f : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2))
    (u : SUTwoTuple (Fin g)) : Prop where
  /-- The entries extend differentiably near each conjugate. -/
  differentiable : ∀ k, ∃ F : (Fin g → Fin 2 → Fin 2 → ℂ) → Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ,
    DifferentiableAt ℝ F (entries (conjugate k u)) ∧
      ∀ᶠ x in 𝓝 (conjugate k u), F (entries x) = entries (f x)
  /-- The value satisfies the relation. -/
  relation : relatorValue (f u) = 1
  /-- The relation kills the differential. -/
  relator_mul : relatorDifferential (f u) * differentialMatrix f u = 0
  /-- The differential carries the orbit to that of the value. -/
  mul_orbit : differentialMatrix f u * orbitMatrix u = orbitMatrix (f u)
  /-- The map commutes with conjugation. -/
  map_conjugate : ∀ k, f (conjugate k u) = conjugate k (f u)
  /-- The differential commutes with conjugation. -/
  differential_conjugate : ∀ k,
    differentialMatrix f (conjugate k u) * adBlock k = adBlock k * differentialMatrix f u

/-- Words that satisfy the surface relation give a map at which signs are well defined. -/
theorem isSignDefinedAt_restriction {w : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hw : FreeGroup.lift w (SurfaceWord.orientableWord g) = 1) (u : SUTwoTuple (Fin g)) :
    IsSignDefinedAt (restriction w) u :=
  ⟨fun _ => (isSmoothFamily_wordMap w).exists_differentiableAt 0 _,
    relatorValue_restriction hw u, relatorDifferential_mul_differentialMatrix hw u,
    differentialMatrix_mul_orbitMatrix w u, fun k => wordMap_conjugate w k u,
    fun k => differentialMatrix_conjugate w k u⟩

/-- The sign at a meeting is unique, whichever framings test it. -/
theorem HasLocalSign.unique {f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}
    {u v : SUTwoTuple (Fin g)} {s s' : ℤ}
    (H : HasLocalSign f h u v s) (H' : HasLocalSign f h u v s') : s = s' := by
  have hg := H.pos
  obtain ⟨hm, ⟨⟨-, -, hfD, hfO⟩, -, hhx, hhE, hhO⟩, A, B, N, dA, dB, dN, hA, hB, hd⟩ := H
  obtain ⟨-, -, A', B', N', dA', dB', dN', hA', hB', hd'⟩ := H'
  simp only at hd hd'
  obtain ⟨t, ht, e⟩ := det_intersectionFrame_pos (O := orbitMatrix u) (Q := orbitMatrix v)
    (D := differentialMatrix f u) (E := differentialMatrix h v)
    (J := orbitMatrix (h v)) (P := relatorDifferential (h v)) hg hA hA' hB hB'
    (hfO.trans (congrArg orbitMatrix hm)) hhO
    (by rw [← hm]; exact hfD) hhE
    (relatorDifferential_mul_orbitMatrix hhx)
    dA dA' dB dB' dN dN' (by rcases hd with ⟨h, -⟩ | ⟨h, -⟩; exacts [h.ne', h.ne])
  rw [e] at hd'
  rcases hd with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases hd' with ⟨h', rfl⟩ | ⟨h', rfl⟩ <;>
    first | rfl | (exfalso; nlinarith)

/-- Where signs are well defined the map is tangent to the representations. -/
theorem IsSignDefinedAt.isTangentAt {f : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}
    {u : SUTwoTuple (Fin g)} (hf : IsSignDefinedAt f u) : IsTangentAt f u :=
  ⟨(funext fun i => by simp [conjugate] : conjugate 1 u = u) ▸ hf.differentiable 1, hf.relation,
    hf.relator_mul, hf.mul_orbit⟩

/-- Right multiplication by a block conjugation acts on each block of columns. -/
theorem mul_adBlock_apply {α κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix α (κ × Fin 3) ℝ)
    (k : SUTwoGroup) (r : α) (i : κ) (l : Fin 3) :
    (M * adBlock (κ := κ) k) r (i, l) = ∑ m, M r (i, m) * adMatrix k m l := by
  simp only [Matrix.mul_apply, adBlock, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_zero]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- Conjugating both tuples keeps the sign. -/
theorem HasLocalSign.conj {f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}
    {u v : SUTwoTuple (Fin g)} (hf : IsSignDefinedAt f u) (hh : IsSignDefinedAt h v) {s : ℤ}
    (H : HasLocalSign f h u v s) (k : SUTwoGroup) :
    HasLocalSign f h (conjugate k u) (conjugate k v) s := by
  obtain ⟨hm, -, A, B, N, dA, dB, dN, hA, hB, hd⟩ := H
  have hR : adMatrix k * adMatrix k⁻¹ = 1 := by rw [← adMatrix_mul, mul_inv_cancel, adMatrix_one]
  have hK : ∀ {κ : Type} [Fintype κ] [DecidableEq κ],
      adBlock (κ := κ) k * adBlock k⁻¹ = 1 ∧ adBlock (κ := κ) k⁻¹ * adBlock k = 1 :=
    ⟨by rw [adBlock_mul, mul_inv_cancel, adBlock_one],
      by rw [adBlock_mul, inv_mul_cancel, adBlock_one]⟩
  have horb : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (x : SUTwoTuple κ),
      adBlock k * orbitMatrix x * adMatrix k⁻¹ = orbitMatrix (conjugate k x) := fun x => by
    rw [← orbitMatrix_conjugate, Matrix.mul_assoc, hR, Matrix.mul_one]
  have hdif : ∀ {f : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)} {x : SUTwoTuple (Fin g)}
      (_ : IsSignDefinedAt f x) (M : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ),
      differentialMatrix f (conjugate k x) * (adBlock k * M * adBlock k⁻¹) =
        adBlock k * (differentialMatrix f x * M) * adBlock k⁻¹ := fun hx M => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hx.differential_conjugate,
      Matrix.mul_assoc (adBlock k)]
  have hcol : ∀ (O : Matrix (Fin g × Fin 3) (Fin 3) ℝ)
      (M : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ),
      (∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → M r (i, l) = O r l) →
      ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → (adBlock (κ := Fin g) k * M * adBlock (κ := Fin g)
          k⁻¹) r (i, l) =
        (adBlock (κ := Fin g) k * O * adMatrix k⁻¹) r l := fun O M hM r l i hi => by
    rw [mul_adBlock_apply]
    simp only [Matrix.mul_apply, hM _ _ i hi]
  have hdet : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix (κ × Fin 3) (κ × Fin 3) ℝ),
      (adBlock k * M * adBlock k⁻¹).det = M.det := fun {κ} _ _ M => by
    rw [Matrix.det_mul_right_comm, (hK (κ := κ)).1, Matrix.one_mul]
  have hm' : f (conjugate k u) = h (conjugate k v) := by
    rw [hf.map_conjugate, hh.map_conjugate, hm]
  have hv : h (conjugate k v) = conjugate k (h v) := hh.map_conjugate k
  have hconj : ∀ x : SUTwoTuple (Fin g × Fin 2),
      relatorDifferential (conjugate k x) * adBlock k = adMatrix k * relatorDifferential x := by
    intro x
    ext l c
    have e := congrFun (congrFun (differentialMatrix_conjugate
      (fun _ : Unit => SurfaceWord.orientableWord g) k x) ((), l)) c
    simp only [Matrix.mul_apply, relatorDifferential_eq] at e ⊢
    rw [e, Fintype.sum_prod_type]
    simp [adBlock]
  have hrel : relatorDifferential (conjugate k (h v)) *
      (adBlock (κ := Fin g × Fin 2) k * N * adMatrix k⁻¹) =
      adMatrix k * (relatorDifferential (h v) * N) * adMatrix k⁻¹ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc (adMatrix k), hconj]
  have htan : ∀ {f : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)} {x : SUTwoTuple (Fin g)}
      (_ : IsSignDefinedAt f x), IsTangentAt f (conjugate k x) := fun {f x} hx => by
    have hval := hx.map_conjugate k
    have hD := hdif hx 1
    rw [Matrix.mul_one, Matrix.mul_one, (hK (κ := Fin g)).1, Matrix.mul_one] at hD
    refine ⟨hx.differentiable k, ?_, ?_, ?_⟩
    · rw [hval]
      exact (congrFun (wordMap_conjugate (fun _ : Unit => SurfaceWord.orientableWord g) k (f x))
        ()).trans (by simp [conjugate, show wordMap
          (fun _ : Unit => SurfaceWord.orientableWord g) (f x) () = 1 from hx.relation])
    · rw [hval, hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hconj (f x), Matrix.mul_assoc
        (adMatrix k), hx.relator_mul, Matrix.mul_zero, Matrix.zero_mul]
    · rw [hval, hD, ← horb x, ← horb (f x), ← hx.mul_orbit]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (adBlock (κ := Fin g) k⁻¹) (adBlock (κ := Fin g) k),
        (hK (κ := Fin g)).2, Matrix.one_mul]
  refine ⟨hm', ⟨htan hf, htan hh⟩, adBlock (κ := Fin g) k * A * adBlock k⁻¹,
    adBlock (κ := Fin g) k * B * adBlock k⁻¹,
    adBlock (κ := Fin g × Fin 2) k * N * adMatrix k⁻¹, by rwa [hdet], by rwa [hdet], ?_, ?_, ?_, ?_⟩
  · rw [hv, hrel, Matrix.det_mul_right_comm, hR, Matrix.one_mul]
    exact dN
  · intro r l i hi
    rw [hcol _ A hA r l i hi, horb]
  · intro r l i hi
    rw [hcol _ B hB r l i hi, horb]
  · have key : intersectionFrame (differentialMatrix f (conjugate k u))
        (differentialMatrix h (conjugate k v)) (adBlock k * A * adBlock k⁻¹)
        (adBlock k * B * adBlock k⁻¹) (orbitMatrix (h (conjugate k v)))
        (adBlock (κ := Fin g × Fin 2) k * N * adMatrix k⁻¹) =
      adBlock k * intersectionFrame (differentialMatrix f u)
        (differentialMatrix h v) A B (orbitMatrix (h v)) N *
        adBlock k⁻¹ := by
      ext r ⟨c, l⟩
      rw [mul_adBlock_apply, intersectionFrame_apply, hdif hf, hdif hh, hv, ← horb]
      have hp : ∀ m : Fin 3, position (c, m) = position (c, l) := fun m => rfl
      split_ifs with h₁ h₂ h₃
      · rw [mul_adBlock_apply]
        simp only [Matrix.mul_apply, intersectionFrame_apply, hp, dif_pos h₁]
      · rw [mul_adBlock_apply]
        simp only [Matrix.mul_apply, intersectionFrame_apply, hp, dif_neg h₁, dif_pos h₂]
      · simp only [Matrix.mul_apply, intersectionFrame_apply, hp, dif_neg h₁, dif_neg h₂, if_pos h₃]
      · simp only [Matrix.mul_apply, intersectionFrame_apply, hp, dif_neg h₁, dif_neg h₂, if_neg h₃]
    simp only [key, hdet]
    exact hd

end Canon.CassonHeegaard
