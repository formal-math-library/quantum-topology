import Canon.Lemmas.Soergel.Cartan.GraphStep

/-!
# The complexes of graphs of a dihedral group

For two endomorphisms `p`, `q` the ball of radius `l` at `p` consists of the alternating products
of length less than `l` and the one of length `l` beginning with `p`. The balls at `p` and at `q`
are the sets of a complex with two terms in each degree between the extreme ones, whose
differential is the sum of all restrictions with alternating signs.

* `Soergel.GraphBimodule.altProd`, `ball`: alternating products and balls.
* `Soergel.GraphBimodule.dihedralDiagram`: the complex of balls up to radius `L`.
* `Soergel.GraphBimodule.htpyEquiv_cartanPositive_tensor_dihedral`: tensoring with `F_s` raises
  the radius by one.
* `Soergel.GraphBimodule.htpyEquiv_dihedral_zero`, `htpyEquiv_dihedral_comm`: radius zero, and
  the symmetry in `p` and `q` at a radius where the two alternating products agree.
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel.GraphBimodule

section Monoid

variable {M : Type*} [Monoid M]

/-- The product `p q p …` of `j` factors. -/
def altProd (p q : M) : ℕ → M
  | 0 => 1
  | j + 1 => p * altProd q p j

@[simp]
theorem altProd_zero (p q : M) : altProd p q 0 = 1 :=
  rfl

theorem altProd_succ (p q : M) (j : ℕ) : altProd p q (j + 1) = p * altProd q p j :=
  rfl

/-- The alternating products of length less than `l`, and the one of length `l` that begins with
`p`. -/
def ball (p q : M) (l : ℕ) : Set M :=
  {w | (∃ j ≤ l, w = altProd p q j) ∨ ∃ j < l, w = altProd q p j}

theorem ball_subset_ball {p q : M} {l l' : ℕ} (h : l ≤ l') : ball p q l ⊆ ball p q l' := by
  rintro w (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
  · exact Or.inl ⟨j, hj.trans h, rfl⟩
  · exact Or.inr ⟨j, hj.trans_le h, rfl⟩

theorem ball_subset_ball_swap {p q : M} {l l' : ℕ} (h : l < l') : ball q p l ⊆ ball p q l' := by
  rintro w (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
  · exact Or.inr ⟨j, hj.trans_lt h, rfl⟩
  · exact Or.inl ⟨j, by omega, rfl⟩

theorem ball_zero (p q : M) : ball p q 0 = {1} := by
  ext w
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, -⟩)
    · rw [Nat.le_zero.mp hj]; rfl
    · omega
  · rintro rfl
    exact Or.inl ⟨0, le_rfl, rfl⟩

theorem mul_mem_ball {p q : M} (hp : p * p = 1) {l : ℕ} (hl : 1 ≤ l) {w : M}
    (hw : w ∈ ball p q l) : p * w ∈ ball p q l := by
  rcases hw with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · rcases j with _ | j
    · exact Or.inl ⟨1, hl, by rw [altProd_succ]; rfl⟩
    · exact Or.inr ⟨j, hj, by rw [altProd_succ, ← mul_assoc, hp, one_mul]⟩
  · exact Or.inl ⟨j + 1, hj, rfl⟩

theorem mem_or_mul_mem_ball {p q : M} (hp : p * p = 1) {l : ℕ} {w : M}
    (hw : w ∈ ball p q (l + 1)) : w ∈ ball q p l ∨ p * w ∈ ball q p l := by
  rcases hw with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · rcases j with _ | j
    · exact Or.inl (Or.inl ⟨0, Nat.zero_le _, rfl⟩)
    · exact Or.inr (Or.inl ⟨j, by omega, by rw [altProd_succ, ← mul_assoc, hp, one_mul]⟩)
  · exact Or.inl (Or.inl ⟨j, by omega, rfl⟩)

theorem eq_of_mem_ball_of_notMem {p q : M} {l : ℕ} (hl : 1 ≤ l) {w : M} (hw : w ∈ ball q p l)
    (hw' : 2 ≤ l → w ∉ ball p q (l - 1)) :
    w = altProd q p (l - 1) ∨ w = altProd q p l := by
  rcases hw with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · by_cases h : j + 1 < l
    · exact absurd (Or.inr ⟨j, by omega, rfl⟩) (hw' (by omega))
    · obtain rfl | rfl : j = l - 1 ∨ j = l := by omega
      · exact Or.inl rfl
      · exact Or.inr rfl
  · by_cases h : 2 ≤ l
    · exact absurd (Or.inl ⟨j, by omega, rfl⟩) (hw' h)
    · obtain rfl : j = 0 := by omega
      obtain rfl : l = 1 := by omega
      exact Or.inl rfl

theorem ball_comm {p q : M} {m : ℕ} (h : altProd p q m = altProd q p m) :
    ball p q m = ball q p m := by
  ext w
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · rcases hj.lt_or_eq with hj | rfl
      · exact Or.inr ⟨j, hj, rfl⟩
      · exact Or.inl ⟨j, le_rfl, h⟩
    · exact Or.inl ⟨j, hj.le, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · rcases hj.lt_or_eq with hj | rfl
      · exact Or.inr ⟨j, hj, rfl⟩
      · exact Or.inl ⟨j, le_rfl, h.symm⟩
    · exact Or.inl ⟨j, hj.le, rfl⟩

end Monoid

/-- The indices of the complex of balls of radius at most `L`: both balls for the radii strictly
between `0` and `L`, one ball for these two. -/
def IsVertex (L : ℕ) (v : ℕ × Bool) : Prop :=
  (1 ≤ v.1 ∧ v.1 < L) ∨ ((v.1 = 0 ∨ v.1 = L) ∧ v.2 = true)

theorem IsVertex.le {L : ℕ} {v : ℕ × Bool} (h : IsVertex L v) : v.1 ≤ L := by
  rcases h with h | ⟨h | h, -⟩ <;> omega

theorem isVertex_false {L l : ℕ} : IsVertex L (l, false) ↔ 1 ≤ l ∧ l < L := by
  simp [IsVertex]

theorem isVertex_true {L l : ℕ} : IsVertex L (l, true) ↔ l ≤ L := by
  simp only [IsVertex, and_true]
  omega

variable {k : Type} [CommRing k] {n : ℕ}

/-- The ball of an index: at `p` for `true`, at `q` for `false`. -/
def vertexSet (L : ℕ) (p q : degreeEnd k n) (v : ℕ × Bool) : Set (degreeEnd k n) :=
  {w | IsVertex L v ∧ w ∈ bif v.2 then ball p q v.1 else ball q p v.1}

theorem vertexSet_true {L l : ℕ} (h : l ≤ L) (p q : degreeEnd k n) :
    vertexSet L p q (l, true) = ball p q l := by
  ext w; simp [vertexSet, isVertex_true, h]

theorem vertexSet_false {L l : ℕ} (h : 1 ≤ l ∧ l < L) (p q : degreeEnd k n) :
    vertexSet L p q (l, false) = ball q p l := by
  ext w; simp [vertexSet, isVertex_false, h]

/-- The sources of the differential at radius `l`. -/
def dihedralSrc (k : Type) [CommRing k] (L l : ℕ) : List (k × (ℕ × Bool)) :=
  if l + 1 < L then [(1, (l + 1, true)), (-1, (l + 1, false))]
  else if l + 1 = L then [(1, (L, true))] else []

theorem isVertex_of_mem_dihedralSrc {L l : ℕ} {u : k × (ℕ × Bool)}
    (hu : u ∈ dihedralSrc k L l) : IsVertex L u.2 ∧ u.2.1 = l + 1 := by
  unfold dihedralSrc at hu
  split_ifs at hu with h₁ h₂
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨isVertex_true.mpr h₁.le, rfl⟩
    · exact ⟨isVertex_false.mpr ⟨by omega, h₁⟩, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    subst hu
    exact ⟨isVertex_true.mpr le_rfl, h₂.symm⟩
  · simp at hu

/-- The complex of the balls at `p` and `q` of radius at most `L`, radius `l` in homological
degree `L - l`, shifted by `L`. -/
def dihedralDiagram (L : ℕ) (p q : degreeEnd k n) : Diagram k n where
  V := ℕ × Bool
  support := Finset.range (L + 1) ×ˢ Finset.univ
  set := vertexSet L p q
  set_eq_empty v hv := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun w hw => hv ?_
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    have := hw.1.le
    omega
  deg v := (L : ℤ) - v.1
  shift := L
  src v := dihedralSrc k L v.1
  isSource :=
    { shift_eq := rfl
      subset := fun v u hu w hw => by
        obtain ⟨hv, hl⟩ := isVertex_of_mem_dihedralSrc hu
        refine ⟨hv, ?_⟩
        obtain ⟨l, b⟩ := v
        obtain ⟨c, l', b'⟩ := u
        simp only at hl
        subst hl
        have h := hw.2
        cases b <;> cases b' <;> simp only [cond_true, cond_false] at h ⊢
        · exact ball_subset_ball l.le_succ h
        · exact ball_subset_ball_swap l.lt_succ_self h
        · exact ball_subset_ball_swap l.lt_succ_self h
        · exact ball_subset_ball l.le_succ h
      deg_eq := fun v u hu _ => by
        have := (isVertex_of_mem_dihedralSrc hu).2
        simp only [this]
        push_cast
        ring }
  src_sq v _ y := by
    unfold dihedralSrc
    split_ifs <;> simp

/-- Radius zero is the regular bimodule. -/
theorem htpyEquiv_dihedral_zero (p q : degreeEnd k n) :
    BimoduleComplex.HtpyEquiv (regular k n) (dihedralDiagram 0 p q).complex := by
  let D : Diagram k n := dihedralDiagram 0 p q
  have hset : D.set (0, true) = {1} := (vertexSet_true le_rfl p q).trans (ball_zero p q)
  have h1 : (1 : degreeEnd k n) ∈ D.set (0, true) := by rw [hset]; rfl
  have hunique : ∀ (v : ℕ × Bool) w, w ∈ D.set v → v = (0, true) ∧ w = 1 := by
    rintro ⟨l, b⟩ w hw
    obtain ⟨hv, hw'⟩ : IsVertex 0 (l, b) ∧ w ∈ (bif b then ball p q l else ball q p l) := hw
    obtain rfl : l = 0 := Nat.le_zero.mp hv.le
    cases b
    · exact absurd (isVertex_false.mp hv).1 (by omega)
    · exact ⟨rfl, by rwa [cond_true, ball_zero] at hw'⟩
  let f : MvPolynomial (Fin n) k →ₗ[k] D.complex.carrier :=
    D.gen (0, true) ∘ₗ (TensorProduct.mk k _ _).flip 1
  let g : D.complex.carrier →ₗ[k] MvPolynomial (Fin n) k :=
    LinearMap.proj (R := k) (φ := fun _ : degreeEnd k n => MvPolynomial (Fin n) k) 1 ∘ₗ
      LinearMap.proj (R := k) (φ := fun _ : ℕ × Bool => degreeEnd k n → MvPolynomial (Fin n) k)
        (0, true) ∘ₗ D.values
  have gf : ∀ r, g (f r) = r := fun r => by
    change D.values (D.gen (0, true) (r ⊗ₜ[k] 1)) (0, true) 1 = r
    rw [D.values_gen_same h1, evalAt_tmul, map_one, mul_one]
  have fg : ∀ x, f (g x) = x := fun x => D.complex_ext fun v w hw => by
    obtain ⟨rfl, rfl⟩ := hunique v w hw
    exact gf (g x)
  let e : (regular k n).carrier ≃ₗ[k] D.complex.carrier :=
    LinearEquiv.ofLinearMap f g (LinearMap.ext fg) (LinearMap.ext gf)
  have he : ∀ r, e r = D.gen (0, true) (r ⊗ₜ[k] 1) := fun r => rfl
  refine ⟨BimoduleComplex.HtpyData.ofEquiv' e ⟨fun i r => ?_, fun i r => ?_, fun a b r hr => ?_⟩
    fun r => ?_⟩
  · refine (he _).trans
      (Eq.trans ?_ ((congrArg (D.complex.xl i) (he r)).trans (D.complex_xl_gen i _ _)).symm)
    refine congrArg _ ?_
    have hx : ∀ r : MvPolynomial (Fin n) k,
        (X i * r) ⊗ₜ[k] (1 : MvPolynomial (Fin n) k) = (X i ⊗ₜ[k] 1) * (r ⊗ₜ[k] 1) := by simp
    exact hx r
  · refine (he _).trans
      (Eq.trans ?_ ((congrArg (D.complex.xr i) (he r)).trans (D.complex_xr_gen i _ _)).symm)
    refine D.complex_ext fun v w hw => ?_
    obtain ⟨rfl, rfl⟩ := hunique v w hw
    refine (D.values_gen_same h1 _).trans (Eq.trans ?_ (D.values_gen_same h1 _).symm)
    have hx : ∀ r : MvPolynomial (Fin n) k,
        evalAt (1 : degreeEnd k n) ((X i * r) ⊗ₜ[k] (1 : MvPolynomial (Fin n) k)) =
          evalAt (1 : degreeEnd k n) ((1 ⊗ₜ[k] X i) * (r ⊗ₜ[k] 1)) := fun r => by simp [mul_comm]
    exact hx r
  · rw [add_zero, add_zero]
    have key : ∀ r : MvPolynomial (Fin n) k,
        r ∈ (if b = 0 then polyPiece k n a else ⊥) → f r ∈ D.complex.piece a b := by
      intro r' hr'
      split_ifs at hr' with hb
      · subst hb
        have h : r' ⊗ₜ[k] (1 : MvPolynomial (Fin n) k) ∈
            Internal.tensorPiece (polyPiece k n) (polyPiece k n) (a + D.shift) :=
          Submodule.subset_span ⟨a, r', 1, hr',
            by simpa [D, dihedralDiagram] using one_mem_polyPiece k n, rfl⟩
        exact D.gen_mem_piece (v := ((0, true) : ℕ × Bool)) h
      · rw [(Submodule.mem_bot k).mp hr', map_zero]
        exact zero_mem _
    exact key r hr
  · rw [BimoduleComplex.regular_d_apply, map_zero]
    refine Eq.symm ((congrArg D.complex.d (he r)).trans ((D.d_gen _ _).trans
      (Finset.sum_eq_zero fun u _ => ?_)))
    simp [D, dihedralDiagram, dihedralSrc, listCoeff]
    exact zero_smul _ _

/-- The sources of the comparison of the complexes at `(p, q)` and at `(q, p)`. -/
def swapSrc (k : Type) [CommRing k] (m : ℕ) (v : ℕ × Bool) : List (k × (ℕ × Bool)) :=
  if 1 ≤ v.1 ∧ v.1 < m then [((-1) ^ v.1, (v.1, !v.2))]
  else if v.1 = 0 ∧ v.2 = true then [(1, (0, true))]
  else if v.1 = m ∧ v.2 = true then [((-1) ^ (m + 1), (m, true))] else []

/-- At a radius where the two alternating products agree the complex is symmetric. -/
theorem htpyEquiv_dihedral_comm {m : ℕ} (hm : 2 ≤ m) {p q : degreeEnd k n}
    (h : altProd p q m = altProd q p m) :
    BimoduleComplex.HtpyEquiv (dihedralDiagram m p q).complex (dihedralDiagram m q p).complex := by
  have hsrc : ∀ p q : degreeEnd k n, altProd p q m = altProd q p m →
      Shape.IsSource (dihedralDiagram m p q).toShape (dihedralDiagram m q p).toShape 0
        (swapSrc k m) := fun p q h =>
    { shift_eq := rfl
      subset := fun (v : ℕ × Bool) (u : k × (ℕ × Bool)) (hu : u ∈ swapSrc k m v) => by
        obtain ⟨l, b⟩ := v
        change vertexSet m q p (l, b) ⊆ vertexSet m p q u.2
        unfold swapSrc at hu
        split_ifs at hu with h₁ h₂ h₃ <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;> subst hu
        · cases b <;>
            simp [vertexSet_true (Nat.le_of_lt h₁.2), vertexSet_false h₁]
        · obtain ⟨rfl, rfl⟩ := h₂
          rw [vertexSet_true (Nat.zero_le _), vertexSet_true (Nat.zero_le _), ball_zero, ball_zero]
        · obtain ⟨rfl, rfl⟩ := h₃
          rw [vertexSet_true le_rfl, vertexSet_true le_rfl, ball_comm h]
      deg_eq := fun (v : ℕ × Bool) (u : k × (ℕ × Bool)) (hu : u ∈ swapSrc k m v) _ => by
        obtain ⟨l, b⟩ := v
        change (m : ℤ) - l = (m - u.2.1) + 0
        unfold swapSrc at hu
        split_ifs at hu with h₁ h₂ h₃ <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;> subst hu <;>
          simp_all }
  have hd : ∀ (v : ℕ × Bool) (y : ℕ × Bool → MvPolynomial (Fin n) k), IsVertex m v →
      lsum (swapSrc k m v) (fun u => lsum (dihedralSrc k m u.1) y) =
        lsum (dihedralSrc k m v.1) fun u => lsum (swapSrc k m u) y := by
    rintro ⟨l, b⟩ y hv
    have := hv.le
    rcases Nat.lt_trichotomy (l + 1) m with hl | hl | hl
    · rcases Nat.eq_zero_or_pos l with rfl | hl0
      · obtain rfl : b = true := by
          cases b
          · exact absurd (isVertex_false.mp hv).1 (by omega)
          · rfl
        simp [swapSrc, dihedralSrc, hl]
        abel
      · cases b <;>
          simp [swapSrc, dihedralSrc, hl, show l < m by omega, show 1 ≤ l by omega, show 1 ≤ l + 1
              by omega, pow_succ] <;>
          module
    · subst hl
      have hl0 : 1 ≤ l := by omega
      cases b <;> simp [swapSrc, dihedralSrc, hl0, pow_succ]
    · obtain rfl : l = m := by omega
      obtain rfl : b = true := by
        cases b
        · exact absurd (isVertex_false.mp hv).2 (by omega)
        · rfl
      simp [swapSrc, dihedralSrc, show ¬l = 0 by omega]
  have hinv : ∀ (v : ℕ × Bool) (y : ℕ × Bool → MvPolynomial (Fin n) k), IsVertex m v →
      lsum (swapSrc k m v) (fun u => lsum (swapSrc k m u) y) = y v := by
    rintro ⟨l, b⟩ y hv
    rcases hv with ⟨h₁, h₂⟩ | ⟨h₁ | h₁, h₂⟩ <;> dsimp only at h₁ h₂
    · simp [swapSrc, h₁, h₂, smul_smul, ← mul_pow]
    · simp [swapSrc, h₁, h₂]
    · simp [swapSrc, h₁, h₂, smul_smul, ← mul_pow, show ¬m = 0 by omega]
  refine ⟨Diagram.htpyData (h := fun _ => []) (hsrc p q h) (hsrc q p h.symm)
    ⟨rfl, fun _ u hu => absurd hu (List.not_mem_nil), fun _ u hu _ =>
      absurd hu (List.not_mem_nil)⟩ ?_ ?_ ?_ ?_⟩
  · exact fun v ⟨w, hw⟩ y => hd v y hw.1
  · exact fun v ⟨w, hw⟩ y => hd v y hw.1
  · exact fun v ⟨w, hw⟩ y => (sub_eq_zero.mpr (hinv v y hw.1)).trans (by simp [lsum])
  · exact fun v ⟨w, hw⟩ y => hinv v y hw.1

section Step

variable {k : Type} [Field k] [CharZero k] {n : ℕ} (C : QuantumGroup.CartanDatum (Fin n))
  (i : Fin n)

/-- The union of the ball of an index with its reflection. -/
def vertexUnion (L : ℕ) (s t : degreeEnd k n) (v : ℕ × Bool) : Set (degreeEnd k n) :=
  {w | IsVertex L v ∧ w ∈ bif v.2 then ball s t (v.1 + 1) else ball s t v.1}

/-- The stable part of the ball of an index. -/
def vertexInter (L : ℕ) (s t : degreeEnd k n) (v : ℕ × Bool) : Set (degreeEnd k n) :=
  {w | IsVertex L v ∧
    (bif v.2 then (2 ≤ v.1 ∧ w ∈ ball s t (v.1 - 1)) else (w ∈ ball s t v.1 : Prop))}

omit [CharZero k] in
theorem vertexUnion_true {L l : ℕ} (h : l ≤ L) (s t : degreeEnd k n) :
    vertexUnion L s t (l, true) = ball s t (l + 1) := by
  ext w; simp [vertexUnion, isVertex_true, h]

omit [CharZero k] in
theorem vertexUnion_false {L l : ℕ} (h : 1 ≤ l ∧ l < L) (s t : degreeEnd k n) :
    vertexUnion L s t (l, false) = ball s t l := by
  ext w; simp [vertexUnion, isVertex_false, h]

omit [CharZero k] in
theorem vertexInter_true {L l : ℕ} (h : l ≤ L) (hl : 2 ≤ l) (s t : degreeEnd k n) :
    vertexInter L s t (l, true) = ball s t (l - 1) := by
  ext w; simp [vertexInter, isVertex_true, h, hl]

omit [CharZero k] in
theorem vertexInter_false {L l : ℕ} (h : 1 ≤ l ∧ l < L) (s t : degreeEnd k n) :
    vertexInter L s t (l, false) = ball s t l := by
  ext w; simp [vertexInter, isVertex_false, h]

/-- At each radius from `1` to `L` an element `α ⊗ 1 + τ`, `τ` of degree two in `R^s ⊗ R`, vanishes
on the two longest alternating products beginning with `t`. -/
def HasTwists (L : ℕ) (t : degreeEnd k n) : Prop :=
  ∀ l, 1 ≤ l → l ≤ L → ∃ τ ∈ fixedTensors (simpleEnd k C i),
    τ ∈ Internal.tensorPiece (polyPiece k n) (polyPiece k n) 2 ∧
      X i + evalAt (altProd t (simpleEnd k C i) (l - 1)) τ = 0 ∧
      X i + evalAt (altProd t (simpleEnd k C i) l) τ = 0

variable {C i}

theorem isSplit_dihedral {L : ℕ} {t : degreeEnd k n} (hmove : HasTwists C i L t) (v : ℕ × Bool) :
    IsSplit (simpleEnd k C i) (X i) (vertexSet L t (simpleEnd k C i) v)
      (vertexUnion L (simpleEnd k C i) t v) (vertexInter L (simpleEnd k C i) t v) := by
  have hσ := isReflection_simpleEnd (k := k) C i
  obtain ⟨l, b⟩ := v
  by_cases hv : IsVertex L (l, b)
  · cases b
    · have h := isVertex_false.mp hv
      rw [vertexSet_false h, vertexUnion_false h, vertexInter_false h]
      exact IsSplit.of_stable fun w hw => mul_mem_ball hσ.mul_self h.1 hw
    · have h := isVertex_true.mp hv
      rw [vertexSet_true h, vertexUnion_true h]
      exact
        { subset_union := ball_subset_ball_swap l.lt_succ_self
          union_cover := fun w hw => mem_or_mul_mem_ball hσ.mul_self hw
          union_stable := fun w hw => mul_mem_ball hσ.mul_self (Nat.le_add_left 1 l) hw
          inter_subset := fun w hw => by
            obtain ⟨-, h2, hw⟩ := hw
            exact ball_subset_ball_swap (show l - 1 < l by omega) hw
          inter_stable := fun w hw => by
            obtain ⟨hv, h2, hw⟩ := hw
            exact ⟨hv, h2, mul_mem_ball hσ.mul_self (show 1 ≤ l - 1 by omega) hw⟩
          exists_twist := by
            rcases Nat.eq_zero_or_pos l with rfl | hl
            · refine ⟨-(1 ⊗ₜ[k] X i), neg_mem (tmul_mem_fixedTensors (map_one _) _), neg_mem ?_,
                fun w hw _ => ?_⟩
              · exact Submodule.subset_span
                  ⟨0, 1, X i, one_mem_polyPiece k n, X_mem_polyPiece k n i, rfl⟩
              · rw [ball_zero] at hw
                subst hw
                simp
            · obtain ⟨τ, hτ, hτ₂, h₁, h₂⟩ := hmove l hl h
              refine ⟨τ, hτ, hτ₂, fun w hw hw' => ?_⟩
              rcases eq_of_mem_ball_of_notMem hl hw (p := simpleEnd k C i) (q := t)
                (fun h2 hmem => hw' ⟨hv, h2, hmem⟩) with rfl | rfl
              · exact h₁
              · exact h₂ }
  · have e₁ : vertexSet L t (simpleEnd k C i) (l, b) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun w hw => hv hw.1
    have e₂ : vertexUnion L (simpleEnd k C i) t (l, b) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun w hw => hv hw.1
    have e₃ : vertexInter L (simpleEnd k C i) t (l, b) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun w hw => hv hw.1
    rw [e₁, e₂, e₃]
    exact IsSplit.of_stable fun w hw => absurd hw (Set.notMem_empty w)

/-- The splittings of the balls for the left multiplication by a simple reflection. -/
def dihedralStep {L : ℕ} {t : degreeEnd k n} (hmove : HasTwists C i L t) :
    StepData C i (dihedralDiagram L t (simpleEnd k C i)) where
  union := vertexUnion L (simpleEnd k C i) t
  inter := vertexInter L (simpleEnd k C i) t
  isSplit := isSplit_dihedral hmove
  inter_mono := fun (v : ℕ × Bool) (u : k × (ℕ × Bool)) (hu : u ∈ dihedralSrc k L v.1) => by
    obtain ⟨hv, hl⟩ := isVertex_of_mem_dihedralSrc hu
    obtain ⟨l, b⟩ := v
    obtain ⟨c, l', b'⟩ := u
    simp only at hl
    subst hl
    intro w hw
    refine ⟨hv, ?_⟩
    have h₁ := hw.2
    have hmem : w ∈ ball (simpleEnd k C i) t l ∧ 1 ≤ l := by
      cases b <;> simp only [cond_true, cond_false] at h₁
      · exact ⟨h₁, (isVertex_false.mp hw.1).1⟩
      · exact ⟨ball_subset_ball (Nat.sub_le l 1) h₁.2, by omega⟩
    cases b' <;> simp only [cond_true, cond_false]
    · exact ball_subset_ball l.le_succ hmem.1
    · exact ⟨by omega, by simpa using hmem.1⟩

/-- The contraction of the stable parts. -/
def contractSrc (k : Type) [CommRing k] (L : ℕ) (v : ℕ × Bool) : List (k × (ℕ × Bool)) :=
  if v.2 = true ∧ 2 ≤ v.1 ∧ v.1 ≤ L then [(1, (v.1 - 1, false))] else []

/-- The comparison from the unions and balls to the balls of radius one larger. -/
def raiseSrc (k : Type) [CommRing k] (L : ℕ) : ℕ × Bool → List (k × ((ℕ × Bool) ⊕ (ℕ × Bool)))
  | (l, true) =>
    if l = L + 1 then [(1, Sum.inl (L, true))]
    else if l = 0 then [(1, Sum.inr (0, true))]
    else if l < L then [(1, Sum.inl (l - 1, true)), (1, Sum.inr (l, false))]
    else [(1, Sum.inl (l - 1, true))]
  | (l, false) => if 1 ≤ l ∧ l ≤ L then [(1, Sum.inr (l, true))] else []

/-- The comparison in the other direction. -/
def lowerSrc (k : Type) [CommRing k] (L : ℕ) : (ℕ × Bool) ⊕ (ℕ × Bool) → List (k × (ℕ × Bool))
  | Sum.inl (l, b) =>
    if l = L ∧ b = true then [(1, (L + 1, true))]
    else if l + 1 = L then [(1, (L, true))] else []
  | Sum.inr (l, true) => if 1 ≤ l then [(1, (l, false))] else [(1, (0, true))]
  | Sum.inr (l, false) => if 1 ≤ l ∧ l < L then [(1, (l, true))] else []

/-- The homotopy of the comparison. -/
def homotopySrc (k : Type) [CommRing k] (L : ℕ) :
    (ℕ × Bool) ⊕ (ℕ × Bool) → List (k × ((ℕ × Bool) ⊕ (ℕ × Bool)))
  | Sum.inl (l, b) => if b = false ∧ 1 ≤ l ∧ l < L then [(1, Sum.inl (l - 1, true))] else []
  | Sum.inr _ => []

end Step

section Identities

variable {k : Type} [CommRing k] {M : Type*} [AddCommGroup M] [Module k M] (L : ℕ)

theorem lsum_zero {V : Type*} (l : List (k × V)) : lsum l (fun _ => (0 : M)) = 0 := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih]

/-- The sources of the differential of the complex of unions and balls. -/
def upperSrc (k : Type) [CommRing k] (L : ℕ) :
    (ℕ × Bool) ⊕ (ℕ × Bool) → List (k × ((ℕ × Bool) ⊕ (ℕ × Bool))) :=
  Sum.elim (fun v => (dihedralSrc k L v.1).map fun p => (1 * p.1, Sum.inl p.2))
    fun v => (1, Sum.inl v) :: (dihedralSrc k L v.1).map fun p => (-1 * p.1, Sum.inr p.2)

theorem raiseSrc_comm (v : ℕ × Bool) (hv : IsVertex (L + 1) v)
    (y : (ℕ × Bool) ⊕ (ℕ × Bool) → M) :
    lsum (raiseSrc k L v) (fun u => lsum (upperSrc k L u) y) =
      lsum (dihedralSrc k (L + 1) v.1) fun u => lsum (raiseSrc k L u) y := by
  obtain ⟨l, b⟩ := v
  have hle := hv.le
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · obtain rfl : b = true := by
      cases b
      · exact absurd (isVertex_false.mp hv).1 (by omega)
      · rfl
    rcases Nat.lt_trichotomy 1 L with hL | rfl | hL
    · simp [raiseSrc, upperSrc, dihedralSrc, hL, show 0 < L by omega,
        show 1 ≤ L by omega, show ¬L = 0 by omega]
      abel
    · simp [raiseSrc, upperSrc, dihedralSrc]
    · obtain rfl : L = 0 := by omega
      simp [raiseSrc, upperSrc, dihedralSrc]
  · obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
    rcases Nat.lt_trichotomy (j + 1) L with h₁ | h₁ | h₁
    · rcases Nat.lt_or_ge (j + 2) L with h₂ | h₂
      · cases b <;>
          simp [raiseSrc, upperSrc, dihedralSrc, show j + 1 + 1 < L + 1 by omega, h₂, h₁,
            show j + 1 + 1 ≤ L by omega, show j + 1 ≤ L by omega,
            show ¬j + 1 = L by omega, show ¬j = L by omega] <;>
          abel
      · obtain rfl : L = j + 2 := by omega
        cases b <;> simp [raiseSrc, upperSrc, dihedralSrc]
    · subst h₁
      cases b <;> simp [raiseSrc, upperSrc, dihedralSrc]
    · obtain rfl : j = L := by omega
      cases b
      · exact absurd (isVertex_false.mp hv).2 (by omega)
      · simp [raiseSrc, upperSrc, dihedralSrc]

theorem lowerSrc_comm_inl (v : ℕ × Bool) (hv : IsVertex L v) (y : ℕ × Bool → M) :
    lsum (lowerSrc k L (Sum.inl v)) (fun u => lsum (dihedralSrc k (L + 1) u.1) y) =
      lsum (upperSrc k L (Sum.inl v)) fun u => lsum (lowerSrc k L u) y := by
  obtain ⟨l, b⟩ := v
  have hle := hv.le
  rcases Nat.lt_trichotomy (l + 1) L with h₁ | h₁ | h₁
  · rcases Nat.lt_or_ge (l + 2) L with h₂ | h₂
    · simp [lowerSrc, upperSrc, dihedralSrc, h₁, show ¬l = L by omega,
        show ¬l + 1 = L by omega, show ¬l + 1 + 1 = L by omega]
    · obtain rfl : L = l + 2 := by omega
      simp [lowerSrc, upperSrc, dihedralSrc]
  · subst h₁
    simp [lowerSrc, upperSrc, dihedralSrc]
  · obtain rfl : l = L := by omega
    cases b
    · exact absurd (isVertex_false.mp hv).2 (by omega)
    · simp [lowerSrc, upperSrc, dihedralSrc]

theorem lowerSrc_comm_inr (v : ℕ × Bool) (hv : IsVertex L v) (y : ℕ × Bool → M) :
    lsum (lowerSrc k L (Sum.inr v)) (fun u => lsum (dihedralSrc k (L + 1) u.1) y) =
      lsum (upperSrc k L (Sum.inr v)) fun u => lsum (lowerSrc k L u) y := by
  obtain ⟨l, b⟩ := v
  have hle := hv.le
  rcases Nat.lt_trichotomy (l + 1) L with h₁ | h₁ | h₁
  · rcases Nat.eq_zero_or_pos l with rfl | hl0
    · obtain rfl : b = true := by
        cases b
        · exact absurd (isVertex_false.mp hv).1 (by omega)
        · rfl
      simp [lowerSrc, upperSrc, dihedralSrc, h₁, show ¬0 = L by omega,
        show ¬1 = L by omega, show 0 < L by omega]
      abel
    · cases b <;>
        simp [lowerSrc, upperSrc, dihedralSrc, h₁, show ¬l = L by omega,
          show ¬l + 1 = L by omega, show 1 ≤ l by omega, show l < L by omega] <;>
        abel
  · subst h₁
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · cases b
      · exact absurd (isVertex_false.mp hv).1 (by omega)
      · simp [lowerSrc, upperSrc, dihedralSrc]
    · cases b <;>
        simp [lowerSrc, upperSrc, dihedralSrc, show 1 ≤ l by omega]
  · obtain rfl : l = L := by omega
    cases b
    · exact absurd (isVertex_false.mp hv).2 (by omega)
    · rcases Nat.eq_zero_or_pos l with rfl | hl0
      · simp [lowerSrc, upperSrc, dihedralSrc]
      · simp [lowerSrc, upperSrc, dihedralSrc, show 1 ≤ l by omega]

theorem lowerSrc_raiseSrc_inl (v : ℕ × Bool) (hv : IsVertex L v)
    (y : (ℕ × Bool) ⊕ (ℕ × Bool) → M) :
    lsum (lowerSrc k L (Sum.inl v)) (fun u => lsum (raiseSrc k L u) y) - y (Sum.inl v) =
      lsum (upperSrc k L (Sum.inl v)) (fun u => lsum (homotopySrc k L u) y) +
        lsum (homotopySrc k L (Sum.inl v)) fun u => lsum (upperSrc k L u) y := by
  obtain ⟨l, b⟩ := v
  have hle := hv.le
  rcases Nat.lt_trichotomy (l + 1) L with h₁ | h₁ | h₁
  · cases b
    · have h := isVertex_false.mp hv
      obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
      simp [lowerSrc, raiseSrc, upperSrc, homotopySrc, dihedralSrc, h₁, h.2,
        show ¬j + 1 = L by omega, show ¬j + 1 + 1 = L by omega]
    · simp [lowerSrc, raiseSrc, upperSrc, homotopySrc, dihedralSrc, h₁,
        show ¬l = L by omega, show ¬l + 1 = L by omega]
  · subst h₁
    cases b
    · obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by have := isVertex_false.mp hv; omega⟩
      simp [lowerSrc, raiseSrc, upperSrc, homotopySrc, dihedralSrc, sub_eq_add_neg]
    · simp [lowerSrc, raiseSrc, upperSrc, homotopySrc, dihedralSrc]
  · obtain rfl : l = L := by omega
    cases b
    · exact absurd (isVertex_false.mp hv).2 (by omega)
    · simp [lowerSrc, raiseSrc, upperSrc, homotopySrc, dihedralSrc]

theorem lowerSrc_raiseSrc_inr (v : ℕ × Bool) (hv : IsVertex L v)
    (y : (ℕ × Bool) ⊕ (ℕ × Bool) → M) :
    lsum (lowerSrc k L (Sum.inr v)) (fun u => lsum (raiseSrc k L u) y) - y (Sum.inr v) =
      lsum (upperSrc k L (Sum.inr v)) (fun u => lsum (homotopySrc k L u) y) +
        lsum (homotopySrc k L (Sum.inr v)) fun u => lsum (upperSrc k L u) y := by
  obtain ⟨l, b⟩ := v
  have hle := hv.le
  have hl : lsum (upperSrc k L (Sum.inr (l, b))) (fun u => lsum (homotopySrc k L u) y) =
      lsum (homotopySrc k L (Sum.inl (l, b))) y := by
    simp only [upperSrc, Sum.elim_inr, lsum_cons, lsum_map]
    simp [homotopySrc, lsum_zero]
  rw [hl]
  cases b
  · have h := isVertex_false.mp hv
    simp [lowerSrc, raiseSrc, homotopySrc, h.1, h.2, show ¬l = L + 1 by omega,
      show ¬l = 0 by omega]
  · rcases Nat.eq_zero_or_pos l with rfl | hl0
    · simp [lowerSrc, raiseSrc, homotopySrc]
    · simp [lowerSrc, raiseSrc, homotopySrc, hle, show 1 ≤ l by omega]

theorem raiseSrc_lowerSrc (v : ℕ × Bool) (hv : IsVertex (L + 1) v) (y : ℕ × Bool → M) :
    lsum (raiseSrc k L v) (fun u => lsum (lowerSrc k L u) y) = y v := by
  obtain ⟨l, b⟩ := v
  have hle := hv.le
  cases b
  · have h := isVertex_false.mp hv
    simp [raiseSrc, lowerSrc, h.1, show l ≤ L by omega]
  · rcases Nat.eq_zero_or_pos l with rfl | hl0
    · simp [raiseSrc, lowerSrc]
    · obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
      rcases Nat.lt_trichotomy (j + 1) L with h₁ | h₁ | h₁
      · simp [raiseSrc, lowerSrc, h₁, show ¬j = L by omega, show ¬j + 1 = L by omega]
      · subst h₁
        simp [raiseSrc, lowerSrc]
      · obtain rfl : j = L := by omega
        simp [raiseSrc, lowerSrc]

end Identities

section Step

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {C : QuantumGroup.CartanDatum (Fin n)}
  {i : Fin n}

/-- Tensoring the complex of balls with `F_s` gives the complex of balls of radius one larger. -/
theorem htpyEquiv_cartanPositive_tensor_dihedral {L : ℕ} {t : degreeEnd k n}
    (hmove : HasTwists C i L t) :
    BimoduleComplex.HtpyEquiv
      ((cartanPositive k (C.rootRealization k) i).tensor
          (dihedralDiagram L t (simpleEnd k C i)).complex)
      (dihedralDiagram (L + 1) (simpleEnd k C i) t).complex := by
  let S := dihedralStep hmove
  have hcontract : Shape.IsSource S.lower.toShape S.lower.toShape (-1) (contractSrc k L) :=
    { shift_eq := rfl
      subset := fun (v : ℕ × Bool) (u : k × (ℕ × Bool)) (hu : u ∈ contractSrc k L v) => by
        obtain ⟨l, b⟩ := v
        unfold contractSrc at hu
        split_ifs at hu with h
        · obtain ⟨rfl, h2, hL⟩ := h
          obtain rfl := List.mem_singleton.mp hu
          change vertexInter L _ t (l, true) ⊆ vertexInter L _ t (l - 1, false)
          rw [vertexInter_true hL h2, vertexInter_false (show 1 ≤ l - 1 ∧ l - 1 < L by omega)]
        · simp at hu
      deg_eq := fun (v : ℕ × Bool) (u : k × (ℕ × Bool)) (hu : u ∈ contractSrc k L v) _ => by
        obtain ⟨l, b⟩ := v
        unfold contractSrc at hu
        split_ifs at hu with h
        · obtain ⟨rfl, h2, hL⟩ := h
          obtain rfl := List.mem_singleton.mp hu
          change (L : ℤ) - (l : ℕ) = ((L : ℤ) - ((l - 1 : ℕ) : ℕ)) + -1
          omega
        · simp at hu }
  refine (S.htpyEquiv_tensor hcontract ?_).trans ⟨Diagram.htpyData (f := raiseSrc k L)
    (g := lowerSrc k L) (h := homotopySrc k L) ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ⟨rfl, ?_, ?_⟩
    ?_ ?_ ?_ ?_⟩
  · rintro (v : ℕ × Bool) ⟨w, hw⟩ (y : ℕ × Bool → MvPolynomial (Fin n) k)
    change lsum (dihedralSrc k L v.1) (fun u => lsum (contractSrc k L u) y) +
      lsum (contractSrc k L v) (fun u => lsum (dihedralSrc k L u.1) y) = y v
    obtain ⟨l, b⟩ := v
    have hv := hw.1
    have h₁ := hw.2
    cases b
    · have h := isVertex_false.mp hv
      rcases Nat.lt_or_ge (l + 1) L with hl | hl
      · simp [contractSrc, dihedralSrc, hl, show 2 ≤ l + 1 by omega, show l + 1 ≤ L by omega]
      · obtain rfl : L = l + 1 := by omega
        simp [contractSrc, dihedralSrc, h.1]
    · have h := isVertex_true.mp hv
      simp only [cond_true] at h₁
      obtain ⟨j, rfl⟩ : ∃ j, l = j + 2 := ⟨l - 2, by omega⟩
      rcases Nat.lt_trichotomy (j + 3) L with hl | hl | hl
      · simp [contractSrc, dihedralSrc, hl, h, show j + 3 ≤ L by omega,
          show j + 2 < L by omega, show j + 1 + 1 = j + 2 by rfl]
      · subst hl
        simp [contractSrc, dihedralSrc]
      · obtain rfl : L = j + 2 := by omega
        simp [contractSrc, dihedralSrc]
  · show ((L + 1 : ℕ) : ℤ) = (L : ℤ) + 1
    omega
  · rintro (v : ℕ × Bool) (u : k × ((ℕ × Bool) ⊕ (ℕ × Bool))) (hu : u ∈ raiseSrc k L v) w hw
    obtain ⟨l, b⟩ := v
    obtain ⟨hv, hw⟩ := hw
    have hl := hv.le
    cases b <;> simp only [raiseSrc, cond_true, cond_false] at hu hw <;> split_ifs at hu <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    · subst hu
      change w ∈ vertexSet L t (simpleEnd k C i) (l, true)
      rw [vertexSet_true (show l ≤ L by omega)]
      exact hw
    · subst hu
      change w ∈ vertexUnion L (simpleEnd k C i) t (L, true)
      rw [vertexUnion_true le_rfl]
      simp_all
    · subst hu
      change w ∈ vertexSet L t (simpleEnd k C i) (0, true)
      rw [vertexSet_true (Nat.zero_le L)]
      simp_all [ball_zero]
    · rcases hu with rfl | rfl
      · change w ∈ vertexUnion L (simpleEnd k C i) t (l - 1, true)
        rw [vertexUnion_true (show l - 1 ≤ L by omega),
          Nat.sub_add_cancel (show 1 ≤ l by omega)]
        exact hw
      · change w ∈ vertexSet L t (simpleEnd k C i) (l, false)
        rw [vertexSet_false (show 1 ≤ l ∧ l < L by omega)]
        exact hw
    · subst hu
      change w ∈ vertexUnion L (simpleEnd k C i) t (l - 1, true)
      rw [vertexUnion_true (show l - 1 ≤ L by omega), Nat.sub_add_cancel (show 1 ≤ l by omega)]
      exact hw
  · rintro (v : ℕ × Bool) (u : k × ((ℕ × Bool) ⊕ (ℕ × Bool))) (hu : u ∈ raiseSrc k L v) hne
    obtain ⟨l, b⟩ := v
    obtain ⟨w, hv, -⟩ := hne
    have hl := hv.le
    cases b <;> simp only [raiseSrc] at hu <;> split_ifs at hu <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;>
      (try rcases hu with rfl | rfl) <;>
      simp only [dihedralDiagram, dihedralStep, StepData.upper, Sum.elim_inl, Sum.elim_inr, S] <;>
      omega
  · show (L : ℤ) + 1 = ((L + 1 : ℕ) : ℤ)
    omega
  · rintro (v : (ℕ × Bool) ⊕ (ℕ × Bool)) (u : k × (ℕ × Bool)) (hu : u ∈ lowerSrc k L v)
    change _ ⊆ vertexSet (L + 1) (simpleEnd k C i) t u.2
    rcases v with ⟨l, b⟩ | ⟨l, b⟩
    · change vertexUnion L (simpleEnd k C i) t (l, b) ⊆ _
      intro w hw
      obtain ⟨hv, hw⟩ := hw
      simp only [lowerSrc] at hu
      split_ifs at hu with h₁ h₂ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;>
        subst hu
      · obtain ⟨rfl, rfl⟩ := h₁
        exact (vertexSet_true le_rfl (simpleEnd k C i) t).symm ▸ hw
      · subst h₂
        rw [vertexSet_true (show l + 1 ≤ l + 1 + 1 by omega)]
        cases b
        · exact ball_subset_ball l.le_succ hw
        · exact hw
    · change vertexSet L t (simpleEnd k C i) (l, b) ⊆ _
      intro w hw
      obtain ⟨hv, hw⟩ := hw
      cases b <;> simp only [lowerSrc] at hu <;> split_ifs at hu with h₁ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;> subst hu
      · rw [vertexSet_true (show l ≤ L + 1 by omega)]
        exact hw
      · have := isVertex_true.mp hv
        rw [vertexSet_false (show 1 ≤ l ∧ l < L + 1 by omega)]
        exact hw
      · obtain rfl : l = 0 := by omega
        rw [vertexSet_true (Nat.zero_le _), ball_zero]
        simpa [ball_zero] using hw
  · rintro (v : (ℕ × Bool) ⊕ (ℕ × Bool)) (u : k × (ℕ × Bool)) (hu : u ∈ lowerSrc k L v) -
    rcases v with ⟨l, b⟩ | ⟨l, b⟩ <;> cases b <;> simp only [lowerSrc] at hu <;>
      split_ifs at hu <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;> subst hu <;>
      simp only [dihedralDiagram, dihedralStep, StepData.upper, Sum.elim_inl, Sum.elim_inr, S] <;>
      omega
  · rintro (v : (ℕ × Bool) ⊕ (ℕ × Bool)) (u : k × ((ℕ × Bool) ⊕ (ℕ × Bool)))
      (hu : u ∈ homotopySrc k L v)
    rcases v with ⟨l, b⟩ | v
    · simp only [homotopySrc] at hu
      split_ifs at hu with h
      · obtain rfl := List.mem_singleton.mp hu
        obtain ⟨rfl, h1, hL⟩ := h
        change vertexUnion L _ t (l, false) ⊆ vertexUnion L _ t (l - 1, true)
        rw [vertexUnion_false ⟨h1, hL⟩, vertexUnion_true (show l - 1 ≤ L by omega),
          Nat.sub_add_cancel h1]
      · simp at hu
    · simp [homotopySrc] at hu
  · rintro (v : (ℕ × Bool) ⊕ (ℕ × Bool)) (u : k × ((ℕ × Bool) ⊕ (ℕ × Bool)))
      (hu : u ∈ homotopySrc k L v) -
    rcases v with ⟨l, b⟩ | v
    · simp only [homotopySrc] at hu
      split_ifs at hu with h
      · obtain rfl := List.mem_singleton.mp hu
        obtain ⟨rfl, h1, hL⟩ := h
        simp only [dihedralDiagram, dihedralStep, StepData.upper, Sum.elim_inl, S]
        omega
      · simp at hu
    · simp [homotopySrc] at hu
  · rintro (v : ℕ × Bool) ⟨w, hv, -⟩ (y : (ℕ × Bool) ⊕ (ℕ × Bool) → MvPolynomial (Fin n) k)
    change lsum (raiseSrc k L v) (fun u => lsum (S.upper.src u) y) =
      lsum (dihedralSrc k (L + 1) v.1) fun u => lsum (raiseSrc k L u) y
    exact raiseSrc_comm L v hv y
  · rintro (v : (ℕ × Bool) ⊕ (ℕ × Bool)) ⟨w, hw⟩ (y : ℕ × Bool → MvPolynomial (Fin n) k)
    change lsum (lowerSrc k L v) (fun u => lsum (dihedralSrc k (L + 1) u.1) y) =
      lsum (S.upper.src v) fun u => lsum (lowerSrc k L u) y
    rcases v with v | v
    · exact lowerSrc_comm_inl L v hw.1 y
    · exact lowerSrc_comm_inr L v hw.1 y
  · rintro (v : (ℕ × Bool) ⊕ (ℕ × Bool)) ⟨w, hw⟩
      (y : (ℕ × Bool) ⊕ (ℕ × Bool) → MvPolynomial (Fin n) k)
    rcases v with v | v
    · exact lowerSrc_raiseSrc_inl L v hw.1 y
    · exact lowerSrc_raiseSrc_inr L v hw.1 y
  · rintro (v : ℕ × Bool) ⟨w, hv, -⟩ (y : ℕ × Bool → MvPolynomial (Fin n) k)
    exact raiseSrc_lowerSrc L v hv y

end Step

end Soergel.GraphBimodule
