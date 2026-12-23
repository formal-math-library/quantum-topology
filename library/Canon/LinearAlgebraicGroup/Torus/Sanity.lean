/-
Tests for maximal tori of complex linear algebraic groups.
-/
import Canon.LinearAlgebraicGroup.Torus
import Canon.Lemmas.LinearAlgebraicGroup.Diagonal
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Tests for maximal tori

* Properties: a maximal torus of `G` lies in `G`, is commutative, simultaneously diagonalisable
  and the common zero set of regular functions; two maximal tori of `G` with one inside the other
  coincide; a subgroup is a maximal torus of itself exactly when it is a torus.
* The standard example: the invertible diagonal matrices form a maximal torus of `GL n ℂ`; for
  `n` with one element the whole group is a maximal torus of itself.
* Conjugates of maximal tori are maximal tori, so a maximal torus need not be diagonal; the
  maximal tori of `GL n ℂ` are exactly the conjugates of the diagonal torus, and every torus
  lies in one of them; the diagonal matrices of determinant one form a maximal torus of the
  special linear group in `GL₂(ℂ)`, which is not a maximal torus of `GL₂(ℂ)`.
* The rotation torus: the matrices with rows `(a, b)` and `(-b, a)`, `a ^ 2 + b ^ 2 = 1`, are
  the elements of another maximal torus of the special linear group in `GL₂(ℂ)`.
* Things that fail: the trivial subgroup is not a maximal torus of `GL₁(ℂ)`, nor of `GL n ℂ` for
  nonempty `n`; the group of upper triangular matrices with ones on the diagonal in `GL₂(ℂ)` is
  not a torus, and its only torus is trivial; the group `{1, -1}` in `GL₁(ℂ)` is closed and
  diagonal but not connected, so its maximal torus is trivial; the circle group in `GL₁(ℂ)` is
  connected and diagonal but not Zariski closed, so its maximal torus is trivial.
* A complete list in rank one: the maximal torus of `GL₁(ℂ)` is the whole group, and that of
  every proper subgroup is trivial.
-/

namespace LinearAlgebraicGroup.TorusSanity

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Properties -/

/-- A maximal torus of `G` is contained in `G`. -/
theorem isMaximalTorus_le {G T : Subgroup (GL n ℂ)} (h : IsMaximalTorus G T) : T ≤ G :=
  h.2.1

/-- Any two elements of a maximal torus commute. -/
theorem isMaximalTorus_mul_comm {G T : Subgroup (GL n ℂ)} (h : IsMaximalTorus G T)
    (s t : GL n ℂ) (hs : s ∈ T) (ht : t ∈ T) : s * t = t * s := by
  obtain ⟨P, hP⟩ := h.1.2.2
  exact mul_comm_of_isDiag_conj P s t (hP s hs) (hP t ht)

/-- The elements of a maximal torus are diagonalised by one and the same matrix. -/
theorem isMaximalTorus_exists_isDiag_conj {G T : Subgroup (GL n ℂ)} (h : IsMaximalTorus G T) :
    ∃ P : GL n ℂ, ∀ t ∈ T, ((P * t * P⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag :=
  h.1.2.2

/-- A maximal torus is Zariski closed: it is the common zero set of a set of regular functions
on `GL n ℂ`. -/
theorem isMaximalTorus_eq_zeroLocus {G T : Subgroup (GL n ℂ)} (h : IsMaximalTorus G T) :
    ∃ S : Set (regularFunctions n ℂ),
      (T : Set (GL n ℂ)) = AlgebraicSet.zeroLocus (regularFunctions n ℂ) S :=
  (AlgebraicSet.isClosed_iff (regularFunctions n ℂ) _).1 h.1.1

/-- Two maximal tori of the same group, one contained in the other, are equal. -/
theorem isMaximalTorus_eq_of_le {G T T' : Subgroup (GL n ℂ)} (h : IsMaximalTorus G T)
    (h' : IsMaximalTorus G T') (hle : T ≤ T') : T' = T :=
  h.2.2 T' h'.1 h'.2.1 hle

/-- A subgroup is a maximal torus of itself exactly when it is a torus. -/
theorem isMaximalTorus_self_iff (T : Subgroup (GL n ℂ)) : IsMaximalTorus T T ↔ IsTorus T :=
  ⟨fun h => h.1, fun h => ⟨h, le_rfl, fun _ _ h1 h2 => le_antisymm h1 h2⟩⟩

/-- A maximal torus of `G` that lies in a smaller subgroup `H` of `G` is a maximal torus of
`H`. -/
theorem isMaximalTorus_of_le {G H T : Subgroup (GL n ℂ)} (h : IsMaximalTorus G T) (hHG : H ≤ G)
    (hTH : T ≤ H) : IsMaximalTorus H T :=
  ⟨h.1, hTH, fun T' hT' h1 h2 => h.2.2 T' hT' (h1.trans hHG) h2⟩

/-! ### The diagonal matrices -/

/-- The subgroup of `GL n ℂ` of the invertible diagonal matrices. -/
def diagonalSubgroup (n : Type*) [Fintype n] [DecidableEq n] : Subgroup (GL n ℂ) where
  carrier := {g | (g : Matrix n n ℂ).IsDiag}
  mul_mem' := fun ha hb => isDiag_mul_of_isDiag ha hb
  one_mem' := isDiag_one
  inv_mem' := fun ha => isDiag_inv_of_isDiag ha

/-- The trivial subgroup is a torus. -/
theorem isTorus_bot : IsTorus (⊥ : Subgroup (GL n ℂ)) :=
  closed_connected_diagonalisable_bot

/-- The invertible diagonal matrices form a torus. -/
theorem isTorus_diagonalSubgroup : IsTorus (diagonalSubgroup n) :=
  ⟨isClosed_zariskiTopology_setOf_isDiag, isConnected_zariskiTopology_setOf_isDiag, 1,
    fun t ht => by
    have h : (t : Matrix n n ℂ).IsDiag := ht
    simpa using h⟩

/-- A torus that contains an invertible diagonal matrix with pairwise distinct diagonal entries
consists of diagonal matrices: its elements commute with that matrix. -/
theorem le_diagonalSubgroup_of_mem {T : Subgroup (GL n ℂ)} (hT : IsTorus T) (d : n → ℂˣ)
    (hd : Function.Injective fun i => (d i : ℂ)) (hmem : diagonalUnit d ∈ T) :
    T ≤ diagonalSubgroup n := by
  obtain ⟨P, hP⟩ := hT.2.2
  intro t ht
  have hc := mul_comm_of_isDiag_conj P t (diagonalUnit d) (hP t ht) (hP _ hmem)
  exact isDiag_of_mul_diagonal_eq (fun i => (d i : ℂ)) hd _ (congrArg Units.val hc)

/-- A torus that contains all invertible diagonal matrices consists of diagonal matrices. -/
theorem le_diagonalSubgroup_of_isTorus {T : Subgroup (GL n ℂ)} (hT : IsTorus T)
    (h : diagonalSubgroup n ≤ T) : T ≤ diagonalSubgroup n := by
  obtain ⟨d, hd⟩ := exists_injective_units n
  exact le_diagonalSubgroup_of_mem hT d hd (h (isDiag_diagonal _))

/-- The standard example: the invertible diagonal matrices form a maximal torus of the group
`GL n ℂ` of all invertible matrices. -/
theorem isMaximalTorus_top_diagonalSubgroup (G : Subgroup (GL n ℂ)) (hG : G = ⊤) :
    IsMaximalTorus G (diagonalSubgroup n) := by
  subst hG
  exact ⟨isTorus_diagonalSubgroup, le_top, fun T' hT' _ hle =>
    le_antisymm (le_diagonalSubgroup_of_isTorus hT' hle) hle⟩

/-- The trivial subgroup is not a maximal torus of `GL n ℂ` when `n` is not empty: the diagonal
matrices form a larger torus. -/
theorem not_isMaximalTorus_top_bot [Nonempty n] (G T : Subgroup (GL n ℂ)) (hG : G = ⊤)
    (hT : T = ⊥) : ¬ IsMaximalTorus G T := by
  subst hG hT
  intro h
  have h1 : diagonalSubgroup n = ⊥ := h.2.2 _ isTorus_diagonalSubgroup le_top bot_le
  have h2 : (-1 : GL n ℂ) ∈ diagonalSubgroup n := by
    change ((-1 : GL n ℂ) : Matrix n n ℂ).IsDiag
    rw [Units.val_neg, Units.val_one]
    intro i j hij
    simp [hij]
  rw [h1, Subgroup.mem_bot] at h2
  exact neg_one_ne_one_generalLinear h2

/-! ### Conjugation -/

/-- An element lies in the conjugate `Q T Q⁻¹` of a subgroup exactly when its conjugate by `Q⁻¹`
lies in `T`. -/
theorem mem_map_conj (Q : GL n ℂ) (T : Subgroup (GL n ℂ)) (x : GL n ℂ) :
    x ∈ T.map (MulAut.conj Q).toMonoidHom ↔ Q⁻¹ * x * Q ∈ T := by
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

/-- A conjugate of a torus is a torus. -/
theorem isTorus_map_conj (Q : GL n ℂ) {T : Subgroup (GL n ℂ)} (hT : IsTorus T) :
    IsTorus (T.map (MulAut.conj Q).toMonoidHom) := by
  obtain ⟨hcl, hconn, P, hP⟩ := hT
  refine ⟨?_, ?_, P * Q⁻¹, ?_⟩
  · have h := isClosed_zariski_preimage_conj Q⁻¹ hcl
    convert h using 1
    ext x
    simp only [SetLike.mem_coe, mem_map_conj, Set.mem_preimage, inv_inv]
  · have h := isConnected_zariski_image_conj Q hconn
    convert h using 1
    ext x
    simp [MulAut.conj_apply]
  · intro x hx
    have h := hP _ ((mem_map_conj Q T x).1 hx)
    have e : P * Q⁻¹ * x * (P * Q⁻¹)⁻¹ = P * (Q⁻¹ * x * Q) * P⁻¹ := by group
    rw [e]
    exact h

/-- Conjugation carries maximal tori to maximal tori: if `T` is a maximal torus of `G`, then
`Q T Q⁻¹` is a maximal torus of `Q G Q⁻¹`. -/
theorem isMaximalTorus_map_conj (Q : GL n ℂ) {G T : Subgroup (GL n ℂ)}
    (h : IsMaximalTorus G T) :
    IsMaximalTorus (G.map (MulAut.conj Q).toMonoidHom) (T.map (MulAut.conj Q).toMonoidHom) := by
  refine ⟨isTorus_map_conj Q h.1, Subgroup.map_mono h.2.1, fun T' hT' h1 h2 => ?_⟩
  have h3 : T'.map (MulAut.conj Q⁻¹).toMonoidHom = T := by
    refine h.2.2 _ (isTorus_map_conj Q⁻¹ hT') (fun x hx => ?_) (fun t ht => ?_)
    · have hx' := (mem_map_conj Q⁻¹ T' x).1 hx
      have hx2 := (mem_map_conj Q G _).1 (h1 hx')
      simpa [mul_assoc] using hx2
    · refine (mem_map_conj Q⁻¹ T' t).2 (h2 ((mem_map_conj Q T _).2 ?_))
      simpa [mul_assoc] using ht
  ext x
  rw [mem_map_conj, ← h3, mem_map_conj]
  simp [mul_assoc]

/-- All maximal tori of `GL n ℂ`: they are exactly the conjugates of the torus of the invertible
diagonal matrices. In particular any two of them are conjugate. -/
theorem isMaximalTorus_top_iff (G T : Subgroup (GL n ℂ)) (hG : G = ⊤) :
    IsMaximalTorus G T ↔
      ∃ Q : GL n ℂ, T = (diagonalSubgroup n).map (MulAut.conj Q).toMonoidHom := by
  subst hG
  constructor
  · intro h
    obtain ⟨P, hP⟩ := h.1.2.2
    have hle : T ≤ (diagonalSubgroup n).map (MulAut.conj P⁻¹).toMonoidHom := by
      intro t ht
      refine (mem_map_conj P⁻¹ (diagonalSubgroup n) t).2 ?_
      rw [inv_inv]
      exact hP t ht
    exact ⟨P⁻¹, (h.2.2 _ (isTorus_map_conj P⁻¹ isTorus_diagonalSubgroup) le_top hle).symm⟩
  · rintro ⟨Q, rfl⟩
    have h := isMaximalTorus_map_conj Q (isMaximalTorus_top_diagonalSubgroup (n := n) ⊤ rfl)
    rwa [Subgroup.map_top_of_surjective _ (MulAut.conj Q).surjective] at h

/-- Every torus of `GL n ℂ` lies in a maximal torus of `GL n ℂ`. -/
theorem exists_isMaximalTorus_top_ge (G T : Subgroup (GL n ℂ)) (hG : G = ⊤)
    (hT : IsMaximalTorus T T) : ∃ T' : Subgroup (GL n ℂ), IsMaximalTorus G T' ∧ T ≤ T' := by
  obtain ⟨P, hP⟩ := hT.1.2.2
  refine ⟨(diagonalSubgroup n).map (MulAut.conj P⁻¹).toMonoidHom,
    (isMaximalTorus_top_iff G _ hG).2 ⟨P⁻¹, rfl⟩, fun t ht => ?_⟩
  refine (mem_map_conj P⁻¹ (diagonalSubgroup n) t).2 ?_
  rw [inv_inv]
  exact hP t ht

/-- Maximal tori need not consist of diagonal matrices: a conjugate of the diagonal torus is a
maximal torus of `GL₂(ℂ)` that contains the matrix with rows `(1, 1)` and `(0, 2)`. -/
theorem exists_isMaximalTorus_top_not_diagonal (G : Subgroup (GL (Fin 2) ℂ)) (hG : G = ⊤) :
    ∃ T : Subgroup (GL (Fin 2) ℂ), IsMaximalTorus G T ∧
      ∃ t ∈ T, (t : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 1; 0, 2] := by
  subst hG
  let Q : GL (Fin 2) ℂ := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  have hmax := isMaximalTorus_map_conj Q (isMaximalTorus_top_diagonalSubgroup (n := Fin 2) ⊤ rfl)
  rw [Subgroup.map_top_of_surjective _ (MulAut.conj Q).surjective] at hmax
  refine ⟨_, hmax, Q * diagonalUnit ![1, Units.mk0 2 two_ne_zero] * Q⁻¹,
    Subgroup.mem_map.2 ⟨diagonalUnit ![1, Units.mk0 2 two_ne_zero], isDiag_diagonal _, rfl⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Q, diagonalUnit, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]

/-! ### The group `GL₁(ℂ)` -/

/-- The group `GL₁(ℂ)` is a maximal torus of itself. -/
theorem isMaximalTorus_top_top_one (G : Subgroup (GL (Fin 1) ℂ)) (hG : G = ⊤) :
    IsMaximalTorus G G := by
  subst hG
  exact (isMaximalTorus_self_iff _).2 closed_connected_diagonalisable_top

/-- The trivial subgroup is not a maximal torus of `GL₁(ℂ)`, which is itself a torus. -/
theorem not_isMaximalTorus_top_bot_one (G T : Subgroup (GL (Fin 1) ℂ)) (hG : G = ⊤)
    (hT : T = ⊥) : ¬ IsMaximalTorus G T :=
  not_isMaximalTorus_top_bot G T hG hT

/-- The group `{1, -1}` in `GL₁(ℂ)` is not a torus, hence not a maximal torus of itself: it is
Zariski closed and diagonal, but its two points are closed, so it is not connected. -/
theorem not_isMaximalTorus_zpowers_neg_one_self (g : GL (Fin 1) ℂ) (hg : g = -1) :
    ¬ IsMaximalTorus (Subgroup.zpowers g) (Subgroup.zpowers g) := by
  subst hg
  intro h
  exact not_isPreconnected_zariski_of_pair neg_one_ne_one_generalLinear.symm
    (fun x hx => eq_one_or_eq_neg_one_of_mem_zpowers hx) (one_mem _)
    (Subgroup.mem_zpowers _) h.1.2.1.2

/-- The maximal torus of the group `{1, -1}` in `GL₁(ℂ)` is the trivial subgroup. -/
theorem isMaximalTorus_zpowers_neg_one_bot (g : GL (Fin 1) ℂ) (hg : g = -1)
    (T : Subgroup (GL (Fin 1) ℂ)) (hT : T = ⊥) : IsMaximalTorus (Subgroup.zpowers g) T := by
  subst hg hT
  refine ⟨isTorus_bot, bot_le, fun T' hT' hle _ => ?_⟩
  by_contra hne
  obtain ⟨t, ht, ht1⟩ : ∃ t ∈ T', t ≠ 1 := by
    by_contra hcon
    push Not at hcon
    exact hne ((Subgroup.eq_bot_iff_forall T').2 hcon)
  have ht2 : t = -1 := (eq_one_or_eq_neg_one_of_mem_zpowers (hle ht)).resolve_left ht1
  exact not_isPreconnected_zariski_of_pair neg_one_ne_one_generalLinear.symm
    (fun x hx => eq_one_or_eq_neg_one_of_mem_zpowers (hle hx)) (one_mem T')
    (ht2 ▸ ht) hT'.2.1.2

/-! ### All maximal tori in rank one -/

/-- The tori in `GL₁(ℂ)` are the trivial subgroup and the whole group: a Zariski closed subset
of `GL₁(ℂ)` is finite or everything, and a finite connected set is a point. -/
theorem isTorus_one_iff (T : Subgroup (GL (Fin 1) ℂ)) : IsTorus T ↔ T = ⊥ ∨ T = ⊤ := by
  constructor
  · intro hT
    rcases finite_or_eq_univ_of_isClosed_zariski_one hT.1 with hfin | huniv
    · left
      have hsub := subsingleton_of_finite_of_isPreconnected_zariski hfin hT.2.1.2
      exact (Subgroup.eq_bot_iff_forall T).2 fun x hx => hsub hx (one_mem T)
    · right
      exact SetLike.coe_injective (huniv.trans Subgroup.coe_top.symm)
  · rintro (rfl | rfl)
    · exact isTorus_bot
    · exact closed_connected_diagonalisable_top

/-- All maximal tori in rank one: `T` is a maximal torus of a subgroup `G` of `GL₁(ℂ)` exactly
when `G` is the whole group and `T = G`, or `G` is a proper subgroup and `T` is trivial. -/
theorem isMaximalTorus_one_iff (G T : Subgroup (GL (Fin 1) ℂ)) :
    IsMaximalTorus G T ↔ (G = ⊤ ∧ T = ⊤) ∨ (G ≠ ⊤ ∧ T = ⊥) := by
  constructor
  · intro h
    rcases (isTorus_one_iff T).1 h.1 with rfl | rfl
    · exact Or.inr ⟨fun hG => not_isMaximalTorus_top_bot_one G ⊥ hG rfl h, rfl⟩
    · exact Or.inl ⟨top_le_iff.1 h.2.1, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hG, rfl⟩)
    · exact isMaximalTorus_top_top_one ⊤ rfl
    · refine ⟨isTorus_bot, bot_le, fun T' hT' hle _ => ?_⟩
      rcases (isTorus_one_iff T').1 hT' with h | rfl
      · exact h
      · exact absurd (top_le_iff.1 hle) hG

/-- The circle group: the invertible `1 × 1` matrices whose entry has absolute value one. -/
def circleSubgroup : Subgroup (GL (Fin 1) ℂ) where
  carrier := {g | ‖(g : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ = 1}
  mul_mem' := by
    intro a b ha hb
    have h : ((a * b : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 =
        (a : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * (b : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
      simp [Matrix.mul_apply]
    change ‖((a * b : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ = 1
    rw [h, norm_mul, ha, hb, mul_one]
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    have h := congrFun (congrFun a.mul_inv 0) 0
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Matrix.one_apply_eq] at h
    have h2 := congrArg norm h
    rw [norm_mul, ha, one_mul, norm_one] at h2
    exact h2

/-- The circle group is a proper subgroup of `GL₁(ℂ)`. -/
theorem circleSubgroup_ne_top : circleSubgroup ≠ ⊤ := by
  intro h
  have h2 : diagonalUnit (fun _ : Fin 1 => Units.mk0 (2 : ℂ) two_ne_zero) ∈ circleSubgroup :=
    h ▸ Subgroup.mem_top _
  simp [circleSubgroup, diagonalUnit] at h2

/-- The only maximal torus of the circle group is the trivial subgroup: the circle group is not
Zariski closed in `GL₁(ℂ)`, and its Zariski closed connected subgroups are trivial. -/
theorem isMaximalTorus_circleSubgroup_iff (T : Subgroup (GL (Fin 1) ℂ)) :
    IsMaximalTorus circleSubgroup T ↔ T = ⊥ := by
  rw [isMaximalTorus_one_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h circleSubgroup_ne_top
    · exact h
  · exact fun h => Or.inr ⟨circleSubgroup_ne_top, h⟩

/-- The circle group is not a torus of the algebraic group `GL₁(ℂ)`, hence not a maximal torus
of itself. -/
theorem not_isMaximalTorus_circleSubgroup_self :
    ¬ IsMaximalTorus circleSubgroup circleSubgroup := by
  intro h
  have h1 : circleSubgroup = ⊥ := (isMaximalTorus_circleSubgroup_iff _).1 h
  have h2 : (-1 : GL (Fin 1) ℂ) ∈ circleSubgroup := by
    change ‖((-1 : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ = 1
    simp
  rw [h1, Subgroup.mem_bot] at h2
  exact neg_one_ne_one_generalLinear h2

/-! ### The special linear group -/

/-- The diagonal matrices of determinant one form a torus in `GL₂(ℂ)`. -/
theorem isTorus_diagonalSubgroup_inf_det_ker :
    IsTorus (diagonalSubgroup (Fin 2) ⊓ Matrix.GeneralLinearGroup.det.ker) := by
  have hset : ((diagonalSubgroup (Fin 2) ⊓ Matrix.GeneralLinearGroup.det.ker :
      Subgroup (GL (Fin 2) ℂ)) : Set (GL (Fin 2) ℂ)) = {g : GL (Fin 2) ℂ |
        (g : Matrix (Fin 2) (Fin 2) ℂ).IsDiag ∧ (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1} := by
    ext g
    simp only [Subgroup.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, MonoidHom.mem_ker,
      Set.mem_ofPred_eq, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
    exact Iff.rfl
  refine ⟨?_, ?_, 1, fun t ht => ?_⟩
  · rw [hset]
    exact isClosed_zariski_setOf_isDiag_det_eq_one
  · rw [hset]
    exact isConnected_zariski_setOf_isDiag_det_eq_one
  · have h : (t : Matrix (Fin 2) (Fin 2) ℂ).IsDiag := ht.1
    simpa using h

/-- A maximal torus of a proper subgroup: the diagonal matrices of determinant one form a
maximal torus of the special linear group, the matrices of determinant one in `GL₂(ℂ)`. -/
theorem isMaximalTorus_det_ker_diagonalSubgroup (G : Subgroup (GL (Fin 2) ℂ))
    (hG : G = Matrix.GeneralLinearGroup.det.ker) :
    IsMaximalTorus G (diagonalSubgroup (Fin 2) ⊓ G) := by
  subst hG
  refine ⟨isTorus_diagonalSubgroup_inf_det_ker, inf_le_right, fun T' hT' h1 h2 => ?_⟩
  let u : ℂˣ := Units.mk0 2 two_ne_zero
  have hd : Function.Injective fun i => (((![u, u⁻¹] : Fin 2 → ℂˣ) i : ℂˣ) : ℂ) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij (by norm_num [u])
    · exact absurd hij (by norm_num [u])
    · rfl
  have hmem : diagonalUnit ![u, u⁻¹] ∈
      diagonalSubgroup (Fin 2) ⊓ Matrix.GeneralLinearGroup.det.ker := by
    refine Subgroup.mem_inf.2 ⟨isDiag_diagonal _, ?_⟩
    rw [MonoidHom.mem_ker, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply]
    change (diagonal fun i => (((![u, u⁻¹] : Fin 2 → ℂˣ) i : ℂˣ) : ℂ)).det = 1
    rw [det_diagonal, Fin.prod_univ_two]
    simp
  exact le_antisymm (le_inf (le_diagonalSubgroup_of_mem hT' _ hd (h2 hmem)) h1) h2

/-- The maximal torus of the special linear group is not a maximal torus of `GL₂(ℂ)`: all the
diagonal matrices form a larger torus. -/
theorem not_isMaximalTorus_top_inf_det_ker (G H : Subgroup (GL (Fin 2) ℂ))
    (hG : G = Matrix.GeneralLinearGroup.det.ker) (hH : H = ⊤) :
    ¬ IsMaximalTorus H (diagonalSubgroup (Fin 2) ⊓ G) := by
  subst hG hH
  intro h
  have h1 := h.2.2 _ (isTorus_diagonalSubgroup (n := Fin 2)) le_top inf_le_left
  have hmem : diagonalUnit (![1, Units.mk0 2 two_ne_zero] : Fin 2 → ℂˣ) ∈
      diagonalSubgroup (Fin 2) := isDiag_diagonal _
  rw [h1] at hmem
  have h2 := (Subgroup.mem_inf.1 hmem).2
  rw [MonoidHom.mem_ker, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply] at h2
  change (diagonal fun i =>
    (((![1, Units.mk0 2 two_ne_zero] : Fin 2 → ℂˣ) i : ℂˣ) : ℂ)).det = 1 at h2
  rw [det_diagonal, Fin.prod_univ_two] at h2
  norm_num at h2

/-! ### The rotation torus -/

/-- The matrix with columns `(1, i)` and `(1, -i)`, the common eigenvectors of the rotation
matrices. -/
noncomputable def rotationBasis : GL (Fin 2) ℂ :=
  ⟨!![1, 1; Complex.I, -Complex.I], !![1 / 2, -Complex.I / 2; 1 / 2, Complex.I / 2],
    by
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · norm_num
      · ring
      · linear_combination (-1 : ℂ) * Complex.I_mul_I,
    by
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I
      · linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
      · linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
      · linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I⟩

/-- The conjugate of a matrix with rows `(a, b)` and `(c, d)` by the inverse of
`rotationBasis`. -/
theorem rotationBasis_inv_mul_mul (g : GL (Fin 2) ℂ) (a b c d : ℂ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) = !![a, b; c, d]) :
    ((rotationBasis⁻¹ * g * rotationBasis : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(a + d + Complex.I * (b - c)) / 2, (a - d - Complex.I * (b + c)) / 2;
        (a - d + Complex.I * (b + c)) / 2, (a + d - Complex.I * (b - c)) / 2] := by
  have h : ((rotationBasis⁻¹ * g * rotationBasis : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![1 / 2, -Complex.I / 2; 1 / 2, Complex.I / 2] * (g : Matrix (Fin 2) (Fin 2) ℂ) *
        !![1, 1; Complex.I, -Complex.I] := rfl
  rw [h, hg, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> (ring_nf; rw [Complex.I_sq]; ring)

/-- The rotation torus: the matrices with rows `(a, b)` and `(-b, a)`, where `a ^ 2 + b ^ 2 = 1`,
are the elements of a maximal torus of the special linear group in `GL₂(ℂ)`. It is the
conjugate of the diagonal torus by the matrix of the common eigenvectors `(1, i)` and
`(1, -i)`. -/
theorem exists_isMaximalTorus_det_ker_rotation (G : Subgroup (GL (Fin 2) ℂ))
    (hG : G = Matrix.GeneralLinearGroup.det.ker) :
    ∃ T : Subgroup (GL (Fin 2) ℂ), IsMaximalTorus G T ∧
      ∀ g : GL (Fin 2) ℂ, g ∈ T ↔
        ∃ a b : ℂ, a ^ 2 + b ^ 2 = 1 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) = !![a, b; -b, a] := by
  subst hG
  have hmax := isMaximalTorus_map_conj rotationBasis
    (isMaximalTorus_det_ker_diagonalSubgroup _ rfl)
  have hdet : ∀ x : GL (Fin 2) ℂ, Matrix.GeneralLinearGroup.det
      (rotationBasis⁻¹ * x * rotationBasis) = Matrix.GeneralLinearGroup.det x := by
    intro x
    rw [map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
  have hker : (Matrix.GeneralLinearGroup.det.ker : Subgroup (GL (Fin 2) ℂ)).map
      (MulAut.conj rotationBasis).toMonoidHom = Matrix.GeneralLinearGroup.det.ker := by
    ext x
    rw [mem_map_conj, MonoidHom.mem_ker, MonoidHom.mem_ker, hdet]
  rw [hker] at hmax
  refine ⟨_, hmax, fun g => ?_⟩
  rw [mem_map_conj, Subgroup.mem_inf, MonoidHom.mem_ker, hdet]
  have hg := Matrix.eta_fin_two (g : Matrix (Fin 2) (Fin 2) ℂ)
  have hval : (Matrix.GeneralLinearGroup.det g = 1) ↔
      (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    rw [Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
  rw [hval]
  constructor
  · rintro ⟨hdiag, hd⟩
    have hdiag' : ((rotationBasis⁻¹ * g * rotationBasis : GL (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ).IsDiag := hdiag
    rw [rotationBasis_inv_mul_mul g _ _ _ _ hg] at hdiag'
    have h01 := hdiag' (show (0 : Fin 2) ≠ 1 by decide)
    have h10 := hdiag' (show (1 : Fin 2) ≠ 0 by decide)
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h01 h10
    have h1 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
      linear_combination (-1 : ℂ) * h01 - h10
    have h2 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -(g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by
      have h3 : Complex.I * ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 +
          (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 0 := by
        linear_combination h10 - h01
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h Complex.I_ne_zero
      · linear_combination h
    rw [Matrix.det_fin_two, h1, h2] at hd
    refine ⟨(g : Matrix (Fin 2) (Fin 2) ℂ) 0 0, (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1, ?_, ?_⟩
    · linear_combination hd
    · exact hg.trans (by rw [h1, h2])
  · rintro ⟨a, b, hab, hgab⟩
    refine ⟨?_, ?_⟩
    · show ((rotationBasis⁻¹ * g * rotationBasis : GL (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ).IsDiag
      rw [rotationBasis_inv_mul_mul g a b (-b) a hgab]
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · show (a - a - Complex.I * (b + -b)) / 2 = 0
        ring
      · show (a - a + Complex.I * (b + -b)) / 2 = 0
        ring
      · exact absurd rfl hij
    · rw [hgab, Matrix.det_fin_two_of]
      linear_combination hab

/-! ### Unipotent matrices -/

/-- The group of the upper triangular matrices with ones on the diagonal in `GL₂(ℂ)`. -/
def upperUnipotent : Subgroup (GL (Fin 2) ℂ) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 ∧
    (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1}
  mul_mem' := by
    rintro a b ⟨ha0, ha1, ha2⟩ ⟨hb0, hb1, hb2⟩
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha0, ha1, ha2, hb0, hb1, hb2]
  one_mem' := by simp
  inv_mem' := by
    rintro a ⟨ha0, ha1, ha2⟩
    have h := a.mul_inv
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    have h00 := congrFun (congrFun h 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ha0, ha1, ha2, one_mul, zero_mul, zero_add,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.isValue, one_ne_zero,
      not_false_eq_true] at h10 h11 h00
    refine ⟨?_, h10, h11⟩
    rw [h10, mul_zero, add_zero] at h00
    exact h00

/-- The matrices of `upperUnipotent` are unipotent. -/
theorem isNilpotent_sub_one_of_mem_upperUnipotent {g : GL (Fin 2) ℂ} (hg : g ∈ upperUnipotent) :
    IsNilpotent ((g : Matrix (Fin 2) (Fin 2) ℂ) - 1) := by
  obtain ⟨h0, h1, h2⟩ := hg
  refine ⟨2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, h0, h1, h2]

/-- The unipotent group `upperUnipotent` is not a torus, hence not a maximal torus of itself:
a unipotent matrix other than the identity is not diagonalisable. -/
theorem not_isMaximalTorus_upperUnipotent_self :
    ¬ IsMaximalTorus upperUnipotent upperUnipotent := by
  intro h
  obtain ⟨P, hP⟩ := h.1.2.2
  have hdet : IsUnit (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).det := by
    simp [Matrix.det_fin_two]
  have hu : Matrix.nonsingInvUnit _ hdet ∈ upperUnipotent := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.nonsingInvUnit]
  have h1 := eq_one_of_isDiag_conj_of_isNilpotent P _ (hP _ hu)
    (isNilpotent_sub_one_of_mem_upperUnipotent hu)
  have h2 := congrArg (fun g : GL (Fin 2) ℂ => (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h1
  simp [Matrix.nonsingInvUnit] at h2

/-- The maximal torus of the unipotent group `upperUnipotent` is the trivial subgroup. -/
theorem isMaximalTorus_upperUnipotent_bot (T : Subgroup (GL (Fin 2) ℂ)) (hT : T = ⊥) :
    IsMaximalTorus upperUnipotent T := by
  subst hT
  refine ⟨isTorus_bot, bot_le, fun T' hT' hle _ => (Subgroup.eq_bot_iff_forall T').2 ?_⟩
  intro t ht
  obtain ⟨P, hP⟩ := hT'.2.2
  exact eq_one_of_isDiag_conj_of_isNilpotent P t (hP t ht)
    (isNilpotent_sub_one_of_mem_upperUnipotent (hle ht))

end LinearAlgebraicGroup.TorusSanity
