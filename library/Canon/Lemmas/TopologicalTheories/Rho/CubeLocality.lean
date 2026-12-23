/-
Twisting an invertible local matrix does not change its signature.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.Locality
import Canon.Lemmas.TopologicalFour.LTwoSignature.SignatureInstance
import Mathlib.Data.Matrix.Block

/-!
# The signature of a twisted invertible local matrix

Let `A` be a hermitian complex matrix which, like its inverse, is local for a small radius over a
compact metric space, and let `c` be a local cocycle with values in a group `Γ`.  Then the twist
of `A` by `c` has the `L²`-signature equal to the signature of `A`.

For a cover by `k` balls one takes, for every `ε : Fin k → Bool`, the twist by the cocycle in
`Γ^k` whose components are `c` where `ε` holds and `1` elsewhere, with the sign of `ε`.  Changing
the component `i` of `ε` is, near the ball `i`, a change of trivialisation in the factor `i`
alone, so it gives commuting involutions that anticommute with the sum near the balls, and the
locality theorem applies.

## Main results

* `FarTopology.Rho.exists_radius_l2Signature_twist`: the equality of the signatures.
-/

open Matrix TopologicalFour.LTwo

noncomputable section

namespace FarTopology.Rho

section BlockSum

variable {R : Type*} [Ring R] [StarRing R] (F : SignatureFunctional R)

/-- A signature functional is additive on finite block sums. -/
theorem sig_blockDiagonal_fin {J : Type} [Fintype J] [DecidableEq J] :
    ∀ {n : ℕ} (M : Fin n → Matrix J J R), (∀ k, (M k).IsHermitian) →
      F.sig (blockDiagonal M) = ∑ k, F.sig (M k) := by
  intro n
  induction n with
  | zero =>
    intro M _
    rw [show blockDiagonal M = 0 from Matrix.ext fun i => i.2.elim0, F.sig_zero]
    simp
  | succ n ih =>
    intro M hM
    let e : J ⊕ J × Fin n ≃ J × Fin (n + 1) :=
      { toFun := Sum.elim (fun j => (j, 0)) (fun x => (x.1, x.2.succ))
        invFun := fun x => Fin.cases (Sum.inl x.1) (fun k => Sum.inr (x.1, k)) x.2
        left_inv := by rintro (j | ⟨j, k⟩) <;> simp
        right_inv := by
          rintro ⟨j, k⟩
          induction k using Fin.cases <;> simp }
    have hherm : (blockDiagonal M).IsHermitian := by
      rw [Matrix.IsHermitian, blockDiagonal_conjTranspose, funext fun k => (hM k).eq]
    have htail : (blockDiagonal fun k : Fin n => M k.succ).IsHermitian := by
      rw [Matrix.IsHermitian, blockDiagonal_conjTranspose]
      exact congrArg blockDiagonal (funext fun k => (hM k.succ).eq)
    have h := F.reindex e.symm (blockDiagonal M) hherm
    rw [show (blockDiagonal M).submatrix e.symm.symm e.symm.symm =
      fromBlocks (M 0) 0 0 (blockDiagonal fun k : Fin n => M k.succ) from ?_,
      F.fromBlocks _ _ (hM 0) htail, ih _ fun k => hM k.succ] at h
    · rw [← h, Fin.sum_univ_succ]
    · refine Matrix.ext fun a b => ?_
      rcases a with a | ⟨a, i⟩ <;> rcases b with b | ⟨b, j⟩ <;>
        simp [e, blockDiagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- A signature functional is additive on block sums over any finite index type. -/
theorem sig_blockDiagonal {J : Type} [Fintype J] [DecidableEq J] {o : Type} [Fintype o]
    [DecidableEq o] (M : o → Matrix J J R) (hM : ∀ k, (M k).IsHermitian) :
    F.sig (blockDiagonal M) = ∑ k, F.sig (M k) := by
  set e := Fintype.equivFin o
  have hherm : (blockDiagonal M).IsHermitian := by
    rw [Matrix.IsHermitian, blockDiagonal_conjTranspose, funext fun k => (hM k).eq]
  have h := F.reindex ((Equiv.refl J).prodCongr e) (blockDiagonal M) hherm
  rw [show (blockDiagonal M).submatrix ((Equiv.refl J).prodCongr e).symm
      ((Equiv.refl J).prodCongr e).symm = blockDiagonal (fun k => M (e.symm k)) from
        Matrix.ext fun a b => by simp [blockDiagonal_apply],
    sig_blockDiagonal_fin F _ fun k => hM _] at h
  rw [← h]
  exact e.symm.sum_comp fun k => F.sig (M k)

end BlockSum

attribute [local instance] groupStarRing

section Twist

variable {X : Type*} [PseudoMetricSpace X] {Γ : Type} [Group Γ] {ρ : ℝ} {c : X → X → Γ}

omit [PseudoMetricSpace X] in
/-- The adjoint of a single term. -/
theorem star_single (g : Γ) (a : ℂ) :
    star (MonoidAlgebra.single g a) = MonoidAlgebra.single g⁻¹ (starRingEnd ℂ a) := by
  change GroupRing.adjointElement _ = _
  simp [GroupRing.adjointElement]

/-- A local cocycle is trivial on the diagonal. -/
theorem localCocycle_self (hc : IsLocalCocycle ρ c) (hρ : 0 ≤ ρ) (x : X) : c x x = 1 := by
  have h := hc x x x (by simpa using hρ) (by simpa using hρ) (by simpa using hρ)
  simpa using h

/-- A local cocycle inverts when the two points are exchanged. -/
theorem localCocycle_swap (hc : IsLocalCocycle ρ c) (hρ : 0 ≤ ρ) {x y : X} (h : dist x y ≤ ρ) :
    (c x y)⁻¹ = c y x := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [hc x y x h (dist_comm x y ▸ h) (by simpa using hρ), localCocycle_self hc hρ]

variable {J : Type} [Fintype J] [DecidableEq J] {p : J → X}

omit [Fintype J] in
/-- The twist of the identity is the identity. -/
theorem twist_one (hc : IsLocalCocycle ρ c) (hρ : 0 ≤ ρ) :
    twist c p p (1 : Matrix J J ℂ) = 1 := by
  refine Matrix.ext fun i j => ?_
  rcases eq_or_ne i j with rfl | hij
  · simp [twist, localCocycle_self hc hρ, MonoidAlgebra.one_def]
  · simp [twist, Matrix.one_apply_ne hij]

omit [Fintype J] [DecidableEq J] in
/-- The twist of a local hermitian matrix is hermitian. -/
theorem isHermitian_twist (hc : IsLocalCocycle ρ c) (hρ : 0 ≤ ρ) {A : Matrix J J ℂ}
    (hA : A.IsHermitian) {r : ℝ} (hloc : IsLocal p p r A) (hr : r ≤ ρ) :
    (twist c p p A).IsHermitian := by
  refine Matrix.ext fun i j => ?_
  rw [conjTranspose_apply]
  simp only [twist, of_apply, star_single]
  rcases eq_or_ne (A j i) 0 with h | h
  · have h' : A i j = 0 := by rw [← hA.apply i j, h, star_zero]
    simp [h, h']
  · rw [localCocycle_swap hc hρ ((hloc j i h).trans hr), starRingEnd_apply, hA.apply]

omit [PseudoMetricSpace X] [Fintype J] [DecidableEq J] in
/-- Twisting is natural in the group. -/
theorem twist_map {Γ' : Type} [Group Γ'] (f : Γ →* Γ') (A : Matrix J J ℂ) :
    twist (fun x y => f (c x y)) p p A =
      (twist c p p A).map (MonoidAlgebra.mapDomainRingHom ℂ f) := by
  refine Matrix.ext fun i j => ?_
  simp [twist]

end Twist

section Cube

variable {X : Type*} [PseudoMetricSpace X] {Γ : Type} [Group Γ] {k : ℕ}

/-- The homomorphism into `Γ^k` that is the identity on the components where `ε` holds. -/
def cubeHom (ε : Fin k → Bool) : Γ →* (Fin k → Γ) where
  toFun g i := if ε i then g else 1
  map_one' := by funext i; simp
  map_mul' g h := by funext i; by_cases hi : ε i <;> simp [hi]

/-- The sign of a vertex of the cube. -/
def cubeSign (ε : Fin k → Bool) : ℤ := ∏ i, if ε i then -1 else 1

/-- The vertex with the component `i` changed. -/
def cubeFlip (i : Fin k) (ε : Fin k → Bool) : Fin k → Bool := Function.update ε i (!ε i)

/-- Changing a component twice changes nothing. -/
theorem cubeFlip_cubeFlip (i : Fin k) (ε : Fin k → Bool) : cubeFlip i (cubeFlip i ε) = ε := by
  simp [cubeFlip]

/-- Changes of components commute. -/
theorem cubeFlip_comm (i l : Fin k) (ε : Fin k → Bool) :
    cubeFlip i (cubeFlip l ε) = cubeFlip l (cubeFlip i ε) := by
  rcases eq_or_ne i l with rfl | h
  · rfl
  · simp [cubeFlip, Function.update_of_ne h, Function.update_of_ne h.symm,
      Function.update_comm h]

/-- Changing a component changes the sign. -/
theorem cubeSign_cubeFlip (i : Fin k) (ε : Fin k → Bool) :
    cubeSign (cubeFlip i ε) = -cubeSign ε := by
  rw [cubeSign, cubeSign, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← neg_mul]
  congr 1
  · cases h : ε i <;> simp [cubeFlip, h]
  · refine Finset.prod_congr rfl fun j hj => ?_
    simp [cubeFlip, Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- A sign squares to one. -/
theorem cubeSign_mul_self (ε : Fin k → Bool) : cubeSign ε * cubeSign ε = 1 := by
  rw [cubeSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by split <;> simp

/-- The signs of a cube of positive dimension cancel. -/
theorem sum_cubeSign (i : Fin k) : ∑ ε : Fin k → Bool, cubeSign ε = 0 := by
  refine Finset.sum_ninvolution (cubeFlip i) (fun ε => by rw [cubeSign_cubeFlip, add_neg_cancel])
    (fun ε _ h => ?_) (fun _ => Finset.mem_univ _) (cubeFlip_cubeFlip i)
  have := congrFun h i
  simp [cubeFlip] at this

variable (c : X → X → Γ) (b : Fin k → X)

/-- The change of trivialisation in the factor `i`, from the centre `b i`. -/
def cubeGauge (i : Fin k) (ε : Fin k → Bool) (x : X) : Fin k → Γ :=
  Pi.mulSingle i (if ε i then c x (b i) else (c x (b i))⁻¹)

omit [PseudoMetricSpace X] in
/-- The gauges of a component and of its change are inverse. -/
theorem cubeGauge_mul_cubeFlip (i : Fin k) (ε : Fin k → Bool) (x : X) :
    cubeGauge c b i ε x * cubeGauge c b i (cubeFlip i ε) x = 1 := by
  rw [cubeGauge, cubeGauge, ← Pi.mulSingle_mul]
  cases h : ε i <;> simp [cubeFlip, h]

omit [PseudoMetricSpace X] in
/-- The gauges of two components commute. -/
theorem cubeGauge_mul_comm {i l : Fin k} (h : i ≠ l) (ε : Fin k → Bool) (x : X) :
    cubeGauge c b i ε x * cubeGauge c b l (cubeFlip i ε) x =
      cubeGauge c b l ε x * cubeGauge c b i (cubeFlip l ε) x := by
  simp only [cubeGauge, cubeFlip, Function.update_of_ne h, Function.update_of_ne h.symm]
  exact (Pi.mulSingle_commute (f := fun _ => Γ) h _ _).eq

variable {c b}

/-- Near the centre `b i` the gauge carries one twist to the other. -/
theorem cubeGauge_intertwines {ρ : ℝ} (hc : IsLocalCocycle ρ c) {i : Fin k}
    {x y : X} (hx : dist x (b i) ≤ ρ) (hy : dist y (b i) ≤ ρ) (hxy : dist x y ≤ ρ)
    (ε : Fin k → Bool) :
    cubeGauge c b i ε x * cubeHom (cubeFlip i ε) (c x y) =
      cubeHom ε (c x y) * cubeGauge c b i ε y := by
  funext l
  rcases eq_or_ne l i with rfl | hl
  · cases h : ε l
    · simp only [cubeGauge, cubeHom, cubeFlip, Pi.mul_apply, Pi.mulSingle_eq_same,
        MonoidHom.coe_mk, OneHom.coe_mk, Function.update_self, h, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true, one_mul]
      rw [inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq, hc x y (b l) hxy hy hx]
    · simp only [cubeGauge, cubeHom, cubeFlip, Pi.mul_apply, Pi.mulSingle_eq_same,
        MonoidHom.coe_mk, OneHom.coe_mk, Function.update_self, h, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, mul_one]
      rw [hc x y (b l) hxy hy hx]
  · simp [cubeGauge, cubeHom, cubeFlip, Pi.mulSingle_eq_of_ne hl, Function.update_of_ne hl]

variable (c b) {J : Type} [Fintype J] [DecidableEq J] (p : J → X)

/-- The signed sum over the vertices of the cube of the twists of a matrix. -/
def cubeMatrix (A : Matrix J J ℂ) :
    Matrix (J × (Fin k → Bool)) (J × (Fin k → Bool)) (MonoidAlgebra ℂ (Fin k → Γ)) :=
  blockDiagonal fun ε => cubeSign ε • twist (fun x y => cubeHom ε (c x y)) p p A

/-- The involution that changes the component `i`. -/
def cubeInvolution (i : Fin k) :
    Matrix (J × (Fin k → Bool)) (J × (Fin k → Bool)) (MonoidAlgebra ℂ (Fin k → Γ)) :=
  Matrix.of fun a a' => if (a.1, cubeFlip i a.2) = a' then
    MonoidAlgebra.single (cubeGauge c b i a.2 (p a.1)) 1 else 0

omit [PseudoMetricSpace X] in
/-- A product with an involution from the left. -/
theorem cubeInvolution_mul_apply (i : Fin k)
    (M : Matrix (J × (Fin k → Bool)) (J × (Fin k → Bool)) (MonoidAlgebra ℂ (Fin k → Γ)))
    (a a' : J × (Fin k → Bool)) :
    (cubeInvolution c b p i * M) a a' =
      MonoidAlgebra.single (cubeGauge c b i a.2 (p a.1)) 1 * M (a.1, cubeFlip i a.2) a' := by
  simp [Matrix.mul_apply, cubeInvolution, ite_mul]

omit [PseudoMetricSpace X] in
/-- A product with an involution from the right. -/
theorem mul_cubeInvolution_apply (i : Fin k)
    (M : Matrix (J × (Fin k → Bool)) (J × (Fin k → Bool)) (MonoidAlgebra ℂ (Fin k → Γ)))
    (a a' : J × (Fin k → Bool)) :
    (M * cubeInvolution c b p i) a a' =
      M a (a'.1, cubeFlip i a'.2) *
        MonoidAlgebra.single (cubeGauge c b i (cubeFlip i a'.2) (p a'.1)) 1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a'.1, cubeFlip i a'.2)]
  · simp [cubeInvolution, cubeFlip_cubeFlip]
  · intro x _ hx
    rw [cubeInvolution, Matrix.of_apply, if_neg, mul_zero]
    rintro rfl
    exact hx (by simp [cubeFlip_cubeFlip])
  · simp

omit [PseudoMetricSpace X] in
/-- The changes of components are involutions, diagonal in the positions. -/
theorem isInvolutionAt_cubeInvolution (i : Fin k) :
    IsInvolutionAt (p ∘ Prod.fst) (cubeInvolution c b p i) where
  star_T := by
    refine Matrix.ext fun a a' => ?_
    rw [star_eq_conjTranspose, conjTranspose_apply]
    simp only [cubeInvolution, Matrix.of_apply]
    by_cases h : (a.1, cubeFlip i a.2) = a'
    · subst h
      rw [if_pos (by simp [cubeFlip_cubeFlip]), if_pos rfl, star_single, map_one]
      exact congrArg (MonoidAlgebra.single · 1)
        (inv_eq_of_mul_eq_one_left (cubeGauge_mul_cubeFlip c b i a.2 (p a.1)))
    · rw [if_neg h, if_neg, star_zero]
      rintro rfl
      exact h (by simp [cubeFlip_cubeFlip])
  sq_T := by
    refine Matrix.ext fun a a' => ?_
    rw [cubeInvolution_mul_apply, cubeInvolution, Matrix.of_apply]
    simp only [cubeFlip_cubeFlip]
    by_cases h : a = a'
    · subst h
      simp [cubeGauge_mul_cubeFlip, MonoidAlgebra.one_def]
    · simp [h]
  diag_T a a' h := by
    by_cases h' : (a.1, cubeFlip i a.2) = a'
    · subst h'; rfl
    · exact (h (by simp [cubeInvolution, h'])).elim

omit [PseudoMetricSpace X] in
/-- The changes of components commute. -/
theorem commute_cubeInvolution (i l : Fin k) :
    Commute (cubeInvolution c b p i) (cubeInvolution c b p l) := by
  rcases eq_or_ne i l with rfl | hil
  · rfl
  refine Matrix.ext fun a a' => ?_
  rw [cubeInvolution_mul_apply, cubeInvolution_mul_apply]
  simp only [cubeInvolution, Matrix.of_apply, cubeFlip_comm i l]
  by_cases h : (a.1, cubeFlip l (cubeFlip i a.2)) = a' <;>
    simp [h, cubeGauge_mul_comm c b hil]

end Cube

/-- **Twisting keeps the signature.**  Over a compact metric space and for a radius `ρ` there is
a radius `r₀` such that a hermitian complex matrix, local with a local inverse for a radius up to
`r₀`, keeps its signature when it is twisted by a local cocycle of radius `ρ`. -/
theorem exists_radius_l2Signature_twist (X : Type*) [PseudoMetricSpace X] [CompactSpace X]
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r₀ > 0, ∀ (J : Type) [Fintype J] [DecidableEq J] (p : J → X) (A B : Matrix J J ℂ) (r : ℝ),
      IsLocalPair p Set.univ r A B → 0 ≤ r → r ≤ r₀ →
      ∀ (Γ : Type) [Group Γ] (c : X → X → Γ), IsLocalCocycle ρ c →
        l2Signature (twist c p p A) =
          l2Signature (A.map (MonoidAlgebra.singleOneRingHom (R := ℂ) (M := Γ))) := by
  classical
  obtain ⟨t, -, htfin, hcov⟩ :=
    finite_cover_balls_of_compact (isCompact_univ (X := X)) (div_pos hρ four_pos)
  have := htfin.fintype
  obtain ⟨k, ⟨e⟩⟩ : ∃ k, Nonempty (Fin k ≃ t) := ⟨_, ⟨(Fintype.equivFin t).symm⟩⟩
  set b : Fin k → X := fun i => (e i : X) with hb
  have h8 : (1 : ℝ) ≤ 8 ^ k := one_le_pow₀ (by norm_num)
  refine ⟨ρ / (4 * 8 ^ k), by positivity, fun J _ _ p A B r hAB hr hr₀ Γ _ c hc => ?_⟩
  have hr4 : 8 ^ k * r ≤ ρ / 4 := by
    have := mul_le_mul_of_nonneg_left hr₀ (by positivity : (0 : ℝ) ≤ 8 ^ k)
    calc 8 ^ k * r ≤ 8 ^ k * (ρ / (4 * 8 ^ k)) := this
      _ = ρ / 4 := by field_simp
  have hrρ : r ≤ ρ / 4 := (le_mul_of_one_le_left hr h8).trans hr4
  have hAh : A.IsHermitian := hAB.star_A
  have hcε : ∀ ε : Fin k → Bool, IsLocalCocycle ρ fun x y => cubeHom ε (c x y) :=
    fun ε x y z h1 h2 h3 => by rw [← map_mul, hc x y z h1 h2 h3]
  have hherm : ∀ (M : Matrix J J ℂ), M.IsHermitian → IsLocal p p r M → ∀ ε : Fin k → Bool,
      (cubeSign ε • twist (fun x y => cubeHom ε (c x y)) p p M).IsHermitian := fun M hM hl ε => by
    have h := isHermitian_twist (hcε ε) hρ.le hM hl (by linarith)
    rw [Matrix.IsHermitian, conjTranspose_smul, h.eq, star_trivial]
  set F := l2Functional (Fin k → Γ)
  have hmul : ∀ (M N : Matrix J J ℂ), IsLocal p p r M → IsLocal p p r N → M * N = 1 →
      cubeMatrix c p M * cubeMatrix c p N =
        (1 : Matrix (J × (Fin k → Bool)) (J × (Fin k → Bool)) _) := fun M N hM hN h => by
    rw [cubeMatrix, cubeMatrix, ← blockDiagonal_mul, ← blockDiagonal_one]
    congr 1
    funext ε
    rw [smul_mul_smul_comm, cubeSign_mul_self, one_smul,
      ← twist_mul (hcε ε) hM hN hr hr (by linarith), h, twist_one (hcε ε) hρ.le, Pi.one_apply]
  have hloc : ∀ (M : Matrix J J ℂ), IsLocal p p r M →
      IsLocal (p ∘ Prod.fst) (p ∘ Prod.fst) r (cubeMatrix c p M (k := k)) := fun M hM a a' h => by
    rw [cubeMatrix, blockDiagonal_apply] at h
    split at h
    · exact hM _ _ fun h0 => h (by simp [twist, h0])
    · exact (h rfl).elim
  have hQ : (locus p Set.univ : Matrix J J ℂ) = 1 := locus_univ
  have hpair : IsLocalPair (p ∘ Prod.fst) Set.univ r (cubeMatrix c p A (k := k))
      (cubeMatrix c p B) :=
    { star_A := by
        rw [star_eq_conjTranspose, cubeMatrix, blockDiagonal_conjTranspose,
          funext fun ε => (hherm A hAh hAB.local_A ε).eq]
      star_B := by
        rw [star_eq_conjTranspose, cubeMatrix, blockDiagonal_conjTranspose,
          funext fun ε => (hherm B hAB.star_B hAB.local_B ε).eq]
      mul_AB := by rw [locus_univ, hmul A B hAB.local_A hAB.local_B (hAB.mul_AB.trans hQ)]
      mul_BA := by rw [locus_univ, hmul B A hAB.local_B hAB.local_A (hAB.mul_BA.trans hQ)]
      mul_AQ := by rw [locus_univ, mul_one]
      mul_BQ := by rw [locus_univ, mul_one]
      local_A := hloc A hAB.local_A
      local_B := hloc B hAB.local_B }
  have hsign : ∀ i, SignCommOn (p ∘ Prod.fst) (nbhd (Metric.ball (b i) (ρ / 4)) (ρ / 4)) (-1)
      (cubeInvolution c b p i) (cubeMatrix c p A) := fun i => by
    refine Matrix.ext fun a a' => ?_
    simp only [locus, Matrix.diagonal_mul, Matrix.smul_apply]
    by_cases hU : p a.1 ∈ nbhd (Metric.ball (b i) (ρ / 4)) (ρ / 4)
    swap
    · simp [Function.comp_apply, hU]
    rw [if_pos (by exact hU), one_mul, one_mul, cubeInvolution_mul_apply,
      mul_cubeInvolution_apply]
    simp only [cubeMatrix, blockDiagonal_apply]
    by_cases he : cubeFlip i a.2 = a'.2
    swap
    · rw [if_neg he, if_neg fun h => he (by rw [h, cubeFlip_cubeFlip]), mul_zero, zero_mul,
        smul_zero]
    rw [if_pos he, if_pos (by rw [← he, cubeFlip_cubeFlip]), ← he, cubeFlip_cubeFlip]
    simp only [Matrix.smul_apply, mul_smul_comm, smul_mul_assoc, twist, Matrix.of_apply,
      MonoidAlgebra.single_mul_single, one_mul, mul_one, cubeSign_cubeFlip]
    rcases eq_or_ne (A a.1 a'.1) 0 with h0 | h0
    · simp [h0]
    have hd := hAB.local_A _ _ h0
    obtain ⟨z, hz, hzd⟩ := hU
    have hzb : dist z (b i) < ρ / 4 := hz
    have hx : dist (p a.1) (b i) ≤ ρ := by linarith [dist_triangle (p a.1) z (b i)]
    have hy : dist (p a'.1) (b i) ≤ ρ := by
      linarith [dist_triangle (p a.1) z (b i), dist_triangle (p a'.1) (p a.1) (b i),
        dist_comm (p a'.1) (p a.1)]
    rw [cubeGauge_intertwines hc hx hy (hd.trans (by linarith)) a.2]
    simp [neg_smul]
  have hzero : F.sig (cubeMatrix c p A (k := k)) = 0 :=
    F.sig_eq_zero_of_cover k _ Set.univ (fun i => Metric.ball (b i) (ρ / 4)) _ _ _ r (ρ / 4)
      hpair (isInvolutionAt_cubeInvolution c b p) (commute_cubeInvolution c b p) hsign
      (fun x _ => by
        obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov (Set.mem_univ x))
        exact ⟨e.symm ⟨y, hy⟩, by simpa [hb] using hxy⟩) hr hr4
  rw [cubeMatrix, sig_blockDiagonal F _ (hherm A hAh hAB.local_A)] at hzero
  have htwA : (twist c p p A).IsHermitian :=
    isHermitian_twist hc hρ.le hAh hAB.local_A (by linarith)
  have hone : ∀ (G : Type) [Group G], l2Signature (A.map (MonoidAlgebra.singleOneRingHom (R := ℂ)
      (M := G))) = l2Signature (A.map (MonoidAlgebra.singleOneRingHom (R := ℂ) (M := Γ))) :=
    fun G _ => by rw [l2Signature_map_single hAh, l2Signature_map_single hAh]
  have hterm : ∀ ε : Fin k → Bool,
      F.sig (cubeSign ε • twist (fun x y => cubeHom ε (c x y)) p p A) =
        cubeSign ε * if ∃ i, ε i then l2Signature (twist c p p A)
          else l2Signature (A.map (MonoidAlgebra.singleOneRingHom (R := ℂ) (M := Γ))) := fun ε => by
    have h1 : F.sig (twist (fun x y => cubeHom ε (c x y)) p p A) =
        if ∃ i, ε i then l2Signature (twist c p p A)
          else l2Signature (A.map (MonoidAlgebra.singleOneRingHom (R := ℂ) (M := Γ))) := by
      split_ifs with h
      · obtain ⟨i, hi⟩ := h
        rw [twist_map]
        refine l2Signature_map _ (fun g g' hg => ?_) htwA
        simpa [cubeHom, hi] using congrFun hg i
      · rw [← hone (Fin k → Γ)]
        refine congrArg l2Signature (Matrix.ext fun i j => ?_)
        have : cubeHom ε (c (p i) (p j)) = 1 := funext fun l => by
          simpa [cubeHom] using fun hl => (h ⟨l, hl⟩).elim
        simp [twist, this]
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ (cubeSign_mul_self ε)) with hs | hs
    · rw [hs, one_smul, h1, Int.cast_one, one_mul]
    · rw [hs, neg_one_smul, F.neg _ (isHermitian_twist (hcε ε) hρ.le hAh hAB.local_A
        (by linarith)), h1, Int.cast_neg, Int.cast_one, neg_one_mul]
  rw [Finset.sum_congr rfl fun ε _ => hterm ε] at hzero
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have hJ : IsEmpty J := ⟨fun j => by
      obtain ⟨y, hy, -⟩ := Set.mem_iUnion₂.1 (hcov (Set.mem_univ (p j)))
      exact (e.symm ⟨y, hy⟩).elim0⟩
    exact congrArg l2Signature (Matrix.ext fun i => hJ.elim i)
  set u := l2Signature (twist c p p A)
  set v := l2Signature (A.map (MonoidAlgebra.singleOneRingHom (R := ℂ) (M := Γ)))
  have hsum : (∑ ε : Fin k → Bool, (cubeSign ε : ℝ) * u) = 0 := by
    rw [← Finset.sum_mul, ← Int.cast_sum, sum_cubeSign ⟨0, hk⟩, Int.cast_zero, zero_mul]
  have hdiff : ∑ ε : Fin k → Bool,
      ((cubeSign ε : ℝ) * u - cubeSign ε * if ∃ i, ε i then u else v) = u - v := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp [cubeSign]
    · intro ε _ hε
      rw [if_pos, sub_self]
      by_contra h
      exact hε (funext fun i => Bool.eq_false_iff.2 fun hi => h ⟨i, hi⟩)
    · simp
  rw [Finset.sum_sub_distrib, hsum, hzero, sub_zero] at hdiff
  linarith

end FarTopology.Rho

end
