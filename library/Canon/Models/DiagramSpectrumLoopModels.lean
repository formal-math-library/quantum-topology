import Canon.AlgebraicTopology.Spectrum.Diagram.Basic
import Canon.Topology.Homotopy.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section

universe u

namespace MatrixGroupSpectrum.LoopModels

open CategoryTheory Topology OnePoint

/-- A permutation of `Fin n` from mutually inverse index maps on `ℕ`. -/
def mkPerm (n : ℕ) (f g : ℕ → ℕ) (hf : ∀ i < n, f i < n) (hg : ∀ i < n, g i < n)
    (hgf : ∀ i < n, g (f i) = i) (hfg : ∀ i < n, f (g i) = i) : Equiv.Perm (Fin n) where
  toFun i := ⟨f i, hf i i.2⟩
  invFun i := ⟨g i, hg i i.2⟩
  left_inv i := Fin.ext (hgf i i.2)
  right_inv i := Fin.ext (hfg i i.2)

/-- The block sum `α ⊕ β` of permutations, read in `Fin n` along `p + q = n`. -/
def permSum {p q n : ℕ} (h : p + q = n) (α : Equiv.Perm (Fin p)) (β : Equiv.Perm (Fin q)) :
    Equiv.Perm (Fin n) :=
  (finSumFinEquiv.trans (finCongr h)).permCongr (Equiv.sumCongr α β)

/-- The block sum of permutations on indices: `α` below `p`, `β` shifted by `p` above. -/
theorem permSum_val {p q n : ℕ} (h : p + q = n) (α : Equiv.Perm (Fin p))
    (β : Equiv.Perm (Fin q)) (i : Fin n) :
    (permSum h α β i : ℕ) =
      if hi : (i : ℕ) < p then (α ⟨i, hi⟩ : ℕ) else p + β ⟨i - p, by omega⟩ := by
  subst h
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  rcases j with j | j
  · simp [permSum, Equiv.permCongr_apply]
  · simp [permSum, Equiv.permCongr_apply]

/-- The block sum of permutation matrices is the permutation matrix of the block sum. -/
theorem blockMatrix_permMatrix {p q n : ℕ} (h : p + q = n) (α : Equiv.Perm (Fin p))
    (β : Equiv.Perm (Fin q)) :
    blockMatrix h (α.permMatrix ℝ) (β.permMatrix ℝ) = (permSum h α β).permMatrix ℝ := by
  subst h
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [MatrixGroupSpectrum.blockMatrix, permSum, Equiv.permCongr_apply,
      PEquiv.toMatrix_apply]
  all_goals (rw [Fin.ext_iff]; simp; omega)

/-- Every permutation matrix lies in `Σₙ`. -/
theorem permMatrix_mem_permGroup (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.permMatrix ℝ ∈ permGroup n :=
  ⟨π⁻¹, by simp⟩

/-- Every element of `Σₙ` is a permutation matrix. -/
theorem exists_eq_permMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ permGroup n) :
    ∃ α : Equiv.Perm (Fin n), A = α.permMatrix ℝ := by
  obtain ⟨x, rfl⟩ := hA
  exact ⟨x⁻¹, rfl⟩

/-- `Σₚ × Σ_q → Σₙ`, `(A, B) ↦ A ⊕ B`. -/
theorem blockMatrix_mem_permGroup {p q n : ℕ} (h : p + q = n) {A : Matrix (Fin p) (Fin p) ℝ}
    {B : Matrix (Fin q) (Fin q) ℝ} (hA : A ∈ permGroup p) (hB : B ∈ permGroup q) :
    blockMatrix h A B ∈ permGroup n := by
  obtain ⟨α, rfl⟩ := exists_eq_permMatrix hA
  obtain ⟨β, rfl⟩ := exists_eq_permMatrix hB
  rw [blockMatrix_permMatrix]
  exact permMatrix_mem_permGroup n _

/-- The block sum is multiplicative. -/
theorem blockMatrix_mul {p q n : ℕ} (h : p + q = n) (A A' : Matrix (Fin p) (Fin p) ℝ)
    (B B' : Matrix (Fin q) (Fin q) ℝ) :
    blockMatrix h (A * A') (B * B') = blockMatrix h A B * blockMatrix h A' B' := by
  simp only [MatrixGroupSpectrum.blockMatrix, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply]
  simp

/-- The block sum of identities is the identity. -/
theorem blockMatrix_one_one {p q n : ℕ} (h : p + q = n) :
    blockMatrix h (1 : Matrix (Fin p) (Fin p) ℝ) 1 = 1 := by
  unfold MatrixGroupSpectrum.blockMatrix
  rw [Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

/-- `A ↦ A ⊕ 1`, `Σₘ → Σₘ₊₁`. -/
def sumOne {m : ℕ} (A : permGroup m) : permGroup (m + 1) :=
  ⟨blockMatrix rfl A.1 1, blockMatrix_mem_permGroup rfl A.2 (Submonoid.one_mem _)⟩

/-- `1 ⊕ 1 = 1`. -/
theorem sumOne_one (m : ℕ) : sumOne (1 : permGroup m) = 1 :=
  Subtype.ext (blockMatrix_one_one _)

/-- `AB ⊕ 1 = (A ⊕ 1)(B ⊕ 1)`. -/
theorem sumOne_mul {m : ℕ} (A B : permGroup m) : sumOne (A * B) = sumOne A * sumOne B :=
  Subtype.ext (by
    change blockMatrix rfl (A.1 * B.1) 1 = blockMatrix rfl A.1 1 * blockMatrix rfl B.1 1
    rw [← blockMatrix_mul, Matrix.mul_one])

/-- The index map of the shuffle `ℝᵐ ⊕ ℝᵖ ⊕ ℝ ≅ ℝᵐ ⊕ ℝ ⊕ ℝᵖ` (`l = m + p`). -/
def tf (m l i : ℕ) : ℕ := if i < m then i else if i < l then i + 1 else m

/-- The inverse index map of that shuffle. -/
def tg (m l j : ℕ) : ℕ := if j < m then j else if j = m then l else j - 1

/-- The shuffle moving the coordinate `m` of `ℝˡ⁺¹` to the end. -/
def tau (m l : ℕ) (h : m ≤ l) : Equiv.Perm (Fin (l + 1)) :=
  mkPerm (l + 1) (tf m l) (tg m l) (fun i hi => by unfold tf; split_ifs <;> omega)
    (fun i hi => by unfold tg; split_ifs <;> omega)
    (fun i hi => by unfold tf tg; split_ifs <;> omega)
    (fun i hi => by unfold tf tg; split_ifs <;> omega)

/-- The index map of the rotation `ℝ ⊕ ℝᵖ ≅ ℝᵖ ⊕ ℝ`. -/
def rf (p i : ℕ) : ℕ := if i < p then i + 1 else 0

/-- The inverse index map of that rotation. -/
def rg (p j : ℕ) : ℕ := if j = 0 then p else j - 1

/-- The rotation `ℝ ⊕ ℝᵖ ≅ ℝᵖ ⊕ ℝ`. -/
def rot (p : ℕ) : Equiv.Perm (Fin (1 + p)) :=
  mkPerm (1 + p) (rf p) (rg p) (fun i hi => by unfold rf; split_ifs <;> omega)
    (fun i hi => by unfold rg; split_ifs <;> omega)
    (fun i hi => by by_cases h : i < p <;> simp [rf, rg, h] <;> omega)
    (fun i hi => by by_cases h : i = 0 <;> simp [rf, rg, h] <;> split_ifs <;> omega)

/-- The shuffle as an element of `Σₗ₊₁`. -/
def twist (m l : ℕ) (h : m ≤ l) : permGroup (l + 1) :=
  ⟨(tau m l h).permMatrix ℝ, permMatrix_mem_permGroup _ _⟩

/-- The shuffle is `1 ⊕ rot`. -/
theorem twist_eq_blockMatrix (m p l : ℕ) (h : m + p = l) :
    (twist m l (by omega)).1 = blockMatrix (show m + (1 + p) = l + 1 by omega)
      (1 : Matrix (Fin m) (Fin m) ℝ) ((rot p).permMatrix ℝ) := by
  change (tau m l _).permMatrix ℝ = _
  rw [← Matrix.permMatrix_one, blockMatrix_permMatrix]
  congr 1
  refine Equiv.ext fun i => Fin.ext ?_
  rw [permSum_val]
  simp only [tau, mkPerm, rot, Equiv.coe_fn_mk, tf, rf, Equiv.Perm.coe_one, id]
  split_ifs <;> omega

/-- The shuffle past nothing is the identity. -/
theorem twist_self (m : ℕ) : twist m m le_rfl = 1 := by
  refine Subtype.ext ?_
  change (tau m m le_rfl).permMatrix ℝ = 1
  rw [← Matrix.permMatrix_one]
  congr 1
  refine Equiv.ext fun i => Fin.ext ?_
  simp only [tau, mkPerm, Equiv.coe_fn_mk, tf, Equiv.Perm.coe_one, id]
  split_ifs <;> omega

/-- Concatenation of coordinates, read by index. -/
theorem append_apply {m p : ℕ} (a : Fin m → ℝ) (b : Fin p → ℝ) (i : Fin (m + p)) :
    Fin.append a b i = if h : (i : ℕ) < m then a ⟨i, h⟩ else b ⟨i - m, by omega⟩ := by
  split_ifs with h
  · exact Fin.append_left a b ⟨i, h⟩
  · have : i = Fin.natAdd m ⟨i - m, by omega⟩ := Fin.ext (by simp; omega)
    rw [show Fin.append a b i = Fin.append a b (Fin.natAdd m ⟨i - m, by omega⟩) from
      congrArg _ this, Fin.append_right]

/-- The rotation exchanges the two blocks of a concatenation. -/
theorem append_rot {p : ℕ} (s : Fin 1 → ℝ) (v : Fin p → ℝ) :
    Fin.append s v ∘ rot p = Fin.append v s ∘ Fin.cast (Nat.add_comm 1 p) := by
  funext i
  simp only [Function.comp_apply, append_apply, rot, mkPerm, Equiv.coe_fn_mk, Fin.val_cast, rf]
  split_ifs <;> first
    | omega
    | exact congrArg _ (Fin.ext (by first | omega | (simp only <;> omega)))

/-- The structure maps of a `D`-spectrum see the sphere coordinate only up to `Fin.cast`. -/
theorem σ_cast {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}
    (X : MatrixGroupSpectrum.{u} ℝ G) {n j j' k : ℕ} (e : j = j') (h : n + j = k)
    (h' : n + j' = k) (x : X.X n) (z : Fin j' → ℝ) :
    X.σ n j k h x (OnePoint.some (z ∘ Fin.cast e)) = X.σ n j' k h' x (OnePoint.some z) := by
  subst e
  rfl

/-- Two maps of `D`-spectra with the same levels are equal. -/
theorem hom_ext {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}
    {X Y : MatrixGroupSpectrum.{u} ℝ G} {φ ψ : X ⟶ Y} (h : ∀ q, φ.f q = ψ.f q) : φ = ψ := by
  obtain ⟨f, _, _, _, _⟩ := φ
  obtain ⟨g, _, _, _, _⟩ := ψ
  obtain rfl : f = g := funext h
  rfl

/-- The identity matrix acts trivially on `(ℝᵖ)⁺`. -/
theorem map_one_mulVec (p : ℕ) (v : OnePoint (Fin p → ℝ)) :
    OnePoint.map (1 : Matrix (Fin p) (Fin p) ℝ).mulVec v = v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v => simp [Matrix.one_mulVec]

/-- The group element `A ⊕ B` of `Σₙ`. -/
def blk {p q n : ℕ} (h : p + q = n) (A : permGroup p) (B : permGroup q) : permGroup n :=
  ⟨blockMatrix h A.1 B.1, blockMatrix_mem_permGroup h A.2 B.2⟩

/-- The identity matrix is the permutation matrix of the identity. -/
theorem one_eq_permMatrix (q : ℕ) :
    (1 : Matrix (Fin q) (Fin q) ℝ) = (1 : Equiv.Perm (Fin q)).permMatrix ℝ :=
  Matrix.permMatrix_one.symm

/-- Shuffles compose: moving past `m` and then past `p` is moving past `m + p`. -/
theorem twist_assoc (n m p k l : ℕ) (h₁ : n + m = k) (h₂ : k + p = l) :
    twist k l (by omega) * blk (show k + 1 + p = l + 1 by omega) (twist n k (by omega)) 1 =
      twist n l (by omega) := by
  refine Subtype.ext ?_
  change (tau k l _).permMatrix ℝ * blockMatrix _ ((tau n k _).permMatrix ℝ) 1 =
    (tau n l _).permMatrix ℝ
  rw [one_eq_permMatrix, blockMatrix_permMatrix, ← Matrix.permMatrix_mul]
  congr 1
  refine Equiv.ext fun i => Fin.ext ?_
  simp only [Equiv.Perm.mul_apply, permSum_val, tau, mkPerm, Equiv.coe_fn_mk, tf,
    Equiv.Perm.coe_one, id]
  split_ifs <;> omega

/-- The shuffle intertwines `(A ⊕ 1) ⊕ B` with `(A ⊕ B) ⊕ 1`. -/
theorem twist_equivariant (m p l : ℕ) (h : m + p = l) (A : permGroup m) (B : permGroup p)
    (C : permGroup l) (hC : C.1 = blockMatrix h A.1 B.1) :
    twist m l (by omega) * blk (show m + 1 + p = l + 1 by omega) (sumOne A) B =
      sumOne C * twist m l (by omega) := by
  obtain ⟨α, hα⟩ := exists_eq_permMatrix A.2
  obtain ⟨β, hβ⟩ := exists_eq_permMatrix B.2
  refine Subtype.ext ?_
  change (tau m l _).permMatrix ℝ * blockMatrix _ (blockMatrix rfl A.1 1) B.1 =
    blockMatrix rfl C.1 1 * (tau m l _).permMatrix ℝ
  rw [hC, hα, hβ, one_eq_permMatrix, blockMatrix_permMatrix, blockMatrix_permMatrix,
    blockMatrix_permMatrix, blockMatrix_permMatrix, ← Matrix.permMatrix_mul,
    ← Matrix.permMatrix_mul]
  congr 1
  refine Equiv.ext fun i => Fin.ext ?_
  have hα' : ∀ j, (α j : ℕ) < m := fun j => (α j).2
  have hβ' : ∀ j, (β j : ℕ) < p := fun j => (β j).2
  simp only [Equiv.Perm.mul_apply, permSum_val, tau, mkPerm, Equiv.coe_fn_mk, tf,
    Equiv.Perm.coe_one, id]
  rcases Nat.lt_or_ge (i : ℕ) m with h1 | h1
  · simp [h1, show (i : ℕ) < l by omega, show (i : ℕ) < m + 1 by omega, hα']
  rcases Nat.lt_or_ge (i : ℕ) l with h2 | h2
  · have := hβ' ⟨i - m, by omega⟩
    simp [h2, show ¬ (i : ℕ) < m by omega, show ¬ (i : ℕ) + 1 < m + 1 by omega]
    split <;> omega
  · have hi : (i : ℕ) = l := by omega
    simp [hi, show ¬ l < m by omega, show m < m + 1 by omega]

/-- `Σₘ` is finite (so discrete in its matrix topology). -/
local instance (m : ℕ) : Finite (permGroup m) :=
  Finite.of_surjective (fun x : Equiv.Perm (Fin m) => (⟨_, ⟨x, rfl⟩⟩ : permGroup m))
    fun A => by obtain ⟨x, hx⟩ := A.2; exact ⟨x, Subtype.ext hx⟩

/-- The level `(RX)ₘ = ΩXₘ₊₁`: based maps `S¹ → Xₘ₊₁`. -/
abbrev LoopLevel (X : MatrixGroupSpectrum.{u} ℝ permGroup) (m : ℕ) : Type u :=
  ContinuousMap.BasedMap (∞ : OnePoint (Fin 1 → ℝ)) (X.base (m + 1))

section RSpec

variable (X : MatrixGroupSpectrum.{u} ℝ permGroup)

/-- The action `(A·ω)(s) = (A ⊕ 1)·ω(s)` of `Σₘ` on `ΩXₘ₊₁`. -/
def loopAct (m : ℕ) (A : permGroup m) (ω : LoopLevel X m) : LoopLevel X m :=
  ⟨⟨fun s => X.act (m + 1) (sumOne A) (ω.1 s),
    (X.continuous_act _).comp (continuous_const.prodMk ω.1.continuous)⟩, by
    change X.act _ _ (ω.1 ∞) = _
    rw [ω.2, X.act_base]⟩

/-- The action on loops is continuous. -/
theorem continuous_loopAct (m : ℕ) :
    Continuous fun q : permGroup m × LoopLevel X m => loopAct X m q.1 q.2 := by
  refine continuous_induced_rng.2 (ContinuousMap.curry ⟨fun r : (permGroup m × LoopLevel X m) ×
    OnePoint (Fin 1 → ℝ) => X.act (m + 1) (sumOne r.1.1) (r.1.2.1 r.2), ?_⟩).continuous
  exact (X.continuous_act _).comp (((continuous_of_discreteTopology (f := sumOne)).comp
    (continuous_fst.comp continuous_fst)).prodMk (continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))

/-- The structure maps `(ω, v) ↦ (s ↦ τ · σ(ω s, v))` of `RX`. -/
def loopσ (m p l : ℕ) (h : m + p = l) (ω : LoopLevel X m) (v : OnePoint (Fin p → ℝ)) :
    LoopLevel X l :=
  ⟨⟨fun s => X.act (l + 1) (twist m l (by omega)) (X.σ (m + 1) p (l + 1) (by omega) (ω.1 s) v),
    by exact (X.continuous_act (l + 1)).comp (continuous_const.prodMk
      ((X.continuous_σ (m + 1) p (l + 1) _).comp (ω.1.continuous.prodMk continuous_const)))⟩, by
    change X.act _ _ (X.σ _ _ _ _ (ω.1 ∞) v) = _
    rw [ω.2, X.σ_base, X.act_base]⟩

/-- The structure maps of `RX` are continuous. -/
theorem continuous_loopσ (m p l : ℕ) (h : m + p = l) :
    Continuous fun q : LoopLevel X m × OnePoint (Fin p → ℝ) => loopσ X m p l h q.1 q.2 := by
  refine continuous_induced_rng.2 (ContinuousMap.curry ⟨fun r : (LoopLevel X m ×
    OnePoint (Fin p → ℝ)) × OnePoint (Fin 1 → ℝ) => X.act (l + 1) (twist m l (by omega))
      (X.σ (m + 1) p (l + 1) (by omega) (r.1.1.1 r.2) r.1.2), ?_⟩).continuous
  exact (X.continuous_act _).comp (continuous_const.prodMk ((X.continuous_σ _ _ _ _).comp
    ((continuous_eval.comp ((continuous_subtype_val.comp
      (continuous_fst.comp continuous_fst)).prodMk
      continuous_snd)).prodMk (continuous_snd.comp continuous_fst))))

/-- The symmetric spectrum `RX`, `(RX)ₘ = ΩXₘ₊₁`. -/
def rSpec : MatrixGroupSpectrum.{u} ℝ permGroup where
  X := LoopLevel X
  base m := ⟨ContinuousMap.const _ (X.base (m + 1)), rfl⟩
  act := loopAct X
  «σ» := loopσ X
  act_one m ω := Subtype.ext (ContinuousMap.ext fun s => by
    change X.act _ (sumOne 1) _ = _
    rw [sumOne_one, X.act_one])
  act_mul m A B ω := Subtype.ext (ContinuousMap.ext fun s => by
    change X.act _ (sumOne (A * B)) _ = X.act _ (sumOne A) (X.act _ (sumOne B) _)
    rw [sumOne_mul, X.act_mul])
  act_base m A := Subtype.ext (ContinuousMap.ext fun s => X.act_base _ _)
  continuous_act m := continuous_loopAct X m
  continuous_σ m p l h := continuous_loopσ X m p l h
  σ_base m p l h v := Subtype.ext (ContinuousMap.ext fun s => by
    change X.act _ _ (X.σ _ _ _ _ (X.base (m + 1)) v) = X.base (l + 1)
    rw [X.σ_base, X.act_base])
  σ_infty m p l h ω := Subtype.ext (ContinuousMap.ext fun s => by
    change X.act _ _ (X.σ _ _ _ _ _ ∞) = X.base (l + 1)
    rw [X.σ_infty, X.act_base])
  σ_zero m ω := Subtype.ext (ContinuousMap.ext fun s => by
    change X.act _ (twist m m _) (X.σ (m + 1) 0 (m + 1) _ (ω.1 s) _) = ω.1 s
    rw [twist_self, X.act_one]
    exact X.σ_zero (m + 1) (ω.1 s))
  σ_assoc n m p k l h₁ h₂ ω a b := Subtype.ext (ContinuousMap.ext fun s => by
    change X.act (l + 1) (twist k l _) (X.σ (k + 1) p (l + 1) _ (X.act (k + 1) (twist n k _)
      (X.σ (n + 1) m (k + 1) _ (ω.1 s) a)) b) = X.act (l + 1) (twist n l _)
        (X.σ (n + 1) (m + p) (l + 1) _ (ω.1 s) (Fin.append a b : Fin (m + p) → ℝ))
    have e := X.σ_equivariant (k + 1) p (l + 1) (by omega) (twist n k (by omega)) 1
      (blk (by omega) (twist n k (by omega)) 1) rfl (X.σ (n + 1) m (k + 1) (by omega) (ω.1 s) a)
      (b : OnePoint (Fin p → ℝ))
    simp only [OneMemClass.coe_one, map_one_mulVec] at e
    rw [e, ← X.act_mul, X.σ_assoc, twist_assoc n m p k l h₁ h₂])
  σ_equivariant m p l h A B C hC ω v := Subtype.ext (ContinuousMap.ext fun s => by
    change X.act (l + 1) (twist m l _) (X.σ (m + 1) p (l + 1) _ (X.act (m + 1) (sumOne A) (ω.1 s))
      (OnePoint.map (B : Matrix (Fin p) (Fin p) ℝ).mulVec v)) = X.act (l + 1) (sumOne C)
        (X.act (l + 1) (twist m l _) (X.σ (m + 1) p (l + 1) _ (ω.1 s) v))
    rw [X.σ_equivariant (m + 1) p (l + 1) (by omega) (sumOne A) B (blk (by omega) (sumOne A) B)
      rfl, ← X.act_mul, ← X.act_mul, twist_equivariant m p l h A B C hC])

/-- The adjoint structure map `Xₘ → ΩXₘ₊₁`, `x ↦ (s ↦ σ(x, s))`. -/
def adjointLoop (m : ℕ) : C(X.X m, LoopLevel X m) :=
  ⟨fun x => ⟨ContinuousMap.curry ⟨fun p : X.X m × OnePoint (Fin 1 → ℝ) =>
    X.σ m 1 (m + 1) rfl p.1 p.2, X.continuous_σ m 1 _ rfl⟩ x, X.σ_infty m 1 _ rfl x⟩,
    (ContinuousMap.curry _).continuous.subtype_mk _⟩

/-- The map of symmetric spectra `X → RX` given by the adjoint structure maps. -/
def lambdaStarHom : X ⟶ rSpec X where
  f m x := adjointLoop X m x
  continuous_f m := (adjointLoop X m).continuous
  f_base m := Subtype.ext (ContinuousMap.ext fun s => X.σ_base m 1 _ rfl s)
  f_act m A x := Subtype.ext (ContinuousMap.ext fun s => by
    change X.σ m 1 (m + 1) rfl (X.act m A x) s = X.act (m + 1) (sumOne A) (X.σ m 1 (m + 1) rfl x s)
    have e := X.σ_equivariant m 1 (m + 1) rfl A 1 (sumOne A) rfl x s
    simpa only [OneMemClass.coe_one, map_one_mulVec] using e)
  f_σ m p l h x v := Subtype.ext (ContinuousMap.ext fun s => by
    change X.σ l 1 (l + 1) rfl (X.σ m p l h x v) s = X.act (l + 1) (twist m l (by omega))
      (X.σ (m + 1) p (l + 1) (by omega) (X.σ m 1 (m + 1) rfl x s) v)
    induction v using OnePoint.rec with
    | infty => simp only [X.σ_infty, X.σ_base, X.act_base]
    | coe v =>
      induction s using OnePoint.rec with
      | infty => simp only [X.σ_infty, X.σ_base, X.act_base]
      | coe s =>
        rw [X.σ_assoc, X.σ_assoc]
        have e := X.σ_equivariant m (1 + p) (l + 1) (by omega) 1
          ⟨(rot p).permMatrix ℝ, permMatrix_mem_permGroup _ _⟩ (twist m l (by omega))
          (twist_eq_blockMatrix m p l h) x (Fin.append s v : Fin (1 + p) → ℝ)
        rw [X.act_one] at e
        rw [← e]
        simp only [OnePoint.map_some, Matrix.permMatrix_mulVec, append_rot]
        exact (σ_cast X _ _ _ x _).symm)

end RSpec

/-- `R` on maps, `ω ↦ f ∘ ω`. -/
def rMap {X Y : MatrixGroupSpectrum.{u} ℝ permGroup} (f : X ⟶ Y) : rSpec X ⟶ rSpec Y where
  f m ω := ⟨(⟨f.f (m + 1), f.continuous_f _⟩ : C(X.X (m + 1), Y.X (m + 1))).comp ω.1, by
    change f.f _ (ω.1 ∞) = _
    rw [ω.2, f.f_base]⟩
  continuous_f m :=
    ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _
  f_base m := Subtype.ext (ContinuousMap.ext fun s => f.f_base _)
  f_act m A ω := Subtype.ext (ContinuousMap.ext fun s => f.f_act _ _ _)
  f_σ m p l h ω v := Subtype.ext (ContinuousMap.ext fun s => by
    change f.f _ (X.act _ _ (X.σ _ _ _ _ _ _)) = Y.act _ _ (Y.σ _ _ _ _ _ _)
    rw [f.f_act, f.f_σ]
    rfl)

/-- The functor `R` on symmetric spectra. -/
def rFunctor : MatrixGroupSpectrum.{u} ℝ permGroup ⥤ MatrixGroupSpectrum.{u} ℝ permGroup where
  obj := rSpec
  map := rMap
  map_id _ := hom_ext fun _ => funext fun _ => rfl
  map_comp _ _ := hom_ext fun _ => funext fun _ => rfl

/-- The natural transformation `λ^* : 𝟭 → R`, the adjoint structure maps. -/
def lambdaStar : 𝟭 _ ⟶ rFunctor.{u} where
  app := lambdaStarHom
  naturality _ _ f := hom_ext fun m => funext fun x => Subtype.ext (ContinuousMap.ext fun s =>
    (f.f_σ m 1 (m + 1) rfl x s).symm)

/-- A map `X⁺ × Y⁺ → Z⁺` extending a continuous `f`, with `∞` absorbing, is continuous once
`f`-preimages of compact sets lie in products of closed compact sets. -/
theorem continuous_onePoint_prod {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {F : OnePoint X × OnePoint Y → OnePoint Z}
    {f : X × Y → Z} (hf : Continuous f)
    (hF : ∀ (x : X) (y : Y), F ((x : OnePoint X), (y : OnePoint Y)) = f (x, y))
    (hF₁ : ∀ y, F (∞, y) = ∞) (hF₂ : ∀ x, F (x, ∞) = ∞)
    (hK : ∀ K : Set Z, IsCompact K → ∃ K₁ : Set X, ∃ K₂ : Set Y,
      IsClosed K₁ ∧ IsCompact K₁ ∧ IsClosed K₂ ∧ IsCompact K₂ ∧
        ∀ x y, f (x, y) ∈ K → x ∈ K₁ ∧ y ∈ K₂) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, b⟩
  induction a using OnePoint.rec with
  | infty =>
    rw [ContinuousAt, hF₁, hasBasis_nhds_infty.tendsto_right_iff]
    rintro s ⟨-, hs⟩
    obtain ⟨K₁, K₂, hK₁c, hK₁k, -, -, hK⟩ := hK s hs
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (hasBasis_nhds_infty.mem_of_mem ⟨hK₁c, hK₁k⟩)]
    rintro ⟨a', b'⟩ ha
    induction a' using OnePoint.rec with
    | infty => exact Or.inr (hF₁ b')
    | coe x =>
      induction b' using OnePoint.rec with
      | infty => exact Or.inr (hF₂ _)
      | coe y =>
        refine Or.inl ⟨f (x, y), fun h => ?_, (hF x y).symm⟩
        rcases ha with ⟨x', hx', hxx⟩ | ha
        · exact hx' (by rw [OnePoint.coe_injective hxx]; exact (hK x y h).1)
        · exact OnePoint.coe_ne_infty x ha
  | coe x =>
    induction b using OnePoint.rec with
    | infty =>
      rw [ContinuousAt, hF₂, hasBasis_nhds_infty.tendsto_right_iff]
      rintro s ⟨-, hs⟩
      obtain ⟨K₁, K₂, -, -, hK₂c, hK₂k, hK⟩ := hK s hs
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hasBasis_nhds_infty.mem_of_mem ⟨hK₂c, hK₂k⟩)]
      rintro ⟨a', b'⟩ hb
      induction a' using OnePoint.rec with
      | infty => exact Or.inr (hF₁ b')
      | coe x' =>
        induction b' using OnePoint.rec with
        | infty => exact Or.inr (hF₂ _)
        | coe y =>
          refine Or.inl ⟨f (x', y), fun h => ?_, (hF x' y).symm⟩
          rcases hb with ⟨y', hy', hyy⟩ | hb
          · exact hy' (by rw [OnePoint.coe_injective hyy]; exact (hK x' y h).2)
          · exact OnePoint.coe_ne_infty y hb
    | coe y =>
      have he : IsOpenEmbedding (Prod.map ((↑) : X → OnePoint X) ((↑) : Y → OnePoint Y)) :=
        isOpenEmbedding_coe.prodMap isOpenEmbedding_coe
      have hc : ContinuousAt (F ∘ Prod.map ((↑) : X → OnePoint X) ((↑) : Y → OnePoint Y))
          (x, y) := by
        have : F ∘ Prod.map ((↑) : X → OnePoint X) ((↑) : Y → OnePoint Y) =
            ((↑) : Z → OnePoint Z) ∘ f := funext fun p => hF p.1 p.2
        rw [this]
        exact (continuous_coe.comp hf).continuousAt
      exact (he.continuousAt_iff (x := (x, y))).1 hc

/-- Concatenation `Sʲ ∧ Sᵐ → Sˡ` (`j + m = l`), `(v, w) ↦ (v, w)`, `Sʲ = (ℝʲ)⁺`. -/
def cat (j m l : ℕ) (h : j + m = l) :
    OnePoint (Fin j → ℝ) → OnePoint (Fin m → ℝ) → OnePoint (Fin l → ℝ)
  | OnePoint.some v, OnePoint.some w => OnePoint.some (Fin.append v w ∘ Fin.cast h.symm)
  | _, _ => ∞

/-- Concatenation of spheres is jointly continuous. -/
theorem continuous_cat (j m l : ℕ) (h : j + m = l) :
    Continuous fun p : OnePoint (Fin j → ℝ) × OnePoint (Fin m → ℝ) => cat j m l h p.1 p.2 := by
  refine continuous_onePoint_prod
    (f := fun p : (Fin j → ℝ) × (Fin m → ℝ) => Fin.append p.1 p.2 ∘ Fin.cast h.symm) ?_
    (fun _ _ => rfl) (fun y => by cases y <;> rfl) (fun x => by cases x <;> rfl) fun K hK => ?_
  · exact continuous_pi fun i => (continuous_apply _).comp (Fin.continuous_append j m)
  · have c₁ : Continuous fun y : Fin l → ℝ => fun i : Fin j => y (Fin.cast h (Fin.castAdd m i)) :=
      continuous_pi fun i => continuous_apply _
    have c₂ : Continuous fun y : Fin l → ℝ => fun i : Fin m => y (Fin.cast h (Fin.natAdd j i)) :=
      continuous_pi fun i => continuous_apply _
    refine ⟨_, _, (hK.image c₁).isClosed, hK.image c₁, (hK.image c₂).isClosed, hK.image c₂,
      fun x z hxz => ⟨⟨_, hxz, ?_⟩, ⟨_, hxz, ?_⟩⟩⟩
    · ext i
      simp
    · ext i
      simp

/-- The index bookkeeping of concatenations, by coordinates. -/
theorem append_cast_apply {j m l : ℕ} (h : l = j + m) (v : Fin j → ℝ) (w : Fin m → ℝ)
    (i : Fin l) : (Fin.append v w ∘ Fin.cast h) i =
      if hi : (i : ℕ) < j then v ⟨i, hi⟩ else w ⟨i - j, by omega⟩ := by
  simp only [Function.comp_apply, append_apply, Fin.val_cast]

/-- Concatenation is associative. -/
theorem append_cast_assoc {j m p l₁ l₂ : ℕ} (e₁ : l₁ = j + m) (e₂ : l₂ = l₁ + p)
    (e₃ : l₂ = j + (m + p)) (v : Fin j → ℝ) (a : Fin m → ℝ) (b : Fin p → ℝ) :
    Fin.append (Fin.append v a ∘ Fin.cast e₁) b ∘ Fin.cast e₂ =
      Fin.append v (Fin.append a b) ∘ Fin.cast e₃ := by
  subst e₁ e₂
  funext i
  simp [Fin.append_assoc]

/-- The structure maps of a prespectrum see `σ(x, 0) = x` through `Fin.cast`. -/
theorem σ_nil (X : MatrixGroupSpectrum.{u} ℝ natGroup) {n j : ℕ} (hj : j = 0) (h : n + j = n)
    (x : X.X n) (z : Fin j → ℝ) : X.σ n j n h x (OnePoint.some z) = x := by
  subst hj
  rw [Subsingleton.elim z 0]
  exact X.σ_zero n x

/-- The underlying set of `Sᵏ ∧ S^{q-n}` (a point for `q < n`), `none` the basepoint. -/
def FLev (n k q : ℕ) : Type :=
  Option {_p : (Fin k → ℝ) × (Fin (q - n) → ℝ) // n ≤ q}

/-- The quotient map `(Sᵏ × S^{q-n}) ⊔ ∗ → Sᵏ ∧ S^{q-n}`. -/
def fproj (n k q : ℕ) :
    (OnePoint (Fin k → ℝ) × OnePoint (Fin (q - n) → ℝ)) ⊕ PUnit.{1} → FLev n k q
  | Sum.inl (OnePoint.some a, OnePoint.some v) =>
    if h : n ≤ q then Option.some ⟨(a, v), h⟩ else none
  | _ => none

/-- `Sᵏ ∧ S^{q-n}` carries the quotient topology. -/
scoped instance (n k q : ℕ) : TopologicalSpace (FLev n k q) :=
  TopologicalSpace.coinduced (fproj n k q) inferInstance

/-- `fproj` is a quotient map. -/
theorem isQuotientMap_fproj (n k q : ℕ) : IsQuotientMap (fproj n k q) where
  eq_coinduced := rfl
  surjective
    | none => ⟨Sum.inr PUnit.unit, rfl⟩
    | Option.some ⟨(a, v), h⟩ => ⟨Sum.inl (OnePoint.some a, OnePoint.some v), dif_pos h⟩

/-- `fproj` on a pair of finite points at a level `q ≥ n`. -/
theorem fproj_some {n k q : ℕ} (hq : n ≤ q) (a : Fin k → ℝ) (v : Fin (q - n) → ℝ) :
    fproj n k q (Sum.inl (OnePoint.some a, OnePoint.some v)) = Option.some ⟨(a, v), hq⟩ :=
  dif_pos hq

/-- Below level `n` the free prespectrum is a point. -/
theorem flev_eq_none {n k q : ℕ} (hq : ¬ n ≤ q) (x : FLev n k q) : x = none := by
  rcases x with _ | ⟨_, h⟩
  · rfl
  · exact absurd h hq

/-- The structure maps `(Sᵏ ∧ S^{q-n}) ∧ Sᵐ → Sᵏ ∧ S^{l-n}`. -/
def flevσ {n k : ℕ} (q m l : ℕ) (h : q + m = l) : FLev n k q → OnePoint (Fin m → ℝ) → FLev n k l
  | Option.some ⟨(a, v), hq⟩, OnePoint.some w =>
    Option.some ⟨(a, Fin.append v w ∘ Fin.cast (by omega : l - n = q - n + m)), by omega⟩
  | _, _ => none

/-- `flevσ` on representatives. -/
def fpreσ {n k : ℕ} (q m l : ℕ) (h : q + m = l) :
    (OnePoint (Fin k → ℝ) × OnePoint (Fin (q - n) → ℝ)) × OnePoint (Fin m → ℝ) →
      (OnePoint (Fin k → ℝ) × OnePoint (Fin (l - n) → ℝ)) ⊕ PUnit.{1} :=
  fun p => if hq : n ≤ q then Sum.inl (p.1.1, cat (q - n) m (l - n) (by omega) p.1.2 p.2)
    else Sum.inr PUnit.unit

/-- `fpreσ` is continuous. -/
theorem continuous_fpreσ {n k : ℕ} (q m l : ℕ) (h : q + m = l) :
    Continuous (fpreσ (n := n) (k := k) q m l h) := by
  unfold fpreσ
  split_ifs with hq
  · exact continuous_inl.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_cat (q - n) m (l - n) (by omega)).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  · exact continuous_const

/-- `flevσ` lifts along the quotient maps to `fpreσ`. -/
theorem flevσ_fproj {n k : ℕ} (q m l : ℕ) (h : q + m = l)
    (p : OnePoint (Fin k → ℝ) × OnePoint (Fin (q - n) → ℝ)) (w : OnePoint (Fin m → ℝ)) :
    flevσ q m l h (fproj n k q (Sum.inl p)) w = fproj n k l (fpreσ q m l h (p, w)) := by
  obtain ⟨a, x⟩ := p
  by_cases hq : n ≤ q
  · have hp : fpreσ q m l h ((a, x), w) =
        Sum.inl (a, cat (q - n) m (l - n) (by omega) x w) := dif_pos hq
    rw [hp]
    induction a using OnePoint.rec with
    | infty => rfl
    | coe a =>
      induction x using OnePoint.rec with
      | infty => rfl
      | coe v =>
        rw [fproj_some hq]
        induction w using OnePoint.rec with
        | infty => rfl
        | coe w => exact (fproj_some (by omega) a _).symm
  · have hp : fpreσ q m l h ((a, x), w) = Sum.inr PUnit.unit := dif_neg hq
    rw [flev_eq_none hq (fproj n k q _), hp]
    rfl

/-- The structure maps of the free prespectrum are continuous. -/
theorem continuous_flevσ {n k : ℕ} (q m l : ℕ) (h : q + m = l) :
    Continuous fun p : FLev n k q × OnePoint (Fin m → ℝ) => flevσ q m l h p.1 p.2 := by
  refine (isQuotientMap_fproj n k q).continuous_lift_prod_left ?_
  have he : (fun p : ((OnePoint (Fin k → ℝ) × OnePoint (Fin (q - n) → ℝ)) ⊕ PUnit.{1}) ×
      OnePoint (Fin m → ℝ) => flevσ q m l h (fproj n k q p.1) p.2) =
      Sum.elim (fun p => fproj n k l (fpreσ q m l h p)) (fun _ => none) ∘
        Homeomorph.sumProdDistrib := by
    funext ⟨p, w⟩
    rcases p with p | _
    · exact flevσ_fproj q m l h p w
    · rfl
  rw [he]
  exact (((isQuotientMap_fproj n k l).continuous.comp (continuous_fpreσ q m l h)).sumElim
    continuous_const).comp Homeomorph.sumProdDistrib.continuous

/-- The prespectrum `F_n Sᵏ`. -/
def freeSphereObj (n k : ℕ) : MatrixGroupSpectrum.{0} ℝ natGroup where
  X q := FLev n k q
  base _ := none
  act _ _ x := x
  «σ» := flevσ
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ q m l h := continuous_flevσ q m l h
  σ_base _ _ _ _ v := by cases v <;> rfl
  σ_infty _ _ _ _ x := by rcases x with _ | ⟨⟨a, v⟩, hq⟩ <;> rfl
  σ_zero q x := by
    rcases x with _ | ⟨⟨a, v⟩, hq⟩
    · rfl
    · exact congrArg Option.some (Subtype.ext (Prod.ext rfl (funext fun i =>
        (append_cast_apply _ v _ i).trans (dif_pos i.2))))
  σ_assoc q m p k' l h₁ h₂ x a b := by
    rcases x with _ | ⟨⟨c, v⟩, hq⟩
    · rfl
    · exact congrArg Option.some (Subtype.ext (Prod.ext rfl
        (append_cast_assoc (j := q - n) (l₁ := k' - n) (l₂ := l - n) _ _ _ v a b)))
  σ_equivariant q m l h B₁ B C hC x v := by
    have hB : (B : Matrix (Fin m) (Fin m) ℝ) = 1 := Submonoid.mem_bot.1 B.2
    rw [hB, map_one_mulVec]

/-- The unit `Sᵏ → (F_n Sᵏ)ₙ`, `a ↦ (a, 0)`. -/
def fUnit (n k : ℕ) (x : OnePoint (Fin k → ℝ)) : FLev n k n :=
  fproj n k n (Sum.inl (x, OnePoint.some 0))

/-- The unit as a continuous map into level `n` of `F_n Sᵏ`. -/
def fUnitMap (n k : ℕ) : C(OnePoint (Fin k → ℝ), (freeSphereObj n k).X n) :=
  ⟨fUnit n k, (isQuotientMap_fproj n k n).continuous.comp
    (continuous_inl.comp (continuous_id.prodMk continuous_const))⟩

/-- The extension `(a, v) ↦ σ(g a, v)` of a based map `g : Sᵏ → Yₙ`. -/
def fextLev {n k : ℕ} (Y : MatrixGroupSpectrum.{0} ℝ natGroup) (g : OnePoint (Fin k → ℝ) → Y.X n)
    (q : ℕ) : FLev n k q → Y.X q
  | none => Y.base q
  | Option.some ⟨(a, v), hq⟩ =>
    Y.σ n (q - n) q (by omega) (g (OnePoint.some a)) (OnePoint.some v)

/-- The extension is continuous at every level. -/
theorem continuous_fextLev {n k : ℕ} (Y : MatrixGroupSpectrum.{0} ℝ natGroup)
    {g : OnePoint (Fin k → ℝ) → Y.X n} (hg : Continuous g) (hg0 : g ∞ = Y.base n) (q : ℕ) :
    Continuous (fextLev Y g q) := by
  refine (isQuotientMap_fproj n k q).continuous_iff.2 ?_
  by_cases hq : n ≤ q
  · have he : fextLev Y g q ∘ fproj n k q = Sum.elim
        (fun p => Y.σ n (q - n) q (by omega) (g p.1) p.2) (fun _ => Y.base q) := by
      funext p
      rcases p with ⟨a, x⟩ | _
      · induction a using OnePoint.rec with
        | infty =>
          change Y.base q = Y.σ n (q - n) q _ (g ∞) x
          rw [hg0, Y.σ_base]
        | coe a =>
          induction x using OnePoint.rec with
          | infty => exact (Y.σ_infty _ _ _ _ _).symm
          | coe v =>
            simp only [Function.comp_apply, fproj_some hq]
            rfl
      · rfl
    rw [he]
    exact ((Y.continuous_σ _ _ _ _).comp
      ((hg.comp continuous_fst).prodMk continuous_snd)).sumElim continuous_const
  · have he : fextLev Y g q ∘ fproj n k q = fun _ => Y.base q := by
      funext p
      simp only [Function.comp_apply, flev_eq_none hq (fproj n k q p)]
      rfl
    rw [he]
    exact continuous_const

/-- The prespectrum map `F_n Sᵏ → Y` adjoint to a based `g : Sᵏ → Yₙ`. -/
def fextHom {n k : ℕ} (Y : MatrixGroupSpectrum.{0} ℝ natGroup)
    {g : OnePoint (Fin k → ℝ) → Y.X n} (hg : Continuous g) (hg0 : g ∞ = Y.base n) :
    freeSphereObj n k ⟶ Y :=
  ⟨fextLev Y g, continuous_fextLev Y hg hg0, fun _ => rfl, fun q B x => by
      have hB : B = 1 := Subtype.ext (Submonoid.mem_bot.1 B.2)
      rw [hB, Y.act_one]
      rfl,
    fun q m l h x v => by
      rcases x with _ | ⟨⟨a, u⟩, hq⟩
      · exact (Y.σ_base _ _ _ _ _).symm
      · induction v using OnePoint.rec with
        | infty => exact (Y.σ_infty _ _ _ _ _).symm
        | coe w =>
          change Y.σ n (l - n) l _ (g (OnePoint.some a))
              (OnePoint.some (Fin.append u w ∘ Fin.cast _)) =
            Y.σ q m l h (Y.σ n (q - n) q _ (g (OnePoint.some a)) (OnePoint.some u))
              (OnePoint.some w)
          rw [Y.σ_assoc]
          exact σ_cast Y _ _ _ _ (Fin.append u w)⟩

/-- The extension of `g` restricts to `g` along the unit. -/
theorem fextHom_unit {n k : ℕ} (Y : MatrixGroupSpectrum.{0} ℝ natGroup)
    (g : C(OnePoint (Fin k → ℝ), Y.X n)) (hg : g ∞ = Y.base n) (v : OnePoint (Fin k → ℝ)) :
    (fextHom Y g.continuous hg).f n (fUnitMap n k v) = g v := by
  induction v using OnePoint.rec with
  | infty => exact hg.symm
  | coe a =>
    change fextLev _ g n (fproj n k n (Sum.inl (OnePoint.some a, OnePoint.some 0))) = g a
    rw [fproj_some le_rfl]
    exact σ_nil _ (Nat.sub_self n) _ _ 0

/-- A map out of `F_n Sᵏ` agreeing with `g` along the unit is the extension of `g`. -/
theorem fextHom_unique {n k : ℕ} {Y : MatrixGroupSpectrum.{0} ℝ natGroup}
    (g : C(OnePoint (Fin k → ℝ), Y.X n)) (hg : g ∞ = Y.base n) (φ : freeSphereObj n k ⟶ Y)
    (hφ : ∀ v, φ.f n (fUnitMap n k v) = g v) : φ = fextHom Y g.continuous hg :=
  hom_ext fun q => funext fun x => by
    rcases x with _ | ⟨⟨a, v⟩, hq⟩
    · exact φ.f_base q
    · have e : (Option.some ⟨(a, v), hq⟩ : FLev n k q) = (freeSphereObj n k).σ n (q - n) q
          (by omega) (fUnit n k (OnePoint.some a) : (freeSphereObj n k).X n)
          (OnePoint.some v) := by
        change _ = flevσ n (q - n) q (by omega)
          (fproj n k n (Sum.inl (OnePoint.some a, OnePoint.some 0)))
          (OnePoint.some v)
        rw [fproj_some le_rfl]
        refine congrArg Option.some (Subtype.ext (Prod.ext rfl (funext fun i => ?_)))
        simp only [append_cast_apply]
        rw [dif_neg (by omega)]
        exact congrArg v (Fin.ext (by simp))
      conv_lhs => rw [e]
      refine (φ.f_σ n (q - n) q _ _ _).trans ?_
      exact congrArg (fun z => Y.σ n (q - n) q (by omega) z (OnePoint.some v))
        (hφ (OnePoint.some a))

/-- The levels of `S⁰` concentrated in degree `0`: `S⁰ = {false, true}` at level `0` (`false` the
basepoint), a point at every level above. -/
abbrev PZ (n : ℕ) : Type := {b : Bool // n = 0 ∨ b = false}

/-- The basepoint of `PZ n`. -/
def pzBase (n : ℕ) : PZ n := ⟨false, Or.inr rfl⟩

/-- The structure maps of `S⁰` in degree `0`: `σ(x, v) = x` for `p = 0` and `v` finite, the
basepoint otherwise. -/
def pzσ (n p k : ℕ) (h : n + p = k) (x : PZ n) : OnePoint (Fin p → ℝ) → PZ k
  | OnePoint.some _ => if hp : p = 0 then ⟨x.1, x.2.imp (fun h0 => by omega) id⟩ else pzBase k
  | _ => pzBase k

/-- The structure maps of `S⁰` in degree `0` are continuous. -/
theorem continuous_pzσ (n p k : ℕ) (h : n + p = k) :
    Continuous fun q : PZ n × OnePoint (Fin p → ℝ) => pzσ n p k h q.1 q.2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact continuous_of_discreteTopology
  · have e : (fun q : PZ n × OnePoint (Fin p → ℝ) => pzσ n p k h q.1 q.2) =
        fun _ => pzBase k := by
      funext ⟨x, v⟩
      induction v using OnePoint.rec with
      | infty => rfl
      | coe w => exact dif_neg (by omega)
    rw [e]
    exact continuous_const

/-- The symmetric spectrum `S⁰` concentrated in degree `0`, with trivial actions. -/
def pointZero : MatrixGroupSpectrum.{0} ℝ permGroup where
  X := PZ
  base := pzBase
  act _ _ x := x
  «σ» := pzσ
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ := continuous_pzσ
  σ_base n p k h v := by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe w =>
      refine Subtype.ext ?_
      simp only [pzσ]
      split_ifs <;> rfl
  σ_infty _ _ _ _ _ := rfl
  σ_zero _ x := Subtype.ext (by simp [pzσ])
  σ_assoc n m p k l h₁ h₂ x a b := by
    refine Subtype.ext ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm <;> rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [pzσ]
    · simp [pzσ, pzBase, hp.ne']
    · simp [pzσ, pzBase, hm.ne']
    · simp [pzσ, pzBase, hm.ne', hp.ne']
  σ_equivariant _ _ _ _ _ _ _ _ _ v := by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe w => rfl

/-- Every level of `S⁰` concentrated in degree `0` is discrete. -/
theorem discreteTopology_pointZero (n : ℕ) : DiscreteTopology (pointZero.X n) :=
  inferInstanceAs (DiscreteTopology (PZ n))

/-- The finite point `true` of level `0` of `S⁰` in degree `0` is not the basepoint. -/
theorem pointZero_true_ne_base :
    (⟨true, Or.inl rfl⟩ : pointZero.X 0) ≠ pointZero.base 0 :=
  fun e => Bool.noConfusion (congrArg Subtype.val e)

end MatrixGroupSpectrum.LoopModels
