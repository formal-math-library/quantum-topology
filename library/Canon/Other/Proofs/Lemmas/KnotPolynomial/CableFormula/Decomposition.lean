import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.CutScalar
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Fusion
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Network
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.WeightTrace

/-!
# A decorated braid on a sum of irreducible modules

A braid acts on the power of a weight module. When the module is a sum of irreducible ones and the
permutation of the braid is a single cycle, the weighted trace of the braid with a decoration `X`
at the first position, `X` commuting with the lowering operator, is the sum over the dimensions `d`
of the multiplicity trace of `X` times the weighted trace of the braid on the irreducible module of
dimension `d`. The multiplicity trace is the trace of `X` on the weight space `d - 1` less that on
the weight space `d + 1`.

## Main results

* `Canon.CableFormula.decoratedTrace_eq_sum_weightTrace`
-/

noncomputable section

open Matrix Finset
open scoped Kronecker

namespace Canon.CableFormula

open QHolonomicity QHolonomicity.WeightModule

variable {K : Type*} [Field K] (A : Kˣ)

/-- The map of powers given by one map at every position. -/
def powerMap {ι κ : Type*} (n : ℕ) (g : Matrix ι κ K) : Matrix (Fin n → ι) (Fin n → κ) K :=
  of fun a b => ∏ i, g (a i) (b i)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem powerMap_mul {μ : Type*} [Fintype μ] (n : ℕ) (g : Matrix μ κ K) (h : Matrix κ ι K) :
    powerMap n (g * h) = powerMap n g * powerMap n h := by
  ext a b
  simp only [powerMap, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum, prod_mul_distrib]

omit [Fintype ι] in
theorem powerMap_one (n : ℕ) : powerMap n (1 : Matrix ι ι K) = 1 := by
  ext a b
  by_cases h : a = b
  · subst h; simp [powerMap]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [Matrix.one_apply_ne h]
    exact prod_eq_zero (mem_univ i) (Matrix.one_apply_ne hi)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem powerMap_succ (n : ℕ) (g : Matrix ι κ K) :
    powerMap (n + 1) g = (g ⊗ₖ powerMap n g).submatrix (Fin.consEquiv fun _ => ι).symm
      (Fin.consEquiv fun _ => κ).symm := by
  ext a b
  simp [powerMap, Fin.prod_univ_succ, Fin.tail]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem powerMap_two (n : ℕ) (g : Matrix ι κ K) :
    powerMap (n + 2) g = ((g ⊗ₖ g) ⊗ₖ powerMap n g).submatrix (consTwo n).symm
      (consTwo n).symm := by
  ext a b
  simp [powerMap, consTwo, Fin.prod_univ_succ, Fin.tail, mul_assoc]

/-- A map of modules at every position intertwines two-site maps that it intertwines. -/
theorem localMatrix_mul_powerMap {g : Matrix ι κ K} {B : Matrix (ι × ι) (ι × ι) K}
    {B' : Matrix (κ × κ) (κ × κ) K} (h : B * (g ⊗ₖ g) = (g ⊗ₖ g) * B') :
    ∀ {n : ℕ} (i : Fin n),
      localMatrix B i * powerMap (n + 1) g = powerMap (n + 1) g * localMatrix B' i
  | 0, i => i.elim0
  | n + 1, i => by
    cases i using Fin.cases with
    | zero =>
      rw [localMatrix_zero, localMatrix_zero, powerMap_two, submatrix_mul_equiv,
        submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul, h, Matrix.one_mul,
        Matrix.mul_one]
    | succ i =>
      rw [localMatrix_succ, localMatrix_succ, powerMap_succ, submatrix_mul_equiv,
        submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul,
        localMatrix_mul_powerMap h i, Matrix.one_mul, Matrix.mul_one]

/-- A map of modules intertwines the crossings. -/
theorem crossingMatrix_mul_kronecker {M : WeightModule K ι} {N : WeightModule K κ}
    {g : Matrix ι κ K} (hg : IsHom N M g) (pos : Bool) :
    crossingMatrix A pos M * (g ⊗ₖ g) = (g ⊗ₖ g) * crossingMatrix A pos N := by
  have key : ∀ (u l : κ) (u' l' : ι),
      ∑ x, ∑ y, g x u * g y l * braiding A pos M M x y u' l' =
        ∑ x, ∑ y, g u' x * g l' y * braiding A pos N N u l x y := by
    intro u l u' l'
    calc ∑ x, ∑ y, g x u * g y l * braiding A pos M M x y u' l'
        = ∑ y, g y l * ∑ x, g x u * braiding A pos M M x y u' l' := by
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun x _ => by ring
      _ = ∑ y, ∑ z, g u' z * (g y l * braiding A pos N M u y z l') := by
          refine sum_congr rfl fun y _ => ?_
          rw [sum_braiding_upper A pos hg M u y l' u', mul_sum]
          exact sum_congr rfl fun z _ => by ring
      _ = ∑ z, g u' z * ∑ y, g y l * braiding A pos N M u y z l' := by
          rw [sum_comm]
          exact sum_congr rfl fun z _ => (mul_sum _ _ _).symm
      _ = _ := by
          refine sum_congr rfl fun z _ => ?_
          rw [sum_braiding_lower A pos hg N u z l l', mul_sum]
          exact sum_congr rfl fun y _ => by ring
  refine Matrix.ext fun x y => ?_
  simp only [Matrix.mul_apply, kroneckerMap_apply, crossingMatrix, Matrix.of_apply,
    Fintype.sum_prod_type]
  cases pos
  · simp only [Bool.false_eq_true, if_false]
    rw [sum_comm]
    refine Eq.trans ?_ ((key y.1 y.2 x.2 x.1).trans ?_)
    · rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    · rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  · simp only [if_true]
    refine Eq.trans ?_ ((key y.2 y.1 x.1 x.2).trans ?_)
    · rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    · exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

variable {m : ℕ}

/-- The action of the letters of a braid on the power of a module. -/
def braidAction (M : WeightModule K ι) (w : List (Fin m × Bool)) :
    Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) K :=
  (w.map fun a => localMatrix (crossingMatrix A a.2 M) a.1).prod

/-- A map at the first position. -/
def headMap (m : ℕ) (X : Matrix ι ι K) : Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) K :=
  (X ⊗ₖ (1 : Matrix (Fin m → ι) (Fin m → ι) K)).submatrix (Fin.consEquiv fun _ => ι).symm
    (Fin.consEquiv fun _ => ι).symm

/-- The weights of the closing of all positions round the axis. -/
def closingMatrix (M : WeightModule K ι) (m : ℕ) :
    Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) K :=
  diagonal fun t => (((-A ^ 2) ^ (-∑ i, M.wt (t i)) : Kˣ) : K)

/-- The weighted trace of the closure of a braid with a decoration at the first position. -/
def decoratedTrace (M : WeightModule K ι) (w : List (Fin m × Bool)) (X : Matrix ι ι K) : K :=
  (closingMatrix A M m * braidAction A M w * headMap m X).trace

theorem braidAction_mul_powerMap {M : WeightModule K ι} {N : WeightModule K κ}
    {g : Matrix ι κ K} (hg : IsHom N M g) (w : List (Fin m × Bool)) :
    braidAction A M w * powerMap (m + 1) g = powerMap (m + 1) g * braidAction A N w := by
  induction w with
  | nil => simp [braidAction]
  | cons a v ih =>
    simp only [braidAction, List.map_cons, List.prod_cons] at ih ⊢
    rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
      localMatrix_mul_powerMap (crossingMatrix_mul_kronecker A hg a.2) a.1, Matrix.mul_assoc]

theorem closingMatrix_mul_powerMap {M : WeightModule K ι} {N : WeightModule K κ}
    {g : Matrix ι κ K} (hg : IsHom N M g) :
    closingMatrix A M m * powerMap (m + 1) g = powerMap (m + 1) g * closingMatrix A N m := by
  ext a b
  rw [closingMatrix, closingMatrix, diagonal_mul, mul_diagonal]
  by_cases h : powerMap (m + 1) g a b = 0
  · simp [h]
  rw [mul_comm]
  congr 4
  refine sum_congr rfl fun i _ => hg.1 _ _ fun h0 => h ?_
  exact prod_eq_zero (mem_univ i) h0

theorem headMap_mul_powerMap {g : Matrix ι κ K} {f : Matrix κ ι K} (hgf : g * f = 1)
    (X : Matrix ι ι K) :
    headMap m X * powerMap (m + 1) g = powerMap (m + 1) g * headMap m (f * X * g) := by
  rw [headMap, headMap, powerMap_succ, submatrix_mul_equiv, submatrix_mul_equiv,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hgf, Matrix.one_mul]

/-- The decorated trace depends only on the module up to isomorphism. -/
theorem decoratedTrace_conj {M : WeightModule K ι} {N : WeightModule K κ} {g : Matrix ι κ K}
    {f : Matrix κ ι K} (hg : IsHom N M g) (hgf : g * f = 1) (hfg : f * g = 1)
    (w : List (Fin m × Bool)) (X : Matrix ι ι K) :
    decoratedTrace A M w X = decoratedTrace A N w (f * X * g) := by
  have hP : powerMap (m + 1) g * powerMap (m + 1) f = 1 := by
    rw [← powerMap_mul, hgf, powerMap_one]
  have hP' : powerMap (m + 1) f * powerMap (m + 1) g = 1 := by
    rw [← powerMap_mul, hfg, powerMap_one]
  unfold decoratedTrace
  conv_lhs => rw [← Matrix.mul_one (_ * headMap m X), ← hP, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (headMap m X), headMap_mul_powerMap hgf, ← Matrix.mul_assoc,
    Matrix.mul_assoc (closingMatrix A M m), braidAction_mul_powerMap A hg, ← Matrix.mul_assoc,
    closingMatrix_mul_powerMap A hg, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hP', Matrix.one_mul]

/-- The trace of a map followed by a map at the first position. -/
theorem trace_mul_headMap (Y : Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) K) (Z : Matrix ι ι K) :
    (Y * headMap m Z).trace =
      ∑ x : Fin (m + 1) → ι, ∑ i, Y x (Function.update x 0 i) * Z i (x 0) := by
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective (fun i => Function.update x 0 i)
    (Function.update_injective x 0) _ _ (fun y hy => ?_) fun i => ?_).symm
  · simp only [headMap, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
    rw [if_neg, mul_zero, mul_zero]
    intro h
    refine hy ⟨y 0, funext fun q => ?_⟩
    cases q using Fin.cases with
    | zero => simp
    | succ q => simpa [Fin.tail] using (congrFun h q).symm
  · simp only [headMap, Matrix.submatrix_apply, kroneckerMap_apply]
    rw [show ((Fin.consEquiv fun _ => ι).symm (Function.update x 0 i)).2 =
        ((Fin.consEquiv fun _ => ι).symm x).2 from funext fun q => by
      simp [Fin.tail], Matrix.one_apply_eq, mul_one]
    simp

/-- The permutation of the positions of a braid, from the top labels to the bottom ones. -/
def letterPerm : List (Fin m × Bool) → Equiv.Perm (Fin (m + 1))
  | [] => 1
  | a :: v => letterPerm v * Equiv.swap a.1.castSucc a.1.succ

section Sum

variable {S : Type*} [Fintype S] [DecidableEq S] {μ : S → Type*} [∀ s, Fintype (μ s)]
  [∀ s, DecidableEq (μ s)] (L : ∀ s, WeightModule K (μ s))

theorem fst_eq_of_localMatrix_ne_zero {a : Fin m × Bool}
    {x y : Fin (m + 1) → Σ s, μ s}
    (h : localMatrix (crossingMatrix A a.2 (WeightModule.sum L)) a.1 x y ≠ 0) :
    ∀ q, (x q).1 = (y (Equiv.swap a.1.castSucc a.1.succ q)).1 := by
  simp only [localMatrix, Matrix.of_apply] at h
  split_ifs at h with hxy
  · simp only [crossingMatrix, Matrix.of_apply] at h
    have hs : (x a.1.castSucc).1 = (y a.1.succ).1 ∧ (x a.1.succ).1 = (y a.1.castSucc).1 := by
      by_contra hne
      obtain ⟨i, pos⟩ := a
      cases pos <;> simp only [Bool.false_eq_true, if_false, if_true] at h
      · refine h (((braiding_sum A false L L _ _ _ _ _ _ _ _).trans (dif_neg ?_)))
        exact fun hh => hne ⟨hh.2, hh.1⟩
      · exact h (((braiding_sum A true L L _ _ _ _ _ _ _ _).trans (dif_neg hne)))
    intro q
    rcases eq_or_ne q a.1.castSucc with rfl | h1
    · rw [Equiv.swap_apply_left]; exact hs.1
    rcases eq_or_ne q a.1.succ with rfl | h2
    · rw [Equiv.swap_apply_right]; exact hs.2
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hxy q h1 h2]
  · exact absurd rfl h

theorem fst_eq_of_braidAction_ne_zero : ∀ {w : List (Fin m × Bool)}
    {x y : Fin (m + 1) → Σ s, μ s}, braidAction A (WeightModule.sum L) w x y ≠ 0 →
      ∀ q, (x q).1 = (y (letterPerm w q)).1
  | [], x, y, h, q => by
    simp only [braidAction, List.map_nil, List.prod_nil] at h
    obtain rfl : x = y := by_contra fun hxy => h (Matrix.one_apply_ne hxy)
    rfl
  | a :: v, x, y, h, q => by
    simp only [braidAction, List.map_cons, List.prod_cons, Matrix.mul_apply] at h
    obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [fst_eq_of_localMatrix_ne_zero A L (left_ne_zero_of_mul hc) q,
      fst_eq_of_braidAction_ne_zero (right_ne_zero_of_mul hc) _]
    rfl

theorem localMatrix_crossingMatrix_sum (s : S) (a : Fin m × Bool) (x y : Fin (m + 1) → μ s) :
    localMatrix (crossingMatrix A a.2 (WeightModule.sum L)) a.1 (fun q => ⟨s, x q⟩)
        (fun q => ⟨s, y q⟩) =
      localMatrix (crossingMatrix A a.2 (L s)) a.1 x y := by
  simp only [localMatrix, Matrix.of_apply]
  refine if_congr (by simp) ?_ rfl
  obtain ⟨i, pos⟩ := a
  cases pos
  · simp only [crossingMatrix, Matrix.of_apply, Bool.false_eq_true, if_false]
    rw [braiding_sum A false L L s s s s]
    simp
  · simp only [crossingMatrix, Matrix.of_apply, if_true]
    rw [braiding_sum A true L L s s s s]
    simp

theorem braidAction_sum_apply (s : S) : ∀ (w : List (Fin m × Bool)) (x y : Fin (m + 1) → μ s),
    braidAction A (WeightModule.sum L) w (fun q => ⟨s, x q⟩) (fun q => ⟨s, y q⟩) =
      braidAction A (L s) w x y
  | [], x, y => by
    simp only [braidAction, List.map_nil, List.prod_nil, Matrix.one_apply]
    exact if_congr (by simp [funext_iff]) rfl rfl
  | a :: v, x, y => by
    simp only [braidAction, List.map_cons, List.prod_cons, Matrix.mul_apply]
    refine (Fintype.sum_of_injective (fun z q => (⟨s, z q⟩ : Σ s, μ s))
      (fun z z' h => funext fun q => sigma_mk_injective (i := s) (congrFun h q)) _ _ (fun c hc =>
          ?_)
      fun z => ?_).symm
    · by_contra h
      have hs := fst_eq_of_localMatrix_ne_zero A L (left_ne_zero_of_mul h)
      have : ∀ q, s = (c q).1 := fun q => by simpa using hs (Equiv.swap a.1.castSucc a.1.succ q)
      refine hc ⟨fun q => (this q).symm ▸ (c q).2, funext fun q => ?_⟩
      exact Sigma.ext (this q) (eqRec_heq _ _)
    · rw [localMatrix_crossingMatrix_sum]
      exact congrArg _ (braidAction_sum_apply s v z y).symm

/-- A decorated braid with cyclic permutation on a sum of modules, when each diagonal block of the
decoration is a scalar. -/
theorem decoratedTrace_sum {w : List (Fin m × Bool)}
    (hw : ∀ q, ∃ k : ℕ, ((letterPerm w) ^ k) 0 = q)
    (X : Matrix (Σ s, μ s) (Σ s, μ s) K) (c : S → K)
    (hX : ∀ s i j, X ⟨s, i⟩ ⟨s, j⟩ = if i = j then c s else 0) :
    decoratedTrace A (WeightModule.sum L) w X =
      ∑ s, c s * decoratedTrace A (L s) w (1 : Matrix (μ s) (μ s) K) := by
  set π := letterPerm w
  set N := WeightModule.sum L
  simp only [decoratedTrace, trace_mul_headMap, closingMatrix, diagonal_mul]
  have lab : ∀ (x : Fin (m + 1) → Σ s, μ s) i,
      braidAction A N w x (Function.update x 0 i) ≠ 0 →
        (∀ q, (x q).1 = (x 0).1) ∧ i.1 = (x 0).1 := by
    intro x i h
    have hF := fst_eq_of_braidAction_ne_zero A L h
    have step : ∀ k : ℕ, (∀ j < k, (π ^ (j + 1)) 0 ≠ 0) →
        (x ((π ^ k) 0)).1 = (x 0).1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        have := hF ((π ^ k) 0)
        rw [show π ((π ^ k) 0) = (π ^ (k + 1)) 0 by rw [pow_succ']; rfl,
          Function.update_of_ne (hk k (by omega))] at this
        rw [← this, ih fun j hj => hk j (by omega)]
    have hper : ∃ j, (π ^ (j + 1)) 0 = 0 :=
      ⟨orderOf π - 1, by rw [Nat.sub_add_cancel (orderOf_pos π), pow_orderOf_eq_one]; rfl⟩
    classical
    set T := Nat.find hper
    have hT : ∀ k ≤ T, (x ((π ^ k) 0)).1 = (x 0).1 :=
      fun k hk => step k fun j hj => Nat.find_min hper (by omega : j < T)
    have hper' : ∀ k, (π ^ k) 0 = (π ^ (k % (T + 1))) 0 := by
      intro k
      conv_lhs => rw [← Nat.mod_add_div k (T + 1), pow_add, Equiv.Perm.mul_apply, pow_mul]
      congr 1
      induction k / (T + 1) with
      | zero => rfl
      | succ j ih => rw [pow_succ, Equiv.Perm.mul_apply, Nat.find_spec hper, ih]
    refine ⟨fun q => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := hw q
      rw [hper' k]
      exact hT _ (Nat.lt_succ_iff.1 (Nat.mod_lt _ (by omega)))
    · have := hF ((π ^ T) 0)
      rw [show π ((π ^ T) 0) = (π ^ (T + 1)) 0 by rw [pow_succ']; rfl, Nat.find_spec hper,
        Function.update_self] at this
      rw [← this, hT T le_rfl]
  let f : ∀ x : Fin (m + 1) → Σ s, μ s, (Σ s, μ s) → K := fun x i =>
    (((-A ^ 2) ^ (-∑ q, N.wt (x q)) : Kˣ) : K) *
      braidAction A N w x (Function.update x 0 i) * X i (x 0)
  change ∑ x, ∑ i, f x i = _
  rw [← Fintype.sum_prod_type']
  let e : (Σ s, (Fin (m + 1) → μ s) × μ s) → (Fin (m + 1) → Σ s, μ s) × (Σ s, μ s) :=
    fun z => (fun q => ⟨z.1, z.2.1 q⟩, ⟨z.1, z.2.2⟩)
  have he : Function.Injective e := by
    rintro ⟨s, x, i⟩ ⟨t, y, j⟩ h
    obtain rfl : s = t := congrArg (fun p => p.2.1) h
    have hx : x = y := funext fun q => sigma_mk_injective (congrFun (congrArg Prod.fst h) q)
    have hi : i = j := sigma_mk_injective (congrArg Prod.snd h)
    rw [hx, hi]
  rw [← Fintype.sum_of_injective e he (fun z => f (e z).1 (e z).2) (fun p => f p.1 p.2)
    (fun p hp => ?_) (fun z => rfl), Fintype.sum_sigma]
  · refine sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [f, e, hX, Matrix.one_apply]
    rw [show Function.update (fun q => (⟨s, x q⟩ : Σ s, μ s)) 0 ⟨s, i⟩ =
        fun q => ⟨s, Function.update x 0 i q⟩ from funext fun q => by
      rcases eq_or_ne q 0 with rfl | h <;> simp [*], braidAction_sum_apply]
    simp only [N, WeightModule.sum]
    split_ifs <;> ring
  · obtain ⟨x, i⟩ := p
    by_contra h
    obtain ⟨hx, hi⟩ := lab x i (right_ne_zero_of_mul (left_ne_zero_of_mul h))
    refine hp ⟨⟨(x 0).1, fun q => hx q ▸ (x q).2, hi ▸ i.2⟩, Prod.ext (funext fun q => ?_) ?_⟩
    · exact Sigma.ext (hx q).symm (eqRec_heq _ _)
    · exact Sigma.ext hi.symm (eqRec_heq _ _)

end Sum

omit [Fintype ι] [DecidableEq ι] in
/-- A map of an irreducible module that keeps the weight and commutes with the lowering operator
is a scalar. -/
theorem eq_scalar_of_commute_irreducible {d : ℕ} {Y : Matrix (Fin d) (Fin d) K}
    (hw : PreservesWeight (irreducible A d).wt Y) (hY : Commute Y (irreducible A d).lower)
    (i j : Fin d) : Y i j = if i = j then Y ⟨0, i.pos⟩ ⟨0, i.pos⟩ else 0 := by
  have hdiag : ∀ {i j : Fin d}, i ≠ j → Y i j = 0 := fun hij =>
    by_contra fun h => hij (injective_wt_irreducible A d (hw h))
  rcases eq_or_ne i j with rfl | hij
  swap
  · rw [if_neg hij, hdiag hij]
  rw [if_pos rfl]
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := congrFun₂ hY.eq ⟨k + 1, hk⟩ ⟨k, by omega⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_eq_single ⟨k + 1, hk⟩
      (fun x _ hx => by rw [hdiag hx.symm, zero_mul]) (by simp),
      sum_eq_single ⟨k, by omega⟩ (fun x _ hx => by rw [hdiag hx, mul_zero]) (by simp)] at h
    simp only [irreducible, Matrix.of_apply, if_true, mul_one, one_mul] at h
    rw [h, ih (by omega)]

/-- A decorated braid with cyclic permutation on a sum of irreducible modules: the multiplicity
trace at each dimension times the braid on the irreducible module. -/
theorem decoratedTrace_eq_sum_weightTrace {M : WeightModule K ι} {S : Type*} [Fintype S]
    [DecidableEq S] {d : S → ℕ}
    (hM : Isomorphic (WeightModule.sum fun s => irreducible A (d s)) M) {D : ℕ}
    (hd : ∀ s, d s ≤ D) {w : List (Fin m × Bool)}
    (hw : ∀ q, ∃ k : ℕ, ((letterPerm w) ^ k) 0 = q) (X : Matrix ι ι K)
    (hXw : PreservesWeight M.wt X) (hX : Commute X M.lower) :
    decoratedTrace A M w X = ∑ k ∈ range D,
      (weightTrace M X k - weightTrace M X (k + 2)) *
        decoratedTrace A (irreducible A (k + 1)) w 1 := by
  obtain ⟨g, f, hg, hgf, hfg⟩ := hM
  set N := WeightModule.sum fun s => irreducible A (d s)
  have hf : N.lower * f = f * M.lower := by
    calc N.lower * f = f * g * N.lower * f := by rw [hfg, Matrix.one_mul]
      _ = f * (g * N.lower) * f := by rw [Matrix.mul_assoc f g]
      _ = f * (M.lower * g) * f := by rw [hg.2.2]
      _ = f * M.lower * (g * f) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hgf, Matrix.mul_one]
  have hfw : ∀ p i, f p i ≠ 0 → N.wt p = M.wt i := by
    intro p i hpi
    by_contra hne
    have key : ∀ h : ℤ → K, diagonal (fun p => h (N.wt p)) * f = f * diagonal fun i => h (M.wt i) :=
        by
      intro h
      have hh : diagonal (fun i => h (M.wt i)) * g = g * diagonal fun p => h (N.wt p) := by
        ext a b
        rw [diagonal_mul, mul_diagonal]
        by_cases hab : g a b = 0
        · simp [hab]
        · rw [hg.1 a b hab, mul_comm]
      rw [← Matrix.one_mul (diagonal fun p => h (N.wt p)), ← hfg, Matrix.mul_assoc f, ← hh,
        Matrix.mul_assoc, Matrix.mul_assoc, hgf, Matrix.mul_one]
    have := congrFun₂ (key fun z => if z = N.wt p then 1 else 0) p i
    rw [diagonal_mul, mul_diagonal, if_pos rfl, one_mul, if_neg (Ne.symm hne), mul_zero] at this
    exact hpi this
  set Y := f * X * g with hYdef
  have hYlow : Y * N.lower = N.lower * Y := by
    rw [hYdef, Matrix.mul_assoc, hg.2.2, ← Matrix.mul_assoc, Matrix.mul_assoc f, hX.eq,
      ← Matrix.mul_assoc, ← hf, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have hYw : PreservesWeight N.wt Y := by
    intro p p' h
    rw [hYdef, Matrix.mul_apply] at h
    obtain ⟨b, -, hb⟩ := exists_ne_zero_of_sum_ne_zero h
    have h1 := left_ne_zero_of_mul hb
    rw [Matrix.mul_apply] at h1
    obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero h1
    rw [hfw p a (left_ne_zero_of_mul ha), hXw (right_ne_zero_of_mul ha),
      hg.1 b p' (right_ne_zero_of_mul hb)]
  have hblock : ∀ s, PreservesWeight (irreducible A (d s)).wt
      (of fun i j => Y ⟨s, i⟩ ⟨s, j⟩) ∧
      Commute (of fun i j => Y ⟨s, i⟩ ⟨s, j⟩) (irreducible A (d s)).lower := by
    refine fun s => ⟨fun i j h => hYw h, Matrix.ext fun i j => ?_⟩
    have h := congrFun₂ hYlow ⟨s, i⟩ ⟨s, j⟩
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    simp only [Matrix.mul_apply, Matrix.of_apply]
    simp only [N, WeightModule.sum] at h
    refine Eq.trans ?_ (h.trans ?_)
    · refine Fintype.sum_of_injective (fun x => (⟨s, x⟩ : Σ s, Fin (d s))) (sigma_mk_injective (β :=
          fun s => Fin (d s)) (i := s)) _ _
        (fun p hp => ?_) fun x => by rw [blockDiagonal'_apply_eq]
      obtain ⟨t, x⟩ := p
      rw [blockDiagonal'_apply_ne _ _ _ fun (e : t = s) => by subst e; exact hp ⟨x, rfl⟩, mul_zero]
    · refine (Fintype.sum_of_injective (fun x => (⟨s, x⟩ : Σ s,
          Fin (d s))) (sigma_mk_injective (β := fun s => Fin (d s)) (i := s)) _ _
        (fun p hp => ?_) fun x => by rw [blockDiagonal'_apply_eq]).symm
      obtain ⟨t, x⟩ := p
      rw [blockDiagonal'_apply_ne _ _ _ fun (e : s = t) => by subst e; exact hp ⟨x, rfl⟩, zero_mul]
  let c : S → K := fun s => if h : 0 < d s then Y ⟨s, ⟨0, h⟩⟩ ⟨s, ⟨0, h⟩⟩ else 0
  have hc : ∀ s i j, Y ⟨s, i⟩ ⟨s, j⟩ = if i = j then c s else 0 := fun s i j => by
    simp only [c, dif_pos (Fin.pos i)]
    exact eq_scalar_of_commute_irreducible A (hblock s).1 (hblock s).2 i j
  have hT : ∀ z, weightTrace M X z = ∑ s, c s * ((univ.filter fun i : Fin (d s) =>
      (irreducible A (d s)).wt i = z).card : K) := by
    intro z
    let h : ℤ → K := fun x => if x = z then 1 else 0
    calc weightTrace M X z = (diagonal (fun i => h (M.wt i)) * X).trace := by
          simp [weightTrace, Matrix.trace, diagonal_mul, h, sum_filter]
      _ = (diagonal (fun p => h (N.wt p)) * Y).trace := by
          have e : diagonal (fun p => h (N.wt p)) * f = f * diagonal fun i => h (M.wt i) := by
            ext p i
            rw [diagonal_mul, mul_diagonal]
            by_cases hpi : f p i = 0
            · simp [hpi]
            · rw [hfw p i hpi, mul_comm]
          rw [hYdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, trace_mul_comm (f * _ * X) g,
            ← Matrix.mul_assoc, ← Matrix.mul_assoc, hgf, Matrix.one_mul]
      _ = _ := by
          simp only [Matrix.trace, Matrix.diag_apply, diagonal_mul, Fintype.sum_sigma, hc, if_true]
          refine sum_congr rfl fun s _ => ?_
          simp only [h, N, WeightModule.sum, ite_mul, one_mul, zero_mul, sum_ite, sum_const_zero,
            add_zero, sum_const, nsmul_eq_mul, mul_comm (c s)]
  have hmult : ∀ (s : S) (k : ℕ),
      ((univ.filter fun i : Fin (d s) => (irreducible A (d s)).wt i = k).card : K) -
        (univ.filter fun i : Fin (d s) => (irreducible A (d s)).wt i = k + 2).card =
      if d s = k + 1 then 1 else 0 := by
    intro s k
    have cnt : ∀ z : ℕ, (univ.filter fun i : Fin (d s) => (irreducible A (d s)).wt i = z).card =
        if z + 1 ≤ d s ∧ (d s + z) % 2 = 1 then 1 else 0 := by
      intro z
      split_ifs with h
      · rw [card_eq_one]
        refine ⟨⟨(d s - 1 - z) / 2, by omega⟩, ?_⟩
        ext i
        rw [mem_filter, mem_singleton]
        simp only [mem_univ, true_and, irreducible, Fin.ext_iff]
        omega
      · rw [card_eq_zero, filter_eq_empty_iff]
        simp only [irreducible]
        intro i _ hi
        have := i.isLt
        omega
    have c2 := cnt (k + 2)
    push_cast at c2
    rw [cnt k, c2]
    split_ifs <;> first | omega | simp
  rw [decoratedTrace_conj A hg hgf hfg, decoratedTrace_sum A (fun s =>
      irreducible A (d s)) hw Y c hc]
  simp only [hT, ← sum_sub_distrib, ← mul_sub, hmult, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rcases Nat.eq_zero_or_pos (d s) with h0 | hpos
  · rw [sum_eq_zero fun k _ => by simp [h0]]
    have : IsEmpty (Fin (m + 1) → Fin (d s)) := ⟨fun t => by have := (t 0).isLt; omega⟩
    simp [decoratedTrace, Matrix.trace]
  · rw [sum_eq_single (d s - 1)]
    · rw [if_pos (by omega), mul_one, Nat.sub_add_cancel hpos]
    · intro k _ hk
      rw [if_neg (by omega), mul_zero, zero_mul]
    · intro hk
      exact absurd (mem_range.2 (by have := hd s; omega)) hk

end Canon.CableFormula

end
