import Canon.Lemmas.Subfactor.AlgebraicTower
import Canon.Lemmas.Subfactor.IndexRestriction
import Canon.Lemmas.Subfactor.IndexMultiplicative
import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Lemmas.Subfactor.JonesTower
import Canon.Lemmas.VonNeumann.RadonNikodym
import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Lemmas.Subfactor.JonesProjection
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# The Jones tower of a subfactor of finite index exists

The basic construction of a finite-index datum (`AlgebraicTower.Datum.next`) is iterated to all
heights, and the levels are put into one algebra: the direct limit of the chain
`A → D.Next → D.next.Next → …` along the left multiplications.

* `ChainLimit.exists_limit`: a chain of `*`-algebras with injective `*`-homomorphisms and
  compatible functionals has a limit algebra containing every algebra of the chain.
* `ChainLimit.exists_isAlgebraicJonesTower`: if the chain carries faithful traces, projections
  implementing the trace-preserving conditional expectations, the spanning property and the
  Markov property, then the images of its algebras in the limit obey the laws of the iterated
  basic construction.
* `AlgebraicTower.Datum.exists_isAlgebraicJonesTower`: the tower of a finite-index datum with a
  faithful trace.
* `Subfactor.exists_isJonesTower_of_jonesIndex_ne_top`: every inclusion of factors of type II₁
  of finite index has a Jones tower.
* `AlgebraicTower.Datum.exists_starAlgHom_next`: the first step of the tower is the basic
  construction on the Hilbert space of the trace. If the algebra of a datum acts on `K` with a
  cyclic vector whose vector state is the trace and `p` is the orthogonal projection onto the
  closure of the orbit of that vector under the range of the expectation, then the next level
  acts faithfully on `K`, extending the action of the algebra, with the Jones projection acting
  as `p`. Such an action exists for a factor with a trace
  (`Subfactor.exists_standardRepresentation`).
* `Subfactor.IsAlgebraicJonesTower.exists_isConditionalExpectation`: when the levels are von
  Neumann algebras on one Hilbert space, each level has a conditional expectation onto the level
  below that preserves the trace of the tower, implemented by the Jones projection.
-/

universe u v w

namespace ChainLimit

section Maps

variable {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, StarRing (A k)] [∀ k, Algebra ℂ (A k)]
  (f : ∀ k, A k →⋆ₐ[ℂ] A (k + 1))

/-- The composite `A k → A m` of the maps of a chain, for `k ≤ m`. -/
def chainMap {k m : ℕ} (h : k ≤ m) : A k →⋆ₐ[ℂ] A m :=
  Nat.leRec (motive := fun m _ => A k →⋆ₐ[ℂ] A m) (StarAlgHom.id ℂ (A k))
    (fun j _ g => (f j).comp g) h

/-- The composite over no step is the identity. -/
theorem chainMap_self (k : ℕ) (x : A k) : chainMap f (le_refl k) x = x := by
  rw [chainMap, Nat.leRec_self]
  rfl

/-- The composite over one more step. -/
theorem chainMap_succ {k m : ℕ} (h : k ≤ m) (h' : k ≤ m + 1) (x : A k) :
    chainMap f h' x = f m (chainMap f h x) := by
  rw [chainMap, Nat.leRec_succ _ _ h]
  rfl

/-- The composites of a chain compose. -/
theorem chainMap_chainMap {k m n : ℕ} (h : k ≤ m) (h' : m ≤ n) (x : A k) :
    chainMap f h' (chainMap f h x) = chainMap f (h.trans h') x := by
  induction n, h' using Nat.le_induction with
  | base => rw [chainMap_self]
  | succ n h' ih => rw [chainMap_succ f h', chainMap_succ f (h.trans h'), ih]

/-- The composites of a chain of injective maps are injective. -/
theorem chainMap_injective (hf : ∀ k, Function.Injective (f k)) {k m : ℕ} (h : k ≤ m) :
    Function.Injective (chainMap f h) := by
  induction m, h using Nat.le_induction with
  | base =>
    intro x y hxy
    rwa [chainMap_self, chainMap_self] at hxy
  | succ m h ih =>
    intro x y hxy
    rw [chainMap_succ f h, chainMap_succ f h] at hxy
    exact ih (hf m hxy)

/-- The composites of a chain form a directed system. -/
instance : DirectedSystem A (fun _ _ h => ⇑(chainMap f h)) where
  map_self _ x := chainMap_self f _ x
  map_map _ _ _ hij hjk x := chainMap_chainMap f hij hjk x

end Maps

variable {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, StarRing (A k)] [∀ k, Algebra ℂ (A k)]
  [∀ k, StarModule ℂ (A k)] (f : ∀ k, A k →⋆ₐ[ℂ] A (k + 1))

/-- A chain of `*`-algebras with injective maps and compatible functionals has a limit: a
`*`-algebra into which all the algebras of the chain embed compatibly, with a functional
restricting to the given ones. -/
theorem exists_limit (hf : ∀ k, Function.Injective (f k)) (t : ∀ k, A k →ₗ[ℂ] ℂ)
    (ht : ∀ k x, t (k + 1) (f k x) = t k x) :
    ∃ (B : Type u) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
      (φ : ∀ k, A k →⋆ₐ[ℂ] B) (tr : B →ₗ[ℂ] ℂ),
      (∀ k, Function.Injective (φ k)) ∧ (∀ k x, φ (k + 1) (f k x) = φ k x) ∧
        ∀ k x, tr (φ k x) = t k x := by
  have htc : ∀ (i j : ℕ) (hij : i ≤ j) (x : A i), t j (chainMap f hij x) = t i x := by
    intro i j hij x
    induction j, hij using Nat.le_induction with
    | base => rw [chainMap_self]
    | succ j hij ih => rw [chainMap_succ f hij, ht, ih]
  refine ⟨DirectLimit A (fun _ _ h => chainMap f h), inferInstance, inferInstance, inferInstance,
    inferInstance,
    fun k => { DirectLimit.Algebra.of A (fun _ _ h => chainMap f h) k with
      map_star' := fun x => rfl },
    DirectLimit.Module.lift ℂ ℕ A (fun _ _ h => chainMap f h) t htc, ?_, ?_, ?_⟩
  · intro k
    exact DirectLimit.mk_injective _ (fun i j hij => chainMap_injective f hf hij) k
  · intro k x
    have h := DirectLimit.Algebra.of_f (R := ℂ) (G := A) (f := fun _ _ h => chainMap f h)
      (Nat.le_succ k) x
    rw [chainMap_succ f (le_refl k), chainMap_self] at h
    exact h
  · intro k x
    rfl

/-- The limit of a chain of `*`-algebras `A 0 → A 1 → …` is a tower obeying the laws of the
iterated basic construction, with levels `T (k + 1)` the copies of the `A k` and `T 0` the copy
of a `*`-subalgebra `R` of `A 0`, as soon as the chain has compatible faithful traces `t k`,
projections `p k` in `A (k + 1)` that implement the trace-preserving conditional expectation of
`A k` onto the level below, the products `x * p k * x'` span `A (k + 1)`, and
`t (k + 1) (x * p k) = τ * t k x`. The copies of `A 0` and `A 1` are given by embeddings `φ` and
`φ₁`, and `e 1` is the image of `p 0`. -/
theorem exists_isAlgebraicJonesTower (hf : ∀ k, Function.Injective (f k))
    (t : ∀ k, A k →ₗ[ℂ] ℂ) (ht : ∀ k x, t (k + 1) (f k x) = t k x) (ht1 : t 0 1 = 1)
    (htc : ∀ k x y, t k (x * y) = t k (y * x))
    (htp : ∀ k (x : A k), x ≠ 0 → ∃ r : ℝ, 0 < r ∧ t k (star x * x) = r)
    (p : ∀ k, A (k + 1)) (hp : ∀ k, IsStarProjection (p k)) (R : StarSubalgebra ℂ (A 0))
    (h0 : ∀ x : A 0, ∃ y ∈ R, (∀ z ∈ R, t 0 (y * z) = t 0 (x * z)) ∧
      p 0 * f 0 x * p 0 = f 0 y * p 0)
    (hE : ∀ k (x : A (k + 1)), ∃ y : A k,
      (∀ z : A k, t (k + 1) (f k y * f k z) = t (k + 1) (x * f k z)) ∧
        p (k + 1) * f (k + 1) x * p (k + 1) = f (k + 1) (f k y) * p (k + 1))
    (hspan : ∀ k (y : A (k + 1)),
      y ∈ Submodule.span ℂ {z | ∃ x x' : A k, z = f k x * p k * f k x'})
    (τ : ℂ) (hmarkov : ∀ k (x : A k), t (k + 1) (f k x * p k) = τ * t k x) :
    ∃ (B : Type u) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
      Subfactor.IsAlgebraicJonesTower T e tr ∧
        ∃ (φ : A 0 →⋆ₐ[ℂ] B) (φ₁ : A 1 →⋆ₐ[ℂ] B), Function.Injective φ ∧
          (∀ b, b ∈ T 1 ↔ b ∈ Set.range φ) ∧ (∀ x, φ x ∈ T 0 ↔ x ∈ R) ∧
          (∀ x, tr (φ x) = t 0 x) ∧ tr (e 1) = τ ∧ Function.Injective φ₁ ∧
          (∀ b, b ∈ T 2 ↔ b ∈ Set.range φ₁) ∧ (∀ x, φ₁ (f 0 x) = φ x) ∧ φ₁ (p 0) = e 1 := by
  obtain ⟨B, _, _, _, _, φ, tr, hφ, hφf, htr⟩ := exists_limit f hf t ht
  have he1 : tr (φ 1 (p 0)) = τ := by
    have h := hmarkov 0 1
    rwa [map_one, one_mul, ht1, mul_one, ← htr] at h
  have hcomm : ∀ k (a b : A k), tr (φ k a * φ k b) = tr (φ k b * φ k a) := by
    intro k a b
    rw [← map_mul, ← map_mul, htr, htr, htc]
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance,
    fun k => match k with
      | 0 => R.map (φ 0)
      | j + 1 => (φ j).range,
    fun k => match k with
      | 0 => 0
      | j + 1 => φ (j + 1) (p j), tr, ?_, φ 0, φ 1, hφ 0, fun b => Iff.rfl, ?_, htr 0, he1,
    hφ 1, fun b => Iff.rfl, hφf 0, rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · -- the levels increase
      rintro (_ | k) x hx
      · obtain ⟨a, -, rfl⟩ := hx
        exact ⟨a, rfl⟩
      · obtain ⟨a, rfl⟩ := hx
        exact ⟨f k a, hφf k a⟩
    · -- the trace is normalised
      rw [← map_one (φ 0), htr, ht1]
    · -- the trace property
      rintro (_ | k) x hx y hy
      · obtain ⟨a, -, rfl⟩ := hx
        obtain ⟨b, -, rfl⟩ := hy
        exact hcomm 0 a b
      · obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact hcomm k a b
    · -- positivity and faithfulness
      have key : ∀ k (a : A k), φ k a ≠ 0 →
          ∃ r : ℝ, 0 < r ∧ tr (star (φ k a) * φ k a) = r := by
        intro k a ha
        have ha' : a ≠ 0 := by
          rintro rfl
          exact ha (map_zero _)
        obtain ⟨r, hr, h⟩ := htp k a ha'
        exact ⟨r, hr, by rw [← map_star, ← map_mul, htr, h]⟩
      rintro (_ | k) x hx hx0
      · obtain ⟨a, -, rfl⟩ := hx
        exact key 0 a hx0
      · obtain ⟨a, rfl⟩ := hx
        exact key k a hx0
    · -- the Jones projections are projections
      intro k
      exact (hp k).map (φ (k + 1))
    · -- the Jones projections implement the conditional expectations
      rintro (_ | k) x hx
      · obtain ⟨a, rfl⟩ := hx
        obtain ⟨y, hyR, hy, hpy⟩ := h0 a
        refine ⟨φ 0 y, ⟨y, hyR, rfl⟩, ?_, ?_⟩
        · rintro z ⟨c, hc, rfl⟩
          show tr (φ 0 y * φ 0 c) = tr (φ 0 a * φ 0 c)
          rw [← map_mul, ← map_mul, htr, htr, hy c hc]
        · show φ 1 (p 0) * φ 0 a * φ 1 (p 0) = φ 0 y * φ 1 (p 0)
          rw [← hφf 0 a, ← hφf 0 y, ← map_mul, ← map_mul, ← map_mul, hpy]
      · obtain ⟨a, rfl⟩ := hx
        obtain ⟨y, hy, hpy⟩ := hE k a
        refine ⟨φ k y, ⟨y, rfl⟩, ?_, ?_⟩
        · rintro z ⟨c, rfl⟩
          show tr (φ k y * φ k c) = tr (φ (k + 1) a * φ k c)
          rw [← hφf k y, ← hφf k c, ← map_mul (φ (k + 1)), ← map_mul (φ (k + 1)), htr, htr,
            hy c]
        · show φ (k + 2) (p (k + 1)) * φ (k + 1) a * φ (k + 2) (p (k + 1))
            = φ k y * φ (k + 2) (p (k + 1))
          rw [← hφf (k + 1) a, ← hφf k y, ← hφf (k + 1) (f k y), ← map_mul, ← map_mul,
            ← map_mul, hpy]
    · -- the span law
      intro k
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro z ⟨x, ⟨a, rfl⟩, y, ⟨b, rfl⟩, rfl⟩
        refine ⟨f k a * p k * f k b, ?_⟩
        show φ (k + 1) (f k a * p k * f k b) = φ k a * φ (k + 1) (p k) * φ k b
        rw [map_mul, map_mul, hφf, hφf]
      · rintro z ⟨a, rfl⟩
        have h1 := Submodule.apply_mem_span_image_of_mem_span
          ((φ (k + 1)).toAlgHom.toLinearMap) (hspan k a)
        refine Submodule.span_mono ?_ h1
        rintro _ ⟨_, ⟨x, x', rfl⟩, rfl⟩
        refine ⟨φ k x, ⟨x, rfl⟩, φ k x', ⟨x', rfl⟩, ?_⟩
        show φ (k + 1) (f k x * p k * f k x') = φ k x * φ (k + 1) (p k) * φ k x'
        rw [map_mul, map_mul, hφf, hφf]
    · -- the Markov property
      rintro k x ⟨a, rfl⟩
      show tr (φ k a * φ (k + 1) (p k)) = tr (φ 1 (p 0)) * tr (φ k a)
      rw [he1, ← hφf k a, ← map_mul, htr, htr, hmarkov, ht]
  · intro x
    constructor
    · rintro ⟨y, hy, hxy⟩
      rwa [← hφ 0 hxy]
    · intro hx
      exact ⟨x, hx, rfl⟩

end ChainLimit

namespace AlgebraicTower

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable {ι : Type v} [Fintype ι]

namespace Datum

variable (D : Datum A ι)

/-- Left multiplication, as a `*`-homomorphism into the next level. -/
def lamStar : A →⋆ₐ[ℂ] D.Next := { D.lam with map_star' := D.lam_star }

/-- Left multiplication is injective. -/
theorem lam_injective : Function.Injective D.lam := by
  intro a b h
  have h1 := congrArg (fun T => Next.toEnd D T 1) h
  simpa using h1

/-- The range of the expectation of a datum, as a `*`-subalgebra. -/
def rangeE : StarSubalgebra ℂ A where
  carrier := Set.range D.E
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨D.E x * y, D.E_mul_left x y⟩
  one_mem' := ⟨1, D.E_one⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add D.E x y⟩
  zero_mem' := ⟨0, map_zero D.E⟩
  algebraMap_mem' c := ⟨algebraMap ℂ A c, by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, D.E_one]⟩
  star_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨star x, D.E_star x⟩

/-- The Jones projection of a datum is a projection. -/
theorem e_isStarProjection : IsStarProjection D.e := ⟨D.e_idem, D.e_selfAdjoint⟩

/-- The Jones projection implements the expectation, and the expectation preserves the trace
against its range. -/
theorem exists_e_mul (x : A) :
    ∃ y ∈ D.rangeE, (∀ z ∈ D.rangeE, D.tr (y * z) = D.tr (x * z)) ∧
      D.e * D.lamStar x * D.e = D.lamStar y * D.e := by
  refine ⟨D.E x, ⟨x, rfl⟩, ?_, D.e_lam_e x⟩
  rintro _ ⟨z, rfl⟩
  rw [← D.E_mul_right, D.tr_E]

/-- The Jones projection of the next level implements the expectation of the next level onto
the copy of the algebra, and that expectation preserves the next trace against the copy. -/
theorem exists_next_e_mul (x : D.Next) :
    ∃ y : A, (∀ z : A, D.next.tr (D.lamStar y * D.lamStar z) = D.next.tr (x * D.lamStar z)) ∧
      D.next.e * D.next.lamStar x * D.next.e = D.next.lamStar (D.lamStar y) * D.next.e := by
  refine ⟨D.cexp x, fun z => ?_, D.next.e_lam_e x⟩
  show D.nextTr (D.lam (D.cexp x) * D.lam z) = D.nextTr (x * D.lam z)
  rw [← map_mul, nextTr_lam, nextTr_apply, cexp_mul_lam]

/-- The next level is spanned by the products `lam x * e * lam x'`. -/
theorem mem_span_lam_e_lam (y : D.Next) :
    y ∈ Submodule.span ℂ {z | ∃ x x' : A, z = D.lamStar x * D.e * D.lamStar x'} := by
  rw [Next.eq_sum D y]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, _, rfl⟩

/-- If the trace of a datum is strictly positive on `star x * x` for `x ≠ 0`, then so is the
trace of the next level. -/
theorem nextTr_star_mul_self_pos
    (h : ∀ x : A, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ D.tr (star x * x) = r) (T : D.Next) (hT : T ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ D.nextTr (star T * T) = r := by
  have h' : ∀ x : A, ∃ r : ℝ, 0 ≤ r ∧ (x ≠ 0 → 0 < r) ∧ D.tr (star x * x) = r := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, le_rfl, fun h0 => absurd hx h0, by simp [hx]⟩
    · obtain ⟨r, hr, hrx⟩ := h x hx
      exact ⟨r, hr.le, fun _ => hr, hrx⟩
  choose r hr0 hrpos hr using h'
  have hex : ∃ k, Next.toEnd D T (D.u k) ≠ 0 := by
    by_contra hcon
    rw [not_exists] at hcon
    apply hT
    rw [Next.eq_sum D T]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [not_not.mp (hcon i), map_zero, zero_mul, zero_mul]
  obtain ⟨k, hk⟩ := hex
  refine ⟨D.τ * ∑ k, r (Next.toEnd D T (D.u k)), mul_pos D.τ_pos
    (Finset.sum_pos' (fun i _ => hr0 _) ⟨k, Finset.mem_univ k, hrpos _ hk⟩), ?_⟩
  rw [nextTr_star_mul_self, Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => hr _

end Datum

/-- A stage of the tower of a datum: a `*`-algebra with a finite-index datum. -/
structure Stage (ι : Type v) [Fintype ι] where
  /-- the algebra of the stage -/
  carrier : Type u
  /-- the ring structure of the stage -/
  [ring : Ring carrier]
  /-- the star of the stage -/
  [starRing : StarRing carrier]
  /-- the complex algebra structure of the stage -/
  [algebra : Algebra ℂ carrier]
  /-- the star is conjugate linear -/
  [starModule : StarModule ℂ carrier]
  /-- the datum of the stage -/
  datum : Datum carrier ι

/-- The ring structure of a stage. -/
instance (S : Stage.{u} ι) : Ring S.carrier := S.ring

/-- The star of a stage. -/
instance (S : Stage.{u} ι) : StarRing S.carrier := S.starRing

/-- The complex algebra structure of a stage. -/
instance (S : Stage.{u} ι) : Algebra ℂ S.carrier := S.algebra

/-- The star of a stage is conjugate linear. -/
instance (S : Stage.{u} ι) : StarModule ℂ S.carrier := S.starModule

/-- The basic construction of a stage. -/
noncomputable def Stage.next (S : Stage.{u} ι) : Stage.{u} ι := ⟨S.datum.Next, S.datum.next⟩

/-- The stages of the tower of a datum, obtained by iterating the basic construction. -/
noncomputable def Datum.stage (D : Datum A ι) : ℕ → Stage.{u} ι
  | 0 => ⟨A, D⟩
  | k + 1 => (D.stage k).next

/-- All the stages have the parameter `τ` of the datum. -/
theorem Datum.stage_τ (D : Datum A ι) (k : ℕ) : (D.stage k).datum.τ = D.τ := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

/-- If the trace of a datum is strictly positive on `star x * x` for `x ≠ 0`, then so are the
traces of all the stages. -/
theorem Datum.stage_tr_star_mul_self_pos (D : Datum A ι)
    (h : ∀ x : A, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ D.tr (star x * x) = r) (k : ℕ) :
    ∀ x : (D.stage k).carrier, x ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ (D.stage k).datum.tr (star x * x) = r := by
  induction k with
  | zero => exact h
  | succ k ih => exact (D.stage k).datum.nextTr_star_mul_self_pos ih

/-- **The Jones tower of a finite-index datum.** A conditional expectation `E` with a finite
quasi-basis of scalar index `τ⁻¹` on a `*`-algebra `A` with a faithful positive trace has a Jones
tower: an algebra `B` with levels `T`, projections `e` and a functional `tr` obeying the laws of
the iterated basic construction, in which `T 1` is a copy of `A`, `T 0` the copy of the range of
`E`, `tr` restricts to the trace of `A`, and `tr (e 1) = τ`; moreover `T 2` is a copy of the
algebraic basic construction `D.Next`, compatibly with the left multiplications, and `e 1` is
the copy of its Jones projection. -/
theorem Datum.exists_isAlgebraicJonesTower (D : Datum A ι)
    (h : ∀ x : A, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ D.tr (star x * x) = r) :
    ∃ (B : Type u) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ),
      Subfactor.IsAlgebraicJonesTower T e tr ∧
        ∃ (φ : A →⋆ₐ[ℂ] B) (φ₁ : D.Next →⋆ₐ[ℂ] B), Function.Injective φ ∧
          (∀ b, b ∈ T 1 ↔ b ∈ Set.range φ) ∧ (∀ x, φ x ∈ T 0 ↔ x ∈ Set.range D.E) ∧
          (∀ x, tr (φ x) = D.tr x) ∧ tr (e 1) = D.τ ∧ Function.Injective φ₁ ∧
          (∀ b, b ∈ T 2 ↔ b ∈ Set.range φ₁) ∧ (∀ x, φ₁ (D.lam x) = φ x) ∧ φ₁ D.e = e 1 :=
  ChainLimit.exists_isAlgebraicJonesTower (A := fun k => (D.stage k).carrier)
    (fun k => (D.stage k).datum.lamStar) (fun k => (D.stage k).datum.lam_injective)
    (fun k => (D.stage k).datum.tr) (fun k x => (D.stage k).datum.nextTr_lam x) D.tr_one
    (fun k => (D.stage k).datum.tr_comm) (D.stage_tr_star_mul_self_pos h)
    (fun k => (D.stage k).datum.e) (fun k => (D.stage k).datum.e_isStarProjection) D.rangeE
    D.exists_e_mul (fun k => (D.stage k).datum.exists_next_e_mul)
    (fun k => (D.stage k).datum.mem_span_lam_e_lam) D.τ
    (fun k x => by
      have h1 := (D.stage k).datum.nextTr_lam_mul_e x
      rw [D.stage_τ k] at h1
      exact h1)

open scoped InnerProductSpace in
/-- **The next level on the Hilbert space of the trace.** Let `π` be a representation of the
algebra of a datum on a Hilbert space `K` with a cyclic vector `Ω` whose vector state is the
faithful trace, and let `p` be the orthogonal projection onto the closure of `π (range E) Ω`.
Then the next level is represented faithfully on `K`, extending `π`, with the Jones projection
acting as `p`. -/
theorem Datum.exists_starAlgHom_next (D : Datum A ι)
    (hfaith : ∀ x : A, D.tr (star x * x) = 0 → x = 0)
    {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (hΩ : ∀ x, ⟪Ω, π x Ω⟫_ℂ = D.tr x)
    (hcyc : DenseRange fun x => π x Ω) (p : K →L[ℂ] K)
    (hp1 : ∀ x, p (π (D.E x) Ω) = π (D.E x) Ω)
    (hp2 : ∀ v, (∀ x, ⟪π (D.E x) Ω, v⟫_ℂ = 0) → p v = 0) :
    ∃ Φ : D.Next →⋆ₐ[ℂ] (K →L[ℂ] K), Function.Injective Φ ∧ (∀ a, Φ (D.lam a) = π a) ∧
      Φ D.e = p := by
  have hinner : ∀ x y, ⟪π x Ω, π y Ω⟫_ℂ = D.tr (star x * y) := by
    intro x y
    rw [← hΩ, map_mul, mul_apply_eq_comp, map_star,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hpE : ∀ x, p (π x Ω) = π (D.E x) Ω := by
    intro x
    have h1 : π x Ω = π (D.E x) Ω + π (x - D.E x) Ω := by
      rw [map_sub, sub_apply, add_sub_cancel]
    have h2 : p (π (x - D.E x) Ω) = 0 := by
      refine hp2 _ fun z => ?_
      rw [hinner, mul_sub, map_sub, sub_eq_zero, ← D.E_star, ← D.tr_E (D.E (star z) * x),
        D.E_mul_left]
    conv_lhs => rw [h1]
    rw [map_add, hp1, h2, add_zero]
  have hext : ∀ F G : K →L[ℂ] K, (∀ x, F (π x Ω) = G (π x Ω)) → F = G := by
    intro F G h
    refine ContinuousLinearMap.ext fun w => ?_
    exact hcyc.induction_on w (isClosed_eq F.continuous G.continuous) h
  let Φ₀ : D.Next → (K →L[ℂ] K) := fun S =>
    ∑ i, π (Next.toEnd D S (D.u i)) * p * π (star (D.u i))
  have hΦ : ∀ S x, Φ₀ S (π x Ω) = π (Next.toEnd D S x) Ω := by
    intro S x
    show (∑ i, π (Next.toEnd D S (D.u i)) * p * π (star (D.u i))) (π x Ω) = _
    rw [sum_apply]
    conv_rhs => rw [Next.apply_eq_sum D S x, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp,
      ← mul_apply_eq_comp (π (star (D.u i))), ← map_mul, hpE,
      ← mul_apply_eq_comp, ← map_mul]
  let Φ : D.Next →⋆ₐ[ℂ] (K →L[ℂ] K) :=
    { toFun := Φ₀
      map_one' := hext _ _ fun x => by
        rw [hΦ, Next.toEnd_one, one_apply_eq_self]
      map_mul' := fun S S' => hext _ _ fun x => by
        rw [hΦ, Next.toEnd_mul, mul_apply_eq_comp, hΦ, hΦ]
      map_zero' := hext _ _ fun x => by
        rw [hΦ, Next.toEnd_zero, map_zero, zero_apply,
          zero_apply]
      map_add' := fun S S' => hext _ _ fun x => by
        rw [hΦ, Next.toEnd_add, map_add, add_apply,
          add_apply, hΦ, hΦ]
      commutes' := fun c => hext _ _ fun x => by
        rw [hΦ, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          Next.toEnd_smul, Next.toEnd_one, map_smul, smul_apply,
          smul_apply, one_apply_eq_self]
      map_star' := fun S => hext _ _ fun x => by
        refine Dense.eq_of_inner_right (𝕜 := ℂ) (S := Set.range fun x => π x Ω) hcyc ?_
        rintro _ ⟨y, rfl⟩
        show ⟪π y Ω, Φ₀ (star S) (π x Ω)⟫_ℂ = ⟪π y Ω, star (Φ₀ S) (π x Ω)⟫_ℂ
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hΦ,
          hΦ, hinner, hinner, ← D.tr_E, ← Next.E_star_apply_mul, D.tr_E] }
  have hΦapp : ∀ S, Φ S = Φ₀ S := fun S => rfl
  refine ⟨Φ, ?_, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero Φ).2 fun S hS => Next.ext D fun x => ?_
    have h1 : π (Next.toEnd D S x) Ω = 0 := by
      rw [← hΦ, ← hΦapp, hS, zero_apply]
    rw [Next.toEnd_zero]
    refine hfaith _ ?_
    rw [← hinner, h1, inner_zero_left]
  · intro a
    refine hext _ _ fun x => ?_
    rw [hΦapp, hΦ, toEnd_lam, map_mul, mul_apply_eq_comp]
  · refine hext _ _ fun x => ?_
    rw [hΦapp, hΦ, toEnd_e, hpE]

end AlgebraicTower

namespace Subfactor

open VonNeumannAlgebra
open scoped ComplexOrder InnerProductSpace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- The finite-index datum of a subfactor of finite index: on the `*`-algebra of the elements of
`M`, a datum whose trace is the trace of `M`, whose expectation has range `N`, and whose trace is
strictly positive on `star x * x` for `x ≠ 0`. -/
theorem exists_datum_of_jonesIndex_ne_top (hM : M.IsFactorB) (hNM : N ≤ M) (hτ : M.IsTrace τ)
    (h : jonesIndex N M ≠ ⊤) :
    ∃ (n : ℕ) (D : AlgebraicTower.Datum M.toStarSubalgebra (Fin n)),
      (∀ x, D.tr x = τ x) ∧ (∀ x, x ∈ Set.range D.E ↔ (x : H →L[ℂ] H) ∈ N) ∧
      ∀ x : M.toStarSubalgebra, x ≠ 0 → ∃ s : ℝ, 0 < s ∧ D.tr (star x * x) = s := by
  have hH : Nontrivial H := nontrivial_of_isTrace hτ
  have hE := hτ.isExpectation_traceExpectation hNM
  have hτE : ∀ x ∈ M, τ (traceExpectation N τ x) = τ x :=
    fun x hx => hτ.traceExpectation_trace hNM hx
  obtain ⟨n, b, hb⟩ := exists_isQuasiBasis_of_jonesIndex_ne_top hM hNM hτ h
  obtain ⟨r, hr⟩ := hb.exists_sum_eq_smul_one hM hE
  have hr' : ∑ i, b i * star (b i) = (((r : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := hr
  refine ⟨n, datumOfPimsnerPopaBasis hτ hE hτE hb hr', fun x => rfl, fun x => ?_,
    fun x hx => ?_⟩
  · constructor
    · rintro ⟨y, rfl⟩
      exact hE.map_mem y.2
    · intro hx
      exact ⟨x, Subtype.ext (hE.map_of_mem hx)⟩
  · have h0 : 0 ≤ τ (star (x : H →L[ℂ] H) * x) := hτ.star_mul_self_nonneg x.2
    obtain ⟨h1, h2⟩ := Complex.nonneg_iff.mp h0
    refine ⟨(τ (star (x : H →L[ℂ] H) * x)).re, lt_of_le_of_ne h1 fun h3 => hx ?_, ?_⟩
    · refine Subtype.ext (hτ.eq_zero_of_star_mul_self x.2 ?_)
      exact Complex.ext h3.symm h2.symm
    · show τ (star (x : H →L[ℂ] H) * x) = ((τ (star (x : H →L[ℂ] H) * x)).re : ℂ)
      exact Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im]; exact h2.symm)

/-- **Existence of the Jones tower.** Every inclusion `N ⊆ M` of factors of type II₁ of finite
index has a Jones tower: the direct limit of the iterated algebraic basic constructions of `M`
with its trace-preserving conditional expectation onto `N` and a Pimsner–Popa basis. -/
theorem exists_isJonesTower_of_jonesIndex_ne_top (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (h : jonesIndex N M ≠ ⊤) :
    ∃ (B : Type u) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ), IsJonesTower N M T e tr := by
  obtain ⟨τ, hτ⟩ := hM.2.2
  obtain ⟨n, D, hDtr, hDE, hpos⟩ := exists_datum_of_jonesIndex_ne_top hM.1 hNM hτ h
  obtain ⟨B, _, _, _, _, T, e, tr, htower, φ, -, hφ, hT1, hT0, htr, -⟩ :=
    D.exists_isAlgebraicJonesTower hpos
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, T, e, tr,
    isJonesTower_of_isAlgebraicJonesTower hN hM hNM h htower ?_⟩
  have hmem : ∀ x, φ x ∈ T 1 := fun x => (hT1 _).2 ⟨x, rfl⟩
  refine ⟨StarAlgEquiv.ofBijective (φ.codRestrict (T 1) hmem)
    ⟨(StarAlgHom.injective_codRestrict φ (T 1) hmem).2 hφ, ?_⟩, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := (hT1 y).1 hy
    exact ⟨x, rfl⟩
  · intro x
    show φ x ∈ T 0 ↔ (x : H →L[ℂ] H) ∈ N
    rw [hT0, hDE]
  · intro τ' hτ' x
    show tr (φ x) = τ' x
    rw [htr, hDtr]
    exact (hτ.eq_of_isFactor hM.1 hτ' x.2).symm

/-- **The standard representation with its Jones projection.** A von Neumann algebra `M` with a
trace `τ` acts on a Hilbert space `K` with a cyclic vector `Ω` whose vector state is `τ`, and for
every `N` the orthogonal projection `p` of `K` onto the closure of `π (N) Ω` is a projection that
fixes the vectors `π x Ω`, `x ∈ N`, and kills the vectors orthogonal to all of them. -/
theorem exists_standardRepresentation (hτ : M.IsTrace τ) (N : VonNeumannAlgebra H) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (π : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (p : K →L[ℂ] K),
      (∀ x : M.toStarSubalgebra, ⟪Ω, π x Ω⟫_ℂ = τ x) ∧ DenseRange (fun x => π x Ω) ∧
      IsStarProjection p ∧
      (∀ x : M.toStarSubalgebra, (x : H →L[ℂ] H) ∈ N → p (π x Ω) = π x Ω) ∧
      ∀ v, (∀ x : M.toStarSubalgebra, (x : H →L[ℂ] H) ∈ N → ⟪π x Ω, v⟫_ℂ = 0) → p v = 0 := by
  obtain ⟨Ξ, hΞ, -⟩ := hτ.exists_vecSum
  let π : M.toStarSubalgebra →⋆ₐ[ℂ] (gnsSpace M Ξ →L[ℂ] gnsSpace M Ξ) :=
    { toFun := fun x => gnsRep M Ξ x.1
      map_one' := gnsRep_one M Ξ
      map_mul' := fun x y => gnsRep_mul M Ξ x.1 y.2
      map_zero' := gnsRep_zero
      map_add' := fun x y => gnsRep_add M Ξ x.1 y.1
      commutes' := fun c => by
        show gnsRep M Ξ (algebraMap ℂ (H →L[ℂ] H) c) = _
        rw [Algebra.algebraMap_eq_smul_one, gnsRep_smul, gnsRep_one,
          ← Algebra.algebraMap_eq_smul_one]
      map_star' := fun x => gnsRep_star M Ξ x.1 }
  let L : Submodule ℂ (gnsSpace M Ξ) := (Submodule.span ℂ
    {v | ∃ x : M.toStarSubalgebra, (x : H →L[ℂ] H) ∈ N ∧ π x (gnsVec M Ξ) = v}).topologicalClosure
  have hL : CompleteSpace L := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine ⟨gnsSpace M Ξ, inferInstance, inferInstance, inferInstance, π, gnsVec M Ξ,
    L.starProjection, fun x => ?_, ?_, isStarProjection_starProjection,
    fun x hx => ?_, fun v hv => ?_⟩
  · show ⟪gnsVec M Ξ, gnsRep M Ξ x.1 (gnsVec M Ξ)⟫_ℂ = τ x
    rw [inner_gnsVec_gnsRep_gnsVec x.2, hΞ x x.2]
  · refine (dense_gnsRep_gnsVec M Ξ).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · rw [Submodule.starProjection_eq_self_iff]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  · rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_closure,
      Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x, hx, rfl⟩ := hu
      exact hv x hx
    | zero => exact inner_zero_left _
    | add u w _ _ hu hw => rw [inner_add_left, hu, hw, add_zero]
    | smul c u _ hu => rw [inner_smul_left, hu, mul_zero]

/-! ### Conditional expectations in a tower of von Neumann algebras -/

/-- **Conditional expectations in a tower of von Neumann algebras.** Let von Neumann algebras
`L 0 ⊆ L 1 ⊆ …` on a Hilbert space, with projections `e k` and a functional `tr`, satisfy the laws
of the iterated basic construction. Then `tr` is a faithful tracial state of every level
`L (k + 1)`, and the level has a conditional expectation onto `L k` that preserves `tr`: the map
`F` with `e (k + 1) * x * e (k + 1) = F x * e (k + 1)`. It is positive for the order of bounded
operators. -/
theorem IsAlgebraicJonesTower.exists_isConditionalExpectation {L : ℕ → VonNeumannAlgebra H}
    {e : ℕ → H →L[ℂ] H} {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (h : IsAlgebraicJonesTower (fun k => (L k).toStarSubalgebra) e tr) (k : ℕ) :
    ∃ F : (H →L[ℂ] H) → (H →L[ℂ] H),
      IsConditionalExpectation (L k) (L (k + 1)) (fun x => tr x) F ∧
        ∀ x ∈ L (k + 1), e (k + 1) * x * e (k + 1) = F x * e (k + 1) := by
  classical
  have hmono : L k ≤ L (k + 1) := fun x hx => h.mono k hx
  let F : (H →L[ℂ] H) → (H →L[ℂ] H) := fun x =>
    if hx : x ∈ L (k + 1) then Classical.choose (h.e_mul_mul_e k x hx) else 0
  have hF : ∀ x ∈ L (k + 1), F x ∈ L k := by
    intro x hx
    simp only [F, dif_pos hx]
    exact (Classical.choose_spec (h.e_mul_mul_e k x hx)).1
  have hFtr : ∀ x ∈ L (k + 1), ∀ z ∈ L k, tr (F x * z) = tr (x * z) := by
    intro x hx z hz
    simp only [F, dif_pos hx]
    exact (Classical.choose_spec (h.e_mul_mul_e k x hx)).2.1 z hz
  have hFe : ∀ x ∈ L (k + 1), e (k + 1) * x * e (k + 1) = F x * e (k + 1) := by
    intro x hx
    simp only [F, dif_pos hx]
    exact (Classical.choose_spec (h.e_mul_mul_e k x hx)).2.2
  have huniq : ∀ x ∈ L (k + 1), ∀ y ∈ L k, (∀ z ∈ L k, tr (y * z) = tr (x * z)) → F x = y :=
    fun x hx y hy hyz => h.eq_of_tr_mul_eq (k := k) (hF x hx) hy fun z hz => by
      rw [hFtr x hx z hz, hyz z hz]
  have hcomm : ∀ a ∈ L k, e (k + 1) * a = a * e (k + 1) := fun a ha => h.e_commute k ha
  have hee : e (k + 1) * e (k + 1) = e (k + 1) := h.e_mul_self k
  have hes : star (e (k + 1)) = e (k + 1) := h.star_e k
  have hinj : ∀ a ∈ L k, a * e (k + 1) = 0 → a = 0 := fun a ha h0 =>
    h.eq_zero_of_mul_e k (hmono ha) h0
  have hlaw : IsFaithfulTracialState (L (k + 1)) (fun x => tr x) :=
    ⟨fun x _ y _ => map_add tr x y, fun c x _ => (map_smul tr c x).trans (smul_eq_mul c (tr x)),
      h.tr_one, fun x hx y hy => h.tr_mul_comm (k + 1) x hx y hy,
      fun x hx hx0 => h.tr_star_mul_self_pos (k + 1) x hx hx0⟩
  refine ⟨F, ⟨hlaw, ⟨hmono, hF, fun x hx y hy => ?_, fun c x hx => ?_, fun x hx h0 => ?_,
    fun a ha x hx b hb => ?_, fun a ha => ?_⟩, fun x hx => ?_⟩, hFe⟩
  · refine huniq _ (add_mem hx hy) _ (add_mem (hF x hx) (hF y hy)) fun z hz => ?_
    rw [add_mul, add_mul, map_add, map_add, hFtr x hx z hz, hFtr y hy z hz]
  · refine huniq _ ((L (k + 1)).toStarSubalgebra.smul_mem hx c) _
      ((L k).toStarSubalgebra.smul_mem (hF x hx) c) fun z hz => ?_
    rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, hFtr x hx z hz]
  · -- positivity
    set a := F x with ha_def
    have ha : a ∈ L k := hF x hx
    set y := CFC.sqrt x with hy_def
    have hy : y ∈ L (k + 1) := (L (k + 1)).sqrt_mem hx
    have hyy : y * y = x := CFC.sqrt_mul_sqrt_self x h0
    have hysa : star y = y := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg x)).star_eq
    have hxsa : star x = x := (IsSelfAdjoint.of_nonneg h0).star_eq
    have hae : a * e (k + 1) = star (y * e (k + 1)) * (y * e (k + 1)) := by
      rw [← hFe x hx, star_mul, hes, hysa, ← hyy]
      simp only [mul_assoc]
    have hae0 : 0 ≤ a * e (k + 1) := by
      rw [hae]
      exact star_mul_self_nonneg _
    -- `a` is self-adjoint
    have hasa : star a = a := by
      have h1 : star a * e (k + 1) = a * e (k + 1) := by
        have h2 := congrArg star (hFe x hx)
        rw [star_mul, star_mul, star_mul, hes, hxsa, ← mul_assoc, hcomm _ (star_mem ha)] at h2
        rw [← h2, hFe x hx]
      have h3 : (star a - a) * e (k + 1) = 0 := by rw [sub_mul, h1, sub_self]
      exact sub_eq_zero.mp (hinj _ (sub_mem (star_mem ha) ha) h3)
    have hasa' : IsSelfAdjoint a := hasa
    set c := a⁻ with hc_def
    have hc : c ∈ L k := (L k).negPart_mem ha
    have hc0 : 0 ≤ c := CFC.negPart_nonneg a
    have hcsa : star c = c := (IsSelfAdjoint.of_nonneg hc0).star_eq
    have hpc : a⁺ * c = 0 := CFC.posPart_mul_negPart a
    have hac : a * c = -(c * c) := by
      conv_lhs => rw [← CFC.posPart_sub_negPart a hasa']
      rw [sub_mul, hpc, zero_sub]
    have hce : e (k + 1) * c = c * e (k + 1) := hcomm c hc
    -- `c * (a * e) * c = -(c * c * c * e)` is nonnegative
    have h1 : star c * (a * e (k + 1)) * c = -(c * c * c * e (k + 1)) := by
      calc star c * (a * e (k + 1)) * c = c * a * (e (k + 1) * c) := by
            rw [hcsa]
            simp only [mul_assoc]
        _ = c * (a * c) * e (k + 1) := by
            rw [hce]
            simp only [mul_assoc]
        _ = -(c * c * c * e (k + 1)) := by
            rw [hac]
            simp only [mul_neg, neg_mul, mul_assoc]
    have h2 : 0 ≤ -(c * c * c * e (k + 1)) := by
      rw [← h1]
      exact star_left_conjugate_nonneg hae0 c
    -- `c * c * c * e` is nonnegative
    have h3 : 0 ≤ c * c * c * e (k + 1) := by
      have h4 : 0 ≤ star (e (k + 1)) * c * e (k + 1) := star_left_conjugate_nonneg hc0 _
      have h5 : star c * (star (e (k + 1)) * c * e (k + 1)) * c = c * c * c * e (k + 1) := by
        calc star c * (star (e (k + 1)) * c * e (k + 1)) * c
            = c * (c * (e (k + 1) * e (k + 1))) * c := by
              rw [hcsa, hes, hce]
              simp only [mul_assoc]
          _ = c * c * (e (k + 1) * c) := by
              rw [hee]
              simp only [mul_assoc]
          _ = c * c * c * e (k + 1) := by
              rw [hce]
              simp only [mul_assoc]
      rw [← h5]
      exact star_left_conjugate_nonneg h4 c
    have h6 : c * c * c * e (k + 1) = 0 := le_antisymm (neg_nonneg.mp h2) h3
    have h7 : c * c * c = 0 := hinj _ (mul_mem (mul_mem hc hc) hc) h6
    have h8 : c * c = 0 := by
      have : star (c * c) * (c * c) = 0 := by
        rw [star_mul, hcsa, ← mul_assoc, h7, zero_mul]
      exact (CStarRing.star_mul_self_eq_zero_iff _).mp this
    have h9 : c = 0 := by
      have : star c * c = 0 := by rw [hcsa, h8]
      exact (CStarRing.star_mul_self_eq_zero_iff _).mp this
    have h10 : a = a⁺ := by
      conv_lhs => rw [← CFC.posPart_sub_negPart a hasa', ← hc_def, h9, sub_zero]
    rw [h10]
    exact CFC.posPart_nonneg a
  · have ha1 : a ∈ L (k + 1) := hmono ha
    have hb1 : b ∈ L (k + 1) := hmono hb
    refine huniq _ (mul_mem (mul_mem ha1 hx) hb1) _ (mul_mem (mul_mem ha (hF x hx)) hb)
      fun z hz => ?_
    have hbz : b * z * a ∈ L k := mul_mem (mul_mem hb hz) ha
    calc tr (a * F x * b * z) = tr (a * (F x * (b * z))) := by simp only [mul_assoc]
      _ = tr (F x * (b * z) * a) :=
          h.tr_mul_comm (k + 1) a ha1 _ (mul_mem (hmono (hF x hx)) (hmono (mul_mem hb hz)))
      _ = tr (F x * (b * z * a)) := by simp only [mul_assoc]
      _ = tr (x * (b * z * a)) := hFtr x hx _ hbz
      _ = tr (x * (b * z) * a) := by simp only [mul_assoc]
      _ = tr (a * (x * (b * z))) :=
          (h.tr_mul_comm (k + 1) a ha1 _ (mul_mem hx (hmono (mul_mem hb hz)))).symm
      _ = tr (a * x * b * z) := by simp only [mul_assoc]
  · exact huniq a (hmono ha) a ha fun z _ => rfl
  · have h1 := hFtr x hx 1 (one_mem (L k))
    rwa [mul_one, mul_one] at h1

end Subfactor
