/-
The cohomology of a pair `(X × Y, X × B)`: sums of cross products.
-/
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.RelativeCohomology.PairFamily
import Canon.Lemmas.SingularHomology.CycleGenerators

/-!
# The Künneth theorem for a relative product, on cochains

Let the homology of `X` with coefficients in a field be finite dimensional.  A relative cocycle of
`(X × Y, X × B)` differs by a relative coboundary from a finite sum of cross products of cocycles of
`X` and relative cocycles of `(Y, B)`.  A projection of the chains of `X` to finitely many cycles,
homotopic to the identity, is applied to the first variable of the values of the cocycle on cross
products of simplices.

## Main results

* `AlgebraicTopology.ProductKunneth.exists_sum_cross`: over a field.
* `AlgebraicTopology.ProductKunneth.exists_sum_cross_modTwo`: modulo two, for a space with integral
  homology of finite type.
-/

open CategoryTheory Simplicial Opposite

universe u w

noncomputable section

namespace AlgebraicTopology.ProductKunneth

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### A projection to finitely many cycles -/

section Field

variable {k : Type w} [Field k]

/-- A complex of vector spaces is the image of a projection up to homotopy, and the projection
kills the boundaries and has cycles as values. -/
theorem exists_homotopyProjection {C : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)]
    (d : ∀ n, C (n + 1) →ₗ[k] C n) (hd : ∀ n x, d n (d (n + 1) x) = 0) :
    ∃ (T : ∀ n, C n →ₗ[k] C (n + 1)) (P : ∀ n, C n →ₗ[k] C n),
      (∀ x, P 0 x = x - d 0 (T 0 x)) ∧
      (∀ n x, P (n + 1) x = x - d (n + 1) (T (n + 1) x) - T n (d n x)) ∧
      (∀ n x, P n (d n x) = 0) ∧ (∀ n x, d n (P (n + 1) x) = 0) ∧
      (∀ W : Submodule k (C 0), FiniteDimensional k W → ⊤ ≤ W ⊔ LinearMap.range (d 0) →
        FiniteDimensional k (LinearMap.range (P 0))) ∧
      (∀ n, ∀ W : Submodule k (C (n + 1)), FiniteDimensional k W →
        LinearMap.ker (d n) ≤ W ⊔ LinearMap.range (d (n + 1)) →
          FiniteDimensional k (LinearMap.range (P (n + 1)))) := by
  have hT : ∀ n, ∃ T : C n →ₗ[k] C (n + 1), ∀ x, d n (T (d n x)) = d n x := fun n => by
    obtain ⟨s, hs⟩ := (d n).rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_rangeRestrict _)
    obtain ⟨T, hT⟩ := LinearMap.exists_extend s
    refine ⟨T, fun x => ?_⟩
    have h1 := LinearMap.congr_fun hT ⟨_, LinearMap.mem_range_self (d n) x⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply] at h1
    rw [h1]
    exact congrArg Subtype.val (LinearMap.congr_fun hs _)
  choose T hT using hT
  let Q : ∀ n, C n →ₗ[k] C n := fun n => match n with
    | 0 => LinearMap.id - d 0 ∘ₗ T 0
    | n + 1 => LinearMap.id - d (n + 1) ∘ₗ T (n + 1) - T n ∘ₗ d n
  have hQ0 : ∀ x, Q 0 x = x - d 0 (T 0 x) := fun x => rfl
  have hQ1 : ∀ n x, Q (n + 1) x = x - d (n + 1) (T (n + 1) x) - T n (d n x) := fun n x => rfl
  have hQd : ∀ n x, Q n (d n x) = 0 := fun n x => by
    cases n with
    | zero => rw [hQ0, hT, sub_self]
    | succ n => rw [hQ1, hT, sub_self, hd, map_zero, sub_zero]
  have hdQ : ∀ n x, d n (Q (n + 1) x) = 0 := fun n x => by
    rw [hQ1, map_sub, map_sub, hd, hT, sub_zero, sub_self]
  refine ⟨fun n => T n + Q (n + 1) ∘ₗ T n, fun n => Q n ∘ₗ Q n, fun x => ?_, fun n x => ?_,
    fun n x => ?_, fun n x => hdQ n _, fun W hW hW' => ?_, fun n W hW hW' => ?_⟩
  · have h1 : Q 0 (Q 0 x) = Q 0 x := by
      conv_lhs => rw [hQ0 x, map_sub]
      exact (congrArg (Q 0 x - ·) (hQd 0 _)).trans (sub_zero _)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, hdQ, add_zero]
    rw [h1, hQ0]
  · have h1 : Q (n + 1) (Q (n + 1) x) = Q (n + 1) x - Q (n + 1) (T n (d n x)) := by
      conv_lhs => rw [hQ1 n x, map_sub, map_sub]
      exact congrArg (· - Q (n + 1) (T n (d n x)))
        ((congrArg (Q (n + 1) x - ·) (hQd (n + 1) _)).trans (sub_zero _))
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, hdQ, add_zero]
    rw [h1, hQ1 n x]
    abel
  · rw [LinearMap.comp_apply, hQd, map_zero]
  · refine Submodule.finiteDimensional_of_le (S₂ := W.map (Q 0)) ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨w, hw, _, ⟨y, rfl⟩, e⟩ := Submodule.mem_sup.1 (hW' (Submodule.mem_top (x := Q 0 x)))
    exact ⟨w, hw, by
      rw [LinearMap.comp_apply, ← e, map_add]
      exact ((congrArg (Q 0 w + ·) (hQd 0 y)).trans (add_zero _)).symm⟩
  · refine Submodule.finiteDimensional_of_le (S₂ := W.map (Q (n + 1))) ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨w, hw, _, ⟨y, rfl⟩, e⟩ := Submodule.mem_sup.1
      (hW' (LinearMap.mem_ker.2 (hdQ n x)))
    exact ⟨w, hw, by
      rw [LinearMap.comp_apply, ← e, map_add]
      exact ((congrArg (Q (n + 1) w + ·) (hQd (n + 1) y)).trans (add_zero _)).symm⟩

/-- An endomorphism of finite rank in coordinates. -/
theorem exists_sum_smul_eq {V : Type*} [AddCommGroup V] [Module k V] (P : V →ₗ[k] V)
    (hP : FiniteDimensional k (LinearMap.range P)) :
    ∃ (d : ℕ) (a : Fin d → V →ₗ[k] k) (z : Fin d → V), (∀ x, P x = ∑ i, a i x • z i) ∧
      (∀ i, z i ∈ LinearMap.range P) ∧ ∀ i x, P x = 0 → a i x = 0 := by
  let e := Module.finBasis k (LinearMap.range P)
  refine ⟨_, fun i => e.coord i ∘ₗ P.rangeRestrict, fun i => e i, fun x => ?_, fun i => (e i).2,
    fun i x hx => ?_⟩
  · have h := congrArg Subtype.val (e.sum_repr (P.rangeRestrict x))
    refine h.symm.trans ?_
    rw [← Submodule.subtype_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  · rw [LinearMap.comp_apply, show P.rangeRestrict x = 0 from Subtype.ext hx, map_zero]

variable (k X) in
/-- The boundary of the singular chains with coefficients in a field. -/
def fieldBoundary (n : ℕ) : ((TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌ →₀ k) →ₗ[k]
    ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ k) :=
  Finsupp.linearCombination k fun σ => ∑ i : Fin (n + 2),
    ((-1) ^ (i : ℕ) : ℤ) • Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) 1

/-- The value of a coboundary is the value on the boundary. -/
theorem linearCombination_singularCoboundary {V : Type*} [AddCommGroup V] [Module k V] {n : ℕ}
    (f : singularCochain X V n) (x : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌ →₀ k) :
    Finsupp.linearCombination k (singularCoboundary k X V n f) x =
      Finsupp.linearCombination k f (fieldBoundary X k n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single σ c =>
    rw [fieldBoundary, Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul,
      map_sum]
    refine congrArg (c • ·) ((show singularCoboundary k X V n f σ = ∑ i : Fin (n + 2),
      ((-1) ^ (i : ℕ) : ℤ) • f ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) from rfl).trans
      (Finset.sum_congr rfl fun i _ => ?_))
    rw [map_zsmul, Finsupp.linearCombination_single, one_smul]

/-- A linear map is the linear extension of its values on single simplices. -/
theorem linearCombination_apply_single {S V : Type*} [AddCommGroup V] [Module k V]
    (A : (S →₀ k) →ₗ[k] V) (x : S →₀ k) :
    Finsupp.linearCombination k (fun σ => A (Finsupp.single σ 1)) x = A x := by
  conv_rhs => rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finsupp.smul_single_one, map_smul]
  rfl

/-- The boundary of a boundary vanishes. -/
theorem fieldBoundary_fieldBoundary (n : ℕ) (x : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 2⦌ →₀ k) :
    fieldBoundary X k n (fieldBoundary X k (n + 1) x) = 0 := by
  have h := linearCombination_apply_single (LinearMap.id (R := k)
    (M := (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ k)) (fieldBoundary X k n
      (fieldBoundary X k (n + 1) x))
  rw [← linearCombination_singularCoboundary, ← linearCombination_singularCoboundary,
    singularCoboundary_sq_apply] at h
  refine h.symm.trans ?_
  simp

/-! ### The decomposition -/

/-- The homotopy of the first factor, on families. -/
theorem biCoboundary_homotopy {n : ℕ} {β : Bicochain k X Y}
    (hβ : ∀ p q, p + q = n + 2 → biCoboundary β p q = 0)
    (T : ∀ p, ((TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ →₀ k) →ₗ[k]
      ((TopCat.toSSet.obj (TopCat.of X)) _⦋p + 1⦌ →₀ k))
    (P : ∀ p, ((TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ →₀ k) →ₗ[k]
      ((TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ →₀ k))
    (hP0 : ∀ x, P 0 x = x - fieldBoundary X k 0 (T 0 x))
    (hP1 : ∀ p x, P (p + 1) x =
      x - fieldBoundary X k (p + 1) (T (p + 1) x) - T p (fieldBoundary X k p x))
    (p q : ℕ) (hpq : p + q = n + 1) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌) :
    biCoboundary (fun p q σ => Finsupp.linearCombination k (β (p + 1) q)
        (T p (Finsupp.single σ 1))) p q σ =
      β p q σ - Finsupp.linearCombination k (β p q) (P p (Finsupp.single σ 1)) := by
  set η : Bicochain k X Y := fun p q σ => Finsupp.linearCombination k (β (p + 1) q)
    (T p (Finsupp.single σ 1))
  -- the coboundary of the second factor
  have hright : Finsupp.linearCombination k (rightCoboundary β (p + 1) q)
      (T p (Finsupp.single σ 1)) = rightCoboundary η p q σ := by
    cases q with
    | zero => simp [rightCoboundary]
    | succ q =>
      change _ = singularCoboundary k Y k q (Finsupp.linearCombination k (β (p + 1) q)
        (T p (Finsupp.single σ 1)))
      rw [Finsupp.apply_linearCombination]
      rfl
  have hrel : Finsupp.linearCombination k (β p q) (fieldBoundary X k p (T p (Finsupp.single σ 1))) =
      (-1 : ℤ) ^ p • rightCoboundary η p q σ := by
    rw [← linearCombination_singularCoboundary, ← hright]
    have h := hβ (p + 1) q (by omega)
    have h' : singularCoboundary k X (singularCochain Y k q) p (β p q) =
        (-1 : ℤ) ^ p • rightCoboundary β (p + 1) q := by
      have h2 := eq_neg_of_add_eq_zero_left h
      rw [pow_succ, mul_neg_one, neg_smul, neg_neg] at h2
      exact h2
    rw [h']
    simp only [Finsupp.linearCombination_apply, Finsupp.smul_sum, Pi.smul_apply,
      smul_comm _ ((-1 : ℤ) ^ p)]
  rw [biCoboundary, Pi.add_apply, Pi.smul_apply, ← hrel]
  cases p with
  | zero =>
    change (0 : singularCochain Y k q) + _ = _
    rw [hP0, map_sub, Finsupp.linearCombination_single, one_smul, sub_sub_cancel, zero_add]
  | succ p =>
    have hleft : leftCoboundary η (p + 1) q σ = Finsupp.linearCombination k (β (p + 1) q)
        (T p (fieldBoundary X k p (Finsupp.single σ 1))) := by
      have h := linearCombination_singularCoboundary (k := k) (η p q) (Finsupp.single σ 1)
      rw [Finsupp.linearCombination_single, one_smul] at h
      refine h.trans ?_
      generalize fieldBoundary X k p (Finsupp.single σ 1) = x
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
      | single τ c =>
        rw [Finsupp.linearCombination_single, ← Finsupp.smul_single_one, map_smul, map_smul]
    rw [hleft, hP1, map_sub, map_sub, Finsupp.linearCombination_single, one_smul]
    abel

/-- **The Künneth theorem on cochains.**  Let `X` have finite dimensional homology over a field, up
to degree `n + 1`.  A relative cocycle of `(X × Y, X × B)` of this degree is a finite sum of cross
products of a cocycle of `X` and a relative cocycle of `(Y, B)`, up to a relative coboundary. -/
theorem exists_sum_cross {n : ℕ}
    (h0 : ∃ W : Submodule k ((TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ →₀ k), FiniteDimensional k W ∧
      ⊤ ≤ W ⊔ LinearMap.range (fieldBoundary X k 0))
    (h1 : ∀ p, ∃ W : Submodule k ((TopCat.toSSet.obj (TopCat.of X)) _⦋p + 1⦌ →₀ k),
      FiniteDimensional k W ∧ LinearMap.ker (fieldBoundary X k p) ≤
        W ⊔ LinearMap.range (fieldBoundary X k (p + 1)))
    {B : Set Y} {φ : singularCochain (X × Y) k (n + 1)}
    (hφ : φ ∈ relativeCocycles k (X × Y) k (Prod.snd ⁻¹' B) (n + 1)) :
    ∃ (d : ℕ → ℕ) (a : ∀ p, Fin (d p) → singularCochain X k p)
      (b : ∀ p, Fin (d p) → singularCochain Y k (n + 1 - p)),
      (∀ p i, a p i ∈ singularCocyclesB k X k p) ∧
      (∀ p ≤ n + 1, ∀ i, b p i ∈ relativeCocycles k Y k B (n + 1 - p)) ∧
      φ - ∑ p ∈ Finset.range (n + 2), ∑ i, cochainCupAux (LinearMap.mul k k) p (n + 1 - p) (n + 1)
          (singularCochainMap k k p (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) (a p i))
          (singularCochainMap k k (n + 1 - p) (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)) (b p i)) ∈
        relativeCoboundaries k (X × Y) k (Prod.snd ⁻¹' B) (n + 1) := by
  obtain ⟨T, P, hP0, hP1, hPd, hdP, hf0, hf1⟩ :=
    exists_homotopyProjection (C := fun n => (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ k)
      (fieldBoundary X k) fieldBoundary_fieldBoundary
  have hfin : ∀ p, FiniteDimensional k (LinearMap.range (P p)) := fun p => by
    cases p with
    | zero =>
      obtain ⟨W, hW, hW'⟩ := h0
      exact hf0 W hW hW'
    | succ p =>
      obtain ⟨W, hW, hW'⟩ := h1 p
      exact hf1 p W hW hW'
  let β := crossValue φ
  have hβ : ∀ p q, p + q = n + 2 → biCoboundary β p q = 0 := fun p q h =>
    biCoboundary_crossValue hφ.2 h
  choose d a z haz hz ha using fun p => exists_sum_smul_eq (P p) (hfin p)
  obtain ⟨ψ, hψB, hψ⟩ := exists_sub_cutValue_crossValue hφ.1 hφ.2
  -- the families of the homotopy and of the projection
  let η : Bicochain k X Y := fun p q σ => Finsupp.linearCombination k (β (p + 1) q)
    (T p (Finsupp.single σ 1))
  let γ : Bicochain k X Y := fun p q σ => Finsupp.linearCombination k (β p q)
    (P p (Finsupp.single σ 1))
  have hcut : singularCoboundary k (X × Y) k n (cutValue η n) =
      cutValue β (n + 1) - cutValue γ (n + 1) := by
    rw [singularCoboundary_cutValue, cutValue_congr (γ' := fun p q σ => β p q σ - γ p q σ)
      fun p q hpq => funext fun σ => biCoboundary_homotopy hβ T P hP0 hP1 p q hpq σ]
    funext ρ
    rw [Pi.sub_apply, cutValue_apply, cutValue_apply, cutValue_apply, ← Finset.sum_sub_distrib]
    rfl
  have hlin : ∀ p q x, Finsupp.linearCombination k (β p q) x ∈ relativeCochains k Y k B q :=
    fun p q x => by
      rw [Finsupp.linearCombination_apply]
      exact Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (crossValue_mem hφ.1 p q σ)
  refine ⟨d, fun p i σ => a p i (Finsupp.single σ 1),
    fun p i => Finsupp.linearCombination k (β p (n + 1 - p)) (z p i), fun p i => ?_,
    fun p hp i => ⟨hlin _ _ _, ?_⟩, cutValue η n - ψ,
    Submodule.sub_mem _ (cutValue_mem (fun p q σ => hlin _ _ _) n) hψB, ?_⟩
  · refine LinearMap.mem_ker.2 (funext fun σ => ?_)
    have h := linearCombination_singularCoboundary (k := k)
      (fun σ => a p i (Finsupp.single σ 1)) (Finsupp.single σ 1)
    rw [Finsupp.linearCombination_single, one_smul, linearCombination_apply_single] at h
    exact h.trans (ha p i _ (hPd p _))
  · obtain ⟨x, hx⟩ := hz p i
    have hleft : Finsupp.linearCombination k (leftCoboundary β p (n + 1 - p + 1)) (z p i) = 0 := by
      cases p with
      | zero =>
        change Finsupp.linearCombination k
          (0 : singularCochain X (singularCochain Y k _) 0) _ = 0
        simp
      | succ p =>
        refine (linearCombination_singularCoboundary (k := k)
          (β p (n + 1 - (p + 1) + 1)) _).trans ?_
        rw [← hx, hdP, map_zero]
    have hrel := eq_neg_of_add_eq_zero_right (hβ p (n + 1 - p + 1) (by omega))
    have hright : rightCoboundary β p (n + 1 - p + 1) =
        -((-1 : ℤ) ^ p • leftCoboundary β p (n + 1 - p + 1)) := by
      rw [← smul_neg, ← hrel, smul_smul, ← pow_add, Even.neg_one_pow ⟨p, rfl⟩, one_smul]
    refine LinearMap.mem_ker.2 ((Finsupp.apply_linearCombination k _ _ _).trans ?_)
    change Finsupp.linearCombination k (rightCoboundary β p (n + 1 - p + 1)) (z p i) = 0
    rw [hright]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.neg_apply, Pi.smul_apply, smul_neg,
      Finset.sum_neg_distrib, smul_comm _ ((-1 : ℤ) ^ p), ← Finset.smul_sum] at hleft ⊢
    rw [hleft, smul_zero, neg_zero]
  · rw [map_sub, hcut, hψ]
    have hγ : cutValue γ (n + 1) = ∑ p ∈ Finset.range (n + 2), ∑ i,
        cochainCupAux (LinearMap.mul k k) p (n + 1 - p) (n + 1)
          (singularCochainMap k k p (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X))
            fun σ => a p i (Finsupp.single σ 1))
          (singularCochainMap k k (n + 1 - p) (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y))
            (Finsupp.linearCombination k (β p (n + 1 - p)) (z p i))) := by
      funext ρ
      rw [cutValue_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [γ, haz, map_sum, map_smul, Finset.sum_apply]
      rfl
    rw [hγ]
    abel

end Field

/-! ### Coefficients modulo two -/

section ModTwo

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- Reduction of integral chains modulo two. -/
def reduceChain (n : ℕ) : singularChain X n →+ ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ ZMod 2) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2))

/-- Every chain modulo two is the reduction of an integral chain. -/
theorem reduceChain_surjective (n : ℕ) : Function.Surjective (reduceChain X n) :=
  Finsupp.mapRange_surjective _ (map_zero _) ZMod.intCast_surjective

/-- The reduction of a chain vanishes if and only if the chain is even. -/
theorem exists_two_smul_of_reduceChain_eq_zero {n : ℕ} {c : singularChain X n}
    (hc : reduceChain X n c = 0) : ∃ w : singularChain X n, c = (2 : ℤ) • w := by
  refine ⟨c.mapRange (· / 2) rfl, Finsupp.ext fun σ => ?_⟩
  have h := DFunLike.congr_fun hc σ
  have h' : ((c σ : ℤ) : ZMod 2) = 0 := h
  rw [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
  exact (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h')).symm

/-- Reduction commutes with the boundary. -/
theorem fieldBoundary_reduceChain (n : ℕ) (c : singularChain X (n + 1)) :
    fieldBoundary X (ZMod 2) n (reduceChain X (n + 1) c) =
      reduceChain X n (singularChainBoundary X (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => simp only [map_add, h, h']
  | single σ r =>
    have h1 : ∀ {m : ℕ} (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) (s : ℤ),
        reduceChain X m (Finsupp.single τ s) = Finsupp.single τ (s : ZMod 2) := fun τ s =>
      Finsupp.mapRange_single (hf := map_zero _)
    rw [h1, singularChainBoundary_single_succ, map_sum, fieldBoundary,
      Finsupp.linearCombination_single, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, h1, smul_comm, Finsupp.smul_single_one]

/-- The reductions of the chains of a finitely generated group lie in a finite dimensional space. -/
theorem exists_finiteDimensional_reduceChain {n : ℕ} {V : Submodule ℤ (singularChain X n)}
    (hV : V.FG) : ∃ W : Submodule (ZMod 2) ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ ZMod 2),
      FiniteDimensional (ZMod 2) W ∧ ∀ c ∈ V, reduceChain X n c ∈ W := by
  obtain ⟨S, rfl⟩ := hV
  refine ⟨Submodule.span (ZMod 2) (reduceChain X n '' S),
    FiniteDimensional.span_of_finite _ (S.finite_toSet.image _), fun c hc => ?_⟩
  induction hc using Submodule.span_induction with
  | mem c hc => exact Submodule.subset_span ⟨c, hc, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [map_zsmul]; exact zsmul_mem ha r

/-- **Finite type modulo two.**  Where the integral homology is of finite type, the homology modulo
two is. -/
theorem exists_finiteDimensional_cycles {N : ℕ} (h : IsHomologyFinite X N) (p : ℕ) :
    ∃ W : Submodule (ZMod 2) ((TopCat.toSSet.obj (TopCat.of X)) _⦋p + 1⦌ →₀ ZMod 2),
      FiniteDimensional (ZMod 2) W ∧ LinearMap.ker (fieldBoundary X (ZMod 2) p) ≤
        W ⊔ LinearMap.range (fieldBoundary X (ZMod 2) (p + 1)) := by
  classical
  obtain ⟨G, hG, -, hG'⟩ := h.exists_fg_cycles p
  obtain ⟨H, hH, -, hH'⟩ := h.exists_fg_cycles (p + 1)
  -- the cycles of the group the doubles of which are boundaries
  let D : Submodule ℤ (singularChain X p) :=
    G ⊓ (LinearMap.range (singularChainBoundary X (p + 1))).comap (LinearMap.lsmul ℤ _ 2)
  obtain ⟨S, hS⟩ : D.FG := hG.of_le inf_le_left
  have hv : ∀ g : singularChain X p, ∃ v, g ∈ D → singularChainBoundary X (p + 1) v = (2 : ℤ) • g :=
    fun g => by
      by_cases hg : g ∈ D
      · obtain ⟨v, hv⟩ := hg.2
        exact ⟨v, fun _ => hv⟩
      · exact ⟨0, fun h => absurd h hg⟩
  choose v hv using hv
  have hspan : ∀ g ∈ D, ∃ w ∈ Submodule.span ℤ (v '' S),
      singularChainBoundary X (p + 1) w = (2 : ℤ) • g := fun g hg => by
    rw [← hS] at hg
    induction hg using Submodule.span_induction with
    | mem g hg => exact ⟨v g, Submodule.subset_span ⟨g, hg, rfl⟩,
        hv g (hS ▸ Submodule.subset_span hg)⟩
    | zero => exact ⟨0, Submodule.zero_mem _, by rw [map_zero, smul_zero]⟩
    | add a b _ _ ha hb =>
      obtain ⟨x, hx, hx'⟩ := ha
      obtain ⟨y, hy, hy'⟩ := hb
      exact ⟨x + y, Submodule.add_mem _ hx hy, by rw [map_add, hx', hy', smul_add]⟩
    | smul r a _ ha =>
      obtain ⟨x, hx, hx'⟩ := ha
      exact ⟨r • x, Submodule.smul_mem _ _ hx, by rw [map_zsmul, hx', smul_comm]⟩
  obtain ⟨W, hW, hW'⟩ := exists_finiteDimensional_reduceChain
    (V := H ⊔ Submodule.span ℤ (v '' S)) (hH.sup ⟨S.image v, by rw [Finset.coe_image]⟩)
  refine ⟨W, hW, fun x hx => ?_⟩
  obtain ⟨c, rfl⟩ := reduceChain_surjective (p + 1) x
  have hx' := LinearMap.mem_ker.1 hx
  rw [fieldBoundary_reduceChain] at hx'
  obtain ⟨w, hw⟩ := exists_two_smul_of_reduceChain_eq_zero hx'
  have hwc : singularChainBoundary X p w = 0 := by
    have h2 : (2 : ℤ) • singularChainBoundary X p w = 0 := by
      rw [← map_zsmul, ← hw, singularChainBoundary_singularChainBoundary_succ]
    exact Finsupp.ext fun σ => (mul_eq_zero.1 (DFunLike.congr_fun h2 σ)).resolve_left two_ne_zero
  obtain ⟨g, hg, _, ⟨y, rfl⟩, hgy⟩ := Submodule.mem_sup.1 (hG' (LinearMap.mem_ker.2 hwc))
  have h2g : singularChainBoundary X (p + 1) (c - (2 : ℤ) • y) = (2 : ℤ) • g := by
    rw [map_sub, map_zsmul, hw, ← hgy, smul_add, add_sub_cancel_right]
  obtain ⟨u, hu, hu'⟩ := hspan g ⟨hg, ⟨_, h2g⟩⟩
  obtain ⟨e, he, f', ⟨f, hf⟩, hef⟩ := Submodule.mem_sup.1 (hH' (LinearMap.mem_ker.2
    (show singularChainBoundary X (p + 1) (c - (2 : ℤ) • y - u) = 0 by
      rw [map_sub, h2g, hu', sub_self])))
  have hc : c = e + u + f' + (2 : ℤ) • y := by
    rw [show e + u + f' + (2 : ℤ) • y = e + f' + u + (2 : ℤ) • y by abel, hef]
    abel
  have h2 : reduceChain X (p + 1) ((2 : ℤ) • y) = 0 := by
    rw [map_zsmul]
    exact Finsupp.ext fun σ => by
      rw [Finsupp.smul_apply, zsmul_eq_mul, show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul]; rfl
  refine Submodule.mem_sup.2 ⟨reduceChain X (p + 1) (e + u),
    hW' _ (Submodule.add_mem_sup he hu), reduceChain X (p + 1) f',
    ⟨reduceChain X _ f, (fieldBoundary_reduceChain _ f).trans (congrArg _ hf)⟩, ?_⟩
  rw [hc, map_add (reduceChain X (p + 1)) (e + u + f'), h2, add_zero, map_add _ (e + u)]

/-- The same in degree zero, where every chain is a cycle. -/
theorem exists_finiteDimensional_cycles_zero {N : ℕ} (h : IsHomologyFinite X N) :
    ∃ W : Submodule (ZMod 2) ((TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ →₀ ZMod 2),
      FiniteDimensional (ZMod 2) W ∧ ⊤ ≤ W ⊔ LinearMap.range (fieldBoundary X (ZMod 2) 0) := by
  obtain ⟨G, hG, -, hG'⟩ := h.exists_fg_cycles 0
  obtain ⟨W, hW, hW'⟩ := exists_finiteDimensional_reduceChain hG
  refine ⟨W, hW, fun x _ => ?_⟩
  obtain ⟨c, rfl⟩ := reduceChain_surjective 0 x
  obtain ⟨e, he, f', ⟨f, hf⟩, hef⟩ := Submodule.mem_sup.1
    (hG' (LinearMap.mem_ker.2 (show singularChainBoundary X 0 c = 0 from rfl)))
  refine Submodule.mem_sup.2 ⟨reduceChain X 0 e, hW' _ he, reduceChain X 0 f',
    ⟨reduceChain X _ f, (fieldBoundary_reduceChain _ f).trans (congrArg _ hf)⟩, ?_⟩
  rw [← hef, map_add]

/-- **The Künneth theorem modulo two, on cochains.**  Let the integral homology of `X` be of finite
type.  A relative cocycle modulo two of `(X × Y, X × B)` of positive degree is a finite sum of cross
products of cocycles of `X` and relative cocycles of `(Y, B)`, up to a relative coboundary. -/
theorem exists_sum_cross_modTwo {N n : ℕ} (h : IsHomologyFinite X N) {B : Set Y}
    {φ : singularCochain (X × Y) (ZMod 2) (n + 1)}
    (hφ : φ ∈ relativeCocycles (ZMod 2) (X × Y) (ZMod 2) (Prod.snd ⁻¹' B) (n + 1)) :
    ∃ (d : ℕ → ℕ) (a : ∀ p, Fin (d p) → singularCochain X (ZMod 2) p)
      (b : ∀ p, Fin (d p) → singularCochain Y (ZMod 2) (n + 1 - p)),
      (∀ p i, a p i ∈ singularCocyclesB (ZMod 2) X (ZMod 2) p) ∧
      (∀ p ≤ n + 1, ∀ i, b p i ∈ relativeCocycles (ZMod 2) Y (ZMod 2) B (n + 1 - p)) ∧
      φ - ∑ p ∈ Finset.range (n + 2), ∑ i,
        cochainCupAux (LinearMap.mul (ZMod 2) (ZMod 2)) p (n + 1 - p) (n + 1)
          (singularCochainMap (ZMod 2) (ZMod 2) p
            (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) (a p i))
          (singularCochainMap (ZMod 2) (ZMod 2) (n + 1 - p)
            (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)) (b p i)) ∈
        relativeCoboundaries (ZMod 2) (X × Y) (ZMod 2) (Prod.snd ⁻¹' B) (n + 1) :=
  exists_sum_cross (exists_finiteDimensional_cycles_zero h) (exists_finiteDimensional_cycles h) hφ

end ModTwo

end AlgebraicTopology.ProductKunneth
