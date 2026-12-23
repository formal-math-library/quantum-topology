/-
A connection with a polynomial frame along a path of regular slices.
-/
import Canon.Lemmas.StatementNotions.Transporter.Connection
import Canon.Lemmas.StatementNotions.Transporter.Eigenvectors
import Canon.Lemmas.StatementNotions.Transporter.Horizontal
import Canon.Lemmas.StatementNotions.Transporter.RootLine
import Canon.Lemmas.StatementNotions.Transporter.Solomon
import Canon.Lemmas.StatementNotions.Transporter.Time
import Canon.Lemmas.StatementNotions.Transporter.TorusSlice

/-!
# A connection with a polynomial frame

Let `m` be a polynomial path of maps from the vector space of a Kostant slice to the regular
elements of the Lie algebra, along which the invariant functions are constant.  Its derivative is
`⁅a, m⁆` for a polynomial `a`.  Over the Lie algebra of a torus the roots have polynomial
eigenvectors, and for a suitable `a` the bracket with `a` is the derivative of these and of the
gradients of the invariant functions, which span the Lie algebra at a general point.

## Main results

* `StatementNotions.exists_frame`: the element `a` and the eigenvectors and gradients.
-/

noncomputable section

open HopfAlgebra LieAlgebra Module RootPairing TensorProduct WithConv

universe u

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A polynomial with coefficients in a vector space that has no values but zero is zero. -/
theorem eq_zero_of_forall_sum_pow_smul_eq_zero {K L : Type*} [Field K] [Infinite K]
    [AddCommGroup L] [Module K L] {N : ℕ} {c : ℕ → L}
    (h : ∀ s : K, ∑ n ∈ Finset.range N, s ^ n • c n = 0) {n : ℕ} (hn : n < N) : c n = 0 := by
  refine (forall_dual_apply_eq_zero_iff K _).1 fun l ↦ ?_
  have h1 : ∑ n ∈ Finset.range N, Polynomial.C (l (c n)) * Polynomial.X ^ n = 0 :=
    Polynomial.funext fun s ↦ by
      rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← map_zero l, ← h s, map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_smul,
        smul_eq_mul, mul_comm]
  have h2 := congrArg (Polynomial.coeff · n) h1
  simpa only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range, hn, if_true, Polynomial.coeff_zero] using h2

/-- The product of a polynomial function and a polynomial map. -/
theorem isPolynomialMap_smul {K V L : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup L] [Module K L] {p : V → K} (hp : p ∈ polynomialFunctions K V) {τ : V → L}
    (hτ : IsPolynomialMap K τ) : IsPolynomialMap K fun v ↦ p v • τ v := fun l ↦ by
  convert mul_mem hp (hτ l) using 1
  exact funext fun v ↦ map_smul l _ _

section Correction

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {H : Type*} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [IsKilling k (PointDerivation k H)] {V : Type*}
  [AddCommGroup V] [Module k V]

/-- The correction of a connection: a combination of gradients of invariants. -/
theorem exists_sum_pow_gradient (m : FunctionRing k (k × V) ⊗[k] PointDerivation k H) {N : ℕ}
    {r : Fin N → ℕ} {q P : ∀ n, Fin (r n) → PointDerivation k H → k}
    (hqP : ∀ n j, q n j ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions ∧
      P n j ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions) :
    ∃ Λ : FunctionRing k (k × V) ⊗[k] PointDerivation k H,
      (∀ s v, valueAt (s, v) Λ = ∑ n : Fin N, s ^ (n : ℕ) •
        ∑ j, q n j (valueAt (s, v) m) • gradient (P n j) (valueAt (s, v) m)) ∧ ⁅Λ, m⁆ = 0 := by
  have hfst : (fun z : k × V ↦ z.1) ∈ polynomialFunctions k (k × V) :=
    Algebra.subset_adjoin ⟨LinearMap.fst k k V, rfl⟩
  obtain ⟨Λ, hΛ⟩ := exists_valueAt_eq (K := k) (τ := fun z : k × V ↦ ∑ n : Fin N, z.1 ^ (n : ℕ) •
      ∑ j, q n j (valueAt z m) • gradient (P n j) (valueAt z m)) <|
    .sum _ fun n _ ↦ isPolynomialMap_smul (pow_mem hfst n) <|
    .sum _ fun j _ ↦ isPolynomialMap_smul ((isPolynomialMap_valueAt m).comp_mem (hqP n j).1.1)
      ((isPolynomialMap_gradient (hqP n j).2.1).comp (isPolynomialMap_valueAt m))
  refine ⟨Λ, fun s v ↦ hΛ (s, v), ext_valueAt fun z ↦ ?_⟩
  rw [valueAt_lie, hΛ, map_zero, sum_lie]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [smul_lie, sum_lie, Finset.sum_eq_zero, smul_zero]
  intro j _
  rw [smul_lie, lie_gradient_eq_zero (hqP n j).2 (lie_self _), smul_zero]

end Correction

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [IsKilling k (PointDerivation k H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*} [AddCommGroup Y] [Finite ι]
  {R : RootDatum ι X Y} [R.IsReduced] {F : RootDecomposition φ R} {b : R.Base}
  {y : PointDerivation k (AddMonoidAlgebra k X)} {e h f : PointDerivation k H}

omit [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [IsKilling k (PointDerivation k H)] [Module.Finite ℤ X] [R.IsReduced] in
/-- The eigenvectors of a conjugate of a general element for the value of a root. -/
theorem exists_smul_adjoint_rootVec_eq (F : RootDecomposition φ R)
    {x : PointDerivation k (AddMonoidAlgebra k X)} {i : ι}
    (h0 : characterDifferential (R.root i) x ≠ 0)
    (h : ∀ j, j ≠ i → characterDifferential (R.root j) x ≠ characterDifferential (R.root i) x)
    (g : WithConv (H →ₐ[k] k)) {w : PointDerivation k H}
    (hw : ⁅lieAdjointRepresentation k H g (PointDerivation.map φ x), w⁆ =
      characterDifferential (R.root i) x • w) :
    ∃ c : k, c • lieAdjointRepresentation k H g (F.rootVec i) = w := by
  obtain ⟨c, hc⟩ := exists_smul_rootVec_eq F h0 h (w := lieAdjointRepresentation k H g⁻¹ w) (by
    have h1 := congrArg (lieAdjointRepresentation k H g⁻¹) hw
    rw [map_smul] at h1
    refine Eq.trans ?_ h1
    refine Eq.trans ?_ (PointDerivation.adjoint_bracket (g⁻¹).ofConv _ w).symm
    exact congrArg (⁅·, lieAdjointRepresentation k H g⁻¹ w⁆)
      ((lieAdjointRepresentation k H).inv_self_apply g _).symm)
  exact ⟨c, by rw [← map_smul, hc, Representation.self_inv_apply]⟩

omit [ConnectedSpace (PrimeSpectrum H)] [Module.Finite ℤ X] [R.IsReduced] in
/-- The combinations of gradients of invariants that give a field on the torus act on the
eigenvectors by its values. -/
theorem lie_sum_pow_gradient_eq (F : RootDecomposition φ R) {N : ℕ} {r : Fin N → ℕ}
    {q P : ∀ n, Fin (r n) → PointDerivation k H → k}
    (hqP : ∀ n j, q n j ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions ∧
      P n j ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions)
    {x : PointDerivation k (AddMonoidAlgebra k X)}
    {c : Fin N → PointDerivation k (AddMonoidAlgebra k X)}
    (hc : ∀ n, PointDerivation.map φ (c n) =
      ∑ j, q n j (PointDerivation.map φ x) • gradient (P n j) (PointDerivation.map φ x)) {i : ι}
    (h0 : characterDifferential (R.root i) x ≠ 0)
    (h : ∀ j, j ≠ i → characterDifferential (R.root j) x ≠ characterDifferential (R.root i) x)
    {g : WithConv (H →ₐ[k] k)} {z w : PointDerivation k H}
    (hz : z = lieAdjointRepresentation k H g (PointDerivation.map φ x))
    (hw : ⁅z, w⁆ = characterDifferential (R.root i) x • w) (s : k) :
    ⁅∑ n : Fin N, s ^ (n : ℕ) • ∑ j, q n j z • gradient (P n j) z, w⁆ =
      characterDifferential (R.root i) (∑ n : Fin N, s ^ (n : ℕ) • c n) • w := by
  subst hz
  have h1 : ∑ n : Fin N, s ^ (n : ℕ) • ∑ j, q n j (lieAdjointRepresentation k H g
      (PointDerivation.map φ x)) • gradient (P n j) (lieAdjointRepresentation k H g
        (PointDerivation.map φ x)) =
      lieAdjointRepresentation k H g (PointDerivation.map φ (∑ n : Fin N, s ^ (n : ℕ) • c n)) := by
    simp only [map_sum, map_smul, hc, (hqP _ _).1.2 g, gradient_adjoint (hqP _ _).2]
  obtain ⟨a, rfl⟩ := exists_smul_adjoint_rootVec_eq F h0 h g hw
  rw [h1, lie_smul]
  refine Eq.trans (congrArg (a • ·) (PointDerivation.adjoint_bracket g.ofConv _ _).symm) ?_
  rw [F.lie_map_rootVec]
  refine Eq.trans (congrArg (a • ·) (map_smul (lieAdjointRepresentation k H g) _ _)) ?_
  rw [smul_comm]

omit [R.IsReduced] in
/-- The eigenvectors and some gradients of invariants span the Lie algebra at a general point. -/
theorem exists_span_eq_top (F : RootDecomposition φ R) (t : IsSl2Triple h e f)
    (he : finrank k (LinearMap.ker (ad k (PointDerivation k H) e)) = rank k (PointDerivation k H))
    {m a : FunctionRing k (k × PointDerivation k (AddMonoidAlgebra k X)) ⊗[k] PointDerivation k H}
    (hm : derive _ (timeDerivation k _) m = ⁅a, m⁆)
    (hreg : ∀ x, finrank k (LinearMap.ker (ad k (PointDerivation k H) (valueAt (0, x) m))) ≤
      rank k (PointDerivation k H))
    (hconj : ∀ x, (∀ i, characterDifferential (R.root i) x ≠ 0) →
      ∃ g, valueAt (0, x) m = lieAdjointRepresentation k H g (PointDerivation.map φ x))
    {v : ι → FunctionRing k (k × PointDerivation k (AddMonoidAlgebra k X)) ⊗[k] PointDerivation k H}
    (hv0 : ∀ i, ∃ x, valueAt (0, x) (v i) ≠ 0)
    (hv : ∀ i x, ⁅valueAt (0, x) m, valueAt (0, x) (v i)⁆ =
      characterDifferential (R.root i) x • valueAt (0, x) (v i)) :
    ∃ (n : ℕ) (v' : Fin n → FunctionRing k (k × PointDerivation k (AddMonoidAlgebra k X)) ⊗[k]
        PointDerivation k H), (∀ j, derive _ (timeDerivation k _) (v' j) = ⁅a, v' j⁆) ∧
      ∃ x₀, Submodule.span k (Set.range fun j ↦ valueAt (0, x₀) (Sum.elim v v' j)) = ⊤ := by
  have := Fintype.ofFinite ι
  obtain ⟨D, hD, hDx⟩ := exists_forall_ne_zero k R
  choose v₀ hv₀ using fun i ↦ exists_valueAt_eq ((isPolynomialMap_valueAt (v i)).comp
    (isPolynomialMap_linear (LinearMap.inr k k (PointDerivation k (AddMonoidAlgebra k X)))))
  obtain ⟨x₀, hx₀, hvx₀⟩ := exists_forall_valueAt_ne_zero (v := v₀) (fun i h ↦ by
    obtain ⟨x, hx⟩ := hv0 i
    exact hx ((hv₀ i x).symm.trans (by rw [h, map_zero]))) hD
  obtain ⟨h0, hne⟩ := hDx x₀ hx₀
  obtain ⟨g, hg⟩ := hconj x₀ h0
  let b := finBasis k (LinearMap.ker (ad k (PointDerivation k H) (valueAt (0, x₀) m)))
  choose P hP hPb using fun j ↦ exists_eq_gradient t he (hreg x₀) (b j).2
  choose v' hv' hv'P using fun j ↦ exists_derive_gradient (hP j) hm
  refine ⟨_, v', hv', x₀, eq_top_iff.2 fun w _ ↦ ?_⟩
  have hker {z} (hz : ⁅valueAt (0, x₀) m, z⁆ = 0) :
      z ∈ Submodule.span k (Set.range fun j ↦ valueAt (0, x₀) (Sum.elim v v' j)) := by
    rw [show z = _ from congrArg Subtype.val (b.sum_repr ⟨z, hz⟩).symm, Submodule.coe_sum]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr j, ?_⟩)
    exact (hv'P j _).trans (hPb j).symm
  obtain ⟨l, c, hc⟩ := F.exists_eq_add_sum (lieAdjointRepresentation k H g⁻¹ w)
  rw [← (lieAdjointRepresentation k H).self_inv_apply g w, hc, map_add, map_sum]
  refine add_mem (hker ?_) (sum_mem fun i _ ↦ ?_)
  · obtain ⟨l', hl'⟩ := exists_torusVector_eq x₀
    rw [hg, ← hl', map_torusVector]
    refine (PointDerivation.adjoint_bracket g.ofConv _ _).symm.trans ?_
    rw [lie_torusLie_torusLie, map_zero]
  · obtain ⟨c', hc'⟩ := exists_smul_adjoint_rootVec_eq F (h0 i) (hne i) g
      (by rw [← hg]; exact hv i x₀)
    have hc0 : c' ≠ 0 := fun h ↦ hvx₀ i ((hv₀ i x₀).trans (hc'.symm.trans (by rw [h, zero_smul])))
    rw [map_smul, ← inv_smul_smul₀ hc0 (lieAdjointRepresentation k H g (F.rootVec i)), hc']
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))

omit [R.IsReduced] in
/-- **The correction of a connection.**  An equivariant field on the Lie algebra of a torus gives
a polynomial map that commutes with `m` and acts on the eigenvectors of `m` by the field. -/
theorem exists_lie_eq_smul (F : RootDecomposition φ R) {V : Type*} [AddCommGroup V] [Module k V]
    {l : k × PointDerivation k (AddMonoidAlgebra k X) →
      PointDerivation k (AddMonoidAlgebra k X)} (hl : IsPolynomialMap k l)
    (hlW : ∀ w ∈ torusWeylGroup φ, ∀ s x, l (s, w x) = w (l (s, x)))
    (m : FunctionRing k (k × V) ⊗[k] PointDerivation k H) :
    ∃ Λ : FunctionRing k (k × V) ⊗[k] PointDerivation k H, ⁅Λ, m⁆ = 0 ∧
      ∀ s v x i, characterDifferential (R.root i) x ≠ 0 →
        (∀ j, j ≠ i → characterDifferential (R.root j) x ≠ characterDifferential (R.root i) x) →
        (∃ g, valueAt (s, v) m = lieAdjointRepresentation k H g (PointDerivation.map φ x)) →
        ∀ w : PointDerivation k H, ⁅valueAt (s, v) m, w⁆ = characterDifferential (R.root i) x • w →
          ⁅valueAt (s, v) Λ, w⁆ = characterDifferential (R.root i) (l (s, x)) • w := by
  have : FiniteDimensional k (PointDerivation k (AddMonoidAlgebra k X)) :=
    Module.Finite.equiv (torusLieEquiv (Module.Free.chooseBasis ℤ X)).symm
  obtain ⟨N, c, hc, hlc⟩ := exists_eq_sum_pow hl
  have hcW (n : Fin N) : ∀ w ∈ torusWeylGroup φ, ∀ x, c n (w x) = w (c n x) := fun w hw x ↦ by
    refine sub_eq_zero.1 (eq_zero_of_forall_sum_pow_smul_eq_zero (K := k)
      (c := fun n ↦ c n (w x) - w (c n x)) (fun s ↦ ?_) n.2)
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← hlc, hlW w hw, hlc, map_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun n _ ↦ map_smul w _ _
  choose r q P hqP hqc using fun n : Fin N ↦ exists_sum_gradient F (hc n) (hcW n)
  obtain ⟨Λ, hΛ, hΛm⟩ := exists_sum_pow_gradient m hqP
  refine ⟨Λ, hΛm, fun s v x i h0 hne ⟨g, hg⟩ w hw ↦ ?_⟩
  rw [hΛ, lie_sum_pow_gradient_eq F hqP (fun n ↦ hqc n x) h0 hne hg hw, hlc, Finset.sum_range]

/-- The pull-back of a map and its connection. -/
theorem exists_pullback_lie {K V T L : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup T] [Module K T] [FiniteDimensional K T] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] {τ : T → V} (hτ : IsPolynomialMap K τ)
    {m a : FunctionRing K (K × V) ⊗[K] L} (hm : derive L (timeDerivation K V) m = ⁅a, m⁆) :
    ∃ m' a' : FunctionRing K (K × T) ⊗[K] L, (∀ s x, valueAt (s, x) m' = valueAt (s, τ x) m) ∧
      (∀ s x, valueAt (s, x) a' = valueAt (s, τ x) a) ∧
        derive L (timeDerivation K T) m' = ⁅a', m'⁆ := by
  obtain ⟨m', hm', hm''⟩ := exists_pullback hτ m
  obtain ⟨a', ha', -⟩ := exists_pullback hτ a
  exact ⟨m', a', hm', ha', ext_valueAt fun p ↦ by
    rw [← Prod.mk.eta (p := p), hm'', hm, valueAt_lie, valueAt_lie, ha', hm']⟩

omit [R.IsReduced] in
/-- **Horizontal eigenvectors.**  After a correction of the connection the derivatives of the
eigenvectors for the roots are the brackets with it. -/
theorem exists_horizontal_eigenvectors (F : RootDecomposition φ R) (b : R.Base) {V : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {τ : PointDerivation k (AddMonoidAlgebra k X) → V} (hτ : IsPolynomialMap k τ)
    (hτW : ∀ w ∈ torusWeylGroup φ, ∀ x, τ (w x) = τ x)
    {m a : FunctionRing k (k × V) ⊗[k] PointDerivation k H}
    (hm : derive _ (timeDerivation k V) m = ⁅a, m⁆)
    (hconj : ∀ s x, (∀ i, characterDifferential (R.root i) x ≠ 0) →
      ∃ g, valueAt (s, τ x) m = lieAdjointRepresentation k H g (PointDerivation.map φ x)) :
    ∃ a' : FunctionRing k (k × V) ⊗[k] PointDerivation k H,
      derive _ (timeDerivation k V) m = ⁅a', m⁆ ∧
      ∃ v : ι → FunctionRing k (k × PointDerivation k (AddMonoidAlgebra k X)) ⊗[k]
        PointDerivation k H, ∀ i, (∃ x, valueAt (0, x) (v i) ≠ 0) ∧
          (∀ s x, ⁅valueAt (s, τ x) m, valueAt (s, x) (v i)⁆ =
            characterDifferential (R.root i) x • valueAt (s, x) (v i)) ∧
          ∀ s x, valueAt (s, x) (derive _ (timeDerivation k _) (v i)) =
            ⁅valueAt (s, τ x) a', valueAt (s, x) (v i)⁆ := by
  have : FiniteDimensional k (PointDerivation k (AddMonoidAlgebra k X)) :=
    Module.Finite.equiv (torusLieEquiv (Module.Free.chooseBasis ℤ X)).symm
  obtain ⟨mT, aT, hmT, haT, hder⟩ := exists_pullback_lie hτ hm
  obtain ⟨v, l, hl, hlW, hv⟩ := exists_eigenvectors F b hder (fun s x hx ↦ by
    rw [hmT]; exact hconj s x hx) (fun w hw s x ↦ by rw [hmT, hmT, hτW w hw])
    (fun w hw s x ↦ by rw [haT, haT, hτW w hw])
  obtain ⟨Λ, hΛ, hΛv⟩ := exists_lie_eq_smul F hl hlW m
  refine ⟨a + Λ, by rw [add_lie, hΛ, add_zero, hm], v, fun i ↦ ⟨(hv i).1, fun s x ↦ ?_, ?_⟩⟩
  · rw [← hmT, (hv i).2.1]
  obtain ⟨a', ha', -⟩ := exists_pullback hτ (a + Λ)
  obtain ⟨D, hD, hDx⟩ := exists_forall_ne_zero k R
  let D' : FunctionRing k (k × PointDerivation k (AddMonoidAlgebra k X)) :=
    ⟨_, (isPolynomialMap_linear (LinearMap.snd k k _)).comp_mem D.2⟩
  have hD' : D' ≠ 0 := fun h ↦ hD (ext_evalAt fun x ↦
    congrArg (fun p : FunctionRing k (k × PointDerivation k (AddMonoidAlgebra k X)) ↦ p (0, x)) h)
  have h : derive _ (timeDerivation k _) (v i) = ⁅a', v i⁆ :=
    ext_valueAt_of_ne_zero hD' fun ⟨s, x⟩ hx ↦ by
      obtain ⟨h0, hne⟩ := hDx x hx
      rw [(hv i).2.2, valueAt_lie, ha', map_add, add_lie, haT, hΛv s (τ x) x i (h0 i) (hne i)
        (hconj s x h0) _ (by rw [← hmT, (hv i).2.1])]
  exact fun s x ↦ by rw [h, valueAt_lie, ha']

/-- **A connection with a polynomial frame.** -/
theorem exists_frame (hF : IsPrincipalFrame F b y e) (t : IsSl2Triple (PointDerivation.map φ y) e f)
    (he : finrank k (LinearMap.ker (ad k (PointDerivation k H) e)) = rank k (PointDerivation k H))
    {m : FunctionRing k (k × SliceSpace f) ⊗[k] PointDerivation k H}
    (hreg : ∀ s v, finrank k (LinearMap.ker (ad k (PointDerivation k H) (valueAt (s, v) m))) =
      rank k (PointDerivation k H))
    (hP : ∀ P ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions, ∀ s v,
      P (valueAt (s, v) m) = P (e + v)) :
    ∃ a : FunctionRing k (k × SliceSpace f) ⊗[k] PointDerivation k H,
      derive _ (timeDerivation k (SliceSpace f)) m = ⁅a, m⁆ ∧
      ∃ τ : PointDerivation k (AddMonoidAlgebra k X) → SliceSpace f, IsPolynomialMap k τ ∧
      (∀ p ∈ polynomialFunctions k (SliceSpace f), (∀ x, p (τ x) = 0) → p = 0) ∧
      ∃ (n : ℕ) (v : ι ⊕ Fin n → FunctionRing k (k × PointDerivation k (AddMonoidAlgebra k X)) ⊗[k]
        PointDerivation k H),
        (∀ j s x, valueAt (s, x) (derive _ (timeDerivation k _) (v j)) =
          ⁅valueAt (s, τ x) a, valueAt (s, x) (v j)⁆) ∧
        ∃ x₀, Submodule.span k (Set.range fun j ↦ valueAt (0, x₀) (v j)) = ⊤ := by
  obtain ⟨τ, hτ, hτP, hτW, hτ0, hτreg⟩ := exists_torusSlice hF t he
  obtain ⟨a₀, ha₀⟩ := exists_connection t he hreg fun P hP' s v ↦
    (hP P hP' s v).trans (hP P hP' 0 v).symm
  have hconj (s x) (hx : ∀ i, characterDifferential (R.root i) x ≠ 0) :
      ∃ g, valueAt (s, τ x) m = lieAdjointRepresentation k H g (PointDerivation.map φ x) := by
    obtain ⟨g₁, hg₁⟩ := exists_adjoint_eq_of_forall_eq t he (hreg s (τ x)).le (v := τ x)
      fun P hP' ↦ (hP P hP' s _).symm
    obtain ⟨g₂, hg₂⟩ := hτreg x hx
    refine ⟨g₁⁻¹ * g₂, ?_⟩
    rw [map_mul, Module.End.mul_apply, hg₂, ← hg₁, Representation.inv_self_apply]
  obtain ⟨a, ha, v, hv⟩ := exists_horizontal_eigenvectors F b hτ hτW ha₀ hconj
  obtain ⟨mT, aT, hmT, haT, hder⟩ := exists_pullback_lie hτ ha
  obtain ⟨n, v', hv', x₀, hx₀⟩ := exists_span_eq_top F t he hder (fun x ↦ by rw [hmT, hreg])
    (fun x hx ↦ by rw [hmT]; exact hconj 0 x hx) (fun i ↦ (hv i).1)
    (fun i x ↦ by rw [hmT]; exact (hv i).2.1 0 x)
  refine ⟨a, ha, τ, hτ, hτ0, n, Sum.elim v v', fun j s x ↦ ?_, x₀, hx₀⟩
  obtain j | j := j
  · exact (hv j).2.2 s x
  · rw [Sum.elim_inr, hv', valueAt_lie, haT]

end StatementNotions
