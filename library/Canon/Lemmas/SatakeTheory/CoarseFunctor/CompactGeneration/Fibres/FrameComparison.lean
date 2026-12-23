import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.CasimirLayer
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.FrameEntries
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.Logarithm
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.ValueInjective
import Mathlib.Algebra.Lie.OfAssociative

/-!
# The comparison map of a torsor of frames

Let `L = (gl_n × k) × k^σ` act on a ring `C` and trivially on `N`, and let a `C`-algebra `B` act on
`T = C ⊗ N`.  Suppose that `gl_n` multiplies an invertible matrix `M` over `B` from the right, that
`k` multiplies a unit `r` of `B`, and that the derivatives of elements `y j` of `C` are the
coordinates of `k^σ`.  Let `v` be a unit of `C` which is a combination of the `y j` with
coefficients that generate the unit ideal in the ring of the entries of `M`, of `r` and of their
inverses.  If `T` is obtained from `N` by adjoining this ring and the `y j` and by inverting `v`,
then forms with values in the polynomials in the `y j` over `N` have the cohomology of those with
values in the polynomials in the logarithm of `v` over `T`.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Fibres.adjoinFrame`: the combinations of elements of a stable submodule
  with coefficients in the entries of `M`, in `r` and in their inverses.
* `SatakeTheory.CoarseFunctor.Fibres.quasiIso_inclusion_adjoinFrame`: they have the same cohomology.
* `SatakeTheory.CoarseFunctor.Fibres.quasiIso_comparison_of_frame`: the comparison map.
-/

open CategoryTheory ClassicalLanglands
open scoped TensorProduct

universe u v w

noncomputable section

attribute [local instance] SatakeTheory.CoarseFunctor.Fibres.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Fibres

namespace PolynomialExtension

variable {A L S : Type*} [CommRing A] [LieRing L] [Module A L] [CommRing S] [Module A S]
  [LieRingModule L S] {ι : Type*} {c : ι → oneCocycles A L S} {N : Type*} [AddCommGroup N]

/-- **Induction along derivatives.** -/
theorem induction_deriv {P : PolynomialExtension c N → Prop} (h₀ : P 0)
    (h : ∀ p, (∀ j, P (deriv c N j p)) → P p) (p : PolynomialExtension c N) : P p := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ∀ m : ι →₀ ℕ, d ≤ m.degree → coeff m p = 0 :=
    (exists_degree p).imp' Nat.succ fun _ => id
  induction d generalizing p with
  | zero => exact (ext fun m => hd m (Nat.zero_le _) : p = 0) ▸ h₀
  | succ d ih =>
    refine h p fun j => ih _ fun m hm => ?_
    rw [coeff_deriv, hd, smul_zero]
    rw [map_add, Finsupp.degree_single]
    exact Nat.succ_le_succ hm

/-- A combination of derivatives is locally nilpotent. -/
theorem exists_pow_apply_eq_zero [Fintype ι] {k T : Type*} [CommRing k] [AddCommGroup T]
    [Module k T] {φ : PolynomialExtension c N →+ T} {D : Module.End k T} {g : ι → Module.End k T}
    (hD : ∀ p, D (φ p) = ∑ j, g j (φ (deriv c N j p))) (hg : ∀ j t, D (g j t) = g j (D t))
    (p : PolynomialExtension c N) : ∃ n, (D ^ n) (φ p) = 0 := by
  induction p using induction_deriv with
  | h₀ => exact ⟨0, map_zero φ⟩
  | h p ih =>
    choose n hn using ih
    have hg' (m : ℕ) (j : ι) (t : T) : (D ^ m) (g j t) = g j ((D ^ m) t) := by
      induction m with
      | zero => rfl
      | succ m hm => rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, hm, hg]
    refine ⟨Finset.univ.sup n + 1, ?_⟩
    rw [pow_succ, Module.End.mul_apply, hD, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [hg', ← Nat.sub_add_cancel (Finset.le_sup (f := n) hj), pow_add, Module.End.mul_apply, hn,
      map_zero, map_zero]

end PolynomialExtension

attribute [local instance 100] LieRing.ofAssociativeRing

section Frame

variable {k : Type u} [Field k] {n : Type*} [Fintype n] [DecidableEq n] {H : Type v} [LieRing H]
  {T : Type w} [AddCommGroup T] [Module k T] [LieRingModule ((Matrix n n k × k) × H) T]
  {B : Type*} [CommRing B] [Algebra k B] [Module B T] [IsScalarTower k B T] [Algebra ℚ B]
  {M : (Matrix n n B)ˣ} (hM : ∀ (x : (Matrix n n k × k) × H) i j (t : T),
    ⁅x, M.1 i j • t⁆ = M.1 i j • ⁅x, t⁆ + ∑ l, x.1.1 l j • M.1 i l • t)
  {r : Bˣ} (hr : ∀ (x : (Matrix n n k × k) × H) (t : T),
    ⁅x, (r : B) • t⁆ = (r : B) • ⁅x, t⁆ + x.1.2 • (r : B) • t)

/-- A unit as an invertible matrix. -/
def unitMatrix (r : Bˣ) : (Matrix Unit Unit B)ˣ :=
  Units.map (algebraMap B (Matrix Unit Unit B)).toMonoidHom r

omit [Algebra k B] [Algebra ℚ B] in
theorem unitMatrix_apply (r : Bˣ) (i j : Unit) : (unitMatrix r).1 i j = r :=
  Matrix.algebraMap_matrix_apply.trans (if_pos rfl)

omit [Algebra k B] [Algebra ℚ B] in
theorem unitMatrix_inv_apply (r : Bˣ) (i j : Unit) : (unitMatrix r)⁻¹.1 i j = (r⁻¹ : Bˣ) :=
  unitMatrix_apply r⁻¹ i j

include hr in
omit [Algebra k B] [IsScalarTower k B T] [Algebra ℚ B] in
theorem lie_unitMatrix_smul (x : (Matrix n n k × k) × H) (i j : Unit) (t : T) :
    ⁅x, (unitMatrix r).1 i j • t⁆ = (unitMatrix r).1 i j • ⁅x, t⁆ +
      ∑ l, Matrix.of (fun _ _ : Unit => x.1.2) l j • (unitMatrix r).1 i l • t := by
  simp only [unitMatrix_apply, hr, Finset.univ_unique, Finset.sum_singleton, Matrix.of_apply]

/-- The combinations of elements of a stable submodule with coefficients in the entries of an
invertible matrix, a unit and their inverses. -/
def adjoinFrame (F : LieSubmodule k ((Matrix n n k × k) × H) T) :
    LieSubmodule k ((Matrix n n k × k) × H) T :=
  adjoinEntries (adjoinEntries F M fun x => ⟨x.1.1, hM x⟩) (unitMatrix r)
    fun x => ⟨_, lie_unitMatrix_smul hr x⟩

variable {F : LieSubmodule k ((Matrix n n k × k) × H) T}

theorem le_adjoinFrame : F ≤ adjoinFrame hM hr F :=
  (le_adjoinEntries _).trans (le_adjoinEntries _)

/-- The entries of the frame and scalars that preserve `F` preserve the combinations. -/
theorem smul_mem_adjoinFrame {R : Type*} [CommRing R] [Algebra R B] {s : Set B}
    (hR : ∀ (a : R), ∀ t ∈ F, algebraMap R B a • t ∈ F) (hs : ∀ b ∈ s, ∀ t ∈ F, b • t ∈ F) {b : B}
    (hb : b ∈ Algebra.adjoin R (frameEntries M r ∪ s)) {t : T} (ht : t ∈ adjoinFrame hM hr F) :
    b • t ∈ adjoinFrame hM hr F := by
  have hF {b : B} (hb : ∀ t ∈ F, b • t ∈ F) {t : T} (ht : t ∈ adjoinFrame hM hr F) :
      b • t ∈ adjoinFrame hM hr F :=
    smul_mem_adjoinEntries _ (fun t => smul_mem_adjoinEntries _ hb) ht
  induction hb using Algebra.adjoin_induction generalizing t with
  | mem b hb =>
    obtain ((⟨p, rfl⟩ | ⟨p, rfl⟩) | rfl | rfl) | hb := hb
    · refine smul_mem_adjoinEntries _ (fun t ht => ?_) ht
      have h := entryEval_smul_mem_adjoinEntries _ (.X (.inl p)) ht
      rwa [entryEval_inl] at h
    · refine smul_mem_adjoinEntries _ (fun t ht => ?_) ht
      have h := entryEval_smul_mem_adjoinEntries _ (.X (.inr p)) ht
      rwa [entryEval_inr] at h
    · have h := entryEval_smul_mem_adjoinEntries _ (.X (.inl ((), ()))) ht
      rwa [entryEval_inl, unitMatrix_apply] at h
    · have h := entryEval_smul_mem_adjoinEntries _ (.X (.inr ((), ()))) ht
      rwa [entryEval_inr, unitMatrix_inv_apply] at h
    · exact hF (hs b hb) ht
  | algebraMap a => exact hF (hR a) ht
  | add b b' _ _ h h' =>
    rw [add_smul]
    exact add_mem (h ht) (h' ht)
  | mul b b' _ _ h h' =>
    rw [mul_smul]
    exact h (h' ht)

include hM in
theorem lie_entryEval_smul_comm {x : (Matrix n n k × k) × H} (hx : x.1.1 = 0)
    (p : EntryPolynomial n) (t : T) : ⁅x, entryEval M p • t⁆ = entryEval M p • ⁅x, t⁆ := by
  simpa [hx] using lie_entryEval_smul (hM x) p t

include hr in
theorem lie_unitMatrix_smul_comm {x : (Matrix n n k × k) × H} (hx : x.1.2 = 0)
    (p : EntryPolynomial Unit) (t : T) :
    ⁅x, entryEval (unitMatrix r) p • t⁆ = entryEval (unitMatrix r) p • ⁅x, t⁆ := by
  simpa [hx] using lie_entryEval_smul (lie_unitMatrix_smul hr x) p t

include hM hr in
/-- The second factor commutes with the entries of the frame. -/
theorem lie_smul_of_mem_adjoin {R : Type*} [CommRing R] [Algebra R B]
    (hR : ∀ (z : H) (a : R) (t : T), ⁅((0, z) : (Matrix n n k × k) × H), algebraMap R B a • t⁆ =
      algebraMap R B a • ⁅((0, z) : (Matrix n n k × k) × H), t⁆) {b : B}
    (hb : b ∈ Algebra.adjoin R (frameEntries M r)) (z : H) (t : T) :
    ⁅((0, z) : (Matrix n n k × k) × H), b • t⁆ =
      b • ⁅((0, z) : (Matrix n n k × k) × H), t⁆ := by
  induction hb using Algebra.adjoin_induction generalizing t with
  | mem b hb =>
    obtain (⟨p, rfl⟩ | ⟨p, rfl⟩) | rfl | rfl := hb
    · have h := lie_entryEval_smul_comm hM (x := (0, z)) rfl (.X (.inl p)) t
      rwa [entryEval_inl] at h
    · have h := lie_entryEval_smul_comm hM (x := (0, z)) rfl (.X (.inr p)) t
      rwa [entryEval_inr] at h
    · have h := lie_unitMatrix_smul_comm hr (x := (0, z)) rfl (.X (.inl ((), ()))) t
      rwa [entryEval_inl, unitMatrix_apply] at h
    · have h := lie_unitMatrix_smul_comm hr (x := (0, z)) rfl (.X (.inr ((), ()))) t
      rwa [entryEval_inr, unitMatrix_inv_apply] at h
  | algebraMap a => exact hR z a t
  | add b b' _ _ h h' => rw [add_smul, lie_add, h, h', add_smul]
  | mul b b' _ _ h h' => rw [mul_smul, h, h', mul_smul]

/-- An operator that commutes with the scalars that commute with the second factor is locally
nilpotent on the combinations if it is so on `F`. -/
theorem exists_pow_apply_eq_zero_of_mem_adjoinFrame {D : Module.End k T} (hD : ∀ b : B,
      (∀ (z : H) (t : T), ⁅((0, z) : (Matrix n n k × k) × H), b • t⁆ =
        b • ⁅((0, z) : (Matrix n n k × k) × H), t⁆) → ∀ t, D (b • t) = b • D t)
    (hF : ∀ t ∈ F, ∃ i, (D ^ i) t = 0) {t : T} (ht : t ∈ adjoinFrame hM hr F) :
    ∃ i, (D ^ i) t = 0 := by
  have hK (t : T) : t ∈ (D.maxGenEigenspace 0).toAddSubgroup ↔ ∃ i, (D ^ i) t = 0 := by
    refine (Module.End.mem_maxGenEigenspace _ _ _).trans ?_
    rw [zero_smul, sub_zero]
  have hb {b : B} (hb : ∀ (z : H) (t : T), ⁅((0, z) : (Matrix n n k × k) × H), b • t⁆ =
      b • ⁅((0, z) : (Matrix n n k × k) × H), t⁆) {t : T} (ht : t ∈ D.maxGenEigenspace 0) :
      b • t ∈ D.maxGenEigenspace 0 :=
    Module.End.mapsTo_maxGenEigenspace_of_comm (g := Algebra.lsmul k k _ b)
      (LinearMap.ext (hD b hb)) 0 ht
  exact (hK t).1 (mem_of_mem_adjoinEntries (fun t => mem_of_mem_adjoinEntries
    (fun t ht => (hK t).2 (hF t ht)) fun p t => hb fun z => lie_entryEval_smul_comm hM rfl p)
      (fun p t => hb fun z => lie_unitMatrix_smul_comm hr rfl p) ht)

/-- **Adjoining a frame** to a stable submodule which the first factor kills does not change the
cohomology of forms. -/
theorem quasiIso_inclusion_adjoinFrame [CharZero k] [Module k H]
    [LieRingModule ((Matrix n n k × k) × H) k] [LieRinehartRing k ((Matrix n n k × k) × H)]
    [IsFlatConnection k ((Matrix n n k × k) × H) T] [Module.Finite k H]
    (hk : ∀ (x : (Matrix n n k × k) × H) (a : k), ⁅x, a⁆ = 0)
    (hF : ∀ (x : Matrix n n k × k), ∀ t ∈ F, ⁅((x, 0) : (Matrix n n k × k) × H), t⁆ = 0) :
    QuasiIso (formsMap (isHorizontal_inclusion (le_adjoinFrame hM hr : F ≤ _))) := by
  have h₁ : F ≤ adjoinEntries F M fun x => ⟨x.1.1, hM x⟩ := le_adjoinEntries _
  have h₂ : adjoinEntries F M (fun x => ⟨x.1.1, hM x⟩) ≤ adjoinFrame hM hr F := le_adjoinEntries _
  have q₁ : QuasiIso (formsMap (isHorizontal_inclusion h₁)) := by
    refine quasiIso_inclusion_of_casimir M (fun i j => ((Matrix.single i j 1, 0), 0))
      (fun _ _ => hk _) (fun x => ⟨x.1.1, fun i j => ?_⟩) (fun i j a b t => ?_) _
      (fun t ht _ _ => hF _ t ht) fun t ht => ht
    · refine Prod.ext (Prod.ext ?_ ?_) ?_
      · ext a b
        simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Matrix.single_apply,
          Prod.fst_sum, Matrix.sum_apply, Finset.sum_sub_distrib, ite_and]
      · simp [Prod.fst_sum, Prod.snd_sum]
      · simp [Prod.snd_sum]
    · rw [hM]
      simp [Matrix.single_apply, ite_and, ite_smul, eq_comm]
  have q₂ : QuasiIso (formsMap (isHorizontal_inclusion h₂)) := by
    refine quasiIso_inclusion_of_casimir (unitMatrix r) (fun _ _ => ((0, 1), 0))
      (fun _ _ => hk _) (fun x => ⟨0, fun i j => ?_⟩) (fun i j a b t => ?_) _ ?_ fun t ht => ht
    · refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [LieRing.of_associative_ring_bracket]
    · simp only [unitMatrix_apply, hr, one_smul, if_true]
    · intro t ht _ _
      refine mem_of_mem_adjoinEntries
        (K := (AddMonoidHom.mk' (fun t : T => ⁅(((0, 1), 0) : (Matrix n n k × k) × H), t⁆)
          (lie_add _)).ker) (fun t ht => hF _ t ht) (fun p t ht => ?_) ht
      refine (lie_entryEval_smul_comm hM rfl p t).trans ?_
      exact (congrArg _ ht).trans (smul_zero _)
  exact quasiIso_comp (formsMap (isHorizontal_inclusion h₁)) (formsMap (isHorizontal_inclusion h₂))

end Frame

open PolynomialExtension in
/-- **The comparison map of a torsor of frames** is a quasi-isomorphism on forms. -/
theorem quasiIso_comparison_of_frame {k : Type u} [Field k] [CharZero k] {n σ : Type}
    [Fintype n] [DecidableEq n] [Fintype σ] [DecidableEq σ]
    [LieRingModule ((Matrix n n k × k) × (σ → k)) k]
    [LieRinehartRing k ((Matrix n n k × k) × (σ → k))]
    (hk : ∀ (x : (Matrix n n k × k) × (σ → k)) (t : k), ⁅x, t⁆ = 0)
    {S C N : Type u} [CommRing S] [Algebra k S] [LieRingModule ((Matrix n n k × k) × (σ → k)) S]
    [CommRing C] [Algebra k C] [Algebra S C] [IsScalarTower k S C]
    [LieRingModule ((Matrix n n k × k) × (σ → k)) C]
    [IsFlatConnection k ((Matrix n n k × k) × (σ → k)) C]
    [IsEquivariantModule C ((Matrix n n k × k) × (σ → k)) C]
    [IsEquivariantModule S ((Matrix n n k × k) × (σ → k)) C]
    [AddCommGroup N] [Module k N] [Module S N] [IsScalarTower k S N]
    [LieRingModule ((Matrix n n k × k) × (σ → k)) N]
    [IsFlatConnection k ((Matrix n n k × k) × (σ → k)) N]
    [IsEquivariantModule S ((Matrix n n k × k) × (σ → k)) N]
    (hN : ∀ (x : (Matrix n n k × k) × (σ → k)) (m : N), ⁅x, m⁆ = 0)
    (hinj : Function.Injective fun m : N => (1 : C) ⊗ₜ[S] m)
    {R B : Type u} [CommRing R] [Module R N] [CommRing B] [Algebra k B] [Algebra R B] [Algebra C B]
    [IsScalarTower k C B] [Module B (C ⊗[S] N)] [IsScalarTower C B (C ⊗[S] N)]
    (hRN : ∀ (a : R) (m : N), algebraMap R B a • (1 : C) ⊗ₜ[S] m = (1 : C) ⊗ₜ[S] (a • m))
    (hRL : ∀ (x : (Matrix n n k × k) × (σ → k)) (a : R) (t : C ⊗[S] N),
      ⁅x, algebraMap R B a • t⁆ = algebraMap R B a • ⁅x, t⁆)
    {M : (Matrix n n B)ˣ} (hM : ∀ (x : (Matrix n n k × k) × (σ → k)) i j (t : C ⊗[S] N),
      ⁅x, M.1 i j • t⁆ = M.1 i j • ⁅x, t⁆ + ∑ l, x.1.1 l j • M.1 i l • t)
    {r : Bˣ} (hr : ∀ (x : (Matrix n n k × k) × (σ → k)) (t : C ⊗[S] N),
      ⁅x, (r : B) • t⁆ = (r : B) • ⁅x, t⁆ + x.1.2 • (r : B) • t)
    {c : σ → oneCocycles k ((Matrix n n k × k) × (σ → k)) S}
    (hc : ∀ (x : (Matrix n n k × k) × (σ → k)) j, (c j).1 x = algebraMap k S (x.2 j))
    {y : σ → C} (hy : ∀ (x : (Matrix n n k × k) × (σ → k)) j,
      ⁅x, y j⁆ = algebraMap S C ((c j).1 x))
    {f g : σ → B} (hf : ∀ j, f j ∈ Algebra.adjoin R (frameEntries M r))
    (hg : ∀ j, g j ∈ Algebra.adjoin R (frameEntries M r)) (hfg : ∑ j, g j * f j = 1)
    {v : Cˣ} (hv : algebraMap C B v = ∑ j, f j * algebraMap C B (y j))
    (hT : ∀ t : C ⊗[S] N, ∃ j : ℕ, (v : C) ^ j • t ∈ AddSubgroup.closure
      {s | ∃ b ∈ Algebra.adjoin R (frameEntries M r ∪ Set.range fun j => algebraMap C B (y j)),
        ∃ m : N, s = b • (1 : C) ⊗ₜ[S] m}) :
    QuasiIso (formsMap (isHorizontal_comparison c y
      (fun _ : Unit => logCocycle k ((Matrix n n k × k) × (σ → k)) v) hy (Λ := ℤ) (N := N)
      fun r a m => (TensorProduct.tmul_smul r a m).symm)) := by
  classical
  let : Algebra ℚ B := ((algebraMap k B).comp (algebraMap ℚ k)).toAlgebra
  have : IsScalarTower k B (C ⊗[S] N) := .of_algebraMap_smul fun a t => by
    rw [IsScalarTower.algebraMap_apply k C B, algebraMap_smul, algebraMap_smul]
  -- values of polynomials
  let φ : PolynomialExtension c N →ₗ[k] C ⊗[S] N :=
    { toFun := value c y N
      map_add' := map_add _
      map_smul' := value_smul c y fun a b n => (TensorProduct.tmul_smul a b n).symm }
  have hφ (x : (Matrix n n k × k) × (σ → k)) (p : PolynomialExtension c N) :
      ⁅x, φ p⁆ = ∑ j, x.2 j • φ (deriv c N j p) := by
    refine (value_lie c y hy x p).symm.trans ?_
    have h : map c (lieAddHom N x) p = 0 := ext fun m => hN x _
    rw [lie_def, h, zero_add, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc]
    exact (value_smul c y (fun a b n => (TensorProduct.tmul_smul a b n).symm) _ _).trans
      (algebraMap_smul S (x.2 j) _)
  have hφj (j : σ) (p : PolynomialExtension c N) :
      ⁅((0, Pi.single j 1) : (Matrix n n k × k) × (σ → k)), φ p⁆ = φ (deriv c N j p) := by
    rw [hφ]
    simp [Pi.single_apply, ite_smul]
  have hφm (m : σ →₀ ℕ) (a : N) : φ (monomial c m a) =
      algebraMap C B (m.prod fun j i => y j ^ i) • (1 : C) ⊗ₜ[S] a := by
    rw [algebraMap_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact value_monomial c y m a
  let F : LieSubmodule k ((Matrix n n k × k) × (σ → k)) (C ⊗[S] N) :=
    { LinearMap.range φ with
      lie_mem := by
        rintro x _ ⟨p, rfl⟩
        exact ⟨⁅x, p⁆, value_lie c y hy x p⟩ }
  have hF {b : B} (hb : ∀ m a, b • φ (monomial c m a) ∈ F) (t : C ⊗[S] N) (ht : t ∈ F) :
      b • t ∈ F := by
    obtain ⟨p, rfl⟩ := ht
    induction p using induction_on with
    | hm m a => exact hb m a
    | ha p q hp hq =>
      rw [map_add, smul_add]
      exact add_mem hp hq
  -- the comparison map is a composition of three quasi-isomorphisms
  let φ' : PolynomialExtension c N →ₗ[k] F :=
    { toFun := fun p => ⟨φ p, p, rfl⟩
      map_add' := fun p q => Subtype.ext (map_add φ p q)
      map_smul' := fun a p => Subtype.ext (map_smul φ a p) }
  have hφ' : IsHorizontal ℤ ((Matrix n n k × k) × (σ → k)) φ' :=
    ⟨fun x p => Subtype.ext (value_lie c y hy x p), fun a p => map_zsmul φ' a p⟩
  have q₁ : QuasiIso (formsMap hφ') := by
    have := IsAddTorsionFree.of_isTorsionFree k N
    have h : Function.Injective φ := value_injective hy
      (z := fun j => (0, Pi.single j 1)) (fun i j => by rw [hc]; simp [Pi.single_apply])
      (fun _ => hN _) hinj
    refine quasiIso_formsMap_of_bijective hφ' ⟨fun p q hpq => h (congrArg Subtype.val hpq), ?_⟩
    rintro ⟨_, p, rfl⟩
    exact ⟨p, rfl⟩
  have q₂ : QuasiIso (formsMap (isHorizontal_inclusion (le_adjoinFrame hM hr : F ≤ _))) := by
    refine quasiIso_inclusion_adjoinFrame hM hr hk ?_
    rintro x _ ⟨p, rfl⟩
    refine (hφ _ p).trans (Finset.sum_eq_zero fun l _ => ?_)
    exact zero_smul k _
  have hcomm {b : B} (hb : b ∈ Algebra.adjoin R (frameEntries M r)) (z : σ → k) (t : C ⊗[S] N) :
      ⁅((0, z) : (Matrix n n k × k) × (σ → k)), b • t⁆ =
        b • ⁅((0, z) : (Matrix n n k × k) × (σ → k)), t⁆ :=
    lie_smul_of_mem_adjoin hM hr (fun z => hRL (0, z)) hb z t
  have hstab {b : B} (hb : b ∈ Algebra.adjoin R
      (frameEntries M r ∪ Set.range fun j => algebraMap C B (y j))) {t : C ⊗[S] N}
      (ht : t ∈ adjoinFrame hM hr F) : b • t ∈ adjoinFrame hM hr F := by
    refine smul_mem_adjoinFrame hM hr (fun a => hF fun m n => ⟨monomial c m (a • n), by
      rw [hφm, hφm, ← hRN, smul_comm]⟩) ?_ hb ht
    rintro _ ⟨j, rfl⟩
    refine hF fun m a => ⟨monomial c (m + .single j 1) a, ?_⟩
    rw [hφm, hφm, smul_smul, ← map_mul, mul_comm,
      Finsupp.prod_add_index' (fun j => pow_zero (y j)) fun j => pow_add (y j)]
    simp
  have hv' (z : σ → k) (t : C ⊗[S] N) :
      ⁅((0, z) : (Matrix n n k × k) × (σ → k)), (v : C)⁆ • t = ∑ i, z i • f i • t := by
    have h : ⁅((0, z) : (Matrix n n k × k) × (σ → k)), (v : C) • t⁆ = ∑ i, z i • f i • t +
        (v : C) • ⁅((0, z) : (Matrix n n k × k) × (σ → k)), t⁆ := by
      rw [← algebraMap_smul B (v : C) t, ← algebraMap_smul B (v : C) ⁅_, t⁆, hv, Finset.sum_smul,
        Finset.sum_smul, lie_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul, mul_smul, hcomm (hf i), algebraMap_smul, algebraMap_smul,
        IsEquivariantModule.lie_smul, hy, hc, ← IsScalarTower.algebraMap_apply, algebraMap_smul,
        smul_add, smul_comm]
    rw [IsEquivariantModule.lie_smul] at h
    exact add_right_cancel h
  let i : adjoinFrame hM hr F →ₗ[k] C ⊗[S] N := (adjoinFrame hM hr F).toSubmodule.subtype
  have hi : IsHorizontal ℤ ((Matrix n n k × k) × (σ → k)) i :=
    ⟨fun _ _ => rfl, fun a t => map_zsmul i a t⟩
  have q₃ : QuasiIso (formsMap ((isHorizontal_constants (Λ := ℤ)
      (fun _ : Unit => logCocycle k ((Matrix n n k × k) × (σ → k)) v) (C ⊗[S] N)).comp hi)) := by
    refine quasiIso_constants_comp hk (e := fun j => Pi.single j 1)
      (g := fun j => Algebra.lsmul k k _ (g j)) (fun _ _ => ?_) (fun j z t => ?_) (fun j t => ?_)
      (fun t => ?_) hi Subtype.val_injective (fun j t => ?_) (fun t => ?_) (fun t => ?_) fun t => ?_
    · simp [LieRing.of_associative_ring_bracket, mul_comm]
    · exact (hcomm (hg j) z t).symm
    · change g j • (v : C) • t = (v : C) • g j • t
      rw [← algebraMap_smul B (v : C) t, ← algebraMap_smul B (v : C) (g j • t), smul_comm]
    · change ∑ j, g j • ⁅((0, Pi.single j 1) : (Matrix n n k × k) × (σ → k)), (v : C)⁆ • t = t
      simp only [hv', Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, smul_smul, ← Finset.sum_smul, hfg]
    · exact ⟨⟨_, hstab (Algebra.adjoin_mono Set.subset_union_left (hg j)) t.2⟩, rfl⟩
    · refine ⟨⟨_, hstab (b := algebraMap C B v) ?_ t.2⟩, algebraMap_smul B (v : C) (t : C ⊗[S] N)⟩
      rw [hv]
      exact sum_mem fun j _ => mul_mem (Algebra.adjoin_mono Set.subset_union_left (hf j))
        (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩))
    · have hD {b : B} (hb : ∀ (z : σ → k) (t : C ⊗[S] N),
          ⁅((0, z) : (Matrix n n k × k) × (σ → k)), b • t⁆ =
            b • ⁅((0, z) : (Matrix n n k × k) × (σ → k)), t⁆) (t : C ⊗[S] N) :
          combination hk (fun j => Algebra.lsmul k k (C ⊗[S] N) (g j))
            (fun j => ((0, Pi.single j 1) : (Matrix n n k × k) × (σ → k))) (b • t) = b •
          combination hk (fun j => Algebra.lsmul k k (C ⊗[S] N) (g j))
            (fun j => ((0, Pi.single j 1) : (Matrix n n k × k) × (σ → k))) t :=
        (Finset.sum_congr rfl fun j _ => (congrArg (g j • ·) (hb _ t)).trans
          (smul_comm (g j) b _)).trans Finset.smul_sum.symm
      refine exists_pow_apply_eq_zero_of_mem_adjoinFrame hM hr (fun b => hD) ?_ t.2
      rintro _ ⟨p, rfl⟩
      exact exists_pow_apply_eq_zero (φ := φ.toAddMonoidHom)
          (g := fun j => Algebra.lsmul k k _ (g j)) (fun p =>
            (Finset.sum_congr rfl fun j _ => congrArg (g j • ·) (hφj j p)))
          (fun j => hD (hcomm (hg j))) p
    · obtain ⟨i, hi⟩ := hT t
      refine ⟨i, ⟨_, (AddSubgroup.closure_le (adjoinFrame hM hr F).toAddSubgroup).2 ?_ hi⟩, ?_⟩
      · rintro _ ⟨b, hb, m, rfl⟩
        exact hstab hb (le_adjoinFrame hM hr ⟨monomial c 0 m, by simp [hφm]⟩)
      · rw [zpow_natCast, Units.smul_def, Units.val_pow_eq_pow_val]
        rfl
  exact quasiIso_comp (formsMap hφ' ≫ formsMap (isHorizontal_inclusion (le_adjoinFrame hM hr)))
    (formsMap ((isHorizontal_constants (Λ := ℤ)
      (fun _ : Unit => logCocycle k ((Matrix n n k × k) × (σ → k)) v) (C ⊗[S] N)).comp hi))

end SatakeTheory.CoarseFunctor.Fibres
