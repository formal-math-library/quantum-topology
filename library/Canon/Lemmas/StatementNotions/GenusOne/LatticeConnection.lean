import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.Frame
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.IsTensorProduct

/-!
# Lattices with a connection

A connection on a vector space `W` over a field `K` with a derivation `ξ` is an additive map `D`
with `D (c • w) = ξ c • w + c • D w`.

* `HopfAlgebra.TriangularFrame.lie_mem`: a subalgebra of the Lie algebra of a group with a frame
  that contains the simple root vectors and their opposites contains all brackets.
* `StatementNotions.GenusOne.exists_apply_add_mul_mem`: when a connection preserves a lattice, the
  module that the determinants of its elements generate has a connection too.
* `StatementNotions.GenusOne.exists_connection_baseChange`,
  `StatementNotions.GenusOne.exists_connection_baseChange_of_closure`: connections extend along a
  change of the base.
-/

open HopfAlgebra Module Function

/-- The Lie algebra of a torus is commutative. -/
private theorem lie_torusLie_torusLie {k H X : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} (l m : X →+ k) :
    ⁅torusLie φ l, torusLie φ m⁆ = 0 := by
  refine PointDerivation.ext fun a => ?_
  have h (l m : X →+ k) := LinearMap.congr_fun (LinearMap.convMul_comp_coalgHom_distrib
    (WithConv.toConv (characterForm l)) (WithConv.toConv (characterForm m)) φ.toCoalgHom) a
  rw [PointDerivation.toForm_lie, map_zero, LinearMap.zero_apply, sub_eq_zero]
  exact (h l m).symm.trans ((congrArg (fun f : WithConv (AddMonoidAlgebra k X →ₗ[k] k) =>
    f.ofConv (φ a)) (mul_comm _ _)).trans (h m l))

/-- Brackets lie in every subalgebra that contains the simple root vectors and their opposites. -/
theorem HopfAlgebra.TriangularFrame.lie_mem {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
    {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : P.Base} (F : TriangularFrame φ b)
    {S : LieSubalgebra k (PointDerivation k H)} (he : ∀ i, F.e i ∈ S) (hf : ∀ i, F.f i ∈ S)
    (v w : PointDerivation k H) : ⁅v, w⁆ ∈ S := by
  -- the vectors of the torus normalise the subalgebra that the root vectors generate
  let S' := LieSubalgebra.lieSpan k (PointDerivation k H) (Set.range F.e ∪ Set.range F.f)
  have hS : S' ≤ S := LieSubalgebra.lieSpan_le.2 (by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [he i, hf i])
  have ht (l : X →+ k) (u : PointDerivation k H) (hu : u ∈ S') : ⁅torusLie φ l, u⁆ ∈ S' := by
    induction hu using LieSubalgebra.lieSpan_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hu
      · rw [F.lie_torus_e]
        exact S'.smul_mem _ (LieSubalgebra.subset_lieSpan (.inl ⟨i, rfl⟩))
      · rw [F.lie_torus_f]
        exact S'.smul_mem _ (LieSubalgebra.subset_lieSpan (.inr ⟨i, rfl⟩))
    | zero => rw [lie_zero]; exact S'.zero_mem
    | smul c u hu h => rw [lie_smul]; exact S'.smul_mem _ h
    | add u u' hu hu' h h' => rw [lie_add]; exact S'.add_mem h h'
    | lie u u' hu hu' h h' =>
      rw [leibniz_lie]
      exact S'.add_mem (S'.lie_mem h hu') (S'.lie_mem hu h')
  let T := Submodule.span k (Set.range (torusLie φ))
  have hT (t : PointDerivation k H) (h : t ∈ T) (u : PointDerivation k H) (hu : u ∈ S') :
      ⁅t, u⁆ ∈ S' := by
    induction h using Submodule.span_induction with
    | mem t h => obtain ⟨l, rfl⟩ := h; exact ht l u hu
    | zero => rw [zero_lie]; exact S'.zero_mem
    | add t t' _ _ h h' => rw [add_lie]; exact S'.add_mem h h'
    | smul c t _ h => rw [smul_lie]; exact S'.smul_mem _ h
  have hTT (t : PointDerivation k H) (h : t ∈ T) (t' : PointDerivation k H) (h' : t' ∈ T) :
      ⁅t, t'⁆ = 0 := by
    induction h, h' using Submodule.span_induction₂ with
    | mem_mem t t' h h' =>
      obtain ⟨l, rfl⟩ := h
      obtain ⟨m, rfl⟩ := h'
      exact lie_torusLie_torusLie l m
    | zero_left => exact zero_lie _
    | zero_right => exact lie_zero _
    | add_left t t' u _ _ _ h h' => rw [add_lie, h, h', add_zero]
    | add_right t u u' _ _ _ h h' => rw [lie_add, h, h', add_zero]
    | smul_left c t u _ _ h => rw [smul_lie, h, smul_zero]
    | smul_right c t u _ _ h => rw [lie_smul, h, smul_zero]
  have hlie {v w : PointDerivation k H} (hv : ∃ t ∈ T, v - t ∈ S') (hw : ∃ t ∈ T, w - t ∈ S') :
      ⁅v, w⁆ ∈ S' := by
    obtain ⟨t, ht, hv⟩ := hv
    obtain ⟨t', ht', hw⟩ := hw
    have h : ⁅v, w⁆ = ⁅t, w - t'⁆ - ⁅t', v - t⁆ + ⁅v - t, w - t'⁆ := by
      simp only [lie_sub, sub_lie, hTT t ht t' ht', hTT t' ht' t ht, ← lie_skew v t']
      abel
    rw [h]
    exact S'.add_mem (S'.sub_mem (hT t ht _ hw) (hT t' ht' _ hv)) (S'.lie_mem hv hw)
  have hall (v : PointDerivation k H) : ∃ t ∈ T, v - t ∈ S' := by
    have hv : v ∈ LieSubalgebra.lieSpan k (PointDerivation k H)
      (Set.range (torusLie φ) ∪ Set.range F.e ∪ Set.range F.f) := F.lieSpan_eq_top ▸ trivial
    induction hv using LieSubalgebra.lieSpan_induction with
    | mem u hu =>
      obtain (hu | hu) | hu := hu
      · exact ⟨u, Submodule.subset_span hu, by rw [sub_self]; exact S'.zero_mem⟩
      · exact ⟨0, T.zero_mem, by rw [sub_zero]; exact LieSubalgebra.subset_lieSpan (.inl hu)⟩
      · exact ⟨0, T.zero_mem, by rw [sub_zero]; exact LieSubalgebra.subset_lieSpan (.inr hu)⟩
    | zero => exact ⟨0, T.zero_mem, by rw [sub_zero]; exact S'.zero_mem⟩
    | smul c u hu h =>
      obtain ⟨t, ht, h⟩ := h
      exact ⟨c • t, T.smul_mem c ht, by rw [← smul_sub]; exact S'.smul_mem c h⟩
    | add u u' hu hu' h h' =>
      obtain ⟨t, ht, h⟩ := h
      obtain ⟨t', ht', h'⟩ := h'
      exact ⟨t + t', T.add_mem ht ht', by rw [add_sub_add_comm]; exact S'.add_mem h h'⟩
    | lie u u' hu hu' h h' => exact ⟨0, T.zero_mem, by rw [sub_zero]; exact hlie h h'⟩
  exact hS (hlie (hall v) (hall w))

namespace StatementNotions.GenusOne

section Determinant

variable {k K W κ : Type*} [CommRing k] [Field K] [Algebra k K] [AddCommGroup W] [Module K W]
  [Fintype κ] [DecidableEq κ]

/-- The defect of the determinants against a connection, as an alternating map. -/
private noncomputable def detDefect (b : Basis κ K W) (ξ : Derivation k K K) (D : W →+ W)
    (hD : ∀ (c : K) w, D (c • w) = ξ c • w + c • D w) : W [⋀^κ]→ₗ[K] K where
  __ := MultilinearMap.mk' (fun v : κ → W => ∑ j, b.det (update v j (D (v j))) - ξ (b.det v))
    (fun v i x y => by
      have h (j : κ) : b.det (update (update v i (x + y)) j (D (update v i (x + y) j))) =
          b.det (update (update v i x) j (D (update v i x j))) +
            b.det (update (update v i y) j (D (update v i y j))) := by
        obtain rfl | hj := eq_or_ne j i
        · simp only [update_self, update_idem, map_add, AlternatingMap.map_update_add]
        · simp only [update_of_ne hj, update_comm hj.symm, AlternatingMap.map_update_add]
      simp only [h, Finset.sum_add_distrib, AlternatingMap.map_update_add, map_add]
      ring)
    (fun v i c x => by
      have h (j : κ) : b.det (update (update v i (c • x)) j (D (update v i (c • x) j))) =
          c * b.det (update (update v i x) j (D (update v i x j))) +
            if j = i then ξ c * b.det (update v i x) else 0 := by
        obtain rfl | hj := eq_or_ne j i
        · simp only [update_self, update_idem, hD, AlternatingMap.map_update_add,
            AlternatingMap.map_update_smul, smul_eq_mul, if_true]
          ring
        · simp only [update_of_ne hj, update_comm hj.symm, AlternatingMap.map_update_smul,
            smul_eq_mul, if_neg hj, add_zero]
      simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, AlternatingMap.map_update_smul, smul_eq_mul, Derivation.leibniz]
      ring)
  map_eq_zero_of_eq' v i j h hij := by
    have h0 : b.det v = 0 := b.det.map_eq_zero_of_eq v h hij
    change ∑ l, b.det (update v l (D (v l))) - ξ (b.det v) = 0
    rw [h0, map_zero, sub_zero, Finset.sum_eq_add i j hij]
    · have h1 : update v j (D (v j)) = update v i (D (v i)) ∘ Equiv.swap i j := by
        refine funext fun l => ?_
        obtain rfl | hi := eq_or_ne l i
        · rw [comp_apply, Equiv.swap_apply_left, update_of_ne hij, update_of_ne hij.symm, h]
        obtain rfl | hj := eq_or_ne l j
        · rw [comp_apply, Equiv.swap_apply_right, update_self, update_self, h]
        · rw [comp_apply, Equiv.swap_apply_of_ne_of_ne hi hj, update_of_ne hi, update_of_ne hj]
      rw [h1, AlternatingMap.map_add_swap _ _ hij]
    · rintro l - ⟨hi, hj⟩
      exact b.det.map_eq_zero_of_eq _ (by rw [update_of_ne hi.symm, update_of_ne hj.symm, h]) hij
    · simp
    · simp

/-- The determinants of a lattice with a connection. -/
theorem exists_apply_add_mul_mem {R : Type*} [CommRing R] [Algebra R K] [Module R W]
    [IsScalarTower R K W] (b : Basis κ K W) {N : Submodule R W} (ξ : Derivation k K K)
    (hR : ∀ r : R, ∃ r' : R, ξ (algebraMap R K r) = algebraMap R K r') (D : W →+ W)
    (hD : ∀ (c : K) w, D (c • w) = ξ c • w + c • D w) (hN : ∀ w ∈ N, D w ∈ N) :
    ∃ η : K, ∀ d ∈ Submodule.span R {d | ∃ v : κ → W, (∀ j, v j ∈ N) ∧ b.det v = d},
      ξ d + η * d ∈ Submodule.span R {d | ∃ v : κ → W, (∀ j, v j ∈ N) ∧ b.det v = d} := by
  refine ⟨detDefect b ξ D hD b, fun d hd => ?_⟩
  induction hd using Submodule.span_induction with
  | zero => rw [map_zero, mul_zero, add_zero]; exact Submodule.zero_mem _
  | add d d' _ _ h h' => rw [map_add, mul_add, add_add_add_comm]; exact Submodule.add_mem _ h h'
  | mem d hd =>
    obtain ⟨v, hv, rfl⟩ := hd
    have h : ξ (b.det v) + detDefect b ξ D hD b * b.det v =
        ∑ j, b.det (update v j (D (v j))) := by
      have h1 := congrArg (fun f : W [⋀^κ]→ₗ[K] K => f v)
        ((detDefect b ξ D hD).eq_smul_basis_det b)
      exact (congrArg (ξ (b.det v) + ·) h1.symm).trans (add_sub_cancel _ _)
    rw [h]
    refine Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, fun l => ?_, rfl⟩
    obtain rfl | hl := eq_or_ne l j
    · rw [update_self]; exact hN _ (hv l)
    · rw [update_of_ne hl]; exact hv l
  | smul r d hd h =>
    obtain ⟨r', hr⟩ := hR r
    have h1 : ξ (r • d) + detDefect b ξ D hD b * r • d =
        r • (ξ d + detDefect b ξ D hD b * d) + r' • d := by
      rw [Algebra.smul_def r d, Derivation.leibniz, hr, Algebra.smul_def r, Algebra.smul_def r',
        smul_eq_mul, smul_eq_mul]
      ring
    rw [h1]
    exact Submodule.add_mem _ (Submodule.smul_mem _ r h) (Submodule.smul_mem _ r' hd)

end Determinant

section BaseChange

open TensorProduct

variable {k A B M N : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k B] [Algebra A B]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
  {j : M →ₗ[A] N} {ξ : Derivation k B B}

/-- The extension of a connection to the tensor product. -/
private def tensorConnection {d : A → A} (h : ∀ a, ξ (algebraMap A B a) = algebraMap A B (d a))
    (D : M →+ M) (hD : ∀ (a : A) m, D (a • m) = d a • m + a • D m) : B ⊗[A] M →+ B ⊗[A] M :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun b => AddMonoidHom.mk' (fun m => ξ b ⊗ₜ m + b ⊗ₜ D m) fun m m' => by
        rw [map_add, tmul_add, tmul_add, add_add_add_comm])
      fun b b' => AddMonoidHom.ext fun m => by
        change ξ (b + b') ⊗ₜ[A] m + (b + b') ⊗ₜ[A] D m = _
        rw [map_add, add_tmul, add_tmul, add_add_add_comm]
        rfl)
    fun a b m => by
      change ξ (a • b) ⊗ₜ[A] m + (a • b) ⊗ₜ[A] D m = ξ b ⊗ₜ[A] (a • m) + b ⊗ₜ[A] D (a • m)
      have h1 : ξ (a • b) = a • ξ b + d a • b := by
        rw [Algebra.smul_def, Derivation.leibniz, h, algebraMap_smul, smul_eq_mul, mul_comm,
          ← Algebra.smul_def]
      rw [h1, hD, tmul_add, add_tmul, tmul_smul, tmul_smul, tmul_smul, ← smul_tmul', ← smul_tmul',
        ← smul_tmul', add_assoc]

/-- **Connections extend** along a change of the base that is compatible with generators, with the
maps that commute with them. -/
theorem exists_connection_baseChange_of_closure (hj : IsBaseChange B j) {D : M →+ M} {S : Set A}
    (hS : Subring.closure S = ⊤)
    (h : ∀ a ∈ S, ∃ a', ξ (algebraMap A B a) = algebraMap A B a' ∧
      ∀ m, D (a • m) = a' • m + a • D m) :
    ∃ D' : N →+ N, (∀ (b : B) n, D' (b • n) = ξ b • n + b • D' n) ∧ (∀ m, D' (j m) = j (D m)) ∧
      ∀ (T : M →ₗ[A] M) (T' : N →ₗ[B] N), (∀ m, T' (j m) = j (T m)) →
        (∀ m, D (T m) = T (D m)) → ∀ n, D' (T' n) = T' (D' n) := by
  have hA (a : A) : ∃ a', ξ (algebraMap A B a) = algebraMap A B a' ∧
      ∀ m, D (a • m) = a' • m + a • D m := by
    induction hS ▸ Subring.mem_top a using Subring.closure_induction with
    | mem a ha => exact h a ha
    | zero => exact ⟨0, by simp, by simp⟩
    | one => exact ⟨0, by simp, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', ha, ha'⟩ := ha
      obtain ⟨b', hb, hb'⟩ := hb
      refine ⟨a' + b', by simp only [map_add, ha, hb], fun m => ?_⟩
      rw [add_smul, map_add, ha', hb', add_smul, add_smul, add_add_add_comm]
    | neg a _ ha =>
      obtain ⟨a', ha, ha'⟩ := ha
      refine ⟨-a', by simp only [map_neg, ha], fun m => ?_⟩
      rw [neg_smul, map_neg, ha', neg_smul, neg_smul, neg_add]
    | mul a b _ _ ha hb =>
      obtain ⟨a', ha, ha'⟩ := ha
      obtain ⟨b', hb, hb'⟩ := hb
      refine ⟨a * b' + b * a', ?_, fun m => ?_⟩
      · simp only [map_mul, map_add, Derivation.leibniz, ha, hb, smul_eq_mul]
      · rw [mul_smul, ha', hb', smul_add, add_smul, mul_smul, mul_smul, mul_smul,
          smul_comm a' b m]
        abel
  choose d hd hD using hA
  let D' : N →+ N := (hj.equiv.toAddMonoidHom.comp (tensorConnection hd D hD)).comp
    hj.equiv.symm.toAddMonoidHom
  have htmul (b : B) (m : M) : D' (b • j m) = ξ b • j m + b • j (D m) := by
    change hj.equiv (tensorConnection hd D hD (hj.equiv.symm (b • j m))) = _
    rw [← hj.equiv_tmul b m, LinearEquiv.symm_apply_apply]
    exact (map_add hj.equiv (ξ b ⊗ₜ[A] m) (b ⊗ₜ[A] D m)).trans
      (congrArg₂ (· + ·) (hj.equiv_tmul _ _) (hj.equiv_tmul _ _))
  have hD' (b : B) (n : N) : D' (b • n) = ξ b • n + b • D' n := by
    induction n using hj.inductionOn generalizing b with
    | zero => simp only [smul_zero, map_zero, add_zero]
    | tmul m =>
      have h1 := htmul 1 m
      rw [one_smul, one_smul, Derivation.map_one_eq_zero, zero_smul, zero_add] at h1
      rw [htmul, h1]
    | smul c n h =>
      simp only [smul_smul, h, Derivation.leibniz, add_smul, smul_add, smul_eq_mul, mul_comm c]
      abel
    | add n n' h h' => rw [smul_add, map_add, h, h', map_add, smul_add, smul_add]; abel
  have hj' (m : M) : D' (j m) = j (D m) := by
    have h1 := htmul 1 m
    rwa [one_smul, one_smul, Derivation.map_one_eq_zero, zero_smul, zero_add] at h1
  refine ⟨D', hD', hj', fun T T' hT hDT n => ?_⟩
  induction n using hj.inductionOn with
  | zero => simp only [map_zero]
  | tmul m => rw [hT, hj', hDT, hj', hT]
  | smul b n h => rw [map_smul, hD', hD', h, map_add, map_smul, map_smul]
  | add n n' h h' => simp only [map_add, h, h']

/-- **Connections extend** along a change of the base, with the maps that commute with them. -/
theorem exists_connection_baseChange [Algebra k A] (hj : IsBaseChange B j) {ξ : Derivation k A A}
    {ξ' : Derivation k B B} (h : ∀ a, ξ' (algebraMap A B a) = algebraMap A B (ξ a)) (D : M →+ M)
    (hD : ∀ (a : A) m, D (a • m) = ξ a • m + a • D m) :
    ∃ D' : N →+ N, (∀ (b : B) n, D' (b • n) = ξ' b • n + b • D' n) ∧ (∀ m, D' (j m) = j (D m)) ∧
      ∀ (T : M →ₗ[A] M) (T' : N →ₗ[B] N), (∀ m, T' (j m) = j (T m)) →
        (∀ m, D (T m) = T (D m)) → ∀ n, D' (T' n) = T' (D' n) :=
  exists_connection_baseChange_of_closure hj Subring.closure_univ fun a _ => ⟨ξ a, h a, hD a⟩

end BaseChange

end StatementNotions.GenusOne
