import Canon.Comodule.Forgetful
import Canon.Lemmas.Comodule.RForm
import Canon.Lemmas.Comodule.Tannaka.FunctorReconstruction
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Artinian.Module

/-!
# Exchanges of the factors of tensor products of comodules

Let `A` be a commutative Hopf algebra, without zero divisors, over an algebraically closed field.
Consider any natural exchange `c` of the factors of tensor products of finite-dimensional comodules
that is an involution and exchanges with a product by exchanging with its factors in turn.  Every
non-zero comodule has a non-zero vector `m` past which each vector of each comodule moves by the
action of a functional, `c (m ⊗ n) = χ n ⊗ m`, and the vectors `m` with given `χ` form a
subcomodule.

## Main definitions

* `SatakeTheory.IsExchange c`: the hypotheses on the exchange.
* `SatakeTheory.IsExchange.part`: the vectors with a given functional.

## Main results

* `SatakeTheory.IsExchange.exists_part_ne_bot`: there is a non-zero such vector.
* `SatakeTheory.IsExchange.act_mem_part`: they form a subcomodule.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory FDComod

universe u v

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k]

/-- Commuting endomorphisms of a non-zero finite-dimensional space over an algebraically closed
field have a common eigenvector. -/
theorem exists_forall_apply_eq_smul [IsAlgClosed k] {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] [Nontrivial V] {ι : Type*} (f : ι → Module.End k V)
    (hf : ∀ i j, Commute (f i) (f j)) : ∃ v ≠ (0 : V), ∃ μ : ι → k, ∀ i, f i v = μ i • v := by
  let S : Set (Submodule k V) := {W | W ≠ ⊥ ∧ ∀ i, ∀ w ∈ W, f i w ∈ W}
  obtain ⟨W, ⟨hW0, hW⟩, hmin⟩ :=
    WellFounded.has_min (wellFounded_lt (α := Submodule k V)) S ⟨⊤, top_ne_bot, by simp⟩
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).1 hW0
  have key : ∀ i, ∃ μ : k, f i v = μ • v := by
    intro i
    have : Nontrivial W := (Submodule.nontrivial_iff_ne_bot).2 hW0
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((f i).restrict (hW i))
    let U : Submodule k V := W ⊓ (f i).eigenspace μ
    have hU : U ∈ S := by
      refine ⟨?_, fun j w hw => ⟨hW j w hw.1, ?_⟩⟩
      · obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
        refine (Submodule.ne_bot_iff U).2 ⟨w, ⟨w.2, ?_⟩, fun h => hw.2 (Subtype.ext h)⟩
        exact Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val hw.apply_eq_smul)
      · refine Module.End.mem_eigenspace_iff.2 ?_
        have h := LinearMap.congr_fun (hf i j).eq w
        rw [Module.End.mul_apply, Module.End.mul_apply,
          Module.End.mem_eigenspace_iff.1 hw.2, map_smul] at h
        exact h
    have hUW : U = W := eq_of_le_of_not_lt inf_le_left (hmin U hU)
    exact ⟨μ, Module.End.mem_eigenspace_iff.1 ((hUW.symm ▸ hv : v ∈ U).2)⟩
  choose μ hμ using key
  exact ⟨v, hv0, μ, hμ⟩

variable {A : Type v} [CommRing A]

section Bialgebra

variable [Bialgebra k A]

/-- **An exchange** of the factors of tensor products of finite-dimensional comodules: a natural
family of maps `M ⊗ N ⟶ N ⊗ M` that is an involution and exchanges with a product by exchanging
with its two factors in turn.  These are the symmetries of the monoidal category of comodules. -/
structure IsExchange (c : ∀ M N : FDComod k A, M ⊗ N ⟶ N ⊗ M) : Prop where
  natural {M M' N N' : FDComod k A} (f : M ⟶ M') (g : N ⟶ N') :
    (f ⊗ₘ g) ≫ c M' N' = c M N ≫ (g ⊗ₘ f)
  hexagon (M N P : FDComod k A) : (α_ M N P).hom ≫ c M (N ⊗ P) ≫ (α_ N P M).hom =
    c M N ▷ P ≫ (α_ N M P).hom ≫ N ◁ c M P
  symmetry (M N : FDComod k A) : c M N ≫ c N M = 𝟙 (M ⊗ N)

namespace IsExchange

variable {c : ∀ M N : FDComod k A, M ⊗ N ⟶ N ⊗ M}

/-- The underlying linear map of the exchange. -/
abbrev lin (c : ∀ M N : FDComod k A, M ⊗ N ⟶ N ⊗ M) (M N : FDComod k A) :
    M ⊗[k] N →ₗ[k] N ⊗[k] M :=
  Hom.toLinearMap (M := M ⊗ N) (N := N ⊗ M) (c M N)

/-- The coefficient of the exchange past a vector `n`, for a functional `ζ`: the endomorphism
`m ↦ (ζ ⊗ 1) (c (m ⊗ n))`. -/
def slide (c : ∀ M N : FDComod k A, M ⊗ N ⟶ N ⊗ M) (M N : FDComod k A) (n : N)
    (ζ : N →ₗ[k] k) : Module.End k M :=
  (TensorProduct.lid k M).toLinearMap ∘ₗ ζ.rTensor M ∘ₗ lin c M N ∘ₗ
    (TensorProduct.mk k M N).flip n

theorem slide_apply (M N : FDComod k A) (n : N) (ζ : N →ₗ[k] k) (m : M) :
    slide c M N n ζ m = TensorProduct.lid k M (ζ.rTensor M (lin c M N (m ⊗ₜ[k] n))) :=
  rfl

variable (hc : IsExchange c)
include hc

/-- The exchange is natural, on vectors. -/
theorem lin_map {M M' N N' : FDComod k A} (f : M ⟶ M') (g : N ⟶ N') (m : M) (n : N) :
    lin c M' N' (Hom.toLinearMap f m ⊗ₜ[k] Hom.toLinearMap g n) =
      TensorProduct.map (Hom.toLinearMap g) (Hom.toLinearMap f) (lin c M N (m ⊗ₜ[k] n)) :=
  LinearMap.congr_fun (congrArg Hom.toLinearMap (hc.natural f g)) (m ⊗ₜ[k] n)

/-- The exchange with a product, on vectors. -/
theorem assoc_lin_tmul (M N P : FDComod k A) (m : M) (n : N) (p : P) :
    TensorProduct.assoc k N P M (lin c M (N ⊗ P) (m ⊗ₜ[k] (n ⊗ₜ[k] p))) =
      (lin c M P).lTensor N (TensorProduct.assoc k N M P (lin c M N (m ⊗ₜ[k] n) ⊗ₜ[k] p)) :=
  LinearMap.congr_fun (congrArg Hom.toLinearMap (hc.hexagon M N P)) ((m ⊗ₜ[k] n) ⊗ₜ[k] p)

/-- The exchange is an involution, on vectors. -/
theorem lin_lin (M N : FDComod k A) (t : M ⊗[k] N) : lin c N M (lin c M N t) = t :=
  LinearMap.congr_fun (congrArg Hom.toLinearMap (hc.symmetry M N)) t

/-- The coefficients past a product are those past its factors, composed. -/
theorem slide_tensor (M N P : FDComod k A) (n : N) (p : P) (ζ : N →ₗ[k] k) (ξ : P →ₗ[k] k) :
    slide c M (N ⊗ P) (n ⊗ₜ[k] p) (LinearMap.mul' k k ∘ₗ TensorProduct.map ζ ξ) =
      slide c M P p ξ * slide c M N n ζ := by
  refine LinearMap.ext fun m => ?_
  let F : N ⊗[k] (P ⊗[k] M) →ₗ[k] M := (TensorProduct.lid k M).toLinearMap ∘ₗ ξ.rTensor M ∘ₗ
    (TensorProduct.lid k (P ⊗[k] M)).toLinearMap ∘ₗ ζ.rTensor (P ⊗[k] M)
  have h1 : ∀ t : (N ⊗[k] P) ⊗[k] M, F (TensorProduct.assoc k N P M t) =
      TensorProduct.lid k M ((LinearMap.mul' k k ∘ₗ TensorProduct.map ζ ξ).rTensor M t) := by
    intro t
    refine LinearMap.congr_fun (f := F ∘ₗ (TensorProduct.assoc k N P M).toLinearMap)
      (g := (TensorProduct.lid k M).toLinearMap ∘ₗ
        (LinearMap.mul' k k ∘ₗ TensorProduct.map ζ ξ).rTensor M)
      (TensorProduct.ext_threefold fun x y z => ?_) t
    simp [F, smul_smul]
  have h2 : ∀ s : N ⊗[k] M, F ((lin c M P).lTensor N (TensorProduct.assoc k N M P (s ⊗ₜ[k] p))) =
      slide c M P p ξ (TensorProduct.lid k M (ζ.rTensor M s)) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [F, slide_apply]
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  exact (h1 _).symm.trans ((congrArg F (hc.assoc_lin_tmul M N P m n p)).trans (h2 _))

/-- The coefficients of the exchange commute. -/
theorem commute_slide (M N P : FDComod k A) (n : N) (p : P) (ζ : N →ₗ[k] k) (ξ : P →ₗ[k] k) :
    Commute (slide c M N n ζ) (slide c M P p ξ) := by
  have h : slide c M (N ⊗ P) (n ⊗ₜ[k] p) (LinearMap.mul' k k ∘ₗ TensorProduct.map ζ ξ) =
      slide c M (P ⊗ N) (p ⊗ₜ[k] n) (LinearMap.mul' k k ∘ₗ TensorProduct.map ξ ζ) := by
    refine LinearMap.ext fun m => ?_
    have h1 : lin c M (P ⊗ N) (m ⊗ₜ[k] (p ⊗ₜ[k] n)) =
        (TensorProduct.comm k N P).toLinearMap.rTensor M (lin c M (N ⊗ P) (m ⊗ₜ[k] (n ⊗ₜ[k] p))) :=
      hc.lin_map (𝟙 M) (FDComod.flip N P) m (n ⊗ₜ[k] p)
    have h2 : LinearMap.mul' k k ∘ₗ TensorProduct.map ζ ξ =
        (LinearMap.mul' k k ∘ₗ TensorProduct.map ξ ζ) ∘ₗ (TensorProduct.comm k N P).toLinearMap :=
      TensorProduct.ext' fun x y => by simp [mul_comm]
    rw [slide_apply, slide_apply, h1, h2, LinearMap.rTensor_comp]
    rfl
  rw [hc.slide_tensor, hc.slide_tensor] at h
  exact h.symm

omit hc

/-- The vectors `m` of `M` past which a vector `n` of any comodule moves by the functional `χ`:
the exchange sends `m ⊗ n` to `χ n ⊗ m`. -/
def part (c : ∀ M N : FDComod k A, M ⊗ N ⟶ N ⊗ M) (χ : A →ₗ[k] k) (M : FDComod k A) :
    Submodule k M where
  carrier := {m | ∀ (N : FDComod k A) (n : N), lin c M N (m ⊗ₜ[k] n) = act χ N n ⊗ₜ[k] m}
  add_mem' hx hy N n := by rw [TensorProduct.add_tmul, map_add, hx, hy, TensorProduct.tmul_add]
  zero_mem' N n := by rw [TensorProduct.zero_tmul, map_zero, TensorProduct.tmul_zero]
  smul_mem' a m hm N n := by
    rw [← TensorProduct.smul_tmul', map_smul, hm, TensorProduct.tmul_smul]

theorem mem_part {χ : A →ₗ[k] k} {M : FDComod k A} {m : M} :
    m ∈ part c χ M ↔ ∀ (N : FDComod k A) (n : N), lin c M N (m ⊗ₜ[k] n) = act χ N n ⊗ₜ[k] m :=
  Iff.rfl

/-- The exchange of a vector with a vector `n` is a pure tensor exactly when the vector is a common
eigenvector of the coefficients past `n`. -/
theorem lin_tmul_eq_iff {M N : FDComod k A} {m : M} {n w : N} :
    lin c M N (m ⊗ₜ[k] n) = w ⊗ₜ[k] m ↔ ∀ ζ : N →ₗ[k] k, slide c M N n ζ m = ζ w • m := by
  refine ⟨fun h ζ => by rw [slide_apply, h, LinearMap.rTensor_tmul, TensorProduct.lid_tmul],
    fun h => ?_⟩
  let b := Module.finBasis k N
  rw [← sum_basis_tmul_coordTensor b (lin c M N (m ⊗ₜ[k] n)), ← b.sum_repr w,
    TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, ← b.coord_apply, ← h]
  rfl

include hc

/-- Maps of comodules preserve the parts. -/
theorem map_mem_part {χ : A →ₗ[k] k} {M M' : FDComod k A} (f : M ⟶ M') {m : M}
    (hm : m ∈ part c χ M) : Hom.toLinearMap f m ∈ part c χ M' := fun N n => by
  have h := hc.lin_map f (𝟙 N) m n
  rw [mem_part.1 hm] at h
  exact h

/-- A non-zero comodule has a non-zero part. -/
theorem exists_part_ne_bot [IsAlgClosed k] (M : FDComod k A) [Nontrivial M] :
    ∃ χ : A →ₗ[k] k, part c χ M ≠ ⊥ := by
  obtain ⟨v, hv0, μ, hμ⟩ := exists_forall_apply_eq_smul
    (fun i : Σ N : FDComod k A, N × (N →ₗ[k] k) => slide c M i.1 i.2.1 i.2.2)
    fun i j => hc.commute_slide M i.1 j.1 i.2.1 j.2.1 i.2.2 j.2.2
  obtain ⟨ξ, hξ⟩ : ∃ ξ : M →ₗ[k] k, ξ v = 1 := Module.Projective.exists_dual_eq_one k hv0
  let η : ∀ N : FDComod k A, N →ₗ[k] N := fun N => (TensorProduct.rid k N).toLinearMap ∘ₗ
    ξ.lTensor N ∘ₗ lin c M N ∘ₗ TensorProduct.mk k M N v
  have key : ∀ (N : FDComod k A) (n : N), lin c M N (v ⊗ₜ[k] n) = η N n ⊗ₜ[k] v := by
    intro N n
    let b := Module.finBasis k N
    have hw : lin c M N (v ⊗ₜ[k] n) = (∑ i, μ ⟨N, n, b.coord i⟩ • b i) ⊗ₜ[k] v := by
      rw [← sum_basis_tmul_coordTensor b (lin c M N (v ⊗ₜ[k] n)), TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, ← hμ ⟨N, n, b.coord i⟩]
      rfl
    have : η N n = ∑ i, μ ⟨N, n, b.coord i⟩ • b i := by
      change TensorProduct.rid k N (ξ.lTensor N (lin c M N (v ⊗ₜ[k] n))) = _
      rw [hw, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hξ, one_smul]
    rw [this, hw]
  obtain ⟨χ, hχ⟩ := exists_act_eq η fun {N N'} f => LinearMap.ext fun n => by
    have h : lin c M N' (v ⊗ₜ[k] Hom.toLinearMap f n) =
        TensorProduct.map (Hom.toLinearMap f) LinearMap.id (lin c M N (v ⊗ₜ[k] n)) :=
      hc.lin_map (𝟙 M) f v n
    rw [key, key] at h
    simpa [hξ] using (congrArg (fun t => TensorProduct.rid k N' (ξ.lTensor N' t)) h).symm
  exact ⟨χ, (Submodule.ne_bot_iff _).2 ⟨v, fun N n => by rw [key, hχ], hv0⟩⟩

end IsExchange

end Bialgebra

/-- A matrix of scalars with an eigenvector over a domain has a scalar eigenvalue. -/
theorem exists_algebraMap_eq_of_mulVec [IsAlgClosed k] [IsDomain A] [Algebra k A] {d : ℕ}
    (T : Matrix (Fin d) (Fin d) k) {x : Fin d → A} (hx : x ≠ 0) {a : A}
    (h : (T.map (algebraMap k A)).mulVec x = a • x) : ∃ s : k, algebraMap k A s = a := by
  have h1 : Module.End.HasEigenvector (Matrix.toLin' (T.map (algebraMap k A))) a x :=
    ⟨Module.End.mem_eigenspace_iff.2 h, hx⟩
  have h2 := Module.End.aeval_apply_of_hasEigenvector
    (p := (T.map (algebraMap k A)).charpoly) h1
  have h3 : Polynomial.aeval (Matrix.toLin' (T.map (algebraMap k A)))
      (T.map (algebraMap k A)).charpoly = 0 := by
    have := Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := A) (n := Fin d)).toAlgHom
      (T.map (algebraMap k A)) (T.map (algebraMap k A)).charpoly
    rw [Matrix.aeval_self_charpoly, map_zero] at this
    exact this
  rw [h3, LinearMap.zero_apply, eq_comm, smul_eq_zero, or_iff_left hx, Matrix.charpoly_map,
    Polynomial.eval_map_algebraMap] at h2
  have h4 : IsIntegral k a := ⟨T.charpoly, T.charpoly_monic, h2⟩
  exact minpoly.mem_range_of_degree_eq_one k a
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h4))

section HopfAlgebra

variable [HopfAlgebra k A] [IsDomain A] [IsAlgClosed k]
  {c : ∀ M N : FDComod k A, M ⊗ N ⟶ N ⊗ M}

namespace IsExchange

omit [IsDomain A] [IsAlgClosed k] in
/-- Coefficients are linear in the functional. -/
theorem coeffMap_sum_smul {ι : Type*} (s : Finset ι) (M : FDComod k A) (a : ι → k)
    (ξ : ι → M →ₗ[k] k) (v : M) :
    coeffMap M (∑ i ∈ s, a i • ξ i) v = ∑ i ∈ s, a i • coeffMap M (ξ i) v := by
  simp only [coeffMap_apply, ← LinearMap.coe_rTensorHom, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply]

omit [IsDomain A] [IsAlgClosed k] in
/-- The coefficients of the two sides of the exchange with a vector of a part. -/
theorem sum_coeffMap_slide {χ : A →ₗ[k] k} {M : FDComod k A} {m : M} (hm : m ∈ part c χ M)
    {N : FDComod k A} {d : ℕ} (b : Module.Basis (Fin d) k N) (ω : M →ₗ[k] k) (ζ : N →ₗ[k] k)
    (j : Fin d) : ∑ i, coeffMap M (ω ∘ₗ slide c M N (b i) ζ) m * coeff N b i j =
      coeffMap N ζ (act χ N (b j)) * coeffMap M ω m := by
  have h0 : ∀ t : N ⊗[k] M, LinearMap.mul' k k (TensorProduct.map ζ ω t) =
      ω (TensorProduct.lid k M (ζ.rTensor M t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have h1 : (LinearMap.mul' k k ∘ₗ TensorProduct.map ζ ω) ∘ₗ lin c M N =
      ∑ i, (1 : k) • (LinearMap.mul' k k ∘ₗ
        TensorProduct.map (ω ∘ₗ slide c M N (b i) ζ) (b.coord i)) := by
    refine TensorProduct.ext (LinearMap.ext fun m' => b.ext fun j' => (h0 _).trans ?_)
    simp [Finsupp.single_apply, slide_apply]
  have h := coeffMap_hom (c M N) (LinearMap.mul' k k ∘ₗ TensorProduct.map ζ ω) (m ⊗ₜ[k] b j)
  rw [h1, coeffMap_sum_smul, hm N (b j)] at h
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (h.symm.trans (coeffMap_tensor N M ζ ω _ m))
  rw [one_smul]
  exact (coeffMap_tensor M N _ _ m (b j)).symm

/-- A vector of a part is an eigenvector of the coefficients of the exchange, and so are its
translates. -/
theorem coeffMap_slide {χ : A →ₗ[k] k} {M : FDComod k A} {m : M} (hm : m ∈ part c χ M)
    {N : FDComod k A} {d : ℕ} (b : Module.Basis (Fin d) k N) (ω : M →ₗ[k] k) (ζ : N →ₗ[k] k)
    (p : Fin d) : coeffMap M (ω ∘ₗ slide c M N (b p) ζ) m =
      ζ (act χ N (b p)) • coeffMap M ω m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  let a := ∑ j, coeffMap N ζ (act χ N (b j)) * HopfAlgebra.antipode k (coeff N b j p)
  have ha : ∀ ω : M →ₗ[k] k, coeffMap M (ω ∘ₗ slide c M N (b p) ζ) m = a * coeffMap M ω m := by
    intro ω
    calc coeffMap M (ω ∘ₗ slide c M N (b p) ζ) m
        = ∑ i, coeffMap M (ω ∘ₗ slide c M N (b i) ζ) m *
            ∑ j, coeff N b i j * HopfAlgebra.antipode k (coeff N b j p) := by
          simp only [(isComatrix_coeff N b).sum_mul_antipode, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, if_true]
      _ = ∑ j, (∑ i, coeffMap M (ω ∘ₗ slide c M N (b i) ζ) m * coeff N b i j) *
            HopfAlgebra.antipode k (coeff N b j p) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by rw [sum_coeffMap_slide hm]; ring
  let e := Module.finBasis k M
  let T := LinearMap.toMatrix e e (slide c M N (b p) ζ)
  obtain ⟨s, hs⟩ : ∃ s : k, algebraMap k A s = a := by
    refine exists_algebraMap_eq_of_mulVec T (x := fun r => coeffMap M (e.coord r) m) ?_
      (funext fun q => ?_)
    · refine fun h => hm0 (e.ext_elem fun r => ?_)
      simpa [counit_coeffMap] using congrArg (Coalgebra.counit (R := k)) (congrFun h r)
    · have h : e.coord q ∘ₗ slide c M N (b p) ζ = ∑ r, T q r • e.coord r :=
        e.ext fun r => by simp [T, LinearMap.toMatrix_apply, Finsupp.single_apply]
      refine Eq.trans ?_ (ha (e.coord q))
      rw [h, coeffMap_sum_smul]
      simp [Matrix.mulVec, dotProduct, Algebra.smul_def]
  obtain ⟨ξ, hξ⟩ : ∃ ξ : M →ₗ[k] k, ξ m = 1 := Module.Projective.exists_dual_eq_one k hm0
  have h := congrArg (Coalgebra.counit (R := k)) (ha ξ)
  rw [← hs, ← Algebra.smul_def, map_smul, counit_coeffMap, counit_coeffMap, LinearMap.comp_apply,
    lin_tmul_eq_iff.1 (hm N (b p)) ζ, map_smul, hξ, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one] at h
  rw [ha, h, Algebra.smul_def, hs]

/-- The parts are subcomodules. -/
theorem act_mem_part {χ : A →ₗ[k] k} {M : FDComod k A} {m : M} (hm : m ∈ part c χ M)
    (θ : A →ₗ[k] k) : act θ M m ∈ part c χ M := by
  intro N n
  let b := Module.finBasis k N
  have h : lin c M N ∘ₗ TensorProduct.mk k M N (act θ M m) =
      (TensorProduct.mk k N M).flip (act θ M m) ∘ₗ act χ N := by
    refine b.ext fun p => lin_tmul_eq_iff.2 fun ζ => ?_
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ω => ?_)
    rw [map_sub, sub_eq_zero, map_smul, apply_act M ω]
    refine (apply_act M (ω ∘ₗ slide c M N (b p) ζ) θ m).trans ?_
    rw [coeffMap_slide hm, map_smul]
  exact LinearMap.congr_fun h n

/-- A functional with a non-zero part acts by maps of comodules. -/
theorem act_comm_act {χ : A →ₗ[k] k} {M : FDComod k A} (hM : part c χ M ≠ ⊥) (θ : A →ₗ[k] k)
    (N : FDComod k A) : act θ N ∘ₗ act χ N = act χ N ∘ₗ act θ N := by
  obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).1 hM
  obtain ⟨ξ, hξ⟩ : ∃ ξ : M →ₗ[k] k, ξ m = 1 := Module.Projective.exists_dual_eq_one k hm0
  have hξ0 : coeffMap M ξ m ≠ 0 := fun h => by
    simpa [counit_coeffMap, hξ] using congrArg (Coalgebra.counit (R := k)) h
  let b := Module.finBasis k N
  refine b.ext fun j => ?_
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ζ => ?_)
  have h : ζ ∘ₗ act χ N = ∑ i, ζ (act χ N (b i)) • b.coord i :=
    b.ext fun i => by simp [Finsupp.single_apply]
  rw [map_sub, sub_eq_zero]
  refine (apply_act N ζ θ (act χ N (b j))).trans
    (Eq.trans ?_ (apply_act N (ζ ∘ₗ act χ N) θ (b j)).symm)
  refine congrArg θ (mul_right_cancel₀ hξ0 ((sum_coeffMap_slide hm b ξ ζ j).symm.trans ?_))
  rw [h, coeffMap_sum_smul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeffMap_slide hm, smul_mul_assoc, smul_mul_assoc, mul_comm]
  rfl

end IsExchange

end HopfAlgebra

end SatakeTheory

end
