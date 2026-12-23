/-
Lowest weight vectors of weight modules of the quantum group of a reductive group.
-/
import Canon.Lemmas.QuantumGroup.IntegrableRep
import Canon.Lemmas.QuantumGroup.Reducibility.Semisimple
import Canon.Lemmas.QuantumGroup.RepFd.Integrality
import Canon.Lemmas.QuantumGroup.RMatrix.LongestBraid

/-!
# Lowest weight vectors of weight modules

Let `V` be a weight module of finite dimension of the quantum group of a connected reductive
group `G` over a field, at a parameter which is not a root of unity.  Lusztig's braid elements
`T_i` of `V` permute the weight spaces by the simple reflections, and conjugation by them is the
braid automorphism of the quantum group.  For a reduced word `u` of the longest element `w₀` of
the Weyl group, the product `T_u` of the braid elements along `u` therefore carries the vectors
killed by all `F_i` (the lowest weight vectors) of weight `y` to vectors killed by all `E_i`
(highest weight vectors) of weight `w₀ y`.

## Main definitions and results

* `QuantumGroup.ReductiveDatum.reflection`, `QuantumGroup.ReductiveDatum.weightWord`: the simple
  reflections of the weight lattice of `G` and the action of a word in them.
* `QuantumGroup.Uq.IsWeightRep.braidElt_apply_mem`: the braid element of the index `i` maps the
  weight space of `y` to that of `s_i y`.
* `QuantumGroup.Uq.IsWeightRep.exists_braidElt_word`: the product of the braid elements along a
  word, with its inverse, its action by conjugation and its effect on the weights.
* `QuantumGroup.Uq.IsWeightRep.apply_eq_smul_of_forall_F_apply_eq_zero`: an endomorphism of the
  module that commutes with the action, preserves the weight spaces and multiplies the highest
  weight vectors of weight `x` by `ξ x` multiplies the lowest weight vectors of weight `y` by
  `ξ (w₀ y)`.
* `QuantumGroup.Uq.eq_top_of_forall_F_apply_eq_zero_mem`: over an algebraically closed field in
  which `2 ≠ 0`, a subspace of a module of finite dimension that is stable under the quantum
  group and contains the vectors killed by all `F_i` is the whole module.
-/

namespace QuantumGroup

namespace ReductiveDatum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)

/-- The simple reflection `s_i x = x - ⟨x, α_i^∨⟩ α_i` of the weight lattice of `G`. -/
def reflection (i : I) (x : Λ) : Λ :=
  x - G.coroot i x • G.root i

/-- The element `s_{i_1} ⋯ s_{i_r}` of the Weyl group of `G` spelled by the word
`[i_1, …, i_r]`, acting on the weight lattice: the reflection of the last letter acts first. -/
def weightWord (u : List I) (x : Λ) : Λ :=
  u.foldr (fun i y => G.reflection i y) x

/-- The empty word acts by the identity. -/
@[simp]
theorem weightWord_nil (x : Λ) : G.weightWord [] x = x :=
  rfl

/-- The action of a word with one more letter in front. -/
@[simp]
theorem weightWord_cons (i : I) (u : List I) (x : Λ) :
    G.weightWord (i :: u) x = G.reflection i (G.weightWord u x) :=
  rfl

end ReductiveDatum

namespace Uq

open Finsupp

namespace IsWeightRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [DecidableEq Λ] {G : ReductiveDatum I Λ} {k : Type*} [Field k] {q : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : Uq k q G.latticeDatum →ₐ[k] Module.End k V} {w : Λ → Submodule k V}

/-- The `n`-th power of `E_i` raises the degree by `n α_i`. -/
theorem pow_E_apply_mem (h : IsWeightRep ρ w) (i : I) (n : ℕ) {x : Λ} {v : V} (hv : v ∈ w x) :
    (ρ (E k q G.latticeDatum i) ^ n) v ∈ w (x + n • G.root i) := by
  induction n with
  | zero => rwa [pow_zero, Module.End.one_apply, zero_nsmul, add_zero]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← add_assoc]
    exact h.E_mem i _ _ ih

/-- The `n`-th power of `F_i` lowers the degree by `n α_i`. -/
theorem pow_F_apply_mem (h : IsWeightRep ρ w) (i : I) (n : ℕ) {x : Λ} {v : V} (hv : v ∈ w x) :
    (ρ (F k q G.latticeDatum i) ^ n) v ∈ w (x - n • G.root i) := by
  induction n with
  | zero => rwa [pow_zero, Module.End.one_apply, zero_nsmul, sub_zero]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← sub_sub]
    exact h.F_mem i _ _ ih

/-- The divided power `E_i^(n)` raises the degree by `n α_i`. -/
theorem dividedPower_E_apply_mem (h : IsWeightRep ρ w) (i : I) (n : ℕ) {x : Λ} {v : V}
    (hv : v ∈ w x) :
    dividedPowerB (q ^ G.cartan.d i) (ρ (E k q G.latticeDatum i)) n v ∈
      w (x + n • G.root i) := by
  rw [dividedPowerB, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (h.pow_E_apply_mem i n hv)

/-- The divided power `F_i^(n)` lowers the degree by `n α_i`. -/
theorem dividedPower_F_apply_mem (h : IsWeightRep ρ w) (i : I) (n : ℕ) {x : Λ} {v : V}
    (hv : v ∈ w x) :
    dividedPowerB (q ^ G.cartan.d i) (ρ (F k q G.latticeDatum i)) n v ∈
      w (x - n • G.root i) := by
  rw [dividedPowerB, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (h.pow_F_apply_mem i n hv)

variable [FiniteDimensional k V]

/-- **Braid elements reflect the weights**: in a weight module of finite dimension, at a
parameter which is not a root of unity, Lusztig's braid element of the index `i` maps the
vectors of weight `y` to vectors of weight `s_i y`. -/
theorem braidElt_apply_mem (h : IsWeightRep ρ w) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (i : I) {y : Λ} {v : V} (hv : v ∈ w y) :
    braidElt (q ^ G.cartan.d i) (dividedPowerB (q ^ G.cartan.d i) (ρ (E k q G.latticeDatum i)))
      (dividedPowerB (q ^ G.cartan.d i) (ρ (F k q G.latticeDatum i))) (h.corootProj i) v ∈
      w (G.reflection i y) := by
  obtain ⟨M, hME, hMF⟩ := (h.isSl2WeightModule hq i).exists_dividedPower_eq_zero
  rw [braidElt_apply_of_weight _ _ _ _ hME hMF (n := G.coroot i y) fun m => by
    rw [h.corootProj_apply_of_mem i m hv]
    exact if_congr eq_comm rfl rfl]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun c _ => ?_
  split_ifs with h0
  · refine Submodule.smul_mem _ _ ?_
    have h1 := h.dividedPower_E_apply_mem i a (h.dividedPower_F_apply_mem i
      (G.coroot i y + a + c).toNat (h.dividedPower_E_apply_mem i c hv))
    have h2 : y + c • G.root i - (G.coroot i y + a + c).toNat • G.root i + a • G.root i =
        G.reflection i y := by
      obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le h0
      have hn : G.coroot i y = (b : ℤ) - a - c := by omega
      rw [hb, Int.toNat_natCast, ReductiveDatum.reflection, hn, sub_smul, sub_smul,
        natCast_zsmul, natCast_zsmul, natCast_zsmul]
      abel
    rwa [h2] at h1
  · exact Submodule.zero_mem _

variable [DecidableEq I]

/-- **The braid elements along a word.**  Let `V` be a weight module of finite dimension of the
quantum group of a connected reductive group, at a parameter which is not a root of unity, and
let `S` be a subring of its endomorphisms that is stable under the scalars and contains the
`E_i`, the `F_i` and the projections on the weights of the quantum `sl₂` of every index.  For
every word `u` the product `g = T_(u_1) ⋯ T_(u_m)` of the braid elements lies in `S`, it is
invertible with inverse in `S`, conjugation by it is the substitution `T_(u_1) ⋯ T_(u_m)` of the
braid operators, and it maps the vectors of weight `y` to vectors of weight
`s_(u_1) ⋯ s_(u_m) y`. -/
theorem exists_braidElt_word (h : IsWeightRep ρ w) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (S : Subring (Module.End k V)) (hS : ∀ (a : k), ∀ x ∈ S, a • x ∈ S)
    (hE : ∀ i, ρ (E k q G.latticeDatum i) ∈ S) (hF : ∀ i, ρ (F k q G.latticeDatum i) ∈ S)
    (hPS : ∀ i n, h.corootProj i n ∈ S) (u : List I) :
    ∃ g ∈ S, ∃ g' ∈ S, g * g' = 1 ∧ g' * g = 1 ∧
      (∀ x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I),
        ρ (ofRootLattice q G.latticeDatum
          (FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice G.cartan))
            (Sum.elim (F k q (RootDatum.rootLattice G.cartan))
              (Sum.elim (fun j => K k q (RootDatum.rootLattice G.cartan) (single j 1))
                (fun j => K k q (RootDatum.rootLattice G.cartan) (single j (-1))))))
            (u.foldr (fun i y => braidSubst k q G.cartan i y) x))) =
          g * ρ (ofRootLattice q G.latticeDatum
            (FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice G.cartan))
              (Sum.elim (F k q (RootDatum.rootLattice G.cartan))
                (Sum.elim (fun j => K k q (RootDatum.rootLattice G.cartan) (single j 1))
                  (fun j => K k q (RootDatum.rootLattice G.cartan) (single j (-1)))))) x)) *
            g') ∧
      ∀ (y : Λ) (v : V), v ∈ w y → g v ∈ w (G.weightWord u y) := by
  have hP : ∀ i, IsSl2WeightModule (q ^ G.cartan.d i)
      ((ρ.comp (ofRootLattice q G.latticeDatum)) (E k q (RootDatum.rootLattice G.cartan) i))
      ((ρ.comp (ofRootLattice q G.latticeDatum)) (F k q (RootDatum.rootLattice G.cartan) i))
      ((ρ.comp (ofRootLattice q G.latticeDatum))
        (K k q (RootDatum.rootLattice G.cartan) (single i 1)))
      ((ρ.comp (ofRootLattice q G.latticeDatum))
        (K k q (RootDatum.rootLattice G.cartan) (single i (-1)))) (h.corootProj i) := fun i => by
    simpa only [AlgHom.comp_apply, ofRootLattice_E, ofRootLattice_F, ofRootLattice_K,
      rootSum_single_one, rootSum_single_neg_one] using h.isSl2WeightModule hq i
  have hdE : ∀ i n, dividedPowerB (q ^ G.cartan.d i) (ρ (E k q G.latticeDatum i)) n ∈ S :=
    fun i n => hS _ _ (S.pow_mem (hE i) n)
  have hdF : ∀ i n, dividedPowerB (q ^ G.cartan.d i) (ρ (F k q G.latticeDatum i)) n ∈ S :=
    fun i n => hS _ _ (S.pow_mem (hF i) n)
  induction u with
  | nil =>
    exact ⟨1, S.one_mem, 1, S.one_mem, one_mul 1, one_mul 1, fun x => by simp,
      fun y v hv => hv⟩
  | cons i u ih =>
    obtain ⟨g, hg, g', hg', h1, h2, h3, h4⟩ := ih
    have hT : braidElt (q ^ G.cartan.d i)
        (dividedPowerB (q ^ G.cartan.d i) (ρ (E k q G.latticeDatum i)))
        (dividedPowerB (q ^ G.cartan.d i) (ρ (F k q G.latticeDatum i))) (h.corootProj i) ∈ S :=
      braidElt_mem ⊤ S (fun a _ => hS a) _ trivial trivial _ _ _ (hdE i) (hdF i) (hPS i)
    have hT' : braidElt (q ^ G.cartan.d i)⁻¹
        (dividedPowerB (q ^ G.cartan.d i) (ρ (F k q G.latticeDatum i)))
        (dividedPowerB (q ^ G.cartan.d i) (ρ (E k q G.latticeDatum i)))
        (fun n => h.corootProj i (-n)) ∈ S :=
      braidElt_mem ⊤ S (fun a _ => hS a) _ trivial trivial _ _ _ (hdF i) (hdE i)
        fun n => hPS i (-n)
    have hP' := h.isSl2WeightModule hq i
    have hTT' := braidElt_mul_braidElt_inv hP'.not_root hP'.K_mul_K' hP'.K'_mul_K
      hP'.K_mul_E hP'.K_mul_F hP'.E_mul_F hP'.proj_mul hP'.proj_finite hP'.proj_sum
      hP'.K_mul_proj
    have hT'T := braidElt_inv_mul_braidElt hP'.not_root hP'.K_mul_K' hP'.K'_mul_K
      hP'.K_mul_E hP'.K_mul_F hP'.E_mul_F hP'.proj_mul hP'.proj_finite hP'.proj_sum
      hP'.K_mul_proj
    refine ⟨_ * g, S.mul_mem hT hg, g' * _, S.mul_mem hg' hT', ?_, ?_, fun x => ?_,
      fun y v hv => ?_⟩
    · rw [mul_assoc, ← mul_assoc g, h1, one_mul, hTT']
    · rw [mul_assoc, ← mul_assoc _ _ g, hT'T, one_mul, h2]
    · have h5 := braidElt_mul_map_lift_of_isSl2WeightModule hq
        (ρ.comp (ofRootLattice q G.latticeDatum)) i (h.corootProj i) (hP i)
        (u.foldr (fun i y => braidSubst k q G.cartan i y) x)
      simp only [AlgHom.comp_apply, ofRootLattice_E, ofRootLattice_F] at h5
      rw [List.foldr_cons, ← mul_one (ρ _), ← hTT', ← mul_assoc, ← h5, h3]
      simp only [mul_assoc]
    · rw [Module.End.mul_apply, ReductiveDatum.weightWord_cons]
      exact h.braidElt_apply_mem hq i (h4 y v hv)

/-- **Lowest weight vectors and the longest element of the Weyl group.**  Let `V` be a weight
module of finite dimension of the quantum group of a connected reductive group, at a parameter
which is not a root of unity, and let `A` be an endomorphism of `V` that commutes with the
`E_i` and the `F_i`, preserves the weight spaces, and multiplies by `ξ x` every vector of weight
`x` killed by all `E_i`.  Then `A` multiplies by `ξ (w₀ y)` every vector of weight `y` killed by
all `F_i`, where `w₀` is the element of the Weyl group spelled by a longest reduced word: the
product of the braid elements along the word carries the latter vectors to the former. -/
theorem apply_eq_smul_of_forall_F_apply_eq_zero (h : IsWeightRep ρ w)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {u : List I} (hu : G.cartan.IsLongestWord u)
    (A : Module.End k V)
    (hAE : ∀ i, A * ρ (E k q G.latticeDatum i) = ρ (E k q G.latticeDatum i) * A)
    (hAF : ∀ i, A * ρ (F k q G.latticeDatum i) = ρ (F k q G.latticeDatum i) * A)
    (hAw : ∀ x v, v ∈ w x → A v ∈ w x) (ξ : Λ → k)
    (hA : ∀ x v, v ∈ w x → (∀ i, ρ (E k q G.latticeDatum i) v = 0) → A v = ξ x • v)
    {y : Λ} {v : V} (hv : v ∈ w y) (hFv : ∀ i, ρ (F k q G.latticeDatum i) v = 0) :
    A v = ξ (G.weightWord u y) • v := by
  have hmem : ∀ x : Module.End k V, x ∈ Subring.centralizer {A} ↔ A * x = x * A := fun x => by
    rw [Subring.mem_centralizer_iff]
    exact ⟨fun hx => hx A rfl, fun hx g hg => by rw [Set.mem_singleton_iff.1 hg, hx]⟩
  obtain ⟨g, hg, g', -, -, h2, h3, h4⟩ := h.exists_braidElt_word hq (Subring.centralizer {A})
    (fun a x hx => by
      rw [hmem] at hx ⊢
      rw [mul_smul_comm, hx, smul_mul_assoc])
    (fun i => (hmem _).2 (hAE i)) (fun i => (hmem _).2 (hAF i))
    (fun i n => (hmem _).2 (h.isInternal.linearMap_ext fun x v hv => by
      rw [Module.End.mul_apply, Module.End.mul_apply, h.corootProj_apply_of_mem i n hv,
        h.corootProj_apply_of_mem i n (hAw x v hv)]
      split_ifs
      · rfl
      · rw [map_zero])) u
  have hg'g : ∀ z, g' (g z) = z := fun z => by
    rw [← Module.End.mul_apply, h2, Module.End.one_apply]
  have hgv : ∀ j, ρ (E k q G.latticeDatum j) (g v) = 0 := fun j => by
    obtain ⟨j', c, -, hT⟩ := exists_braidWord_eq_E (k := k) (q := q) G.isFiniteType hq hu j
    have h5 := h3 (c • (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j'))) *
      FreeAlgebra.ι k (Sum.inr (Sum.inl j'))))
    have hx : FreeAlgebra.lift k (Sum.elim (E k q (RootDatum.rootLattice G.cartan))
        (Sum.elim (F k q (RootDatum.rootLattice G.cartan))
          (Sum.elim (fun j => K k q (RootDatum.rootLattice G.cartan) (single j 1))
            (fun j => K k q (RootDatum.rootLattice G.cartan) (single j (-1))))))
        (c • (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j'))) *
          FreeAlgebra.ι k (Sum.inr (Sum.inl j')))) =
        c • (K k q (RootDatum.rootLattice G.cartan) (single j' (-1)) *
          F k q (RootDatum.rootLattice G.cartan) j') := by
      simp only [map_smul, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl]
    rw [lift_foldr_braidSubst hq
      (fun i => (braid k q G.isFiniteType hq i : _ →ₐ[k] _)) (braid_E G.isFiniteType hq)
      (braid_F G.isFiniteType hq) (braid_K G.isFiniteType hq), ← braidWord_eq_foldr, hx, hT,
      ofRootLattice_E] at h5
    rw [h5, Module.End.mul_apply, Module.End.mul_apply, hg'g, map_smul, map_smul, map_mul,
      map_mul, LinearMap.smul_apply, Module.End.mul_apply, ofRootLattice_F, hFv, map_zero,
      smul_zero, map_zero]
  have h6 : g (A v) = g (ξ (G.weightWord u y) • v) := by
    rw [← Module.End.mul_apply, ← (hmem g).1 hg, Module.End.mul_apply,
      hA _ _ (h4 y v hv) hgv, map_smul]
  rw [← hg'g (A v), h6, hg'g]

end IsWeightRep

/-- **The lowest weight vectors generate.**  Let `V` be a module of finite dimension of the
quantum group of a connected reductive group over an algebraically closed field in which
`2 ≠ 0`, at a parameter which is not a root of unity.  A subspace of `V` that is stable under
the quantum group and contains every vector killed by all `F_i` is the whole of `V`: by complete
reducibility, applied after the Chevalley involution, such vectors generate the module. -/
theorem eq_top_of_forall_F_apply_eq_zero_mem {I : Type*} [Fintype I] {Λ : Type*}
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}
    {k : Type*} [Field k] [IsAlgClosed k] {q : kˣ} {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (h2 : (2 : k) ≠ 0) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ρ : Uq k q G.latticeDatum →ₐ[k] Module.End k V) (N : Submodule k V)
    (hN : ∀ a, ∀ v ∈ N, ρ a v ∈ N)
    (hF : ∀ v, (∀ i, ρ (F k q G.latticeDatum i) v = 0) → v ∈ N) : N = ⊤ := by
  classical
  obtain ⟨ρ₂, hρ₂⟩ :
      ∃ ρ₂ : Uq k q (RootDatum.rootLattice G.cartan) →ₐ[k] Module.End k V,
        ρ₂ = (ρ.comp (ofRootLattice q G.latticeDatum)).comp
          (chevalleyHom k q (RootDatum.rootLattice G.cartan)) := ⟨_, rfl⟩
  let _ : Module (Uq k q (RootDatum.rootLattice G.cartan)) V := Module.compHom V ρ₂.toRingHom
  have hsmul : ∀ (u : Uq k q (RootDatum.rootLattice G.cartan)) (v : V), u • v = ρ₂ u v :=
    fun _ _ => rfl
  have : IsScalarTower k (Uq k q (RootDatum.rootLattice G.cartan)) V :=
    ⟨fun a u v => by rw [hsmul, hsmul, map_smul, LinearMap.smul_apply]⟩
  have hR : AddSubgroup.closure (Set.range (RootDatum.rootLattice G.cartan).root) = ⊤ := by
    have h := closure_range_single_one (I := I)
    convert h using 3
    exact funext fun i => LatticeDatum.rootLattice_root G.cartan i
  have hspan := span_isPrimitive_eq_top (V := V) h2 G.isFiniteType hq hR
  rw [eq_top_iff]
  rintro v -
  have hv : v ∈ Submodule.span (Uq k q (RootDatum.rootLattice G.cartan))
      {v : V | ∃ c m, IsPrimitive q (RootDatum.rootLattice G.cartan) v c m} := by
    rw [hspan]
    trivial
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, m, hx⟩ := hx
    refine hF x fun i => ?_
    have h := hx.E_smul i
    rwa [hsmul, hρ₂, AlgHom.comp_apply, AlgHom.comp_apply, chevalleyHom_E, ofRootLattice_F]
      at h
  | zero => exact N.zero_mem
  | add x y _ _ hx hy => exact N.add_mem hx hy
  | smul u x _ hx =>
    rw [hsmul, hρ₂]
    exact hN _ _ hx

end Uq

end QuantumGroup
