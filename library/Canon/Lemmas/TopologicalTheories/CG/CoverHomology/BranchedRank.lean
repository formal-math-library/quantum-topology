/-
Homology of a cyclic cover of prime power degree branched along a flat plane.
-/
import Canon.Lemmas.CassonGordon.RationalSphere.PrimePower
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.CoverCount
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.PlaneSequence
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Cyclic covers branched along a flat plane, counted modulo the prime

Let `H₁ X = 0`, let `H₂ X` have `n` generators, let `f` be a closed flat plane in `X` and let `V`
be the branched cover of degree `q = p ^ a` along it: the complement of a closed flat plane of `V`
is the connected cyclic cover of the complement of `f`, and some loop that dies in `V` has degree
`q`.  Then `H₁ V` is finite and `H₂ V / p` has at most `p ^ (n q)` elements.

Classes on which `k` homomorphisms to `ℤ` have determinant prime to `p` then exhaust a group with
at most `p ^ k` elements modulo `p`, so they span it modulo torsion.  This is how a family of
classes with unimodular intersection form spans `H₂ V` without transfer or Alexander duality.

## Main results

* `FarTopology.CG.exists_sum_add_nsmul_of_not_dvd_det`: the pigeonhole.
* `FarTopology.CG.exists_zsmul_eq_sum_of_not_dvd_det`: spanning modulo torsion.
* `FarTopology.CG.finite_and_card_branched_cover`: the branched cover.
-/

open CategoryTheory AlgebraicTopology CassonGordon TopManifold Topology Set

noncomputable section

namespace FarTopology.CG

section Algebra

variable {H : Type*} [AddCommGroup H] {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- **Pigeonhole.**  If `H / p` has at most `p ^ k` elements and `k` homomorphisms to `ℤ` take on
`k` elements values with determinant prime to `p`, these elements span `H` modulo `p`. -/
theorem exists_sum_add_nsmul_of_not_dvd_det (s : Finset H)
    (hs : s.card ≤ p ^ Fintype.card ι) (hcover : ∀ x, ∃ y ∈ s, ∃ v, x = y + p • v)
    (z : ι → H) (φ : ι → H →+ ℤ) (hdet : ¬ (p : ℤ) ∣ (Matrix.of fun i j => φ j (z i)).det)
    (x : H) : ∃ (c : ι → ℤ) (v : H), x = ∑ i, c i • z i + p • v := by
  classical
  set A : Matrix ι ι ℤ := Matrix.of fun i j => φ j (z i)
  have hdet' : (A.map (Int.cast : ℤ → ZMod p)).det ≠ 0 := fun h => hdet
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by
      rw [← h]; exact RingHom.map_det (Int.castRingHom (ZMod p)) A))
  let S : (ι → ZMod p) → H := fun c => ∑ i, ((c i).val : ℤ) • z i
  choose r hr v hv using fun c => hcover (S c)
  have hinj : Function.Injective fun c => (⟨r c, hr c⟩ : {y // y ∈ s}) := by
    intro c c' h
    have hsub : S c - S c' = p • (v c - v c') := by
      rw [hv c, hv c', show r c = r c' from congrArg Subtype.val h, nsmul_sub]
      abel
    refine sub_eq_zero.1 (Matrix.eq_zero_of_vecMul_eq_zero hdet' (funext fun j => ?_))
    have hj := congrArg (fun n : ℤ => (n : ZMod p)) (congrArg (φ j) hsub)
    simp only [S, map_sub, map_sum, map_zsmul, map_nsmul, smul_eq_mul, Int.cast_sub,
      Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul] at hj
    simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, Matrix.map_apply, sub_mul,
      Finset.sum_sub_distrib, Pi.zero_apply, A, Matrix.of_apply]
    exact hj
  have hcard : Fintype.card {y // y ∈ s} ≤ Fintype.card (ι → ZMod p) := by
    rw [Fintype.card_coe, Fintype.card_fun, ZMod.card]
    exact hs
  obtain ⟨y, hy, u, rfl⟩ := hcover x
  obtain ⟨c, hc⟩ := hinj.surjective_of_finite (Fintype.equivOfCardEq
    (le_antisymm (Fintype.card_le_of_injective _ hinj) hcard)) ⟨y, hy⟩
  refine ⟨fun i => ((c i).val : ℤ), u - v c, ?_⟩
  rw [show ∑ i, ((c i).val : ℤ) • z i = S c from rfl, hv c, show r c = y from
    congrArg Subtype.val hc, nsmul_sub]
  abel

/-- **Spanning modulo torsion.**  In a finitely generated group these elements span a subgroup of
finite index. -/
theorem exists_zsmul_eq_sum_of_not_dvd_det [Module.Finite ℤ H] (s : Finset H)
    (hs : s.card ≤ p ^ Fintype.card ι) (hcover : ∀ x, ∃ y ∈ s, ∃ v, x = y + p • v)
    (z : ι → H) (φ : ι → H →+ ℤ) (hdet : ¬ (p : ℤ) ∣ (Matrix.of fun i j => φ j (z i)).det) :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ x, ∃ c : ι → ℤ, N • x = ∑ i, c i • z i := by
  let S := Submodule.span ℤ (range z)
  have : Finite (H ⧸ S) := finite_of_forall_exists_nsmul (Fact.out : p.Prime) fun q => by
    obtain ⟨x, rfl⟩ := S.mkQ_surjective q
    obtain ⟨c, v, rfl⟩ := exists_sum_add_nsmul_of_not_dvd_det s hs hcover z φ hdet x
    refine ⟨S.mkQ v, ?_⟩
    rw [map_add, ← map_nsmul, add_eq_right, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.sum_mem _ fun i _ => S.smul_mem _ (Submodule.subset_span (mem_range_self i))
  refine ⟨Nat.card (H ⧸ S), by exact_mod_cast Nat.card_pos.ne', fun x => ?_⟩
  have h : S.mkQ ((Nat.card (H ⧸ S) : ℤ) • x) = 0 := by
    rw [map_zsmul, natCast_zsmul, card_nsmul_eq_zero']
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_span_range_iff_exists_fun] at h
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.symm⟩

end Algebra

variable {X V E : Type} [TopologicalSpace X] [TopologicalSpace V] [TopologicalSpace E]
  [PathConnectedSpace E] {f : ℝ × ℝ → X} {f' : ℝ × ℝ → V} {p a : ℕ} [Fact p.Prime]

/-- **The branched cover.**  If `H₁ X = 0`, the degree is onto `ℤ`, `π` is the connected cyclic
cover of degree `q = p ^ a` of the complement of `f`, `E` is the complement of `f'` in `V` and a
class of `E` that dies in `V` has degree `q` up to sign, then `H₁ V` is finite, and if `H₂ X` has
`n` generators `H₂ V / p` has at most `p ^ (n q)` elements. -/
theorem finite_and_card_branched_cover (hf : IsClosedEmbedding f)
    (hflat : ∀ x, HasFlatChartAt 4 2 (range f) (f x))
    [Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X))]
    {n : ℕ} (g : Fin n → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))
    (hg : ∀ x, ∃ c : Fin n → ℤ, x = ∑ i, c i • g i)
    (d : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(range f)ᶜ) →+ ℤ) (hd : Function.Surjective d)
    {π : C(E, ↥(range f)ᶜ)} (G : E ≃ₜ E) (hπ : IsCoveringMap π) (hsurj : Function.Surjective π)
    (hπG : ∀ x, π (G x) = π x) (hfib : ∀ x y, π x = π y → ∃ i : ℕ, y = (G ^ i) x)
    (hG : G ^ p ^ a = 1) (hfree : ∀ x i, 0 < i → i < p ^ a → (G ^ i) x ≠ x)
    (hf' : IsClosedEmbedding f') (hflat' : ∀ x, HasFlatChartAt 4 2 (range f') (f' x))
    (h : E ≃ₜ ↥(range f')ᶜ)
    [Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of V))]
    (m : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of E))
    (hm : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom ((complIncl f').comp (h : C(E, ↥(range f')ᶜ))))).hom m = 0)
    (hdm : (d ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom π)).hom m)).natAbs = p ^ a) :
    Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of V)) ∧
    ∃ s : Finset (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of V)),
      s.card ≤ p ^ (n * p ^ a) ∧ ∀ x, ∃ y ∈ s, ∃ v, x = y + p • v := by
  classical
  obtain ⟨hdb, hbij⟩ := bijective_of_surjective_degree hf hflat d hd
  obtain ⟨m', hm', -, hker, hsur, -, -, hsur₂⟩ := exists_meridian_sequence hf' hflat'
  let M := ModuleCat.of ℤ ℤ
  let e (k : ℕ) := singularHomologyLinearEquivOfHomeomorph M k h
  have hcomp : ∀ (k : ℕ) x, (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj M).map
      (TopCat.ofHom ((complIncl f').comp (h : C(E, ↥(range f')ᶜ))))).hom x =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj M).map
        (TopCat.ofHom (complIncl f'))).hom (e k x) := by
    intro k x
    rw [TopCat.ofHom_comp, Functor.map_comp]
    rfl
  let D : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M).obj (TopCat.of E) →+ ℤ :=
    d.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M).map
      (TopCat.ofHom π)).hom.toAddMonoidHom
  obtain ⟨hdvd, s₁, hs₁, hcov₁⟩ :=
    degree_dvd_and_card_homology_one_mod_le G hπ hsurj hπG hfib hG hfree d hdb
  have hq : ((p ^ a : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hdm' : (D m).natAbs = p ^ a := hdm
  have hDm : D m ≠ 0 := fun h0 => by
    rw [h0, Int.natAbs_zero] at hdm'
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero hdm'.symm
  -- the degree divided by `q` takes a sign on the loop that dies
  let φ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M).obj (TopCat.of E) →+ ℤ :=
    AddMonoidHom.mk' (fun x => D x / ((p ^ a : ℕ) : ℤ)) fun x y => by
      rw [map_add]
      exact Int.add_ediv_of_dvd_left (hdvd x)
  have hφ : ¬ (p : ℤ) ∣ φ m := by
    rw [Int.natCast_dvd, show (φ m).natAbs = 1 from ?_]
    · exact fun h1 => (Fact.out : p.Prime).not_dvd_one h1
    · show (D m / ((p ^ a : ℕ) : ℤ)).natAbs = 1
      rw [Int.natAbs_ediv_of_dvd (show ((p ^ a : ℕ) : ℤ) ∣ D m from hdvd m), Int.natAbs_natCast,
        hdm', Nat.div_self (pow_pos (Fact.out : p.Prime).pos _)]
  have : @Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M).obj
      (TopCat.of V)) _ _ (AddCommGroup.toIntModule _) := by
    convert ‹Module.Finite ℤ _› using 1
    exact Subsingleton.elim _ _
  refine ⟨finite_of_forall_exists_nsmul (Fact.out : p.Prime) fun x => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := hsur x
    obtain ⟨c, v, hv⟩ := exists_sum_add_nsmul_of_not_dvd_det (ι := Fin 1) s₁ (by simpa using hs₁)
      hcov₁ (fun _ => m) (fun _ => φ) (by simpa using hφ) ((e 1).symm y)
    refine ⟨(((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M).map
      (TopCat.ofHom ((complIncl f').comp (h : C(E, ↥(range f')ᶜ))))).hom v, ?_⟩
    rw [← (e 1).apply_symm_apply y, ← hcomp, hv, map_add, map_sum, map_nsmul,
      Finset.sum_eq_zero fun i _ => by rw [map_zsmul, hm, zsmul_zero], zero_add]
  -- upstairs the meridian has infinite order
  have hm'_free : ∀ N : ℤ, N • m' = 0 → N = 0 := by
    intro N hN
    obtain ⟨k, hk⟩ := hker (e 1 m) (by rw [← hcomp]; exact hm)
    have h0 : N • e 1 m = 0 := by rw [hk, smul_comm, hN, zsmul_zero]
    rw [← map_zsmul, LinearEquiv.map_eq_zero_iff] at h0
    have h1 := congrArg D h0
    rw [map_zsmul, map_zero, smul_eq_mul, mul_eq_zero] at h1
    exact h1.resolve_right hDm
  choose g₂ hg₂ using fun i => hbij.2 (g i)
  have hgen₂ : ∀ x, ∃ c : Fin n → ℤ, x = ∑ i, c i • g₂ i := fun x => by
    obtain ⟨c, hc⟩ := hg ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj M).map
      (TopCat.ofHom (complIncl f))).hom x)
    refine ⟨c, hbij.1 ?_⟩
    rw [hc, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, hg₂]
  have htf : ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M).obj
      (TopCat.of ↥(range f)ᶜ), p • x = 0 → x = 0 := fun x hx => hdb.1 (by
    have h1 := congrArg d hx
    rw [map_nsmul, map_zero, nsmul_eq_mul, mul_eq_zero] at h1
    rw [h1.resolve_left (by exact_mod_cast (Fact.out : p.Prime).ne_zero), map_zero])
  obtain ⟨s₂, hs₂, hcov₂⟩ :=
    card_homology_two_mod_le G hπ hsurj hπG hfib hG hfree htf g₂ hgen₂
  refine ⟨s₂.image fun y => (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj M).map
    (TopCat.ofHom ((complIncl f').comp (h : C(E, ↥(range f')ᶜ))))).hom y,
    Finset.card_image_le.trans hs₂, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := hsur₂.1 hm'_free x
  obtain ⟨u, hu, v, hv⟩ := hcov₂ ((e 2).symm y)
  refine ⟨_, Finset.mem_image_of_mem _ hu, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    M).map (TopCat.ofHom ((complIncl f').comp (h : C(E, ↥(range f')ᶜ))))).hom v, ?_⟩
  rw [← (e 2).apply_symm_apply y, ← hcomp, hv, map_add, map_nsmul]

end FarTopology.CG

end
