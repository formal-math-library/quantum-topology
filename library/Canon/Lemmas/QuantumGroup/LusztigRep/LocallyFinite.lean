/-
Integrable representations of Lusztig's integral form over a field are locally finite when the
parameter is not a root of unity.
-/
import Canon.QuantumGroup.LusztigRepTensor
import Canon.Lemmas.QuantumGroup.HighestWeight.ReducedVerma
import Canon.Lemmas.QuantumGroup.LusztigRep.BraidMap
import Canon.Lemmas.QuantumGroup.LusztigRep.Grading
import Canon.Lemmas.QuantumGroup.LusztigRep.BidegreeScale
import Canon.Lemmas.QuantumGroup.RestrictedOfRootLattice

/-!
# Local finiteness of `Rep_q(G)`

Let `k` be a field in which `q` is not a root of unity.

* `Uq.finiteDimensional_range_evalVec`: if a power of every `F_i` kills a vector, then the span
  of the images of the vector under the words in the `F_i` has finite dimension: it is a quotient
  of a finite-dimensional quotient of a Verma module.
* `LusztigRep.exists_freeLusztigRep_hom`: every finite set of vectors of an object of `Rep_q(G)`
  lies in the image of an injective morphism from an object of finite dimension.
-/

universe u

open CategoryTheory

noncomputable section

namespace QuantumGroup

section Uq

open Triangular

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} {V : Type*} [AddCommGroup V] [Module k V]
  [Module (Uq k q (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V]

/-- **The span of the words in the `F_i` applied to a vector killed by powers of the `F_i` has
finite dimension**, for finite type and `q` not a root of unity. -/
theorem Uq.finiteDimensional_range_evalVec (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {v : V} (n : I → ℕ)
    (hv : ∀ i, Uq.F k q (RootDatum.rootLattice C) i ^ (n i + 1) • v = 0) :
    FiniteDimensional k (LinearMap.range (Uq.evalVec q (RootDatum.rootLattice C) v)) := by
  classical
  have := finiteDimensional_quotient_vermaPowSub hC hq n
  let f := ((vermaPowSub C q n).mkQ.restrictScalars k).comp
    (Uq.evalVec q (RootDatum.rootLattice C)
      (vermaVac q (RootDatum.rootLattice C) (C.weight fun i => (n i : ℤ))))
  have hker : LinearMap.ker f ≤ LinearMap.ker (Uq.evalVec q (RootDatum.rootLattice C) v) := by
    intro y hy
    have hy' := (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hy)
    obtain ⟨t, ht, ht2⟩ := Uq.exists_evalVec_eq_of_mem_span_F_pow
      (K_smul_vermaVac q (RootDatum.rootLattice C) (C.weight fun i => (n i : ℤ)))
      (E_smul_vermaVac q (RootDatum.rootLattice C) (C.weight fun i => (n i : ℤ))) n
      (fun i => LatticeDatum.weight_rootLattice_root C _ i) hy'
    have h2 : Uq.evalVec q (RootDatum.rootLattice C)
        (vermaVac q (RootDatum.rootLattice C) (C.weight fun i => (n i : ℤ))) (y - t) = 0 := by
      rw [map_sub, ht2]
      exact sub_self _
    have h3 : Uq.evalVec q (RootDatum.rootLattice C) v (y - t) = 0 := by
      rw [Uq.evalVec_apply, (Words.eval_F_eq_zero_iff q (RootDatum.rootLattice C) _).mpr
        ((evalVec_vermaVac_eq_zero_iff _).mp h2), zero_smul]
    have hle : (⨆ i, LinearMap.range ((Words.snocR i : Module.End k (List I →₀ k)) ^
        (n i + 1))) ≤ LinearMap.ker (Uq.evalVec q (RootDatum.rootLattice C) v) := by
      refine iSup_le fun i => ?_
      rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker, ← Uq.evalVec_F_pow_smul, hv i, Uq.evalVec_apply, smul_zero]
    rw [map_sub, LinearMap.mem_ker.mp (hle ht), sub_zero] at h3
    exact h3
  let g : LinearMap.range f →ₗ[k] V :=
    ((LinearMap.ker f).liftQ _ hker).comp f.quotKerEquivRange.symm.toLinearMap
  have hg : LinearMap.range g = LinearMap.range (Uq.evalVec q (RootDatum.rootLattice C) v) := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_liftQ]
  rw [← hg]
  infer_instance

end Uq

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

namespace LusztigRep

/-- A vector is the sum of its homogeneous components. -/
theorem sum_proj_support {k : Type u} [CommRing k] {q : kˣ} (V : LusztigRep G k q) (v : V.V) :
    ∑ x ∈ (V.finite_support_proj v).toFinset, V.proj x v = v := by
  classical
  rw [← finsum_eq_sum _ (V.finite_support_proj v)]
  refine Submodule.iSup_induction V.weight (motive := fun v => ∑ᶠ x, V.proj x v = v) (x := v)
    (V.iSup_weight ▸ Submodule.mem_top) (fun y w hw => ?_) (by simp) fun a b ha hb => ?_
  · rw [finsum_eq_single _ y fun x hx => V.proj_of_mem_of_ne hw (Ne.symm hx), V.proj_of_mem hw]
  · simp only [map_add]
    rw [finsum_add_distrib (V.finite_support_proj a) (V.finite_support_proj b), ha, hb]

section restrict

variable {k : Type u} [CommRing k] {q : kˣ} (V : LusztigRep G k q) (M : Submodule k V.V)
  (hρ : ∀ a, ∀ v ∈ M, V.ρ a v ∈ M) (hM : ∀ x, ∀ v ∈ M, V.proj x v ∈ M)

include hM in
/-- A subspace that contains the components of its vectors is the sum of its homogeneous
parts. -/
theorem iSup_comap_weight : ⨆ x, (V.weight x).comap M.subtype = ⊤ := by
  classical
  refine eq_top_iff.mpr fun w _ => ?_
  let S := (V.finite_support_proj w.1).toFinset
  have h : w = ∑ x ∈ S, (⟨V.proj x w.1, hM x w.1 w.2⟩ : M) := Subtype.ext <| by
    rw [Submodule.coe_sum]
    exact (V.sum_proj_support w.1).symm
  rw [h]
  exact Submodule.sum_mem _ fun x _ => Submodule.mem_iSup_of_mem x (V.proj_mem x w.1)

/-- The subobject on a subspace that is stable under the quantum group and contains the
components of its vectors. -/
def restrict : LusztigRep G k q where
  V := M
  ρ := AlgHom.ofLinearMap
    { toFun := fun a => (V.ρ a).restrict (hρ a)
      map_add' := fun a b => LinearMap.ext fun v => Subtype.ext <| by simp
      map_smul' := fun c a => LinearMap.ext fun v => Subtype.ext <| by simp }
    (LinearMap.ext fun v => Subtype.ext <| by simp)
    fun a b => LinearMap.ext fun v => Subtype.ext <| by simp
  weight x := (V.weight x).comap M.subtype
  iSupIndep_weight x := disjoint_iff_inf_le.mpr fun v ⟨h1, h2⟩ => Subtype.ext <| by
    have h3 : v.1 ∈ ⨆ (y) (_ : y ≠ x), V.weight y := by
      have h := Submodule.mem_map_of_mem (f := M.subtype) h2
      simp only [Submodule.map_iSup] at h
      exact (iSup₂_mono fun y _ => Submodule.map_comap_le _ _ : _ ≤ ⨆ (y) (_ : y ≠ x), V.weight y) h
    exact Submodule.disjoint_def.mp (V.iSupIndep_weight x) v.1 h1 h3
  iSup_weight := V.iSup_comap_weight M hM
  K_apply μ x v hv := Subtype.ext (V.K_apply μ x v.1 hv)
  kBinomial_apply i c t x v hv := Subtype.ext (V.kBinomial_apply i c t x v.1 hv)
  E_mem i r x v hv := V.E_mem i r x v.1 hv
  F_mem i r x v hv := V.F_mem i r x v.1 hv
  finite_E i v := (V.finite_E i v.1).subset fun r hr h => hr (Subtype.ext h)
  finite_F i v := (V.finite_F i v.1).subset fun r hr h => hr (Subtype.ext h)

/-- The inclusion of a subobject. -/
def restrictι : V.restrict M hρ hM ⟶ V :=
  ⟨M.subtype, fun _ => LinearMap.ext fun _ => rfl, fun _ _ hv => hv⟩

end restrict

section Field

variable {k : Type u} [Field k] {q : kˣ} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (V : LusztigRep G k q)

/-- The action on `V` of the quantum group of the root lattice at `q`, for `q` not a root of
unity in the field `k`. -/
def rootLatticeRep : Uq k q (RootDatum.rootLattice G.cartan) →ₐ[k] Module.End k V.V :=
  RestrictedUq.fractionLift (RootDatum.rootLattice G.cartan) q rfl
    (fun i => val_pow_sub_inv_ne_zero hq (G.cartan.d_pos i))
    (V.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum k q))

/-- `E_i` acts as `E_i^(1)`. -/
theorem rootLatticeRep_E (i : I) :
    V.rootLatticeRep hq (Uq.E k q _ i) = V.ρ (RestrictedUq.E G.latticeDatum k q i 1) := by
  rw [rootLatticeRep, RestrictedUq.fractionLift_E, AlgHom.comp_apply,
    RestrictedUq.ofRootLattice_E]

/-- `F_i` acts as `F_i^(1)`. -/
theorem rootLatticeRep_F (i : I) :
    V.rootLatticeRep hq (Uq.F k q _ i) = V.ρ (RestrictedUq.F G.latticeDatum k q i 1) := by
  rw [rootLatticeRep, RestrictedUq.fractionLift_F, AlgHom.comp_apply,
    RestrictedUq.ofRootLattice_F]

/-- `K_μ` multiplies the vectors of degree `x` by a scalar. -/
theorem rootLatticeRep_K_apply (μ : I →₀ ℤ) {x : Λ} {v : V.V} (hv : v ∈ V.weight x) :
    V.rootLatticeRep hq (Uq.K k q _ μ) v =
      ((q ^ Uq.rootSum G.latticeDatum μ x : kˣ) : k) • v := by
  rw [rootLatticeRep, RestrictedUq.fractionLift_K, AlgHom.comp_apply,
    RestrictedUq.ofRootLattice_K]
  exact V.K_apply _ x v hv

include hq in
/-- The quantum factorials do not vanish. -/
theorem qFactorial_d_ne_zero (i : I) (n : ℕ) : qFactorial (q ^ G.cartan.d i) n ≠ 0 :=
  KBinomial.qFactorial_ne_zero (fun m hm h =>
    hq (G.cartan.d i * m) (mul_ne_zero (G.cartan.d_pos i).ne' hm) (by rw [pow_mul]; exact h)) n

/-- Powers of `E_i` and `F_i` kill every vector. -/
theorem exists_pow_rootLatticeRep_apply_eq_zero (v : V.V) :
    ∃ n : I → ℕ, ∀ i, (V.rootLatticeRep hq (Uq.E k q _ i) ^ (n i + 1)) v = 0 ∧
      (V.rootLatticeRep hq (Uq.F k q _ i) ^ (n i + 1)) v = 0 := by
  have h : ∀ i, ∃ n : ℕ, (V.rootLatticeRep hq (Uq.E k q _ i) ^ (n + 1)) v = 0 ∧
      (V.rootLatticeRep hq (Uq.F k q _ i) ^ (n + 1)) v = 0 := by
    intro i
    obtain ⟨n, hn⟩ := ((V.finite_E i v).union (V.finite_F i v)).bddAbove
    refine ⟨n, ?_, ?_⟩
    · rw [rootLatticeRep, RestrictedUq.fractionLift_E_pow, AlgHom.comp_apply,
        RestrictedUq.ofRootLattice_E, LinearMap.smul_apply]
      by_contra hne
      exact Nat.not_succ_le_self n (hn (Or.inl fun h0 => hne (by rw [h0, smul_zero])))
    · rw [rootLatticeRep, RestrictedUq.fractionLift_F_pow, AlgHom.comp_apply,
        RestrictedUq.ofRootLattice_F, LinearMap.smul_apply]
      by_contra hne
      exact Nat.not_succ_le_self n (hn (Or.inr fun h0 => hne (by rw [h0, smul_zero])))
  choose n hn using h
  exact ⟨n, hn⟩

/-- A subspace of finite dimension is stable if it is stable under all `E_i^(1)`, `F_i^(1)` and
contains the components of its vectors. -/
theorem apply_mem_of_generators (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (M : Submodule k V.V)
    (hE : ∀ i, ∀ v ∈ M, V.ρ (RestrictedUq.E G.latticeDatum k q i 1) v ∈ M)
    (hF : ∀ i, ∀ v ∈ M, V.ρ (RestrictedUq.F G.latticeDatum k q i 1) v ∈ M)
    (hM : ∀ x, ∀ v ∈ M, V.proj x v ∈ M) (a : RestrictedUq G.latticeDatum k q) :
    ∀ v ∈ M, V.ρ a v ∈ M := by
  classical
  have hpow : ∀ b, (∀ v ∈ M, V.ρ b v ∈ M) → ∀ n : ℕ, ∀ v ∈ M, V.ρ (b ^ n) v ∈ M := by
    intro b hb n
    induction n with
    | zero => intro v hv; simpa using hv
    | succ n ih =>
      intro v hv
      rw [pow_succ, map_mul, Module.End.mul_apply]
      exact ih _ (hb v hv)
  have ha : a ∈ Algebra.adjoin k _ :=
    (RestrictedUq.adjoin_generators G.latticeDatum k q).symm ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem b hb =>
    intro v hv
    obtain (⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩ := hb
    · have h := hpow _ (hE i) n v hv
      rw [RestrictedUq.E_one_pow, map_smul, LinearMap.smul_apply] at h
      exact (Submodule.smul_mem_iff _ (qFactorial_d_ne_zero hq i n)).mp h
    · have h := hpow _ (hF i) n v hv
      rw [RestrictedUq.F_one_pow, map_smul, LinearMap.smul_apply] at h
      exact (Submodule.smul_mem_iff _ (qFactorial_d_ne_zero hq i n)).mp h
    · rw [← V.sum_proj_support v, map_sum]
      refine Submodule.sum_mem _ fun x _ => ?_
      rw [V.K_apply μ x _ (V.proj_mem x v)]
      exact M.smul_mem _ (hM x v hv)
  | algebraMap r =>
    intro v hv
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact M.smul_mem r hv
  | add b c _ _ hb hc =>
    intro v hv
    rw [map_add]
    exact add_mem (hb v hv) (hc v hv)
  | mul b c _ _ hb hc =>
    intro v hv
    rw [map_mul]
    exact hb _ (hc v hv)

/-- A homogeneous vector lies in a subspace of finite dimension that is stable under the
quantum group and contains the components of its vectors: the span of the words in the `F_i`
applied to the words in the `E_i` applied to the vector. -/
theorem exists_stable_of_mem_weight (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {x : Λ} {v : V.V}
    (hv : v ∈ V.weight x) :
    ∃ M : Submodule k V.V, FiniteDimensional k M ∧ v ∈ M ∧ (∀ a, ∀ w ∈ M, V.ρ a w ∈ M) ∧
      ∀ y, ∀ w ∈ M, V.proj y w ∈ M := by
  classical
  let σ := V.rootLatticeRep hq
  let Ew : List I → Uq k q (RootDatum.rootLattice G.cartan) :=
    fun w => (w.map (Uq.E k q (RootDatum.rootLattice G.cartan))).prod
  let Fw : List I → Uq k q (RootDatum.rootLattice G.cartan) :=
    fun w => (w.map (Uq.F k q (RootDatum.rootLattice G.cartan))).prod
  let eW : List I → V.V := fun w => σ (Ew w) v
  have hEstep : ∀ i y (u : V.V), u ∈ V.weight y →
      σ (Uq.E k q _ i) u ∈ V.weight (y + G.root i) := fun i y u hu => by
    rw [rootLatticeRep_E]
    simpa using V.E_mem i 1 y u hu
  have hFstep : ∀ i y (u : V.V), u ∈ V.weight y →
      σ (Uq.F k q _ i) u ∈ V.weight (y - G.root i) := fun i y u hu => by
    rw [rootLatticeRep_F]
    simpa using V.F_mem i 1 y u hu
  have heW : ∀ w, ∃ y, eW w ∈ V.weight y := by
    intro w
    induction w with
    | nil => exact ⟨x, by simpa [eW, Ew] using hv⟩
    | cons i w ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨y + G.root i, ?_⟩
      simp only [eW, Ew, List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply] at hy ⊢
      exact hEstep i y _ hy
  let fW : List I → List I → V.V := fun u w => σ (Fw u) (eW w)
  have hfW : ∀ u w, ∃ y, fW u w ∈ V.weight y := by
    intro u w
    induction u with
    | nil =>
      obtain ⟨y, hy⟩ := heW w
      exact ⟨y, by simpa [fW, Fw] using hy⟩
    | cons i u ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨y - G.root i, ?_⟩
      simp only [fW, Fw, List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply] at hy ⊢
      exact hFstep i y _ hy
  let M : Submodule k V.V := Submodule.span k (Set.range fun p : List I × List I => fW p.1 p.2)
  have hmem : ∀ u w, fW u w ∈ M := fun u w => Submodule.subset_span ⟨(u, w), rfl⟩
  have hF : ∀ i, ∀ m ∈ M, σ (Uq.F k q _ i) m ∈ M := by
    intro i m hm
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨⟨u, w⟩, rfl⟩ := hm
      simpa [fW, Fw] using hmem (i :: u) w
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact M.smul_mem c ha
  have hEgen : ∀ i u w, σ (Uq.E k q _ i) (fW u w) ∈ M := by
    intro i u w
    induction u with
    | nil => simpa [fW, Fw, eW, Ew] using hmem [] (i :: w)
    | cons j u ih =>
      have h1 : fW (j :: u) w = σ (Uq.F k q _ j) (fW u w) := by simp [fW, Fw]
      rw [h1, ← Module.End.mul_apply, ← map_mul]
      by_cases hij : i = j
      · subst hij
        rw [eq_add_of_sub_eq (Uq.E_mul_F_sub (k := k) (q := q)
          (R := RootDatum.rootLattice G.cartan) i), map_add, LinearMap.add_apply, map_mul,
          Module.End.mul_apply, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply]
        obtain ⟨y, hy⟩ := hfW u w
        refine add_mem (M.smul_mem _ ?_) (hF i _ ih)
        rw [rootLatticeRep_K_apply hq V _ hy, rootLatticeRep_K_apply hq V _ hy, ← sub_smul]
        exact M.smul_mem _ (hmem u w)
      · rw [Uq.E_mul_F_comm hij, map_mul, Module.End.mul_apply]
        exact hF j _ ih
  have hE : ∀ i, ∀ m ∈ M, σ (Uq.E k q _ i) m ∈ M := by
    intro i m hm
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨⟨u, w⟩, rfl⟩ := hm
      exact hEgen i u w
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact M.smul_mem c ha
  have hM : ∀ y, ∀ m ∈ M, V.proj y m ∈ M := by
    intro y m hm
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨⟨u, w⟩, rfl⟩ := hm
      obtain ⟨z, hz⟩ := hfW u w
      by_cases hzy : z = y
      · rw [← hzy, V.proj_of_mem hz]
        exact hmem u w
      · rw [V.proj_of_mem_of_ne hz hzy]
        exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact M.smul_mem c ha
  refine ⟨M, ?_, by simpa [fW, Fw, eW, Ew] using hmem [] [],
    fun a m hm => V.apply_mem_of_generators hq M
      (fun i m hm => by simpa only [σ, rootLatticeRep_E] using hE i m hm)
      (fun i m hm => by simpa only [σ, rootLatticeRep_F] using hF i m hm) hM a m hm, hM⟩
  -- finite dimension: first the words in the `E_i`
  let _ : Module (Uq k q (RootDatum.rootLattice G.cartan)) V.V :=
    Module.compHom V.V σ.toRingHom
  have _ : IsScalarTower k (Uq k q (RootDatum.rootLattice G.cartan)) V.V := ⟨fun c u w => by
    change σ (c • u) w = c • σ u w
    rw [map_smul]
    rfl⟩
  have hFfin : ∀ u : V.V, FiniteDimensional k (LinearMap.range
      (Uq.evalVec q (RootDatum.rootLattice G.cartan) u)) := fun u => by
    obtain ⟨m, hm⟩ := V.exists_pow_rootLatticeRep_apply_eq_zero hq u
    refine Uq.finiteDimensional_range_evalVec G.isFiniteType hq m fun i => ?_
    change σ (Uq.F k q _ i ^ (m i + 1)) u = 0
    rw [map_pow]
    exact (hm i).2
  have hfg : (Submodule.span k (Set.range eW)).FG := by
    let τ := σ.comp (Uq.chevalleyHom k q (RootDatum.rootLattice G.cartan))
    obtain ⟨n, hn⟩ := V.exists_pow_rootLatticeRep_apply_eq_zero hq v
    have h : FiniteDimensional k (Submodule.span k (Set.range eW)) := by
      let _ : Module (Uq k q (RootDatum.rootLattice G.cartan)) V.V :=
        Module.compHom V.V τ.toRingHom
      have _ : IsScalarTower k (Uq k q (RootDatum.rootLattice G.cartan)) V.V := ⟨fun c u w => by
        change τ (c • u) w = c • τ u w
        rw [map_smul]
        rfl⟩
      have h := Uq.finiteDimensional_range_evalVec (V := V.V) G.isFiniteType hq (v := v) n
        fun i => by
          change τ (Uq.F k q _ i ^ (n i + 1)) v = 0
          rw [map_pow, AlgHom.comp_apply, Uq.chevalleyHom_F]
          exact (hn i).1
      refine Submodule.finiteDimensional_of_le
        (S₂ := LinearMap.range (Uq.evalVec q (RootDatum.rootLattice G.cartan) v))
        (Submodule.span_le.mpr ?_)
      rintro _ ⟨w, rfl⟩
      refine ⟨Finsupp.single w 1, ?_⟩
      rw [Uq.evalVec_single, one_smul]
      change τ ((w.map (Uq.F k q _)).prod) v = σ (Ew w) v
      rw [AlgHom.comp_apply, map_list_prod, List.map_map]
      congr 3
      exact List.map_congr_left fun i _ => Uq.chevalleyHom_F i
    exact Module.Finite.iff_fg.mp h
  obtain ⟨T, -, hT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  have hTfin : FiniteDimensional k ↥(⨆ t : T, LinearMap.range
      (Uq.evalVec q (RootDatum.rootLattice G.cartan) (t : V.V))) := by
    have := fun t : T => hFfin (t : V.V)
    infer_instance
  refine Submodule.finiteDimensional_of_le (S₂ := ⨆ t : T, LinearMap.range
    (Uq.evalVec q (RootDatum.rootLattice G.cartan) (t : V.V))) (Submodule.span_le.mpr ?_)
  rintro _ ⟨⟨u, w⟩, rfl⟩
  have hle : Submodule.span k (T : Set V.V) ≤ Submodule.comap (σ (Fw u)) (⨆ t : T, LinearMap.range
      (Uq.evalVec q (RootDatum.rootLattice G.cartan) (t : V.V))) := by
    refine Submodule.span_le.mpr fun t ht => Submodule.mem_iSup_of_mem ⟨t, ht⟩ ?_
    refine ⟨Finsupp.single u 1, ?_⟩
    rw [Uq.evalVec_single, one_smul]
    rfl
  exact hle (hT ▸ Submodule.subset_span ⟨w, rfl⟩)

include hq in
/-- **Local finiteness**: every finite set of vectors lies in the image of an injective morphism
from an object of finite dimension. -/
theorem exists_freeLusztigRep_hom (s : Finset V.V) :
    ∃ (X : FreeLusztigRep G k q) (f : X.obj ⟶ V),
      Function.Injective f.1 ∧ ∀ v ∈ s, v ∈ LinearMap.range f.1 := by
  classical
  let P : Submodule k V.V → Prop := fun M => FiniteDimensional k M ∧
    (∀ a, ∀ w ∈ M, V.ρ a w ∈ M) ∧ ∀ y, ∀ w ∈ M, V.proj y w ∈ M
  have hbot : P ⊥ := ⟨inferInstance, fun a w hw => by
      rw [(Submodule.mem_bot k).mp hw, map_zero]; exact zero_mem _,
    fun y w hw => by rw [(Submodule.mem_bot k).mp hw, map_zero]; exact zero_mem _⟩
  have hsup : ∀ A B, P A → P B → P (A ⊔ B) := fun A B ⟨hA, hA', hA''⟩ ⟨hB, hB', hB''⟩ =>
    ⟨inferInstance, fun a w hw => by
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp hw
      rw [map_add]
      exact Submodule.add_mem_sup (hA' a c hc) (hB' a d hd),
    fun y w hw => by
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp hw
      rw [map_add]
      exact Submodule.add_mem_sup (hA'' y c hc) (hB'' y d hd)⟩
  have hv : ∀ v, ∃ M, P M ∧ v ∈ M := by
    intro v
    refine Submodule.iSup_induction V.weight (motive := fun v => ∃ M, P M ∧ v ∈ M)
      (x := v) (V.iSup_weight ▸ Submodule.mem_top) (fun y w hw => ?_)
      ⟨⊥, hbot, zero_mem _⟩ fun a b ⟨A, hA, ha⟩ ⟨B, hB, hb⟩ =>
        ⟨A ⊔ B, hsup A B hA hB, Submodule.add_mem_sup ha hb⟩
    obtain ⟨M, h1, h2, h3, h4⟩ := V.exists_stable_of_mem_weight hq hw
    exact ⟨M, ⟨h1, h3, h4⟩, h2⟩
  choose M hM hvM using hv
  obtain ⟨hfin, hρ, hproj⟩ : P (s.sup M) :=
    Finset.sup_induction hbot (fun A hA B hB => hsup A B hA hB) fun v _ => hM v
  refine ⟨⟨V.restrict _ hρ hproj, ⟨hfin, Module.Free.of_divisionRing k _⟩⟩,
    V.restrictι _ hρ hproj, Subtype.val_injective, fun v hv => ?_⟩
  exact ⟨⟨v, Finset.le_sup (f := M) hv (hvM v)⟩, rfl⟩

end Field

end LusztigRep

end QuantumGroup

end
