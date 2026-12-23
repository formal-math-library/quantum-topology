import Canon.NumberTheory.FunctionField.WeilGroup
import Canon.NumberTheory.LocalField.ClassFieldTheory.Existence
import Mathlib.Analysis.Quaternion
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.GroupTheory.Transfer
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.FunctionField
import Mathlib.Topology.Algebra.Group.Matrix

noncomputable section

open ValuativeRel Quaternion

/-- The *Weil topology* on `W ≤ G` relative to `I ≤ G`: the coarsest topology finer than the
subspace topology in which every left coset `w(I ∩ W)` is open (the topology induced from the
discrete coset space `W ⧸ (I ∩ W)`); `I ∩ W` keeps its subspace topology from `G`.
See more: Milne, Arithmetic duality theorems, Example 8.1(a), p. 102.
See more: Fargues–Scholze, Geometrization of the local Langlands correspondence, §I.1, p. 7.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §1.3.3, unnumbered, p. 16.
Original citation: Milne, Class Field Theory, p. 15.
See more: Wedhorn, The local Langlands correspondence for GL(n) over p-adic fields,
arXiv:math/0011210, (1.1.8).
Catalogue: nt-def-weil-group-of-a-nonarchimedean-local-field. -/
@[instance_reducible]
def Subgroup.weilTopology {G : Type*} [Group G] [TopologicalSpace G] (W I : Subgroup G) :
    TopologicalSpace W :=
  TopologicalSpace.induced ((↑) : W → G) ‹_› ⊓
    TopologicalSpace.induced (QuotientGroup.mk : W → W ⧸ I.subgroupOf W) ⊥

/-- The Weil topology is a group topology when `I ∩ W` is normal in `W`: it is the infimum of the
topologies induced along the homomorphisms `W ↪ G` and `W → W ⧸ (I ∩ W)` (discrete).
See more: Milne, Arithmetic duality theorems, Example 8.1(a), p. 102.
See more: Milne, Arithmetic duality theorems, §8, unnumbered, case (c), p. 103.
Catalogue: nt-def-weil-group-of-a-nonarchimedean-local-field, nt-def-weil-group-3. -/
theorem Subgroup.isTopologicalGroup_weilTopology {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (W I : Subgroup G) (hI : (I.subgroupOf W).Normal) :
    @IsTopologicalGroup W (W.weilTopology I) _ :=
  letI : TopologicalSpace (W ⧸ I.subgroupOf W) := ⊥
  haveI : DiscreteTopology (W ⧸ I.subgroupOf W) := ⟨rfl⟩
  topologicalGroup_inf (topologicalGroup_induced W.subtype)
    (topologicalGroup_induced (QuotientGroup.mk' (I.subgroupOf W)))

namespace IsNonarchimedeanLocalField

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ks : Type*) [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]

/-- The topology of the Weil group `W_K ⊆ G_K` of a nonarchimedean local field: the inertia
group `I_K = Gal(K^s/K^un)` is open in `W_K` with its profinite topology. `φ : W_K ↪ G_K` is the
inclusion.
See more: Milne, Arithmetic duality theorems, Example 8.1(a), p. 102.
See more: Fargues–Scholze, Geometrization of the local Langlands correspondence, §I.1, p. 7.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §1.3.3, unnumbered, p. 16.
Original citation: Milne, Class Field Theory, p. 15.
See more: Wedhorn, The local Langlands correspondence for GL(n) over p-adic fields,
arXiv:math/0011210, (1.1.8).
Catalogue: nt-def-weil-group-of-a-nonarchimedean-local-field. -/
@[instance_reducible]
def weilTopology : TopologicalSpace (weilGroup K Ks) :=
  (weilGroup K Ks).weilTopology (IntermediateField.maxUnramified 𝒪[K] K Ks).fixingSubgroup

/-- The Weil group `W_K` as a type carrying the Weil topology as its instance (the subgroup
`weilGroup K Ks` itself inherits the Krull subspace topology of `G_K`).
See more: Milne, Arithmetic duality theorems, Example 8.1(a), p. 102.
Catalogue: nt-def-weil-group-of-a-nonarchimedean-local-field. -/
def WeilGroup : Type _ := weilGroup K Ks

/-- The group structure of `W_K`, that of the subgroup `weilGroup K Ks`.
See more: Milne, Arithmetic duality theorems, Example 8.1(a), p. 102.
Catalogue: nt-def-weil-group-of-a-nonarchimedean-local-field. -/
instance : Group (WeilGroup K Ks) := inferInstanceAs (Group (weilGroup K Ks))

/-- `W_K` carries the Weil topology.
See more: Milne, Arithmetic duality theorems, Example 8.1(a), p. 102.
Catalogue: nt-def-weil-group-of-a-nonarchimedean-local-field. -/
instance : TopologicalSpace (WeilGroup K Ks) := weilTopology K Ks

/-- The Weil topology makes `W_K` a topological group (`I_K ∩ W_K` is normal in `W_K`, since
`σ ∈ W_K` and `σ⁻¹` map `K^un` into itself).
See more: Milne, Arithmetic duality theorems, Example 8.1(a), p. 102.
Catalogue: nt-def-weil-group-of-a-nonarchimedean-local-field. -/
instance : IsTopologicalGroup (WeilGroup K Ks) :=
  Subgroup.isTopologicalGroup_weilTopology (weilGroup K Ks)
    (IntermediateField.maxUnramified 𝒪[K] K Ks).fixingSubgroup <| by
    refine ⟨fun τ hτ σ => Subgroup.mem_subgroupOf.2
      ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_)⟩
    obtain ⟨m, hm⟩ := (σ⁻¹).2
    have h1 := hm ⟨x, hx⟩
    have h2 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (Subgroup.mem_subgroupOf.1 hτ) _
      ((frobeniusMaxUnramified K Ks ^ m) ⟨x, hx⟩).2
    rw [Subgroup.coe_mul, Subgroup.coe_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, h1, h2, ← h1,
      ← AlgEquiv.mul_apply, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one,
      AlgEquiv.one_apply]

/-- The *Weil–Deligne group* `W_K' = W_K × SL₂(ℂ)` of a nonarchimedean local field `K`, with the
product of the Weil topology and the complex topology.
See more: Milne, Arithmetic duality theorems, §8, p. 101, unnumbered, prose.
Catalogue: nt-def-weil-deligne-group-2. -/
abbrev WeilDeligneGroup : Type _ := WeilGroup K Ks × Matrix.SpecialLinearGroup (Fin 2) ℂ

end IsNonarchimedeanLocalField

namespace FunctionField

variable (Fq K Ks : Type*) [Field Fq] [Fintype Fq] [Field K] [Algebra Fq K] [Field Ks]
  [Algebra K Ks] [Algebra Fq Ks] [IsScalarTower Fq K Ks]

/-- The topology of the Weil group `W_K = Field.weilGroup Fq K Ks` of a function field:
`Gal(K^s/Kk̄)` is open in `W_K` with its profinite topology, `k̄` the constants of `K^s`.
Defined for any tower `Fq ⊆ K ⊆ Ks` with `Fq` finite; the source's case is `K` a function field
over `Fq` and `Ks` a separable closure of `K`.
See more: Milne, Arithmetic duality theorems, §8, unnumbered, case (c), p. 103.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.2.1, unnumbered, p. 29.
Catalogue: nt-def-weil-group-3. -/
@[instance_reducible]
def weilTopology : TopologicalSpace (Field.weilGroup Fq K Ks) :=
  (Field.weilGroup Fq K Ks).weilTopology
    (IntermediateField.adjoin K (algebraicClosure Fq Ks : Set Ks)).fixingSubgroup

/-- The Weil group `W_K` of a function field as a type carrying the Weil topology as its
instance (the subgroup `Field.weilGroup Fq K Ks` inherits the Krull subspace topology); for any
tower `Fq ⊆ K ⊆ Ks` with `Fq` finite, as `weilTopology`.
See more: Milne, Arithmetic duality theorems, §8, unnumbered, case (c), p. 103.
Catalogue: nt-def-weil-group-3. -/
def WeilGroup : Type _ := Field.weilGroup Fq K Ks

/-- The group structure of `W_K`, that of the subgroup `Field.weilGroup Fq K Ks`.
See more: Milne, Arithmetic duality theorems, §8, unnumbered, case (c), p. 103.
Catalogue: nt-def-weil-group-3. -/
instance : Group (WeilGroup Fq K Ks) := inferInstanceAs (Group (Field.weilGroup Fq K Ks))

/-- `W_K` carries the Weil topology.
See more: Milne, Arithmetic duality theorems, §8, unnumbered, case (c), p. 103.
Catalogue: nt-def-weil-group-3. -/
instance : TopologicalSpace (WeilGroup Fq K Ks) := weilTopology Fq K Ks

/-- The Weil topology makes `W_K` a topological group (`Gal(K^s/Kk̄)` is normal in `Gal(K^s/K)`,
since every `σ` maps `k̄ = algebraicClosure Fq Ks` into itself and so stabilises `Kk̄`).
See more: Milne, Arithmetic duality theorems, §8, unnumbered, case (c), p. 103.
Catalogue: nt-def-weil-group-3. -/
instance : IsTopologicalGroup (WeilGroup Fq K Ks) :=
  Subgroup.isTopologicalGroup_weilTopology (Field.weilGroup Fq K Ks)
    (IntermediateField.adjoin K (algebraicClosure Fq Ks : Set Ks)).fixingSubgroup <|
      @Subgroup.normal_subgroupOf _ _ _ _ <| by
    refine ⟨fun τ hτ σ => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_⟩
    have hσ : σ⁻¹ x ∈ IntermediateField.adjoin K (algebraicClosure Fq Ks : Set Ks) := by
      induction hx using IntermediateField.adjoin_induction with
      | mem y hy =>
        exact IntermediateField.subset_adjoin K (algebraicClosure Fq Ks : Set Ks)
          ((map_mem_algebraicClosure_iff ((σ⁻¹ : Ks ≃ₐ[K] Ks).toAlgHom.restrictScalars Fq)).2 hy)
      | algebraMap c => rw [AlgEquiv.commutes]; exact IntermediateField.algebraMap_mem _ c
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | inv y _ hy => rw [map_inv₀]; exact inv_mem hy
      | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ _ hσ, ← AlgEquiv.mul_apply,
      mul_inv_cancel, AlgEquiv.one_apply]

end FunctionField

/-- The *Weil group of `ℝ`*, `W_ℝ = ℂ^× ⊔ ℂ^× j ⊆ ℍ^×`: the units `q` with `q ∈ ℂ = ℝ + ℝi` or
`q ∈ ℂj = ℝj + ℝk`. In `ℍ`, `j² = -1` and `jzj⁻¹ = z̄` for `z ∈ ℂ`. (`W_ℂ` is `ℂˣ`.)
See more: Milne, Arithmetic duality theorems, Example 8.1(b), p. 102.
See more: Fargues–Scholze, Geometrization of the local Langlands correspondence, §I.1, p. 7.
Catalogue: nt-def-weil-group-2. -/
def Real.weilGroup : Subgroup ℍ[ℝ]ˣ where
  carrier := {u | ((u : ℍ[ℝ]).imJ = 0 ∧ (u : ℍ[ℝ]).imK = 0) ∨
    ((u : ℍ[ℝ]).re = 0 ∧ (u : ℍ[ℝ]).imI = 0)}
  mul_mem' := by
    rintro a b (⟨h1, h2⟩ | ⟨h1, h2⟩) (⟨h3, h4⟩ | ⟨h3, h4⟩) <;>
      simp only [Set.mem_ofPred_eq, Units.val_mul, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul, h1, h2, h3, h4, mul_zero, zero_mul, sub_zero,
        add_zero, zero_add, sub_self, and_self, true_or, or_true]
  one_mem' := Or.inl ⟨rfl, rfl⟩
  inv_mem' := by
    intro u hu
    have e : ((u⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) = (Quaternion.normSq (u : ℍ[ℝ]))⁻¹ • star (u : ℍ[ℝ]) :=
      Units.val_inv_eq_inv_val u
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [Set.mem_ofPred_eq, e, h1, h2, Quaternion.re_smul, Quaternion.imI_smul,
        Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_star, Quaternion.imI_star,
        Quaternion.imJ_star, Quaternion.imK_star, neg_zero, smul_zero, and_self, true_or, or_true]

namespace Real

/-- `ℂ^× ↪ W_ℝ`, `z ↦ z ∈ ℂ ⊆ ℍ`: the subgroup `ℂ^×` of `W_ℝ`.
See more: Milne, Arithmetic duality theorems, Example 8.1(b), p. 102.
Catalogue: nt-def-weil-group-2. -/
def weilGroupOfComplex : ℂˣ →* weilGroup :=
  (Units.map (Quaternion.ofComplex : ℂ →ₐ[ℝ] ℍ[ℝ]).toMonoidHom).codRestrict _
    fun _ => Or.inl ⟨rfl, rfl⟩

/-- The element `j ∈ W_ℝ` (`j² = -1`, `jzj⁻¹ = z̄`).
See more: Milne, Arithmetic duality theorems, Example 8.1(b), p. 102.
Catalogue: nt-def-weil-group-2. -/
def weilGroupJ : weilGroup :=
  ⟨Units.mk0 ⟨0, 0, 1, 0⟩ fun h => by
    simpa only [Quaternion.imJ_zero, one_ne_zero] using congrArg QuaternionAlgebra.imJ h,
    Or.inr ⟨rfl, rfl⟩⟩

open Classical in
/-- `φ : W_ℝ → Gal(ℂ/ℝ)`: `ℂ^×` goes to `1`, `ℂ^× j` to complex conjugation.
See more: Milne, Arithmetic duality theorems, Example 8.1(b), p. 102.
Catalogue: nt-def-weil-group-2. -/
def weilGroupToGal : weilGroup →* (ℂ ≃ₐ[ℝ] ℂ) where
  toFun w := if ((w : ℍ[ℝ]ˣ) : ℍ[ℝ]).imJ = 0 ∧ ((w : ℍ[ℝ]ˣ) : ℍ[ℝ]).imK = 0 then 1
    else Complex.conjAe
  map_one' := if_pos ⟨rfl, rfl⟩
  map_mul' a b := by
    have hJ : ∀ c : weilGroup, ((c : ℍ[ℝ]ˣ) : ℍ[ℝ]).re = 0 ∧ ((c : ℍ[ℝ]ˣ) : ℍ[ℝ]).imI = 0 →
        ¬ (((c : ℍ[ℝ]ˣ) : ℍ[ℝ]).imJ = 0 ∧ ((c : ℍ[ℝ]ˣ) : ℍ[ℝ]).imK = 0) :=
      fun c ⟨h1, h2⟩ ⟨h3, h4⟩ => (c : ℍ[ℝ]ˣ).ne_zero (by ext <;> simp only [h1, re_zero, h2,
          imI_zero, h3, imJ_zero, h4, imK_zero])
    have hc : Complex.conjAe * Complex.conjAe = (1 : ℂ ≃ₐ[ℝ] ℂ) := AlgEquiv.ext fun x => by
      simp only [AlgEquiv.mul_apply, Complex.conjAe_coe, RingHomCompTriple.comp_apply,
        RingHom.id_apply, AlgEquiv.one_apply]
    rcases a.2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases b.2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rw [if_pos (And.intro a1 a2), if_pos (And.intro b1 b2),
        if_pos (by simp only [Subgroup.coe_mul, Units.val_mul, imJ_mul, b1, mul_zero, b2, sub_self,
            a1, zero_mul, add_zero, a2, imK_mul, and_self]), one_mul]
    · rw [if_pos (And.intro a1 a2), if_neg (hJ b (And.intro b1 b2)),
        if_neg (hJ (a * b) (by simp only [Subgroup.coe_mul, Units.val_mul, re_mul, b1, mul_zero, b2,
            sub_self, a1, zero_mul, a2, imI_mul, add_zero, and_self])), one_mul]
    · rw [if_neg (hJ a (And.intro a1 a2)), if_pos (And.intro b1 b2),
        if_neg (hJ (a * b) (by simp only [Subgroup.coe_mul, Units.val_mul, re_mul, a1, zero_mul, a2,
            sub_self, b1, mul_zero, b2, imI_mul, add_zero, and_self])), mul_one]
    · rw [if_neg (hJ a (And.intro a1 a2)), if_neg (hJ b (And.intro b1 b2)),
        if_pos (by simp only [Subgroup.coe_mul, Units.val_mul, imJ_mul, a1, zero_mul, a2, sub_self,
            b1, mul_zero, add_zero, b2, imK_mul, and_self]), hc]

end Real

namespace MonoidHom

variable {W G : Type*} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [Group G]

/-- `W_F^c`: the closure of the commutator subgroup of `W_F = φ⁻¹(U)`, for `φ : W_K → G_K`.
See more: Milne, Arithmetic duality theorems, §8, 'Weil groups', p. 102, unnumbered, prose.
See more: Jacquet–Langlands, Automorphic forms on GL(2), §12, unnumbered, p. 204.
Catalogue: nt-def-relative-weil-group. -/
def weilCommutator (φ : W →* G) (U : Subgroup G) : Subgroup W :=
  ⁅U.comap φ, U.comap φ⁆.topologicalClosure

/-- `W_F^c` is normal in `W_K` when `U = G_F` is normal in `G_K`.
See more: Milne, Arithmetic duality theorems, §8, 'Weil groups', p. 102, unnumbered, prose.
See more: Jacquet–Langlands, Automorphic forms on GL(2), §12, unnumbered, p. 204.
Catalogue: nt-def-relative-weil-group. -/
instance (φ : W →* G) (U : Subgroup G) [U.Normal] : (φ.weilCommutator U).Normal :=
  Subgroup.is_normal_topologicalClosure _

/-- The *relative Weil group* `W_{F/K} = W_K/W_F^c` (cosets; a group when `F/K` is Galois), with
the quotient topology.
See more: Milne, Arithmetic duality theorems, §8, 'Weil groups', p. 102, unnumbered, prose.
See more: Jacquet–Langlands, Automorphic forms on GL(2), §12, unnumbered, p. 204.
Catalogue: nt-def-relative-weil-group. -/
abbrev RelativeWeilGroup (φ : W →* G) (U : Subgroup G) : Type _ :=
  W ⧸ φ.weilCommutator U

end MonoidHom

open Classical in
/-- The reciprocity map `r_ℝ : ℝ^× → W_ℝ^ab = W_{ℝ/ℝ}`: `r_ℝ(x) = [√x]` for `x > 0` and
`r_ℝ(x) = [√|x| j]` for `x < 0`, so `r_ℝ(-1) = [j]`.
See more: Milne, Arithmetic duality theorems, Example 8.1(b), p. 102.
Catalogue: nt-def-weil-group-2. -/
def Real.weilReciprocity : ℝˣ →* Real.weilGroupToGal.RelativeWeilGroup ⊤ where
  toFun x := QuotientGroup.mk (Real.weilGroupOfComplex
    (Units.mk0 ((√|(x : ℝ)| : ℝ) : ℂ) (by simp only [ne_eq, Complex.ofReal_eq_zero, abs_nonneg,
        sqrt_eq_zero, abs_eq_zero, x.ne_zero, not_false_eq_true])) *
      if (x : ℝ) < 0 then Real.weilGroupJ else 1)
  map_one' := by
    rw [← QuotientGroup.mk_one]
    congr 1
    rw [if_neg (by norm_num), mul_one]
    exact Subtype.ext (Units.ext (by ext <;> simp only [weilGroupOfComplex, AlgHom.toRingHom_eq_coe,
        RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_toMonoidHom, Units.val_one, abs_one, sqrt_one,
        Complex.ofReal_one, Units.mk0_one, map_one, re_one,
        OneMemClass.coe_one, imI_one, imJ_one, imK_one]))
  map_mul' x y := by
    let u : ℝˣ → Real.weilGroup := fun x => Real.weilGroupOfComplex
      (Units.mk0 ((√|(x : ℝ)| : ℝ) : ℂ) (by simp only [ne_eq, Complex.ofReal_eq_zero, abs_nonneg,
          sqrt_eq_zero, abs_eq_zero, x.ne_zero, not_false_eq_true])) *
        if (x : ℝ) < 0 then Real.weilGroupJ else 1
    have hJ : ((Real.weilGroupJ : ℍ[ℝ]ˣ) : ℍ[ℝ]).re = 0 ∧
        ((Real.weilGroupJ : ℍ[ℝ]ˣ) : ℍ[ℝ]).imI = 0 ∧
        ((Real.weilGroupJ : ℍ[ℝ]ˣ) : ℍ[ℝ]).imJ = 1 ∧ ((Real.weilGroupJ : ℍ[ℝ]ˣ) : ℍ[ℝ]).imK = 0 :=
      ⟨rfl, rfl, rfl, rfl⟩
    have hm : Real.weilGroupOfComplex (-1) ∈ Real.weilGroupToGal.weilCommutator ⊤ := by
      refine Subgroup.le_topologicalClosure _ ?_
      have e : Real.weilGroupOfComplex (-1) = Real.weilGroupJ *
          Real.weilGroupOfComplex (Units.mk0 Complex.I Complex.I_ne_zero) * Real.weilGroupJ⁻¹ *
            (Real.weilGroupOfComplex (Units.mk0 Complex.I Complex.I_ne_zero))⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
        refine Subtype.ext (Units.ext ?_)
        ext <;> simp only [weilGroupOfComplex, AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe,
            AlgHom.toRingHom_toMonoidHom, MonoidHom.codRestrict_apply, Units.map_neg, map_one,
            MulMemClass.mk_mul_mk, neg_mul, one_mul, Subgroup.coe_mul, Units.val_neg, Units.val_mul,
            Units.coe_map, Units.val_mk0, MonoidHom.coe_coe, coe_ofComplex, re_neg, re_mul,
            re_coeComplex, Complex.I_re, hJ, mul_zero, imI_coeComplex, Complex.I_im, sub_self,
            imJ_coeComplex, mul_one, imK_coeComplex, neg_zero, imI_neg, imI_mul, add_zero, imJ_neg,
            imJ_mul, imK_neg, imK_mul, zero_add, sub_zero, zero_sub]
      rw [e]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_comap.2 (Subgroup.mem_top _))
        (Subgroup.mem_comap.2 (Subgroup.mem_top _))
    have key : u x * u y = u (x * y) *
        if (x : ℝ) < 0 ∧ (y : ℝ) < 0 then Real.weilGroupOfComplex (-1) else 1 := by
      refine Subtype.ext (Units.ext ?_)
      rcases lt_or_gt_of_ne x.ne_zero with hx | hx <;>
        rcases lt_or_gt_of_ne y.ne_zero with hy | hy
      · have hxy : ¬ (x : ℝ) * y < 0 := not_lt.2 (mul_pos_of_neg_of_neg hx hy).le
        ext <;> simp only [weilGroupOfComplex, AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe,
            AlgHom.toRingHom_toMonoidHom, MonoidHom.codRestrict_apply, mul_ite, mul_one, hx,
            ↓reduceIte, hy, Subgroup.coe_mul, Units.val_mul, Units.coe_map, Units.val_mk0,
            MonoidHom.coe_coe, AlgHom.map_coe_real_complex, algebraMap_def, re_mul, re_coe, hJ,
            mul_zero, imI_coe, sub_self, imJ_coe, imK_coe, imI_mul, add_zero, imJ_mul, sub_zero,
            zero_sub, imK_mul, hxy, abs_mul, abs_nonneg, sqrt_mul, Complex.ofReal_mul,
            Units.mk0_mul, map_mul, and_self, Units.map_neg, map_one, MulMemClass.mk_mul_mk,
            mul_neg, Units.val_neg, re_neg, u, zero_mul, imI_neg, neg_zero, imJ_neg, imK_neg]
      · have hxy : (x : ℝ) * y < 0 := mul_neg_of_neg_of_pos hx hy
        ext <;> simp only [weilGroupOfComplex, AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe,
            AlgHom.toRingHom_toMonoidHom, MonoidHom.codRestrict_apply, mul_ite, mul_one, hx,
            ↓reduceIte, hy.not_gt, Subgroup.coe_mul, Units.val_mul, Units.coe_map, Units.val_mk0,
            MonoidHom.coe_coe, AlgHom.map_coe_real_complex, algebraMap_def, re_mul, re_coe, hJ,
            mul_zero, imI_coe, sub_self, imJ_coe, imK_coe, zero_mul, imI_mul, add_zero, imJ_mul,
            sub_zero, imK_mul, hxy, abs_mul, abs_nonneg, sqrt_mul, Complex.ofReal_mul,
            Units.mk0_mul, map_mul, and_false, u, zero_add]
      · have hxy : (x : ℝ) * y < 0 := mul_neg_of_pos_of_neg hx hy
        ext <;> simp only [weilGroupOfComplex, AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe,
            AlgHom.toRingHom_toMonoidHom, MonoidHom.codRestrict_apply, mul_ite, mul_one, hx.not_gt,
            ↓reduceIte, hy, Subgroup.coe_mul, Units.val_mul, Units.coe_map, Units.val_mk0,
            MonoidHom.coe_coe, AlgHom.map_coe_real_complex, algebraMap_def, re_mul, re_coe, hJ,
            mul_zero, imI_coe, sub_self, imJ_coe, imK_coe, imI_mul, add_zero, imJ_mul, sub_zero,
            zero_mul, imK_mul, hxy, abs_mul, abs_nonneg, sqrt_mul, Complex.ofReal_mul,
            Units.mk0_mul, map_mul, and_true, u]
      · have hxy : ¬ (x : ℝ) * y < 0 := not_lt.2 (mul_pos hx hy).le
        ext <;> simp only [weilGroupOfComplex, AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe,
            AlgHom.toRingHom_toMonoidHom, MonoidHom.codRestrict_apply, mul_ite, mul_one, hx.not_gt,
            ↓reduceIte, hy.not_gt, MulMemClass.mk_mul_mk, Units.val_mul, Units.coe_map,
            Units.val_mk0, MonoidHom.coe_coe, AlgHom.map_coe_real_complex, algebraMap_def, re_mul,
            re_coe, imI_coe, mul_zero, sub_zero, imJ_coe, imK_coe, hxy, abs_mul, abs_nonneg,
            sqrt_mul, Complex.ofReal_mul, Units.mk0_mul, map_mul, and_self, u, imI_mul, zero_mul,
            add_zero, sub_self, imJ_mul, imK_mul]
    show (u (x * y) : Real.weilGroupToGal.RelativeWeilGroup ⊤) = u x * u y
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq, key, inv_mul_cancel_left]
    split_ifs
    exacts [hm, one_mem _]

/-- `1 → A → W → Γ → 1` is a *Weil extension* of class `u ∈ H²(Γ, A)`: `w a w⁻¹ = σ(w)·a`, and
for a section `s` the factor set `s(σ)s(τ)s(στ)⁻¹ ∈ A` is a 2-cocycle representing `u`.
See more: Milne, Arithmetic duality theorems, §8, 'Weil groups', p. 102, unnumbered, prose.
See more: Jacquet–Langlands, Automorphic forms on GL(2), §12, unnumbered, p. 204.
Catalogue: nt-def-relative-weil-group. -/
def GroupExtension.IsWeilExtension {Γ W : Type} [Group Γ] [Group W] {A : Rep ℤ Γ}
    (E : GroupExtension (Multiplicative A) W Γ) (u : groupCohomology.H2 A) : Prop :=
  (∀ (w : W) (a : A), w * E.inl (.ofAdd a) * w⁻¹ = E.inl (.ofAdd (A.ρ (E.rightHom w) a))) ∧
    ∃ (s : Γ → W) (f : groupCohomology.cocycles₂ A), (∀ σ, E.rightHom (s σ) = σ) ∧
      (∀ σ τ, E.inl (.ofAdd (f (σ, τ))) = s σ * s τ * (s (σ * τ))⁻¹) ∧
        groupCohomology.H2π A f = u

namespace ComplementaryLemmas

variable {A W Γ : Type*} [CommGroup A] [Group W] [Group Γ] [Finite Γ]

/-- `A` has finite index in an extension `W` of a finite group `Γ` by `A`. -/
instance finiteIndex_range_inl (E : GroupExtension A W Γ) : E.inl.range.FiniteIndex :=
  E.range_inl_eq_ker_rightHom ▸ Subgroup.finiteIndex_ker E.rightHom

/-- The *transfer* `W_H → A` of an extension `1 → A → W → Γ → 1` of a finite group `Γ` by an abelian
group `A`, from the elements `W_H` of `W` over a subgroup `H ≤ Γ` to `A ≤ W_H`. -/
def extensionTransfer (E : GroupExtension A W Γ) (H : Subgroup Γ) : H.comap E.rightHom →* A :=
  MonoidHom.transfer (H := E.inl.range.subgroupOf (H.comap E.rightHom))
    ((MonoidHom.ofInjective E.inl_injective).symm.toMonoidHom.comp
      ((H.comap E.rightHom).subtype.subgroupComap E.inl.range))

/-- The transfer is `∏_σ c_σ`, `σ ∈ H`, if `w s(σ) = s(wσ) c_σ` for representatives `s(σ)`. -/
theorem extensionTransfer_eq_finprod (E : GroupExtension A W Γ) (H : Subgroup Γ)
    (w : H.comap E.rightHom) (s : H → W) (hs : ∀ σ, E.rightHom (s σ) = σ) (c : H → A)
    (hc : ∀ σ, w * s σ = s (⟨E.rightHom w, w.2⟩ * σ) * E.inl (c σ)) :
    extensionTransfer E H w = ∏ᶠ σ, c σ := by
  let N := H.comap E.rightHom
  let B := E.inl.range.subgroupOf N
  let π : N →* H := E.rightHom.subgroupComap H
  have hπ : Function.Surjective π := fun σ => by
    obtain ⟨x, hx⟩ := E.rightHom_surjective σ
    exact ⟨⟨x, Subgroup.mem_comap.2 (hx ▸ σ.2)⟩, Subtype.ext hx⟩
  have hker : π.ker = B := by
    ext x
    rw [Subgroup.mem_subgroupOf, E.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
      MonoidHom.mem_ker]
    exact Subtype.ext_iff
  let e : N ⧸ B ≃ H :=
    (Subgroup.quotientEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivOfSurjective π hπ)
  have he : ∀ x : N, e x = π x := fun x => rfl
  let f : N ⧸ B → N := fun q => ⟨s (e q), Subgroup.mem_comap.2 (hs (e q) ▸ (e q).2)⟩
  have hf : ∀ q, (f q : N ⧸ B) = q := fun q => e.injective ((he _).trans (Subtype.ext (hs _)))
  let T : B.LeftTransversal := ⟨Set.range f, Subgroup.isComplement_range_left hf⟩
  have hT : ∀ q, (T.2.leftQuotientEquiv q : N) = f q :=
    fun q => Subgroup.IsComplement.leftQuotientEquiv_apply hf q
  let _ := B.fintypeQuotientOfFiniteIndex
  have key : ∀ q, ((MonoidHom.ofInjective E.inl_injective).symm.toMonoidHom.comp
      (N.subtype.subgroupComap E.inl.range)) ⟨(T.2.leftQuotientEquiv q : N)⁻¹ *
        (w • T).2.leftQuotientEquiv q, QuotientGroup.leftRel_apply.mp <| Quotient.exact'
          ((T.2.leftQuotientEquiv.symm_apply_apply q).trans
            ((w • T).2.leftQuotientEquiv.symm_apply_apply q).symm)⟩ = c ((π w)⁻¹ * e q) := by
    intro q
    have h1 : e (w⁻¹ • q) = (π w)⁻¹ * e q := by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      exact (map_mul π w⁻¹ x).trans (congrArg (· * π x) (map_inv π w))
    have h2 : (w : W) * s (e (w⁻¹ • q)) = s (e q) * E.inl (c (e (w⁻¹ • q))) := by
      rw [hc, h1]
      congr 2
      exact mul_inv_cancel_left (π w) (e q)
    refine ((MonoidHom.ofInjective E.inl_injective).symm_apply_eq).2 (Subtype.ext ?_)
    change ((T.2.leftQuotientEquiv q : N)⁻¹ * ((w • T).2.leftQuotientEquiv q : N) : W) = _
    rw [Subgroup.smul_apply_eq_smul_apply_inv_smul, hT, hT]
    change (s (e q))⁻¹ * ((w : W) * s (e (w⁻¹ • q))) = _
    rw [h2, inv_mul_cancel_left, h1]
    rfl
  rw [extensionTransfer, MonoidHom.transfer_def _ T, Subgroup.leftTransversals.diff]
  refine (Finset.prod_congr rfl fun q _ => key q).trans ?_
  rw [← finprod_eq_prod_of_fintype]
  exact finprod_eq_of_bijective _ ((Group.mulLeft_bijective _).comp e.bijective) fun _ => rfl

/-- On `A` the transfer of a Weil extension is the norm `a ↦ Σ_σ σa`, `σ ∈ H`. -/
theorem extensionTransfer_inl {W Γ : Type} [Group Γ] [Finite Γ] [Group W] {A : Rep ℤ Γ}
    {E : GroupExtension (Multiplicative A) W Γ} {u : groupCohomology.H2 A}
    (hE : E.IsWeilExtension u) (H : Subgroup Γ) (a : A) (ha) :
    extensionTransfer E H ⟨E.inl (.ofAdd a), ha⟩ = .ofAdd (∑ᶠ σ : H, A.ρ σ a) := by
  have := Fintype.ofFinite H
  rw [extensionTransfer_eq_finprod E H _
    (fun σ => Function.surjInv E.rightHom_surjective σ) (fun σ => Function.surjInv_eq _ _)
    (fun σ => .ofAdd (A.ρ (σ⁻¹ : H) a)) fun σ => ?_]
  · rw [finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype, ofAdd_sum]
    exact Fintype.prod_equiv (Equiv.inv H) _ _ fun _ => rfl
  · have h1 : (⟨E.rightHom (E.inl (.ofAdd a)), ha⟩ : H) * σ = σ :=
      (congrArg (· * σ) (Subtype.ext (E.rightHom_inl _))).trans (one_mul σ)
    have h2 := hE.1 (Function.surjInv E.rightHom_surjective (σ : Γ))⁻¹ a
    rw [map_inv, inv_inv, Function.surjInv_eq E.rightHom_surjective] at h2
    rw [h1]
    change _ = _ * E.inl (.ofAdd (A.ρ (σ : Γ)⁻¹ a))
    rw [← h2, mul_assoc, mul_inv_cancel_left]

end ComplementaryLemmas

/-- A *Weil system* over layers `i ∈ ι` (finite Galois `F_i/K`): the relative Weil groups
`W_i = W_{F_i/K}`, Weil extensions of `Γ_i = Gal(F_i/K)` by `A_i = C_{F_i}` of class
`u_i = u_{F_i/K}` in which `A_i` is open, and for `F_i ⊆ F_j` the surjections `W_j → W_i` over
`Γ_j → Γ_i`, functorial. Let `W_{F_i} ≤ W_j` be the subgroup over `Gal(F_j/F_i) = ker(Γ_j → Γ_i)`.
The surjection makes `W_i` the quotient `W_j/W_{F_i}^c`, also as a topological group, and on
`W_{F_i}` it is the transfer to `C_{F_j}`, with values in `C_{F_i}`; so on `C_{F_j}` it is the norm.
The limit is the Weil group, as a topological group. The `Γ_i`, `A_i` and `u_i` are data: for the
Weil group of `K` they are the Galois groups, the groups `C_{F_i}` and the canonical classes of
finite Galois extensions `F_i/K` that exhaust `K^s`.
See more: Milne, Arithmetic duality theorems, §8, 'Weil groups', p. 102, unnumbered, prose.
See more: Milne, Arithmetic duality theorems, §8, unnumbered, case (d), p. 103.
See more: Getz–Hahn, An introduction to automorphic representations, Definition 10.3, pp. 45-46.
Original citation: Arthur, Ellwood, Kottwitz, Harmonic analysis, the trace formula and Shimura varieties.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, p. 660, prose.
Catalogue: nt-con-weil-group. -/
structure WeilSystem (ι : Type) [Preorder ι] where
  /-- The Galois groups `Γ_i`. -/ Γ : ι → Type
  [group : ∀ i, Group (Γ i)]
  /-- The `Γ_i` are finite. -/ [finite : ∀ i, Finite (Γ i)]
  /-- The modules `A_i`. -/ A : ∀ i, Rep ℤ (Γ i)
  /-- The canonical classes `u_i ∈ H²(Γ_i, A_i)`. -/ u : ∀ i, groupCohomology.H2 (A i)
  /-- The relative Weil groups `W_i`. -/ W : ι → Type
  [groupW : ∀ i, Group (W i)]
  /-- The topologies of the `W_i`. -/ [topW : ∀ i, TopologicalSpace (W i)]
  /-- Each `W_i` is a topological group. -/
  [isTopologicalGroupW : ∀ i, IsTopologicalGroup (W i)]
  /-- The extensions `1 → A_i → W_i → Γ_i → 1`. -/
  ext : ∀ i, GroupExtension (Multiplicative (A i)) (W i) (Γ i)
  /-- `W_i` is a Weil extension of class `u_i`. -/
  isWeilExtension : ∀ i, (ext i).IsWeilExtension (u i)
  /-- `A_i = C_{F_i}` is open in `W_i`. -/ isOpen_range_inl : ∀ i, IsOpen (Set.range (ext i).inl)
  /-- The projections `Γ_j → Γ_i`. -/ res : ∀ {i j : ι}, i ≤ j → Γ j →* Γ i
  /-- The inclusions `A_i → A_j`. -/ incl : ∀ {i j : ι}, i ≤ j → A i →+ A j
  /-- `incl` is injective. -/
  injective_incl : ∀ {i j : ι} (h : i ≤ j), Function.Injective (incl h)
  /-- `incl` is functorial. -/ incl_incl : ∀ {i j l : ι} (hij : i ≤ j) (hjl : j ≤ l) (a : A i),
    incl hjl (incl hij a) = incl (hij.trans hjl) a
  /-- `Γ_j` acts on `A_i` through `Γ_i`. -/
  ρ_incl : ∀ {i j : ι} (h : i ≤ j) (σ : Γ j) (a : A i),
    (A j).ρ σ (incl h a) = incl h ((A i).ρ (res h σ) a)
  /-- `A_i` is the part of `A_j` fixed by `Gal(F_j/F_i)`. -/
  exists_incl_eq : ∀ {i j : ι} (h : i ≤ j) (a : A j),
    (∀ σ ∈ (res h).ker, (A j).ρ σ a = a) → ∃ b, incl h b = a
  /-- The transition maps `W_j → W_i`. -/ tr : ∀ {i j : ι}, i ≤ j → W j →* W i
  /-- `tr` is surjective, and `W_i` has the quotient topology. -/
  isQuotientMap_tr : ∀ {i j : ι} (h : i ≤ j), Topology.IsQuotientMap (tr h)
  /-- The kernel of `tr` is `W_{F_i}^c`, so that `W_i = W_j/W_{F_i}^c`. -/
  ker_tr : ∀ {i j : ι} (h : i ≤ j), (tr h).ker = (ext j).rightHom.weilCommutator (res h).ker
  /-- `tr` lies over `res`. -/ rightHom_tr : ∀ {i j : ι} (h : i ≤ j) (w : W j),
    (ext i).rightHom (tr h w) = res h ((ext j).rightHom w)
  /-- On `W_{F_i}` the map `tr` is the transfer to `A_j`, with values in `A_i`. -/
  transfer_tr : ∀ {i j : ι} (h : i ≤ j) (w : (res h).ker.comap (ext j).rightHom) (b : A i),
    tr h w = (ext i).inl (.ofAdd b) →
      ComplementaryLemmas.extensionTransfer (ext j) (res h).ker w = .ofAdd (incl h b)
  /-- `tr` is functorial. -/ tr_refl : ∀ (i : ι) (w : W i), tr le_rfl w = w
  /-- `tr` is functorial. -/ tr_tr : ∀ {i j l : ι} (hij : i ≤ j) (hjl : j ≤ l) (w : W l),
    tr hij (tr hjl w) = tr (hij.trans hjl) w

namespace ComplementaryLemmas

variable {ι : Type} [Preorder ι] (S : WeilSystem ι) (i : ι)

instance : Group (S.Γ i) := S.group i

instance : Finite (S.Γ i) := S.finite i

instance : Group (S.W i) := S.groupW i

instance : TopologicalSpace (S.W i) := S.topW i

instance : IsTopologicalGroup (S.W i) := S.isTopologicalGroupW i

end ComplementaryLemmas

/-- The transition maps are continuous. -/
theorem WeilSystem.continuous_tr {ι : Type} [Preorder ι] (S : WeilSystem ι) {i j : ι} (h : i ≤ j) :
    Continuous (S.tr h) :=
  (S.isQuotientMap_tr h).continuous

/-- The *Weil group* `W_K = lim_i W_i` of a Weil system: the compatible families `(w_i)`, with the
subspace topology of `∏ W_i` (a topological group).
See more: Milne, Arithmetic duality theorems, §8, 'Weil groups', p. 102, unnumbered, prose.
See more: Milne, Arithmetic duality theorems, §8, unnumbered, case (d), p. 103.
Original citation: Arthur, Ellwood, Kottwitz, Harmonic analysis, the trace formula and Shimura varieties.
See more: Clay, Harmonic analysis, the trace formula and Shimura varieties, p. 660, prose.
Catalogue: nt-con-weil-group. -/
def WeilSystem.weilGroup {ι : Type} [Preorder ι] (S : WeilSystem ι) : Subgroup (∀ i, S.W i) where
  carrier := {w | ∀ ⦃i j : ι⦄ (h : i ≤ j), S.tr h (w j) = w i}
  mul_mem' ha hb i j h := by simp only [Pi.mul_apply, map_mul, ha h, hb h]
  one_mem' i j h := map_one _
  inv_mem' ha i j h := by simp only [Pi.inv_apply, map_inv, ha h]

/-- The *corestriction* `Cor(α)(w) = Σ_{x ∈ W/C} s(x)·α(s(x)⁻¹ w s(w⁻¹x))` of a homomorphism
`α : C → M` (`C = C_F ⊆ W = W_{F/K}`, `M = M'`), `s` a choice of coset representatives.
See more: Milne, Arithmetic duality theorems, §8, unnumbered, prose before Lemma 8.5, p. 106.
Catalogue: nt-con-corestriction. -/
def Subgroup.corestriction {W M : Type*} [Group W] [AddCommGroup M] [DistribMulAction W M]
    (C : Subgroup W) [C.FiniteIndex] (s : W ⧸ C → W) (hs : ∀ x, (s x : W ⧸ C) = x)
    (α : C →* Multiplicative M) (w : W) : M :=
  ∑ᶠ x : W ⧸ C, s x • Multiplicative.toAdd (α ⟨(s x)⁻¹ * w * s ((w⁻¹ * s x : W) : W ⧸ C), by
    simpa only [mul_assoc, mul_inv_rev, inv_inv] using
      QuotientGroup.eq.1 (hs ((w⁻¹ * s x : W) : W ⧸ C)).symm⟩)
