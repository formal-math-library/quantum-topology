import Canon.Lemmas.Comodule.ActSemisimple
import Canon.Lemmas.Comodule.Simple
import Canon.Lemmas.SatakeTheory.Braiding.Homogeneous
import Canon.Lemmas.SatakeTheory.FibreGrading
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Exchanges of the factors are the flip

Let `A` be a commutative Hopf algebra, without zero divisors, over an algebraically closed field,
all of whose finite-dimensional comodules are semisimple.  An exchange `c` of the factors of tensor
products is the flip times a bicharacter of a group of central points by which all comodules are
graded.  If every simple comodule has a non-zero vector `v` with `c (v ⊗ v) = v ⊗ v`, the
bicharacter is trivial on the diagonal, and then the identity functor has a monoidal structure
that carries `c` to the flip.

## Main results

* `SatakeTheory.IsExchange.exists_coreMonoidal`: the exchange is equivalent to the flip.
-/

open scoped TensorProduct IsMulCommutative

open CategoryTheory MonoidalCategory FDComod WithConv

universe u

noncomputable section

namespace SatakeTheory.IsExchange

variable {k A : Type u} [Field k] [CommRing A]

section Bialgebra

variable [Bialgebra k A] {c : ∀ M N : FDComod k A, M ⊗ N ⟶ N ⊗ M}

/-- The functional of a non-zero vector of a part is determined by the vector. -/
theorem eq_of_mem_part {χ ψ : A →ₗ[k] k} {M : FDComod k A} {m : M} (hm0 : m ≠ 0)
    (hχ : m ∈ part c χ M) (hψ : m ∈ part c ψ M) : χ = ψ := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : M →ₗ[k] k, ξ m = 1 := Module.Projective.exists_dual_eq_one k hm0
  refine act_injective fun N => LinearMap.ext fun n => ?_
  simpa [hξ] using congrArg (fun t => TensorProduct.rid k N (ξ.lTensor N t))
    ((hχ N n).symm.trans (hψ N n))

variable (hc : IsExchange c)
include hc

/-- A vector lies in a part when its image under an injective map does. -/
theorem mem_part_of_injective {χ : A →ₗ[k] k} {M M' : FDComod k A} (f : M ⟶ M')
    (hf : Function.Injective (Hom.toLinearMap f)) {m : M}
    (hm : Hom.toLinearMap f m ∈ part c χ M') : m ∈ part c χ M := fun N n =>
  Module.Flat.lTensor_preserves_injective_linearMap (M := N) _ hf
    ((hc.lin_map f (𝟙 N) m n).symm.trans (hm N n))

/-- The functional of a part is multiplicative on tensor products. -/
theorem act_tensorObj {χ : A →ₗ[k] k} {M : FDComod k A} (hM : part c χ M ≠ ⊥)
    (N P : FDComod k A) :
    act χ (FDComod.tensorObj N P) = TensorProduct.map (act χ N) (act χ P) := by
  obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).1 hM
  obtain ⟨ξ, hξ⟩ : ∃ ξ : M →ₗ[k] k, ξ m = 1 := Module.Projective.exists_dual_eq_one k hm0
  refine TensorProduct.ext' fun n p => ?_
  have h := hc.assoc_lin_tmul M N P m n p
  rw [hm (N ⊗ P), hm N, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, hm P,
    ← TensorProduct.assoc_tmul] at h
  have h' := congrArg (fun t => TensorProduct.rid k (N ⊗[k] P) (ξ.lTensor (N ⊗[k] P) t))
    ((TensorProduct.assoc k N P M).injective h)
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hξ, one_smul] at h'
  exact h'

/-- The functional of a part is multiplicative. -/
theorem exists_algHom {χ : A →ₗ[k] k} {M : FDComod k A} (hM : part c χ M ≠ ⊥) :
    ∃ p : A →ₐ[k] k, p.toLinearMap = χ := by
  obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).1 hM
  obtain ⟨p, hp⟩ := exists_algHom_of_monoidal (fun N => act χ N) (fun f => act_comm χ f)
    (hc.act_tensorObj hM) (by
      let s : k := act χ (unitObj k A) (1 : k)
      have h1 : s * s = s := by
        have h := LinearMap.congr_fun (act_comm χ (λ_ (𝟙_ (FDComod k A))).hom)
          ((1 : k) ⊗ₜ[k] (1 : k))
        rw [LinearMap.comp_apply] at h
        have h' : act χ (𝟙_ (FDComod k A) ⊗ 𝟙_ (FDComod k A)) ((1 : k) ⊗ₜ[k] (1 : k)) =
          s ⊗ₜ[k] s := LinearMap.congr_fun (hc.act_tensorObj hM _ _) _
        rw [h'] at h
        exact h.trans (congrArg (act χ (unitObj k A))
          ((TensorProduct.lid_tmul (1 : k) (1 : k)).trans (one_smul k (1 : k))))
      have h2 : s ≠ 0 := fun h0 => by
        have h : m ⊗ₜ[k] (1 : k) = 0 := by
          refine (hc.lin_lin M (𝟙_ (FDComod k A)) (m ⊗ₜ[k] (1 : k))).symm.trans ?_
          rw [hm (𝟙_ (FDComod k A)), show act χ (𝟙_ (FDComod k A)) (1 : k) = 0 from h0,
            TensorProduct.zero_tmul, map_zero]
        exact hm0 (by simpa using congrArg (TensorProduct.rid k M) h)
      exact LinearMap.ext_ring (mul_left_cancel₀ h2 (h1.trans (mul_one s).symm)))
  exact ⟨p, act_injective fun N => (hp N).symm⟩

/-- The product of vectors of two parts lies in the part of the product. -/
theorem tmul_mem_part {χ ψ : A →ₗ[k] k} {M N : FDComod k A} {m : M} {n : N}
    (hm : m ∈ part c χ M) (hn : n ∈ part c ψ N) :
    (m ⊗ₜ[k] n : FDComod.tensorObj M N) ∈
      part c (toConv χ * toConv ψ).ofConv (FDComod.tensorObj M N) := by
  intro P p
  have h := hc.assoc_lin_tmul P M N (act χ P (act ψ P p)) m n
  have h1 : lin c P M (act χ P (act ψ P p) ⊗ₜ[k] m) = m ⊗ₜ[k] act ψ P p := by
    rw [← hm P, hc.lin_lin]
  have h2 : lin c P N (act ψ P p ⊗ₜ[k] n) = n ⊗ₜ[k] p := by rw [← hn P, hc.lin_lin]
  rw [h1, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, h2] at h
  have h3 := congrArg (lin c (M ⊗ N) P)
    ((TensorProduct.assoc k M N P).injective (h.trans (TensorProduct.assoc_tmul m n p).symm))
  rw [act_mul]
  exact h3.symm.trans (hc.lin_lin P (M ⊗ N) _)

end Bialgebra

section HopfAlgebra

variable [IsAlgClosed k] [IsDomain A] [HopfAlgebra k A] {c : ∀ M N : FDComod k A, M ⊗ N ⟶ N ⊗ M}

/-- The points of the group that commute with all points. -/
abbrev CentralPoint (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] : Type u :=
  Subgroup.center (WithConv (A →ₐ[k] k))

/-- The functional of a central point. -/
abbrev form (z : CentralPoint k A) : A →ₗ[k] k := z.1.ofConv.toLinearMap

omit [IsAlgClosed k] [IsDomain A] in
/-- Products of central points are products of functionals. -/
theorem form_mul (z w : CentralPoint k A) :
    form (z * w) = (toConv (form z) * toConv (form w)).ofConv :=
  congrArg WithConv.ofConv (AlgHom.toLinearMap_convMul z.1 w.1)

omit [IsAlgClosed k] [IsDomain A] in
/-- Central points are determined by their functionals. -/
theorem form_injective : Function.Injective (form : CentralPoint k A → A →ₗ[k] k) :=
  fun _ _ h => Subtype.ext (WithConv.ofConv_injective (AlgHom.toLinearMap_injective h))

omit [IsAlgClosed k] [IsDomain A] in
/-- A product of central points acts by the composite. -/
theorem act_form_mul (z w : CentralPoint k A) (N : FDComod k A) (n : N) :
    act (form (z * w)) N n = act (form z) N (act (form w) N n) := by
  rw [form_mul, act_mul]
  rfl

variable (hc : IsExchange c)
include hc

/-- The functional of a part is a central point. -/
theorem exists_centralPoint {χ : A →ₗ[k] k} {M : FDComod k A} (hM : part c χ M ≠ ⊥) :
    ∃ z : CentralPoint k A, form z = χ := by
  obtain ⟨p, hp⟩ := hc.exists_algHom hM
  refine ⟨⟨toConv p, Subgroup.mem_center_iff.2 fun q => ?_⟩, hp⟩
  refine WithConv.ofConv_injective (AlgHom.toLinearMap_injective (act_injective fun N => ?_))
  have h := act_comm_act hM q.ofConv.toLinearMap N
  rw [← hp] at h
  have h1 : ∀ x y : WithConv (A →ₐ[k] k), act (x * y).ofConv.toLinearMap N =
      act x.ofConv.toLinearMap N ∘ₗ act y.ofConv.toLinearMap N := fun x y =>
    (congrArg (fun f => act (WithConv.ofConv f) N) (AlgHom.toLinearMap_convMul x y)).trans
      (act_mul _ _ N)
  exact (h1 _ _).trans (h.trans (h1 _ _).symm)

/-- The parts span a semisimple comodule. -/
theorem iSup_part {M : FDComod k A} (hM : IsActSemisimple M) :
    ⨆ z : CentralPoint k A, part c (form z) M = ⊤ := by
  obtain ⟨U, hU, hUact⟩ := hM (⨆ z : CentralPoint k A, part c (form z) M) fun θ w hw => by
    refine Submodule.iSup_induction _ (motive := fun w => act θ M w ∈
      ⨆ z : CentralPoint k A, part c (form z) M) hw (fun z w hw => ?_) (by simp)
      fun x y hx hy => by rw [map_add]; exact add_mem hx hy
    exact Submodule.mem_iSup_of_mem z (act_mem_part hw θ)
  suffices U = ⊥ by rw [← hU.sup_eq_top, this, sup_bot_eq]
  by_contra hU0
  have : Nontrivial (ofStable M U hUact) := Submodule.nontrivial_iff_ne_bot.2 hU0
  obtain ⟨χ, hχ⟩ := hc.exists_part_ne_bot (ofStable M U hUact)
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hχ
  obtain ⟨z, rfl⟩ := hc.exists_centralPoint hχ
  have h1 : Hom.toLinearMap (ofStableι M U hUact) u = 0 := (Submodule.disjoint_def.1 hU.disjoint) _
    (Submodule.mem_iSup_of_mem z (hc.map_mem_part (ofStableι M U hUact) hu)) (u : U).2
  exact hu0 (Subtype.ext h1)

omit [IsAlgClosed k] [IsDomain A] in
/-- The parts are independent. -/
theorem iSupIndep_part (M : FDComod k A) :
    iSupIndep fun z : CentralPoint k A => part c (form z) M := by
  let f : (Σ N : FDComod k A, N × (N →ₗ[k] k)) → Module.End k M :=
    fun i => slide c M i.1 i.2.1 i.2.2
  have h := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f fun i j φ =>
    Module.End.mapsTo_maxGenEigenspace_of_comm
      (hc.commute_slide M j.1 i.1 j.2.1 i.2.1 j.2.2 i.2.2) φ
  have hinj : Function.Injective fun (z : CentralPoint k A)
      (i : Σ N : FDComod k A, N × (N →ₗ[k] k)) => i.2.2 (act (form z) i.1 i.2.1) := by
    refine fun z w hzw => form_injective (act_injective fun N => LinearMap.ext fun n => ?_)
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ζ => ?_)
    rw [map_sub, sub_eq_zero]
    exact congrFun hzw ⟨N, n, ζ⟩
  exact (h.comp hinj).mono fun z m hm => (Submodule.mem_iInf _).2 fun i =>
    Module.End.eigenspace_le_maxGenEigenspace
      (Module.End.mem_eigenspace_iff.2 (lin_tmul_eq_iff.1 (hm i.1 i.2.1) i.2.2))

omit [IsAlgClosed k] [IsDomain A] in
/-- The part of a central point in the unit comodule is zero unless the point is the unit. -/
theorem eq_one_of_mem_part_unit {z : CentralPoint k A} {x : k} (hx0 : x ≠ 0)
    (hx : (x : unitObj k A) ∈ part c (form z) (unitObj k A)) : z = 1 := by
  have h1 : ((1 : k) : unitObj k A) ∈ part c (form z) (unitObj k A) := by
    have := Submodule.smul_mem _ x⁻¹ hx
    rwa [smul_eq_mul, inv_mul_cancel₀ hx0] at this
  have h2 : ((1 : k) : unitObj k A) ∈ part c (form (z * z)) (unitObj k A) := by
    have h := hc.map_mem_part (λ_ (𝟙_ (FDComod k A))).hom (hc.tmul_mem_part h1 h1)
    have h3 : Hom.toLinearMap (λ_ (𝟙_ (FDComod k A))).hom ((1 : k) ⊗ₜ[k] (1 : k)) = (1 : k) :=
      (TensorProduct.lid_tmul (1 : k) (1 : k)).trans (one_smul k (1 : k))
    rw [h3, ← form_mul] at h
    exact h
  exact mul_eq_left.1 (form_injective (eq_of_mem_part one_ne_zero h2 h1))

/-- The unit comodule lies in the part of the unit. -/
theorem mem_part_unit (x : k) : (x : unitObj k A) ∈ part c (form 1) (unitObj k A) := by
  have : Nontrivial (unitObj k A) := inferInstanceAs (Nontrivial k)
  obtain ⟨χ, hχ⟩ := hc.exists_part_ne_bot (unitObj k A)
  obtain ⟨z, rfl⟩ := hc.exists_centralPoint hχ
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hχ
  have h := Submodule.smul_mem _ (x * (y : k)⁻¹) hy
  rw [hc.eq_one_of_mem_part_unit hy0 hy] at h
  rwa [smul_eq_mul, inv_mul_cancel_right₀ (show (y : k) ≠ 0 from hy0)] at h

/-- A vector that is not zero pairs with a vector of some part of the dual. -/
theorem exists_inv_part (hA : ∀ M : FDComod k A, IsActSemisimple M) {z : CentralPoint k A}
    {M : FDComod k A} (hM : part c (form z) M ≠ ⊥) :
    ∃ N : FDComod k A, part c (form z⁻¹) N ≠ ⊥ := by
  obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).1 hM
  obtain ⟨_⟩ := nonempty_hasRightDual M
  let ε : (Mᘁ : FDComod k A) ⊗ M ⟶ 𝟙_ (FDComod k A) := ε_ M Mᘁ
  have h1 : ∃ ξ : (Mᘁ : FDComod k A), Hom.toLinearMap ε (ξ ⊗ₜ[k] m) ≠ (0 : k) := by
    by_contra! h
    have h2 : ∀ t : M ⊗[k] (Mᘁ : FDComod k A), (Hom.toLinearMap ε).lTensor M
        (TensorProduct.assoc k M (Mᘁ : FDComod k A) M (t ⊗ₜ[k] m)) = 0 := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        rw [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]
        exact (congrArg (x ⊗ₜ[k] ·) (h y)).trans (TensorProduct.tmul_zero _ x)
      | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy, add_zero]
    have h3 := LinearMap.congr_fun
      (congrArg Hom.toLinearMap (ExactPairing.evaluation_coevaluation M (Mᘁ : FDComod k A)))
      ((1 : k) ⊗ₜ[k] m)
    have h4 : (TensorProduct.rid k M).symm (TensorProduct.lid k M ((1 : k) ⊗ₜ[k] m)) = 0 :=
      h3.symm.trans (h2 _)
    exact hm0 (by simpa using congrArg (TensorProduct.rid k M) h4)
  obtain ⟨ξ₀, hξ₀⟩ := h1
  obtain ⟨w, ξ, hξ, hξm⟩ : ∃ (w : CentralPoint k A) (ξ : (Mᘁ : FDComod k A)),
      ξ ∈ part c (form w) (Mᘁ : FDComod k A) ∧ Hom.toLinearMap ε (ξ ⊗ₜ[k] m) ≠ (0 : k) := by
    by_contra! h
    refine hξ₀ ?_
    have hmem : ξ₀ ∈ ⨆ w : CentralPoint k A, part c (form w) (Mᘁ : FDComod k A) :=
      (hc.iSup_part (hA _)).symm ▸ Submodule.mem_top
    refine Submodule.iSup_induction _
      (motive := fun ξ => Hom.toLinearMap ε (ξ ⊗ₜ[k] m) = (0 : k)) hmem h ?_ fun x y hx hy => ?_
    · exact (congrArg _ (TensorProduct.zero_tmul _ m)).trans (map_zero _)
    · exact (congrArg _ (TensorProduct.add_tmul x y m)).trans
        ((map_add (Hom.toLinearMap ε) _ _).trans (by rw [hx, hy]; exact add_zero _))
  have h5 := hc.map_mem_part ε (hc.tmul_mem_part hξ hm)
  rw [← form_mul] at h5
  have h6 : w = z⁻¹ := eq_inv_of_mul_eq_one_left (hc.eq_one_of_mem_part_unit hξm h5)
  refine ⟨Mᘁ, (Submodule.ne_bot_iff _).2 ⟨ξ, h6 ▸ hξ, fun h0 => hξm ?_⟩⟩
  rw [h0]
  exact (congrArg _ (TensorProduct.zero_tmul _ m)).trans (map_zero _)

/-- The central points with a non-zero part: the degrees of comodules. -/
def degrees (hA : ∀ M : FDComod k A, IsActSemisimple M) : Subgroup (CentralPoint k A) where
  carrier := {z | ∃ M : FDComod k A, part c (form z) M ≠ ⊥}
  mul_mem' := by
    rintro z w ⟨M, hM⟩ ⟨N, hN⟩
    obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).1 hM
    obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff _).1 hN
    refine ⟨FDComod.tensorObj M N, (Submodule.ne_bot_iff _).2 ⟨m ⊗ₜ[k] n, ?_, fun h => hn0 ?_⟩⟩
    · rw [form_mul]
      exact hc.tmul_mem_part hm hn
    · obtain ⟨ξ, hξ⟩ : ∃ ξ : M →ₗ[k] k, ξ m = 1 := Module.Projective.exists_dual_eq_one k hm0
      simpa [hξ] using congrArg (fun t => TensorProduct.lid k N (ξ.rTensor N t)) h
  one_mem' := ⟨unitObj k A, (Submodule.ne_bot_iff _).2 ⟨(1 : k), hc.mem_part_unit 1, one_ne_zero⟩⟩
  inv_mem' := by
    rintro z ⟨M, hM⟩
    exact hc.exists_inv_part hA hM

/-- Vectors of two parts exchanged twice return. -/
theorem act_tmul_act {χ ψ : A →ₗ[k] k} {M N : FDComod k A} {m : M} {n : N}
    (hm : m ∈ part c χ M) (hn : n ∈ part c ψ N) :
    act ψ M m ⊗ₜ[k] act χ N n = m ⊗ₜ[k] n := by
  rw [← act_mem_part hn χ, ← hm, hc.lin_lin]

variable (hA : ∀ M : FDComod k A, IsActSemisimple M)

/-- A degree acts on the part of a degree by a scalar. -/
theorem exists_scalar (z w : hc.degrees hA) : ∃ b : kˣ, ∀ (N : FDComod k A),
    ∀ n ∈ part c (form w.1) N, act (form z.1) N n = (b : k) • n := by
  obtain ⟨M, hM⟩ := z.2
  obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).1 hM
  obtain ⟨ξ, hξ⟩ : ∃ ξ : M →ₗ[k] k, ξ m = 1 := Module.Projective.exists_dual_eq_one k hm0
  have h : ∀ (N : FDComod k A), ∀ n ∈ part c (form w.1) N,
      ξ (act (form w.1) M m) • act (form z.1) N n = n := fun N n hn => by
    simpa [hξ] using congrArg (fun t => TensorProduct.lid k N (ξ.rTensor N t))
      (hc.act_tmul_act hm hn)
  have h0 : ξ (act (form w.1) M m) ≠ 0 := fun h0 => by
    obtain ⟨N, hN⟩ := w.2
    obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff _).1 hN
    exact hn0 (by rw [← h N n hn, h0, zero_smul])
  refine ⟨(Units.mk0 _ h0)⁻¹, fun N n hn => ?_⟩
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, eq_inv_smul_iff₀ h0, h N n hn]

/-- The scalar by which a degree acts on the part of a degree. -/
def pair (z w : hc.degrees hA) : kˣ := (hc.exists_scalar hA z w).choose

/-- The defining property of the scalar. -/
theorem act_eq_pair_smul (z w : hc.degrees hA) {N : FDComod k A} {n : N}
    (hn : n ∈ part c (form w.1) N) : act (form z.1) N n = (hc.pair hA z w : k) • n :=
  (hc.exists_scalar hA z w).choose_spec N n hn

/-- The scalars multiply in the first degree. -/
theorem pair_mul_left (z z' w : hc.degrees hA) :
    hc.pair hA (z * z') w = hc.pair hA z w * hc.pair hA z' w := by
  obtain ⟨N, hN⟩ := w.2
  obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff _).1 hN
  refine Units.ext (smul_left_injective k hn0 ?_)
  change (hc.pair hA (z * z') w : k) • n = (hc.pair hA z w * hc.pair hA z' w : k) • n
  rw [← hc.act_eq_pair_smul hA _ _ hn, mul_smul, ← hc.act_eq_pair_smul hA z' w hn,
    ← hc.act_eq_pair_smul hA z w (act_mem_part hn _)]
  exact act_form_mul z.1 z'.1 N n

/-- Exchanged degrees have inverse scalars. -/
theorem pair_mul_pair (z w : hc.degrees hA) : hc.pair hA z w * hc.pair hA w z = 1 := by
  obtain ⟨M, hM⟩ := z.2
  obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).1 hM
  obtain ⟨N, hN⟩ := w.2
  obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff _).1 hN
  obtain ⟨ξ, hξ⟩ : ∃ ξ : M →ₗ[k] k, ξ m = 1 := Module.Projective.exists_dual_eq_one k hm0
  have h := hc.act_tmul_act hm hn
  rw [hc.act_eq_pair_smul hA w z hm, hc.act_eq_pair_smul hA z w hn] at h
  refine Units.ext (smul_left_injective k hn0 ?_)
  simpa [hξ, smul_smul, mul_comm] using
    congrArg (fun t => TensorProduct.lid k N (ξ.rTensor N t)) h

/-- The scalars multiply in the second degree. -/
theorem pair_mul_right (z w w' : hc.degrees hA) :
    hc.pair hA z (w * w') = hc.pair hA z w * hc.pair hA z w' := by
  rw [eq_inv_of_mul_eq_one_left (hc.pair_mul_pair hA z (w * w')), hc.pair_mul_left, mul_inv,
    ← eq_inv_of_mul_eq_one_left (hc.pair_mul_pair hA z w),
    ← eq_inv_of_mul_eq_one_left (hc.pair_mul_pair hA z w')]

/-- The scalars are trivial on the diagonal when every simple comodule has a vector that the
exchange with itself fixes. -/
theorem pair_self (hs : ∀ (V : FDComod k A) [Simple V], ∃ v : V, v ≠ 0 ∧
    lin c V V (v ⊗ₜ[k] v) = v ⊗ₜ[k] v) (z : hc.degrees hA) : hc.pair hA z z = 1 := by
  obtain ⟨M, hM⟩ := z.2
  let N := ofStable M (part c (form z.1) M) fun θ m hm => act_mem_part hm θ
  have hN : ∀ n : N, n ∈ part c (form z.1) N := fun n =>
    hc.mem_part_of_injective (ofStableι M _ _) Subtype.val_injective n.2
  have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.2 hM
  obtain ⟨Z, p, _, hp⟩ := exists_simple_quotient N Module.finrank_pos.ne'
  obtain ⟨v, hv0, hv⟩ := hs Z
  obtain ⟨n, rfl⟩ := hp v
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Z →ₗ[k] k, ξ (Hom.toLinearMap p n) = 1 :=
    Module.Projective.exists_dual_eq_one k hv0
  have h := hc.map_mem_part p (hN n)
  rw [h Z, hc.act_eq_pair_smul hA z z h] at hv
  refine Units.ext (smul_left_injective k hv0 ?_)
  simpa [hξ] using congrArg (fun t => TensorProduct.rid k Z (ξ.lTensor Z t)) hv

/-- The grading of comodules by their degrees. -/
def grading : (forgetModule (k := k) (A := A)).Grading (Additive (hc.degrees hA)) where
  part M a := part c (form a.toMul.1) M
  independent M := (iSupIndep_part hc M).comp (Subtype.val_injective.comp Additive.toMul.injective)
  iSup_eq_top M := by
    refine top_le_iff.1 ((hc.iSup_part (hA M)).symm.le.trans (iSup_le fun z => ?_))
    by_cases h : part c (form z) M = ⊥
    · exact h.le.trans bot_le
    · exact le_iSup (fun a : Additive (hc.degrees hA) => part c (form a.toMul.1) M)
        (Additive.ofMul ⟨z, M, h⟩)
  map_mem f _ _ hx := hc.map_mem_part f hx

/-- Degrees add in tensor products. -/
theorem isMonoidal_grading : (hc.grading hA).IsMonoidal where
  ε_mem := hc.mem_part_unit 1
  μ_mem {M N i j x y} hx hy := by
    have h := hc.tmul_mem_part hx hy
    rw [← form_mul] at h
    exact h

include hA in
/-- **An exchange of the factors is equivalent to the flip** when every simple comodule has a
vector that its exchange with itself fixes. -/
theorem exists_coreMonoidal (hs : ∀ (V : FDComod k A) [Simple V], ∃ v : V, v ≠ 0 ∧
    lin c V V (v ⊗ₜ[k] v) = v ⊗ₜ[k] v) :
    ∃ F : (𝟭 (FDComod k A)).CoreMonoidal, ∀ M N : FDComod k A,
      FDComod.flip M N ≫ (F.μIso N M).hom = (F.μIso M N).hom ≫ c M N := by
  classical
  obtain ⟨φ, hφ, -⟩ :=
    FibreGrading.existsUnique_weightSpace_eq_part (X := Additive (hc.degrees hA))
      (hc.isMonoidal_grading hA)
  have hφ' : ∀ {M : FDComod k A} {a : Additive (hc.degrees hA)} {m : M},
      m ∈ weightSpace φ M a → m ∈ part c (form a.toMul.1) M := fun {M a m} hm => by
    rw [hφ] at hm
    exact hm
  have hcent : ∀ a, ∀ θ : WithConv (A →ₗ[k] k), Commute (toConv (weightFunctional φ a)) θ := by
    intro a θ
    refine WithConv.ofConv_injective (act_injective fun M => ?_)
    rw [act_mul, act_mul]
    refine FibreGrading.hom_ext_of_iSup_eq_top (iSup_weightSpace φ M) fun b m hm => ?_
    have h : act θ.ofConv M m ∈ weightSpace φ M b := by
      rw [hφ]
      exact act_mem_part (hφ' hm) _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ofConv_toConv, act_weightFunctional_eq φ M h,
      act_weightFunctional_eq φ M hm]
    split_ifs <;> simp
  obtain ⟨F, hF⟩ := exists_coreMonoidal_comm_twist φ hcent
    (fun a b => hc.pair hA a.toMul b.toMul) (fun a b d => hc.pair_mul_left hA _ _ _)
    (fun a b d => hc.pair_mul_right hA _ _ _) fun a => hc.pair_self hA hs _
  refine ⟨F, fun M N => hom_ext ((hF M N).trans ?_)⟩
  refine LinearMap.ext fun t => LinearMap.congr_fun (f := (TensorProduct.comm k M N).toLinearMap ∘ₗ
    Hom.toLinearMap (twistHom φ hcent _ M N)) (g := lin c M N)
    (ext_weightSpace φ fun a b m hm n hn => ?_) (Hom.toLinearMap (F.μIso M N).hom t)
  rw [LinearMap.comp_apply, twistHom_tmul φ hcent _ hm hn, map_smul, hφ' hm,
    hc.act_eq_pair_smul hA _ _ (hφ' hn), ← TensorProduct.smul_tmul']
  rfl

end HopfAlgebra

end SatakeTheory.IsExchange

end
