import Canon.Lemmas.RootDatum.RepresentativeAlgebra.Faithful
import Canon.Lemmas.RootDatum.RepresentativeAlgebra.Torus

/-!
# Point derivations that centralise the operators

The functions `f_l` taking the highest coefficient of the irreducible representation of highest
weight `l` multiply as the weights add. A point derivation commuting with the operators acts on
that representation by its value at `f_l`, so it is a tangent vector of the torus.

## Main definitions and results

* `RootPairing.Base.FunctionRing.topFunction`: the functions `f_l`.
* `RootPairing.Base.FunctionRing.topFunction_add`: their products.
* `RootPairing.Base.FunctionRing.exists_torusLie_eq`: centralising derivations are toral.
-/

noncomputable section

open Function HopfAlgebra Finsupp
open scoped TensorProduct

attribute [local instance] UniversalEnvelopingAlgebra.hopfAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace RootPairing.Base.FunctionRing

universe u

variable {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {k : Type u} [Field k] [CharZero k] {b : P.Base} [Fintype ι] [P.IsReduced]

variable (k) in
/-- The highest vector of an irreducible module. -/
def topVector {l : X} (hl : l ∈ dominant b) : (simpleModule k b hl).V :=
  ⟨single [] 1, Submodule.subset_span ⟨[], rfl⟩⟩

variable (k) in
/-- The coordinate of the highest vector. -/
def topCoord {l : X} (hl : l ∈ dominant b) : Module.Dual k (simpleModule k b hl).V :=
  Finsupp.lapply ([] : List b.support) ∘ₗ (b.highestSubmodule k l).subtype

variable (k) in
/-- The highest coefficient of an irreducible module. -/
def topFunction {l : X} (hl : l ∈ dominant b) : b.FunctionRing k :=
  coefficient (isWeighted_simpleModule hl) (topVector k hl) (topCoord k hl)

/-- The highest vector is of the highest weight. -/
theorem topVector_mem {l : X} (hl : l ∈ dominant b) :
    topVector k hl ∈ weightVectors (simpleModule k b hl) l :=
  haveI := b.finiteDimensional_highestSubmodule k hl
  WeightRep.wt_le_weightVectors _ l (b.isSingular_highestSubmodule (k := k) l).mem

/-- The highest coefficient at the unit is one. -/
theorem counit_topFunction {l : X} (hl : l ∈ dominant b) :
    Coalgebra.counit (R := k) (topFunction k hl) = 1 := by
  rw [counit_apply, topFunction, toForm_coefficient, map_one, Module.End.one_apply]
  simp [topCoord, topVector]

/-- The highest coefficient on the torus is the character. -/
theorem torus_topFunction {l : X} (hl : l ∈ dominant b) :
    torus k b (topFunction k hl) = AddMonoidAlgebra.single l 1 := by
  rw [topFunction, torus_coefficient _ (topVector_mem hl)]
  simp [topCoord, topVector]

/-- The highest coefficient occurs in every module with a vector and a form like the top ones. -/
theorem topFunction_eq_coefficient {N : Hopf.FDRep k (b.genAlgebra k)} (hN : b.IsWeighted N)
    {l : X} (hl : l ∈ dominant b) {v : N.V} {c : N.V →ₗ[k] k}
    (he : ∀ i, N.ρ (b.genE k i) v = 0)
    (hy : ∀ y z, c (N.ρ (b.genY k y) z) = ((P.toLinearMap l y : ℤ) : k) * c z)
    (hf : ∀ i z, c (N.ρ (b.genF k i) z) = 0) (hcv : c v = 1) :
    topFunction k hl = coefficient hN v c := by
  have := b.finiteDimensional_highestSubmodule k hl
  set ρ := hN.toWeightRep
  have hc : ∀ μ, μ ≠ l → ∀ z ∈ ρ.wt μ, c z = 0 := fun μ hμ z hz => by
    obtain ⟨y, hy'⟩ : ∃ y, P.toLinearMap μ y ≠ P.toLinearMap l y := by
      by_contra! h
      exact hμ (P.toPerfPair.injective (LinearMap.ext h))
    have h := hy y z
    rw [mem_weightVectors.1 hz y, map_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul,
      mul_eq_zero, sub_eq_zero] at h
    exact h.resolve_left fun h => hy' (Int.cast_injective (α := k) h)
  obtain ⟨hr, hv⟩ := WeightRep.range_toCoinduced (ρ := ρ) hc hf (v := v) he hcv
  have hhom := ρ.isHom_toCoinduced hc hf
  let g : N.V →ₗ[k] (simpleModule k b hl).V :=
    (ρ.toCoinduced c).codRestrict (b.highestSubmodule k l) fun z =>
      hr ▸ LinearMap.mem_range_self _ z
  have hg : ρ.IsHom (WeightRep.restrict (isStable_highestSubmodule k b l)) g :=
    ⟨fun μ y hy => hhom.wt_mem μ y hy, fun i y => Subtype.ext (hhom.map_e i y),
      fun i y => Subtype.ext (hhom.map_f i y)⟩
  have hgv : g v = topVector k hl := Subtype.ext hv
  have hgc : topCoord k hl ∘ₗ g = c := LinearMap.ext fun z => by
    show ρ.toCoinduced c z [] = c z
    rw [WeightRep.toCoinduced_apply]
    rfl
  rw [topFunction, ← hgv, coefficient_map hN (isWeighted_simpleModule hl) (g := g)
    (fun u w => hN.comm_of_isHom (isWeighted_simpleModule hl) (g := g)
      (WeightRep.IsHom.comp ρ (WeightRep.isHom_toModule _) hg) u w), hgc]

omit [CharZero k] [Fintype ι] [P.IsReduced] in
/-- The coefficient of a tensor at a tensor of forms is the product of the coefficients. -/
theorem coefficient_tmul {M N : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M)
    (hN : b.IsWeighted N) (x : M.V) (y : N.V) (α : M.V →ₗ[k] k) (β : N.V →ₗ[k] k) :
    coefficient (hM.tensor hN) (x ⊗ₜ[k] y) (LinearMap.mul' k k ∘ₗ TensorProduct.map α β) =
      coefficient hM x α * coefficient hN y β := by
  rw [show LinearMap.mul' k k ∘ₗ TensorProduct.map α β =
    TensorProduct.dualDistrib k M.V N.V (α ⊗ₜ[k] β) from TensorProduct.ext' fun p q => rfl]
  exact Subtype.ext (Hopf.FDRep.toConv_coeff_mul_toConv_coeff _ _ x α y β).symm

/-- The highest coefficient in a tensor product. -/
theorem topFunction_eq_mul {M N : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M)
    (hN : b.IsWeighted N) {l m : X} (h : l + m ∈ dominant b) {v : M.V} {w : N.V}
    {c : M.V →ₗ[k] k} {d : N.V →ₗ[k] k}
    (hve : ∀ i, M.ρ (b.genE k i) v = 0) (hwe : ∀ i, N.ρ (b.genE k i) w = 0)
    (hcy : ∀ y z, c (M.ρ (b.genY k y) z) = ((P.toLinearMap l y : ℤ) : k) * c z)
    (hdy : ∀ y z, d (N.ρ (b.genY k y) z) = ((P.toLinearMap m y : ℤ) : k) * d z)
    (hcf : ∀ i z, c (M.ρ (b.genF k i) z) = 0) (hdf : ∀ i z, d (N.ρ (b.genF k i) z) = 0)
    (hcv : c v = 1) (hdw : d w = 1) :
    topFunction k h = coefficient hM v c * coefficient hN w d := by
  rw [← coefficient_tmul hM hN]
  refine topFunction_eq_coefficient (hM.tensor hN) h (fun i => ?_) (fun y z => ?_)
    (fun i z => ?_) ?_
  · rw [genE, tensor_ρ_ι, ← genE, hve, hwe, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      add_zero]
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      rw [genY, tensor_ρ_ι, ← genY, map_add]
      show c _ * d q + c p * d _ = _
      rw [hcy, hdy]
      simp only [map_add, LinearMap.add_apply, Int.cast_add]
      show _ = _ * (c p * d q)
      ring
    | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      rw [genF, tensor_ρ_ι, ← genF, map_add]
      show c _ * d q + c p * d _ = 0
      rw [hcf, hdf, zero_mul, mul_zero, add_zero]
    | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  · show c v * d w = 1
    rw [hcv, hdw, one_mul]

/-- The highest coefficients multiply as the weights add. -/
theorem topFunction_add {l m : X} (hl : l ∈ dominant b) (hm : m ∈ dominant b) :
    topFunction k ((dominant b).add_mem hl hm) = topFunction k hl * topFunction k hm := by
  obtain ⟨v, c, hve, hcy, hcf, hcv, -⟩ := exists_topForm_simpleModule k hl
  obtain ⟨w, d, hwe, hdy, hdf, hdw, -⟩ := exists_topForm_simpleModule k hm
  rw [topFunction_eq_mul (isWeighted_simpleModule hl) (isWeighted_simpleModule hm) _ hve hwe hcy
      hdy hcf hdf hcv hdw, ← topFunction_eq_coefficient _ hl hve hcy hcf hcv,
    ← topFunction_eq_coefficient _ hm hwe hdy hdf hdw]

/-- A point derivation commuting with the operators acts on an irreducible representation by its
value at the highest coefficient. -/
theorem lieAction_simpleModule {η : PointDerivation k (b.FunctionRing k)}
    (hη : ∀ s, ⁅η, lieMap k b (FreeLieAlgebra.of k s)⁆ = 0) {l : X} (hl : l ∈ dominant b)
    (x : (simpleModule k b hl).V) :
    (toComod (isWeighted_simpleModule (k := k) hl)).lieAction η x =
      PointDerivation.toForm k _ η (topFunction k hl) • x := by
  have := b.finiteDimensional_highestSubmodule k hl
  set hM := isWeighted_simpleModule (k := k) hl
  set M := toComod hM
  set op : Module.End k (simpleModule k b hl).V := M.lieAction η
  set ρ := WeightRep.restrict (isStable_highestSubmodule k b l)
  have hcomm : ∀ s z, op ((simpleModule k b hl).ρ
      (UniversalEnvelopingAlgebra.ι k (FreeLieAlgebra.of k s)) z) =
      (simpleModule k b hl).ρ (UniversalEnvelopingAlgebra.ι k (FreeLieAlgebra.of k s)) (op z) :=
    fun s z => by
      have h := LinearMap.congr_fun (congrArg M.lieAction (hη s)) z
      rw [LieHom.map_lie, map_zero, Ring.lie_def, lieAction_toComod hM] at h
      exact sub_eq_zero.1 h
  have hev : op (topVector k hl) = PointDerivation.toForm k _ η (topFunction k hl) •
      topVector k hl := by
    have hsing : ∀ i, (b.coinduced k l).e i (op (topVector k hl) : b.highestSubmodule k l).1 = 0 :=
      fun i => by
        have h := hcomm (Sum.inl i) (topVector k hl)
        rw [ρ.toModule_ρ_ι] at h
        have h0 : ρ.e i (topVector k hl) = 0 :=
          (b.isSingular_highestSubmodule (k := k) l).e_eq_zero i
        exact congrArg Subtype.val (h.symm.trans ((congrArg op h0).trans (map_zero op)))
    refine Subtype.ext ((b.eq_smul_of_singular k l hsing).trans ?_)
    congr 1
    exact (FDComod.apply_act M (topCoord k hl) _ (topVector k hl)).trans
      (congrArg _ (coeffMap_toComod hM _ _))
  let S : Submodule k (simpleModule k b hl).V :=
    LinearMap.eqLocus op (PointDerivation.toForm k _ η (topFunction k hl) • LinearMap.id)
  suffices b.highestSubmodule k l ≤ S.map (b.highestSubmodule k l).subtype by
    obtain ⟨z, hz, hzx⟩ := this x.2
    exact Subtype.ext hzx ▸ hz
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, rfl⟩
  induction w with
  | nil => exact ⟨topVector k hl, hev, rfl⟩
  | cons i w ih =>
    obtain ⟨z, hz, hzw⟩ := ih
    refine ⟨ρ.f i z, ?_, congrArg ((b.coinduced k l).f i) hzw⟩
    show op (ρ.f i z) = PointDerivation.toForm k _ η (topFunction k hl) • ρ.f i z
    have h := hcomm (Sum.inr (Sum.inl i)) z
    rw [ρ.toModule_ρ_ι] at h
    refine h.trans ?_
    rw [show op z = PointDerivation.toForm k _ η (topFunction k hl) • z from hz]
    exact map_smul (ρ.f i) _ _

/-- A point derivation that kills the coefficients of the irreducible representations is zero. -/
theorem eq_zero_of_simpleModule {η : PointDerivation k (b.FunctionRing k)}
    (h : ∀ l (hl : l ∈ dominant b) x,
      (toComod (isWeighted_simpleModule (k := k) hl)).lieAction η x = 0) : η = 0 := by
  refine PointDerivation.ext fun f => ?_
  rw [map_zero, LinearMap.zero_apply]
  refine mem_of_simpleModule (S := LinearMap.ker (PointDerivation.toForm k _ η))
    (fun l hl x φ => ?_) f
  rw [LinearMap.mem_ker, ← coeffMap_toComod (isWeighted_simpleModule hl) φ x, ← FDComod.apply_act,
    ← FDComod.lieAction_apply]
  exact (congrArg φ (h l hl x)).trans (map_zero φ)

omit [CharZero k] in
/-- An additive function on the dominant weights extends to the lattice. -/
theorem exists_extend_dominant (d : dominant b →+ k) :
    ∃ L : X →+ k, ∀ l : dominant b, L l = d l := by
  have hρ : b.twoRho ∈ dominant b := fun i hi => by rw [b.coroot'_twoRho hi]; norm_num
  have hex : ∀ x : X, ∃ N : ℕ, x + N • b.twoRho ∈ dominant b := fun x => by
    refine ⟨Finset.univ.sum fun i : ι => (P.coroot' i x).natAbs, fun i hi => ?_⟩
    have h := Finset.single_le_sum (f := fun i : ι => (P.coroot' i x).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [map_add, map_nsmul, b.coroot'_twoRho hi, nsmul_eq_mul]
    omega
  choose N hN using hex
  have key : ∀ x (n : ℕ) (hn : x + n • b.twoRho ∈ dominant b),
      d ⟨_, hn⟩ - n • d ⟨_, hρ⟩ = d ⟨_, hN x⟩ - N x • d ⟨_, hρ⟩ := fun x n hn => by
    rw [sub_eq_sub_iff_add_eq_add, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add]
    congr 1
    refine Subtype.ext ?_
    show x + n • b.twoRho + N x • b.twoRho = x + N x • b.twoRho + n • b.twoRho
    abel
  refine ⟨AddMonoidHom.mk' (fun x => d ⟨_, hN x⟩ - N x • d ⟨_, hρ⟩) fun x y => ?_, fun l => ?_⟩
  · have h : x + y + (N x + N y) • b.twoRho ∈ dominant b := by
      rw [add_nsmul, add_add_add_comm]
      exact add_mem (hN x) (hN y)
    rw [← key (x + y) (N x + N y) h, show (⟨_, h⟩ : dominant b) = ⟨_, hN x⟩ + ⟨_, hN y⟩ from
      Subtype.ext (show x + y + (N x + N y) • b.twoRho =
        x + N x • b.twoRho + (y + N y • b.twoRho) by rw [add_nsmul, add_add_add_comm]), map_add,
      add_nsmul]
    abel
  · have h : (l : X) + 0 • b.twoRho ∈ dominant b := by rw [zero_nsmul, add_zero]; exact l.2
    show d ⟨_, hN l⟩ - N l • d ⟨_, hρ⟩ = d l
    rw [← key l 0 h, show (⟨_, h⟩ : dominant b) = l from
      Subtype.ext (show (l : X) + 0 • b.twoRho = l by rw [zero_nsmul, add_zero]), zero_nsmul,
      sub_zero]

omit [Fintype ι] [P.IsReduced] in
/-- A derivation that acts on two modules by scalars acts on their tensor product by the sum. -/
theorem toForm_coefficient_tensor {η : PointDerivation k (b.FunctionRing k)}
    {M N : Hopf.FDRep k (b.genAlgebra k)} {hM : b.IsWeighted M} {hN : b.IsWeighted N} {p q : k}
    (hp : ∀ x φ, PointDerivation.toForm k _ η (coefficient hM x φ) = p * φ x)
    (hq : ∀ x φ, PointDerivation.toForm k _ η (coefficient hN x φ) = q * φ x)
    (z : M.V ⊗[k] N.V) (ψ : Module.Dual k (M.V ⊗[k] N.V)) :
    PointDerivation.toForm k _ η (coefficient (hM.tensor hN) z ψ) = (p + q) * ψ z := by
  obtain ⟨t, rfl⟩ := (TensorProduct.dualDistribEquiv k M.V N.V).surjective ψ
  induction z using TensorProduct.induction_on with
  | zero =>
    show PointDerivation.toForm k _ η (coefficientMap (hM.tensor hN) _ 0) = _
    simp
  | add x y hx hy =>
    show PointDerivation.toForm k _ η (coefficientMap (hM.tensor hN) _ (x + y)) = _
    rw [map_add, map_add, map_add, mul_add, ← hx, ← hy]
    rfl
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [show coefficient (hM.tensor hN) (x ⊗ₜ[k] y) (TensorProduct.dualDistribEquiv k _ _ 0) = 0
        from ext fun u => by simp [toForm_coefficient]]
      simp
    | add s t hs ht =>
      rw [show coefficient (hM.tensor hN) (x ⊗ₜ[k] y)
          (TensorProduct.dualDistribEquiv k _ _ (s + t)) =
        coefficient (hM.tensor hN) (x ⊗ₜ[k] y) (TensorProduct.dualDistribEquiv k _ _ s) +
          coefficient (hM.tensor hN) (x ⊗ₜ[k] y) (TensorProduct.dualDistribEquiv k _ _ t) from
        ext fun u => by simp only [toForm_coefficient, map_add, LinearMap.add_apply],
        map_add, hs, ht, map_add, LinearMap.add_apply, mul_add]
    | tmul α β =>
      have key : coefficient (hM.tensor hN) (x ⊗ₜ[k] y)
          (TensorProduct.dualDistribEquiv k _ _ (α ⊗ₜ[k] β)) =
          coefficient hM x α * coefficient hN y β :=
        Subtype.ext (Hopf.FDRep.toConv_coeff_mul_toConv_coeff _ _ x α y β).symm
      rw [key, PointDerivation.toForm_mul, hp, hq, counit_apply, counit_apply, toForm_coefficient,
        toForm_coefficient, map_one, map_one, Module.End.one_apply, Module.End.one_apply]
      show α x * (q * β y) + p * α x * β y = (p + q) * (α x * β y)
      ring

variable (P) in
/-- The weight of a generator. -/
def genWeight : b.support ⊕ b.support ⊕ Y → X :=
  Sum.elim (fun i => P.root i) (Sum.elim (fun i => -P.root i) fun _ => 0)

omit [Fintype ι] [P.IsReduced] in
/-- A generator shifts the weights of a weighted module by its weight. -/
theorem ρ_mem_weightVectors {M : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M)
    (s : b.support ⊕ b.support ⊕ Y) {μ : X} {v : M.V} (hv : v ∈ weightVectors M μ) :
    M.ρ (UniversalEnvelopingAlgebra.ι k (FreeLieAlgebra.of k s)) v ∈
      weightVectors M (μ + genWeight P s) := by
  rcases s with i | i | y
  · exact hM.toWeightRep.e_mem i μ v hv
  · show _ ∈ weightVectors M (μ + -P.root i)
    rw [← sub_eq_add_neg]
    exact hM.toWeightRep.f_mem i μ v hv
  · show _ ∈ weightVectors M (μ + 0)
    rw [add_zero]
    show M.ρ (b.genY k y) v ∈ _
    rw [mem_weightVectors.1 hv y]
    exact Submodule.smul_mem _ _ hv

/-- From a highest vector of weight `l` with `⟨l, αᵢ^∨⟩ = 2`, the highest coefficient of weight
`2 l - αᵢ` occurs in the tensor square. -/
theorem toForm_topFunction_sub_root {η : PointDerivation k (b.FunctionRing k)}
    {M : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M) (i : b.support) {l : X}
    (hdom : l + l - P.root i ∈ dominant b) {a : k}
    (hscal : ∀ x φ, PointDerivation.toForm k _ η (coefficient hM x φ) = a * φ x)
    {v : M.V} {c : M.V →ₗ[k] k} (hve : ∀ j, M.ρ (b.genE k j) v = 0)
    (hcy : ∀ y z, c (M.ρ (b.genY k y) z) = ((P.toLinearMap l y : ℤ) : k) * c z)
    (hcf : ∀ j z, c (M.ρ (b.genF k j) z) = 0) (hcv : c v = 1) (hvl : v ∈ weightVectors M l)
    (hl : P.coroot' i l = 2) :
    PointDerivation.toForm k _ η (topFunction k hdom) = a + a := by
  classical
  set e := M.ρ (b.genE k i) with he
  set f := M.ρ (b.genF k i) with hf
  have hY : ((P.toLinearMap l (P.coroot i) : ℤ) : k) = 2 := by
    rw [show P.toLinearMap l (P.coroot i) = P.coroot' i l from rfl, hl, Int.cast_ofNat]
  have hcef : ∀ (j : b.support) p, c (e (M.ρ (b.genF k j) p)) =
      if i = j then 2 * c p else 0 := fun j p => by
    rw [he, hM.comm_e_f i j p, map_add, hcf, zero_add]
    split_ifs with h
    · rw [hcy, hY]
    · rw [map_zero]
  have hefv : c (e (f v)) = 2 := by rw [hf, hcef, if_pos rfl, hcv, mul_one]
  have hev : e v = 0 := hve i
  have hcfv : c (f v) = 0 := hcf i v
  set C := LinearMap.mul' k k ∘ₗ TensorProduct.map (c ∘ₗ e) c -
    LinearMap.mul' k k ∘ₗ TensorProduct.map c (c ∘ₗ e) with hC
  set z₀ := (4 : k)⁻¹ • (f v ⊗ₜ[k] v - v ⊗ₜ[k] f v) with hz₀
  have hone : C z₀ = 1 := by
    simp only [hC, hz₀, map_smul, map_sub, LinearMap.sub_apply, LinearMap.comp_apply,
      TensorProduct.map_tmul, LinearMap.mul'_apply, hcfv, hefv, hev, hcv, map_zero, smul_eq_mul]
    norm_num
  rw [topFunction_eq_coefficient (hM.tensor hM) hdom (v := z₀) (c := C) (fun j => ?_)
    (fun y z => ?_) (fun j z => ?_) hone, toForm_coefficient_tensor hscal hscal, hone, mul_one]
  · rw [hz₀, map_smul, map_sub, genE, tensor_ρ_ι, tensor_ρ_ι, ← genE, hve j]
    have h := hM.comm_e_f j i v
    rw [hve j, map_zero, zero_add] at h
    rw [hf, h]
    split_ifs with hji
    · subst hji
      rw [mem_weightVectors.1 hvl, hY, TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero,
        zero_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul', sub_self, smul_zero]
    · simp
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq, mul_add]
    | tmul p q =>
      have hey : ∀ r, c (e (M.ρ (b.genY k y) r)) =
          ((P.toLinearMap (l - P.root i) y : ℤ) : k) * c (e r) := fun r => by
        have h := congrArg c (hM.comm_y_e y i r)
        rw [map_add, map_smul, hcy, smul_eq_mul, ← he] at h
        rw [map_sub, LinearMap.sub_apply, Int.cast_sub, sub_mul, h, add_sub_cancel_right]
      rw [genY, tensor_ρ_ι, ← genY, map_add]
      show (c (e _) * c q - c _ * c (e q)) + (c (e p) * c _ - c p * c (e _)) = _
      rw [hey, hey, hcy, hcy]
      simp only [map_sub, map_add, LinearMap.add_apply, LinearMap.sub_apply, Int.cast_sub,
        Int.cast_add]
      show _ = _ * (c (e p) * c q - c p * c (e q))
      ring
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq, add_zero]
    | tmul p q =>
      rw [genF, tensor_ρ_ι, ← genF, map_add]
      show (c (e _) * c q - c _ * c (e q)) + (c (e p) * c _ - c p * c (e _)) = 0
      rw [hcef, hcef, hcf, hcf]
      split_ifs <;> ring

variable [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The torus acts on the derivation of a generator through its weight. -/
theorem lie_torusLie_lieMap (l : X →+ k) (s : b.support ⊕ b.support ⊕ Y) :
    ⁅torusLie (torus k b) l, lieMap k b (FreeLieAlgebra.of k s)⁆ =
      l (genWeight P s) • lieMap k b (FreeLieAlgebra.of k s) := by
  obtain ⟨M, hM, hinj⟩ := exists_faithful (k := k) (b := b)
  obtain ⟨A, hA⟩ : ∃ A : Module.End k M.V,
      A = M.ρ (UniversalEnvelopingAlgebra.ι k (FreeLieAlgebra.of k s)) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Module.End k M.V,
      T = (toComod hM).lieAction (torusLie (torus k b) l) := ⟨_, rfl⟩
  have h1 : ∀ ν, ∀ w ∈ weightVectors M ν, T w = l ν • w := fun ν w hw => by
    rw [hT]
    have hz := mem_weightSpace_toComod hM hw
    exact @FDComod.lieAction_torusLie_of_mem k _ (b.FunctionRing k) _ _ X _ (torus k b)
      (toComod hM) ν w hz l
  have key : T * A - A * T = l (genWeight P s) • A := by
    refine hM.toWeightRep.hom_ext fun μ v hv => ?_
    have hAv : A v ∈ weightVectors M (μ + genWeight P s) :=
      hA ▸ ρ_mem_weightVectors hM s hv
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply,
      h1 _ _ hAv, h1 μ v hv, map_smul, ← sub_smul, map_add, add_sub_cancel_left]
  refine hinj ?_
  rw [map_smul, LieHom.map_lie, lieAction_toComod hM, ← hA, ← hT]
  exact key

/-- **A point derivation commuting with the operators is tangent to the torus.** -/
theorem exists_torusLie_eq {η : PointDerivation k (b.FunctionRing k)}
    (hη : ∀ s, ⁅η, lieMap k b (FreeLieAlgebra.of k s)⁆ = 0) :
    ∃ L : X →+ k, η = torusLie (torus k b) L := by
  let d : dominant b →+ k := AddMonoidHom.mk'
    (fun l => PointDerivation.toForm k _ η (topFunction k l.2)) fun l m => by
      show PointDerivation.toForm k _ η (topFunction k ((dominant b).add_mem l.2 m.2)) = _
      rw [topFunction_add, PointDerivation.toForm_mul, counit_topFunction, counit_topFunction,
        one_mul, mul_one, add_comm]
  obtain ⟨L, hL⟩ := exists_extend_dominant d
  have hρ : b.twoRho ∈ dominant b := fun i hi => by rw [b.coroot'_twoRho hi]; norm_num
  have hroot : ∀ i : b.support, L (P.root i) = 0 := fun i => by
    obtain ⟨v, c, hve, hcy, hcf, hcv, hvl⟩ := exists_topForm_simpleModule k hρ
    have hscal : ∀ (x : (simpleModule k b hρ).V) φ, PointDerivation.toForm k _ η
        (coefficient (isWeighted_simpleModule hρ) x φ) = d ⟨_, hρ⟩ * φ x := fun x φ => by
      rw [← coeffMap_toComod, ← FDComod.apply_act, ← FDComod.lieAction_apply]
      exact (congrArg φ (lieAction_simpleModule hη hρ x)).trans
        (map_smul φ (d ⟨_, hρ⟩) x)
    have hdom : b.twoRho + b.twoRho - P.root i ∈ dominant b := fun j hj => by
      rw [map_sub, map_add, b.coroot'_twoRho hj]
      have : P.coroot' j (P.root i) ≤ 2 := by
        rcases eq_or_ne (j : ι) i with rfl | hne
        · simp
        · have := b.pairingIn_le_zero_of_ne hne.symm i.2 hj
          rw [P.root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ]
          simp only [algebraMap_int_eq, eq_intCast, Int.cast_id]
          omega
      omega
    have h := toForm_topFunction_sub_root (isWeighted_simpleModule hρ) i hdom hscal hve hcy hcf
      hcv hvl (b.coroot'_twoRho i.2)
    rw [show PointDerivation.toForm k _ η (topFunction k hdom) = L (⟨_, hdom⟩ : dominant b) from
      (hL ⟨_, hdom⟩).symm, ← hL ⟨_, hρ⟩, map_sub, map_add] at h
    exact sub_eq_self.1 h
  have hzero : ∀ s, ⁅η - torusLie (torus k b) L, lieMap k b (FreeLieAlgebra.of k s)⁆ = 0 :=
    fun s => by
      rw [sub_lie, hη, lie_torusLie_lieMap]
      rcases s with i | i | y <;> simp [genWeight, hroot]
  refine ⟨L, sub_eq_zero.1 (eq_zero_of_simpleModule fun l hl x => ?_)⟩
  rw [lieAction_simpleModule hzero hl, map_sub, LinearMap.sub_apply, toForm_torusLie,
    torus_topFunction, characterForm_single, one_mul]
  have h : PointDerivation.toForm k _ η (topFunction k hl) = L l := (hL ⟨l, hl⟩).symm
  rw [h, sub_self, zero_smul]

end RootPairing.Base.FunctionRing
