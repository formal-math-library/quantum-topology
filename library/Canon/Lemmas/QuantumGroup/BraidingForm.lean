/-
The forms for which the representations of an h-adic quantum group have a braiding.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.ShapovalovModule
import Canon.Lemmas.FurtherTheory.HadicRepPullback
import Canon.Lemmas.QuantumGroup.GroupRootDatum
import Canon.Lemmas.QuantumGroup.HadicDiagRep
import Canon.Lemmas.RootSystem.CartanDet
import Canon.QuantumGroup.HadicWeightRepTensor

/-!
# The form of a braiding

The braiding of the representations of a quantum group sends `v ⊗ w` to `q ^ (l, m) • w ⊗ v` for a
highest weight vector `v` of weight `l` and a vector `w` of weight `m`.  If the centre of the group
has positive dimension, a form on the weights can have the values of the symmetrised Cartan matrix
on the simple roots without being invariant under the Weyl group.  But then the representations of
the group have no braiding with its values.  The reason is that a character of the group has to be
orthogonal to the roots: the operator `F i` kills it, but not every representation.

## Main results

* `QuantumGroup.HadicWeightRep.apply_root_eq_of_braiding`: a braiding determines the values of its
  form on a weight and a simple root.
* `QuantumGroup.HadicWeightRep.two_mul_apply_root_of_braiding`: for a reductive group the form of a
  braiding gives the simple roots the coroots of the group.
-/

open PowerSeries TensorProduct DefectTQFT.FockRosly LinearAlgebraicGroup

noncomputable section

namespace QuantumGroup.HadicWeightRep

section General

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The operator `F i` does not kill a highest weight vector whose weight is not orthogonal to the
simple root. -/
theorem F_apply_ne_zero (M : HadicWeightRep Λ B α) {i : ι} {μ : Module.Dual ℂ 𝔥} {v : M.M}
    (hv : v ∈ weightSpace M.H μ) (hv0 : v ≠ 0) (hE : M.E i v = 0) (hμ : pairing B μ (α i) ≠ 0) :
    M.F i v ≠ 0 := fun hF => hμ <| by
  have h := LinearMap.congr_fun (M.lie_E_F i i) v
  rw [if_pos rfl, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, hE, hF, map_zero, map_zero, sub_zero, smul_zero, LinearMap.sub_apply,
    M.K_apply _ μ v hv, M.K_apply _ μ v hv, ← sub_smul, pairing_neg_right] at h
  have h1 := hadicPow_injective <| Units.ext <| sub_eq_zero.1 <|
    (smul_eq_zero.1 h.symm).resolve_right hv0
  linear_combination h1 / 2

/-- **A braiding needs a form for which the characters are orthogonal to the roots.** Let `v` be a
vector of a weight `l` that is orthogonal to the simple root `α i` for the form `B`, and let `F i`
kill it.  If a morphism `L ⊗ N ⟶ N ⊗ L` sends `v ⊗ w` to `q ^ B' (l, m) • w ⊗ v` for `w` of weight
`m`, for some form `B'`, and `F i` does not kill a weight vector of `N`, then `B' (l, α i) = 0`. -/
theorem apply_root_eq_zero_of_braiding (B' : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥))
    {L N : HadicWeightRep Λ B α} {l m : Module.Dual ℂ 𝔥} {i : ι} {v : L.M} {w : N.M}
    (hv : v ∈ weightSpace L.H l) (hv0 : v ≠ 0) (hl : pairing B l (α i) = 0) (hFv : L.F i v = 0)
    (hw : w ∈ weightSpace N.H m) (hF : N.F i w ≠ 0) (c : Hom (tensorObj L N) (tensorObj N L))
    (hc : ∀ (m : Module.Dual ℂ 𝔥) (w : N.M), w ∈ weightSpace N.H m →
      c.hom (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (B' l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v)) :
    B' l (α i) = 0 := by
  have h1 : (tensorObj L N).F i (v ⊗ₜ[ℂ⟦X⟧] w) = v ⊗ₜ[ℂ⟦X⟧] N.F i w := by
    change L.F i v ⊗ₜ[ℂ⟦X⟧] w + L.K (-α i) v ⊗ₜ[ℂ⟦X⟧] N.F i w = _
    rw [hFv, L.K_apply _ l v hv, pairing_neg_right, hl, neg_zero, hadicPow_zero, Units.val_one,
      one_smul, zero_tmul, zero_add]
  have h2 : (tensorObj N L).F i ((hadicPow (B' l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v)) =
      (hadicPow (B' l m) : ℂ⟦X⟧) • (N.F i w ⊗ₜ[ℂ⟦X⟧] v) := by
    refine (map_smul ((tensorObj N L).F i) _ _).trans (congrArg _ ?_)
    change N.F i w ⊗ₜ[ℂ⟦X⟧] v + N.K (-α i) w ⊗ₜ[ℂ⟦X⟧] L.F i v = _
    rw [hFv, tmul_zero, add_zero]
  have h3 : c.hom ((tensorObj L N).F i (v ⊗ₜ[ℂ⟦X⟧] w)) =
      (tensorObj N L).F i (c.hom (v ⊗ₜ[ℂ⟦X⟧] w)) := LinearMap.congr_fun (c.comm_F i) _
  rw [h1, hc _ _ (F_mem_weightSpace N i hw), hc m w hw, h2] at h3
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ⟦X⟧ N.M, φ (N.F i w) ≠ 0 := by
    by_contra! h
    exact hF ((Module.forall_dual_apply_eq_zero_iff ℂ⟦X⟧ _).1 h)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℂ⟦X⟧ L.M, ψ v ≠ 0 := by
    by_contra! h
    exact hv0 ((Module.forall_dual_apply_eq_zero_iff ℂ⟦X⟧ _).1 h)
  have h4 := congrArg (LinearMap.mul' ℂ⟦X⟧ ℂ⟦X⟧ ∘ₗ TensorProduct.map φ ψ) h3
  simp only [map_smul, LinearMap.comp_apply, map_tmul, LinearMap.mul'_apply, smul_eq_mul] at h4
  have h5 := hadicPow_injective (Units.ext (mul_right_cancel₀ (mul_ne_zero hφ hψ) h4))
  rw [map_sub] at h5
  linear_combination -h5

end General

/-- **A braiding determines its form on the roots.** Let the Cartan matrix of the form `B` and the
simple roots be of finite type, and let `B'` be a form with the same values on the simple roots.  If
any two weight representations have a morphism `M ⊗ N ⟶ N ⊗ M` that sends `v ⊗ w` to
`q ^ B' (l, m) • w ⊗ v` for every highest weight vector `v` of weight `l` and every `w` of weight
`m`, then `B' (l, α i) = B (l, α i)` for every weight `l` that is integral on the coroots. -/
theorem apply_root_eq_of_braiding {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type}
    [DecidableEq ι] [Fintype ι] {Λ : AddSubgroup (Module.Dual ℂ 𝔥)}
    {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α]
    [Fact (∀ i, α i ∈ Λ)] {D : CartanDatum ι} (hD : D.IsFiniteType)
    (ha : ∀ i j, 2 * B (α i) (α j) = B (α i) (α i) * D.cartan i j)
    {B' : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
    (hroot : ∀ i j, B' (α i) (α j) = B (α i) (α j))
    (hc : ∀ M N : HadicWeightRep Λ B α, ∃ c : Hom (tensorObj M N) (tensorObj N M),
      ∀ (l m : Module.Dual ℂ 𝔥) (v : M.M) (w : N.M), v ∈ weightSpace M.H l → (∀ i, M.E i v = 0) →
        w ∈ weightSpace N.H m →
          c.hom (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (B' l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v))
    {l : Module.Dual ℂ 𝔥} (hl : l ∈ Λ) (hint : ∀ i, ∃ k : ℤ, 2 * B (α i) l = B (α i) (α i) * k)
    (i : ι) : B' l (α i) = B l (α i) := by
  have hself : ∀ i, B (α i) (α i) ≠ 0 := IsCartanForm.root_self_ne_zero
  have hcoroot : ∀ i l, corootForm B α i l = 2 * B (α i) l / B (α i) (α i) := fun i l => by
    rw [corootForm, LinearMap.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
  replace ha : ∀ i j, corootForm B α i (α j) = (D.cartan i j : ℂ) := fun i j => by
    rw [hcoroot, ha, mul_div_cancel_left₀ _ (hself i)]
  have hdet := hD.det_cartan_pos
  have hadj : ∀ (k : ι → ℤ) (i : ι),
      ∑ j, D.cartan i j * D.cartan.adjugate.mulVec k j = D.cartan.det * k i := fun k i => by
    have h := congrFun (show D.cartan.mulVec (D.cartan.adjugate.mulVec k) = D.cartan.det • k by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]) i
    exact h
  have hcor : ∀ (n : ι → ℤ) (i : ι),
      corootForm B α i (∑ j, n j • α j) = ((∑ j, D.cartan i j * n j : ℤ) : ℂ) := fun n i => by
    rw [map_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, ha, zsmul_eq_mul, Int.cast_mul, mul_comm]
  have hmem : ∀ n : ι → ℤ, ∑ j, n j • α j ∈ Λ := fun n =>
    sum_mem fun j _ => zsmul_mem (Fact.out (p := ∀ i, α i ∈ Λ) j) _
  have hpair : ∀ (l : Module.Dual ℂ 𝔥) (i : ι),
      pairing B l (α i) = B (α i) (α i) / 2 * corootForm B α i l := fun l i => by
    rw [corootForm_apply (Λ := Λ)]
    field_simp [hself i]
  -- a representation on which `F i` does not vanish
  obtain ⟨N, w, hw, hw0⟩ := exists_isGeneratedBy_of_natural ha
    (fun i => Int.natCast_pos.2 (D.d_pos i)) D.symm (fun y hy => by
      refine (hD y hy).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [CartanDatum.toWeight_apply, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring)
    (hmem (D.cartan.adjugate.mulVec 1)) fun i => ⟨D.cartan.det.toNat, by
      rw [hcor, hadj, Pi.one_apply, mul_one, ← Int.cast_natCast, Int.toNat_of_nonneg hdet.le]⟩
  have hF : N.F i w ≠ 0 := F_apply_ne_zero N hw.mem hw0 (hw.E_eq_zero i) (by
    rw [hpair, hcor, hadj, Pi.one_apply, mul_one]
    exact mul_ne_zero (div_ne_zero (hself i) two_ne_zero) (Int.cast_ne_zero.2 hdet.ne'))
  -- a character of the group
  choose k hk using hint
  set n := D.cartan.adjugate.mulVec k with hn
  set χ := D.cartan.det • l - ∑ j, n j • α j with hχ
  have hpχ : ∀ i, pairing B χ (α i) = 0 := fun i => by
    rw [hpair, hχ, map_sub, hcor, hn, hadj, map_zsmul, hcoroot, hk,
      mul_div_cancel_left₀ _ (hself i), zsmul_eq_mul, Int.cast_mul, sub_self, mul_zero]
  let L : HadicWeightRep Λ B α :=
    diagRep (fun _ : Unit => χ) (fun _ => sub_mem (zsmul_mem hl _) (hmem _)) fun _ => hpχ
  have hv : Pi.single () 1 ∈ weightSpace L.H χ :=
    single_mem_weightSpace_diagEnd (fun _ : Unit => χ) () 1
  obtain ⟨c, hc⟩ := hc L N
  have h1 : B' χ (α i) = 0 := apply_root_eq_zero_of_braiding B' hv
    (Pi.single_ne_zero_iff.2 one_ne_zero : (Pi.single () 1 : Unit → ℂ⟦X⟧) ≠ 0) (hpχ i) rfl hw.mem hF
    c fun m w hw => hc χ m _ w hv (fun _ => rfl) hw
  have h2 : B χ (α i) = 0 := by
    have h : B (α i) χ = B χ (α i) := (IsCartanForm.isSymm (α := α)).eq _ _
    rw [← hpχ i, pairing, h, add_self_div_two]
  rw [hχ, map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply] at h1 h2
  simp only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, hroot] at h1 h2
  have h3 : (D.cartan.det : ℂ) * (B' l (α i) - B l (α i)) = 0 := by linear_combination h1 - h2
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (Int.cast_ne_zero.2 hdet.ne'))

/-- **Only an invariant form has a braiding.** Let `G` be a connected reductive group with a maximal
torus `T` and the root datum `D`, and let `B'` be a form on the weights that gives the simple roots
the values `α_i · α_j` of the symmetrised Cartan matrix.  If any two representations of the quantum
group of `G` have a morphism `M ⊗ N ⟶ N ⊗ M` that sends `v ⊗ w` to `q ^ B' (l, m) • w ⊗ v` for every
highest weight vector `v` of weight `l` and every `w` of weight `m`, then `B'` gives the simple
roots the coroots of `G`, that is, `2 (x, α_i) = (α_i, α_i) ⟨x, α_i^∨⟩`. -/
theorem two_mul_apply_root_of_braiding {n : Type*} [Fintype n] [DecidableEq n] {ι : Type}
    [Fintype ι] [DecidableEq ι] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {G T : Subgroup (GL n ℂ)} {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {D : ReductiveDatum ι Λ}
    {d : Λ →+ Module.Dual ℂ (lieSubalgebra G T)} {φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}
    {b : Λ →+ Λ →+ ℂ} {α : ι → Module.Dual ℂ (lieSubalgebra G T)}
    [IsCartanForm ((lieSubalgebra G T).dualForm κ) α] [Fact (∀ i, α i ∈ characterLattice G T)]
    (hD : Published5.IsRootDatumOf G T κ D d φ b) (hG : IsReductive G) (hT : IsMaximalTorus G T)
    (hκ : κ.Nondegenerate) (hsymm : κ.IsSymm) (hinv : κ.lieInvariant (lieAlgebra G))
    (hα : ∀ i, d (D.root i) = α i)
    (hb : ∀ i j, b (D.root i) (D.root j) = D.cartan.pairing i j)
    {B' : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra G T))}
    (hroot : ∀ i j, B' (α i) (α j) = D.cartan.pairing i j)
    (hc : ∀ M N : HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm κ) α,
      ∃ c : Hom (tensorObj M N) (tensorObj N M),
        ∀ (l m : Module.Dual ℂ (lieSubalgebra G T)) (v : M.M) (w : N.M), v ∈ weightSpace M.H l →
          (∀ i, M.E i v = 0) → w ∈ weightSpace N.H m →
            c.hom (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (B' l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v))
    (i : ι) (x : Λ) : 2 * B' (d x) (α i) = B' (α i) (α i) * D.coroot i x := by
  set B := (lieSubalgebra G T).dualForm κ
  have key : ∀ i x, 2 * B (α i) (d x) = B (α i) (α i) * D.coroot i x := fun i x => by
    rw [← hα, hD.two_mul_dualForm_root hG hT hκ hsymm hinv]
  have hr : ∀ i j, B' (α i) (α j) = B (α i) (α j) := fun i j => by
    rw [hroot, ← hb, hD.form_apply, hα, hα]
  have h1 : B' (d x) (α i) = B (d x) (α i) := apply_root_eq_of_braiding D.isFiniteType
    (fun i j => by rw [← hα j, key, D.coroot_root]) hr hc (hD.range_weight ▸ ⟨x, rfl⟩)
    (fun i => ⟨D.coroot i x, key i x⟩) i
  have h2 : B (α i) (d x) = B (d x) (α i) := (IsCartanForm.isSymm (α := α)).eq _ _
  rw [h1, hr, ← h2, key]

end QuantumGroup.HadicWeightRep

end
