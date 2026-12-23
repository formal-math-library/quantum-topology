import Canon.LinearAlgebra.RootSystem.RootDatumAffineWeylGroup
import Canon.LinearAlgebra.RootSystem.AffineWeylGroup.Sanity

namespace RootDatumAffineWeylGroupSanity

open AffineWeylGroupSanity

variable {ι X N : Type*} [AddCommGroup X] [AddCommGroup N] (P : RootDatum ι X N)

/-- `W_a` of a root datum is the affine Weyl group of the root pairing over `ℤ` that it is. -/
theorem affineWeylGroup_eq : RootDatum.affineWeylGroup P = RootPairing.affineWeylGroup P :=
  rfl

/-- Every affine reflection `s_{β,m}` lies in `W_a`. -/
theorem affineReflection_mem (i : ι) (m : ℤ) :
    P.affineReflection i m ∈ RootDatum.affineWeylGroup P :=
  Subgroup.subset_closure ⟨(i, m), rfl⟩

/-- For every root `β` and integer `m`, the map `λ ↦ λ - (⟨λ, β^∨⟩ - m) β` of the source belongs
to `W_a`. -/
theorem exists_mem_apply_eq (i : ι) (m : ℤ) :
    ∃ s ∈ RootDatum.affineWeylGroup P,
      ∀ x, s x = x - (P.toLinearMap x (P.coroot i) - m) • P.root i :=
  ⟨P.affineReflection i m, affineReflection_mem P i m,
    fun x ↦ P.affineReflection_apply_eq_sub i m x⟩

/-- `W_a` is the least group containing the `s_{β,m}`: a subgroup of the affine automorphisms of
`X` that contains all of them contains `W_a`. -/
theorem affineWeylGroup_le {H : Subgroup (X ≃ᵃ[ℤ] X)} (h : ∀ i m, P.affineReflection i m ∈ H) :
    RootDatum.affineWeylGroup P ≤ H :=
  (Subgroup.closure_le H).2 (by rintro _ ⟨⟨i, m⟩, rfl⟩; exact h i m)

/-- The elements of `W_a` are the finite products of affine reflections `s_{β,m}`. -/
theorem mem_iff_exists_list_prod (w : X ≃ᵃ[ℤ] X) :
    w ∈ RootDatum.affineWeylGroup P ↔
      ∃ l : List (ι × ℤ), w = (l.map fun βm ↦ P.affineReflection βm.1 βm.2).prod :=
  RootPairing.mem_affineWeylGroup_iff_exists_list_prod P w

/-- The translation by a root lies in `W_a`. -/
theorem constVAdd_root_mem (i : ι) :
    AffineEquiv.constVAdd ℤ X (P.root i) ∈ RootDatum.affineWeylGroup P := by
  have h := RootPairing.constVAdd_mem_affineWeylGroup P i 1
  rwa [one_smul] at h

/-- The linear reflection `s_β = s_{β,0}` lies in `W_a`: the Weyl group sits inside `W_a`. -/
theorem reflection_mem (i : ι) :
    (P.reflection i).toAffineEquiv ∈ RootDatum.affineWeylGroup P :=
  RootPairing.reflection_mem_affineWeylGroup P i

/-- The translation by any element of the root lattice `ℤR` lies in `W_a`. -/
theorem constVAdd_mem_of_mem_closure {γ : X} (hγ : γ ∈ AddSubgroup.closure (Set.range P.root)) :
    AffineEquiv.constVAdd ℤ X γ ∈ RootDatum.affineWeylGroup P := by
  induction hγ using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact constVAdd_root_mem P i
  | zero => rw [AffineEquiv.constVAdd_zero]; exact one_mem _
  | add y z _ _ hy hz =>
    have e : AffineEquiv.constVAdd ℤ X (y + z) =
        AffineEquiv.constVAdd ℤ X y * AffineEquiv.constVAdd ℤ X z := by
      ext x
      simp
    rw [e]
    exact mul_mem hy hz
  | neg y _ hy =>
    have e : AffineEquiv.constVAdd ℤ X (-y) = (AffineEquiv.constVAdd ℤ X y)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one]
      ext x
      simp
    rw [e]
    exact inv_mem hy

/-- The linear reflections preserve the root lattice. -/
theorem reflection_mem_closure (i : ι) {γ : X}
    (hγ : γ ∈ AddSubgroup.closure (Set.range P.root)) :
    P.reflection i γ ∈ AddSubgroup.closure (Set.range P.root) := by
  induction hγ using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    rw [← RootPairing.root_reflectionPerm]
    exact AddSubgroup.subset_closure ⟨_, rfl⟩
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | neg y _ hy => rw [map_neg]; exact neg_mem hy

/-- The structure of `W_a`: its elements are the maps `λ ↦ γ + w λ` with `γ` in the root lattice
`ℤR` and `w` a product of linear reflections `s_β` (an element of the Weyl group). -/
theorem mem_iff_exists_translation_mul_list_prod (w : X ≃ᵃ[ℤ] X) :
    w ∈ RootDatum.affineWeylGroup P ↔
      ∃ γ ∈ AddSubgroup.closure (Set.range P.root), ∃ l : List ι,
        w = AffineEquiv.constVAdd ℤ X γ * (l.map fun i ↦ (P.reflection i).toAffineEquiv).prod := by
  constructor
  · intro hw
    obtain ⟨l, rfl⟩ := (mem_iff_exists_list_prod P w).1 hw
    induction l with
    | nil =>
      exact ⟨0, zero_mem _, [], by
        simp only [List.map_nil, List.prod_nil, AffineEquiv.constVAdd_zero]; rfl⟩
    | cons a l ih =>
      obtain ⟨γ, hγ, l', hl'⟩ := ih (list_prod_mem fun g hg ↦ by
        obtain ⟨βm, -, rfl⟩ := List.mem_map.mp hg
        exact affineReflection_mem P βm.1 βm.2)
      refine ⟨a.2 • P.root a.1 + P.reflection a.1 γ,
        add_mem (zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self a.1)) _)
          (reflection_mem_closure P a.1 hγ), a.1 :: l', ?_⟩
      rw [List.map_cons, List.prod_cons, hl', List.map_cons, List.prod_cons]
      ext x
      simp
  · rintro ⟨γ, hγ, l, rfl⟩
    refine mul_mem (constVAdd_mem_of_mem_closure P hγ) (list_prod_mem fun g hg ↦ ?_)
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
    exact reflection_mem P i

/-- Every element of `W_a` moves the origin into the root lattice `ℤR`. -/
theorem apply_zero_mem (w : X ≃ᵃ[ℤ] X) (hw : w ∈ RootDatum.affineWeylGroup P) :
    w 0 ∈ AddSubgroup.closure (Set.range P.root) :=
  RootPairing.affineWeylGroup_apply_zero_mem P w hw

/-- The root datum of `PGL₂` (the lattice `ℤ` with the roots `±1` and coroots `±2`): here `W_a`
is the group of all affine automorphisms `x ↦ ±x + k` of `ℤ`, the infinite dihedral group. -/
theorem a1_affineWeylGroup_eq_top : RootDatum.affineWeylGroup a1 = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hlin : ∀ x : ℤ, w x = x * w.linear 1 + w 0 := by
    intro x
    have h := w.map_vadd 0 x
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h
    rw [h]
    congr 1
    conv_lhs => rw [← mul_one x, ← smul_eq_mul, map_smul, smul_eq_mul]
  have hu : w.linear 1 = 1 ∨ w.linear 1 = -1 := by
    have h1 : w.linear (w.linear.symm 1) = 1 := w.linear.apply_symm_apply 1
    have h2 : w.linear (w.linear.symm 1) = w.linear.symm 1 * w.linear 1 := by
      conv_lhs => rw [← mul_one (w.linear.symm 1), ← smul_eq_mul, map_smul, smul_eq_mul]
    exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ (by rw [mul_comm, ← h2, h1]))
  rcases hu with hu | hu
  · have e : w = a1.affineReflection true (w 0) * a1.affineReflection true 0 := by
      ext x
      rw [AffineEquiv.coe_mul, Function.comp_apply, a1_affineReflection_apply,
        a1_affineReflection_apply, hlin x, hu]
      ring
    rw [e]
    exact mul_mem (affineReflection_mem a1 true _) (affineReflection_mem a1 true 0)
  · have e : w = a1.affineReflection true (w 0) := by
      ext x
      rw [a1_affineReflection_apply, hlin x, hu]
      ring
    rw [e]
    exact affineReflection_mem a1 true _

/-- The sum of the coordinates of a root of `GL₃` is zero. -/
theorem glRoot_sum (p : GLIndex) : ∑ k, glRoot p k = 0 := by
  obtain ⟨⟨i, j⟩, hp⟩ := p
  simp only [glRoot_apply, Fin.sum_univ_three]
  revert i j
  decide

/-- The root datum of `GL₃` (weight lattice `ℤ³`, roots `ε_i - ε_j`): every element of `W_a`
preserves the sum of the coordinates of a weight. -/
theorem gl3_sum_apply (w : (Fin 3 → ℤ) ≃ᵃ[ℤ] (Fin 3 → ℤ))
    (hw : w ∈ RootDatum.affineWeylGroup gl3) (x : Fin 3 → ℤ) : ∑ k, w x k = ∑ k, x k := by
  induction hw using Subgroup.closure_induction generalizing x with
  | mem g hg =>
    obtain ⟨⟨p, m⟩, rfl⟩ := hg
    rw [gl3_affineReflection_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_sub_distrib, ← Finset.smul_sum,
      glRoot_sum, smul_zero, sub_zero]
  | one => rfl
  | mul g h _ _ hg hh => rw [AffineEquiv.coe_mul, Function.comp_apply, hg, hh]
  | inv g _ hg =>
    have h := hg (g⁻¹ x)
    rw [← Function.comp_apply (f := g), ← AffineEquiv.coe_mul, mul_inv_cancel] at h
    exact h.symm

/-- Non-member for `GL₃`: the translation by the weight `ε₀ = (1, 0, 0)`, which is not in the
root lattice, is an affine automorphism of the weight lattice outside `W_a` (it lies in the
extended affine Weyl group). -/
theorem gl3_constVAdd_single_notMem :
    AffineEquiv.constVAdd ℤ (Fin 3 → ℤ) (Pi.single 0 1) ∉ RootDatum.affineWeylGroup gl3 := by
  intro h
  have h0 := gl3_sum_apply _ h 0
  simp at h0

/-- Member for `GL₃`: the translation by the root `α = ε₀ - ε₁ = (1, -1, 0)`. -/
theorem gl3_constVAdd_alpha_mem :
    AffineEquiv.constVAdd ℤ (Fin 3 → ℤ) ![1, -1, 0] ∈ RootDatum.affineWeylGroup gl3 := by
  have h := constVAdd_root_mem gl3 glAlpha
  have e : gl3.root glAlpha = ![1, -1, 0] := by
    funext k
    change glRoot glAlpha k = _
    fin_cases k <;> simp [glRoot_apply, glAlpha]
  rwa [e] at h

end RootDatumAffineWeylGroupSanity
