/-
The symmetric forms on the weights of a reductive group that braid the representations of its
quantum group.
-/
import Canon.Lemmas.Checks.QuantumGroupReps.HadicEquivalence
import Canon.Lemmas.DefectTQFT.FockRosly.HighestUnique
import Canon.Lemmas.DefectTQFT.FockRosly.ShapovalovModule
import Canon.Lemmas.QuantumGroup.LusztigRep.VectorBraid

/-!
# The forms that braid `Rep_ħ^fd(G)`

Let `G` be a connected reductive group with weight lattice `Λ` and `B` a symmetric form on `Λ` with
values in `(1/d)ℤ` that is prescribed on the simple roots only, `B (α_i, α_j) = α_i · α_j`.  If the
centre of `G` has positive dimension there are many such forms.  Each of them is a form of the
h-adic quantum group, and the weight representations for it are the category `Rep_ħ^fd(G)` exactly
when this category has a braiding with the values of `q ^ B`.

* `RefinedNotions.HadicForm.tfae_braiding_coroot_equivalence`: the equivalence of these conditions.
-/

open CategoryTheory MonoidalCategory PowerSeries TensorProduct Matrix QuantumGroup
  QuantumGroup.HadicWeightRep Checks.QuantumGroupReps

noncomputable section

namespace RefinedNotions.HadicForm

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-! ### The form on the simple roots and on the characters -/

section Lattice

variable (G : ReductiveDatum I Λ)

/-- Some combination of the simple roots takes a positive multiple of given values on the simple
coroots. -/
theorem exists_coroot_sum_smul_root (v : I → ℤ) : ∃ (n : ℤ) (c : I → ℤ), 0 < n ∧
    ∀ i, G.coroot i (∑ j, c j • G.root j) = n * v i := by
  classical
  refine ⟨G.cartan.cartan.det, G.cartan.cartan.adjugate *ᵥ v, G.isFiniteType.det_cartan_pos,
    fun i => ?_⟩
  have h := congrFun (congrArg (· *ᵥ v) (mul_adjugate G.cartan.cartan)) i
  rw [← mulVec_mulVec, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul] at h
  rw [← h, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_zsmul, G.coroot_root, smul_eq_mul, mul_comm]

variable {G} {d : ℤ} {b : Λ →+ Λ →+ ℤ}

/-- A form with the values of the Cartan datum on the simple roots, for which the characters of the
group are orthogonal to the simple roots, has the coroots of the group. -/
theorem form_root_of_character
    (hroot : ∀ i j, b (G.root i) (G.root j) = d * G.cartan.pairing i j) {i : I}
    (h : ∀ z, (∀ j, G.coroot j z = 0) → b z (G.root i) = 0) (x : Λ) :
    b x (G.root i) = d * G.rootPairing i x := by
  obtain ⟨n, c, hn, hc⟩ := exists_coroot_sum_smul_root G fun j => G.coroot j x
  let f : Λ →+ ℤ := b.flip (G.root i) - d • G.rootPairing i
  have hf : ∀ y, f y = b y (G.root i) - d * G.rootPairing i y := fun _ => rfl
  have h1 : ∀ j, f (G.root j) = 0 := fun j => by
    rw [hf, hroot, G.rootPairing_root, CartanDatum.pairing, G.cartan.symm, sub_self]
  have h2 : f (n • x - ∑ j, c j • G.root j) = 0 := by
    have hz : ∀ j, G.coroot j (n • x - ∑ j, c j • G.root j) = 0 := fun j => by
      rw [map_sub, hc, map_zsmul, smul_eq_mul, sub_self]
    rw [hf, h _ hz, ReductiveDatum.rootPairing, AddMonoidHom.smul_apply, hz, smul_zero, mul_zero,
      sub_zero]
  rw [map_sub, map_zsmul, map_sum, Finset.sum_eq_zero fun j _ => by rw [map_zsmul, h1, smul_zero],
    sub_zero, smul_eq_mul] at h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hn.ne')

/-- A symmetric form with the values of the Cartan datum on the simple roots is invariant under the
simple reflections exactly when it has the coroots of the group. -/
theorem reflection_invariant_iff (hsymm : ∀ x y, b x y = b y x)
    (hroot : ∀ i j, b (G.root i) (G.root j) = d * G.cartan.pairing i j) (i : I) :
    (∀ x y, b (x - G.coroot i x • G.root i) (y - G.coroot i y • G.root i) = b x y) ↔
      ∀ x, b x (G.root i) = d * G.rootPairing i x := by
  have hii : b (G.root i) (G.root i) = 2 * (d * G.cartan.d i) := by
    rw [hroot, CartanDatum.pairing, G.cartan.cartan_diag]
    ring
  have hR : ∀ x, G.rootPairing i x = G.cartan.d i * G.coroot i x := fun _ => rfl
  have he : ∀ x y, b (x - G.coroot i x • G.root i) (y - G.coroot i y • G.root i) =
      b x y - G.coroot i y * b x (G.root i) - G.coroot i x * b y (G.root i) +
        G.coroot i x * G.coroot i y * b (G.root i) (G.root i) := fun x y => by
    simp only [map_sub, map_zsmul, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, smul_eq_mul,
      hsymm (G.root i) y]
    ring
  refine ⟨fun h x => ?_, fun h x y => ?_⟩
  · have h1 := h x (G.root i)
    rw [he, hii, G.coroot_root, G.cartan.cartan_diag] at h1
    rw [hR]
    linarith
  · rw [he, hii, h, h, hR, hR]
    ring

end Lattice

/-! ### The form on the torus -/

section Form

/-- The weights span the linear forms on the Lie algebra of the torus. -/
theorem span_range_weightForm : Submodule.span ℂ (Set.range (weightForm (Λ := Λ))) = ⊤ := by
  let b := Module.Free.chooseBasis ℤ Λ
  let e := fun i => (Int.castAddHom ℂ).comp (b.coord i).toAddMonoidHom
  refine eq_top_iff.mpr fun l _ => ?_
  have h : l = ∑ i, l (e i) • weightForm (b i) := LinearMap.ext fun h => by
    have h1 : h = ∑ i, h (b i) • e i := AddMonoidHom.ext fun x => by
      conv_lhs => rw [← b.sum_repr x, map_sum]
      rw [AddMonoidHom.finsetSum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, zsmul_eq_mul, mul_comm]
      rfl
    conv_lhs => rw [h1, map_sum]
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  rw [h]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b i, rfl⟩)

variable {G : ReductiveDatum I Λ} {d : ℤ} {b : Λ →+ Λ →+ ℤ}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ))}

/-- A form on the torus whose values on the weights are symmetric is symmetric. -/
theorem isSymm_of_symm (hd : d ≠ 0) (hsymm : ∀ x y, b x y = b y x)
    (hB : ∀ x y, d * B (weightForm x) (weightForm y) = b x y) : B.IsSymm := by
  have hs : B = B.flip := by
    refine LinearMap.ext_on span_range_weightForm ?_
    rintro _ ⟨x, rfl⟩
    refine LinearMap.ext_on span_range_weightForm ?_
    rintro _ ⟨y, rfl⟩
    refine mul_left_cancel₀ (Int.cast_ne_zero.mpr hd) ?_
    rw [hB, hsymm, ← hB]
    rfl
  exact ⟨fun l m => LinearMap.congr_fun₂ hs l m⟩

/-- **Every form with the values of the Cartan datum on the simple roots is a form of the h-adic
quantum group.** -/
theorem isCartanForm_of_root (hd : d ≠ 0) (hsymm : ∀ x y, b x y = b y x)
    (hroot : ∀ i j, b (G.root i) (G.root j) = d * G.cartan.pairing i j)
    (hB : ∀ x y, d * B (weightForm x) (weightForm y) = b x y) : IsCartanForm B (simpleRoot G) := by
  have hr : ∀ i j, B (simpleRoot G i) (simpleRoot G j) = G.cartan.pairing i j := fun i j =>
    mul_left_cancel₀ (Int.cast_ne_zero.mpr hd) (by rw [hB, hroot, Int.cast_mul])
  have hii : ∀ i, B (simpleRoot G i) (simpleRoot G i) = 2 * G.cartan.d i := fun i => by
    rw [hr, CartanDatum.pairing, G.cartan.cartan_diag]
    push_cast
    ring
  have h0 : ∀ i, (G.cartan.d i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (G.cartan.d_pos i).ne'
  have hne : ∀ i, B (simpleRoot G i) (simpleRoot G i) ≠ 0 := fun i => by
    rw [hii]
    exact mul_ne_zero two_ne_zero (h0 i)
  refine ⟨isSymm_of_symm hd hsymm hB, linearIndependent_simpleRoot, hne,
    fun i => exists_coroot_of_finiteDimensional B (hne i),
    fun i j hij => ⟨(-G.cartan.cartan i j).toNat, ?_⟩⟩
  have h1 : (((-G.cartan.cartan i j).toNat : ℤ) : ℂ) = ((-G.cartan.cartan i j : ℤ) : ℂ) :=
    congrArg _ (Int.toNat_of_nonneg (neg_nonneg.mpr (G.cartan.cartan_nonpos i j hij)))
  rw [Int.cast_natCast] at h1
  rw [hii, hr, h1, CartanDatum.pairing]
  have := h0 i
  push_cast
  field_simp

/-- A form that has the coroots of the group on the weights is a root form of the torus. -/
theorem isRootForm_of_root (hd : d ≠ 0) (hsymm : ∀ x y, b x y = b y x)
    (hB : ∀ x y, d * B (weightForm x) (weightForm y) = b x y)
    (h : ∀ i x, b x (G.root i) = d * G.rootPairing i x) : IsRootForm G B :=
  ⟨isSymm_of_symm hd hsymm hB, fun i x => mul_left_cancel₀ (Int.cast_ne_zero.mpr hd)
    (by rw [hB, hsymm, h, Int.cast_mul])⟩

end Form

/-! ### Objects -/

section Objects

variable (G : ReductiveDatum I Λ)

/-- The representation of rank one of a character of the group. -/
def character {z : Λ} (hz : ∀ i, G.coroot i z = 0) : FormalLusztigRep G :=
  ⟨LusztigRep.ofCharacter G ℂ⟦X⟧ formalParameter hz ℂ⟦X⟧,
    inferInstanceAs (Module.Finite ℂ⟦X⟧ ℂ⟦X⟧), inferInstanceAs (Module.Free ℂ⟦X⟧ ℂ⟦X⟧)⟩

variable {G} in
/-- The vectors of the representation of a character have its weight. -/
theorem mem_weight_character {z : Λ} (hz : ∀ i, G.coroot i z = 0)
    (v : (character G hz).obj.V) : v ∈ (character G hz).obj.weight z :=
  (singleDegree_self ℂ⟦X⟧ ℂ⟦X⟧ z).ge Submodule.mem_top

variable {G} in
/-- The `E_i^(n)` with `n ≥ 1` kill the representation of a character. -/
theorem character_E {z : Λ} (hz : ∀ i, G.coroot i z = 0) {i : I} {n : ℕ} (hn : n ≠ 0)
    (v : (character G hz).obj.V) : (character G hz).obj.ρ (RestrictedUq.E _ _ _ i n) v = 0 := by
  refine eq_zero_of_mem_singleDegree ℂ⟦X⟧ ℂ⟦X⟧ (x := z) (fun h => ?_)
    ((character G hz).obj.E_mem i n z v (mem_weight_character hz v))
  have h1 := congrArg (G.coroot i) (add_eq_left.mp h)
  rw [map_nsmul, G.coroot_root, G.cartan.cartan_diag, map_zero, nsmul_eq_mul] at h1
  exact hn (Nat.cast_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right two_ne_zero))

variable {G} in
/-- The `F_i^(n)` with `n ≥ 1` kill the representation of a character. -/
theorem character_F {z : Λ} (hz : ∀ i, G.coroot i z = 0) {i : I} {n : ℕ} (hn : n ≠ 0)
    (v : (character G hz).obj.V) : (character G hz).obj.ρ (RestrictedUq.F _ _ _ i n) v = 0 := by
  refine eq_zero_of_mem_singleDegree ℂ⟦X⟧ ℂ⟦X⟧ (x := z) (fun h => ?_)
    ((character G hz).obj.F_mem i n z v (mem_weight_character hz v))
  have h1 := congrArg (G.coroot i) (sub_eq_self.mp h)
  rw [map_nsmul, G.coroot_root, G.cartan.cartan_diag, map_zero, nsmul_eq_mul] at h1
  exact hn (Nat.cast_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right two_ne_zero))

/-- The powers of `exp (ħ / d)` are different. -/
theorem formalRoot_zpow_injective {d : ℤ} (hd : d ≠ 0) :
    Function.Injective fun n : ℤ => formalRoot d ^ n := fun m n h => by
  have h0 : formalRoot d = hadicPow ((d : ℂ)⁻¹) := Units.ext rfl
  simp only [h0, ← hadicPow_int_mul] at h
  exact Int.cast_injective (mul_right_cancel₀ (inv_ne_zero (Int.cast_ne_zero.mpr hd))
    (hadicPow_injective h))

variable (B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ))) [IsRootForm G B]

variable {G} in
/-- The coroots of a root form are those of the group. -/
theorem corootForm_simpleRoot (i : I) (x : Λ) :
    corootForm B (simpleRoot G) i (weightForm x) = G.coroot i x := by
  have h0 : (G.cartan.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (G.cartan.d_pos i).ne'
  rw [corootForm, LinearMap.smul_apply, smul_eq_mul, apply_simpleRoot_self, IsRootForm.root_apply,
    ReductiveDatum.rootPairing, AddMonoidHom.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- The weight of a nonzero vector killed by `E i` and `F i` vanishes on the coroot of `α i`. -/
theorem corootForm_eq_zero {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
    {L : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
    {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ L)] (M : HadicWeightRep L B α)
    {i : ι} {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l) (hv0 : v ≠ 0)
    (hE : M.E i v = 0) (hF : M.F i v = 0) : corootForm B α i l = 0 := by
  have h := LinearMap.congr_fun (M.lie_E_F i i) v
  rw [if_pos rfl, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply, hE, hF, map_zero, map_zero, sub_zero, smul_zero, LinearMap.sub_apply,
    M.K_apply _ l v hv, M.K_apply _ l v hv, ← sub_smul] at h
  have h1 := hadicPow_injective (Units.ext
    (sub_eq_zero.mp ((smul_eq_zero.mp h.symm).resolve_right hv0)))
  rw [pairing_neg_right] at h1
  rw [corootForm_apply (Λ := L), self_eq_neg.mp h1, mul_zero, zero_div]

/-- **There is a representation on which no `F i` vanishes.** -/
theorem exists_F_ne_zero [DecidableEq I] :
    ∃ N : HadicWeightRep (weightForm (Λ := Λ)).range B (simpleRoot G), ∀ i, N.F i ≠ 0 := by
  let σ : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have h1 : IsCartanForm B (simpleRoot G ∘ σ) := DefectTQFT.FockRosly.isCartanForm_comp σ.injective
  have h2 : Fact (∀ i, (simpleRoot G ∘ σ) i ∈ (weightForm (Λ := Λ)).range) :=
    DefectTQFT.FockRosly.fact_comp σ
  obtain ⟨n, c, hn, hc⟩ := exists_coroot_sum_smul_root G fun _ => 1
  have hμ : ∀ i, corootForm B (simpleRoot G ∘ σ) i (weightForm (∑ j, c j • G.root j)) = n :=
    fun i => (corootForm_simpleRoot B (σ i) _).trans (by rw [hc, mul_one])
  have hdef : ∀ y : Fin (Fintype.card I) → ℤ, y ≠ 0 →
      0 < ∑ i, ∑ j, (G.cartan.d (σ i) : ℤ) * G.cartan.cartan (σ i) (σ j) * (y i * y j) :=
    fun y hy => by
      have h := G.isFiniteType (y ∘ σ.symm) fun h => hy (funext fun i => by
        simpa using congrFun h (σ i))
      rw [CartanDatum.rootNorm_eq_dotProduct, dotProduct, ← σ.sum_comp] at h
      refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [mulVec, dotProduct, ← σ.sum_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Function.comp_apply, σ.symm_apply_apply, Matrix.of_apply, CartanDatum.pairing]
      ring
  obtain ⟨W, v, hv, hv0⟩ := DefectTQFT.FockRosly.exists_isGeneratedBy_of_natural (B := B)
    (α := simpleRoot G ∘ σ) (Λ := (weightForm (Λ := Λ)).range)
    (a := fun i j => G.cartan.cartan (σ i) (σ j)) (s := fun i => G.cartan.d (σ i))
    (fun i j => (corootForm_simpleRoot B (σ i) (G.root (σ j))).trans (by rw [G.coroot_root]))
    (fun i => Int.natCast_pos.mpr (G.cartan.d_pos (σ i))) (fun i j => G.cartan.symm (σ i) (σ j))
    hdef (μ := weightForm (∑ j, c j • G.root j)) ⟨_, rfl⟩
    fun i => ⟨n.toNat, (hμ i).trans (by exact_mod_cast (Int.toNat_of_nonneg hn.le).symm)⟩
  have hF : ∀ j, W.F j ≠ 0 := fun j hj => by
    have h := corootForm_eq_zero W hv.mem hv0 (hv.E_eq_zero j) (LinearMap.congr_fun hj v)
    rw [hμ] at h
    exact hn.ne' (Int.cast_eq_zero.mp h)
  have key : ∀ (β : I → Module.Dual ℂ (Λ →+ ℂ)) [IsCartanForm B β]
      [Fact (∀ i, β i ∈ (weightForm (Λ := Λ)).range)], β = (simpleRoot G ∘ σ) ∘ σ.symm →
        ∃ N : HadicWeightRep (weightForm (Λ := Λ)).range B β, ∀ i, N.F i ≠ 0 := by
    rintro _ _ _ rfl
    exact ⟨DefectTQFT.FockRosly.restrictRoots σ.symm.injective W, fun i => hF (σ.symm i)⟩
  exact key (simpleRoot G) (by rw [Function.comp_assoc, σ.self_comp_symm, Function.comp_id])

/-- For every simple root there is a representation on which `F_i` does not vanish. -/
theorem exists_F_apply_ne_zero (i : I) : ∃ (W : FormalLusztigRep G) (y : Λ) (w : W.obj.V),
    w ∈ W.obj.weight y ∧ W.obj.ρ (RestrictedUq.F _ _ _ i 1) w ≠ 0 := by
  classical
  obtain ⟨B, hB⟩ := exists_isRootForm_of_isFiniteType G
  obtain ⟨N, hN⟩ := exists_F_ne_zero G B
  by_contra! h
  exact hN i (ext_weightForm N fun y w hw =>
    (LinearMap.congr_fun (action_F N i) w).symm.trans (h ((toFormal G B).obj N) y w hw))

end Objects

/-! ### The braiding and the category -/

section Braiding

variable {G : ReductiveDatum I Λ} {d : ℤ} {b : Λ →+ Λ →+ ℤ}

/-- **A braiding needs a form for which the characters of the group are orthogonal to the simple
roots.** -/
theorem form_character_root (hd : d ≠ 0)
    (h : ∀ V W : FormalLusztigRep G, ∃ c : V ⊗ W ⟶ W ⊗ V, ∀ (x y : Λ) (v : V.obj.V) (w : W.obj.V),
      v ∈ V.obj.weight x → w ∈ W.obj.weight y →
      (∀ (i : I) (n : ℕ), n ≠ 0 →
        V.obj.ρ (RestrictedUq.E G.latticeDatum ℂ⟦X⟧ formalParameter i n) v = 0) →
      c.hom.1 (v ⊗ₜ[ℂ⟦X⟧] w) = ((formalRoot d ^ b x y : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) • w ⊗ₜ[ℂ⟦X⟧] v)
    {z : Λ} (hz : ∀ i, G.coroot i z = 0) (i : I) : b z (G.root i) = 0 := by
  obtain ⟨W, y, w, hw, hw0⟩ := exists_F_apply_ne_zero G i
  let V := character G hz
  let v : V.obj.V := (1 : ℂ⟦X⟧)
  have hv : v ∈ V.obj.weight z := mem_weight_character hz v
  obtain ⟨c, hc⟩ := h V W
  let f : V.obj.V ⊗[ℂ⟦X⟧] W.obj.V →ₗ[ℂ⟦X⟧] W.obj.V ⊗[ℂ⟦X⟧] V.obj.V := c.hom.1
  let S : Module.End ℂ⟦X⟧ (V.obj.V ⊗[ℂ⟦X⟧] W.obj.V) :=
    (V.obj ⊗ W.obj).ρ (RestrictedUq.F _ _ _ i 1)
  let T : Module.End ℂ⟦X⟧ (W.obj.V ⊗[ℂ⟦X⟧] V.obj.V) :=
    (W.obj ⊗ V.obj).ρ (RestrictedUq.F _ _ _ i 1)
  have hK : V.obj.ρ (RestrictedUq.K _ _ _ (-G.latticeDatum.root i)) v = v := by
    have h0 : (-G.latticeDatum.root i) z = 0 := by
      rw [G.latticeDatum_root, AddMonoidHom.neg_apply, AddMonoidHom.smul_apply, hz, smul_zero,
        neg_zero]
    rw [V.obj.K_apply _ z v hv, h0, zpow_zero, Units.val_one, one_smul]
  have hS : S (v ⊗ₜ w) = v ⊗ₜ W.obj.ρ (RestrictedUq.F _ _ _ i 1) w :=
    (LusztigRep.tensor_F_one_apply_tmul V.obj W.obj i v w).trans (by
      rw [hK, character_F hz one_ne_zero v, zero_tmul, add_zero])
  have hT : T (w ⊗ₜ v) = W.obj.ρ (RestrictedUq.F _ _ _ i 1) w ⊗ₜ v :=
    (LusztigRep.tensor_F_one_apply_tmul W.obj V.obj i w v).trans (by
      rw [character_F hz one_ne_zero v, tmul_zero, zero_add])
  have e1 : f (v ⊗ₜ w) = _ := hc z y v w hv hw fun j n hn => character_E hz hn v
  have e2 : f (v ⊗ₜ W.obj.ρ (RestrictedUq.F _ _ _ i 1) w) = _ :=
    hc z _ v _ hv (W.obj.F_mem i 1 y w hw) fun j n hn => character_E hz hn v
  have e3 : f (S (v ⊗ₜ w)) = T (f (v ⊗ₜ w)) :=
    LinearMap.congr_fun (c.hom.2.1 (RestrictedUq.F _ _ _ i 1)) (v ⊗ₜ w)
  rw [e1, map_smul, hS, hT, e2] at e3
  let r : W.obj.V ⊗[ℂ⟦X⟧] V.obj.V →ₗ[ℂ⟦X⟧] W.obj.V := (TensorProduct.rid ℂ⟦X⟧ W.obj.V).toLinearMap
  have hr : ∀ u : W.obj.V, r (u ⊗ₜ v) = u := fun u =>
    (TensorProduct.rid_tmul _ _).trans (one_smul _ u)
  have e4 := congrArg r e3
  rw [map_smul, map_smul, hr] at e4
  have e5 := formalRoot_zpow_injective hd (Units.ext (smul_left_injective ℂ⟦X⟧ hw0 e4))
  rw [one_smul, map_sub] at e5
  exact sub_eq_self.mp e5

/-- **If the weight representations for a form are `Rep_ħ^fd(G)`, the characters of the group are
orthogonal to the simple roots.** -/
theorem form_character_root_of_isEquivalence [DecidableEq I]
    {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ))} [IsCartanForm B (simpleRoot G)]
    (Φ : HadicWeightRep (weightForm (Λ := Λ)).range B (simpleRoot G) ⥤ FormalLusztigRep G)
    [Φ.IsEquivalence]
    (hΦ : ∀ M, ∃ e : M.M ≃ₗ[ℂ⟦X⟧] (Φ.obj M).obj.V, ∀ x : Λ,
      (weightSpace M.H (weightForm x)).map e.toLinearMap = (Φ.obj M).obj.weight x)
    {z : Λ} (hz : ∀ i, G.coroot i z = 0) (i : I) : B (simpleRoot G i) (weightForm z) = 0 := by
  let M := Φ.objPreimage (character G hz)
  let g := Φ.objObjPreimageIso (character G hz)
  obtain ⟨e, he⟩ := hΦ M
  have h1 : ∀ x : Λ, weightSpace M.H (weightForm x) ≠ ⊥ → x = z := fun x hx => by
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp hx
    by_contra hne
    have h2 : g.hom.hom.1 (e u) = 0 := eq_zero_of_mem_singleDegree ℂ⟦X⟧ ℂ⟦X⟧ hne
      (g.hom.hom.2.2 x _ ((he x).le ⟨u, hu, rfl⟩))
    have h3 : g.inv.hom.1 (g.hom.hom.1 (e u)) = e u :=
      congrArg (fun k => k.hom.1 (e u)) g.hom_inv_id
    rw [h2, map_zero] at h3
    exact hu0 (e.map_eq_zero_iff.mp h3.symm)
  have h2 : weightSpace M.H (weightForm z) ≠ ⊥ := fun h0 => by
    let v : (character G hz).obj.V := (1 : ℂ⟦X⟧)
    have h3 := g.inv.hom.2.2 z v (mem_weight_character hz v)
    rw [← he, h0, Submodule.map_bot, Submodule.mem_bot] at h3
    have h4 : g.hom.hom.1 (g.inv.hom.1 v) = v := congrArg (fun k => k.hom.1 v) g.inv_hom_id
    rw [h3, map_zero] at h4
    exact one_ne_zero (α := ℂ⟦X⟧) h4.symm
  obtain ⟨k, hk, hk'⟩ := exists_int_reflect M i h2
  have h3 := h1 (z - k • G.root i) (by rwa [map_sub, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ])
  have h4 := congrArg (G.coroot i) (sub_eq_self.mp h3)
  rw [map_zsmul, G.coroot_root, G.cartan.cartan_diag, map_zero, smul_eq_mul] at h4
  rw [(mul_eq_zero.mp h4).resolve_right two_ne_zero, Int.cast_zero, corootForm,
    LinearMap.smul_apply, smul_eq_mul] at hk
  exact (mul_eq_zero.mp hk).resolve_left
    (div_ne_zero two_ne_zero (IsCartanForm.root_self_ne_zero (B := B) (α := simpleRoot G) i))

end Braiding

/-- **The form of the quantum group of a reductive group.**  Let `G` be a connected reductive group
with weight lattice `Λ`, let `d ≠ 0` be an integer and `B` a symmetric form on `Λ` with values in
`(1/d)ℤ` and `B (α_i, α_j) = α_i · α_j` for the simple roots, given by `b = d B`; its extension to
the linear forms on the Lie algebra of the torus is called `B` too.  Then `B` is a form of the
h-adic quantum group, and the following conditions are equivalent.

1. The category `Rep_ħ^fd(G)` of the representations of Lusztig's integral form over `ℂ⟦ħ⟧` at
   `q = exp ħ` on free modules of finite rank has a braiding with the values of `q ^ B`: it takes
   `v ⊗ w` to `q ^ B (x, y) • w ⊗ v` for a highest weight vector `v` of weight `x` and a vector `w`
   of weight `y`.
2. `B (x, α_i) = (α_i · α_i / 2) ⟨x, α_i^∨⟩` for every weight `x`.
3. The weight representations of the h-adic quantum group for `B` are the category `Rep_ħ^fd(G)`,
   with the same modules and weight spaces.
4. `B` is invariant under the Weyl group. -/
theorem tfae_braiding_coroot_equivalence [DecidableEq I] (G : ReductiveDatum I Λ) {d : ℤ}
    (hd : d ≠ 0) {b : Λ →+ Λ →+ ℤ} (hsymm : ∀ x y, b x y = b y x)
    (hroot : ∀ i j, b (G.root i) (G.root j) = d * G.cartan.pairing i j)
    {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ))}
    (hB : ∀ x y, d * B (weightForm x) (weightForm y) = b x y) :
    ∃ _ : IsCartanForm B (simpleRoot G),
      [∃ _ : BraidedCategory (FormalLusztigRep G), ∀ (V W : FormalLusztigRep G) (x y : Λ)
          (v : V.obj.V) (w : W.obj.V), v ∈ V.obj.weight x → w ∈ W.obj.weight y →
          (∀ (i : I) (n : ℕ), n ≠ 0 →
            V.obj.ρ (RestrictedUq.E G.latticeDatum ℂ⟦X⟧ formalParameter i n) v = 0) →
          (β_ V W).hom.hom.1 (v ⊗ₜ[ℂ⟦X⟧] w) =
            ((formalRoot d ^ b x y : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) • w ⊗ₜ[ℂ⟦X⟧] v,
        ∀ i x, b x (G.root i) = d * G.rootPairing i x,
        ∃ Φ : HadicWeightRep (weightForm (Λ := Λ)).range B (simpleRoot G) ⥤ FormalLusztigRep G,
          Φ.IsEquivalence ∧ ∀ M, ∃ e : M.M ≃ₗ[ℂ⟦X⟧] (Φ.obj M).obj.V, ∀ x : Λ,
            (weightSpace M.H (weightForm x)).map e.toLinearMap = (Φ.obj M).obj.weight x,
        ∀ i x y, b (x - G.coroot i x • G.root i) (y - G.coroot i y • G.root i) = b x y].TFAE := by
  refine ⟨isCartanForm_of_root hd hsymm hroot hB, ?_⟩
  tfae_have 1 → 2 := fun ⟨_, h⟩ i x => form_root_of_character hroot
    (fun z hz => form_character_root hd (fun V W => ⟨(β_ V W).hom, h V W⟩) hz i) x
  tfae_have 2 → 1 := fun h => by
    obtain ⟨⟨C, θ⟩, hC⟩ := (FormalLusztigRep.existsUnique_isRibbonPair
      (FormalLusztigRep.ribbonDatum d hd b hsymm (fun x i => h i x) 0 fun _ => rfl)).exists
    exact ⟨C, hC.1⟩
  tfae_have 2 → 3 := fun h => by
    have := isRootForm_of_root hd hsymm hB h
    exact ⟨toFormal G B, inferInstance, fun M =>
      ⟨LinearEquiv.refl ℂ⟦X⟧ M.M, fun _ => Submodule.map_id _⟩⟩
  tfae_have 3 → 2 := fun ⟨Φ, _, hΦ⟩ i x => form_root_of_character hroot (fun z hz => by
    have := isCartanForm_of_root hd hsymm hroot hB
    rw [hsymm, ← Int.cast_eq_zero (α := ℂ), ← hB,
      form_character_root_of_isEquivalence Φ hΦ hz i, mul_zero]) x
  tfae_have 2 ↔ 4 := forall_congr' fun i => (reflection_invariant_iff hsymm hroot i).symm
  tfae_finish

end RefinedNotions.HadicForm

end
