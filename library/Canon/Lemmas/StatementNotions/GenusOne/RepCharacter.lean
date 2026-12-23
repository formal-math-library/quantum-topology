/-
The characters of the objects of `Rep_q(G)`.
-/
import Canon.Lemmas.FurtherNotions.MathlibLinks.ReductiveRootDatum
import Canon.Lemmas.StatementNotions.GenusOne.TorusPoints
import Canon.Lemmas.StatementNotions.SmallHopf.RootWeight
import Canon.Lemmas.StatementNotions.TwistedTrace.TorusRMatrix
import Canon.Lemmas.Tilting.General.FiltrationTrace
import Canon.Lemmas.Tilting.Linkage.WeightShift

/-!
# Characters

The character of an object of finite rank of `Rep_q(G)` is the function on the torus whose
coefficients are the dimensions of the degrees.  It is additive and multiplicative, and invariant
under the Weyl group by Lusztig's braid operators.

* `StatementNotions.GenusOne.repCharacter`: the character.
* `StatementNotions.GenusOne.repCharacter_eq_add`, `repCharacter_tensor`, `repCharacter_unit`.
* `StatementNotions.GenusOne.repCharacter_mem_torusInvariants`: it is invariant.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open FurtherNotions.QuantumGroup.ReductiveDatum
open StatementNotions.SmallHopf (weight_le_weightSpace)

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- **The character of an object**: the coefficient of a weight is the dimension of this degree. -/
def repCharacter (V : FreeLusztigRep G ℂ q) : AddMonoidAlgebra ℂ Λ :=
  .ofCoeff <| .ofSupportFinite (fun x => (Module.finrank ℂ (V.obj.weight x) : ℂ)) <|
    (WellFoundedGT.finite_ne_bot_of_iSupIndep V.obj.iSupIndep_weight).subset fun x hx h =>
      hx (by simp [h])

theorem coeff_repCharacter (V : FreeLusztigRep G ℂ q) (x : Λ) :
    (repCharacter V).coeff x = Module.finrank ℂ (V.obj.weight x) := rfl

theorem coeff_repCharacter_ne_zero {V : FreeLusztigRep G ℂ q} {x : Λ} :
    (repCharacter V).coeff x ≠ 0 ↔ V.obj.weight x ≠ ⊥ := by
  rw [coeff_repCharacter, Nat.cast_ne_zero, ne_eq, Submodule.finrank_eq_zero]

theorem coeff_repCharacter_eq_trace (V : FreeLusztigRep G ℂ q) (x : Λ) :
    (repCharacter V).coeff x = LinearMap.trace ℂ V.obj.V (V.obj.proj x) :=
  (LinearMap.IsProj.trace ⟨V.obj.proj_mem x, fun _ hv => V.obj.proj_of_mem hv⟩).symm

/-- Characters are additive. -/
theorem repCharacter_eq_add {U V W : FreeLusztigRep G ℂ q} (f : U ⟶ V) (g : V ⟶ W)
    (hf : Function.Injective f.hom.1) (hg : Function.Surjective g.hom.1)
    (h : Function.Exact f.hom.1 g.hom.1) :
    repCharacter V = repCharacter U + repCharacter W := by
  ext x
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_repCharacter_eq_trace,
    coeff_repCharacter_eq_trace, coeff_repCharacter_eq_trace]
  exact LinearMap.trace_eq_add_of_exact hf hg h (U.obj.comp_proj f.hom.2.2 x).symm
    (V.obj.comp_proj g.hom.2.2 x)

/-- Characters are multiplicative. -/
theorem repCharacter_tensor (V W : FreeLusztigRep G ℂ q) :
    repCharacter (V ⊗ W) = repCharacter V * repCharacter W := by
  classical
  ext z
  let P : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) := (V ⊗ W).obj.proj z
  have h0 (V : FreeLusztigRep G ℂ q) {x} {v} (hv : v ∈ V.obj.weight x)
      (h : x ∉ (repCharacter V).coeff.support) : v = 0 := by
    rw [Finsupp.mem_support_iff, coeff_repCharacter_ne_zero, not_not] at h
    exact (Submodule.mem_bot ℂ).1 (h ▸ hv)
  have h : P = ∑ x ∈ (repCharacter V).coeff.support, ∑ y ∈ (repCharacter W).coeff.support,
      if x + y = z then TensorProduct.map (V.obj.proj x) (W.obj.proj y) else 0 := by
    refine tensor_ext_homogeneous fun x v hv y w hw => ?_
    have hvw := Submodule.tmul_mem_tensorGrading hv hw
    rw [LinearMap.sum_apply, Finset.sum_eq_single x, LinearMap.sum_apply, Finset.sum_eq_single y]
    · split_ifs with h
      · rw [TensorProduct.map_tmul, V.obj.proj_of_mem hv, W.obj.proj_of_mem hw]
        exact (V ⊗ W).obj.proj_of_mem (h ▸ hvw)
      · exact (V ⊗ W).obj.proj_of_mem_of_ne hvw h
    · intro y' _ h
      split_ifs
      · rw [TensorProduct.map_tmul, W.obj.proj_of_mem_of_ne hw h.symm, TensorProduct.tmul_zero]
      · rfl
    · intro h
      rw [h0 W hw h, TensorProduct.tmul_zero, map_zero]
    · intro x' _ h
      rw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun y' _ => ?_
      split_ifs
      · rw [TensorProduct.map_tmul, V.obj.proj_of_mem_of_ne hv h.symm, TensorProduct.zero_tmul]
      · rfl
    · intro h
      rw [h0 V hv h, TensorProduct.zero_tmul, map_zero]
  rw [AddMonoidAlgebra.coeff_mul, coeff_repCharacter_eq_trace]
  refine (congrArg (LinearMap.trace ℂ (V.obj.V ⊗[ℂ] W.obj.V)) h).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => (map_sum _ _ _).trans (Finset.sum_congr rfl fun y _ => ?_)
  dsimp only
  split_ifs
  · rw [coeff_repCharacter_eq_trace, coeff_repCharacter_eq_trace]
    exact LinearMap.trace_tensorProduct' ..
  · exact map_zero _

theorem repCharacter_unit : repCharacter (𝟙_ (FreeLusztigRep G ℂ q)) = 1 := by
  ext z
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, coeff_repCharacter]
  change (Module.finrank ℂ (singleDegree ℂ ℂ 0 z) : ℂ) = _
  obtain rfl | h := eq_or_ne z 0
  · rw [show singleDegree ℂ ℂ (0 : Λ) 0 = ⊤ from singleDegree_self ℂ ℂ 0, finrank_top,
      Module.finrank_self, Nat.cast_one, Finsupp.single_eq_same]
  · simp [singleDegree_of_ne ℂ ℂ h, h.symm]

/-- The braid operator embeds a degree in the reflected degree. -/
private theorem finrank_weight_le (V : FreeLusztigRep G ℂ q) (i : I) (x : Λ) :
    Module.finrank ℂ (V.obj.weight x) ≤
      Module.finrank ℂ (V.obj.weight (x - G.coroot i x • G.root i)) := by
  classical
  have hC := G.isFiniteType
  obtain ⟨s, rfl⟩ : ∃ s : ℂˣ, s ^ G.cartan.index = q := by
    have hn : 0 < G.cartan.index := hC.det_cartan_pos
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (q : ℂ) (n := G.cartan.index.toNat) (by omega)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hz
      exact q.ne_zero hz.symm
    refine ⟨Units.mk0 z hz0, Units.ext ?_⟩
    rw [← Int.toNat_of_nonneg hn.le, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0, hz]
  let σ := V.obj.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum ℂ (s ^ G.cartan.index))
  have hσ : RestrictedUq.IsTypeOne σ := eq_top_iff.2 (V.obj.iSup_weight.ge.trans
    (iSup_le fun y ↦ (weight_le_weightSpace V.obj y).trans
      (le_iSup (RestrictedUq.weightSpace σ) _)))
  let e := fun n => σ (RestrictedUq.E (RootDatum.rootLattice G.cartan) ℂ (s ^ G.cartan.index) i n)
  let f := fun n => σ (RestrictedUq.F (RootDatum.rootLattice G.cartan) ℂ (s ^ G.cartan.index) i n)
  let P := coordProj (RestrictedUq.weightProj σ) i
  let T := braidElt (RestrictedUq.qRoot G.cartan s i)⁻¹ f e fun n => P (-n)
  have hT : ∀ v ∈ V.obj.weight x, T v ∈ V.obj.weight (x - G.coroot i x • G.root i) := by
    refine finsum_induction (fun a : Module.End ℂ V.obj.V => ∀ v ∈ V.obj.weight x,
      a v ∈ V.obj.weight (x - G.coroot i x • G.root i)) (fun v _ => Submodule.zero_mem _)
      (fun a b ha hb v hv => Submodule.add_mem _ (ha v hv) (hb v hv)) fun p v hv => ?_
    rw [braidTerm, LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply,
      Module.End.mul_apply]
    refine Submodule.smul_mem _ _ ?_
    obtain h | ⟨hx, h⟩ := RestrictedUq.coordProj_weightProj_apply_eq σ
      (weight_le_weightSpace V.obj x hv) i (-((p.2.1 : ℤ) - p.1 - p.2.2))
    · rw [h, map_zero, map_zero, map_zero]
      exact Submodule.zero_mem _
    · rw [h]
      have h1 := V.obj.F_mem i p.1 _ _ (V.obj.E_mem i p.2.1 _ _ (V.obj.F_mem i p.2.2 x v hv))
      have h2 : x - p.2.2 • G.root i + p.2.1 • G.root i - p.1 • G.root i =
          x - G.coroot i x • G.root i := by
        rw [hx]
        module
      rw [h2] at h1
      simpa only [e, f, σ, AlgHom.comp_apply, RestrictedUq.ofRootLattice_E,
        RestrictedUq.ofRootLattice_F] using h1
  have h : braidElt (RestrictedUq.qRoot G.cartan s i) e f P * T = 1 :=
    RestrictedUq.braidElt_mul_braidElt_inv hC hσ i
  exact LinearMap.finrank_le_finrank_of_injective (f := T.restrict hT) fun v w hvw => Subtype.ext <|
    (LinearMap.congr_fun h v.1).symm.trans ((congrArg (fun z => braidElt
      (RestrictedUq.qRoot G.cartan s i) e f P z.1) hvw).trans (LinearMap.congr_fun h w.1))

/-- **The dimensions of the degrees are invariant under the simple reflections.** -/
theorem finrank_weight_reflection (V : FreeLusztigRep G ℂ q) (i : I) (x : Λ) :
    Module.finrank ℂ (V.obj.weight (x - G.coroot i x • G.root i)) =
      Module.finrank ℂ (V.obj.weight x) := by
  refine le_antisymm ?_ (finrank_weight_le V i x)
  have h := finrank_weight_le V i (x - G.coroot i x • G.root i)
  have h1 : x - G.coroot i x • G.root i -
      G.coroot i (x - G.coroot i x • G.root i) • G.root i = x := by
    rw [map_sub, map_zsmul, G.coroot_root, G.cartan.cartan_diag]
    module
  rwa [h1] at h

variable [DecidableEq I]

theorem rootDatum_reflection_simpleIndex (i : I) (x : Λ) : (rootDatum G).reflection
    (FurtherNotions.QuantumGroup.CartanDatum.simpleIndex G.cartan i) x =
      x - G.coroot i x • G.root i := by
  rw [RootPairing.reflection_apply, rootDatum_root_simpleIndex]
  exact congrArg (fun f : Module.Dual ℤ Λ ↦ x - f x • G.root i) (rootDatum_coroot_simpleIndex G i)

/-- A function on the torus is invariant under the Weyl group if its coefficients are invariant
under the simple reflections. -/
theorem mem_torusInvariants_iff {f : AddMonoidAlgebra ℂ Λ} :
    f ∈ torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection)) ↔
      ∀ i x, f.coeff (x - G.coroot i x • G.root i) = f.coeff x := by
  refine ⟨fun hf i x => ?_, fun hf w hw => ?_⟩
  · have h := congrArg (fun f : AddMonoidAlgebra ℂ Λ => f.coeff x)
      (hf ((rootDatum G).reflection (FurtherNotions.QuantumGroup.CartanDatum.simpleIndex G.cartan i))⁻¹
        (inv_mem (Subgroup.subset_closure ⟨_, rfl⟩)))
    rw [AddMonoidAlgebra.coeff_domCongr] at h
    exact (congrArg f.coeff (rootDatum_reflection_simpleIndex i x).symm).trans h
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  have h1 (k) (hk : k ∈ (base G).support) (x) :
      f.coeff ((rootDatum G).reflection k x) = f.coeff x := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hk
    rw [← hf j x]
    exact congrArg f.coeff (rootDatum_reflection_simpleIndex j x)
  have h2 (k) (x) : f.coeff ((rootDatum G).reflection k x) = f.coeff x := by
    induction k using (base G).induction_reflect generalizing x with
    | h₀ i h =>
      rw [RootPairing.reflection_reflectionPerm]
      exact (h _).trans ((h _).trans (h x))
    | h₁ i hi => exact h1 i hi x
    | h₂ i j h hj =>
      rw [RootPairing.reflection_reflectionPerm]
      exact (h1 j hj _).trans ((h _).trans (h1 j hj x))
  have h3 {w : Λ ≃ₗ[ℤ] Λ} (hw : w ∈ Subgroup.closure (Set.range (rootDatum G).reflection))
      (x : Λ) : f.coeff (w x) = f.coeff x := by
    induction hw using Subgroup.closure_induction generalizing x with
    | mem w hw =>
      obtain ⟨k, rfl⟩ := hw
      exact h2 k x
    | one => rfl
    | mul w w' _ _ h h' => exact (h _).trans (h' x)
    | inv w _ h => exact (h _).symm.trans (by rw [show w (w⁻¹ x) = x from w.apply_symm_apply x])
  ext x
  rw [AddMonoidAlgebra.coeff_domCongr]
  exact h3 (inv_mem hw) x

/-- **Characters are invariant under the Weyl group.** -/
theorem repCharacter_mem_torusInvariants (V : FreeLusztigRep G ℂ q) : repCharacter V ∈
    torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection)) :=
  mem_torusInvariants_iff.2 fun i x => congrArg Nat.cast (finrank_weight_reflection V i x)

end StatementNotions.GenusOne

end
