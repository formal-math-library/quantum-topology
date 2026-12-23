/-
The simply connected quantum group at a root of unity and the specialised form.
-/
import Canon.Lemmas.FurtherTheorems.PointedHopf.PresentedForm
import Canon.Lemmas.QuantumGroup.DCK.SimplyConnected
import Canon.Lemmas.RootSystem.CartanDet

/-!
# The simply connected quantum group at a root of unity

At a root of unity `ζ` of odd order `l > 3` prime to the symmetrizers the simply connected quantum
group at the parameter `ζ`, with the generators `E_i`, `F_i`, `K_λ` and the quantum Serre relations,
is the specialisation at `ζ` of its De Concini–Kac form.

## Main definitions

* `QuantumGroup.Uq.simplyConnectedSpecialization.ofPresented`: the map.

## Main results

* `QuantumGroup.Uq.simplyConnectedSpecialization.ofPresented_bijective`: it is bijective.
-/

noncomputable section

namespace QuantumGroup.Uq.simplyConnectedSpecialization

variable {I : Type*} {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}
  (hζ' : ∀ i n, 0 < n → n ≤ C.d i → ζ ^ (2 * n) ≠ 1)

/-- The map of the presented simply connected quantum group at `ζ` to the specialised form. -/
def ofPresented (hζ : IsGoodValue C ζ) :
    C.simplyConnectedQuantumGroup k ζ →ₐ[k] simplyConnectedSpecialization k C ζ hζ' :=
  let φ := (ofAdjoint k C ζ hζ').comp (specHom hζ)
  have hE : ∀ i, φ (Uq.E k ζ _ i) = E k C ζ hζ' i := fun i => by simp [φ, specHom_E]
  have hF : ∀ i, φ (Uq.F k ζ _ i) = F k C ζ hζ' i := fun i => by simp [φ, specHom_F]
  Uq.lift (E k C ζ hζ') (F k C ζ hζ') (K k C ζ hζ') (K_relations k C ζ hζ').1
    (K_relations k C ζ hζ').2 (K_mul_E k C ζ hζ') (K_mul_F k C ζ hζ')
    (fun i => by
      rw [eq_inv_smul_iff₀ (hζ.sub_inv_ne_zero i)]
      exact (E_mul_F_sub k C ζ hζ' i).symm)
    (fun i j hij => by rw [← hE, ← hF, ← map_mul, ← map_mul, Uq.E_mul_F_comm hij])
    (fun i j hij => by rw [← hE, ← hE, ← map_qSerre, Uq.qSerre_E hij, map_zero])
    (fun i j hij => by rw [← hF, ← hF, ← map_qSerre, Uq.qSerre_F hij, map_zero])

variable (hζ : IsGoodValue C ζ)

/-- `E_i` goes to `E_i`. -/
@[simp]
theorem ofPresented_E (i : I) : ofPresented hζ' hζ (Uq.E k ζ _ i) = E k C ζ hζ' i := by
  rw [ofPresented, Uq.lift_E]

/-- `F_i` goes to `F_i`. -/
@[simp]
theorem ofPresented_F (i : I) : ofPresented hζ' hζ (Uq.F k ζ _ i) = F k C ζ hζ' i := by
  rw [ofPresented, Uq.lift_F]

/-- `K_λ` goes to `K_λ`. -/
@[simp]
theorem ofPresented_K (x : I → ℤ) : ofPresented hζ' hζ (Uq.K k ζ _ x) = K k C ζ hζ' x := by
  rw [ofPresented, Uq.lift_K]

/-- On the quantum group of the root lattice the map is that to its specialised form. -/
theorem ofPresented_ofRootLattice (x : Uq k ζ (RootDatum.rootLattice C)) :
    ofPresented hζ' hζ (ofRootLattice ζ C.weightDatum x) = ofAdjoint k C ζ hζ' (specHom hζ x) := by
  refine DFunLike.congr_fun (f := (ofPresented hζ' hζ).comp (ofRootLattice ζ C.weightDatum))
    (g := (ofAdjoint k C ζ hζ').comp (specHom hζ)) ?_ x
  apply Uq.hom_ext
  · intro i
    simp [specHom_E]
  · intro i
    simp [specHom_F]
  · intro μ
    simp [specHom_K]

/-- The map is surjective. -/
theorem ofPresented_surjective : Function.Surjective (ofPresented hζ' hζ) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_eq_top, Algebra.adjoin_le_iff]
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨x, rfl⟩)
  exacts [⟨_, ofPresented_E hζ' hζ i⟩, ⟨_, ofPresented_F hζ' hζ i⟩, ⟨_, ofPresented_K hζ' hζ x⟩]

/-- The simply connected quantum group is the sum over the classes of weights modulo roots of the
products `x K_λ`, for one `λ` of the class and `x` in the quantum group of the root lattice. -/
theorem exists_eq_sum_ofRootLattice_mul_K (x : C.simplyConnectedQuantumGroup k ζ) :
    ∃ y : ((I → ℤ) ⧸ (rootSum C.weightDatum).range) →₀ Uq k ζ (RootDatum.rootLattice C),
      x = y.sum fun c z => ofRootLattice ζ C.weightDatum z * Uq.K k ζ C.weightDatum c.out := by
  let R := C.weightDatum
  let L : (((I → ℤ) ⧸ (rootSum R).range) →₀ Uq k ζ (RootDatum.rootLattice C)) →ₗ[k] Uq k ζ R :=
    Finsupp.lsum k fun c => (LinearMap.mulRight k (Uq.K k ζ R c.out)).comp
      (ofRootLattice ζ R).toLinearMap
  have hmem : ∀ z (lam : I → ℤ), ofRootLattice ζ R z * Uq.K k ζ R lam ∈ LinearMap.range L := by
    intro z lam
    obtain ⟨μ, hμ⟩ := QuotientAddGroup.eq.mp
      (QuotientAddGroup.out_eq' (lam : (I → ℤ) ⧸ (rootSum R).range))
    refine ⟨Finsupp.single lam (z * Uq.K k ζ _ μ), (Finsupp.lsum_single _ _ _ _).trans ?_⟩
    change ofRootLattice ζ R (z * Uq.K k ζ _ μ) * Uq.K k ζ R (Quotient.out _) = _
    rw [map_mul, ofRootLattice_K, mul_assoc, Uq.K_mul_K, hμ]
    congr 2
    abel
  have hgen : ∀ u, (∀ z (lam : I → ℤ), ofRootLattice ζ R z * Uq.K k ζ R lam * u ∈
      LinearMap.range L) → ∀ y ∈ LinearMap.range L, y * u ∈ LinearMap.range L := by
    rintro u hu _ ⟨y, rfl⟩
    rw [Finsupp.lsum_apply, Finsupp.sum, Finset.sum_mul]
    exact sum_mem fun c _ => hu (y c) c.out
  have key : ∀ u, ∀ y ∈ LinearMap.range L, y * u ∈ LinearMap.range L := by
    intro u
    refine Uq.induction_on (P := fun u => ∀ y ∈ LinearMap.range L, y * u ∈ LinearMap.range L) u
      (fun r y hy => ?_) (fun i => hgen _ fun z lam => ?_) (fun i => hgen _ fun z lam => ?_)
      (fun μ => hgen _ fun z lam => ?_) (fun u v hu hv y hy => ?_) (fun u v hu hv y hy => ?_)
    · rw [← Algebra.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ r hy
    · rw [mul_assoc, Uq.K_mul_E, mul_smul_comm, ← mul_assoc, ← ofRootLattice_E, ← map_mul]
      exact Submodule.smul_mem _ _ (hmem _ lam)
    · rw [mul_assoc, Uq.K_mul_F, mul_smul_comm, ← mul_assoc, ← ofRootLattice_F, ← map_mul]
      exact Submodule.smul_mem _ _ (hmem _ lam)
    · rw [mul_assoc, Uq.K_mul_K]
      exact hmem z _
    · rw [mul_add]
      exact add_mem (hu y hy) (hv y hy)
    · rw [← mul_assoc]
      exact hv _ (hu y hy)
  have h1 := hmem 1 0
  rw [map_one, Uq.K_zero, mul_one] at h1
  obtain ⟨y, hy⟩ := key x 1 h1
  exact ⟨y, ((one_mul x).symm.trans hy.symm).trans (Finsupp.lsum_apply _ _ _)⟩

/-- **The simply connected quantum group at `ζ` is the specialised form.** -/
theorem ofPresented_bijective [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) {l : ℕ}
    (hl : 3 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) :
    Function.Bijective (ofPresented hζ'
      (isGoodValue_of_isPrimitiveRoot hC (by omega) hodd hd hζ)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, ofPresented_surjective _ _⟩
  obtain ⟨y, rfl⟩ := exists_eq_sum_ofRootLattice_mul_K x
  have h := eq_zero_of_sum_ofAdjoint_mul_K_eq_zero (k := k) (ζ := ζ)
    (rootSum_weightLattice_injective_of_det_ne_zero C hC.det_cartan_pos.ne') y.support
    (fun c => c.out) (fun c _ c' _ h => by
      rw [← QuotientAddGroup.out_eq' c, ← QuotientAddGroup.out_eq' c']
      exact QuotientAddGroup.eq_iff_sub_mem.mpr h)
    (fun c => specHom (isGoodValue_of_isPrimitiveRoot hC (by omega) hodd hd hζ) (y c)) (by
      rw [Finsupp.sum, map_sum] at hx
      refine (Finset.sum_congr rfl fun c _ => ?_).trans hx
      rw [map_mul, ofPresented_ofRootLattice, ofPresented_K])
  refine Finset.sum_eq_zero fun c hc => ?_
  have h1 := (FurtherTheorems.PointedHopf.specHom_bijective_of_isPrimitiveRoot hC (by omega) hodd hd hζ
    (fun e => by omega)).injective ((h c hc).trans (map_zero _).symm)
  change ofRootLattice ζ C.weightDatum (y c) * _ = 0
  rw [h1, map_zero, zero_mul]

end QuantumGroup.Uq.simplyConnectedSpecialization

end
