/-
Automorphisms of the specialised form of a lattice datum that characters of the lattice give.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeDecomposition
import Canon.Lemmas.QuantumGroup.PBW.Rescaling

/-!
# Characters of the lattice and the specialised form

A character `ε` of the lattice with values `±1` at the simple roots acts on the quantum group by
`E_i ↦ ε(α_i) E_i`, `F_i ↦ F_i` and `K_x ↦ ε(x) K_x`.

## Main results

* `Uq.latticeSpecialization.exists_algHom_character`: the action on the specialised form.
* `Uq.latticeSpecialization.adjoin_eq_top`: the generators of the specialised form.
-/

noncomputable section

open Multiplicative

namespace QuantumGroup.Uq

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
  {R : LatticeDatum C Λ}

/-- A character of the lattice with values `±1` at the simple roots acts on the quantum group. -/
theorem exists_algHom_character {q : kˣ} (ε : Multiplicative Λ →* kˣ)
    (hε : ∀ i, ε (ofAdd (R.root i)) ^ 2 = 1) :
    ∃ Ψ : Uq k q R →ₐ[k] Uq k q R,
      (∀ i, Ψ (E k q R i) = (ε (ofAdd (R.root i)) : k) • E k q R i) ∧
      (∀ i, Ψ (F k q R i) = F k q R i) ∧
      ∀ x, Ψ (K k q R x) = (ε (ofAdd x) : k) • K k q R x := by
  refine ⟨lift (fun i => (ε (ofAdd (R.root i)) : k) • E k q R i) (F k q R)
    (fun x => (ε (ofAdd x) : k) • K k q R x)
    (by rw [ofAdd_zero, map_one, K_zero, Units.val_one, one_smul])
    (fun x y => by rw [smul_mul_smul_comm, K_mul_K, ofAdd_add, map_mul, Units.val_mul])
    (fun μ i => ?_) (fun μ i => ?_) (fun i => ?_) (fun i j hij => ?_) (fun i j hij => ?_)
    (fun i j hij => qSerre_F hij), fun i => lift_E .., fun i => lift_F .., fun x => lift_K ..⟩
  · rw [smul_mul_smul_comm, K_mul_E, smul_mul_smul_comm, mul_comm, smul_comm]
  · rw [smul_mul_assoc, K_mul_F, mul_smul_comm, smul_comm]
  · have h : ε (ofAdd (-R.root i)) = ε (ofAdd (R.root i)) := by
      rw [ofAdd_neg, map_inv, inv_eq_iff_mul_eq_one, ← sq, hε]
    rw [h, smul_mul_assoc, mul_smul_comm, ← smul_sub, E_mul_F_sub, ← smul_sub, smul_comm]
  · rw [smul_mul_assoc, mul_smul_comm, E_mul_F_comm hij]
  · rw [qSerre_smul_smul, qSerre_E hij, smul_zero]

namespace latticeSpecialization

variable {ζ : kˣ}

/-- A character of the lattice with values `±1` at the simple roots acts on the specialised form. -/
theorem exists_algHom_character (ε : Multiplicative Λ →* kˣ)
    (hε : ∀ i, ε (ofAdd (R.root i)) ^ 2 = 1) :
    ∃ Ψ : latticeSpecialization k R ζ →ₐ[k] latticeSpecialization k R ζ,
      (∀ i, Ψ (E k R ζ i) = (ε (ofAdd (R.root i)) : k) • E k R ζ i) ∧
      (∀ i, Ψ (F k R ζ i) = F k R ζ i) ∧ ∀ x, Ψ (K k R ζ x) = (ε (ofAdd x) : k) • K k R ζ x := by
  obtain ⟨Ψ, hE, hF, hK⟩ := Uq.exists_algHom_character (R := R) (q := genericParameter k)
    ((Units.map (algebraMap k (RatFunc k) : k →* RatFunc k)).comp ε) fun i => by
      rw [MonoidHom.comp_apply, ← map_pow, hε, map_one]
  have hc (c : k) (x : Uq (RatFunc k) (genericParameter k) R) :
      algebraMap k (RatFunc k) c • x = c • x := algebraMap_smul _ _ _
  simp only [MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_coe, hc] at hE hK
  have hmem {x : Uq (RatFunc k) (genericParameter k) R} (hx : x ∈ deConciniKacFormBase k R) :
      Ψ x ∈ deConciniKacFormBase k R := by
    rw [Subalgebra.mem_restrictScalars] at hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩
      · rw [hE]
        exact Subalgebra.smul_mem _ (E_mem_deConciniKacFormBase k R i) _
      · rw [hF]
        exact F_mem_deConciniKacFormBase k R i
      · rw [hK]
        exact Subalgebra.smul_mem _ (K_mem_deConciniKacFormBase k R μ) _
    | algebraMap r =>
      rw [IsScalarTower.algebraMap_apply (laurentSubalgebra k k) (RatFunc k), AlgHom.commutes]
      exact (deConciniKacForm k k R).algebraMap_mem r
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
  let Φ : deConciniKacFormBase k R →ₐ[k] deConciniKacFormBase k R :=
    ((Ψ.restrictScalars k).comp (deConciniKacFormBase k R).val).codRestrict _ fun x => hmem x.2
  refine ⟨RingQuot.liftAlgHom k ⟨(mk k R ζ).comp Φ, fun {u w} huw => ?_⟩, fun i => ?_, fun i => ?_,
    fun x => ?_⟩
  · obtain ⟨rfl, rfl⟩ := huw
    rw [AlgHom.comp_apply, AlgHom.commutes, ← mk_parameter]
    exact congrArg (mk k R ζ) (Subtype.ext (Ψ.commutes RatFunc.X))
  · refine (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans ?_
    exact (congrArg (mk k R ζ) (Subtype.ext (hE i))).trans (map_smul (mk k R ζ) _ _)
  · refine (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans ?_
    exact congrArg (mk k R ζ) (Subtype.ext (hF i))
  · refine (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans ?_
    exact (congrArg (mk k R ζ) (Subtype.ext (hK x))).trans (map_smul (mk k R ζ) _ _)

/-- The classes of the generators generate the specialised form. -/
theorem adjoin_eq_top : Algebra.adjoin k (Set.range (E k R ζ) ∪ Set.range (F k R ζ) ∪
    Set.range (K k R ζ)) = ⊤ := by
  set S := Algebra.adjoin k (Set.range (E k R ζ) ∪ Set.range (F k R ζ) ∪ Set.range (K k R ζ))
  let s : laurentSubalgebra k k →ₐ[k] deConciniKacFormBase k R :=
    { (algebraMap (laurentSubalgebra k k) (deConciniKacForm k k R)) with commutes' := fun _ => rfl }
  have hs (r) : mk k R ζ (s r) ∈ S := by
    obtain ⟨r, hr⟩ := r
    have hv : mk k R ζ (s ⟨RatFunc.X, Algebra.subset_adjoin (Set.mem_insert _ _)⟩) =
      algebraMap k _ (ζ : k) := mk_parameter
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      obtain rfl | rfl := hr
      · exact hv ▸ S.algebraMap_mem _
      · have h : mk k R ζ (s ⟨_, Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩) =
            algebraMap k _ ((ζ⁻¹ : kˣ) : k) := by
          refine (ζ.isUnit.map (algebraMap k (latticeSpecialization k R ζ))).mul_left_cancel ?_
          rw [← map_mul, ← hv, Units.mul_inv, map_one, ← map_mul, ← map_mul, ← map_one (mk k R ζ),
            ← map_one s]
          exact congrArg (fun r => mk k R ζ (s r))
            (Subtype.ext (Units.mul_inv (genericParameter k)))
        exact h ▸ S.algebraMap_mem _
    | algebraMap c => exact (((mk k R ζ).comp s).commutes c) ▸ S.algebraMap_mem c
    | add a b ha hb iha ihb => exact (map_add ((mk k R ζ).comp s) ⟨a, ha⟩ ⟨b, hb⟩) ▸ add_mem iha ihb
    | mul a b ha hb iha ihb => exact (map_mul ((mk k R ζ).comp s) ⟨a, ha⟩ ⟨b, hb⟩) ▸ mul_mem iha ihb
  refine eq_top_iff.2 fun z hz => ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := mk_surjective z
  clear hz
  rw [Subalgebra.mem_restrictScalars] at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩
    · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)
  | algebraMap r => exact hs r
  | add y z hy hz iy iz => exact (map_add (mk k R ζ) ⟨y, hy⟩ ⟨z, hz⟩) ▸ add_mem (iy hy) (iz hz)
  | mul y z hy hz iy iz => exact (map_mul (mk k R ζ) ⟨y, hy⟩ ⟨z, hz⟩) ▸ mul_mem (iy hy) (iz hz)

end latticeSpecialization

end QuantumGroup.Uq

end
