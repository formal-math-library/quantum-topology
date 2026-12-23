/-
Properties of the torsion of acyclic based chain complexes; complexes concentrated in two degrees.
-/
import Canon.Lemmas.Torsion.Unique
import Canon.Torsion.Acyclic

/-!
# The torsion of acyclic based chain complexes

* The torsion `Torsion.acyclicTorsion` of an acyclic complex: vanishing, change of bases.
* A complex concentrated in degrees `0` and `1`: the inverse of the determinant of the
  differential.
-/

/-!
## The torsion of an acyclic based chain complex

* `Torsion.acyclicTorsion_eq_torsion`: for an acyclic complex it is the torsion for any empty
  bases of the homology; `Torsion.acyclicTorsion_of_not_acyclic`: it is `0` otherwise;
* `Torsion.acyclicTorsion_eq_zero_iff`: for a bounded complex it vanishes exactly when the
  complex is not acyclic;
* `Torsion.acyclicTorsion_chain_basis_change`: the effect of a change of the chain bases.
-/

section Acyclic

namespace Torsion

open CategoryTheory

universe u v

variable {F : Type u} [Field F] {C : ChainComplex (ModuleCat.{v} F) ℕ} {n : ℕ → ℕ}

/-- The torsion of a complex that is not acyclic is set to `0`. -/
theorem acyclicTorsion_of_not_acyclic (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (hC : ¬ C.Acyclic) : acyclicTorsion C c = 0 := by
  unfold acyclicTorsion
  rw [dif_neg hC]

/-- The torsion of an acyclic complex is the torsion for any empty bases of the homology. -/
theorem acyclicTorsion_eq_torsion (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (h : ∀ i, Module.Basis (Fin 0) F (C.homology i)) : acyclicTorsion C c = torsion C c h := by
  unfold acyclicTorsion
  rw [dif_pos (acyclic_of_basis C h),
    emptyBasis_eq C (emptyHomologyBasis C (acyclic_of_basis C h)) h]

/-- The torsion of a complex that vanishes above degree `m` is zero exactly when the complex is
not acyclic. -/
theorem acyclicTorsion_eq_zero_iff (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (m : ℕ)
    (hm : ∀ i, m < i → n i = 0) : acyclicTorsion C c = 0 ↔ ¬ C.Acyclic := by
  constructor
  · intro h0 hC
    rw [acyclicTorsion_eq_torsion c (emptyHomologyBasis C hC)] at h0
    exact torsion_ne_zero C c _ m hm h0
  · exact acyclicTorsion_of_not_acyclic c

/-- **Change of the chain bases.** Replacing the bases `c_i` of the chain spaces by bases `c'_i`
multiplies the torsion of a complex that vanishes above degree `m` by
`∏_i [c_i / c'_i]^{(-1)^{i+1}}`. -/
theorem acyclicTorsion_chain_basis_change (c c' : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (m : ℕ) (hm : ∀ i, m < i → n i = 0) :
    acyclicTorsion C c' =
      (∏ i ∈ Finset.range (m + 1), (c' i).det (c i) ^ ((-1 : ℤ) ^ (i + 1))) *
        acyclicTorsion C c := by
  by_cases hC : C.Acyclic
  · rw [acyclicTorsion_eq_torsion c' (emptyHomologyBasis C hC),
      acyclicTorsion_eq_torsion c (emptyHomologyBasis C hC),
      torsion_chain_basis_change C c c' _ m hm]
  · rw [acyclicTorsion_of_not_acyclic c' hC, acyclicTorsion_of_not_acyclic c hC, mul_zero]

end Torsion

end Acyclic

/-!
## The torsion of a two-term complex

For a based chain complex `C` over a field that vanishes above degree `1`,
`Torsion.acyclicTorsion_twoTerm` computes the torsion: it is the inverse of the determinant of
the matrix of `∂ : C_1 → C_0` in the given bases, and `0` if this matrix is not square or not
invertible.
-/

section TwoTerm

namespace Torsion

open CategoryTheory

universe u v

variable {F : Type u} [Field F]

/-- The determinant `[v / c]` only depends on the sequence `v`, not on the way its length is
written. -/
theorem bracket_congr {V : Type v} [AddCommGroup V] [Module F V] {n N N' : ℕ}
    (c : Module.Basis (Fin n) F V) (v : Fin N → V) (w : Fin N' → V) (hN : N = N')
    (hvw : ∀ x, v x = w (Fin.cast hN x)) : bracket c v = bracket c w := by
  subst hN
  have : v = w := funext hvw
  rw [this]

namespace TwoTerm

variable (C : ChainComplex (ModuleCat.{v} F) ℕ) {n : ℕ → ℕ}
  (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))

/-- The lengths `(0, N, 0, 0, …)` of the auxiliary sequences of a two-term complex. -/
def rank (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => N
  | _ + 2 => 0

/-- The auxiliary sequences of a two-term complex: `b_1` is the given basis of `C_1`. -/
noncomputable def b : ∀ i, Fin (rank (n 1) i) → C.X i
  | 0 => Fin.elim0
  | 1 => fun j => c 1 j
  | _ + 2 => Fin.elim0

variable {C}

/-- A chain space with an empty basis is zero. -/
theorem subsingleton_X (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (hn : ∀ i, 2 ≤ i → n i = 0) (i : ℕ) (hi : 2 ≤ i) : Subsingleton (C.X i) := by
  have hempty : IsEmpty (Fin (n i)) := by rw [hn i hi]; infer_instance
  exact (c i).repr.injective.subsingleton

/-- A two-term complex with bijective differential is acyclic. -/
theorem acyclic_of_bijective (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (hn : ∀ i, 2 ≤ i → n i = 0) (hbij : Function.Bijective (C.d 1 0).hom) : C.Acyclic := by
  apply acyclic_of_subsingleton_homology
  intro i
  have hzero : ∀ ξ : C.homology i, ξ = 0 := by
    intro ξ
    obtain ⟨y, rfl⟩ := homologyπ_surjective C i ξ
    rw [homologyπ_eq_zero_iff]
    match i, y with
    | 0, y =>
      obtain ⟨x, hx⟩ := hbij.2 ((C.iCycles 0).hom y)
      exact ⟨x, hx⟩
    | 1, y =>
      have h0 : (C.iCycles 1).hom y = 0 :=
        hbij.1 ((d_iCycles_apply C 1 0 y).trans (map_zero _).symm)
      rw [h0]
      exact zero_mem _
    | i + 2, y =>
      have hsub := subsingleton_X c hn (i + 2) (by omega)
      rw [Subsingleton.elim ((C.iCycles (i + 2)).hom y) 0]
      exact zero_mem _
  exact ⟨fun ξ η => (hzero ξ).trans (hzero η).symm⟩

/-- The differential of an acyclic two-term complex is bijective. -/
theorem bijective_of_acyclic (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i))
    (hn : ∀ i, 2 ≤ i → n i = 0) (hC : C.Acyclic) : Function.Bijective (C.d 1 0).hom := by
  have hsub := subsingleton_homology_of_acyclic C hC
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨y, rfl⟩ := exists_cycle_of_d_eq_zero C 0 x hx
    have hy : (C.homologyπ 1).hom y = 0 := (hsub 1).elim _ _
    obtain ⟨w, hw⟩ := (homologyπ_eq_zero_iff C 1 y).1 hy
    have hsub2 := subsingleton_X c hn 2 (le_refl 2)
    rw [← hw, Subsingleton.elim w 0, map_zero]
  · intro x
    obtain ⟨y, rfl⟩ := exists_cycle_zero C x
    have hy : (C.homologyπ 0).hom y = 0 := (hsub 0).elim _ _
    exact (homologyπ_eq_zero_iff C 0 y).1 hy

/-- For a two-term complex with bijective differential, the basis of `C_1` gives auxiliary
choices. -/
theorem isSplitting (hn : ∀ i, 2 ≤ i → n i = 0) (hbij : Function.Bijective (C.d 1 0).hom)
    (h : ∀ i, Module.Basis (Fin 0) F (C.homology i)) :
    IsSplitting C h (b C c) (fun _ j => j.elim0) := by
  refine ⟨rfl, fun i => ?_, fun i => ?_, fun i j => j.elim0⟩
  · match i with
    | 0 =>
      exact (c 1).linearIndependent.map' (C.d 1 0).hom (LinearMap.ker_eq_bot.2 hbij.1)
    | i + 1 =>
      have hempty : IsEmpty (Fin (rank (n 1) (i + 1 + 1))) := (inferInstance : IsEmpty (Fin 0))
      exact linearIndependent_empty_type
  · match i with
    | 0 =>
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ Submodule.span F (Set.range (c 1)) := by
        rw [(c 1).span_eq]; trivial
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact Submodule.subset_span ⟨j, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    | i + 1 =>
      rintro _ ⟨x, rfl⟩
      have hsub := subsingleton_X c hn (i + 1 + 1) (by omega)
      rw [Subsingleton.elim x 0, map_zero]
      exact zero_mem _

/-- The determinant in degree `0` for the auxiliary choices of a two-term complex. -/
theorem bracket_zero :
    bracket (c 0) (juxtaposed C (b C c) (fun _ j => j.elim0) 1 0) =
      bracket (c 0) (fun j => (C.d 1 0).hom (c 1 j)) := by
  refine bracket_congr (c 0) _ _ rfl fun x => ?_
  unfold juxtaposed boundarySeq
  exact (Fin.append_left _ _ (Fin.castAdd 0 x)).trans (Fin.append_left _ _ x)

/-- The determinant in degree `1` for the auxiliary choices of a two-term complex. -/
theorem bracket_one :
    bracket (c 1) (juxtaposed C (b C c) (fun _ j => j.elim0) 2 1) = 1 := by
  have h1 : bracket (c 1) (juxtaposed C (b C c) (fun _ j => j.elim0) 2 1) =
      bracket (c 1) (c 1) := by
    refine bracket_congr (c 1) _ _ (by change 0 + 0 + n 1 = n 1; omega) fun x => ?_
    unfold juxtaposed boundarySeq
    induction x using Fin.addCases with
    | left x => exact x.elim0
    | right x =>
      rw [Fin.append_right]
      exact congrArg (c 1) (Fin.ext (by simp [rank]; rfl))
  rw [h1]
  unfold bracket
  rw [dif_pos rfl]
  exact (c 1).det_self

end TwoTerm

/-- **The torsion of a two-term complex.** If the based chain complex `C` vanishes above degree
`1`, its torsion is the inverse of the determinant of the matrix of `∂ : C_1 → C_0` in the given
bases; it is `0` if this matrix is not square or not invertible. -/
theorem acyclicTorsion_twoTerm (C : ChainComplex (ModuleCat.{v} F) ℕ) {n : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (hn : ∀ i, 2 ≤ i → n i = 0) :
    acyclicTorsion C c = (bracket (c 0) (fun j => (C.d 1 0).hom (c 1 j)))⁻¹ := by
  have hm : ∀ i, 1 < i → n i = 0 := fun i hi => hn i hi
  by_cases hC : C.Acyclic
  · have hbij := TwoTerm.bijective_of_acyclic c hn hC
    have hs := TwoTerm.isSplitting c hn hbij (emptyHomologyBasis C hC)
    rw [acyclicTorsion_eq_torsion c (emptyHomologyBasis C hC), torsion_eq_prod hs c 1 hm,
      Finset.prod_range_succ, Finset.prod_range_one, TwoTerm.bracket_zero, TwoTerm.bracket_one]
    norm_num
  · rw [acyclicTorsion_of_not_acyclic c hC]
    by_contra hne
    apply hC
    have hbr : bracket (c 0) (fun j => (C.d 1 0).hom (c 1 j)) ≠ 0 := by
      intro h0
      rw [h0, inv_zero] at hne
      exact hne rfl
    unfold bracket at hbr
    by_cases hN : n 0 = n 1
    · rw [dif_pos hN] at hbr
      have hbasis := ((c 0).is_basis_iff_det).2 (isUnit_iff_ne_zero.2 hbr)
      apply TwoTerm.acyclic_of_bijective c hn
      constructor
      · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro x hx
        rw [← (c 1).sum_repr x, map_sum] at hx
        simp only [map_smul] at hx
        have hli := Fintype.linearIndependent_iff.1 hbasis.1
          (fun j => (c 1).repr x (Fin.cast hN j)) (by
            rw [← hx]
            exact Fintype.sum_equiv (finCongr hN) _ _ fun j => rfl)
        have hzero : (c 1).repr x = 0 := by
          ext j
          have := hli (Fin.cast hN.symm j)
          simpa using this
        rw [← (c 1).sum_repr x, hzero]
        simp
      · intro y
        have hy : y ∈ Submodule.span F
            (Set.range ((fun j => (C.d 1 0).hom (c 1 j)) ∘ Fin.cast hN)) := by
          rw [hbasis.2]; trivial
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨j, rfl⟩ := hy
          exact ⟨_, rfl⟩
        | zero => exact ⟨0, map_zero _⟩
        | add y₁ y₂ _ _ h₁ h₂ =>
          obtain ⟨x₁, rfl⟩ := h₁
          obtain ⟨x₂, rfl⟩ := h₂
          exact ⟨x₁ + x₂, map_add _ _ _⟩
        | smul a y _ hy =>
          obtain ⟨x, rfl⟩ := hy
          exact ⟨a • x, map_smul _ _ _⟩
    · rw [dif_neg hN] at hbr
      exact absurd rfl hbr

/-- **The torsion of a two-term complex**, for chain spaces of the same dimension: the inverse of
the determinant of the images under `∂` of the basis of `C_1`, in the basis of `C_0`. -/
theorem acyclicTorsion_eq_inv_det (C : ChainComplex (ModuleCat.{v} F) ℕ) {n : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) (hn : ∀ i, 2 ≤ i → n i = 0) (e : n 0 = n 1) :
    acyclicTorsion C c = ((c 0).det (fun j => (C.d 1 0).hom (c 1 (Fin.cast e j))))⁻¹ := by
  rw [acyclicTorsion_twoTerm C c hn]
  unfold bracket
  rw [dif_pos e]
  rfl

end Torsion

end TwoTerm
