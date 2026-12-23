/-
Sums of highest weight modules: a single colour, and the module of dimension two of quantum sl₂.
-/
import Canon.QuantumInvariant.LinkValue
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Lemmas.QuantumGroup.WeylModule
import Canon.Lemmas.QuantumGroup.WeightModule
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Sums of highest weight modules

* `QuantumGroup.isHighestWeightSum_const_iff_isSimpleModule`: a sum with a single colour `μ`
  (`QuantumInvariant.IsLinkValue.IsHighestWeightSum` with a constant colouring) is the same as a
  simple module that is a highest weight module of highest weight `C.weight μ`.
* `QuantumGroup.isHighestWeightSum_weylRep_one`: the module of dimension `2` of quantum `sl₂` is
  the irreducible module of highest weight `1`.
* `QuantumGroup.isHighestWeightSum_of_map_K_eq_one` and its companion: a module of dimension `1`
  with trivial action is the module of highest weight `0`; two copies with one colour are not a
  sum of highest weight modules.
* `QuantumGroup.zpow_eq_one_of_isHighestWeightSum_typeA_one`: the weight of a singular vector of
  the module of dimension `2` of quantum `sl₂`.
-/

namespace QuantumGroup

open QuantumInvariant QuantumInvariant.IsLinkValue CartanDatum

section General

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ)

/-- A module of dimension `1` on which every `E_i` and `F_i` acts by zero and every `K_μ` by the
identity, the trivial module, is the irreducible module of highest weight `0`. -/
theorem isHighestWeightSum_of_map_K_eq_one
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin 1) (Fin 1) K)
    (hE : ∀ i, ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) = 0)
    (hK : ∀ μ, ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) μ) = 1) :
    IsHighestWeightSum C s ρ (fun _ => 0) := by
  refine ⟨fun u a b h => absurd rfl h, fun a => ⟨⟨fun _ => 1, ?_, fun b h => absurd rfl h, ?_, ?_⟩,
    ?_⟩⟩
  · exact fun h => one_ne_zero (congrFun h 0)
  · intro i
    simp [hK]
  · intro i
    simp [hE]
  · intro y hy _ t _
    have hy0 : y 0 ≠ 0 := fun h => hy (funext fun b => by rw [Subsingleton.elim b 0, h]; rfl)
    refine ⟨algebraMap K _ (t 0 / y 0), ?_⟩
    funext b
    rw [Subsingleton.elim b 0, AlgHom.commutes, Matrix.algebraMap_eq_diagonal,
      Matrix.mulVec_diagonal]
    simp [div_mul_cancel₀ _ hy0]

/-- Two copies of the trivial module with the same colour are not a sum of irreducible highest
weight modules, one for each colour: the block of the colour is not irreducible. -/
theorem not_isHighestWeightSum_of_map_K_eq_one_two
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin 2) (Fin 2) K)
    (hE : ∀ i, ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) = 0)
    (hF : ∀ i, ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) = 0)
    (hK : ∀ μ, ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) μ) = 1) :
    ¬ IsHighestWeightSum C s ρ (fun _ => 0) := by
  have hρ : ρ = trivialRep C s 2 :=
    Uq.hom_ext (fun i => by rw [hE, trivialRep_E]) (fun i => by rw [hF, trivialRep_F])
      (fun μ => by rw [hK, trivialRep_K])
  subst hρ
  intro h
  obtain ⟨u, hu⟩ := (h.2 0).2 ![1, 0] (fun h0 => one_ne_zero (congrFun h0 0))
    (fun b hb => absurd rfl hb) ![0, 1] (fun b hb => absurd rfl hb)
  have h1 := congrFun hu 1
  rw [trivialRep_apply, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  simp at h1

section Link

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (μ : I → ℤ)

/-- A sum with a single colour `μ` is the same as a simple module that is a highest weight
module of highest weight `C.weight μ`, for the module structure on column vectors given by the
matrices. -/
theorem isHighestWeightSum_const_iff_isSimpleModule :
    IsHighestWeightSum C s ρ (fun _ => μ) ↔
      IsSimpleModule (Uq K (s ^ C.index) (RootDatum.rootLattice C)) (RepModule (columnRep ρ)) ∧
        IsHighestWeightModule (s ^ C.index) (RootDatum.rootLattice C) (RepModule (columnRep ρ))
          (C.weight μ) := by
  have hwt : ∀ i, C.weight μ (Finsupp.single i 1) = (C.d i : ℤ) * μ i := fun i => by
    simp [CartanDatum.weight]
  constructor
  · intro h
    obtain ⟨⟨z, hz, -, hw, hsing⟩, hsimple⟩ := h.2 (Classical.arbitrary ι)
    have hgen : ∀ y : ι → K, y ≠ 0 → ∀ t : RepModule (columnRep ρ),
        ∃ u : Uq K (s ^ C.index) (RootDatum.rootLattice C),
          u • RepModule.of (columnRep ρ) y = t := by
      intro y hy t
      obtain ⟨u, hu⟩ := hsimple y hy (fun b hb => absurd rfl hb) ((RepModule.of _).symm t)
        (fun b hb => absurd rfl hb)
      refine ⟨u, ?_⟩
      rw [RepModule.smul_of, columnRep_apply, hu, LinearEquiv.apply_symm_apply]
    refine ⟨?_, RepModule.of _ z, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [isSimpleModule_iff_toSpanSingleton_surjective]
      refine ⟨⟨⟨RepModule.of _ z, 0, fun h0 => hz ((RepModule.of _).map_eq_zero_iff.mp h0)⟩⟩,
        fun m hm t => ?_⟩
      obtain ⟨u, hu⟩ := hgen ((RepModule.of _).symm m)
        (fun h0 => hm ((RepModule.of _).symm.map_eq_zero_iff.mp h0)) t
      exact ⟨u, by rwa [LinearEquiv.apply_symm_apply] at hu⟩
    · exact fun h0 => hz ((RepModule.of _).map_eq_zero_iff.mp h0)
    · rw [mem_weightSpace_rootLattice_iff]
      intro i
      rw [RepModule.smul_of, columnRep_apply, hw i, hwt i, map_smul]
    · intro i
      rw [RepModule.smul_of, columnRep_apply, hsing i, map_zero]
    · rw [eq_top_iff]
      intro t _
      obtain ⟨u, hu⟩ := hgen z hz t
      exact Submodule.mem_span_singleton.mpr ⟨u, hu⟩
  · rintro ⟨hsimple, v, ⟨hv0, hvw, hvE⟩, -⟩
    rw [isSimpleModule_iff_toSpanSingleton_surjective] at hsimple
    refine ⟨fun u a b h => absurd rfl h, fun a => ⟨⟨(RepModule.of (columnRep ρ)).symm v, ?_,
      fun b h => absurd rfl h, ?_, ?_⟩, ?_⟩⟩
    · exact fun h0 => hv0 ((RepModule.of _).symm.map_eq_zero_iff.mp h0)
    · intro i
      have h1 := (mem_weightSpace_rootLattice_iff.mp hvw) i
      rw [hwt i, RepModule.smul_def] at h1
      exact (columnRep_apply ρ _ ((RepModule.of (columnRep ρ)).symm v)).symm.trans h1
    · intro i
      have h1 := hvE i
      rw [RepModule.smul_def] at h1
      exact (columnRep_apply ρ _ ((RepModule.of (columnRep ρ)).symm v)).symm.trans h1
    · intro y hy _ t _
      obtain ⟨u, hu⟩ := hsimple.2 (RepModule.of (columnRep ρ) y)
        (fun h0 => hy ((RepModule.of _).map_eq_zero_iff.mp h0)) (RepModule.of _ t)
      refine ⟨u, ?_⟩
      have h1 : u • RepModule.of (columnRep ρ) y = RepModule.of _ t := hu
      rw [RepModule.smul_of, columnRep_apply] at h1
      exact (RepModule.of _).injective h1

end Link

end General

section Weyl

variable {K : Type*} [Field K] (s : Kˣ)
  (ρ : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K]
    Matrix (Fin 2) (Fin 2) K)

/-- For `s ^ 4 ≠ 1` the module of dimension `2` of quantum `sl₂` (the Cartan datum `A₁`, with
`v = s ^ 2`), with basis `e_0`, `e_1`, `E e_1 = e_0`, `F e_0 = e_1` and `K_μ e_0 = v ^ (μ 0) e_0`,
`K_μ e_1 = v ^ (-μ 0) e_1`, is the irreducible module of highest weight `1`. -/
theorem isHighestWeightSum_weylRep_one (hs : (s : K) ^ 4 ≠ 1) :
    IsHighestWeightSum (typeA 1) s (weylRep s 1 hs) (fun _ _ => 1) := by
  refine ⟨fun u a b h => absurd rfl h, fun a => ⟨⟨![1, 0], ?_, fun b h => absurd rfl h, ?_, ?_⟩,
    ?_⟩⟩
  · exact fun h => one_ne_zero (congrFun h 0)
  · intro i
    have hd : ((typeA 1).d i : ℤ) = 1 := rfl
    rw [weylRep_one_K, index_typeA_one, hd, Subsingleton.elim i 0]
    funext b
    fin_cases b <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro i
    rw [weylRep_one_E]
    funext b
    fin_cases b <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro y hy _ t _
    by_cases h1 : y 1 = 0
    · have h0 : y 0 ≠ 0 := fun h => hy (funext fun b => by fin_cases b <;> simp [h, h1])
      refine ⟨algebraMap K _ (t 0 / y 0) +
        (t 1 / y 0) • Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0, ?_⟩
      rw [map_add, map_smul, AlgHom.commutes, weylRep_one_F, Matrix.algebraMap_eq_diagonal]
      funext b
      fin_cases b <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal, h1,
          div_mul_cancel₀ _ h0]
    · refine ⟨(t 0 / y 1) • Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 +
        (t 1 / y 1) • (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 *
          Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0), ?_⟩
      rw [map_add, map_smul, map_smul, map_mul, weylRep_one_F, weylRep_one_E]
      funext b
      fin_cases b <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_mul_cancel₀ _ h1]

/-- In a module of quantum `sl₂` of dimension `2` with `E e_1 = e_0`, `E e_0 = 0` and
`K_μ e_0 = v ^ (μ 0) e_0`, a singular vector that is not zero is a multiple of `e_0`, and if it
has the weight `m` then `s ^ (2 * m - 2) = 1`. -/
theorem zpow_eq_one_of_isHighestWeightSum_typeA_one
    (hE : ρ (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 1; 0, 0])
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)])
    (m : ℤ) (h : IsHighestWeightSum (typeA 1) s ρ (fun _ _ => m)) : s ^ (2 * m - 2) = 1 := by
  obtain ⟨⟨z, hz, -, hw, hsing⟩, -⟩ := h.2 0
  have h1 : z 1 = 0 := by
    have := congrFun (hsing 0) 0
    rw [hE] at this
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have h0 : z 0 ≠ 0 := fun h0 => hz (funext fun b => by fin_cases b <;> simp [h0, h1])
  have hd : ((typeA 1).d 0 : ℤ) = 1 := rfl
  have key : ((s ^ (2 : ℤ) : Kˣ) : K) * z 0 = (((s ^ (2 : ℤ)) ^ m : Kˣ) : K) * z 0 := by
    have := congrFun (hw 0) 0
    rw [hK, index_typeA_one, hd] at this
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h1] using this
  have h3 : s ^ (2 : ℤ) = (s ^ (2 : ℤ)) ^ m := Units.ext (mul_right_cancel₀ h0 key)
  rw [zpow_sub, zpow_mul, ← h3, mul_inv_cancel]

end Weyl

end QuantumGroup
