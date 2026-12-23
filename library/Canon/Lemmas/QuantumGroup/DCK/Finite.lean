/-
The l-centre of the specialised form is central and the form is finite over it.
-/
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationChevalley
import Canon.Lemmas.QuantumGroup.DCK.Central
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Centrality of `Z₀` and finiteness over it

For a primitive `l`-th root of unity `ζ`, `l > 1` odd and prime to every `d_i`, and a longest word:

* `Uq.lCenter_le_center`: `Z₀` is central in `U_ζ`;
* `Uq.exists_specMonomial_eq_mul`: every PBW monomial is an element of `Z₀` times one with all
  exponents below `l`;
* `Uq.moduleFinite_lCenter`: `U_ζ` is a finite `Z₀`-module.
-/

noncomputable section

open Finsupp

namespace QuantumGroup

/-- In an ordered product of powers of elements with central `l`-th powers the exponents can be
reduced modulo `l`. -/
theorem exists_prod_pow_eq_mul_prod_mod {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (Z : Subalgebra k A) (hZ : Z ≤ Subalgebra.center k A) (l : ℕ) :
    ∀ {t : ℕ} (f : Fin t → A), (∀ r, f r ^ l ∈ Z) → ∀ a : Fin t → ℕ,
      ∃ z ∈ Z, (List.ofFn fun r => f r ^ a r).prod =
        z * (List.ofFn fun r => f r ^ (a r % l)).prod
  | 0, f, _, a => ⟨1, one_mem Z, by simp⟩
  | t + 1, f, hf, a => by
    obtain ⟨z, hz, e⟩ := exists_prod_pow_eq_mul_prod_mod Z hZ l (fun r => f r.succ)
      (fun r => hf r.succ) fun r => a r.succ
    have hc : ∀ y, z * y = y * z := fun y => ((Subalgebra.mem_center_iff.mp (hZ hz)) y).symm
    refine ⟨(f 0 ^ l) ^ (a 0 / l) * z, mul_mem (pow_mem (hf 0) _) hz, ?_⟩
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, e]
    conv_lhs => rw [← Nat.div_add_mod (a 0) l, pow_add, pow_mul]
    rw [mul_assoc, mul_assoc, ← mul_assoc _ z, ← hc, mul_assoc]

namespace Uq

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {k : Type v} [Field k] {C : CartanDatum I}
  {ζ : kˣ} {l : ℕ} {hC : C.IsFiniteType} (hl : 1 < l) (hodd : Odd l)
  (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)

omit [Fintype I] [DecidableEq I] in
/-- An automorphism carries central elements to central elements. -/
theorem foldr_mem_center {A : Type*} [Ring A] [Algebra k A] (T : I → A ≃ₐ[k] A) (u : List I)
    {x : A} (hx : x ∈ Subalgebra.center k A) :
    u.foldr (fun i y => T i y) x ∈ Subalgebra.center k A := by
  induction u with
  | nil => exact hx
  | cons i u ih =>
    rw [Subalgebra.mem_center_iff] at ih ⊢
    intro y
    rw [List.foldr_cons, ← (T i).apply_symm_apply y, ← map_mul, ← map_mul, ih]

omit [Fintype I] [DecidableEq I] in
/-- Iterated automorphisms commute with powers. -/
theorem foldr_pow {A : Type*} [Ring A] [Algebra k A] (T : I → A ≃ₐ[k] A) (u : List I) (x : A)
    (n : ℕ) : u.foldr (fun i y => T i y) (x ^ n) = u.foldr (fun i y => T i y) x ^ n := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.foldr_cons, List.foldr_cons, ih, map_pow]

variable (hC) in
include hC hl hodd hd hζ in
/-- **`Z₀` is central.** -/
theorem lCenter_le_center (w : List I) :
    deConciniKacSpecialization.lCenter k C ζ w l ≤
      Subalgebra.center k (deConciniKacSpecialization k C ζ) := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  have hsurj : ∀ x, (∀ y, x * y = y * x) →
      specHom hgood x ∈ Subalgebra.center k
        (deConciniKacSpecialization k C ζ) := fun x hx => by
    rw [Subalgebra.mem_center_iff]
    intro z
    obtain ⟨y, rfl⟩ := specHom_surjective hgood z
    rw [← map_mul, ← map_mul, hx]
  have hK : ∀ μ : I →₀ ℤ, (∃ ν, μ = (l : ℤ) • ν) →
      deConciniKacSpecialization.K k C ζ μ ∈ Subalgebra.center k
        (deConciniKacSpecialization k C ζ) := fun μ hμ => by
    rw [← specHom_K hgood]
    exact hsurj _ (K_mul_comm_of_dvd hζ hμ)
  refine Algebra.adjoin_le ?_
  rintro _ (((⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · change deConciniKacSpecialization.posRootVector k C ζ w r ^ l ∈ _
    rw [(specRootVector_eq_foldr hgood hC w r).1, ← foldr_pow]
    refine foldr_mem_center _ _ ?_
    rw [← specHom_E hgood, ← map_pow]
    exact hsurj _ (E_pow_mul_comm hC hl hodd hd hζ _)
  · change deConciniKacSpecialization.negRootVector k C ζ w r ^ l ∈ _
    rw [(specRootVector_eq_foldr hgood hC w r).2, ← foldr_pow]
    refine foldr_mem_center _ _ ?_
    rw [← specHom_F hgood, ← map_pow]
    exact hsurj _ (F_pow_mul_comm hC hl hodd hd hζ _)
  · exact hK _ ⟨single i 1, by rw [smul_single, smul_eq_mul, mul_one]⟩
  · exact hK _ ⟨single i (-1), by rw [smul_single, smul_eq_mul, mul_neg, mul_one]⟩

omit [Fintype I] in
/-- The `K_(l ν)` lie in `Z₀`. -/
theorem K_smul_mem_lCenter (hgood : IsGoodValue C ζ) (w : List I) (ν : I →₀ ℤ) :
    deConciniKacSpecialization.K k C ζ ((l : ℤ) • ν) ∈
      deConciniKacSpecialization.lCenter k C ζ w l := by
  set Z := deConciniKacSpecialization.lCenter k C ζ w l
  have hmul : ∀ μ μ', deConciniKacSpecialization.K k C ζ (μ + μ') =
      deConciniKacSpecialization.K k C ζ μ *
        deConciniKacSpecialization.K k C ζ μ' := fun μ μ' => by
    rw [← specHom_K hgood, ← specHom_K hgood, ← specHom_K hgood, ← map_mul, K_mul_K]
  have h0 : deConciniKacSpecialization.K k C ζ 0 = 1 := by
    rw [← specHom_K hgood, K_zero, map_one]
  induction ν using Finsupp.induction_linear with
  | zero => rw [smul_zero, h0]; exact one_mem Z
  | add μ μ' h h' => rw [smul_add, hmul]; exact mul_mem h h'
  | single i n =>
    induction n using Int.induction_on with
    | zero => rw [single_zero, smul_zero, h0]; exact one_mem Z
    | succ m ih =>
      rw [single_add, smul_add, hmul]
      refine mul_mem ih (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, ?_⟩)))
      rw [smul_single, smul_eq_mul, mul_one]
    | pred m ih =>
      rw [sub_eq_add_neg, single_add, smul_add, hmul]
      refine mul_mem ih (Algebra.subset_adjoin (Or.inr ⟨i, ?_⟩))
      rw [smul_single, smul_eq_mul, mul_neg, mul_one]

variable (hC) in
/-- **The monomials are ordered products** of elements whose `l`-th powers lie in `Z₀`, with a
`K_μ` in between. -/
theorem exists_specMonomial_eq_prod (hgood : IsGoodValue C ζ) {w : List I}
    (hw : C.IsLongestWord w) :
    ∃ f x : Fin w.length → deConciniKacSpecialization k C ζ,
      (∀ r l, f r ^ l ∈ deConciniKacSpecialization.lCenter k C ζ w l ∧
        x r ^ l ∈ deConciniKacSpecialization.lCenter k C ζ w l) ∧
      ∀ (a b : Fin w.length → ℕ) (μ : I →₀ ℤ), specMonomial hC hgood hw (a, μ, b) =
        (List.ofFn fun r => f r ^ a r).prod *
          deConciniKacSpecialization.K k C ζ μ *
          (List.ofFn fun r => x r ^ b r).prod := by
  choose c hc hc' using fun r => exists_negRootVector_eq_smul hC hgood w r
  refine ⟨fun r => chevalleySpec k C ζ (deConciniKacSpecialization.posRootVector k C ζ w r),
    fun r => deConciniKacSpecialization.posRootVector k C ζ w r, fun r l => ⟨?_, ?_⟩,
    fun a b μ => ?_⟩
  · have h : chevalleySpec k C ζ (deConciniKacSpecialization.posRootVector k C ζ w r) ^ l =
        (c r ^ l)⁻¹ • deConciniKacSpecialization.negRootVector k C ζ w r ^ l := by
      rw [hc', smul_pow, inv_smul_smul₀ (pow_ne_zero l (hc r))]
    rw [h]
    exact (deConciniKacSpecialization.lCenter k C ζ w l).smul_mem
      (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨r, rfl⟩)))) _
  · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨r, rfl⟩)))
  · rw [specMonomial_eq_mul hC hgood hw, map_list_prod, List.map_ofFn]
    simp only [Function.comp_def, map_pow]

variable (hC) in
include hC hl hodd hd hζ in
/-- **The exponents of a monomial can be reduced modulo `l` over `Z₀`.** -/
theorem exists_specMonomial_eq_mul (hgood : IsGoodValue C ζ) {w : List I}
    (hw : C.IsLongestWord w) (a b : Fin w.length → ℕ) (μ : I →₀ ℤ) :
    ∃ z ∈ deConciniKacSpecialization.lCenter k C ζ w l,
      specMonomial hC hgood hw (a, μ, b) = z * specMonomial hC hgood hw
        (fun r => a r % l, μ.mapRange (· % (l : ℤ)) (Int.zero_emod _), fun r => b r % l) := by
  set Z := deConciniKacSpecialization.lCenter k C ζ w l
  have hZ := lCenter_le_center hC hl hodd hd hζ w
  obtain ⟨f, x, hfx, hmono⟩ := exists_specMonomial_eq_prod hC hgood hw
  obtain ⟨z₁, hz₁, e₁⟩ := exists_prod_pow_eq_mul_prod_mod Z hZ l f (fun r => (hfx r l).1) a
  obtain ⟨z₂, hz₂, e₂⟩ := exists_prod_pow_eq_mul_prod_mod Z hZ l x (fun r => (hfx r l).2) b
  set z₀ := deConciniKacSpecialization.K k C ζ
    ((l : ℤ) • μ.mapRange (· / (l : ℤ)) (Int.zero_ediv _)) with hz₀
  have hμ : deConciniKacSpecialization.K k C ζ μ = z₀ *
      deConciniKacSpecialization.K k C ζ
        (μ.mapRange (· % (l : ℤ)) (Int.zero_emod _)) := by
    rw [hz₀, ← specHom_K hgood, ← specHom_K hgood, ← specHom_K hgood, ← map_mul, K_mul_K]
    congr 2
    ext i
    simp [Int.mul_ediv_add_emod]
  have c₂ := fun y => ((Subalgebra.mem_center_iff.mp (hZ hz₂)) y).symm
  have c₀ := fun y =>
    ((Subalgebra.mem_center_iff.mp (hZ (K_smul_mem_lCenter hgood w _ : z₀ ∈ Z))) y).symm
  refine ⟨z₁ * (z₀ * z₂), mul_mem hz₁ (mul_mem (K_smul_mem_lCenter hgood w _) hz₂), ?_⟩
  rw [hmono, hmono, e₁, e₂, hμ]
  generalize (List.ofFn fun r => f r ^ (a r % l)).prod = A
  generalize (List.ofFn fun r => x r ^ (b r % l)).prod = B
  generalize deConciniKacSpecialization.K k C ζ
    (μ.mapRange (· % (l : ℤ)) (Int.zero_emod _)) = M
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc A z₀, ← c₀ A, mul_assoc, ← mul_assoc M z₂, ← c₂ M, mul_assoc,
    ← mul_assoc A z₂, ← c₂ A, mul_assoc]

variable (hC) in
include hC hl hodd hd hζ in
/-- **`U_ζ` is a finite module over `Z₀`.** -/
theorem moduleFinite_lCenter {w : List I} (hw : C.IsLongestWord w) :
    Module.Finite (deConciniKacSpecialization.lCenter k C ζ w l)
      (deConciniKacSpecialization k C ζ) := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  set Z := deConciniKacSpecialization.lCenter k C ζ w l
  let small : (Fin w.length → Fin l) × (I → Fin l) × (Fin w.length → Fin l) →
      deConciniKacSpecialization k C ζ :=
    fun p => specMonomial hC hgood hw (fun r => (p.1 r : ℕ),
      equivFunOnFinite.symm fun i => ((p.2.1 i : ℕ) : ℤ), fun r => (p.2.2 r : ℕ))
  refine Module.finite_def.mpr
    (Submodule.fg_def.mpr ⟨Set.range small, Set.finite_range small, ?_⟩)
  have hle : ∀ x, x ∈ Submodule.span k (Set.range (specMonomial hC hgood hw)) →
      x ∈ Submodule.span Z (Set.range small) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨a, μ, b⟩, rfl⟩ := hy
      obtain ⟨z, hz, e⟩ := exists_specMonomial_eq_mul hC hl hodd hd hζ hgood hw a b μ
      rw [e]
      refine Submodule.smul_mem _ (⟨z, hz⟩ : Z) (Submodule.subset_span
        ⟨(fun r => ⟨a r % l, Nat.mod_lt _ (by omega)⟩,
          fun i => ⟨(μ i % (l : ℤ)).toNat, by
            have := Int.emod_lt_of_pos (μ i) (show (0 : ℤ) < l by omega)
            have := Int.emod_nonneg (μ i) (show (l : ℤ) ≠ 0 by omega)
            omega⟩,
          fun r => ⟨b r % l, Nat.mod_lt _ (by omega)⟩), ?_⟩)
      refine congrArg (specMonomial hC hgood hw) (Prod.ext rfl (Prod.ext ?_ rfl))
      ext i
      simpa using Int.emod_nonneg (μ i) (show (l : ℤ) ≠ 0 by omega)
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul c y _ hy =>
      rw [← algebraMap_smul Z c y]
      exact Submodule.smul_mem _ _ hy
  rw [eq_top_iff]
  rintro x -
  exact hle x (span_specMonomial hC hgood hw ▸ Submodule.mem_top)

end Uq

end QuantumGroup
