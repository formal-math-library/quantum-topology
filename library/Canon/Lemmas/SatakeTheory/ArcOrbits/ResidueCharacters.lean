import Canon.Lemmas.ClassicalLanglands.Schubert.Components.ResidueCharacter
import Canon.Lemmas.SatakeTheory.ArcOrbits.ArcResidues

/-!
# Residue characters from functions of the simple roots

A function of a simple root on the unipotent radical is linear on the root subgroup of this root and
vanishes on the other ones.  So the residues of such functions add up to a residue character.

## Main results

* `HopfAlgebra.BorelTorus.exists_apply_eq_of_isRootHom`: the functions on root subgroups.
* `HopfAlgebra.BorelTorus.isResidueCharacter_finsum`: the residue character.
-/

noncomputable section

universe u

open AlgebraicGeometry LanglandsStatement PositiveGradedBialgebra
open Multiplicative (ofAdd)

/-- Functions of a weight scale by it. -/
theorem PositiveGradedBialgebra.CharacterAction.pointHom_act_of_mem {k H X R : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [AddCommGroup X] [CommRing R] [Algebra k R]
    (T : CharacterAction k H X) (t : Multiplicative X →* R) (g : HopfAlgebra.Points k H R) {x : X}
    {a : H} (ha : a ∈ T.grading x) :
    pointHom (T.act t g) a = pointHom g a * t (ofAdd x) := by
  rw [T.pointHom_act_apply, T.mem_grading.1 ha, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by rw [map_zero, zero_mul])]

namespace HopfAlgebra.BorelTorus

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} [P.radical.IsHopfIdeal k] (hH : IsReductive k H)

include hH

/-- **Functions of a simple root on root subgroups** are linear, and zero for the other roots. -/
theorem exists_apply_eq_of_isRootHom {α β : X} (hα : α ∈ P.simpleRoots) {a : H}
    (ha : Ideal.Quotient.mk P.radical a ∈ P.radicalGrading α) {u : H →ₐ[k] Polynomial k}
    (hu : IsRootHom (P.torus : H →ₐ[k] AddMonoidAlgebra k X) β u)
    (hrad : ∀ b ∈ P.radical, u b = 0) :
    ∃ c : k, u a = Polynomial.C c * Polynomial.X ∧ (β ≠ α → c = 0) := by
  have := hH.1
  have hex {R : Type u} [CommRing R] [Algebra k R] (r : R) :
      ∃ n : Points k (H ⧸ P.radical) R, subgroupPoints P.radical n = rootPoint u r :=
    exists_subgroupPoints_eq P.radical fun b hb =>
      (congrArg (Polynomial.aeval r) (hrad b hb)).trans (map_zero _)
  have hval {R : Type u} [CommRing R] [Algebra k R] {r : R} {n : Points k (H ⧸ P.radical) R}
      (hn : subgroupPoints P.radical n = rootPoint u r) :
      pointHom n (Ideal.Quotient.mk P.radical a) = Polynomial.aeval r (u a) :=
    congrArg (fun g => g.val.ofConv a) hn
  obtain ⟨n, hn⟩ := hex (Polynomial.X : Polynomial k)
  have h₁ := pointHom_mul_of_mem_simpleRoots hH hα ha n n
  rw [hval hn, hval (r := Polynomial.X + Polynomial.X) (by rw [map_mul, hn, hu.rootPoint_add]),
    Polynomial.aeval_X_left_apply, ← two_mul, ← two_mul, ← Polynomial.C_ofNat,
    ← Polynomial.comp_eq_aeval] at h₁
  have h₂ : u a = Polynomial.C ((u a).coeff 1) * Polynomial.X := by
    ext m
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]
    split_ifs with hm
    · rw [hm, mul_one]
    · have h₃ : 2 ^ m ≠ 2 := fun h =>
        hm (Nat.pow_right_injective le_rfl (h.trans (pow_one 2).symm)).symm
      have h₄ := congrArg (fun p => p.coeff m) h₁
      rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_C_mul, mul_comm] at h₄
      rw [mul_zero]
      exact (mul_eq_mul_right_iff.1 h₄).resolve_left (by exact_mod_cast h₃)
  refine ⟨_, h₂, fun hne => ?_⟩
  obtain ⟨n, hn⟩ := hex (1 : AddMonoidAlgebra k X)
  have h₃ := CharacterAction.pointHom_act_of_mem _ (AddMonoidAlgebra.of k X) n ha
  rw [hval hn, hval (r := AddMonoidAlgebra.of k X (ofAdd β) * 1) (by
    rw [CharacterAction.subgroupPoints_act, hn, hu.conj_rootPoint]), h₂] at h₃
  simpa [Finsupp.single_apply, hne.symm] using congrArg (fun f => f.coeff β) h₃

variable {ι : Type u} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} {b : D.P.Base}
  {F : RootDecomposition P.torus D.P}

/-- **The residues of functions of the simple roots** add up to a residue character. -/
theorem isResidueCharacter_finsum (htor : D.torus = P.torus) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    (hrad : P.radical = F.radicalIdeal b) (hsimple : D.P.root '' b.support = P.simpleRoots)
    {a : P.simpleRoots → H} (ha : ∀ α, Ideal.Quotient.mk P.radical (a α) ∈ P.radicalGrading α.1)
    (ha₀ : ∀ α, a α ∉ P.radical) :
    D.IsResidueCharacter b fun g => ∑ᶠ α, (g.val.ofConv (a α)).coeff (-1) := by
  have := hH.1
  have := (P.finite_positiveRoots.subset P.simpleRoots_subset).to_subtype
  have hD {i : ι} (hi : b.IsPos i) : ∀ c ∈ P.radical, D.root i c = 0 := fun c hc =>
    D.root_apply_eq_zero F htor b hi (hrad ▸ hc)
  choose! c hc hc₀ using fun i (hi : b.IsPos i) α =>
    exists_apply_eq_of_isRootHom hH α.2 (ha α) (htor ▸ D.isRootHom i) (hD hi)
  have hx {i : ι} (hi : b.IsPos i) (r : LaurentSeries k) (α) :
      ((D.x i r).val.ofConv (a α)).coeff (-1) = c i α * r.coeff (-1) := by
    change (Polynomial.aeval r (D.root i (a α))).coeff (-1) = _
    rw [hc i hi, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, LaurentSeries.algebraMap_apply,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  refine ⟨fun u hu v hv => ?_, fun j hj => ?_, fun i hi hi' r => ?_⟩
  · rw [← SetLike.mem_coe, ← D.setOf_radicalIdeal_eq_loopUnipotent F htor b hlpos, ← hrad]
      at hu hv
    obtain ⟨n, rfl⟩ := exists_subgroupPoints_eq P.radical hu
    obtain ⟨n', rfl⟩ := exists_subgroupPoints_eq P.radical hv
    refine Eq.trans (finsum_congr fun α => ?_)
      (finsum_add_distrib (Set.toFinite _) (Set.toFinite _))
    rw [← map_mul]
    exact congrArg (fun x => HahnSeries.coeff x (-1))
      (pointHom_mul_of_mem_simpleRoots hH α.2 (ha α) n n')
  · have hj' := b.isPos_of_mem_support hj
    let α : P.simpleRoots := ⟨D.P.root j, hsimple ▸ Set.mem_image_of_mem _ hj⟩
    refine ⟨c j α, fun h0 => ha₀ α ?_, fun r => (finsum_eq_single _ α fun β hβ => ?_).trans
      (hx hj' r α)⟩
    · obtain ⟨r, hr⟩ := D.exists_pos_eq F htor b hlpos
        (g := subgroupPoints P.radical (universalPoint k (H ⧸ P.radical)))
        fun c hc => subgroupPoints_vanish P.radical _ (hrad ▸ hc)
      obtain ⟨n, hn, hn0⟩ : ∃ n : Points k (H ⧸ P.radical) (H ⧸ P.radical),
          subgroupPoints P.radical n = (D.lpos.map fun i => D.x i (r i)).prod ∧
            pointHom n (Ideal.Quotient.mk P.radical (a α)) = 0 := by
        refine List.prod_induction (fun g => ∃ n, subgroupPoints P.radical n = g ∧
          pointHom n (Ideal.Quotient.mk P.radical (a α)) = 0) ?_ ⟨1, map_one _, ?_⟩ fun g hg => ?_
        · rintro _ _ ⟨n, rfl, hn⟩ ⟨n', rfl, hn'⟩
          exact ⟨n * n', map_mul _ _ _, by
            rw [pointHom_mul_of_mem_simpleRoots hH α.2 (ha α), hn, hn', add_zero]⟩
        · simpa using pointHom_mul_of_mem_simpleRoots (R := H ⧸ P.radical) hH α.2 (ha α) 1 1
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
          have hi := (hlpos i).1 hi
          obtain ⟨n, hn⟩ := exists_subgroupPoints_eq P.radical (g := D.x i (r i)) fun c hc =>
            (congrArg (Polynomial.aeval (r i)) (hD hi c hc)).trans (map_zero _)
          refine ⟨n, hn, (congrArg (fun g => g.val.ofConv (a α)) hn).trans ?_⟩
          have h₁ : c i α = 0 := by
            by_cases hij : i = j
            · exact hij ▸ h0
            · exact hc₀ i hi α (D.P.root.injective.ne hij)
          change Polynomial.aeval (r i) (D.root i (a α)) = _
          rw [hc i hi, h₁, map_zero, zero_mul, map_zero]
      rw [← hr] at hn
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← hn0, subgroupPoints_injective _ hn]
      rfl
    · rw [hx hj', hc₀ j hj' β fun h => hβ (Subtype.ext h.symm), zero_mul]
  · refine (finsum_congr fun α => ?_).trans finsum_zero
    rw [hx hi, hc₀ i hi α fun h => ?_, zero_mul]
    obtain ⟨j, hj, hji⟩ := hsimple.superset α.2
    exact hi' (D.P.root.injective (h.trans hji.symm) ▸ hj)

end HopfAlgebra.BorelTorus

end
