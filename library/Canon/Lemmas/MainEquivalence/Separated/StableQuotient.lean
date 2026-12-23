/-
Quotients by ideals that a connection keeps meet all fibres.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Quotients by stable ideals

Let `S` be a Dedekind domain with a derivation that keeps no proper non-zero ideal and `A` an
algebra over `S` with a derivation over it, whose elements lie in finitely generated modules that
the derivation keeps.  A flat quotient of `A` by a stable ideal is zero or faithfully flat: the
values at `1` of the functionals on such a module that vanish on the ideal form a stable ideal of
`S`.

## Main results

* `MainEquivalence.faithfullyFlat_quotient_of_derivation`
-/

noncomputable section

namespace MainEquivalence

variable {k S A : Type*} [CommRing k] [CommRing S] [Algebra k S] [CommRing A] [Algebra k A]
  [Algebra S A] {δ : Derivation k A A}

omit [Algebra k S] in
/-- Finite sets lie in finitely generated stable modules when single elements do. -/
theorem exists_fg_of_finite (h : ∀ a : A, ∃ M : Submodule S A, M.FG ∧ a ∈ M ∧ ∀ b ∈ M, δ b ∈ M)
    {E : Set A} (hE : E.Finite) : ∃ M : Submodule S A, M.FG ∧ E ⊆ M ∧ ∀ b ∈ M, δ b ∈ M := by
  induction E, hE using Set.Finite.induction_on with
  | empty => exact ⟨⊥, Submodule.fg_bot, Set.empty_subset _, fun b hb => by
      rw [(Submodule.mem_bot S).1 hb, map_zero]
      exact zero_mem _⟩
  | @insert a E _ _ hE =>
    obtain ⟨M, hM, ha, hδM⟩ := h a
    obtain ⟨N, hN, hEN, hδN⟩ := hE
    refine ⟨M ⊔ N, hM.sup hN, Set.insert_subset (Submodule.mem_sup_left ha)
      (hEN.trans fun b hb => Submodule.mem_sup_right hb), fun b hb => ?_⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hb
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left (hδM x hx)) (Submodule.mem_sup_right (hδN y hy))

/-- **A flat quotient by an ideal that a connection keeps meets all fibres**, if every element lies
in a finitely generated module that the connection keeps. -/
theorem faithfullyFlat_quotient_of_derivation [IsDedekindDomain S] {d : Derivation k S S}
    (hd : ∀ I : Ideal S, I ≠ ⊥ → (∀ a ∈ I, d a ∈ I) → I = ⊤)
    (hδ : ∀ s, δ (algebraMap S A s) = algebraMap S A (d s)) {J : Ideal A}
    (hJ : ∀ a ∈ J, δ a ∈ J) [Module.Flat S (A ⧸ J)] [Nontrivial (A ⧸ J)]
    (hfin : ∀ a : A, ∃ M : Submodule S A, M.FG ∧ a ∈ M ∧ ∀ b ∈ M, δ b ∈ M) :
    Module.FaithfullyFlat S (A ⧸ J) := by
  refine ⟨fun m hm htop => ?_⟩
  have hP : ∀ n ∈ m • (⊤ : Submodule S (A ⧸ J)), ∃ E : Set A, E.Finite ∧
      ∀ V : Submodule S A, E ⊆ V → ∃ v ∈ m • V, Ideal.Quotient.mk J v = n := fun n hn => by
    induction hn using Submodule.smul_induction_on' with
    | smul r hr n _ =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective n
      exact ⟨{a}, Set.finite_singleton a, fun V hV =>
        ⟨r • a, Submodule.smul_mem_smul hr (hV rfl), rfl⟩⟩
    | add x _ y _ hx hy =>
      obtain ⟨E, hE, hEV⟩ := hx
      obtain ⟨E', hE', hEV'⟩ := hy
      refine ⟨E ∪ E', hE.union hE', fun V hV => ?_⟩
      obtain ⟨v, hv, hvx⟩ := hEV V (Set.subset_union_left.trans hV)
      obtain ⟨v', hv', hvx'⟩ := hEV' V (Set.subset_union_right.trans hV)
      exact ⟨v + v', add_mem hv hv', by rw [map_add, hvx, hvx']⟩
  obtain ⟨E, hE, hEV⟩ := hP 1 (htop.ge trivial)
  obtain ⟨V, hVfg, hEV', hδV⟩ := exists_fg_of_finite hfin (hE.insert 1)
  have hV : Module.Finite S V := Module.Finite.iff_fg.2 hVfg
  obtain ⟨v, hv, hv1⟩ := hEV V ((Set.subset_insert 1 E).trans hEV')
  have h1V : (1 : A) ∈ V := hEV' (Set.mem_insert 1 E)
  let 𝔞 : Ideal S :=
    { carrier := {s | ∃ φ : V →ₗ[S] S, (∀ w : V, (w : A) ∈ J → φ w = 0) ∧ φ ⟨1, h1V⟩ = s}
      add_mem' := by
        rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
        exact ⟨φ + ψ, fun w hw => by simp [hφ w hw, hψ w hw], rfl⟩
      zero_mem' := ⟨0, fun _ _ => rfl, rfl⟩
      smul_mem' := by
        rintro s _ ⟨φ, hφ, rfl⟩
        exact ⟨s • φ, fun w hw => by simp [hφ w hw], rfl⟩ }
  have h𝔞 : 𝔞 ≠ ⊥ := by
    let q : V →ₗ[S] A ⧸ J := (Ideal.Quotient.mkₐ S J).toLinearMap ∘ₗ V.subtype
    have : Module.Flat S (LinearMap.range q) := by
      refine IsDedekindDomain.flat_iff_torsion_eq_bot.2 ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
      obtain ⟨a, ha⟩ := hx
      have h : (x : A ⧸ J) ∈ Submodule.torsion S (A ⧸ J) := ⟨a, congrArg Subtype.val ha⟩
      rw [IsDedekindDomain.flat_iff_torsion_eq_bot.1 inferInstance] at h
      exact Subtype.ext ((Submodule.mem_bot S).1 h)
    have : Module.FinitePresentation S (LinearMap.range q) :=
      Module.finitePresentation_of_finite S _
    have := Module.Flat.projective_of_finitePresentation (R := S) (M := LinearMap.range q)
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero S (x := q.rangeRestrict ⟨1, h1V⟩)
      fun h => one_ne_zero (α := A ⧸ J) (congrArg Subtype.val h)
    refine fun h => hφ ((Submodule.mem_bot S).1 (h ▸ ⟨φ ∘ₗ q.rangeRestrict, fun w hw => ?_, rfl⟩))
    rw [LinearMap.comp_apply, show q.rangeRestrict w = 0 from
      Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.2 hw), map_zero]
  have hd𝔞 : ∀ a ∈ 𝔞, d a ∈ 𝔞 := by
    rintro _ ⟨φ, hφ, rfl⟩
    let D : V → V := fun w => ⟨δ w, hδV w w.2⟩
    have hDs : ∀ (s : S) (w : V), D (s • w) = s • D w + d s • w := fun s w => Subtype.ext (by
      show δ (s • (w : A)) = s • δ (w : A) + d s • (w : A)
      rw [Algebra.smul_def, δ.leibniz, hδ, smul_eq_mul, smul_eq_mul, Algebra.smul_def,
        Algebra.smul_def, mul_comm (w : A)])
    refine ⟨⟨⟨fun w => d (φ w) - φ (D w), fun w w' => ?_⟩, fun s w => ?_⟩, fun w hw => ?_, ?_⟩
    · rw [show D (w + w') = D w + D w' from Subtype.ext (map_add δ _ _), map_add, map_add, map_add]
      abel
    · show d (φ (s • w)) - φ (D (s • w)) = s • (d (φ w) - φ (D w))
      rw [hDs, φ.map_smul, φ.map_add, φ.map_smul, φ.map_smul, smul_eq_mul, d.leibniz]
      simp only [smul_eq_mul]
      ring
    · show d (φ w) - φ (D w) = 0
      rw [hφ w hw, hφ (D w) (hJ _ hw), map_zero, sub_zero]
    · show d (φ ⟨1, h1V⟩) - φ (D ⟨1, h1V⟩) = _
      rw [show D ⟨1, h1V⟩ = 0 from Subtype.ext δ.map_one_eq_zero, map_zero, sub_zero]
  have h𝔞m : 𝔞 ≤ m := by
    rintro _ ⟨φ, hφ, rfl⟩
    have hmv : ∀ w ∈ m • V, ∃ hw : w ∈ V, φ ⟨w, hw⟩ ∈ m := fun w hw => by
      induction hw using Submodule.smul_induction_on' with
      | smul r hr n hn =>
        refine ⟨V.smul_mem r hn, ?_⟩
        rw [show (⟨r • n, V.smul_mem r hn⟩ : V) = r • ⟨n, hn⟩ from rfl, map_smul]
        exact m.mul_mem_right _ hr
      | add x _ y _ hx hy =>
        exact ⟨add_mem hx.1 hy.1, by
          rw [show (⟨x + y, add_mem hx.1 hy.1⟩ : V) = ⟨x, hx.1⟩ + ⟨y, hy.1⟩ from rfl, map_add]
          exact add_mem hx.2 hy.2⟩
    obtain ⟨hvV, hvm⟩ := hmv v hv
    have h0 := hφ (⟨1, h1V⟩ - ⟨v, hvV⟩) (Ideal.Quotient.eq.1 (hv1.symm ▸ map_one _))
    rw [map_sub, sub_eq_zero] at h0
    exact h0 ▸ hvm
  exact hm.ne_top (top_le_iff.1 ((hd 𝔞 h𝔞 hd𝔞).ge.trans h𝔞m))

end MainEquivalence
