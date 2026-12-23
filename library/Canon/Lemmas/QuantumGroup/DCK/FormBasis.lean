/-
The basis of the De Concini–Kac form by PBW monomials.
-/
import Canon.Lemmas.QuantumGroup.DCK.PosBasis
import Canon.Lemmas.QuantumGroup.PBW.BraidCompat

/-!
# The PBW basis of the form

* `Uq.dckMonomial`: the products `ω(E^a) * K_μ * E^b` for a word.
* `Uq.span_dckMonomial_eq_dckForm`: for a longest word they span the form over `S`.
* `Uq.exists_basis_dckMonomial`: they are a basis of the quantum group over the field.
* `Uq.dckMonomial_repr_mem_range`: the coordinates of an element of the form lie in `S`.
* `Uq.foldr_braid_F_eq_smul_chevalleyHom`: `F_β` is `ω(E_β)` times a unit of `S`.
-/

noncomputable section

open Finsupp Algebra

open scoped Pointwise

namespace QuantumGroup

namespace Uq

open OrderedMonomial

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {k : Type v} [Field k]
  {S : Type*} [CommRing S] [Algebra S k] {q : kˣ} {C : CartanDatum I}
  (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- The monomial `ω(E^a) K_μ E^b` of a word. -/
def dckMonomial (w : List I)
    (p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :
    Uq k q (RootDatum.rootLattice C) :=
  chevalleyHom k q (RootDatum.rootLattice C)
      (monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) w p.1) *
    K k q (RootDatum.rootLattice C) p.2.1 *
    monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) w p.2.2

/-- The monomials of a longest word are a basis of the quantum group over the field. -/
theorem exists_basis_dckMonomial {w : List I} (hw : C.IsLongestWord w) :
    ∃ b : Module.Basis ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) k
      (Uq k q (RootDatum.rootLattice C)), ⇑b = dckMonomial hC hq w := by
  have he := (pbw_reducedWord hC hq hw.1).1
  have hes := span_monoInc_eq_posPart hC hq hw
  obtain ⟨hf, hfs⟩ := linearIndependent_and_span_of_eq_smul_chevalleyHom
    (monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) w)
    (fun a => chevalleyHom k q (RootDatum.rootLattice C)
      (monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) w a))
    (fun _ => 1) (fun a => by rw [Units.val_one, one_smul]) he hes
  obtain ⟨-, -, b, hb⟩ :=
    exists_basis_of_span_eq k q (RootDatum.rootLattice C) _ _ he hes hf hfs
  exact ⟨b, funext fun p => hb p.1 p.2.1 p.2.2⟩

omit [Fintype I] [DecidableEq I] in
/-- The Cartan part of the form is spanned by the `K_μ`. -/
theorem span_K_eq_dckCartan :
    Submodule.span S (Set.range (K k q (RootDatum.rootLattice C))) =
      Subalgebra.toSubmodule (dckCartan S q C) := by
  refine le_antisymm (Submodule.span_le.mpr Algebra.subset_adjoin) fun x hx => ?_
  rw [Subalgebra.mem_toSubmodule] at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact Submodule.subset_span hy
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, ← K_zero (k := k) (q := q) (R := RootDatum.rootLattice C)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  | add y z _ _ hy hz => exact add_mem hy hz
  | mul y z _ _ hy hz =>
    have h2 := Submodule.mul_mem_mul hy hz
    rw [Submodule.span_mul_span] at h2
    refine (Submodule.span_le.mpr ?_) h2
    rintro _ ⟨_, ⟨μ, rfl⟩, _, ⟨ν, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨μ + ν, (K_mul_K μ ν).symm⟩

omit [Fintype I] [DecidableEq I] in
/-- The negative part of the form is the image of the positive part under the Chevalley
involution. -/
theorem map_dckPos_chevalleyHom :
    (dckPos S q C).map ((chevalleyHom k q (RootDatum.rootLattice C)).restrictScalars S) =
      dckNeg S q C := by
  rw [dckPos, dckNeg, AlgHom.map_adjoin, ← Set.range_comp]
  congr 2
  funext i
  exact chevalleyHom_E i

variable (h : IsFormRing S q C)
include h

/-- **The monomials of a longest word span the form over `S`.** -/
theorem span_dckMonomial_eq_dckForm {w : List I} (hw : C.IsLongestWord w) :
    Submodule.span S (Set.range (dckMonomial hC hq w)) =
      Subalgebra.toSubmodule (dckForm S q C) := by
  have hpos := span_monoInc_eq_dckPos h hC hq hw
  have hneg : Submodule.span S (Set.range fun a => chevalleyHom k q (RootDatum.rootLattice C)
      (monoInc (E k q (RootDatum.rootLattice C)) (braidHomFamily hC hq) w a)) =
      Subalgebra.toSubmodule (dckNeg S q C) := by
    rw [← map_dckPos_chevalleyHom, Subalgebra.map_toSubmodule, ← hpos, Submodule.map_span,
      ← Set.range_comp]
    rfl
  rw [dckForm_eq_mul h, ← hneg, ← span_K_eq_dckCartan, ← hpos, Submodule.span_mul_span,
    Submodule.span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, ⟨_, ⟨p.1, rfl⟩, _, ⟨p.2.1, rfl⟩, rfl⟩, _, ⟨p.2.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨a, rfl⟩, _, ⟨μ, rfl⟩, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨(a, μ, b), rfl⟩

/-- The coordinates of an element of the form lie in the image of `S`. -/
theorem dckMonomial_repr_mem_range {w : List I} (hw : C.IsLongestWord w)
    (b : Module.Basis ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) k
      (Uq k q (RootDatum.rootLattice C))) (hb : ⇑b = dckMonomial hC hq w)
    {x : Uq k q (RootDatum.rootLattice C)} (hx : x ∈ dckForm S q C) (p) :
    b.repr x p ∈ (algebraMap S k).range := by
  rw [← Subalgebra.mem_toSubmodule, ← span_dckMonomial_eq_dckForm hC hq h hw] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p', rfl⟩ := hy
    rw [← congrFun hb p', b.repr_self, Finsupp.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add, Finsupp.add_apply]; exact add_mem hy hz
  | smul r y _ hy =>
    rw [← IsScalarTower.algebraMap_smul k r y, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_mem ⟨r, rfl⟩ hy

omit [Fintype I] [DecidableEq I] in
/-- The scalars `(-q_i) ^ n` lie in the image of `S`. -/
theorem IsFormRing.neg_zpow_d_mem (i : I) (n : ℤ) :
    (((-(q ^ C.d i)) ^ n : kˣ) : k) ∈ (algebraMap S k).range := by
  refine val_zpow_mem _ _ ?_ ?_ n
  · rw [Units.val_neg]
    have := h.zpow_d_mem i 1
    rw [zpow_one] at this
    exact neg_mem this
  · rw [inv_neg, Units.val_neg]
    have := h.zpow_d_mem i (-1)
    rw [zpow_neg_one] at this
    exact neg_mem this

/-- **`F_β` and `ω(E_β)` differ by a unit of `S`.** -/
theorem foldr_braid_F_eq_smul_chevalleyHom (l : List I) (j : I) :
    ∃ c : kˣ, (c : k) ∈ (algebraMap S k).range ∧ ((c⁻¹ : kˣ) : k) ∈ (algebraMap S k).range ∧
      l.foldr (fun i y => braidHomFamily hC hq i y) (F k q (RootDatum.rootLattice C) j) =
        (c : k) • chevalleyHom k q (RootDatum.rootLattice C)
          (l.foldr (fun i y => braidHomFamily hC hq i y)
            (E k q (RootDatum.rootLattice C) j)) := by
  suffices H : ∃ μ : I →₀ ℤ, l.foldr (fun i y => braidHomFamily hC hq i y)
      (E k q (RootDatum.rootLattice C) j) ∈ gradedPart k q (RootDatum.rootLattice C) μ ∧
      ∃ c : kˣ, (c : k) ∈ (algebraMap S k).range ∧ ((c⁻¹ : kˣ) : k) ∈ (algebraMap S k).range ∧
      l.foldr (fun i y => braidHomFamily hC hq i y) (F k q (RootDatum.rootLattice C) j) =
        (c : k) • chevalleyHom k q (RootDatum.rootLattice C)
          (l.foldr (fun i y => braidHomFamily hC hq i y)
            (E k q (RootDatum.rootLattice C) j)) by
    obtain ⟨-, -, hc⟩ := H
    exact hc
  induction l with
  | nil =>
    refine ⟨_, E_mem_gradedPart k q (RootDatum.rootLattice C) j, 1, by simp, by simp, ?_⟩
    simp [chevalleyHom_E]
  | cons i l ih =>
    obtain ⟨μ, hμ, c, hc, hc', e⟩ := ih
    refine ⟨_, braid_mem_gradedPart hC hq i hμ, c * braidChar q C i μ, ?_, ?_, ?_⟩
    · rw [Units.val_mul]
      exact mul_mem hc (h.neg_zpow_d_mem i _)
    · rw [mul_inv, Units.val_mul]
      refine mul_mem hc' ?_
      rw [← braidChar_neg]
      exact h.neg_zpow_d_mem i _
    · rw [List.foldr_cons, List.foldr_cons, e, map_smul,
        map_chevalleyHom_eq_braidChar_smul (braidHomFamily hC hq i) i
          (fun l => braid_E hC hq i l) (fun l => braid_F hC hq i l)
          (fun ν => braid_K hC hq i ν) hμ, smul_smul, Units.val_mul]

omit h in
/-- The root vectors `E_β` and `F_β` are iterated images under the braid automorphisms. -/
theorem rootVector_eq_foldr_braid (w : List I) (r : Fin w.length) :
    posRootVector k q C w r = (w.take r).foldr (fun i y => braidHomFamily hC hq i y)
        (E k q (RootDatum.rootLattice C) (w.get r)) ∧
      negRootVector k q C w r = (w.take r).foldr (fun i y => braidHomFamily hC hq i y)
        (F k q (RootDatum.rootLattice C) (w.get r)) :=
  ⟨rootVectorE_eq_foldr hq (braidHomFamily hC hq) (fun i j => braid_E hC hq i j)
      (fun i j => braid_F hC hq i j) (fun i μ => braid_K hC hq i μ) w r,
    rootVectorF_eq_foldr hq (braidHomFamily hC hq) (fun i j => braid_E hC hq i j)
      (fun i j => braid_F hC hq i j) (fun i μ => braid_K hC hq i μ) w r⟩

end Uq

end QuantumGroup
