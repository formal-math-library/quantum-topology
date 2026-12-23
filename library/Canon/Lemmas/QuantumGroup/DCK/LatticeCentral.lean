/-
The central lattice of the specialised form with the torus of a lattice.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeMonomials
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationLattice

/-!
# The central lattice of the specialised form with the torus of a lattice

At a primitive `l`-th root of unity, `l > 1` odd and prime to every `d_i`, the monomials
`F^a K_x E^b` with all exponents and `x` divisible by `l` are central and multiply the monomials
exactly.

## Main definitions

* `Uq.latticeClass`, `Uq.latticeRep`, `Uq.latticeDiv`: the class modulo `l` of an index, the
  representative of a class and the quotient by `l`, over a basis of the lattice.

## Main results

* `Uq.latticeSpecialization.isCentralLattice_monomial`: the central lattice.
-/

noncomputable section

open LeadingExponent

namespace QuantumGroup

namespace Uq

variable {I Λ J : Type*} [AddCommGroup Λ]

section Index

variable (β : Module.Basis J ℤ Λ) (l : ℕ) (w : List I)

/-- The class modulo `l` of an index. -/
def latticeClass : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ) →+
    (Fin w.length → ZMod l) × (J → ZMod l) × (Fin w.length → ZMod l) where
  toFun p := (fun r => (p.1 r : ZMod l), fun j => (β.repr p.2.1 j : ZMod l),
    fun r => (p.2.2 r : ZMod l))
  map_zero' := by
    ext <;> simp
  map_add' p p' := by
    ext <;> simp

variable [Fintype J]

/-- The coordinates of a combination of the basis vectors. -/
private theorem repr_equivFun_symm (f : J → ℤ) (j : J) : β.repr (β.equivFun.symm f) j = f j := by
  rw [← β.equivFun_apply, LinearEquiv.apply_symm_apply]

/-- The representative with coordinates below `l` of a class. -/
def latticeRep (g : (Fin w.length → ZMod l) × (J → ZMod l) × (Fin w.length → ZMod l)) :
    (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ) :=
  (fun r => (g.1 r).val, β.equivFun.symm fun j => ((g.2.1 j).val : ℤ), fun r => (g.2.2 r).val)

/-- The quotient of an index by `l`. -/
def latticeDiv (p : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) :
    (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ) :=
  (fun r => p.1 r / l, β.equivFun.symm fun j => β.repr p.2.1 j / (l : ℤ), fun r => p.2.2 r / l)

variable [NeZero l]

/-- A class is the class of its representative. -/
theorem latticeClass_latticeRep
    (g : (Fin w.length → ZMod l) × (J → ZMod l) × (Fin w.length → ZMod l)) :
    latticeClass β l w (latticeRep β l w g) = g := by
  ext j
  · simp [latticeClass, latticeRep]
  · simp [latticeClass, latticeRep, repr_equivFun_symm, -Module.Basis.equivFun_symm_apply]
  · simp [latticeClass, latticeRep]

/-- An index is `l` times its quotient plus the representative of its class. -/
theorem nsmul_latticeDiv_add (p : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) :
    l • latticeDiv β l w p + latticeRep β l w (latticeClass β l w p) = p := by
  refine Prod.ext (funext fun r => ?_) (Prod.ext (β.equivFun.injective (funext fun j => ?_))
    (funext fun r => ?_))
  · simp [latticeDiv, latticeClass, latticeRep, ZMod.val_natCast, Nat.div_add_mod]
  · simp [latticeDiv, latticeClass, latticeRep, ZMod.val_intCast, Int.mul_ediv_add_emod,
      repr_equivFun_symm, -Module.Basis.equivFun_symm_apply, -ZMod.natCast_val]
  · simp [latticeDiv, latticeClass, latticeRep, ZMod.val_natCast, Nat.div_add_mod]

/-- The quotient of a decomposed index. -/
theorem latticeDiv_nsmul_add (s : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ))
    (g : (Fin w.length → ZMod l) × (J → ZMod l) × (Fin w.length → ZMod l)) :
    latticeDiv β l w (l • s + latticeRep β l w g) = s := by
  have h : ∀ (n : ℕ) (x : ZMod l), (l * n + x.val) / l = n := fun n x => by
    rw [Nat.mul_add_div (NeZero.pos l), Nat.div_eq_of_lt (ZMod.val_lt x), add_zero]
  have h' : ∀ (n : ℤ) (x : ZMod l), ((l : ℤ) * n + (x.val : ℤ)) / (l : ℤ) = n := fun n x => by
    have hl : (0 : ℤ) < l := by exact_mod_cast NeZero.pos l
    rw [add_comm, Int.add_mul_ediv_left _ _ hl.ne', Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _)
      (by exact_mod_cast ZMod.val_lt x), zero_add]
  refine Prod.ext (funext fun r => ?_) (Prod.ext (β.equivFun.injective (funext fun j => ?_))
    (funext fun r => ?_))
  · simp [latticeDiv, latticeRep, h]
  · simp [latticeDiv, latticeRep, h', repr_equivFun_symm, -Module.Basis.equivFun_symm_apply,
      -ZMod.natCast_val]
  · simp [latticeDiv, latticeRep, h]

end Index

variable [Fintype I] [DecidableEq I] {k : Type*} [Field k] {C : CartanDatum I}
  {R : LatticeDatum C Λ} {ζ : kˣ} {l : ℕ} (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
  (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) (hg : IsGoodValue C ζ)
  {w : List I} (hw : C.IsLongestWord w)

namespace latticeSpecialization

include hC hg hw in
/-- An element that commutes with `U_ζ` and with the torus elements is central. -/
theorem commute_of_forall_commute (hR : Function.Injective (rootSum R))
    {z : latticeSpecialization k R ζ} (h : ∀ y, Commute z (ofRootLattice R y))
    (h' : ∀ x, Commute z (K k R ζ x)) (y : latticeSpecialization k R ζ) : Commute z y := by
  obtain ⟨b, hb⟩ := exists_basis_monomial (R := R) hC hg hw hR
  have hy : y ∈ Submodule.span k (Set.range b) := b.span_eq ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, rfl⟩ := hy
    rw [hb, monomial]
    exact ((h _).mul_right (h' _)).mul_right (h _)
  | zero => exact Commute.zero_right z
  | add y y' _ _ hy hy' => exact hy.add_right hy'
  | smul c y _ hy => exact hy.smul_right c

include hl hodd hd hζ in
/-- **The monomials with exponents and torus part divisible by `l` form a central lattice.** -/
theorem isCentralLattice_monomial [NeZero l] [Fintype J] (β : Module.Basis J ℤ Λ)
    (hR : Function.Injective (rootSum R))
    (b : Module.Basis ((Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) k
      (latticeSpecialization k R ζ)) (hb : ⇑b = monomial R hC hg hw) :
    IsCentralLattice b l (latticeClass β l w) (latticeRep β l w) (latticeDiv β l w) := by
  obtain ⟨b₀, hb₀⟩ := exists_basis_specMonomial hC hg hw
  have hlat := isCentralLattice_specMonomial hC hl hodd hd hζ hg hw b₀ hb₀
  have hone (n : ℤ) : ζ ^ (l • n) = 1 := by
    rw [nsmul_eq_mul, zpow_mul, zpow_natCast, (IsPrimitiveRoot.coe_units_iff.mp hζ).pow_eq_one,
      one_zpow]
  -- the factors of a lattice vector are central
  have hX (c d : Fin w.length → ℕ) (y : latticeSpecialization k R ζ) :
      Commute (ofRootLattice R (specMonomial hC hg hw (l • c, 0, l • d))) y := by
    refine commute_of_forall_commute hC hg hw hR (fun y => ?_) (fun x => ?_) y
    · have h := hlat.latticeHom_commute (.single (c, 0, d) 1) y
      rw [hlat.latticeHom_single, one_smul, hb₀, Prod.smul_mk, Prod.smul_mk, smul_zero] at h
      exact h.map (ofRootLattice R)
    · have h := K_mul_ofRootLattice (R := R) hg
        (specMonomial_mem_specPart hC hg hw (l • c, 0, l • d)) x
      rw [map_nsmul, map_nsmul, ← nsmul_sub, map_nsmul, AddMonoidHom.nsmul_apply, hone,
        Units.val_one, one_smul] at h
      exact h.symm
  have hK (x : Λ) (y : latticeSpecialization k R ζ) : Commute (K k R ζ (l • x)) y := by
    refine commute_of_forall_commute hC hg hw hR (fun y => ?_) (fun x' => ?_) y
    · have hy : y ∈ iSup (specPart hg) := by
        rw [iSup_specPart]
        trivial
      induction hy using Submodule.iSup_induction' with
      | mem γ y hy =>
        have h := K_mul_ofRootLattice (R := R) hg hy (l • x)
        rwa [map_nsmul, hone, Units.val_one, one_smul] at h
      | zero => rw [map_zero]; exact Commute.zero_right _
      | add y y' _ _ hy hy' => rw [map_add]; exact hy.add_right hy'
    · rw [commute_iff_eq, K_mul_K, K_mul_K, add_comm]
  have hmul : ∀ s p, b (l • s) * b p = b (l • s + p) ∧ ∀ y, Commute (b (l • s)) y := by
    rintro ⟨c, ν, d⟩ ⟨a, μ, a'⟩
    have hc := hX c 0
    have hd := hX 0 d
    rw [smul_zero] at hc hd
    have h1 := hlat.nsmul_mul (c, 0, 0) (a, 0, 0)
    have h2 := hlat.nsmul_mul (0, 0, d) (0, 0, a')
    simp only [hb₀, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] at h1 h2
    constructor
    · simp only [hb, Prod.smul_mk, Prod.mk_add_mk, monomial]
      rw [← h1, ← h2, ← K_mul_K, map_mul, map_mul]
      generalize ofRootLattice R (specMonomial hC hg hw (l • c, 0, 0)) = X at hc ⊢
      generalize ofRootLattice R (specMonomial hC hg hw (0, 0, l • d)) = Z at hd ⊢
      have hY := hK ν
      generalize K k R ζ (l • ν) = Y at hY ⊢
      generalize ofRootLattice R (specMonomial hC hg hw (a, 0, 0)) = X'
      generalize ofRootLattice R (specMonomial hC hg hw (0, 0, a')) = Z'
      generalize K k R ζ μ = Y'
      rw [mul_assoc (X * Y), ← mul_assoc Z, (hd _).eq, mul_assoc (X' * Y'), mul_assoc X Y,
        ← mul_assoc Y, ← mul_assoc Y, (hY X').eq, mul_assoc X', ← mul_assoc, ← mul_assoc]
      simp only [mul_assoc]
    · intro y
      simp only [hb, Prod.smul_mk, monomial]
      exact ((hc y).mul_left (hK ν y)).mul_left (hd y)
  exact
    { cl_nsmul := fun s => by
        rw [map_nsmul]
        ext <;> simp
      cl_rep := latticeClass_latticeRep β l w
      nsmul_div_add := nsmul_latticeDiv_add β l w
      div_nsmul_add := latticeDiv_nsmul_add β l w
      basis_zero := by
        have h := hlat.basis_zero
        rw [hb₀] at h
        change specMonomial hC hg hw (0, 0, 0) = 1 at h
        rw [hb]
        change ofRootLattice R (specMonomial hC hg hw (0, 0, 0)) * K k R ζ 0 *
          ofRootLattice R (specMonomial hC hg hw (0, 0, 0)) = 1
        rw [h, map_one, K_zero, mul_one, mul_one]
      nsmul_mul := fun s p => (hmul s p).1
      mul_nsmul := fun s p => ((hmul s p).2 _).symm.eq.trans (hmul s p).1 }

end latticeSpecialization

end Uq

end QuantumGroup

end
