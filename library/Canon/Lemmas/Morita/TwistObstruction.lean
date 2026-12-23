/-
Transferred stellar structures and automorphisms of Morita contexts by scalars.
-/
import Canon.Lemmas.Morita.ScalarContext
import Canon.Lemmas.Morita.StellarExamples
import Canon.Morita.Transfer

/-!
# Scalars, transfers and the two stellar structures of the ground field

* `Morita.Context.transferMapLeft_smulIso_hom`: the automorphism `(c, c⁻¹)` of a Morita context
  `f` induces the automorphism `(c⁻², c²)` of every transferred context `f_*s`.
* `Morita.Stellar.transfer_unit_ne_unitNeg`: over a field in which `2 ≠ 0`, no transfer of the
  stellar structure of the ground field is carried to its twist by `-1`.
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

open Bimodule

namespace Context

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

/-- The automorphism `(c, c⁻¹)` of a Morita context `f` induces on the transferred context
`f_*s`, with bimodules `N̲ ⊗ (M' ⊗ N)` and `(M ⊗ N') ⊗ M̲`, the automorphism `(c⁻², c²)`. -/
theorem transferMapLeft_smulIso_hom (c : kˣ) (f : Context A B) (s : Context A A.op) :
    transferMapLeft (smulIso c f).hom s = (smulIso (c⁻¹ * c⁻¹) (transfer f s)).hom :=
  Hom.ext
    (Alg2.hom₂_ext₃' fun (n₁ : f.N.carrier) (m : s.M.carrier) (n₂ : f.N.carrier) => by
      show tmul (Alg2.flip f.N).str (s.M ≫ f.N).str (((c⁻¹ : kˣ) : k) • n₁)
          (tmul s.M.str f.N.str m (((c⁻¹ : kˣ) : k) • n₂)) =
        ((c⁻¹ * c⁻¹ : kˣ) : k) • tmul (Alg2.flip f.N).str (s.M ≫ f.N).str n₁
          (tmul s.M.str f.N.str m n₂)
      exact ((LinearMap.map_smul₂ (tmul (Alg2.flip f.N).str (s.M ≫ f.N).str) ((c⁻¹ : kˣ) : k) n₁
          (tmul s.M.str f.N.str m (((c⁻¹ : kˣ) : k) • n₂))).trans
        (congrArg (fun z => ((c⁻¹ : kˣ) : k) • z)
          ((congrArg (tmul (Alg2.flip f.N).str (s.M ≫ f.N).str n₁)
            (map_smul (tmul s.M.str f.N.str m) ((c⁻¹ : kˣ) : k) n₂)).trans
            (map_smul (tmul (Alg2.flip f.N).str (s.M ≫ f.N).str n₁) ((c⁻¹ : kˣ) : k)
              (tmul s.M.str f.N.str m n₂))))).trans
        (smul_smul ((c⁻¹ : kˣ) : k) ((c⁻¹ : kˣ) : k) _))
    (Alg2.hom₂_ext₃ fun (m₁ : f.M.carrier) (n : s.N.carrier) (m₂ : f.M.carrier) => by
      show tmul (f.M ≫ s.N).str (Alg2.flip f.M).str (tmul f.M.str s.N.str ((c : k) • m₁) n)
          ((c : k) • m₂) =
        (((c⁻¹ * c⁻¹)⁻¹ : kˣ) : k) • tmul (f.M ≫ s.N).str (Alg2.flip f.M).str
          (tmul f.M.str s.N.str m₁ n) m₂
      have h₁ : tmul f.M.str s.N.str ((c : k) • m₁) n = (c : k) • tmul f.M.str s.N.str m₁ n :=
        LinearMap.map_smul₂ (tmul f.M.str s.N.str) (c : k) m₁ n
      have h₂ : (c : k) * (c : k) = (((c⁻¹ * c⁻¹)⁻¹ : kˣ) : k) := by
        rw [mul_inv, inv_inv, Units.val_mul]
      refine (congrArg (fun z => tmul (f.M ≫ s.N).str (Alg2.flip f.M).str z ((c : k) • m₂))
        h₁).trans ?_
      refine (LinearMap.map_smul₂ (tmul (f.M ≫ s.N).str (Alg2.flip f.M).str) (c : k)
        (tmul f.M.str s.N.str m₁ n) ((c : k) • m₂)).trans ?_
      refine (congrArg (fun z => (c : k) • z)
        (map_smul (tmul (f.M ≫ s.N).str (Alg2.flip f.M).str (tmul f.M.str s.N.str m₁ n))
          (c : k) m₂)).trans ?_
      exact (smul_smul (c : k) (c : k) _).trans
        (congrArg (fun d : k => d • tmul (f.M ≫ s.N).str (Alg2.flip f.M).str
          (tmul f.M.str s.N.str m₁ n) m₂) h₂))

/-- For a unit `c` with `c * c = 1`, the automorphism `(c, c⁻¹)` of a Morita context `f`
induces the identity of every transferred context `f_*s`. -/
theorem transferMapLeft_smulIso_hom_of_mul_self (c : kˣ) (hc : c * c = 1) (f : Context A B)
    (s : Context A A.op) : transferMapLeft (smulIso c f).hom s = 𝟙 (transfer f s) := by
  rw [transferMapLeft_smulIso_hom, ← mul_inv, hc, inv_one]
  exact Hom.ext (Alg2.hom₂_ext_apply fun x => one_smul k x)
    (Alg2.hom₂_ext_apply fun x => one_smul k x)

end Context

namespace Stellar

variable {k : Type u} [Field k]

/-- Over a field in which `2 ≠ 0`, no isomorphism `φ` from the transfer along a Morita context
`f` of the stellar structure of the ground field to the same Morita context carries the
transferred structure isomorphism to its negative. -/
theorem transfer_unit_ne_unitNeg (h2 : (2 : k) ≠ 0) (f : Context (Alg2.of k k) (Alg2.of k k))
    (φ : ((unit k).transfer f).s ≅ (unitNeg k).s) :
    φ.hom ≫ (unitNeg k).σ.hom ≠ ((unit k).transfer f).σ.hom ≫ Context.conjMap φ.hom := by
  intro h
  have : Nontrivial (Alg2.of k k).carrier := inferInstanceAs (Nontrivial k)
  obtain ⟨n, m, hnm⟩ := f.exists_pairA_ne_zero
  have h₁ := congrArg (fun p : ((unit k).transfer f).s ⟶ (unitNeg k).s.conj =>
    p.f (tmul (Alg2.flip f.N).str ((unit k).s.M ≫ f.N).str n
      (tmul (unit k).s.M.str f.N.str (1 : k) n))) h
  have h₂ : ((-1 : kˣ) : k) • φ.hom.f (tmul (Alg2.flip f.N).str ((unit k).s.M ≫ f.N).str n
      (tmul (unit k).s.M.str f.N.str (1 : k) n)) =
      φ.hom.f (tmul (Alg2.flip f.N).str ((unit k).s.M ≫ f.N).str n
        (tmul (unit k).s.M.str f.N.str (1 : k) n)) := h₁
  have h₃ : φ.hom.f (tmul (Alg2.flip f.N).str ((unit k).s.M ≫ f.N).str n
      (tmul (unit k).s.M.str f.N.str (1 : k) n)) = 0 := by
    rw [Units.val_neg, Units.val_one, neg_one_smul, neg_eq_iff_add_eq_zero, ← two_smul k] at h₂
    exact (smul_eq_zero.1 h₂).resolve_left h2
  have h₄ : tmul (Alg2.flip f.N).str ((unit k).s.M ≫ f.N).str n
      (tmul (unit k).s.M.str f.N.str (1 : k) n) = 0 :=
    (congrArg (fun p : ((unit k).transfer f).s ⟶ ((unit k).transfer f).s =>
      p.f (tmul (Alg2.flip f.N).str ((unit k).s.M ≫ f.N).str n
        (tmul (unit k).s.M.str f.N.str (1 : k) n))) φ.hom_inv_id).symm.trans
      ((congrArg φ.inv.f h₃).trans (map_zero φ.inv.f))
  have h₅ : f.pairB (f.M.str.rsmul (op (1 * (f.pairA n m * 1))) m) n = 0 :=
    (Alg2.opEquiv (Alg2.of k k)).injective
      (((Context.transfer_unit_inv_tmul f (unit k).s n (1 : k) n m (1 : k) m).symm.trans
        ((congrArg (fun x => (Context.transfer f (unit k).s).unit.inv
          (tmul (Context.transfer f (unit k).s).M.str (Context.transfer f (unit k).s).N.str x
            (tmul (f.M ≫ (unit k).s.N).str (Alg2.flip f.M).str
              (tmul f.M.str (unit k).s.N.str m (1 : k)) m))) h₄).trans
          ((congrArg _ (LinearMap.map_zero₂ _ _)).trans (map_zero _)))).trans (map_zero _).symm)
  rw [one_mul, mul_one, f.rsmul_pairA, f.pairB_lsmul, f.pairB_eq_pairA] at h₅
  exact hnm (mul_self_eq_zero.1 h₅)

end Stellar

end Morita
