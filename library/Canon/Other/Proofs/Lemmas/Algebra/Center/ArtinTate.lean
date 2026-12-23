import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The Artin–Tate lemma for the centre of an algebra

An affine algebra over a Noetherian ring that is finite over its centre has an affine centre.
-/

namespace Canon

variable (k A : Type*) [CommRing k] [IsNoetherianRing k] [Ring A] [Algebra k A]

/-- **Artin–Tate lemma**: if an affine algebra over a Noetherian ring is module-finite over its
centre, then its centre is an affine algebra. -/
theorem finiteType_center [Algebra.FiniteType k A] [Module.Finite (Subalgebra.center k A) A] :
    Algebra.FiniteType k (Subalgebra.center k A) := by
  classical
  obtain ⟨G, hG⟩ := Algebra.FiniteType.out (R := k) (A := A)
  obtain ⟨B, hB⟩ := Module.Finite.fg_top (R := Subalgebra.center k A) (M := A)
  let T : Finset A := insert 1 G ∪ Finset.image₂ (· * ·) B B
  have hmem : ∀ a : A, a ∈ Submodule.span (Subalgebra.center k A) (B : Set A) := fun a => by
    rw [hB]; exact Submodule.mem_top
  choose coef _ hsum using fun a => Submodule.mem_span_finset.1 (hmem a)
  let S : Finset (Subalgebra.center k A) := Finset.image₂ (fun t b => coef t b) T B
  let C := Algebra.adjoin k (S : Set (Subalgebra.center k A))
  have hCfg : C.FG := ⟨S, rfl⟩
  have : Algebra.FiniteType k C := (Subalgebra.fg_iff_finiteType _).1 hCfg
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  let M : Submodule C A := Submodule.span C (B : Set A)
  have hT : ∀ t ∈ T, t ∈ M := by
    intro t ht
    rw [← hsum t]
    refine Submodule.sum_mem _ fun b hb => ?_
    have hc : coef t b ∈ C := Algebra.subset_adjoin (Finset.mem_image₂_of_mem ht hb)
    exact M.smul_mem ⟨coef t b, hc⟩ (Submodule.subset_span hb)
  have hone : (1 : A) ∈ M := hT 1 (by simp [T])
  have hmul : ∀ {x y}, x ∈ M → y ∈ M → x * y ∈ M := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem b hb =>
      induction hy using Submodule.span_induction with
      | mem b' hb' =>
        exact hT _ (Finset.mem_union_right _ (Finset.mem_image₂_of_mem hb hb'))
      | zero => simp
      | add _ _ _ _ h h' => rw [mul_add]; exact M.add_mem h h'
      | smul c y _ h =>
        have e : b * c • y = c • (b * y) := by
          change b * ((c : Subalgebra.center k A) * y : A) = (c : Subalgebra.center k A) * (b * y)
          rw [← mul_assoc, Subalgebra.mem_center_iff.1 c.1.2 b, mul_assoc]
        rw [e]; exact M.smul_mem c h
    | zero => simp
    | add _ _ _ _ h h' => rw [add_mul]; exact M.add_mem h h'
    | smul c x _ h =>
      have e : c • x * y = c • (x * y) := mul_assoc _ _ _
      rw [e]; exact M.smul_mem c h
  have htop : M = ⊤ := Submodule.eq_top_iff'.2 fun a => by
    have ha : a ∈ Algebra.adjoin k (G : Set A) := by rw [hG]; exact Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem g hg => exact hT g (by simp [T, Finset.mem_coe.1 hg])
    | algebraMap r =>
      have e : algebraMap k A r = (algebraMap k C r) • (1 : A) := (mul_one _).symm
      rw [e]
      exact M.smul_mem _ hone
    | add _ _ _ _ h h' => exact M.add_mem h h'
    | mul _ _ _ _ h h' => exact hmul h h'
  have : Module.Finite C A := ⟨⟨B, htop⟩⟩
  have : IsNoetherian C A := isNoetherian_of_isNoetherianRing_of_finite C A
  let ι : Subalgebra.center k A →ₗ[C] A :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : Module.Finite C (Subalgebra.center k A) :=
    Module.Finite.of_injective ι Subtype.val_injective
  exact Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k C)
    (inferInstance : Algebra.FiniteType C (Subalgebra.center k A))

end Canon
