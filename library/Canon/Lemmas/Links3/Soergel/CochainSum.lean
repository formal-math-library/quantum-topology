import Canon.Lemmas.Checks.Soergel.ComplexEquivalence
import Canon.Soergel.HomotopyData
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# Cochains between complexes of bimodules as maps of the direct sums of the terms

A cochain of degree `q` between two complexes of graded bimodules is a family of maps from the terms
of the first to those of the second that raise the homological degree by `q`. It is the same as one
bigraded map between the direct sums of the terms.
-/

open CategoryTheory CochainComplex.HomComplex Soergel BimoduleComplex Checks.SoergelComplexes

noncomputable section

namespace Published3.CochainSum

variable {k : Type} [CommRing k] {n : ℕ} {C D : CochainComplex (GradedBimodule k n) ℤ} {q : ℤ}

/-- Two maps on the direct sum of the terms that agree on the terms are equal. -/
theorem ext {M : BimoduleComplex k n} {f g : (total C).carrier →ₗ[k] M.carrier}
    (h : ∀ b m, f (summand C b m) = g (summand C b m)) : f = g :=
  DirectSum.linearMap_ext k fun b => LinearMap.ext (h b)

/-- The inclusions of the terms into their direct sum are injective. -/
theorem summand_injective (b : ℤ) : Function.Injective (summand C b) :=
  Internal.lof_injective (fun b => (C.X b).carrier) b

/-- The left multiplications by the variables on the terms. -/
theorem xl_summand (i : Fin n) (b : ℤ) (m : (C.X b).carrier) :
    (total C).xl i (summand C b m) = summand C b ((C.X b).mulLeft i m) :=
  DirectSum.lmap_lof (fun b => (C.X b).mulLeft i) b m

/-- The right multiplications by the variables on the terms. -/
theorem xr_summand (i : Fin n) (b : ℤ) (m : (C.X b).carrier) :
    (total C).xr i (summand C b m) = summand C b ((C.X b).mulRight i m) :=
  DirectSum.lmap_lof (fun b => (C.X b).mulRight i) b m

/-- The differential on the terms. -/
theorem d_summand {b c : ℤ} (h : b + 1 = c) (m : (C.X b).carrier) :
    (total C).d (summand C b m) = summand C c (GradedBimodule.linear (C.d b c) m) := by
  subst h
  exact totalD_lof C b m

/-- The map between the direct sums of the terms that a cochain gives. -/
def toLinear (z : Cochain C D q) : (total C).carrier →ₗ[k] (total D).carrier :=
  DirectSum.toModule k ℤ _ fun b => summand D (b + q) ∘ₗ GradedBimodule.linear (z.v b (b + q) rfl)

/-- The map of a cochain on an element of one of the terms. -/
theorem toLinear_summand (z : Cochain C D q) {b c : ℤ} (h : b + q = c) (m : (C.X b).carrier) :
    toLinear z (summand C b m) = summand D c (GradedBimodule.linear (z.v b c h) m) := by
  subst h
  exact DirectSum.toModule_lof (φ := fun b => summand D (b + q) ∘ₗ
    GradedBimodule.linear (z.v b (b + q) rfl)) k b m

/-- The map of a sum of cochains. -/
theorem toLinear_add (z w : Cochain C D q) : toLinear (z + w) = toLinear z + toLinear w :=
  ext fun b m => by
    rw [LinearMap.add_apply, toLinear_summand _ rfl, toLinear_summand _ rfl, toLinear_summand _ rfl,
      ← map_add]
    rfl

/-- The map of a cochain is a homomorphism of bigraded bimodules. -/
theorem isBimodHom_toLinear (z : Cochain C D q) :
    IsBimodHom (total C) (total D) 0 q (toLinear z) where
  xl i := LinearMap.congr_fun (f := toLinear z ∘ₗ (total C).xl i)
    (g := (total D).xl i ∘ₗ toLinear z) (ext fun b m => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, xl_summand, toLinear_summand z rfl,
        toLinear_summand z rfl, xl_summand]
      exact congrArg _ (LinearMap.congr_fun (GradedBimodule.linear_mulLeft (z.v b _ rfl) i) m))
  xr i := LinearMap.congr_fun (f := toLinear z ∘ₗ (total C).xr i)
    (g := (total D).xr i ∘ₗ toLinear z) (ext fun b m => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, xr_summand, toLinear_summand z rfl,
        toLinear_summand z rfl, xr_summand]
      exact congrArg _ (LinearMap.congr_fun (GradedBimodule.linear_mulRight (z.v b _ rfl) i) m))
  mem a b m hm := by
    obtain ⟨v, hv, rfl⟩ := hm
    rw [add_zero]
    exact ⟨_, (z.v b (b + q) rfl).2.2.2 a v hv, (toLinear_summand z rfl v).symm⟩

/-- The map of a cochain determines it. -/
theorem toLinear_injective : Function.Injective (toLinear (C := C) (D := D) (q := q)) := by
  intro z w h
  ext b c hbc
  refine Subtype.ext (AddMonoidHom.ext fun m => summand_injective c ?_)
  have h' := LinearMap.congr_fun h (summand C b m)
  rwa [toLinear_summand z hbc, toLinear_summand w hbc] at h'

/-- Every homomorphism of bigraded bimodules between the direct sums is the map of a cochain. -/
theorem exists_toLinear_eq {f : (total C).carrier →ₗ[k] (total D).carrier}
    (hf : IsBimodHom (total C) (total D) 0 q f) : ∃ z : Cochain C D q, toLinear z = f := by
  let g (b c : ℤ) : (C.X b).carrier →ₗ[k] (D.X c).carrier :=
    DirectSum.component k ℤ (fun b => (D.X b).carrier) c ∘ₗ f ∘ₗ summand C b
  have hp (a b c : ℤ) (h : b + q = c) (v : (C.X b).carrier) (hv : v ∈ (C.X b).piece a) :
      ∃ w ∈ (D.X c).piece a, summand D c w = f (summand C b v) := by
    subst h
    have h := hf.mem a b _ ⟨v, hv, rfl⟩
    rwa [add_zero] at h
  have hg (b c : ℤ) (h : b + q = c) (m : (C.X b).carrier) :
      f (summand C b m) = summand D c (g b c m) := by
    refine LinearMap.congr_fun (f := f ∘ₗ summand C b) (g := summand D c ∘ₗ g b c)
      (Internal.ext_of_isInternal _ (C.X b).isInternal fun a v hv => ?_) m
    obtain ⟨w, -, hw⟩ := hp a b c h v hv
    have hg : g b c v = w :=
      (congrArg (DirectSum.component k ℤ (fun b => (D.X b).carrier) c) hw.symm).trans
        (DirectSum.component.lof_self (M := fun b => (D.X b).carrier) k c w)
    exact hw.symm.trans (congrArg _ hg.symm)
  refine ⟨Cochain.mk fun b c h => GradedBimodule.homMk (g b c)
    (fun i m => summand_injective c ?_) (fun i m => summand_injective c ?_) fun a m hm => ?_,
    ext fun b m => ?_⟩
  · rw [← hg b c h, ← xl_summand, ← xl_summand, ← hg b c h, hf.xl]
  · rw [← hg b c h, ← xr_summand, ← xr_summand, ← hg b c h, hf.xr]
  · obtain ⟨w, hw, h'⟩ := hp a b c h m hm
    rw [hg b c h] at h'
    rwa [← summand_injective c h']
  · exact (toLinear_summand _ rfl m).trans (hg b _ rfl m).symm

/-- The map of the differential of a cochain is its supercommutator with the differentials. -/
theorem toLinear_δ (z : Cochain C D q) :
    toLinear (δ q (q + 1) z) =
      (total D).d ∘ₗ toLinear z - (q.negOnePow : ℤ) • toLinear z ∘ₗ (total C).d := by
  refine ext fun b m => ?_
  rw [toLinear_summand _ (show b + (q + 1) = b + q + 1 by ring), LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, toLinear_summand z rfl,
    d_summand rfl, d_summand rfl, toLinear_summand z (show b + 1 + q = b + q + 1 by ring),
    ← map_zsmul, ← map_sub]
  refine congrArg _ ?_
  have h := δ_v q (q + 1) rfl z b (b + q + 1) (by ring) (b + q) (b + 1) (by ring) rfl
  refine (DFunLike.congr_fun (congrArg Subtype.val h) m).trans ?_
  rw [Int.negOnePow_succ]
  rcases Int.even_or_odd q with hq | hq
  · rw [Int.negOnePow_even _ hq, Units.neg_smul, Units.val_one, one_smul, one_smul,
      ← sub_eq_add_neg]
    rfl
  · rw [Int.negOnePow_odd _ hq, neg_neg, Units.val_neg, Units.val_one, neg_smul, one_smul, one_smul,
      sub_neg_eq_add]
    rfl

end Published3.CochainSum
