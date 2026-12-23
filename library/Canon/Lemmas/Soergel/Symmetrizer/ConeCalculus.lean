import Canon.Lemmas.Soergel.Symmetrizer.Interface
import Canon.Lemmas.Soergel.ConeHomology
import Canon.Lemmas.Soergel.TensorTwist

/-!
# The calculus of mapping cones of complexes of graded bimodules

The predicate `Soergel.BimoduleComplex.IsCone C M N` says that `C` is homotopy equivalent to the
mapping cone of some chain map `M → N`. This file contains the operations under which it is
stable, and the transport of evenness of the triply graded homology along isomorphisms. The
parity argument for the last term of a cone, `IsCone.isEvenFree_target`, is in
`Canon.Lemmas.Soergel.Symmetrizer.GrowthRule`.

* `isCone_iff_exists_mcone`: the predicate in terms of `mcone`;
* `mcone_htpyEquiv_postcomp`, `mcone_htpyEquiv_precomp`: the cone of `f` is homotopy equivalent
  to the cones of `β ∘ f` and of `f ∘ α` for homotopy equivalences `α`, `β`;
* `IsCone.tensorLeft`, `IsCone.shift`, `IsCone.congr`;
* `HHH.IsEvenFree.of_nonempty_linearEquiv`: transport of evenness.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section Mcone

variable {C M N : BimoduleComplex k n}

/-- Two twisting maps with the same underlying linear map are equal. -/
theorem TwistMap.ext' {φ ψ : TwistMap M N} (h : φ.toFun = ψ.toFun) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  rfl

/-- A twisting map from `M`, moved one step down in homological degree, to `N` is a chain map
from `M` to `N` of bidegree `(0, 0)`. -/
theorem TwistMap.isChainMap (φ : TwistMap (M.shift 0 (-1)) N) :
    IsChainMap M N 0 0 (φ.toFun ∘ₗ (unshift M 0 (-1)).symm.toLinearMap) where
  toIsBimodHom := (φ.isBimodHom.comp (isBimodHom_unshift_symm M 0 (-1))).congr_deg (by norm_num)
    (by norm_num)
  d_apply m := by
    have h := φ.anti ((unshift M 0 (-1)).symm m)
    have h2 : (M.shift 0 (-1)).d ((unshift M 0 (-1)).symm m) =
        -(unshift M 0 (-1)).symm (M.d m) := by
      apply (unshift M 0 (-1)).injective
      rw [unshift_d]
      simp
    rw [h2, map_neg] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Int.negOnePow_zero, Units.val_one,
      Int.cast_one, one_smul]
    linear_combination (norm := module) h

/-- The complex `C` is a mapping cone of a map from `M` to `N` exactly when it is homotopy
equivalent to the mapping cone of a chain map `M → N` of bidegree `(0, 0)`. -/
theorem isCone_iff_exists_mcone :
    IsCone C M N ↔ ∃ (f : M.carrier →ₗ[k] N.carrier) (hf : IsChainMap M N 0 0 f),
      HtpyEquiv C (mcone f hf) := by
  constructor
  · rintro ⟨φ, h⟩
    refine ⟨_, φ.isChainMap, ?_⟩
    have e : φ.isChainMap.twistMap = φ := TwistMap.ext' (LinearMap.ext fun _ => rfl)
    rw [mcone, e]
    exact h
  · rintro ⟨f, hf, h⟩
    exact ⟨hf.twistMap, h⟩

end Mcone

section Congr

variable {M M' N N' : BimoduleComplex k n} {f : M.carrier →ₗ[k] N.carrier}

/-- The defect `ε = f h - h' f` of the data of a homotopy equivalence: a bimodule map of
homological degree `-1` that anticommutes with the differentials. -/
theorem HtpyData.exists_defect (e : HtpyData M N) :
    ∃ ε : M.carrier →ₗ[k] N.carrier, (∀ m, ε m = e.f (e.h m) - e.h' (e.f m)) ∧
      IsBimodHom M N 0 (-1) ε ∧ ∀ m, N.d (ε m) + ε (M.d m) = 0 := by
  refine ⟨e.f ∘ₗ e.h - e.h' ∘ₗ e.f, fun m => rfl,
    ((e.hf.comp e.hh).congr_deg (by norm_num) (by norm_num)).sub
      ((e.hh'.comp e.hf).congr_deg (by norm_num) (by norm_num)), fun m => ?_⟩
  have h2 := e.fg (e.f m)
  have h3 := congrArg e.f (e.gf m)
  simp only [map_sub, map_add, e.f_d] at h3
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, e.f_d]
  linear_combination (norm := module) h2 - h3

/-- The mapping cone of `f` is homotopy equivalent to the mapping cone of `β ∘ f` for a homotopy
equivalence `β` out of the target of `f`. -/
theorem mcone_htpyEquiv_postcomp (hf : IsChainMap M N 0 0 f) (e : HtpyData N N')
    (hf' : IsChainMap M N' 0 0 (e.f ∘ₗ f)) :
    HtpyEquiv (mcone f hf) (mcone (e.f ∘ₗ f) hf') := by
  obtain ⟨ε, hεx, hεhom, hεd⟩ := e.exists_defect
  refine ⟨{ f := mcone.inl ∘ₗ mcone.fst + mcone.inr ∘ₗ e.f ∘ₗ mcone.snd
            g := mcone.inl ∘ₗ mcone.fst +
              mcone.inr ∘ₗ (e.g ∘ₗ mcone.snd + e.h ∘ₗ f ∘ₗ mcone.fst)
            h := mcone.inr ∘ₗ e.h ∘ₗ mcone.snd
            h' := mcone.inr ∘ₗ
              ((e.h' + ε ∘ₗ e.g) ∘ₗ mcone.snd + ε ∘ₗ e.h ∘ₗ f ∘ₗ mcone.fst)
            hf := ?_
            hg := ?_
            hh := ?_
            hh' := ?_
            f_d := fun u => ?_
            g_d := fun u => ?_
            gf := fun u => ?_
            fg := fun u => ?_ }⟩
  · exact ((mcone.inl_isBimodHom.comp mcone.fst_isBimodHom).congr_deg (by norm_num)
      (by norm_num)).add ((mcone.inr_isBimodHom.comp (e.hf.comp mcone.snd_isBimodHom)).congr_deg
      (by norm_num) (by norm_num))
  · have h2 : IsBimodHom (mcone (e.f ∘ₗ f) hf') N 0 0
        (e.g ∘ₗ mcone.snd + e.h ∘ₗ f ∘ₗ mcone.fst) :=
      ((e.hg.comp mcone.snd_isBimodHom).congr_deg (by norm_num) (by norm_num)).add
        ((e.hh.comp (hf.toIsBimodHom.comp mcone.fst_isBimodHom)).congr_deg (by norm_num)
          (by norm_num))
    exact ((mcone.inl_isBimodHom.comp mcone.fst_isBimodHom).congr_deg (by norm_num)
      (by norm_num)).add ((mcone.inr_isBimodHom.comp h2).congr_deg (by norm_num) (by norm_num))
  · exact (mcone.inr_isBimodHom.comp (e.hh.comp mcone.snd_isBimodHom)).congr_deg (by norm_num)
      (by norm_num)
  · have h2 : IsBimodHom (mcone (e.f ∘ₗ f) hf') N' 0 (-1)
        ((e.h' + ε ∘ₗ e.g) ∘ₗ mcone.snd + ε ∘ₗ e.h ∘ₗ f ∘ₗ mcone.fst) :=
      (((e.hh'.add ((hεhom.comp e.hg).congr_deg (by norm_num) (by norm_num))).comp
        mcone.snd_isBimodHom).congr_deg (by norm_num) (by norm_num)).add
        ((hεhom.comp (e.hh.comp (hf.toIsBimodHom.comp mcone.fst_isBimodHom))).congr_deg
          (by norm_num) (by norm_num))
    exact (mcone.inr_isBimodHom.comp h2).congr_deg (by norm_num) (by norm_num)
  · refine mcone.ext ?_ ?_
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, mcone.fst_d, mcone.snd_d,
        mcone.fst_inl, mcone.fst_inr, map_neg, map_zero, add_zero, neg_zero, e.f_d]
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, mcone.fst_d, mcone.snd_d,
        mcone.fst_inl, mcone.fst_inr, mcone.snd_inl, mcone.snd_inr, map_neg, map_zero, add_zero,
        zero_add, neg_zero, e.f_d]
  · refine mcone.ext ?_ ?_
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, mcone.fst_d, mcone.snd_d,
        mcone.fst_inl, mcone.fst_inr, map_neg, map_zero, add_zero, neg_zero, e.g_d]
    · have h1 := e.gf (f (mcone.fst u))
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, mcone.fst_d, mcone.snd_d,
        mcone.fst_inl, mcone.fst_inr, mcone.snd_inl, mcone.snd_inr, map_neg, map_zero, add_zero,
        zero_add, neg_zero, e.g_d, hf.comm]
      linear_combination (norm := module) h1
  · refine mcone.ext ?_ ?_
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, map_sub, mcone.fst_d,
        mcone.snd_d, mcone.fst_inl, mcone.fst_inr, mcone.snd_inl, mcone.snd_inr, map_zero, add_zero,
        zero_add, sub_self, neg_zero]
    · have h1 := e.gf (mcone.snd u)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, map_sub, mcone.snd_d,
        mcone.fst_inl, mcone.fst_inr, mcone.snd_inl, mcone.snd_inr, map_zero, add_zero, zero_add]
      linear_combination (norm := module) h1
  · refine mcone.ext ?_ ?_
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, map_sub, mcone.fst_d,
        mcone.snd_d, mcone.fst_inl, mcone.fst_inr, mcone.snd_inl, mcone.snd_inr, map_neg, map_zero,
        add_zero, zero_add, sub_self, neg_zero]
    · have F1 := e.fg (mcone.snd u)
      have F2 := hεd (e.g (mcone.snd u))
      have F3 := hεx (f (mcone.fst u))
      have F4 := congrArg ε (e.gf (f (mcone.fst u)))
      have F5 := hεd (e.h (f (mcone.fst u)))
      simp only [map_sub, map_add] at F4
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, map_sub, mcone.fst_d,
        mcone.snd_d, mcone.fst_inl, mcone.fst_inr, mcone.snd_inl, mcone.snd_inr, map_neg, map_zero,
        add_zero, zero_add, e.g_d, hf.comm]
      linear_combination (norm := module) F1 - F2 - F3 - F4 - F5

/-- The mapping cone of `f ∘ α` is homotopy equivalent to the mapping cone of `f` for a homotopy
equivalence `α` into the source of `f`. -/
theorem mcone_htpyEquiv_precomp (hf : IsChainMap M N 0 0 f) (e : HtpyData M' M)
    (hf' : IsChainMap M' N 0 0 (f ∘ₗ e.f)) :
    HtpyEquiv (mcone (f ∘ₗ e.f) hf') (mcone f hf) := by
  obtain ⟨ε, hεx, hεhom, hεd⟩ := e.exists_defect
  refine ⟨{ f := mcone.inl ∘ₗ e.f ∘ₗ mcone.fst + mcone.inr ∘ₗ mcone.snd
            g := mcone.inl ∘ₗ e.g ∘ₗ mcone.fst +
              mcone.inr ∘ₗ (mcone.snd - f ∘ₗ e.h' ∘ₗ mcone.fst)
            h := -(mcone.inl ∘ₗ (e.h - e.g ∘ₗ ε) ∘ₗ mcone.fst) -
              mcone.inr ∘ₗ f ∘ₗ e.h' ∘ₗ ε ∘ₗ mcone.fst
            h' := -(mcone.inl ∘ₗ e.h' ∘ₗ mcone.fst)
            hf := ?_
            hg := ?_
            hh := ?_
            hh' := ?_
            f_d := fun u => ?_
            g_d := fun u => ?_
            gf := fun u => ?_
            fg := fun u => ?_ }⟩
  · exact ((mcone.inl_isBimodHom.comp (e.hf.comp mcone.fst_isBimodHom)).congr_deg (by norm_num)
      (by norm_num)).add ((mcone.inr_isBimodHom.comp mcone.snd_isBimodHom).congr_deg
      (by norm_num) (by norm_num))
  · have h2 : IsBimodHom (mcone f hf) N 0 0 (mcone.snd - f ∘ₗ e.h' ∘ₗ mcone.fst) :=
      mcone.snd_isBimodHom.sub
        ((hf.toIsBimodHom.comp (e.hh'.comp mcone.fst_isBimodHom)).congr_deg (by norm_num)
          (by norm_num))
    exact ((mcone.inl_isBimodHom.comp (e.hg.comp mcone.fst_isBimodHom)).congr_deg (by norm_num)
      (by norm_num)).add ((mcone.inr_isBimodHom.comp h2).congr_deg (by norm_num) (by norm_num))
  · have h1 : IsBimodHom M' M' 0 (-1) (e.h - e.g ∘ₗ ε) :=
      e.hh.sub ((e.hg.comp hεhom).congr_deg (by norm_num) (by norm_num))
    have h2 : IsBimodHom (mcone (f ∘ₗ e.f) hf') N 0 (-1) (f ∘ₗ e.h' ∘ₗ ε ∘ₗ mcone.fst) :=
      (hf.toIsBimodHom.comp (e.hh'.comp (hεhom.comp mcone.fst_isBimodHom))).congr_deg
        (by norm_num) (by norm_num)
    exact (((mcone.inl_isBimodHom.comp (h1.comp mcone.fst_isBimodHom)).congr_deg (by norm_num)
      (by norm_num)).neg).sub ((mcone.inr_isBimodHom.comp h2).congr_deg (by norm_num)
      (by norm_num))
  · exact ((mcone.inl_isBimodHom.comp (e.hh'.comp mcone.fst_isBimodHom)).congr_deg (by norm_num)
      (by norm_num)).neg
  · refine mcone.ext ?_ ?_
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, mcone.fst_d, mcone.snd_d,
        mcone.fst_inl, mcone.fst_inr, map_neg, map_zero, add_zero, neg_zero, e.f_d]
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, mcone.fst_d, mcone.snd_d,
        mcone.fst_inl, mcone.fst_inr, mcone.snd_inl, mcone.snd_inr, map_neg, map_zero, add_zero,
        zero_add, neg_zero, e.f_d]
  · refine mcone.ext ?_ ?_
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, mcone.fst_d, mcone.fst_inl,
        mcone.fst_inr, map_neg, map_zero, add_zero, neg_zero, e.g_d]
    · have h1 := congrArg f (e.fg (mcone.fst u))
      simp only [map_sub, map_add, hf.comm] at h1
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add, map_sub,
        mcone.fst_d, mcone.snd_d, mcone.fst_inl, mcone.fst_inr, mcone.snd_inl, mcone.snd_inr,
        map_neg, map_zero, add_zero, zero_add, neg_zero]
      linear_combination (norm := module) -h1
  · refine mcone.ext ?_ ?_
    · have h1 := e.gf (mcone.fst u)
      have h2 := congrArg e.g (hεd (mcone.fst u))
      simp only [map_add, map_zero, e.g_d] at h2
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, map_add, map_sub, mcone.fst_d, mcone.fst_inl, mcone.fst_inr,
        mcone.snd_inl, mcone.snd_inr, map_neg, map_zero, add_zero, zero_add, neg_zero, sub_zero,
        neg_neg]
      linear_combination (norm := module) h1 + h2
    · have F1 := congrArg f (hεx (mcone.fst u))
      have F2 := congrArg f (e.fg (ε (mcone.fst u)))
      have F3 := congrArg (f ∘ₗ e.h') (hεd (mcone.fst u))
      simp only [map_sub] at F1
      simp only [map_sub, map_add, hf.comm] at F2
      simp only [LinearMap.comp_apply, map_add, map_zero] at F3
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, map_add, map_sub, mcone.fst_d, mcone.snd_d, mcone.fst_inl,
        mcone.fst_inr, mcone.snd_inl, mcone.snd_inr, map_neg, map_zero, add_zero, zero_add,
        sub_zero, neg_neg]
      linear_combination (norm := module) -F1 - F2 - F3
  · refine mcone.ext ?_ ?_
    · have h1 := e.fg (mcone.fst u)
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, map_add, map_sub, mcone.fst_d, mcone.fst_inl, mcone.fst_inr,
        mcone.snd_inl, mcone.snd_inr, map_neg, map_zero, add_zero, zero_add, sub_zero, neg_neg]
      linear_combination (norm := module) h1
    · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, map_add, map_sub, mcone.fst_d, mcone.snd_d, mcone.fst_inl,
        mcone.fst_inr, mcone.snd_inl, mcone.snd_inr, map_neg, map_zero, add_zero, zero_add, neg_neg]
      module

end Congr

section Stability

variable {C M N : BimoduleComplex k n}

/-- Tensoring a mapping cone on the left with a complex gives a mapping cone. -/
theorem IsCone.tensorLeft (h : IsCone C M N) (X : BimoduleComplex k n) :
    IsCone (X.tensor C) (X.tensor M) (X.tensor N) := by
  obtain ⟨f, hf, e⟩ := isCone_iff_exists_mcone.1 h
  exact isCone_iff_exists_mcone.2 ⟨_, hf.tensorLeft X,
    ((HtpyEquiv.refl X).tensor e).trans (tensor_mcone_htpyEquiv X hf)⟩

/-- Being a mapping cone of a map from `M` to `N` only depends on the homotopy types of `M` and
of `N`. -/
theorem IsCone.congr {M' N' : BimoduleComplex k n} (h : IsCone C M N) (eM : HtpyEquiv M M')
    (eN : HtpyEquiv N N') : IsCone C M' N' := by
  obtain ⟨f, hf, e⟩ := isCone_iff_exists_mcone.1 h
  obtain ⟨eM⟩ := eM
  obtain ⟨eN⟩ := eN
  have hf1 : IsChainMap M N' 0 0 (eN.f ∘ₗ f) :=
    (eN.isChainMap_f.comp hf).congr_deg (add_zero 0) (add_zero 0)
  have hf2 : IsChainMap M' N' 0 0 ((eN.f ∘ₗ f) ∘ₗ eM.symm.f) :=
    (hf1.comp eM.symm.isChainMap_f).congr_deg (add_zero 0) (add_zero 0)
  exact isCone_iff_exists_mcone.2 ⟨_, hf2, (e.trans (mcone_htpyEquiv_postcomp hf eN hf1)).trans
    (mcone_htpyEquiv_precomp hf1 eM.symm hf2).symm⟩

/-- A shift of a mapping cone is a mapping cone of the shifted complexes. -/
theorem IsCone.shift (h : IsCone C M N) (a b : ℤ) :
    IsCone (C.shift a b) (M.shift a b) (N.shift a b) :=
  ((h.tensorLeft ((regular k n).shift a b)).congr (HtpyEquiv.shiftRegularTensor M a b)
    (HtpyEquiv.shiftRegularTensor N a b)).of_htpyEquiv (HtpyEquiv.shiftRegularTensor C a b).symm

end Stability

end BimoduleComplex

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- Transport of evenness along isomorphisms of the homology that keep the parity: if the triply
graded homology of `N` is even and free, and every piece of the homology of `M` is isomorphic to
a piece of that of `N`, odd homological degrees going to odd ones, then the homology of `M` is
even and free. -/
theorem HHH.IsEvenFree.of_nonempty_linearEquiv {m : ℕ} {M : BimoduleComplex k n}
    {N : BimoduleComplex k m} (hN : HHH.IsEvenFree N)
    (e : ∀ a j b : ℤ, ∃ a' j' b' : ℤ, (Odd b → Odd b') ∧
      Nonempty (HHH M a j b ≃ₗ[k] HHH N a' j' b')) : HHH.IsEvenFree M := by
  intro a j b
  obtain ⟨a', j', b', hb, ⟨e⟩⟩ := e a j b
  obtain ⟨h1, h2, h3⟩ := hN a' j' b'
  exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, fun hodd => by
    have := h3 (hb hodd)
    exact e.toEquiv.subsingleton⟩

/-- A twisted direct sum is the complex `(A → B)` of its twisting map. -/
theorem BimoduleComplex.twist_eq_cone {A B : BimoduleComplex k n} (φ : TwistMap A B) :
    ∃ (hf : A.IsHom B 1 φ.toFun) (hd : B.d ∘ₗ φ.toFun + φ.toFun ∘ₗ A.d = 0),
      twist A B φ = cone A B φ.toFun hf hd :=
  ⟨(isBimodHom_zero_iff_isHom 1 _).1 φ.isBimodHom, LinearMap.ext fun m => by
    have h := φ.anti m
    rw [add_comm] at h
    exact h, rfl⟩

end Soergel
