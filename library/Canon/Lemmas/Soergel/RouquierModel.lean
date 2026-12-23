/-
The model of a Rouquier complex and the Hochschild homology of its terms.
-/
import Canon.Lemmas.Soergel.Basic
import Mathlib.RingTheory.Finiteness.Prod
import Canon.Lemmas.Soergel.Invariance
import Canon.Lemmas.Soergel.Minimal
import Canon.Lemmas.Soergel.KoszulChain

/-!
# The model of a Rouquier complex and the Hochschild homology of its terms

The Hochschild homology of the term of homological degree `b` of a complex of graded bimodules
does not depend on the differential of the complex, only on the graded bimodule underlying it.
This file records what that gives for the Rouquier complex of a braid word, computed in the model
in which every letter is one of the functors `Fp`, `Fm`.

## Main definitions

* `Soergel.BimoduleComplex.GrSum X A B a b a' b'`: a decomposition of the graded bimodule
  underlying `X` into those underlying `A` and `B`, with shifts of the bidegrees.
* `Soergel.BimoduleComplex.modelOn w Z`: the functors `Fp`, `Fm` of the letters of the word `w`
  applied to `Z`; `Soergel.rouquierModel k n w` is the case `Z = R`.
* `Soergel.BimoduleComplex.PieceBound X c`: the parts of `X` are finitely generated and vanish
  in internal degrees below `-c` and in homological degrees outside `[-c, c]`.

## Main results

* `Soergel.BimoduleComplex.GrSum.hochschildHomologyEquiv`: the Hochschild homology of a sum of
  graded bimodules is the product of the Hochschild homologies of the summands.
* `Soergel.rouquierEH_htpyEquiv_rouquierModel`: the Rouquier complex of a word is homotopy
  equivalent to its model.
* `Soergel.pieceBound_rouquierModel`: the bounds for the model of a word, by its length.
* `Soergel.nonempty_hochschildHomology_rouquierModel_pos` and
  `Soergel.nonempty_hochschildHomology_rouquierModel_neg`: at a letter `σᵢ` or `σᵢ⁻¹` of a word
  the Hochschild homology of the terms of the model splits into the part with the bimodule `B_i`
  in the place of the letter and the Hochschild homology of the terms of the model of the word
  without the letter, shifted by `(1, -1)` or by `(-1, 1)`.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- A linear map that intertwines two families of endomorphisms intertwines their Koszul
differentials. -/
theorem koszulDiff_compLeft_of_comm {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (θ : Fin n → V →ₗ[k] V) (θ' : Fin n → W →ₗ[k] W) (g : V →ₗ[k] W)
    (hg : ∀ i v, g (θ i v) = θ' i (g v)) (f : Finset (Fin n) → V) :
    koszulDiff θ' (g.compLeft (Finset (Fin n)) f) =
      g.compLeft (Finset (Fin n)) (koszulDiff θ f) := by
  funext J
  simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compLeft_apply,
    Function.comp_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact (hg _ _).symm

namespace BimoduleComplex

/-- A decomposition of the graded bimodule underlying `X` into those underlying `A` and `B`,
with the bidegrees shifted by `(a, b)` on `A` and by `(a', b')` on `B`: a linear equivalence of
`X` with the product of `A` and `B` that commutes with the left and right multiplications by
the variables and identifies the part of bidegree `(p, q)` of `X` with the product of the parts
of bidegrees `(p + a, q + b)` and `(p + a', q + b')`.  The differentials play no role. -/
structure GrSum (X A B : BimoduleComplex k n) (a b a' b' : ℤ) where
  /-- The underlying linear equivalence. -/
  e : X.carrier ≃ₗ[k] A.carrier × B.carrier
  xl : ∀ i x, e (X.xl i x) = (A.xl i (e x).1, B.xl i (e x).2)
  xr : ∀ i x, e (X.xr i x) = (A.xr i (e x).1, B.xr i (e x).2)
  mem : ∀ p q x, x ∈ X.piece p q ↔
    (e x).1 ∈ A.piece (p + a) (q + b) ∧ (e x).2 ∈ B.piece (p + a') (q + b')

namespace GrSum

variable {X A B : BimoduleComplex k n} {a b a' b' : ℤ} (S : GrSum X A B a b a' b')

/-- The component in the first summand. -/
def fstₗ : X.carrier →ₗ[k] A.carrier := LinearMap.fst k A.carrier B.carrier ∘ₗ S.e.toLinearMap

/-- The component in the second summand. -/
def sndₗ : X.carrier →ₗ[k] B.carrier := LinearMap.snd k A.carrier B.carrier ∘ₗ S.e.toLinearMap

/-- The component in the first summand commutes with the left multiplications. -/
theorem fstₗ_xl (i : Fin n) (x : X.carrier) : S.fstₗ (X.xl i x) = A.xl i (S.fstₗ x) := by
  change (S.e (X.xl i x)).1 = _
  rw [S.xl]
  rfl

/-- The component in the second summand commutes with the left multiplications. -/
theorem sndₗ_xl (i : Fin n) (x : X.carrier) : S.sndₗ (X.xl i x) = B.xl i (S.sndₗ x) := by
  change (S.e (X.xl i x)).2 = _
  rw [S.xl]
  rfl

/-- The component in the first summand commutes with the right multiplications. -/
theorem fstₗ_xr (i : Fin n) (x : X.carrier) : S.fstₗ (X.xr i x) = A.xr i (S.fstₗ x) := by
  change (S.e (X.xr i x)).1 = _
  rw [S.xr]
  rfl

/-- The component in the second summand commutes with the right multiplications. -/
theorem sndₗ_xr (i : Fin n) (x : X.carrier) : S.sndₗ (X.xr i x) = B.xr i (S.sndₗ x) := by
  change (S.e (X.xr i x)).2 = _
  rw [S.xr]
  rfl

/-- An element lies in a part of `X` when its two components lie in the shifted parts of the
summands. -/
theorem mem_iff (p q : ℤ) (x : X.carrier) : x ∈ X.piece p q ↔
    S.fstₗ x ∈ A.piece (p + a) (q + b) ∧ S.sndₗ x ∈ B.piece (p + a') (q + b') :=
  S.mem p q x

/-- The projection of the Koszul chains of `X` onto those of the first summand. -/
def projFst : ChainHom X A 0 a b where
  toFun := (LinearMap.fst k A.carrier B.carrier ∘ₗ S.e.toLinearMap).compLeft (Finset (Fin n))
  mem i p q f hf := by
    rw [add_zero]
    rw [mem_koszulChains] at hf ⊢
    intro I
    refine ⟨fun hI => ((S.mem p q _).1 ((hf I).1 hI)).1, fun hI => ?_⟩
    simp [(hf I).2 hI]
  comm f := by
    refine koszulDiff_compLeft_of_comm _ _ _ (fun i v => ?_) f
    simp only [LinearMap.sub_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      map_sub, S.xl, S.xr, LinearMap.fst_apply]

/-- The projection of the Koszul chains of `X` onto those of the second summand. -/
def projSnd : ChainHom X B 0 a' b' where
  toFun := (LinearMap.snd k A.carrier B.carrier ∘ₗ S.e.toLinearMap).compLeft (Finset (Fin n))
  mem i p q f hf := by
    rw [add_zero]
    rw [mem_koszulChains] at hf ⊢
    intro I
    refine ⟨fun hI => ((S.mem p q _).1 ((hf I).1 hI)).2, fun hI => ?_⟩
    simp [(hf I).2 hI]
  comm f := by
    refine koszulDiff_compLeft_of_comm _ _ _ (fun i v => ?_) f
    simp only [LinearMap.sub_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      map_sub, S.xl, S.xr, LinearMap.snd_apply]

/-- The inclusion of the first summand commutes with the left multiplications. -/
theorem symm_xl_inl (i : Fin n) (x : A.carrier) :
    S.e.symm (A.xl i x, 0) = X.xl i (S.e.symm (x, 0)) := by
  apply S.e.injective
  rw [S.xl]
  simp

/-- The inclusion of the first summand commutes with the right multiplications. -/
theorem symm_xr_inl (i : Fin n) (x : A.carrier) :
    S.e.symm (A.xr i x, 0) = X.xr i (S.e.symm (x, 0)) := by
  apply S.e.injective
  rw [S.xr]
  simp

/-- The inclusion of the second summand commutes with the left multiplications. -/
theorem symm_xl_inr (i : Fin n) (y : B.carrier) :
    S.e.symm (0, B.xl i y) = X.xl i (S.e.symm (0, y)) := by
  apply S.e.injective
  rw [S.xl]
  simp

/-- The inclusion of the second summand commutes with the right multiplications. -/
theorem symm_xr_inr (i : Fin n) (y : B.carrier) :
    S.e.symm (0, B.xr i y) = X.xr i (S.e.symm (0, y)) := by
  apply S.e.injective
  rw [S.xr]
  simp

/-- The inclusion of the Koszul chains of the first summand into those of `X`. -/
def inclFst : ChainHom A X 0 (-a) (-b) where
  toFun := (S.e.symm.toLinearMap ∘ₗ LinearMap.inl k A.carrier B.carrier).compLeft
    (Finset (Fin n))
  mem i p q f hf := by
    rw [add_zero]
    rw [mem_koszulChains] at hf ⊢
    intro I
    refine ⟨fun hI => ?_, fun hI => ?_⟩
    · rw [LinearMap.compLeft_apply, Function.comp_apply, S.mem]
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.inl_apply, LinearEquiv.apply_symm_apply, zero_mem, and_true]
      have h := (hf I).1 hI
      rwa [show p + -a + a = p by ring, show q + -b + b = q by ring]
    · simp [(hf I).2 hI]
  comm f := by
    refine koszulDiff_compLeft_of_comm _ _ _ (fun i v => ?_) f
    simp only [LinearMap.sub_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.inl_apply, ← S.symm_xl_inl, ← S.symm_xr_inl, ← map_sub, Prod.mk_sub_mk, sub_zero]

/-- The inclusion of the Koszul chains of the second summand into those of `X`. -/
def inclSnd : ChainHom B X 0 (-a') (-b') where
  toFun := (S.e.symm.toLinearMap ∘ₗ LinearMap.inr k A.carrier B.carrier).compLeft
    (Finset (Fin n))
  mem i p q f hf := by
    rw [add_zero]
    rw [mem_koszulChains] at hf ⊢
    intro I
    refine ⟨fun hI => ?_, fun hI => ?_⟩
    · rw [LinearMap.compLeft_apply, Function.comp_apply, S.mem]
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.inr_apply, LinearEquiv.apply_symm_apply, zero_mem, true_and]
      have h := (hf I).1 hI
      rwa [show p + -a' + a' = p by ring, show q + -b' + b' = q by ring]
    · simp [(hf I).2 hI]
  comm f := by
    refine koszulDiff_compLeft_of_comm _ _ _ (fun i v => ?_) f
    simp only [LinearMap.sub_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.inr_apply, ← S.symm_xl_inr, ← S.symm_xr_inr, ← map_sub, Prod.mk_sub_mk, sub_zero]

/-- On Hochschild homology, the inclusion of the first summand followed by the projection onto
it is the identity. -/
theorem projFst_inclFst (i p q : ℤ) {p' q' : ℤ} (hp : p + a = p') (hq : q + b = q')
    (hp' : p' + -a = p) (hq' : q' + -b = q) (z : hochschildHomology A i p' q') :
    S.projFst.hom i p q (add_zero i) hp hq (S.inclFst.hom i p' q' (add_zero i) hp' hq' z) = z := by
  obtain ⟨x, rfl⟩ := hochschildHomology.mk_surjective A i p' q' z
  rw [ChainHom.hom_mk, ChainHom.hom_mk]
  congr 1
  refine Subtype.ext (funext fun I => ?_)
  simp [projFst, inclFst]

/-- On Hochschild homology, the inclusion of the second summand followed by the projection onto
it is the identity. -/
theorem projSnd_inclSnd (i p q : ℤ) {p' q' : ℤ} (hp : p + a' = p') (hq : q + b' = q')
    (hp' : p' + -a' = p) (hq' : q' + -b' = q) (z : hochschildHomology B i p' q') :
    S.projSnd.hom i p q (add_zero i) hp hq (S.inclSnd.hom i p' q' (add_zero i) hp' hq' z) = z := by
  obtain ⟨x, rfl⟩ := hochschildHomology.mk_surjective B i p' q' z
  rw [ChainHom.hom_mk, ChainHom.hom_mk]
  congr 1
  refine Subtype.ext (funext fun I => ?_)
  simp [projSnd, inclSnd]

/-- On Hochschild homology, the inclusion of the second summand followed by the projection onto
the first is zero. -/
theorem projFst_inclSnd (i p q : ℤ) {p' q' p'' q'' : ℤ} (hp : p + a = p') (hq : q + b = q')
    (hp' : p'' + -a' = p) (hq' : q'' + -b' = q) (z : hochschildHomology B i p'' q'') :
    S.projFst.hom i p q (add_zero i) hp hq
      (S.inclSnd.hom i p'' q'' (add_zero i) hp' hq' z) = 0 := by
  obtain ⟨x, rfl⟩ := hochschildHomology.mk_surjective B i p'' q'' z
  rw [ChainHom.hom_mk, ChainHom.hom_mk]
  have h0 : (⟨S.projFst.toFun (S.inclSnd.toFun x), S.projFst.mem_cycles (add_zero i) hp hq
      (S.inclSnd.mem_cycles (add_zero i) hp' hq' x.2)⟩ : ↥(A.hochschildCycles i p' q')) = 0 := by
    refine Subtype.ext (funext fun I => ?_)
    simp [projFst, inclSnd]
  rw [h0, map_zero]

/-- On Hochschild homology, the inclusion of the first summand followed by the projection onto
the second is zero. -/
theorem projSnd_inclFst (i p q : ℤ) {p' q' p'' q'' : ℤ} (hp : p + a' = p') (hq : q + b' = q')
    (hp' : p'' + -a = p) (hq' : q'' + -b = q) (z : hochschildHomology A i p'' q'') :
    S.projSnd.hom i p q (add_zero i) hp hq
      (S.inclFst.hom i p'' q'' (add_zero i) hp' hq' z) = 0 := by
  obtain ⟨x, rfl⟩ := hochschildHomology.mk_surjective A i p'' q'' z
  rw [ChainHom.hom_mk, ChainHom.hom_mk]
  have h0 : (⟨S.projSnd.toFun (S.inclFst.toFun x), S.projSnd.mem_cycles (add_zero i) hp hq
      (S.inclFst.mem_cycles (add_zero i) hp' hq' x.2)⟩ : ↥(B.hochschildCycles i p' q')) = 0 := by
    refine Subtype.ext (funext fun I => ?_)
    simp [projSnd, inclFst]
  rw [h0, map_zero]

/-- On Hochschild homology, a class is the sum of the inclusions of its two projections. -/
theorem inclFst_projFst_add (i p q : ℤ) {p' q' p'' q'' : ℤ} (hp : p + a = p') (hq : q + b = q')
    (hp' : p' + -a = p) (hq' : q' + -b = q) (hp₂ : p + a' = p'') (hq₂ : q + b' = q'')
    (hp₂' : p'' + -a' = p) (hq₂' : q'' + -b' = q) (z : hochschildHomology X i p q) :
    S.inclFst.hom i p' q' (add_zero i) hp' hq' (S.projFst.hom i p q (add_zero i) hp hq z) +
      S.inclSnd.hom i p'' q'' (add_zero i) hp₂' hq₂'
        (S.projSnd.hom i p q (add_zero i) hp₂ hq₂ z) = z := by
  obtain ⟨x, rfl⟩ := hochschildHomology.mk_surjective X i p q z
  rw [ChainHom.hom_mk, ChainHom.hom_mk, ChainHom.hom_mk, ChainHom.hom_mk, ← map_add]
  congr 1
  refine Subtype.ext (funext fun I => ?_)
  simp only [projFst, projSnd, inclFst, inclSnd, Submodule.coe_add, Pi.add_apply,
    LinearMap.compLeft_apply, Function.comp_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.inl_apply, LinearMap.inr_apply]
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, LinearEquiv.symm_apply_apply]

/-- The Hochschild homology of the graded bimodule `X` is the product of the Hochschild
homologies of the summands of a decomposition, in the shifted degrees. -/
def hochschildHomologyEquiv (i p q : ℤ) :
    hochschildHomology X i p q ≃ₗ[k]
      hochschildHomology A i (p + a) (q + b) × hochschildHomology B i (p + a') (q + b') where
  toFun z :=
    (S.projFst.hom i p q (add_zero i) rfl rfl z, S.projSnd.hom i p q (add_zero i) rfl rfl z)
  map_add' z z' := by rw [map_add, map_add, Prod.mk_add_mk]
  map_smul' c z := by rw [map_smul, map_smul, RingHom.id_apply, Prod.smul_mk]
  invFun z := S.inclFst.hom i (p + a) (q + b) (add_zero i) (by ring) (by ring) z.1 +
    S.inclSnd.hom i (p + a') (q + b') (add_zero i) (by ring) (by ring) z.2
  left_inv z := S.inclFst_projFst_add i p q rfl rfl _ _ rfl rfl _ _ z
  right_inv z := by
    refine Prod.ext ?_ ?_
    · simp only [map_add]
      rw [S.projFst_inclFst, S.projFst_inclSnd, add_zero]
    · simp only [map_add]
      rw [S.projSnd_inclFst, S.projSnd_inclSnd, zero_add]

/-- A twisted direct sum is, as a graded bimodule, the sum of its two terms. -/
def ofTwist {M N : BimoduleComplex k n} (φ : TwistMap M N) : GrSum (twist M N φ) M N 0 0 0 0 where
  e := LinearEquiv.refl k (M.carrier × N.carrier)
  xl _ _ := rfl
  xr _ _ := rfl
  mem p q x := by
    simp only [add_zero]
    exact Iff.rfl

/-- The model of the tensor product with the complex of a positive crossing is, as a graded
bimodule, the sum of the model of `B ⊗ X` and of `X` with its bidegrees shifted by `(-1, 1)`. -/
def ofFp (i j : Fin n) (Z : BimoduleComplex k n) : GrSum (Fp i j Z) (Bfun i j Z) Z 0 0 1 (-1) where
  e := LinearEquiv.refl k ((Z.carrier × Z.carrier) × Z.carrier)
  xl _ _ := rfl
  xr _ _ := rfl
  mem p q x := by
    simp only [add_zero]
    rw [show p + 1 = p - -1 by ring, show q + -1 = q - 1 by ring]
    exact Iff.rfl

/-- The model of the tensor product with the complex of a negative crossing is, as a graded
bimodule, the sum of `X` with its bidegrees shifted by `(1, -1)` and of the model of `B ⊗ X`. -/
def ofFm (i j : Fin n) (Z : BimoduleComplex k n) : GrSum (Fm i j Z) Z (Bfun i j Z) (-1) 1 0 0 where
  e := LinearEquiv.refl k (Z.carrier × (Z.carrier × Z.carrier))
  xl _ _ := rfl
  xr _ _ := rfl
  mem p q x := by
    simp only [add_zero]
    rw [show p + -1 = p - 1 by ring, show q + 1 = q - -1 by ring]
    exact Iff.rfl

/-- A decomposition of a graded bimodule gives one of its grading shift. -/
def shift (c d : ℤ) : GrSum (X.shift c d) (A.shift c d) (B.shift c d) a b a' b' where
  e := S.e
  xl := S.xl
  xr := S.xr
  mem p q x := by
    have h := S.mem (p - c) (q - d) x
    rw [show p - c + a = p + a - c by ring, show q - d + b = q + b - d by ring,
      show p - c + a' = p + a' - c by ring, show q - d + b' = q + b' - d by ring] at h
    exact h

/-- A decomposition of a graded bimodule gives one of the model of its tensor product with
`B`. -/
def bfun (i j : Fin n) : GrSum (Bfun i j X) (Bfun i j A) (Bfun i j B) a b a' b' where
  e := (S.e.prodCongr S.e).trans
    (LinearEquiv.prodProdProdComm k A.carrier B.carrier A.carrier B.carrier)
  xl p x := by
    refine Prod.ext (Bfun.ext ?_ ?_) (Bfun.ext ?_ ?_)
    · change S.fstₗ (Bfun.fst ((Bfun i j X).xl p x)) =
        Bfun.fst ((Bfun i j A).xl p (Bfun.map i j S.fstₗ x))
      rw [Bfun.fst_xl, Bfun.fst_xl, Bfun.fst_map, Bfun.snd_map]
      simp only [map_add, map_smul, map_sub, map_neg, fstₗ_xl]
    · change S.fstₗ (Bfun.snd ((Bfun i j X).xl p x)) =
        Bfun.snd ((Bfun i j A).xl p (Bfun.map i j S.fstₗ x))
      rw [Bfun.snd_xl, Bfun.snd_xl, Bfun.fst_map, Bfun.snd_map]
      simp only [map_add, map_smul, fstₗ_xl]
    · change S.sndₗ (Bfun.fst ((Bfun i j X).xl p x)) =
        Bfun.fst ((Bfun i j B).xl p (Bfun.map i j S.sndₗ x))
      rw [Bfun.fst_xl, Bfun.fst_xl, Bfun.fst_map, Bfun.snd_map]
      simp only [map_add, map_smul, map_sub, map_neg, sndₗ_xl]
    · change S.sndₗ (Bfun.snd ((Bfun i j X).xl p x)) =
        Bfun.snd ((Bfun i j B).xl p (Bfun.map i j S.sndₗ x))
      rw [Bfun.snd_xl, Bfun.snd_xl, Bfun.fst_map, Bfun.snd_map]
      simp only [map_add, map_smul, sndₗ_xl]
  xr p x := by
    refine Prod.ext (Bfun.ext ?_ ?_) (Bfun.ext ?_ ?_)
    · exact S.fstₗ_xr p x.1
    · exact S.fstₗ_xr p x.2
    · exact S.sndₗ_xr p x.1
    · exact S.sndₗ_xr p x.2
  mem p q x := by
    change (x.1 ∈ X.piece (p + 1) q ∧ x.2 ∈ X.piece (p - 1) q) ↔
      (S.fstₗ x.1 ∈ A.piece (p + a + 1) (q + b) ∧ S.fstₗ x.2 ∈ A.piece (p + a - 1) (q + b)) ∧
        (S.sndₗ x.1 ∈ B.piece (p + a' + 1) (q + b') ∧ S.sndₗ x.2 ∈ B.piece (p + a' - 1) (q + b'))
    rw [S.mem_iff, S.mem_iff, show p + 1 + a = p + a + 1 by ring,
      show p - 1 + a = p + a - 1 by ring, show p + 1 + a' = p + a' + 1 by ring,
      show p - 1 + a' = p + a' - 1 by ring]
    tauto

/-- Decompositions of two graded bimodules with the same shifts give one of a twisted direct
sum of the two. -/
def twist {M MA MB N NA NB : BimoduleComplex k n} (S : GrSum M MA MB a b a' b')
    (T : GrSum N NA NB a b a' b') (φ : TwistMap M N) (φA : TwistMap MA NA)
    (φB : TwistMap MB NB) :
    GrSum (BimoduleComplex.twist M N φ) (BimoduleComplex.twist MA NA φA)
      (BimoduleComplex.twist MB NB φB) a b a' b' where
  e := (S.e.prodCongr T.e).trans
    (LinearEquiv.prodProdProdComm k MA.carrier MB.carrier NA.carrier NB.carrier)
  xl i x := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · exact S.fstₗ_xl i x.1
    · exact T.fstₗ_xl i x.2
    · exact S.sndₗ_xl i x.1
    · exact T.sndₗ_xl i x.2
  xr i x := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · exact S.fstₗ_xr i x.1
    · exact T.fstₗ_xr i x.2
    · exact S.sndₗ_xr i x.1
    · exact T.sndₗ_xr i x.2
  mem p q x := by
    change (x.1 ∈ M.piece p q ∧ x.2 ∈ N.piece p q) ↔
      (S.fstₗ x.1 ∈ MA.piece (p + a) (q + b) ∧ T.fstₗ x.2 ∈ NA.piece (p + a) (q + b)) ∧
        (S.sndₗ x.1 ∈ MB.piece (p + a') (q + b') ∧ T.sndₗ x.2 ∈ NB.piece (p + a') (q + b'))
    rw [S.mem_iff, T.mem_iff]
    tauto

/-- A decomposition of a graded bimodule gives one of the model of its tensor product with the
complex of a positive crossing. -/
def mapFp (i j : Fin n) : GrSum (Fp i j X) (Fp i j A) (Fp i j B) a b a' b' :=
  (S.bfun i j).twist (S.shift (-1) 1) (fpMap i j X) (fpMap i j A) (fpMap i j B)

/-- A decomposition of a graded bimodule gives one of the model of its tensor product with the
complex of a negative crossing. -/
def mapFm (i j : Fin n) : GrSum (Fm i j X) (Fm i j A) (Fm i j B) a b a' b' :=
  (S.shift 1 (-1)).twist (S.bfun i j) (fmMap i j X) (fmMap i j A) (fmMap i j B)

end GrSum

/-- The model of the tensor product of the Rouquier complex of a braid word, in the
normalisation of Elias and Hogancamp, with a complex `Z`: one functor `Fp` or `Fm` for every
letter of the word. -/
def modelOn (w : List (Fin (n - 1) × Bool)) (Z : BimoduleComplex k n) : BimoduleComplex k n :=
  w.foldr (fun l M => if l.2 then Fp (lo n l.1) (hi n l.1) M else Fm (lo n l.1) (hi n l.1) M) Z

/-- The model for the empty word is the complex itself. -/
theorem modelOn_nil (Z : BimoduleComplex k n) : modelOn [] Z = Z := rfl

/-- The model for a word that begins with a generator. -/
theorem modelOn_cons_true (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool))
    (Z : BimoduleComplex k n) :
    modelOn ((i, true) :: w) Z = Fp (lo n i) (hi n i) (modelOn w Z) := rfl

/-- The model for a word that begins with the inverse of a generator. -/
theorem modelOn_cons_false (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool))
    (Z : BimoduleComplex k n) :
    modelOn ((i, false) :: w) Z = Fm (lo n i) (hi n i) (modelOn w Z) := rfl

/-- The model for a concatenation of two words is the model for the first word over the model
for the second. -/
theorem modelOn_append (w w' : List (Fin (n - 1) × Bool)) (Z : BimoduleComplex k n) :
    modelOn (w ++ w') Z = modelOn w (modelOn w' Z) :=
  List.foldr_append

/-- A decomposition of a graded bimodule gives one of the model of its tensor product with the
Rouquier complex of a braid word. -/
def GrSum.modelOn {X A B : BimoduleComplex k n} {a b a' b' : ℤ} (S : GrSum X A B a b a' b') :
    ∀ w : List (Fin (n - 1) × Bool),
      GrSum (BimoduleComplex.modelOn w X) (BimoduleComplex.modelOn w A)
        (BimoduleComplex.modelOn w B) a b a' b'
  | [] => S
  | (i, true) :: w => (GrSum.modelOn S w).mapFp (lo n i) (hi n i)
  | (i, false) :: w => (GrSum.modelOn S w).mapFm (lo n i) (hi n i)

/-- The parts of `X` are finitely generated modules, and they vanish in the internal degrees
below `-c` and in the homological degrees outside `[-c, c]`. -/
structure PieceBound (X : BimoduleComplex k n) (c : ℤ) : Prop where
  finite : ∀ p q, Module.Finite k (X.piece p q)
  eq_bot : ∀ p q, (p < -c ∨ q < -c ∨ c < q) → X.piece p q = ⊥

namespace PieceBound

variable {X : BimoduleComplex k n} {c : ℤ}

/-- The bounds hold for every larger constant. -/
theorem mono (h : PieceBound X c) {c' : ℤ} (hc : c ≤ c') : PieceBound X c' :=
  ⟨h.finite, fun p q hpq => h.eq_bot p q (by omega)⟩

/-- The zero submodule is a finitely generated module. -/
theorem finite_of_eq_bot {V : Type} [AddCommGroup V] [Module k V] (P : Submodule k V)
    (h : P = ⊥) : Module.Finite k P := by
  subst h
  exact Module.Finite.of_fg Submodule.fg_bot

variable (k n) in
/-- The parts of the polynomial ring are finitely generated, and they vanish in negative internal
degrees and in homological degrees other than zero. -/
theorem regular : PieceBound (Soergel.regular k n) 0 where
  finite p q := by
    by_cases hq : q = 0
    · have h : (Soergel.regular k n).piece p q = polyPiece k n p := if_pos hq
      rw [h]
      exact finite_polyPiece k n p
    · exact finite_of_eq_bot _ (if_neg hq)
  eq_bot p q hpq := by
    change (if q = 0 then polyPiece k n p else ⊥) = ⊥
    split_ifs with hq
    · exact polyPiece_eq_bot_of_neg k n (by omega)
    · rfl

/-- The product of two finitely generated submodules is a finitely generated module. -/
theorem prod_finite {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (P : Submodule k V) (Q : Submodule k W) (hP : Module.Finite k P) (hQ : Module.Finite k Q) :
    Module.Finite k ↥(P.prod Q) := by
  rw [Module.Finite.iff_fg] at hP hQ ⊢
  exact hP.prod hQ

/-- The bounds for the model of the tensor product with `B`: the internal degrees go down by at
most one. -/
theorem bfun (h : PieceBound X c) (i j : Fin n) : PieceBound (Bfun i j X) (c + 1) where
  finite p q := prod_finite _ _ (h.finite _ _) (h.finite _ _)
  eq_bot p q hpq := by
    change (X.piece (p + 1) q).prod (X.piece (p - 1) q) = ⊥
    rw [h.eq_bot (p + 1) q (by omega), h.eq_bot (p - 1) q (by omega), Submodule.prod_bot]

/-- The bounds for a grading shift. -/
theorem shift (h : PieceBound X c) (a b : ℤ) (c' : ℤ) (hc : c - a ≤ c') (hc₁ : c + b ≤ c')
    (hc₂ : c - b ≤ c') : PieceBound (X.shift a b) c' where
  finite p q := h.finite _ _
  eq_bot p q hpq := h.eq_bot (p - a) (q - b) (by omega)

/-- The bounds for a twisted direct sum. -/
theorem twist {M N : BimoduleComplex k n} (hM : PieceBound M c) (hN : PieceBound N c)
    (φ : TwistMap M N) : PieceBound (BimoduleComplex.twist M N φ) c where
  finite p q := prod_finite _ _ (hM.finite _ _) (hN.finite _ _)
  eq_bot p q hpq := by
    change (M.piece p q).prod (N.piece p q) = ⊥
    rw [hM.eq_bot p q hpq, hN.eq_bot p q hpq, Submodule.prod_bot]

/-- The bounds for the model of the tensor product with the complex of a positive crossing. -/
theorem Fp (h : PieceBound X c) (i j : Fin n) : PieceBound (Fp i j X) (c + 1) :=
  (h.bfun i j).twist (h.shift (-1) 1 (c + 1) (by omega) (by omega) (by omega)) _

/-- The bounds for the model of the tensor product with the complex of a negative crossing. -/
theorem Fm (h : PieceBound X c) (i j : Fin n) : PieceBound (Fm i j X) (c + 1) :=
  (h.shift 1 (-1) (c + 1) (by omega) (by omega) (by omega)).twist (h.bfun i j) _

/-- The bounds for the model of the tensor product with the Rouquier complex of a word grow by
the length of the word. -/
theorem modelOn (h : PieceBound X c) (w : List (Fin (n - 1) × Bool)) :
    PieceBound (BimoduleComplex.modelOn w X) (c + w.length) := by
  induction w with
  | nil =>
    rw [List.length_nil, Nat.cast_zero, add_zero]
    exact h
  | cons l w ih =>
    obtain ⟨i, e⟩ := l
    have hc : c + (w.length : ℤ) + 1 = c + ((i, e) :: w).length := by
      rw [List.length_cons]
      push_cast
      ring
    rw [← hc]
    cases e
    · exact ih.Fm _ _
    · exact ih.Fp _ _

end PieceBound

end BimoduleComplex

open BimoduleComplex

variable (k n) in
/-- The model of the Rouquier complex of a braid word in the normalisation of Elias and
Hogancamp: the functors `Fp` and `Fm` of the letters of the word applied to the bimodule `R`. -/
def rouquierModel (w : List (Fin (n - 1) × Bool)) : BimoduleComplex k n :=
  modelOn w (regular k n)

/-- The Rouquier complex of a braid word is homotopy equivalent to its model. -/
theorem rouquierEH_htpyEquiv_rouquierModel (w : List (Fin (n - 1) × Bool)) :
    HtpyEquiv (rouquierEH k n w) (rouquierModel k n w) := by
  induction w with
  | nil => exact HtpyEquiv.refl _
  | cons l w ih =>
    obtain ⟨i, e⟩ := l
    cases e
    · exact htpyEquiv_negativeEH_tensor_of i ih
    · exact htpyEquiv_positiveEH_tensor_of i ih

/-- The parts of the model of the Rouquier complex of a word of length `l` are finitely
generated, and they vanish in the internal degrees below `-l` and in the homological degrees
outside `[-l, l]`. -/
theorem pieceBound_rouquierModel (w : List (Fin (n - 1) × Bool)) :
    PieceBound (rouquierModel k n w) w.length := by
  have h := (PieceBound.regular k n).modelOn w
  rwa [zero_add] at h

/-- The Hochschild homology of the terms of the model of the word `x σᵢ y` is the sum of the
Hochschild homology of the model with the bimodule `B_i` in the place of the letter and of the
Hochschild homology of the terms of the model of `x y`, in the degrees shifted by `(1, -1)`. -/
theorem nonempty_hochschildHomology_rouquierModel_pos (x y : List (Fin (n - 1) × Bool))
    (i : Fin (n - 1)) (i' p q : ℤ) :
    Nonempty (hochschildHomology (rouquierModel k n (x ++ (i, true) :: y)) i' p q ≃ₗ[k]
      hochschildHomology (modelOn x (Bfun (lo n i) (hi n i) (rouquierModel k n y))) i' p q ×
        hochschildHomology (rouquierModel k n (x ++ y)) i' (p + 1) (q + -1)) := by
  have e := ((GrSum.ofFp (lo n i) (hi n i) (rouquierModel k n y)).modelOn x).hochschildHomologyEquiv
    i' p q
  rw [add_zero, add_zero] at e
  have h1 : rouquierModel k n (x ++ (i, true) :: y) =
      modelOn x (Fp (lo n i) (hi n i) (rouquierModel k n y)) := modelOn_append _ _ _
  have h2 : rouquierModel k n (x ++ y) = modelOn x (rouquierModel k n y) := modelOn_append _ _ _
  rw [h1, h2]
  exact ⟨e⟩

/-- The Hochschild homology of the terms of the model of the word `x σᵢ⁻¹ y` is the sum of the
Hochschild homology of the terms of the model of `x y`, in the degrees shifted by `(-1, 1)`, and
of the Hochschild homology of the model with the bimodule `B_i` in the place of the letter. -/
theorem nonempty_hochschildHomology_rouquierModel_neg (x y : List (Fin (n - 1) × Bool))
    (i : Fin (n - 1)) (i' p q : ℤ) :
    Nonempty (hochschildHomology (rouquierModel k n (x ++ (i, false) :: y)) i' p q ≃ₗ[k]
      hochschildHomology (rouquierModel k n (x ++ y)) i' (p + -1) (q + 1) ×
        hochschildHomology (modelOn x (Bfun (lo n i) (hi n i) (rouquierModel k n y))) i' p q) := by
  have e := ((GrSum.ofFm (lo n i) (hi n i) (rouquierModel k n y)).modelOn x).hochschildHomologyEquiv
    i' p q
  rw [add_zero, add_zero] at e
  have h1 : rouquierModel k n (x ++ (i, false) :: y) =
      modelOn x (Fm (lo n i) (hi n i) (rouquierModel k n y)) := modelOn_append _ _ _
  have h2 : rouquierModel k n (x ++ y) = modelOn x (rouquierModel k n y) := modelOn_append _ _ _
  rw [h1, h2]
  exact ⟨e⟩

/-- The parts of the model with the bimodule `B_i` in the place of a letter are finitely
generated and vanish outside the same range as those of the model of the word. -/
theorem pieceBound_modelOn_bfun (x y : List (Fin (n - 1) × Bool)) (i j : Fin n) :
    PieceBound (modelOn x (Bfun i j (rouquierModel k n y))) (x.length + y.length + 1) := by
  have h := ((pieceBound_rouquierModel (k := k) y).bfun i j).modelOn x
  have e : (y.length : ℤ) + 1 + x.length = x.length + y.length + 1 := by ring
  rwa [e] at h

end Soergel
