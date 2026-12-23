/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.CopyMapHom
import Canon.Lemmas.OblomkovRozansky.CechHomotopyInvariance
import Canon.Lemmas.OblomkovRozansky.Markov.StepObjects

/-!
# Isomorphic factorisations on the locus of the last strands

The factorisations of zero of the Markov step are functorial in their arguments, so isomorphic
arguments, as a factorisation and its form with trivial `GL`, give the same Čech homology.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.Markov.nonempty_blockTrace_congr`,
  `OblomkovRozansky.Markov.nonempty_blockThree_congr`,
  `OblomkovRozansky.Markov.nonempty_blockMid_congr`.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F F' : S.Point → ℂ}

namespace EquivariantFactorization

/-- The tensor product of two isomorphisms. -/
def tensorIso {X X' : MixedFactorization S F} {Y Y' : MixedFactorization S F'}
    (e : X ≅ X') (e' : Y ≅ Y') : tensorObj X Y ≅ tensorObj X' Y' where
  hom := tensorHom e.hom e'.hom
  inv := tensorHom e.inv e'.inv
  hom_inv_id := by rw [← tensorHom_comp, e.hom_inv_id, e'.hom_inv_id, tensorHom_id]
  inv_hom_id := by rw [← tensorHom_comp, e.inv_hom_id, e'.inv_hom_id, tensorHom_id]

/-- Isomorphic factorisations have the same Čech homology. -/
theorem nonempty_cechHomology_of_catIso {X X' : MixedFactorization S F} (e : X ≅ X')
    {ι : Type} [Fintype ι] [LinearOrder ι] (φ : S.CoverFamily ι)
    (c : ScaledTorus n ℓ × ℤˣ →* ℂˣ) :
    Nonempty ((X.cechModule φ).Homology Finset.univ c ≃ₗ[ℂ]
      (X'.cechModule φ).Homology Finset.univ c) :=
  nonempty_cechHomology_of_iso ((CategoryTheory.Quotient.functor _).mapIso e) φ c

end EquivariantFactorization

namespace BorelSpace

variable {X Y Z : MixedFactorization S F}

/-- A map of factorisations in one rank more. -/
def inflateHom (f : X ⟶ Y) : inflateObj X ⟶ inflateObj Y where
  field := inflateForms f.field
  homogeneous := isHomogeneous_inflate f.homogeneous
  comm := EquivariantFactorization.comm_of_const (isRationalRep_inflate X.rational)
    (isRationalRep_inflate Y.rational) X.sign_sign Y.sign_sign
    (isHomogeneous_inflate f.homogeneous).regular (isHomogeneous_inflate f.homogeneous).parity
    (isHomogeneous_inflate X.homogeneous).parity (isHomogeneous_inflate Y.homogeneous).parity
    fun (v : X.carrier) => by
      have hv := const_mem_cochains (S := S) (W := X.carrier) v
      have e : inflateForms (Forms.single ∅ fun _ : S.Point => v) =
          Forms.single ∅ fun _ => v := Forms.reindex_single_empty _ _ _
      show S.inflate.act X.sign Y.sign (inflateForms f.field)
          (S.inflate.totalOp (X.rep.comp (dropHom G n ℓ)) X.sign (inflateForms X.diff)
            (Forms.single ∅ fun _ => v)) =
        S.inflate.totalOp (Y.rep.comp (dropHom G n ℓ)) Y.sign (inflateForms Y.diff)
          (S.inflate.act X.sign Y.sign (inflateForms f.field) (Forms.single ∅ fun _ => v))
      have ha : ∀ M : Finset (Root n ℓ) → S.Point → X.carrier,
          S.inflate.act X.sign Y.sign (inflateForms f.field) (inflateForms M) =
            inflateForms (S.act X.sign Y.sign f.field M) := fun M => by
        rw [act, act, Forms.reindex_mul]
      rw [← e, totalOp_inflate X.rational _ _ hv, ha, ha,
        totalOp_inflate Y.rational _ _ (act_mem_cochains f.homogeneous.regular hv)]
      exact congrArg inflateForms (f.comm _ hv)

theorem inflateHom_id (X : MixedFactorization S F) : inflateHom (𝟙 X) = 𝟙 (inflateObj X) :=
  EquivariantFactorization.Hom.ext <| by
    show inflateForms (S.idField X.carrier) = S.inflate.idField X.carrier
    rw [idField, inflateForms, Forms.reindex_single_empty]
    rfl

theorem inflateHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    inflateHom (f ≫ g) = inflateHom f ≫ inflateHom g :=
  EquivariantFactorization.Hom.ext (Forms.reindex_mul Root.succ id _ _ g.field f.field)

/-- An isomorphism in one rank more. -/
def inflateIso (e : X ≅ Y) : inflateObj X ≅ inflateObj Y where
  hom := inflateHom e.hom
  inv := inflateHom e.inv
  hom_inv_id := by rw [← inflateHom_comp, e.hom_inv_id, inflateHom_id]
  inv_hom_id := by rw [← inflateHom_comp, e.inv_hom_id, inflateHom_id]

end BorelSpace

end MatrixFactorization

namespace OblomkovRozansky.Markov

open EquivariantFactorization (tensorIso nonempty_cechHomology_of_catIso)

variable {n : ℕ} {G G₁ X X₁ : MixedFactorization (configurationSpace n 2) (potential n)}
  {E E₁ F F₁ : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))}

/-- `blockTrace` of isomorphic arguments. -/
def blockTraceIso (e : X ≅ X₁) (e' : E ≅ E₁) : blockTrace X E ≅ blockTrace X₁ E₁ :=
  (EquivariantFactorization.ofPotentialEq potential_framedBlock_swap).mapIso
    (tensorIso
      (tensorIso ((framedBlock n).pullbackIso _ _ (inflateIso e)) (Iso.refl (ratioObj n)))
      ((strandsInclusion n).pullbackIso _ _
        (((forgetVector (n + 1) 2).comp (framedSwap (n + 1))).pullbackIso _ _ e')))

theorem nonempty_blockTrace_congr (e : X ≅ X₁) (e' : E ≅ E₁) (q t : ℤ) (ε : ZMod 2) :
    Nonempty (((blockTrace X E).cechModule (strandsCover n)).Homology Finset.univ
        (cochainDegree (n + 1) 2 q t ε) ≃ₗ[ℂ]
      ((blockTrace X₁ E₁).cechModule (strandsCover n)).Homology Finset.univ
        (cochainDegree (n + 1) 2 q t ε)) :=
  nonempty_cechHomology_of_catIso (blockTraceIso e e') _ _

/-- `blockThree` of isomorphic arguments. -/
def blockThreeIso (e : X ≅ X₁) (e' : E ≅ E₁) (e'' : F ≅ F₁) :
    blockThree X E F ≅ blockThree X₁ E₁ F₁ :=
  (EquivariantFactorization.ofPotentialEq potential_blockThree).mapIso
    (tensorIso
      ((threeOuter n).pullbackIso _ _
        (tensorIso ((framedBlock n).pullbackIso _ _ (inflateIso e)) (Iso.refl (ratioObj n))))
      (tensorIso ((threePair n ![2, 1]).pullbackIso _ _ e')
        ((threePair n ![1, 0]).pullbackIso _ _ e'')))

theorem nonempty_blockThree_congr (e : X ≅ X₁) (e' : E ≅ E₁) (e'' : F ≅ F₁) (q t : ℤ)
    (ε : ZMod 2) :
    Nonempty (((blockThree X E F).cechModule (threeCover n)).Homology Finset.univ
        (cochainDegree (n + 1) 3 q t ε) ≃ₗ[ℂ]
      ((blockThree X₁ E₁ F₁).cechModule (threeCover n)).Homology Finset.univ
        (cochainDegree (n + 1) 3 q t ε)) :=
  nonempty_cechHomology_of_catIso (blockThreeIso e e' e'') _ _

/-- `blockMid` of isomorphic arguments. -/
def blockMidIso (e : G ≅ G₁) (e' : X ≅ X₁) (e'' : E ≅ E₁) : blockMid G X E ≅ blockMid G₁ X₁ E₁ :=
  (EquivariantFactorization.ofPotentialEq potential_blockMid).mapIso
    (tensorIso
      ((midTotal n).pullbackIso _ _ (inflateIso
        ((EquivariantFactorization.ofPotentialEq (potential_proj_add n)).mapIso
          (tensorIso ((proj12 n).pullback.mapIso e) ((proj23 n).pullback.mapIso e')))))
      ((midOuter n).pullbackIso _ _
        (tensorIso (Iso.refl (ratioObj n))
          ((strandsInclusion n).pullbackIso _ _
            (((forgetVector (n + 1) 2).comp (framedSwap (n + 1))).pullbackIso _ _ e'')))))

theorem nonempty_blockMid_congr (e : G ≅ G₁) (e' : X ≅ X₁) (e'' : E ≅ E₁) (q t : ℤ)
    (ε : ZMod 2) :
    Nonempty (((blockMid G X E).cechModule (midCover n)).Homology Finset.univ
        (cochainDegree (n + 1) 3 q t ε) ≃ₗ[ℂ]
      ((blockMid G₁ X₁ E₁).cechModule (midCover n)).Homology Finset.univ
        (cochainDegree (n + 1) 3 q t ε)) :=
  nonempty_cechHomology_of_catIso (blockMidIso e e' e'') _ _

end OblomkovRozansky.Markov
