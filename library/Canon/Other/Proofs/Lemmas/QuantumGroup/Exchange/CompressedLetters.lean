import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.SectorLetters
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.PrefixBaseChange

/-!
# The letters of twist words, compressed to a fixed factor and the others

On `Y^{⊗(N+1)}` the loop is the square of an endomorphism of two factors at the first two places,
an exchange that endomorphism at later places and an operator at one place a morphism there. An
inclusion of `L ⊗ Z^{⊗N}` carries to these the compressed letters: the compressed loop and the
morphisms of `Z`. So traces of words in the compressed letters on singular vectors are traces at
`Y^{⊗(N+1)}` after the projection on the summand.

## Main definitions

* `Canon.WeightRepresentation.ambientLetter`, `Canon.WeightRepresentation.compressedLetter`.

## Main results

* `Canon.WeightRepresentation.prefixIncl_comp_ambientLetter`
* `Canon.WeightRepresentation.trace_singularMap_compressed`
* `Canon.WeightRepresentation.baseChangeTensorPower_compressedLetter`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Canon.WeightRepresentation

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {RD : RootDatum D X}
  {k : Type u} [CommRing k] {q : kˣ} {Y L Z : WeightRepresentation RD q} {U : Type}

/-- The letters on `Y^{⊗(N+1)}`. -/
def ambientLetter (c : Y.tensor Y ⟶ Y.tensor Y) (g : U → (Y ⟶ Y)) (N : ℕ) :
    TwistLetter N U → CategoryTheory.End (Y.tensorPower (N + 1)) :=
  TwistLetter.value (pairSeq c (N + 1) 0 * pairSeq c (N + 1) 0)
    (fun i => pairSeq c (N + 1) (i + 1)) fun u j => singleSeq (g u) (N + 1) (j + 1)

/-- The letters on `L ⊗ Z^{⊗N}`. -/
def compressedLetter (iL : L ⟶ Y) (iZ : Z ⟶ Y) (pL : Y ⟶ L) (pZ : Y ⟶ Z)
    (c : Y.tensor Y ⟶ Y.tensor Y) (cZ : Z.tensor Z ⟶ Z.tensor Z) (gZ : U → (Z ⟶ Z)) (N : ℕ) :
    TwistLetter N U → CategoryTheory.End (L.tensor (Z.tensorPower N)) :=
  TwistLetter.value (prefixLoop iL iZ pL pZ c N) (fun i => tensorLeftHom L _ (pairSeq cZ N i))
    fun u j => tensorLeftHom L _ (singleSeq (gZ u) N j)

variable {iL : L ⟶ Y} {iZ : Z ⟶ Y} {pL : Y ⟶ L} {pZ : Y ⟶ Z} {c : Y.tensor Y ⟶ Y.tensor Y}
  {cZ : Z.tensor Z ⟶ Z.tensor Z} {g : U → (Y ⟶ Y)} {gZ : U → (Z ⟶ Z)}

/-- The inclusion carries the compressed letters to the letters. -/
theorem prefixIncl_comp_ambientLetter (hL : iL ≫ pL = 𝟙 L) (hZ : iZ ≫ pZ = 𝟙 Z)
    {c₂ : L.tensor Z ⟶ L.tensor Z} (hcL : tensorHom iL iZ ≫ c ≫ c = c₂ ≫ tensorHom iL iZ)
    (hcZ : tensorHom iZ iZ ≫ c = cZ ≫ tensorHom iZ iZ) (hg : ∀ u, iZ ≫ g u = gZ u ≫ iZ) {N : ℕ}
    (a : TwistLetter N U) :
    prefixIncl iL iZ N ≫ ambientLetter c g N a =
      compressedLetter iL iZ pL pZ c cZ gZ N a ≫ prefixIncl iL iZ N := by
  cases a with
  | loop => exact prefixIncl_comp_pairSeq_sq hcL hL hZ N
  | pair i =>
    simp only [ambientLetter, compressedLetter, TwistLetter.value, pairSeq,
      dif_pos (show (i : ℕ) + 1 + 1 < N + 1 by omega), dif_pos (show (i : ℕ) + 1 < N by omega)]
    exact prefixIncl_comp_powerPair hcZ N i (by omega)
  | place j u =>
    simp only [ambientLetter, compressedLetter, TwistLetter.value, singleSeq,
      dif_pos (show (j : ℕ) + 1 < N + 1 by omega), dif_pos j.isLt]
    exact prefixIncl_comp_powerSingle (hg u) N j j.isLt

/-- Extension of scalars carries the compressed letters to those of the extensions. -/
theorem baseChangeTensorPower_compressedLetter (T : Type u) [CommRing T] [Algebra k T] {N : ℕ}
    (a : TwistLetter N U) :
    mapBaseChange T (compressedLetter iL iZ pL pZ c cZ gZ N a) ≫
        (baseChangeTensorPower T L Z N).hom =
      (baseChangeTensorPower T L Z N).hom ≫ compressedLetter (mapBaseChange T iL)
        (mapBaseChange T iZ) (mapBaseChange T pL) (mapBaseChange T pZ) (baseChangePair T c)
        (baseChangePair T cZ) (fun u => mapBaseChange T (gZ u)) N a := by
  cases a with
  | loop => exact baseChangeTensorPower_prefixLoop T iL iZ pL pZ c N
  | pair i =>
    simp only [compressedLetter, TwistLetter.value, pairSeq,
      dif_pos (show (i : ℕ) + 1 < N by omega)]
    exact baseChangeTensorPower_powerPair T cZ N i (by omega)
  | place j u =>
    simp only [compressedLetter, TwistLetter.value, singleSeq, dif_pos j.isLt]
    exact baseChangeTensorPower_powerSingle T (gZ u) N j j.isLt

section Trace

variable [IsDomain k] [IsPrincipalIdealRing k]

/-- The trace on singular vectors of a product of compressed letters is that of the product of the
letters after the projection on the summand. -/
theorem trace_singularMap_compressed (hL : iL ≫ pL = 𝟙 L) (hZ : iZ ≫ pZ = 𝟙 Z)
    {c₂ : L.tensor Z ⟶ L.tensor Z} (hcL : tensorHom iL iZ ≫ c ≫ c = c₂ ≫ tensorHom iL iZ)
    (hcZ : tensorHom iZ iZ ≫ c = cZ ≫ tensorHom iZ iZ) (hg : ∀ u, iZ ≫ g u = gZ u ≫ iZ) {N : ℕ}
    (w : List (TwistLetter N U)) (ν : X) :
    LinearMap.trace k _ (singularMap ((w.map (compressedLetter iL iZ pL pZ c cZ gZ N)).prod :
        CategoryTheory.End (L.tensor (Z.tensorPower N))) ν) =
      LinearMap.trace k _ (singularMap ((prefixRet pL pZ N ≫ prefixIncl iL iZ N) ≫
        (w.map (ambientLetter c g N)).prod) ν) := by
  have h := comp_list_prod_intertwine (prefixIncl iL iZ N)
    (compressedLetter iL iZ pL pZ c cZ gZ N) (ambientLetter c g N) w
    fun a _ => prefixIncl_comp_ambientLetter hL hZ hcL hcZ hg a
  generalize (w.map (compressedLetter iL iZ pL pZ c cZ gZ N)).prod = a at h
  rw [Category.assoc, h, singularMap_comp, LinearMap.trace_comp_comm', ← singularMap_comp,
    Category.assoc, prefixIncl_comp_prefixRet hL hZ, Category.comp_id]

end Trace

/-- On singular vectors the compressed letters are the letters of the sectors. -/
theorem singularMap_compressedLetter {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}
    {Y L Z : WeightRepresentation D.weightLattice q} {iL : L ⟶ Y} {iZ : Z ⟶ Y} {pL : Y ⟶ L}
    {pZ : Y ⟶ Z} {c : Y.tensor Y ⟶ Y.tensor Y} {cZ : Z.tensor Z ⟶ Z.tensor Z}
    {gZ : U → (Z ⟶ Z)} {N : ℕ} (a : TwistLetter N U) (ν : I → ℤ) :
    singularMap (compressedLetter iL iZ pL pZ c cZ gZ N a) ν =
      TwistLetter.value (singularMap (prefixLoop iL iZ pL pZ c N) ν) (singularPair L cZ N ν)
        (fun u => singularPlace L (gZ u) N ν) a := by
  cases a with
  | loop => rfl
  | pair i =>
    simp only [compressedLetter, TwistLetter.value, pairSeq, singularPair,
      dif_pos (show (i : ℕ) + 1 < N by omega)]
    rfl
  | place j u =>
    simp only [compressedLetter, TwistLetter.value, singleSeq, singularPlace, dif_pos j.isLt]
    rfl

end Canon.WeightRepresentation

end
