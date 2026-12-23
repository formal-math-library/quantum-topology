import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity
import Canon.Models.MatVec


noncomputable section

open CategoryTheory MonoidalCategory
open scoped Canon.Models.MatVec

namespace Canon.Models.MatVecStateSum

open Canon.Models.MatVec

abbrev MV : Type 1 := Canon.Models.MatVec.Obj


def Idx : List MV → Type
  | [] => PUnit
  | [X] => X.I
  | X :: Y :: l => X.I × Idx (Y :: l)

theorem idxEq : (l : List MV) → (tensorList l).I = Idx l
  | [] => rfl
  | [_] => rfl
  | X :: Y :: l => by
      change (X.I × (tensorList (Y :: l)).I) = (X.I × Idx (Y :: l))
      rw [idxEq (Y :: l)]

def idxAppend : (l l' : List MV) → Idx l → Idx l' → Idx (l ++ l')
  | [], _, _, b => b
  | [_], [], a, _ => a
  | [_], _ :: _, a, b => (a, b)
  | _ :: Y :: l, l', a, b => (a.1, idxAppend (Y :: l) l' a.2 b)

def entry {l : List MV} (φ : MultiplicitySpace l) (i : Idx l) : ℚ :=
  mat φ PUnit.unit (cast (idxEq l).symm i)

def scal (f : 𝟙_ MV ⟶ 𝟙_ MV) : ℚ := mat f PUnit.unit PUnit.unit

def legsCov : (l : List MV) → Idx l → (tensorList l ⟶ 𝟙_ MV)
  | [], _ => 𝟙 _
  | [_], i => col i
  | _ :: Y :: l, i => (col i.1 ⊗ₘ legsCov (Y :: l) i.2) ≫ (λ_ _).hom

theorem eq_scal_smul_id (f : 𝟙_ MV ⟶ 𝟙_ MV) : f = scal f • 𝟙 (𝟙_ MV) :=
  hom_ext fun u v => by
    cases u
    cases v
    rw [mat_smul, mat_id, if_pos rfl, mul_one]
    rfl


def IdxAppendBijective : Prop :=
  ∀ l l' : List MV, Function.Bijective fun q : Idx l × Idx l' => idxAppend l l' q.1 q.2

def EntryEqToHom : Prop :=
  ∀ (l l' : List MV) (e : l = l') (φ : MultiplicitySpace l) (i : Idx l'),
    entry (φ ≫ eqToHom (congrArg tensorList e)) i = entry φ (cast (congrArg Idx e).symm i)

def ScalCompLegsCov : Prop :=
  ∀ (l : List MV) (φ : MultiplicitySpace l) (i : Idx l), scal (φ ≫ legsCov l i) = entry φ i

def EntryAppendIsoHom : Prop :=
  ∀ (l l' : List MV) (φ : MultiplicitySpace (l ++ l')) (a : Idx l) (b : Idx l'),
    mat (φ ≫ (tensorListAppendIso l l').hom) PUnit.unit
        (cast (idxEq l).symm a, cast (idxEq l').symm b) = entry φ (idxAppend l l' a b)

def ScalCompositionMapNil : Prop :=
  ∀ (X : MV) (φ : MultiplicitySpace [X]) (ψ : MultiplicitySpace [(ᘁX : MV)]),
    scal (compositionMap ℚ [] [] X φ ψ) = ∑ x : X.I, entry φ x * entry ψ x

def EntryCompositionMap : Prop :=
  ∀ (V W : List MV) (X : MV) (φ : MultiplicitySpace (V ++ [X]))
    (ψ : MultiplicitySpace ((ᘁX : MV) :: W)) (v : Idx V) (w : Idx W),
    entry (compositionMap ℚ V W X φ ψ) (idxAppend V W v w) =
      ∑ x : X.I, entry φ (idxAppend V [X] v x) * entry ψ (idxAppend [(ᘁX : MV)] W x w)

def EntryMultiplicityRotation : Prop :=
  ∀ (l : List MV) (B : MV) (φ : MultiplicitySpace (l ++ [B])) (b : B.I) (u : Idx l),
    entry (rotateMultiplicity ℚ l B (PivotalCategory.pivot B) φ) (idxAppend [B] l b u) =
      entry φ (idxAppend l [B] u b)

def EntryCapPivot : Prop :=
  ∀ (X : MV) (i j : X.I),
    mat ((ᘁX : MV) ◁ (PivotalCategory.pivot X).hom ≫ ε_ (ᘁ(ᘁX : MV) : MV) (ᘁX : MV))
      (i, j) PUnit.unit = if i = j then 1 else 0

def EntryPartialCap : Prop :=
  ∀ (V : List MV) (Y Z : MV) (φ : MultiplicitySpace (V ++ [Y, Z])) (cap : Y ⊗ Z ⟶ 𝟙_ MV)
    (v : Idx V),
    entry (φ ≫ (tensorListAppendIso V [Y, Z]).hom ≫ tensorList V ◁ cap ≫ (ρ_ _).hom) v =
      ∑ y : Y.I, ∑ z : Z.I, entry φ (idxAppend V [Y, Z] v (y, z)) * mat cap (y, z) PUnit.unit

def ScalCompCap : Prop :=
  ∀ (Y Z : MV) (φ : MultiplicitySpace [Y, Z]) (cap : Y ⊗ Z ⟶ 𝟙_ MV),
    scal (φ ≫ cap) = ∑ y : Y.I, ∑ z : Z.I, entry φ (y, z) * mat cap (y, z) PUnit.unit

structure M0Props : Prop where
  idxAppend_bijective : IdxAppendBijective
  entry_eqToHom : EntryEqToHom
  scal_comp_legsCov : ScalCompLegsCov
  entry_appendIso_hom : EntryAppendIsoHom
  scal_compositionMap_nil : ScalCompositionMapNil
  entry_compositionMap : EntryCompositionMap
  entry_multiplicityRotation : EntryMultiplicityRotation
  entry_capPivot : EntryCapPivot
  entry_partialCap : EntryPartialCap
  scal_comp_cap : ScalCompCap

end Canon.Models.MatVecStateSum
