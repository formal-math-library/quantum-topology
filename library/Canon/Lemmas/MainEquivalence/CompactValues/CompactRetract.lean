import Canon.Lemmas.MainEquivalence.CompactValues.Factor
import Canon.Lemmas.MainEquivalence.CompactValues.TruncatedCompact

/-!
# Retracts of values of compact objects

Let `F : C ⥤ D` be an exact functor that preserves coproducts, on a compactly generated triangulated
category with a t-structure, and let it be full on compact objects.  An object `M` of `D` that
compact objects approximate, and that is a retract of `F X`, is a retract of `F K` for a compact
`K`, as soon as `X` is bounded below and built from `B X`, where `B` sends truncations of compact
objects to compact objects.

## Main results

* `SatakeTheory.MainEquivalence.exists_compact_retract`.
-/

universe w v v' u u'

open CategoryTheory Limits Pretriangulated Triangulated Triangulated.CompactThick

namespace SatakeTheory.MainEquivalence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [HasCoproducts.{w} C] [LocallySmall.{w} C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproducts.{w} D]
  {ι : Type w} {G : ι → C} (s : TStructure C) (t : TStructure D)
  (hG : ∀ i, factorsFiniteSums.{w} C (G i))
  (hgen : ∀ X, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X)

include hG hgen in
/-- **An object is a retract of the value of a compact object** if it is one of the value of an
object `X` that is bounded below and built from `B X`, where `B` sends truncations of compact
objects to compact objects. -/
theorem exists_compact_retract (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]
    (hfull : ∀ K K', factorsFiniteSums.{w} C K → factorsFiniteSums.{w} C K' →
      Function.Surjective (F.map : (K ⟶ K') → _))
    {S : ObjectProperty D} [S.IsTriangulated] [S.IsClosedUnderIsomorphisms]
    (hFS : ∀ K, factorsFiniteSums.{w} C K → S (F.obj K))
    (hS : ∀ M, S M → ∀ a : ℤ, ∃ (P N : D) (p : P ⟶ M) (q : M ⟶ N) (δ : N ⟶ P⟦(1 : ℤ)⟧),
      Triangle.mk p q δ ∈ distTriang D ∧ factorsFiniteSums.{w} D P ∧ t.le a N)
    (B : C ⥤ C) [B.CommShift ℤ] [B.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) B] {b r : ℤ}
    (hB : ∀ K, factorsFiniteSums.{w} C K → factorsFiniteSums.{w} C (B.obj ((s.truncGE b).obj K)))
    (hr : ∀ X, s.ge b X → t.ge r (F.obj (B.obj X)))
    {X : C} (hX : s.ge b X)
    (hBX : ∀ Q : ObjectProperty C, Q.IsTriangulated → Q.IsStableUnderRetracts → Q (B.obj X) → Q X)
    {M : D} (hM : S M) (ρ : Retract M (F.obj X)) :
    ∃ K, factorsFiniteSums.{w} C K ∧ Nonempty (Retract M (F.obj K)) := by
  let P := factorsFiniteSums.{w} C
  have : (P.ι ⋙ F).Full := ⟨fun {K K'} f => by
    obtain ⟨g, hg⟩ := hfull _ _ K.property K'.property f
    exact ⟨P.homMk g, hg⟩⟩
  let Q := (P.ι ⋙ F).essImage
  have hQ : Q ≤ S := fun Y ⟨K, ⟨e⟩⟩ => S.prop_of_iso e (hFS _ K.property)
  have := isTriangulated_factorsThrough hQ
  have hB' : factorsThrough S Q (F.obj (B.obj X)) :=
    factorsThrough_of_truncGE s t hG hgen (B ⋙ F) (a := r - 2) (fun M hM => hS M hM _)
      (fun X hX => by simpa using hr X hX) (fun K hK => ⟨⟨_, hB K hK⟩, ⟨Iso.refl _⟩⟩) hX
  have hF : factorsThrough S Q (F.obj X) :=
    hBX ((factorsThrough S Q).inverseImage F) inferInstance
      ⟨fun ρ h => (factorsThrough S Q).prop_of_retract (ρ.map F) h⟩ hB'
  obtain ⟨E, ⟨K, ⟨e⟩⟩, ⟨ρ'⟩⟩ := exists_retract_of_factorsThrough hM hF ρ
  exact ⟨K.obj, K.property, ⟨ρ'.trans e.symm.retract⟩⟩

end SatakeTheory.MainEquivalence
