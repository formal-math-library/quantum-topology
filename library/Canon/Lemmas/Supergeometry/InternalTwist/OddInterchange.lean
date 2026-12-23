import Canon.Lemmas.Supergeometry.OddBordisms
import Canon.Supergeometry.EuclideanFieldTheory

/-!
# The interchange law for twists of dimension `0|1`

Disjoint unions of bordisms are associative up to isomorphism.  So the products of four sections of
a twist on a disjoint union of four bordisms agree up to the sign of the two that pass each other.

## Main results

* `Supermanifold.EuclideanBordism.Union.exists_assoc`: reassociated disjoint unions.
* `Supermanifold.EuclideanTwist.union_union_union`: the interchange law.
-/

open TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {S : Supermanifold.{u}}

namespace EuclideanBordism

variable {B₁ B₂ B₃ B₁₂ B₂₃ B : EuclideanBordism I X S}

/-- A disjoint union with its parts exchanged. -/
def Union.symm (w : Union B₁ B₂ B) : Union B₂ B₁ B where
  left := w.right
  right := w.left
  isUnion := ⟨(Function.Bijective.of_comp_iff _ (Equiv.sumComm _ _).bijective).1
    ((congrArg Function.Bijective Sum.elim_swap).mpr w.isUnion.1), w.isUnion.2.symm⟩

/-- **Disjoint unions may be reassociated.** -/
theorem Union.exists_assoc (w₁₂ : Union B₁ B₂ B₁₂) (w : Union B₁₂ B₃ B) (w₂₃ : Union B₂ B₃ B₂₃) :
    ∃ w' : Union B₁ B₂₃ B, w.left.map.comp w₁₂.left.map = w'.left.map ∧
      w.left.map.comp w₁₂.right.map = w'.right.map.comp w₂₃.left.map ∧
      w.right.map = w'.right.map.comp w₂₃.right.map := by
  obtain ⟨e, ⟨h₁, h₂⟩, -⟩ := w₂₃.isUnion.existsUnique_isometry (w.left.comp w₁₂.right) w.right
  refine ⟨⟨w.left.comp w₁₂.left, e, ?_, ?_, ?_⟩, rfl, h₁.symm, h₂.symm⟩
  · refine (Function.Bijective.of_comp_iff _
      (Function.bijective_id.sumMap w₂₃.isUnion.1)).1 ?_
    refine (congrArg Function.Bijective (funext fun x => ?_)).mpr ((w.isUnion.1.comp
      (w₁₂.isUnion.1.sumMap Function.bijective_id)).comp (Equiv.sumAssoc _ _ _).symm.bijective)
    rcases x with x | x | x
    exacts [rfl, congrArg (fun k : Supermanifold.Hom B₂.total B.total => k x) h₁,
      congrArg (fun k : Supermanifold.Hom B₃.total B.total => k x) h₂]
  · exact (congrArg (SheafMap.comp · w₁₂.left.map) w.isUnion.2.1).trans w₁₂.isUnion.2.1
  · refine w₂₃.isUnion.sheafMap_ext ?_ ?_
    · exact (congrArg B.toTarget.comp h₁).trans (((congrArg (SheafMap.comp · w₁₂.right.map)
        w.isUnion.2.1).trans w₁₂.isUnion.2.2).trans w₂₃.isUnion.2.1.symm)
    · exact (congrArg B.toTarget.comp h₂).trans (w.isUnion.2.2.trans w₂₃.isUnion.2.2.symm)

/-- Disjoint unions may be reassociated the other way round. -/
theorem Union.exists_assoc_symm (w₂₃ : Union B₂ B₃ B₂₃) (w' : Union B₁ B₂₃ B)
    (w₁₂ : Union B₁ B₂ B₁₂) : ∃ w : Union B₁₂ B₃ B,
      w.left.map.comp w₁₂.left.map = w'.left.map ∧
      w.left.map.comp w₁₂.right.map = w'.right.map.comp w₂₃.left.map ∧
      w.right.map = w'.right.map.comp w₂₃.right.map :=
  let ⟨w, h, h', h''⟩ := w₂₃.symm.exists_assoc w'.symm w₁₂.symm
  ⟨w.symm, h''.symm, h'.symm, h.symm⟩

end EuclideanBordism

open EuclideanBordism (Union)

/-- **The interchange law**: on a disjoint union of four bordisms the products of sections may be
formed in both orders, up to the sign of the two sections that pass each other. -/
theorem EuclideanTwist.union_union_union (T : EuclideanTwist I X)
    {B₂ B₁ B C₂ C₁ C D₂ D₁ D : EuclideanBordism I X S} (v : Union B₂ B₁ B) (v' : Union C₂ C₁ C)
    (v'' : Union D₂ D₁ D) (w₂ : Union B₂ C₂ D₂) (w₁ : Union B₁ C₁ D₁) (w : Union B C D)
    (h : w.left.map.comp v.left.map = v''.left.map.comp w₂.left.map)
    (h' : w.left.map.comp v.right.map = v''.right.map.comp w₁.left.map)
    (k : w.right.map.comp v'.left.map = v''.left.map.comp w₂.right.map)
    (k' : w.right.map.comp v'.right.map = v''.right.map.comp w₁.right.map) (U x₂ y₂ x₁ y₁ p q)
    (hx : (T.obj B₁).HasDegree x₁ p) (hy : (T.obj C₂).HasDegree y₂ q) :
    (T.union v'').app U ((T.union w₂).app U x₂ y₂) ((T.union w₁).app U x₁ y₁) =
      (-1 : ℤ) ^ (p * q) •
        (T.union w).app U ((T.union v).app U x₂ x₁) ((T.union v').app U y₂ y₁) := by
  obtain ⟨E₁, i, j, hE⟩ := EuclideanBordism.exists_isUnion C₂ D₁
  obtain ⟨s, a, b, c⟩ := w₂.exists_assoc v'' ⟨i, j, hE⟩
  obtain ⟨E₂, i', j', hE'⟩ := EuclideanBordism.exists_isUnion C₂ B₁
  let t : Union C₂ B₁ E₂ := ⟨i', j', hE'⟩
  obtain ⟨r, a', b', c'⟩ := w₁.exists_assoc_symm ⟨i, j, hE⟩ t
  obtain ⟨u, a'', b'', c''⟩ := t.symm.exists_assoc r v'
  have e : w.right.map = s.right.map.comp u.right.map := by
    refine (v'.isUnion.existsUnique_hom _ _).unique ⟨k, k'⟩ ⟨?_, ?_⟩
    · exact (congrArg s.right.map.comp b''.symm).trans ((congrArg s.right.map.comp a').trans b.symm)
    · exact (congrArg s.right.map.comp (c''.symm.trans c')).trans
        (congrArg (Hom.comp · w₁.right.map) c.symm)
  rw [T.union_assoc _ _ _ _ a b c, ← T.union_assoc _ _ _ _ a' b' c',
    T.union_comm t t.symm rfl rfl U y₂ x₁ q p hy hx, map_zsmul, LinearMap.smul_apply, map_zsmul,
    T.union_assoc _ _ _ _ a'' b'' c'', T.union_assoc v w u s ?_ ?_ e, mul_comm]
  · exact h.trans a
  · refine h'.trans ((congrArg (Hom.comp · w₁.left.map) c).trans ?_)
    exact (congrArg s.right.map.comp b'.symm).trans (congrArg s.right.map.comp a'')

end Supermanifold

end
