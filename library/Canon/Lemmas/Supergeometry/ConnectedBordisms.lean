/-
Connected bordisms of dimension 0|1 and their isometries.
-/
import Canon.Lemmas.Supergeometry.TwistSheaf

/-!
# Connected bordisms of dimension `0|1`

A connected bordism over `S` is given by a map `S × ℝ^{0|1} → X`.  Its isometries are those of the
odd line.

## Main definitions

* `Supermanifold.EuclideanBordism.singleHom`: an isometry of the odd line as a morphism.
* `Supermanifold.EuclideanBordism.path B φ i`: the map to `X` on a component of a frame.

## Main results

* `Supermanifold.EuclideanBordism.exists_eq_reparam`: there are no other morphisms.
-/

open TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace SuperCommAlgebra.OddIsometry

variable {A : SuperCommAlgebra.{u}}

/-- The powers of the sign of an isometry depend on the exponent modulo two. -/
theorem sign_pow_congr (g : OddIsometry A) {k l : ℕ} (h : k % 2 = l % 2) :
    g.sign ^ k = g.sign ^ l := by
  rw [← Nat.div_add_mod k 2, ← Nat.div_add_mod l 2, pow_add, pow_add, pow_mul, pow_mul, pow_two,
    g.sign_mul_sign, one_pow, one_pow, h]

/-- The sign of an isometry acts in degree `m + n` as in the degrees `m` and `n`. -/
theorem sign_pow_natAbs_add (g : OddIsometry A) (m n : ℤ) :
    g.sign ^ (m + n).natAbs = g.sign ^ m.natAbs * g.sign ^ n.natAbs :=
  (g.sign_pow_congr (by omega)).trans (pow_add _ _ _)

end SuperCommAlgebra.OddIsometry

namespace Supermanifold

open SuperCommAlgebra (OddIsometry ThetaPair)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {S T T' : Supermanifold.{u}}

theorem OddFamily.multiplier_one (n : ℤ) {f : Hom T' T}
    (e : OddFamily.Isometry f (line T') (line T)) :
    OddFamily.multiplier n 1 (fun _ : Fin 1 => e) = e.sign ^ n.natAbs :=
  congrArg (· ^ n.natAbs) (by simp)

/-- A smooth map from `S × ℝ^{0|1}` as a family of odd paths. -/
def SheafMap.toOddPath (F : SheafMap I X (oddLine S)) : OddPath I X S :=
  ⟨F.toContinuousMap, F.pullback, F.parity_pullback, F.pullback_restrict⟩

theorem OddPath.comp_id (P : OddPath I X S) : P.comp (.id S) = P :=
  rfl

/-- The parity involution of the parameters acts on maps of the odd line as the reflection. -/
theorem OddPath.comp_parityHom (P : OddPath I X S) :
    P.comp (parityHom S) = P.reparam (.reflection (S.functions ⊤)) := by
  have h : (P.comp (parityHom S)).pullback =
      (P.reparam (.reflection (S.functions ⊤))).pullback := by
    funext V
    refine AlgHom.ext fun f => ?_
    have hP := P.parity_pullback V f
    refine ThetaPair.ext ?_ ?_
    · refine (congrArg ThetaPair.const hP).trans ?_
      exact ((congrArg (_ + ·) ((congrArg (· * _) (map_zero (S.restrict _).toAlgHom)).trans
        (zero_mul _))).trans (add_zero _)).symm
    · refine (neg_eq_iff_eq_neg.1 (congrArg ThetaPair.coeff hP)).trans ?_
      exact ((congrArg (· * _) ((map_neg (S.restrict _).toAlgHom 1).trans
        (congrArg Neg.neg (map_one (S.restrict _).toAlgHom)))).trans (neg_one_mul _)).symm
  unfold OddPath.comp OddPath.reparam at h ⊢
  congr 1

namespace EuclideanBordism

/-- An isometry of the odd line over a change of parameters, as a morphism of connected bordisms. -/
def singleHom {P : OddPath I X T} {Q : OddPath I X S} (f : Supermanifold.Hom T S)
    (g : OddIsometry (T.functions ⊤)) (h : P = (Q.comp f).reparam g) :
    Hom f (single P) (single Q) where
  toIsometry := OddFamily.lineIsometry f g
  existsUnique t _ h := ⟨t, ⟨rfl, h.symm⟩, fun _ h => h.1⟩
  toTarget_comp := congrArg SheafMap.ofOddPath h.symm

/-- Morphisms of connected bordisms are isometries of the odd line over a change of parameters. -/
theorem exists_eq_reparam {f : Supermanifold.Hom T S} {P : OddPath I X T} {Q : OddPath I X S}
    (h : Hom f (single P) (single Q)) : ∃ g : OddIsometry (T.functions ⊤),
      P = (Q.comp f).reparam g ∧ h.toIsometry = OddFamily.lineIsometry f g := by
  obtain ⟨g, hg⟩ := OddFamily.exists_eq_lineIsometry h.toIsometry
  exact ⟨g, (congrArg SheafMap.toOddPath h.toTarget_comp).symm.trans
    (congrArg (fun e : OddFamily.Isometry f (.line T) (.line S) =>
      ((single Q).toTarget.comp e.map).toOddPath) hg), hg⟩

/-- The frame of a connected family that an isometry gives. -/
def lineFrame (P : OddPath I X S) (f : Supermanifold.Hom T S) (g : OddIsometry (T.functions ⊤)) :
    (single P).Frame T 1 :=
  ⟨⟨f, fun _ => OddFamily.lineIsometry f g⟩, fun _ _ h =>
    ⟨0, h.symm, fun _ _ => Subsingleton.elim _ _⟩⟩

/-- The map to `X` on a component of a frame. -/
def path (B : EuclideanBordism I X S) {k : ℕ} (φ : B.Frame T k) (i : Fin k) : OddPath I X T :=
  (B.toTarget.comp (φ.map i).map).toOddPath

end EuclideanBordism

end Supermanifold
