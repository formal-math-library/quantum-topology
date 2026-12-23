import Canon.Lemmas.Supergeometry.Line.Global
import Canon.Lemmas.Supergeometry.Line.Quotient
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Families of super Euclidean lines with monodromy

Let a discrete group act on a supermanifold, and let it change the sign of the odd coordinate of
`ℝ^{1|1}` through a character with values in `{±1}`.  Then the quotient of the product with
`ℝ^{1|1}` is a family of super Euclidean lines over the quotient.

## Main definitions

* `Supermanifold.LineFamily.GlobalCoords.flat`: the family.
* `Supermanifold.integerTranslations`: the integers as translations of the line `ℝ`, with the circle
  as quotient.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)

namespace LineFamily.GlobalCoords

variable {S : Supermanifold.{u}} {G X : Type u} [Group G] [TopologicalSpace X] [T2Space X]
  (d : Covering S G X) {Y : LineFamily S} (c : GlobalCoords Y) (χ : G →* ℤˣ)

theorem time_move_sign (f : Hom S S) (ε : ℤˣ) (y : Y.total.space) :
    c.time (c.move c f (constantIsometry _ (1, ε)) y) = c.time y := by
  refine (c.time_move c _ _ y).trans ?_
  exact (congrArg (· + _) (AlgHom.commutes _ _)).trans (zero_add _)

/-- The action of the group on the family. -/
def flatCovering : Covering Y.total G (X × ℝ) :=
  have hq : IsOpenQuotientMap fun y => (d.proj (Y.proj y), c.time y) :=
    (d.isOpenQuotientMap_proj.prodMap .id).comp c.homeomorph.isOpenQuotientMap
  { proj := ⟨_, hq.continuous⟩
    isOpenQuotientMap_proj := hq
    act := fun g => c.move c (d.act g) (constantIsometry _ (1, χ g))
    act_one := by
      rw [d.act_one, map_one]
      exact (congrArg (c.move c _) (map_one _)).trans c.move_one
    act_mul := fun g h => by
      rw [c.move_comp_move, d.act_mul, constantIsometry_map]
      exact congrArg (c.move c _) ((congrArg (constantIsometry _) (Prod.ext (one_mul _).symm
        (map_mul χ g h))).trans (map_mul _ _ _))
    proj_eq_iff := fun y z => by
      constructor
      · intro h
        obtain ⟨g, hg⟩ := (d.proj_eq_iff _ _).1 (congrArg Prod.fst h)
        exact ⟨g, c.ext ((c.proj_move c _ _ y).trans hg)
          ((c.time_move_sign _ _ y).trans (congrArg Prod.snd h))⟩
      · rintro ⟨g, rfl⟩
        refine Prod.ext ?_ (c.time_move_sign _ _ y).symm
        exact (d.proj_act g _).symm.trans (congrArg d.proj (c.proj_move c _ _ y).symm)
    exists_small := fun y => by
      obtain ⟨U, hy, hU⟩ := d.exists_small (Y.proj y)
      refine ⟨Opens.comap Y.proj.toContinuousMap U, hy, fun z hz g hg => hU _ hz g ?_⟩
      exact c.proj_move c (d.act g) (constantIsometry _ (1, χ g)) z ▸ hg }

/-- The quotient of `S × ℝ^{1|1}` by a group that acts on `S` and changes the sign of the odd
coordinate through the character `χ`. -/
def flat : LineFamily d.quotient :=
  Y.quotient (c.flatCovering d χ) d.toQuotient (fun s => by
      obtain ⟨U, hs, hU⟩ := d.exists_small s
      exact ⟨U, hs, d.isOpenEmbeddingOn hU⟩) fun g =>
    ⟨d.act g, c.isometry c (d.act g) (constantIsometry _ (1, χ g)), d.toQuotient_comp_act g, rfl⟩

end LineFamily.GlobalCoords

/-- The line `ℝ` as a supermanifold. -/
abbrev realLine : Supermanifold.{0} := superDomain 1 0 ⊤

/-- The translation of the line by a real number. -/
def lineTranslation (r : ℝ) : Hom realLine realLine :=
  toDomain (fun i => evenCoordinate i + algebraMap ℝ _ r) (fun j => j.elim0)
    (fun _ => by rw [map_add, parity_evenCoordinate, AlgEquiv.commutes]) (fun j => j.elim0)
    fun x => ⟨WithLp.toLp 2 fun i => x.1.1 i + r, trivial, fun i => by
      rw [map_add, AlgHom.commutes]
      exact congrArg (· + r) (evalAt_evenCoordinate x i)⟩

theorem onGlobal_lineTranslation (r : ℝ) (i : Fin 1) :
    (lineTranslation r).onGlobal (evenCoordinate i) = evenCoordinate i + algebraMap ℝ _ r :=
  toDomain_evenCoordinate _ _ _ _ _ i

theorem lineTranslation_apply (r : ℝ) (x : realLine.space) :
    (lineTranslation r x).1 0 = x.1 0 + r := by
  rw [← evalAt_onGlobal_evenCoordinate (T := realLine) (lineTranslation r),
    onGlobal_lineTranslation, map_add, AlgHom.commutes]
  exact congrArg (· + r) (evalAt_evenCoordinate (V := ⊤) ⟨x, trivial⟩ 0)

theorem lineTranslation_zero : lineTranslation 0 = .id realLine := by
  refine hom_ext_coordinates (fun i => ?_) fun j => j.elim0
  rw [onGlobal_lineTranslation, map_zero, add_zero]
  rfl

theorem lineTranslation_add (r s : ℝ) :
    lineTranslation (r + s) = (lineTranslation r).comp (lineTranslation s) := by
  refine hom_ext_coordinates (fun i => ?_) fun j => j.elim0
  rw [onGlobal_comp, onGlobal_lineTranslation, onGlobal_lineTranslation,
    map_add (lineTranslation s).onGlobal.toAlgHom, onGlobal_lineTranslation, AlgHom.commutes,
    map_add, add_assoc, add_comm (algebraMap ℝ _ r)]

/-- The points of the line. -/
def realLineHomeomorph : realLine.space ≃ₜ ℝ :=
  (Homeomorph.Set.univ _).trans
    ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ))

theorem realLineHomeomorph_translation (r : ℝ) (x : realLine.space) :
    realLineHomeomorph (lineTranslation r x) = realLineHomeomorph x + r :=
  lineTranslation_apply r x

/-- The integers as translations of the line, with the circle as quotient. -/
def integerTranslations : Covering realLine (Multiplicative ℤ) (AddCircle (1 : ℝ)) :=
  have hq : IsOpenQuotientMap fun x => (realLineHomeomorph x : AddCircle (1 : ℝ)) :=
    QuotientAddGroup.isOpenQuotientMap_mk.comp realLineHomeomorph.isOpenQuotientMap
  { proj := ⟨_, hq.continuous⟩
    isOpenQuotientMap_proj := hq
    act := fun n => lineTranslation n.toAdd
    act_one := (congrArg lineTranslation Int.cast_zero).trans lineTranslation_zero
    act_mul := fun n m => (congrArg lineTranslation (Int.cast_add _ _)).trans
      (lineTranslation_add _ _)
    proj_eq_iff := fun x y => by
      refine (QuotientAddGroup.eq.trans AddSubgroup.mem_zmultiples_iff).trans
        (exists_congr fun n => ?_)
      rw [← realLineHomeomorph.injective.eq_iff, realLineHomeomorph_translation, zsmul_one,
        eq_neg_add_iff_add_eq]
      rfl
    exists_small := fun x => by
      refine ⟨⟨{z | |realLineHomeomorph z - realLineHomeomorph x| < 1 / 2}, isOpen_lt
        (realLineHomeomorph.continuous.sub continuous_const).abs continuous_const⟩, ?_,
        fun z (hz : |realLineHomeomorph z - realLineHomeomorph x| < 1 / 2) n hn => ?_⟩
      · change |realLineHomeomorph x - realLineHomeomorph x| < 1 / 2
        simp
      · have h : |realLineHomeomorph (lineTranslation n.toAdd z) - realLineHomeomorph x| < 1 / 2 :=
          hn
        rw [realLineHomeomorph_translation] at h
        exact eq_zero_of_abs_sub_lt hz h }

end Supermanifold

end
