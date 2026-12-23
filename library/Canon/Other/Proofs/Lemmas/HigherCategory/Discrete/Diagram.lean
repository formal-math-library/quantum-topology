import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space

/-!
# Diagrams of discrete spaces

A map into a discrete space extends uniquely along a weak equivalence, so a diagram of discrete
spaces is injectively fibrant.
-/

open CategoryTheory Simplicial Opposite

namespace Canon

variable {A B : SSet.{0}} {T : Type}

/-- Maps into a discrete space agree when they agree on vertices. -/
theorem discreteSSet_hom_ext {v w : A ⟶ discreteSSet T}
    (h : ∀ x, v.app (op ⦋0⦌) x = w.app (op ⦋0⦌) x) : v = w := by
  apply SSet.hom_ext
  intro a
  ext z
  exact ((NatTrans.naturality_apply v (SimplexCategory.const ⦋0⦌ a.unop 0).op z).symm.trans
    (h _)).trans (NatTrans.naturality_apply w (SimplexCategory.const ⦋0⦌ a.unop 0).op z)

/-- A map into a discrete space extends along a weak equivalence in one and only one way. -/
theorem IsWeakEquivalence.existsUnique_extension {i : A ⟶ B} (hi : IsWeakEquivalence i)
    (u : A ⟶ discreteSSet T) : ∃! v : B ⟶ discreteSSet T, i ≫ v = u := by
  let e := Equiv.ofBijective _ hi.bijective_mapπ₀
  let d : SSet.π₀ (discreteSSet T) → T :=
    SSet.π₀.lift (fun t ↦ t) fun _ _ g ↦ g.src_eq.symm.trans g.tgt_eq
  refine ⟨toDiscrete fun c ↦ d (SSet.mapπ₀ u (e.symm c)), ?_, fun w hw ↦ ?_⟩
  · refine discreteSSet_hom_ext fun x ↦ ?_
    rw [NatTrans.comp_app_apply, toDiscrete_app_zero]
    have : SSet.π₀.mk (i.app _ x) = e (SSet.π₀.mk x) := (SSet.mapπ₀_mk i x).symm
    rw [this, Equiv.symm_apply_apply, SSet.mapπ₀_mk]
    exact SSet.π₀.lift_mk _ _ _
  · refine discreteSSet_hom_ext fun y ↦ ?_
    rw [toDiscrete_app_zero]
    obtain ⟨c, hc⟩ := e.surjective (SSet.π₀.mk y)
    obtain ⟨x, rfl⟩ := c.mk_surjective
    rw [← hc, Equiv.symm_apply_apply, SSet.mapπ₀_mk]
    refine (eq_of_π₀_mk_eq ?_).trans (SSet.π₀.lift_mk _ _ _).symm
    rw [← hw, NatTrans.comp_app_apply, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk w (i.app _ x),
      show SSet.π₀.mk y = SSet.π₀.mk (i.app _ x) from hc.symm.trans (SSet.mapπ₀_mk i x)]

/-- A map of diagrams into discrete spaces extends along every levelwise weak equivalence. -/
theorem exists_extension_of_discrete {J : Type} [SmallCategory J] {Y : J ⥤ SSet.{0}}
    (hY : ∀ j, ∃ S : Type, Y.obj j = discreteSSet S) {A B : J ⥤ SSet.{0}} {i : A ⟶ B}
    (hi : IsLevelwiseWeakEquivalence i) (u : A ⟶ Y) : ∃ v : B ⟶ Y, i ≫ v = u := by
  have ext : ∀ j {C : SSet.{0}} (v : C ⟶ Y.obj j) {D : SSet.{0}} {k : C ⟶ D},
      IsWeakEquivalence k → ∃! w : D ⟶ Y.obj j, k ≫ w = v := fun j C v D k hk ↦ by
    obtain ⟨S, hS⟩ := hY j
    revert v
    rw [hS]
    exact fun v ↦ hk.existsUnique_extension v
  choose v hv huniq using fun j ↦ ext j (u.app j) (hi j)
  refine ⟨⟨v, fun j k a ↦ ?_⟩, NatTrans.ext (funext hv)⟩
  refine (ext k (u.app j ≫ Y.map a) (hi j)).unique ?_ ?_
  · rw [← Category.assoc, ← i.naturality, Category.assoc, hv, u.naturality]
  · rw [← Category.assoc, hv]

/-- A diagram of discrete spaces is injectively fibrant. -/
theorem isInjectivelyFibrant_of_discrete {J : Type} [SmallCategory J] (Y : J ⥤ SSet.{0})
    (hY : ∀ j, ∃ S : Type, Y.obj j = discreteSSet S) : IsInjectivelyFibrant Y :=
  fun _ _ _ _ hi u ↦ exists_extension_of_discrete hY hi u

end Canon
