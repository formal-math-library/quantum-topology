/-
Closed cells that come from a union of path components.
-/
import Canon.HigherCat.ClosedCellsGamma
import Canon.Lemmas.HigherCat.LoopingComponentwise

/-!
# Closed cells of a union of path components

A closed cell is a cell with a path from each of its faces to a unit.  If a map of multisimplicial
spaces is a componentwise inclusion, that is, the inclusion of a union of path components, a closed
cell of the larger space comes from the smaller one exactly when the cell under it does.

* `Supplements.mem_range_relLoopingMap_app_iff`: the statement for relative loopings.
* `Supplements.mem_range_closedCellsGamma_map_unitHom_iff`: the closed cells of the unit part.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace Supplements

section HoPullback

variable {X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
  {α : X ⟶ X'} {β : Y ⟶ Y'} {γ : Z ⟶ Z'} (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g')
  (hγ : IsComponentwiseMono γ)

include hγ

/-- A family of points of a homotopy fibre product whose two components come from the parts comes
from the homotopy fibre product of the parts: the paths end in the part of the base. -/
theorem exists_comp_hoPullbackMap_eq {W : SSet.{u}} (t : W ⟶ hoPullback f' g') (a : W ⟶ X)
    (b : W ⟶ Y) (ha : t ≫ hoPullback.fst _ _ = a ≫ α) (hb : t ≫ hoPullback.snd _ _ = b ≫ β) :
    ∃ t' : W ⟶ hoPullback f g, t' ≫ hoPullback.map α β γ hf hg = t := by
  have h₁ : pathSpace.incl W 1 ≫ MonoidalClosed.uncurry (t ≫ hoPullback.path _ _) =
      (b ≫ g) ≫ γ := by
    rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₁, ← Category.assoc, hb,
      Category.assoc, Category.assoc, hg]
  obtain ⟨p, hp⟩ := hγ.exists_lift_homotopy _ (b ≫ g) h₁
  have hmap : MonoidalClosed.curry p ≫ (ihom Δ[1]).map γ = t ≫ hoPullback.path _ _ := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
    exact hp
  have hev : ∀ i : Fin 2, (MonoidalClosed.curry p ≫ pathSpace.ev _ i) ≫ γ =
      (t ≫ hoPullback.path _ _) ≫ pathSpace.ev _ i := fun i => by
    rw [← hmap, Category.assoc, Category.assoc, ← pathSpace.map_ev]
  refine ⟨hoPullback.mk a b (MonoidalClosed.curry p) (hγ.eq_of_comp ?_) (hγ.eq_of_comp ?_),
    hoPullback.hom_ext ?_ ?_ ?_⟩
  · rw [hev, Category.assoc, Category.assoc, hf, ← hoPullback.condition₀, ← Category.assoc,
      ← Category.assoc, ha]
  · rw [hev, Category.assoc, Category.assoc, hg, ← hoPullback.condition₁, ← Category.assoc,
      ← Category.assoc, hb]
  · rw [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc, ha]
  · rw [Category.assoc, hoPullback.map_snd, hoPullback.mk_snd_assoc, hb]
  · rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc, hmap]

/-- A point of a homotopy fibre product comes from the parts exactly when its two components do. -/
theorem mem_range_hoPullbackMap_iff (q : SimplexCategory) (z : (hoPullback f' g').obj (op q)) :
    z ∈ Set.range ((hoPullback.map α β γ hf hg).app (op q)) ↔
      (hoPullback.fst _ _).app (op q) z ∈ Set.range (α.app (op q)) ∧
        (hoPullback.snd _ _).app (op q) z ∈ Set.range (β.app (op q)) := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨⟨(hoPullback.fst _ _).app (op q) w,
        (congrArg (fun t => t.app (op q) w) (hoPullback.map_fst α β γ hf hg)).symm⟩,
      ⟨(hoPullback.snd _ _).app (op q) w,
        (congrArg (fun t => t.app (op q) w) (hoPullback.map_snd α β γ hf hg)).symm⟩⟩
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    induction q using SimplexCategory.rec with | _ l => ?_
    obtain ⟨t, ht⟩ := exists_comp_hoPullbackMap_eq hf hg hγ (SSet.yonedaEquiv.symm z)
      (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm b)
      ((yonedaEquiv_symm_comp z _).trans
        ((congrArg SSet.yonedaEquiv.symm ha.symm).trans (yonedaEquiv_symm_comp a _).symm))
      ((yonedaEquiv_symm_comp z _).trans
        ((congrArg SSet.yonedaEquiv.symm hb.symm).trans (yonedaEquiv_symm_comp b _).symm))
    exact ⟨SSet.yonedaEquiv t, (SSet.yonedaEquiv_comp t _).symm.trans
      ((congrArg SSet.yonedaEquiv ht).trans (Equiv.apply_symm_apply _ _))⟩

/-- The map of homotopy fibre products of componentwise inclusions is one. -/
theorem isComponentwiseMono_hoPullbackMap (hα : IsComponentwiseMono α)
    (hβ : IsComponentwiseMono β) : IsComponentwiseMono (hoPullback.map α β γ hf hg) := by
  refine ⟨fun q z z' h => ?_, fun q z v hv => ?_⟩
  · obtain ⟨q⟩ := q
    induction q using SimplexCategory.rec with | _ l => ?_
    apply SSet.yonedaEquiv.symm.injective
    have h' : SSet.yonedaEquiv.symm z ≫ hoPullback.map α β γ hf hg =
        SSet.yonedaEquiv.symm z' ≫ hoPullback.map α β γ hf hg :=
      (yonedaEquiv_symm_comp z _).trans
        ((congrArg SSet.yonedaEquiv.symm h).trans (yonedaEquiv_symm_comp z' _).symm)
    refine hoPullback.hom_ext (hα.eq_of_comp ?_) (hβ.eq_of_comp ?_) ?_
    · rw [Category.assoc, Category.assoc, ← hoPullback.map_fst α β γ hf hg, reassoc_of% h']
    · rw [Category.assoc, Category.assoc, ← hoPullback.map_snd α β γ hf hg, reassoc_of% h']
    · apply MonoidalClosed.uncurry_injective
      refine hγ.eq_of_comp ?_
      rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right,
        Category.assoc, Category.assoc, ← hoPullback.map_path α β γ hf hg, reassoc_of% h']
  · rw [mem_range_hoPullbackMap_iff hf hg hγ] at hv ⊢
    exact ⟨hα.2 q _ v (by rw [← NatTrans.naturality_apply (hoPullback.fst _ _) v.op z]; exact hv.1),
      hβ.2 q _ v (by rw [← NatTrans.naturality_apply (hoPullback.snd _ _) v.op z]; exact hv.2)⟩

end HoPullback

section RelLooping

variable {n : ℕ}

variable {U X U' X' : NUpleSimplicialSpace.{u} (n + 1)} {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U')
  (b : X ⟶ X') (h : u ≫ b = a ≫ u')

include h in
/-- The squares of the ends of a map of arrows with ends in the source. -/
theorem tensorHom_comp_tensorHom_curryMap :
    ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)) ≫
        ((curryMap b).app (op ⦋0⦌) ⊗ₘ (curryMap b).app (op ⦋0⦌)) =
      ((curryMap a).app (op ⦋0⦌) ⊗ₘ (curryMap a).app (op ⦋0⦌)) ≫
        ((curryMap u').app (op ⦋0⦌) ⊗ₘ (curryMap u').app (op ⦋0⦌)) := by
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ← NatTrans.comp_app, ← NatTrans.comp_app,
    ← curryMap_comp, ← curryMap_comp, h]

/-- The map of arrows with ends in the source, for componentwise inclusions. -/
theorem isComponentwiseMono_relHomMap_app (ha : ∀ M, IsComponentwiseMono (a.app M))
    (hb : ∀ M, IsComponentwiseMono (b.app M)) (L : (Fin n → SimplexCategory)ᵒᵖ) :
    IsComponentwiseMono ((relHomMap a b h).app L) :=
  isComponentwiseMono_hoPullbackMap (congrArg (NatTrans.app · L) (ends_comp_tensorHom b))
    (congrArg (NatTrans.app · L) (tensorHom_comp_tensorHom_curryMap a b h))
    (IsComponentwiseMono.tensorHom (hb _) (hb _)) (hb _)
    (IsComponentwiseMono.tensorHom (ha _) (ha _))

/-- An arrow with ends in the source comes from `X` exactly when its arrow does, if all of the
source does. -/
theorem mem_range_relHomMap_app_iff (ha : ∀ M q, Function.Surjective ((a.app M).app q))
    (hb : ∀ M, IsComponentwiseMono (b.app M)) (L : (Fin n → SimplexCategory)ᵒᵖ)
    (q : SimplexCategory) (z : ((relHom u').obj L).obj (op q)) :
    z ∈ Set.range (((relHomMap a b h).app L).app (op q)) ↔
      (hoPullback.fst _ _).app (op q) z ∈
        Set.range ((((curryMap b).app (op ⦋1⦌)).app L).app (op q)) := by
  refine (mem_range_hoPullbackMap_iff (congrArg (NatTrans.app · L) (ends_comp_tensorHom b))
    (congrArg (NatTrans.app · L) (tensorHom_comp_tensorHom_curryMap a b h))
    (IsComponentwiseMono.tensorHom (hb _) (hb _)) q z).trans (and_iff_left ?_)
  obtain ⟨x, hx⟩ := ha _ _ ((hoPullback.snd _ _).app (op q) z).1
  obtain ⟨y, hy⟩ := ha _ _ ((hoPullback.snd _ _).app (op q) z).2
  exact ⟨(x, y), Prod.ext hx hy⟩

/-- A closed cell comes from the closed cells of `X` exactly when the cell under it comes from `X`,
for a componentwise inclusion of `X` whose source is all of the source. -/
theorem mem_range_relLoopingMap_app_iff : ∀ (k : ℕ) {n : ℕ}
    {U X U' X' : NUpleSimplicialSpace.{u} (n + k)} {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U')
    (b : X ⟶ X') (h : u ≫ b = a ≫ u') (_ : ∀ M, IsComponentwiseMono (a.app M))
    (_ : ∀ M q, Function.Surjective ((a.app M).app q)) (_ : ∀ M, IsComponentwiseMono (b.app M))
    (K : Fin n → SimplexCategory) (q : SimplexCategory)
    (z : ((relLooping k u').obj (op K)).obj (op q)),
    z ∈ Set.range (((relLoopingMap k a b h).app (op K)).app (op q)) ↔
      (relLooping.toCell k u' K).app (op q) z ∈
        Set.range ((b.app (op (loopIndex k K))).app (op q))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | k + 1, _, _, _, _, _, _, _, a, b, h, ha, ha', hb, K, q, z =>
      (mem_range_relLoopingMap_app_iff k ((curryMap a).app (op ⦋1⦌)) (relHomMap a b h)
        (relUnit_comp_relHomMap a b h) (fun _ => ha _) (fun _ => ha' _)
        (fun M => isComponentwiseMono_relHomMap_app a b h ha hb M) K q z).trans
        (mem_range_relHomMap_app_iff a b h ha' hb _ q _)

/-- If the unit part `A⟨0⟩` is a union of path components of `A⟨1⟩`, a closed cell comes from the
unit part exactly when the cell under it does. -/
theorem mem_range_closedCellsGamma_map_unitHom_iff (k : ℕ)
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}
    (hA : ∀ M, IsComponentwiseMono ((A.map (SegalGamma.unitHom (1 : ℕ))).app M))
    (K : Fin n → SimplexCategory) (q : SimplexCategory)
    (c : ((closedCells k A).obj (op K)).obj (op q)) :
    c ∈ Set.range
        ((((closedCellsGamma k A).map (SegalGamma.unitHom (1 : ℕ))).app (op K)).app (op q)) ↔
      (closedCells.toCell k A K).app (op q) c ∈
        Set.range (((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k K))).app (op q)) :=
  mem_range_relLoopingMap_app_iff k (𝟙 _) (A.map (SegalGamma.unitHom (1 : ℕ)))
    (by rw [← A.map_comp, Category.id_comp]; exact congrArg A.map (SegalGamma.hom_zero_ext _ _))
    (fun _ => ⟨fun _ => Function.injective_id, fun _ s _ _ => ⟨s, rfl⟩⟩)
    (fun _ _ => Function.surjective_id) hA K q c

end RelLooping

end Supplements
