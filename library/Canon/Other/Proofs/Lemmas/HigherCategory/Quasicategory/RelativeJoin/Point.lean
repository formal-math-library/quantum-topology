import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitPreservation
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RelativeJoin.Fill

/-!
# Filled joins with a point

A join with a point filled from a cylinder collapses to a colimit cylinder after every map after
which the cylinder is one.

## Main results

* `Canon.RelativeJoin.Datum.exists_join_point`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.RelativeJoin

variable {K Y : SSet.{u}}

/-- The cylinder of a natural family on joins with a point. -/
def pointCollapse (h : K ⟶ joinShift 0 Y) : K ⊗ Δ[1] ⟶ Y where
  app a := ↾fun x ↦
    Y.map (collapse (n := 0) (SimplexCategory.const a.unop ⦋0⦌ 0)
      (SSet.stdSimplex.objEquiv x.2)).op (h.app a x.1)
  naturality a b g := ConcreteCategory.hom_ext _ _ fun x ↦ by
    show Y.map (collapse (n := 0) (SimplexCategory.const b.unop ⦋0⦌ 0)
        (g.unop ≫ SSet.stdSimplex.objEquiv x.2)).op (h.app b (K.map g x.1)) =
      Y.map g (Y.map (collapse (n := 0) _ _).op (h.app a x.1))
    rw [NatTrans.naturality_apply h g x.1]
    refine (Y.map_comp_apply _ _ _).symm.trans (Eq.trans ?_ (Y.map_comp_apply _ _ _))
    refine congrArg (fun θ ↦ Y.map θ (h.app a x.1)) (congrArg Quiver.Hom.op
      (?_ : collapse (n := 0) _ _ ≫ joinMap 0 g.unop = g.unop ≫ collapse _ _))
    exact collapse_naturality g.unop (SimplexCategory.const a.unop ⦋0⦌ 0) _

namespace Prism

/-- The three kinds of vertices of the cylinder over a point. -/
def pt {m : ℕ} (j : Fin (m + 1)) : Fin 3 → Pos m 0
  | 0 => .up j 0 0
  | 1 => .up j 0 1
  | 2 => .bot 0

theorem pt_mono {m : ℕ} {j j' : Fin (m + 1)} (hj : j ≤ j') {e e' : Fin 3} (he : e ≤ e') :
    pt j e ≤ pt j' e' := by
  match e, e', he with
  | 0, 0, _ => exact ⟨hj, le_rfl, le_rfl⟩
  | 0, 1, _ => exact ⟨hj, le_rfl, Fin.zero_le _⟩
  | 0, 2, _ => exact le_refl (0 : Fin 1)
  | 1, 1, _ => exact ⟨hj, le_rfl, le_rfl⟩
  | 1, 2, _ => exact le_refl (0 : Fin 1)
  | 2, 2, _ => exact le_refl (0 : Fin 1)
  | 1, 0, h | 2, 0, h | 2, 1, h => exact absurd h (by decide)

theorem mapPos_pt {a b : SimplexCategory} (f : a ⟶ b) (j : Fin (a.len + 1)) (e : Fin 3) :
    Pos.mapPos f (pt j e) = pt (f.toOrderHom j) e := by
  match e with
  | 0 | 1 | 2 => rfl

/-- The chain with given kinds of vertices. -/
def chain {a : SimplexCategory} (e : a ⟶ ⦋2⦌) : Chain a.len 0 (op a) :=
  (show Monotone fun l : Fin (a.len + 1) ↦ pt l (e.toOrderHom l) from
    fun _ _ h ↦ pt_mono h (e.toOrderHom.monotone h)).functor

/-- The map of kinds from two levels. -/
def kinds {a : SimplexCategory} (φ : Fin 2 × Fin 2 →o Fin 3) (t e : a ⟶ ⦋1⦌) : a ⟶ ⦋2⦌ :=
  SimplexCategory.Hom.mk ⟨fun l ↦ φ (t.toOrderHom l, e.toOrderHom l),
    fun _ _ h ↦ φ.monotone ⟨t.toOrderHom.monotone h, e.toOrderHom.monotone h⟩⟩

/-- The prism on a natural family of maps on cylinders. -/
def map (g : K ⟶ mapsFrom (cylinders 0) Y) (φ : Fin 2 × Fin 2 →o Fin 3) :
    (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y where
  app a := ↾fun x ↦ (g.app a x.1.1).app a ⟨chain (kinds φ (SSet.stdSimplex.objEquiv x.1.2)
    (SSet.stdSimplex.objEquiv x.2))⟩
  naturality a b f := ConcreteCategory.hom_ext _ _ fun x ↦ by
    show (g.app b (K.map f x.1.1)).app b ⟨chain (kinds φ (f.unop ≫ _) (f.unop ≫ _))⟩ =
      Y.map f ((g.app a x.1.1).app a ⟨chain _⟩)
    rw [NatTrans.naturality_apply g f x.1.1]
    refine Eq.trans ?_ (NatTrans.naturality_apply (g.app a x.1.1) f _)
    refine congrArg (fun y ↦ (g.app a x.1.1).app b ⟨y⟩) (chain_ext fun l ↦ ?_)
    exact mapPos_pt f.unop l _

/-- The first prism: from the cylinder to the middle one. -/
def first : Fin 2 × Fin 2 →o Fin 3 :=
  ⟨fun x ↦ if x.1 = 0 then 0 else if x.2 = 0 then 1 else 2, by decide⟩

/-- The second prism: from the collapse to the middle one. -/
def second : Fin 2 × Fin 2 →o Fin 3 :=
  ⟨fun x ↦ if x.1 = 0 then (if x.2 = 0 then 0 else 1) else 2, by decide⟩

end Prism

/-- Homotopic cylinders with both ends kept are colimits together. -/
theorem isColimitCylinder_iff_of_prism {Z : SSet.{u}} [SSet.Quasicategory Z]
    {k k' : K ⊗ Δ[1] ⟶ Z} {z : Z _⦋0⦌} {F : K ⟶ Z} (S : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ Z)
    (h₀ : SSet.ι₀ ≫ S = k) (h₁ : SSet.ι₁ ≫ S = k')
    (hstart : SSet.ι₀ ▷ Δ[1] ≫ S = fst _ _ ≫ F) (hend : SSet.ι₁ ▷ Δ[1] ≫ S = SSet.const z) :
    SSet.IsColimitCylinder k z ↔ SSet.IsColimitCylinder k' z := by
  let L : SSet.Homotopy k k' := SSet.Homotopy.ofCylinder S h₀ h₁
  have hid : SSet.IsEquivalenceEdge_o (SSet.Edge.id z) := ⟨SSet.Edge.InvStruct.invStructId z⟩
  have he : SSet.ι₁ ▷ Δ[1] ≫ S = snd _ _ ≫ SSet.yonedaEquiv.symm (SSet.Edge.id z).edge := by
    refine hend.trans (SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
    show Z.map _ z = Z.map _ (Z.map _ z)
    rw [← Z.map_comp_apply]
    exact congrArg (fun θ ↦ Z.map θ z) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  exact SSet.IsColimitCylinder.iff_of_homotopy L
    (SSet.Homotopy.isInvertible_of_ends L hid hstart he) _ hid he

open Prism

variable [SSet.Quasicategory Y] {A : K.Subcomplex}

/-- A datum over a point fills so that the join collapses to a colimit cylinder after every map
after which the given cylinder is one. -/
theorem Datum.exists_join_point (d : Datum K Y 0 A) : ∃ h : K ⟶ joinShift 0 Y,
    A.ι ≫ h = d.onPart ∧
    (∀ {a b : SimplexCategory} (κ : K.obj (op a)) (y : b ⟶ joinObj 0 a) (hy : MissesRight y),
      Y.map y.op (h.app (op a) κ) = d.boundary.val κ y hy) ∧
    (∀ {a : SimplexCategory} (κ : K.obj (op a)),
      Y.map (rightIncl 0 a).op (h.app (op a) κ) = d.point (𝟙 ⦋0⦌)) ∧
    ∀ {Z : SSet.{u}} [SSet.Quasicategory Z] (f : Y ⟶ Z),
      SSet.IsColimitCylinder
          (lift (lift (fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (snd _ _) ≫
            d.cylinder ≫ f) (f.app _ (d.point (𝟙 ⦋0⦌))) →
        SSet.IsColimitCylinder (pointCollapse h ≫ f) (f.app _ (d.point (𝟙 ⦋0⦌))) := by
  obtain ⟨g₁, g₂, h, hg₁, htop, hlow, hh, hA, hbd, hright⟩ := d.exists_join
  refine ⟨h, hA, hbd, hright, fun {Z} _ f hf ↦ ?_⟩
  let z := d.point (𝟙 ⦋0⦌)
  have hz : ∀ {a : SimplexCategory} (s : a ⟶ ⦋0⦌),
      d.point s = Y.map (SimplexCategory.const a ⦋0⦌ 0).op z := fun s ↦ by
    rw [← d.point_map]
    exact congrArg d.point (hom_ext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
  have bottom : ∀ {a : SimplexCategory} (κ : K.obj (op a)),
      (g₁.app (op a) κ).app (op a) ⟨chain (SimplexCategory.const a ⦋2⦌ 2)⟩ =
        Y.map (SimplexCategory.const a ⦋0⦌ 0).op z := fun κ ↦
    (hg₁.low κ _ fun l ↦ id).trans (hz _)
  let M : K ⊗ Δ[1] ⟶ Y := SSet.ι₁ ≫ Prism.map g₁ first
  have hG : SSet.ι₀ ≫ Prism.map g₁ first =
      lift (lift (fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (snd _ _) ≫ d.cylinder := by
    refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun ⟨κ, t⟩ ↦ ?_
    obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
    let e₀ : a.unop ⟶ ⦋2⦌ := kinds first t (SimplexCategory.const a.unop ⦋1⦌ 0)
    have hne : ∀ l, e₀.toOrderHom l ≠ 2 := fun l ↦
      (by decide : ∀ s : Fin 2, first (s, 0) ≠ 2) (t.toOrderHom l)
    have ht : chain e₀ ∈ (topChains a.unop.len 0).obj (op a.unop) := fun l ↦ by
      show ¬ Pos.IsBottom (pt l (e₀.toOrderHom l))
      match e₀.toOrderHom l, hne l with
      | 0, _ | 1, _ => exact id
      | 2, h => exact absurd rfl h
    refine (hg₁.top (a := a.unop) κ (chain e₀) ht).trans ?_
    have hc : coordHom (chain e₀) = 𝟙 a.unop := hom_ext fun l ↦ by
      show (pt l (e₀.toOrderHom l)).coord = l
      match e₀.toOrderHom l, hne l with
      | 0, _ | 1, _ => rfl
      | 2, h => exact absurd rfl h
    rw [hc]
    have hl : levelHom (chain e₀) = t := hom_ext fun l ↦ by
      show (pt l (first (t.toOrderHom l, 0))).level = t.toOrderHom l
      match t.toOrderHom l with
      | 0 | 1 => rfl
    rw [hl]
    show d.cylinder.app a ((K.map (𝟙 _).op κ, _), _) = d.cylinder.app a ((κ, _), _)
    rw [op_id, K.map_id_apply]
    refine congrArg (fun q ↦ d.cylinder.app a ((κ, q), SSet.stdSimplex.objEquiv.symm t)) ?_
    exact SSet.stdSimplex.objEquiv.injective (hom_ext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
  have hC : SSet.ι₀ ≫ Prism.map g₂ second = pointCollapse h := by
    refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun ⟨κ, t⟩ ↦ ?_
    obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
    show (g₂.app a κ).app a ⟨chain (kinds second t (SimplexCategory.const a.unop ⦋1⦌ 0))⟩ =
      Y.map (collapse (SimplexCategory.const a.unop ⦋0⦌ 0) t).op (h.app a κ)
    rw [hh (a := a.unop) κ]
    refine Eq.trans ?_ (NatTrans.naturality_apply (g₂.app a κ) _ _)
    refine congrArg (fun y ↦ (g₂.app a κ).app a ⟨y⟩) (chain_ext fun l ↦ ?_)
    show pt l (second (t.toOrderHom l, 0)) =
      Pos.ofJoin (if t.toOrderHom l = 0 then left l else right 0)
    match t.toOrderHom l with
    | 0 => exact (Pos.ofJoin_left l).symm
    | 1 => exact (Pos.ofJoin_right 0).symm
  have hM : SSet.ι₁ ≫ Prism.map g₂ second = M := by
    refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun ⟨κ, t⟩ ↦ ?_
    obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
    refine (hlow (a := a.unop) κ _ fun l ↦ ?_).trans ?_
    · show ¬ Pos.IsLevelZero (pt l (second (t.toOrderHom l, 1)))
      match t.toOrderHom l with
      | 0 => exact fun h ↦ absurd h (show (1 : Fin 2) ≠ 0 by decide)
      | 1 => exact id
    refine congrArg (fun y ↦ (g₁.app a κ).app a ⟨y⟩) (chain_ext fun l ↦ ?_)
    show Pos.lowerLevel (pt l (second (t.toOrderHom l, 1))) = pt l (first (t.toOrderHom l, 1))
    match t.toOrderHom l with
    | 0 | 1 => rfl
  let F : K ⟶ Y := d.boundary.diagram
  have hs₁ : SSet.ι₀ ▷ Δ[1] ≫ Prism.map g₁ first = fst _ _ ≫ F := by
    refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun ⟨κ, t⟩ ↦ ?_
    have ht : chain (SimplexCategory.const a.unop ⦋2⦌ 0) ∈
        (topChains a.unop.len 0).obj (op a.unop) := fun l ↦ id
    refine Eq.trans ?_ (d.cyl_zero (a := a.unop) κ (SimplexCategory.const a.unop ⦋0⦌ 0))
    refine (congrArg (fun e ↦ (g₁.app a κ).app a ⟨chain e⟩)
      (?_ : _ = SimplexCategory.const a.unop ⦋2⦌ 0)).trans ((hg₁.top κ _ ht).trans ?_)
    · rfl
    · rw [show coordHom (chain (SimplexCategory.const a.unop ⦋2⦌ 0)) = 𝟙 _ from rfl, op_id]
      exact congrArg (fun κ' ↦ d.cyl κ' _ _) (K.map_id_apply _ κ)
  have hs₂ : SSet.ι₀ ▷ Δ[1] ≫ Prism.map g₂ second = fst _ _ ≫ F := by
    refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun ⟨κ, t⟩ ↦ ?_
    obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
    have ht : chain (kinds second (SimplexCategory.const a.unop ⦋1⦌ 0) t) ∈
        (topChains a.unop.len 0).obj (op a.unop) := fun l ↦ by
      show ¬ Pos.IsBottom (pt l (second (0, t.toOrderHom l)))
      match t.toOrderHom l with
      | 0 | 1 => exact id
    refine (htop (a := a.unop) κ _ ht).trans (d.boundary.val_congr κ (hom_ext fun l ↦ ?_) _ _)
    show Pos.foldBoth (pt l (second (0, t.toOrderHom l))) = left (n := 0) l
    match t.toOrderHom l with
    | 0 | 1 => rfl
  have he₁ : SSet.ι₁ ▷ Δ[1] ≫ Prism.map g₁ first = SSet.const z := by
    refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun ⟨κ, t⟩ ↦ ?_
    obtain ⟨t, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
    refine (hg₁.low (a := a.unop) κ _ fun l ↦ ?_).trans (hz _)
    show ¬ Pos.IsLevelZero (pt l (first (1, t.toOrderHom l)))
    match t.toOrderHom l with
    | 0 => exact fun h ↦ absurd h (show (1 : Fin 2) ≠ 0 by decide)
    | 1 => exact id
  have he₂ : SSet.ι₁ ▷ Δ[1] ≫ Prism.map g₂ second = SSet.const z := by
    refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun ⟨κ, t⟩ ↦ ?_
    refine (hlow (a := a.unop) κ _ fun l ↦ id).trans ?_
    exact bottom (a := a.unop) κ
  have hfst : ∀ {S : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y}, SSet.ι₁ ▷ Δ[1] ≫ S = SSet.const z →
      SSet.ι₁ ▷ Δ[1] ≫ S ≫ f = SSet.const (f.app _ z) := fun hS ↦ by
    rw [reassoc_of% hS, SSet.const_comp]
  refine (isColimitCylinder_iff_of_prism (Prism.map g₂ second ≫ f) (k := pointCollapse h ≫ f)
    (k' := M ≫ f) (F := F ≫ f) (by rw [reassoc_of% hC]) (by rw [reassoc_of% hM])
    (by rw [reassoc_of% hs₂]) (hfst he₂)).2 ?_
  exact (isColimitCylinder_iff_of_prism (Prism.map g₁ first ≫ f) (k' := M ≫ f) (F := F ≫ f)
    (by rw [reassoc_of% hG]) (Category.assoc _ _ _).symm (by rw [reassoc_of% hs₁]) (hfst he₁)).1 hf

end Canon.RelativeJoin
