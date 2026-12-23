import Canon.Lemmas.EtaleDuality.PullSections
import Canon.Lemmas.WebsterWilliamson.Variety.EtaleSite

/-!
# Inverse images of constructible étale sheaves

The inverse image of a constructible étale sheaf of modules along a morphism of noetherian schemes
is constructible.

## Main results

* `WebsterWilliamson.SmallSite.constructibleEtaleSheaf_pull`
-/

open CategoryTheory Limits Opposite AlgebraicGeometry EtaleDuality

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

variable {R : Type} [CommRing R] {X Y : Scheme.{0}} {π : Y ⟶ X} {M : EtaleSheaf R X}

/-- The abelian sheaf of an étale sheaf of modules. -/
abbrev underlying (M : EtaleSheaf R X) : Sheaf X.smallEtaleTopology AddCommGrpCat.{0} :=
  (sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).obj M

variable {U : X.Etale}

variable (π) in
/-- The inverse images of the sections of a sheaf of modules. -/
def underlyingPull : (underlying M).obj.obj (op U) →+
    (underlying ((EtaleSheaf.pull R π).obj M)).obj.obj (op (π.etaleBaseChange.obj U)) :=
  (((EtaleSheaf.pullPushAdj R π).unit.app M).hom.app (op U)).hom.toAddMonoidHom

theorem underlyingPull_map {V : X.Etale} (f : V ⟶ U) (s : (underlying M).obj.obj (op U)) :
    underlyingPull π ((underlying M).obj.map f.op s) =
      (underlying ((EtaleSheaf.pull R π).obj M)).obj.map (π.etaleBaseChange.map f).op
        (underlyingPull π s) :=
  EtaleSheaf.pullSection_map π f s

theorem vanishesNear_underlyingPull_iff {s : (underlying M).obj.obj (op U)}
    {x : (π.etaleBaseChange.obj U).left} :
    VanishesNear (underlyingPull π s) x ↔ VanishesNear s (pullback.fst U.hom π x) :=
  EtaleSheaf.mem_vanishingLocus_pullSection_iff π

/-- The inverse image of a group that contains all the sections near every point over `Z`. -/
theorem IsBasisOver.pull {Z : Set X} {C : AddSubgroup ((underlying M).obj.obj (op U))}
    (hC : IsBasisOver (underlying M) Z C) :
    IsBasisOver (underlying ((EtaleSheaf.pull R π).obj M)) (π ⁻¹' Z) (C.map (underlyingPull π)) :=
  fun S a d x hx ↦ by
  obtain ⟨S₁, a₁, U₁, s, b₁, ⟨x, rfl⟩, hs⟩ := EtaleSheaf.exists_map_pullSection_eq π d x
  obtain ⟨V, p, q, c, hp, hq⟩ := exists_comp_eq_comp_eq (a₁ ≫ a) b₁
  let N := underlying ((EtaleSheaf.pull R π).obj M)
  have hs : N.obj.map b₁.op (underlyingPull π s) = N.obj.map a₁.op d := hs
  have key (v : (underlying M).obj.obj (op U)) :
      VanishesNear (d - N.obj.map a.op (underlyingPull π v)) (a₁.left x) ↔
        VanishesNear ((underlying M).obj.map q.op s - (underlying M).obj.map p.op v)
          (pullback.fst V.hom π (c.left x)) := by
    rw [← vanishesNear_underlyingPull_iff, ← vanishesNear_map_iff, ← vanishesNear_map_iff, map_sub,
      map_sub, map_sub, underlyingPull_map, underlyingPull_map, map_map, map_map, map_map, hp, hq,
      hs]
  have hx' : V.hom (pullback.fst V.hom π (c.left x)) ∈ Z := by
    rw [hom_fst]
    exact congr(π ($(MorphismProperty.Over.w a₁) x)) ▸ hx
  obtain ⟨v, hv, hv'⟩ := hC p ((underlying M).obj.map q.op s) (pullback.fst V.hom π (c.left x)) hx'
  refine ⟨⟨_, v, v.2, rfl⟩, (key v).2 hv, ?_⟩
  rintro ⟨_, v', hv₁, rfl⟩ h
  exact Subtype.ext (congrArg (underlyingPull π) congr(($(hv' ⟨v', hv₁⟩ ((key v').1 h))).1))

/-- The inverse image of a sheaf that is locally constant on `Z`. -/
theorem IsLocallyConstantOn.pull {Z : Set X} (h : IsLocallyConstantOn (underlying M) Z) :
    IsLocallyConstantOn (underlying ((EtaleSheaf.pull R π).obj M)) (π ⁻¹' Z) := fun y hy ↦ by
  obtain ⟨U, V, ⟨z, hz⟩, hV, h⟩ := h (π y) hy
  obtain ⟨p, -, hp⟩ := Scheme.Pullback.exists_preimage_pullback (f := U.hom) (g := π) z y hz
  exact ⟨π.etaleBaseChange.obj U, _, ⟨p, hp⟩,
    .of_surjective _ (AddMonoidHom.addSubgroupMap_surjective _ _), h.pull⟩

/-- The inverse image of a constructible étale sheaf along a morphism of noetherian schemes is
constructible. -/
theorem constructibleEtaleSheaf_pull [TopologicalSpace.NoetherianSpace X]
    [TopologicalSpace.NoetherianSpace Y] (h : constructibleEtaleSheaf R X M) :
    constructibleEtaleSheaf R Y ((EtaleSheaf.pull R π).obj M) :=
  isStratifiedConstructibleEtale_iff.2 fun Z hZ hZ' ↦ by
    obtain ⟨U, hU, h₁, h₂⟩ := isStratifiedConstructibleEtale_iff.1 h (closure (π '' Z))
      isClosed_closure (hZ'.image π π.continuous.continuousOn).closure
    obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := (closure_inter_open_nonempty_iff hU).1 h₁
    exact ⟨π ⁻¹' U, hU.preimage π.continuous, ⟨y, hy, hy'⟩,
      h₂.pull.mono fun y hy ↦ ⟨subset_closure ⟨y, hy.1, rfl⟩, hy.2⟩⟩

end WebsterWilliamson.SmallSite
