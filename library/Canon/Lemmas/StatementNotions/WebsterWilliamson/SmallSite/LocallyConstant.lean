import Canon.Lemmas.EtaleDuality.Noetherian.VanishingLocus
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmallSite.InverseImage

/-!
# Sheaves that are locally constant on a subscheme

Let `π : Y ⟶ X` be an immersion and `F` an abelian étale sheaf on `X`. The inverse image of `F` is
locally constant with finite stalks if and only if every point of `Y` has an étale neighbourhood in
`X` with a finite group of sections of `F`, such that near every point over `Y` every section is
equal to exactly one section in this group.

## Main results

* `WebsterWilliamson.SmallSite.IsBasisOver.pullSection`: the inverse image of such a group.
* `WebsterWilliamson.SmallSite.exists_isBasisOver`: every such group comes from `X`, locally.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

section

variable {X : Scheme.{u}} {G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} {S T : X.Etale}

/-- The restriction of a group that contains all the sections near every point. -/
theorem IsBasisOver.map {Z : Set X} {C : AddSubgroup (G.obj.obj (op T))} (hC : IsBasisOver G Z C)
    (a : S ⟶ T) : IsBasisOver G Z (C.map (G.obj.map a.op).hom) := fun S' b d x hx ↦ by
  have key (c : G.obj.obj (op T)) : VanishesNear (d - G.obj.map b.op (G.obj.map a.op c)) x ↔
      VanishesNear (d - G.obj.map (b ≫ a).op c) x := by
    rw [map_map]
  obtain ⟨c, hc, hc'⟩ := hC (b ≫ a) d x hx
  refine ⟨⟨_, c, c.2, rfl⟩, (key c).2 hc, ?_⟩
  rintro ⟨_, c', hc₁, rfl⟩ h
  exact Subtype.ext (congrArg (G.obj.map a.op) congr(($(hc' ⟨c', hc₁⟩ ((key c').1 h))).1))

/-- A section vanishes near the points of an open subset. -/
theorem isOpen_setOf_vanishesNear (s : G.obj.obj (op T)) : IsOpen {x | VanishesNear s x} := by
  refine isOpen_iff_forall_mem_open.2 fun x ⟨S, a, h, hx⟩ ↦ ⟨Set.range a.left, ?_, ?_, hx⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨S, a, h, x, rfl⟩
  · exact a.left.isOpenMap.isOpen_range

/-- Finitely many sections that vanish near a point vanish on one étale neighbourhood. -/
theorem exists_forall_map_eq_zero {ι : Type*} [Finite ι] {s : ι → G.obj.obj (op T)} {x : T.left}
    (h : ∀ i, VanishesNear (s i) x) :
    ∃ (S : X.Etale) (a : S ⟶ T), x ∈ Set.range a.left ∧ ∀ i, G.obj.map a.op (s i) = 0 := by
  let O : T.left.Opens := ⟨⋂ i, {y | VanishesNear (s i) y},
    isOpen_iInter_of_finite fun i ↦ isOpen_setOf_vanishesNear _⟩
  refine ⟨EtaleDuality.openSubscheme T O, EtaleDuality.openInclusion T O,
    ⟨⟨x, Set.mem_iInter.2 h⟩, rfl⟩, fun i ↦ eq_zero_of_vanishesNear fun y ↦
      vanishesNear_map_iff.2 ?_⟩
  have hy : (EtaleDuality.openInclusion T O).left y ∈ O := y.2
  exact Set.mem_iInter.1 hy i

end

variable {X Y : Scheme.{u}} {π : Y ⟶ X} {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
  {T W : Y.Etale} {U : X.Etale}

/-- Two maps over `π` factor through a common étale scheme. -/
theorem exists_comp_eq_comp_eq {U' : X.Etale} (b : T ⟶ π.etaleBaseChange.obj U)
    (b' : T ⟶ π.etaleBaseChange.obj U') : ∃ (V : X.Etale) (p : V ⟶ U) (q : V ⟶ U')
      (c : T ⟶ π.etaleBaseChange.obj V), c ≫ π.etaleBaseChange.map p = b ∧
        c ≫ π.etaleBaseChange.map q = b' := by
  have : IsCofiltered (StructuredArrow T π.etaleBaseChange) := RepresentablyFlat.cofiltered _
  obtain ⟨i, p, q, -⟩ :=
    IsCofilteredOrEmpty.cone_objs (StructuredArrow.mk b) (StructuredArrow.mk b')
  exact ⟨i.right, p.right, q.right, i.hom, StructuredArrow.w p, StructuredArrow.w q⟩

/-- The image in `X` of a point of an étale scheme over `Y`. -/
theorem hom_fst (b : T ⟶ π.etaleBaseChange.obj U) (x : T.left) :
    U.hom (pullback.fst U.hom π (b.left x)) = π (T.hom x) := by
  refine congr($(pullback.condition (f := U.hom) (g := π)) (b.left x)).trans ?_
  exact congr(π ($(MorphismProperty.Over.w b) x))

/-- The inverse image of a group that contains all the sections near every point over `Z`, for a
morphism with values in `Z`. -/
theorem IsBasisOver.pullSection {Z : Set X} {C : AddSubgroup (F.obj.obj (op U))}
    (hC : IsBasisOver F Z C) (hZ : Set.range π ⊆ Z) :
    IsBasisOver (inverseImage π F) Set.univ (C.map (SmallSite.pullSection π)) := fun S a d x _ ↦ by
  obtain ⟨S₁, a₁, U₁, s, b₁, ⟨x, rfl⟩, hs⟩ := exists_map_pullSection_eq d x
  obtain ⟨V, p, q, c, hp, hq⟩ := exists_comp_eq_comp_eq (a₁ ≫ a) b₁
  have key (v : F.obj.obj (op U)) : VanishesNear
      (d - (inverseImage π F).obj.map a.op (SmallSite.pullSection π v)) (a₁.left x) ↔
        VanishesNear (F.obj.map q.op s - F.obj.map p.op v) (pullback.fst V.hom π (c.left x)) := by
    rw [← vanishesNear_pullSection_iff, ← vanishesNear_map_iff, ← vanishesNear_map_iff, map_sub,
      map_sub, map_sub, pullSection_map, pullSection_map, map_map, map_map, map_map, hp, hq, hs]
  obtain ⟨v, hv, hv'⟩ := hC p (F.obj.map q.op s) (pullback.fst V.hom π (c.left x))
    (hom_fst c x ▸ hZ ⟨_, rfl⟩)
  refine ⟨⟨_, v, v.2, rfl⟩, (key v).2 hv, ?_⟩
  rintro ⟨_, v', hv₁, rfl⟩ h
  exact Subtype.ext (congrArg (SmallSite.pullSection π) congr(($(hv' ⟨v', hv₁⟩ ((key v').1 h))).1))

/-- Finitely many sections of an inverse image come from sections over one étale scheme, near every
point. -/
theorem exists_forall_pullSection_eq {ι : Type*} [Finite ι]
    (d : ι → (inverseImage π F).obj.obj (op W)) (w : W.left) :
    ∃ (S : Y.Etale) (a : S ⟶ W) (U : X.Etale) (b : S ⟶ π.etaleBaseChange.obj U)
      (s : ι → F.obj.obj (op U)), w ∈ Set.range a.left ∧ ∀ i,
        (inverseImage π F).obj.map b.op (pullSection π (s i)) =
          (inverseImage π F).obj.map a.op (d i) := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ A : Finset ι, ∃ (S : Y.Etale) (a : S ⟶ W) (U : X.Etale)
      (b : S ⟶ π.etaleBaseChange.obj U), w ∈ Set.range a.left ∧ ∀ i ∈ A,
        ∃ s : F.obj.obj (op U), (inverseImage π F).obj.map b.op (pullSection π s) =
          (inverseImage π F).obj.map a.op (d i) by
    obtain ⟨S, a, U, b, hw, h⟩ := this Finset.univ
    choose s hs using fun i ↦ h i (Finset.mem_univ i)
    exact ⟨S, a, U, b, s, hw, hs⟩
  intro A
  induction A using Finset.induction with
  | empty =>
    obtain ⟨i⟩ : Nonempty (StructuredArrow W π.etaleBaseChange) :=
      (RepresentablyFlat.cofiltered (F := π.etaleBaseChange) W).nonempty
    exact ⟨W, 𝟙 W, i.right, i.hom, ⟨w, rfl⟩, by simp⟩
  | insert i A _ h =>
    obtain ⟨S, a, U, b, ⟨x, rfl⟩, h⟩ := h
    obtain ⟨S', a', U', s', b', ⟨x', hx'⟩, h'⟩ := exists_map_pullSection_eq (d i) (a.left x)
    obtain ⟨P, p, q, z, e, rfl, rfl⟩ := exists_etale_pullback a a' hx'.symm
    obtain ⟨V, k, k', c, hk, hk'⟩ := exists_comp_eq_comp_eq (p ≫ b) (q ≫ b')
    refine ⟨P, p ≫ a, V, c, ⟨z, rfl⟩, fun j hj ↦ ?_⟩
    obtain rfl | hj := Finset.mem_insert.1 hj
    · exact ⟨F.obj.map k'.op s', by rw [pullSection_map, map_map, hk', ← map_map, h', map_map, e]⟩
    · obtain ⟨s, hs⟩ := h j hj
      exact ⟨F.obj.map k.op s, by rw [pullSection_map, map_map, hk, ← map_map, hs, map_map]⟩

/-- If `π` is an immersion, then a finite group that contains all the sections of the inverse image
near every point comes from a group of sections over an étale scheme over `X`, locally. -/
theorem exists_isBasisOver [IsImmersion π] {C : AddSubgroup ((inverseImage π F).obj.obj (op W))}
    [Finite C] (hC : IsBasisOver (inverseImage π F) Set.univ C) (w : W.left) :
    ∃ (U : X.Etale) (V : AddSubgroup (F.obj.obj (op U))), π (W.hom w) ∈ Set.range U.hom ∧
      Finite V ∧ IsBasisOver F (Set.range π) V := by
  obtain ⟨S, a, U, b, s, ⟨x, rfl⟩, hs⟩ := exists_forall_pullSection_eq (fun c : C ↦ c.1) w
  have hb : IsOpen (Set.range b.left) := b.left.isOpenMap.isOpen_range
  let i : (π.etaleBaseChange.obj U).left ⟶ U.left := pullback.fst U.hom π
  have : IsImmersion i := inferInstanceAs (IsImmersion (pullback.fst U.hom π))
  obtain ⟨O₁, hO₁, hb⟩ := i.isEmbedding.isInducing.isOpen_iff.1 hb
  let O : U.left.Opens := ⟨O₁ ∩ ⋂ p : C × C, {y | VanishesNear (s (p.1 + p.2) - s p.1 - s p.2) y},
    hO₁.inter (isOpen_iInter_of_finite fun p ↦ isOpen_setOf_vanishesNear _)⟩
  let j : EtaleDuality.openSubscheme U O ⟶ U := EtaleDuality.openInclusion U O
  have hj (y : O) : j.left y ∈ O := y.2
  let σ : C →+ F.obj.obj (op (EtaleDuality.openSubscheme U O)) :=
    AddMonoidHom.mk' (fun c ↦ F.obj.map j.op (s c)) fun c c' ↦ by
      rw [← sub_eq_zero, ← sub_sub, ← map_sub, ← map_sub]
      exact eq_zero_of_vanishesNear fun y ↦
        vanishesNear_map_iff.2 (Set.mem_iInter.1 (hj y).2 (c, c'))
  have hx : i (b.left x) ∈ O := by
    refine ⟨hb.symm.subset ⟨x, rfl⟩, Set.mem_iInter.2 fun p ↦ vanishesNear_pullSection_iff.1
      (vanishesNear_map_iff.1 ?_)⟩
    rw [map_sub, map_sub, map_sub, map_sub, hs, hs, hs, ← map_sub, ← map_sub, AddSubgroup.coe_add,
      add_sub_cancel_left, sub_self, map_zero]
    exact vanishesNear_zero x
  refine ⟨_, σ.range, ⟨⟨_, hx⟩, ?_⟩, .of_surjective _ σ.rangeRestrict_surjective,
    fun T g t y ⟨z, hz⟩ ↦ ?_⟩
  · refine (hom_fst b x).trans ?_
    exact congr(π ($(MorphismProperty.Over.w a) x)).symm
  · obtain ⟨y, rfl, -⟩ := Pullback.exists_preimage_pullback (f := T.hom) (g := π) y z hz.symm
    let m := π.etaleBaseChange.map (g ≫ j)
    have hm : i (m.left y) = j.left (g.left (pullback.fst T.hom π y)) :=
      congr($((EtaleDuality.isPullback_etaleBaseChange π (g ≫ j)).w) y)
    obtain ⟨x', hx'⟩ : m.left y ∈ Set.range b.left :=
      hb.subset (show i (m.left y) ∈ O₁ from hm ▸ (hj _).1)
    obtain ⟨P, p, q, z, e, rfl, rfl⟩ := exists_etale_pullback b m hx'
    have key (c : C) : VanishesNear (t - F.obj.map g.op (σ c)) (pullback.fst T.hom π (q.left z)) ↔
        VanishesNear ((inverseImage π F).obj.map q.op (pullSection π t) -
          (inverseImage π F).obj.map (p ≫ a).op c) z := by
      have h : F.obj.map g.op (σ c) = F.obj.map (g ≫ j).op (s c) := map_map _ _ _
      rw [← vanishesNear_pullSection_iff, ← vanishesNear_map_iff, map_sub, map_sub, h,
        pullSection_map, map_map, ← e, ← map_map, hs, map_map]
    obtain ⟨c, hc, hc'⟩ := hC (p ≫ a) ((inverseImage π F).obj.map q.op (pullSection π t)) z trivial
    refine ⟨⟨σ c, c, rfl⟩, (key c).2 hc, ?_⟩
    rintro ⟨_, c', rfl⟩ h
    exact Subtype.ext (congrArg σ (hc' c' ((key c').1 h)))

end WebsterWilliamson.SmallSite
