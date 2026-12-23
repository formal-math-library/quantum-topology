/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Union.Pair
import Canon.Lemmas.Supplements.GraphHQFT.Union.Trans

/-!
# Disjoint unions of coloured cobordisms are associative

Both ways to form the disjoint union of three coloured cobordisms have these three as parts that
make them up, so they represent the same morphism.

## Main definitions

* `Supplements.GraphHQFT.IsUnionOf`: a coloured cobordism is a disjoint union of a family.
* `Supplements.GraphHQFT.IsAssoc`: both ways to form the disjoint union of three surfaces give the
  same surface.

## Main results

* `Supplements.GraphHQFT.sameMorphism_assoc`: disjoint unions are associative.
-/

open Set Function HQFT CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT

/-- A family of three. -/
def triple {A : Option Bool → Sort*} (a : A (some true)) (b : A (some false)) (c : A none) :
    ∀ i, A i
  | some true => a
  | some false => b
  | none => c

/-- Maps of three types that are together bijective, as a family. -/
theorem bijective_option {A : Option Bool → Type*} {B : Type*} {f : ∀ i, A i → B}
    (h : Bijective (Sum.elim (Sum.elim (f (some true)) (f (some false))) (f none))) :
    Bijective fun y : Σ i, A i => f y.1 y.2 := by
  let e : (Σ i, A i) → (A (some true) ⊕ A (some false)) ⊕ A none := fun y => match y with
    | ⟨some true, a⟩ => .inl (.inl a)
    | ⟨some false, a⟩ => .inl (.inr a)
    | ⟨none, a⟩ => .inr a
  have he : Bijective e := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_ | _ | _, a⟩ ⟨_ | _ | _, a'⟩ h <;> cases h <;> rfl
    · rintro ((a | a) | a)
      exacts [⟨⟨some true, a⟩, rfl⟩, ⟨⟨some false, a⟩, rfl⟩, ⟨⟨none, a⟩, rfl⟩]
  have hf : (fun y : Σ i, A i => f y.1 y.2) =
      Sum.elim (Sum.elim (f (some true)) (f (some false))) (f none) ∘ e := by
    ext ⟨_ | _ | _, a⟩ <;> rfl
  exact hf ▸ h.comp he

section Sum

variable {A B D Y Z : Type*}

theorem bijective_left {f : A → Y} {g : B → Y} {q : Y → Z} {c : D → Z}
    (h : Bijective (Sum.elim f g)) (h' : Bijective (Sum.elim q c)) :
    Bijective (Sum.elim (Sum.elim (q ∘ f) (q ∘ g)) c) := by
  have e : Sum.elim (Sum.elim (q ∘ f) (q ∘ g)) c = Sum.elim q c ∘ Sum.map (Sum.elim f g) id := by
    ext ((a | b) | d) <;> rfl
  exact e ▸ h'.comp (h.sumMap bijective_id)

theorem bijective_right {f : B → Y} {g : D → Y} {q : Y → Z} {a : A → Z}
    (h : Bijective (Sum.elim f g)) (h' : Bijective (Sum.elim a q)) :
    Bijective (Sum.elim (Sum.elim a (q ∘ f)) (q ∘ g)) := by
  have e : Sum.elim (Sum.elim a (q ∘ f)) (q ∘ g) =
      Sum.elim a q ∘ Sum.map id (Sum.elim f g) ∘ Equiv.sumAssoc A B D := by
    ext ((a | b) | d) <;> rfl
  exact e ▸ h'.comp ((bijective_id.sumMap h).comp (Equiv.bijective _))

end Sum

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The coloured cobordism `Q` is a disjoint union of the cobordisms `P i`, and its ends are those
of the surfaces between which these run. -/
def IsUnionOf {ι : Type*} {N N' : ι → ColouredSurface S φ} (P : ∀ i, ColouredCobordism (N i) (N' i))
    {L M : ColouredSurface S φ} (Q : ColouredCobordism L M) {U : ι → Set L.M} {V : ι → Set M.M}
    (e : ∀ i, (N i).IsoOnto L (U i)) (d : ∀ i, (N' i).IsoOnto M (V i)) : Prop :=
  ∃ (h : Q.mapClass.Rep) (u : ∀ i, (P i).space.W → Q.space.W)
    (F : ∀ i, (P i).toColouredXGraph.Part Q.toColouredXGraph h (u i)), IsUnion F ∧
      ∀ i, (P i).source.Carries Q.source (e i) (u i) (F i).Keeps ∧
        (P i).target.Carries Q.target (d i) (u i) (F i).Keeps

/-- Disjoint unions of the same cobordisms represent the same morphism. -/
theorem IsUnionOf.sameMorphism {ι : Type*} {N N' : ι → ColouredSurface S φ}
    {P : ∀ i, ColouredCobordism (N i) (N' i)} {L M : ColouredSurface S φ}
    {Q Q' : ColouredCobordism L M} {U : ι → Set L.M} {V : ι → Set M.M}
    {e : ∀ i, (N i).IsoOnto L (U i)} {d : ∀ i, (N' i).IsoOnto M (V i)} (hQ : IsUnionOf P Q e d)
    (hQ' : IsUnionOf P Q' e d) (hU : ⋃ i, U i = univ) (hV : ⋃ i, V i = univ) :
    Q.SameMorphism Q' := by
  obtain ⟨_, _, _, K, H⟩ := hQ
  obtain ⟨_, _, _, K', H'⟩ := hQ'
  exact sameMorphism_of_isUnion K K' hU hV (fun i => (H i).1) (fun i => (H' i).1)
    (fun i => (H i).2) fun i => (H' i).2

variable {L L' L'' M M' M'' A A' B B' : ColouredSurface S φ} {P : ColouredCobordism L M}
  {P' : ColouredCobordism L' M'} {P'' : ColouredCobordism L'' M''} {T : ColouredCobordism B B'}

/-- Three coloured cobordisms as a family. -/
def three (P : ColouredCobordism L M) (P' : ColouredCobordism L' M')
    (P'' : ColouredCobordism L'' M'') : ∀ i, ColouredCobordism
      (triple (A := fun _ => ColouredSurface S φ) L L' L'' i)
      (triple (A := fun _ => ColouredSurface S φ) M M' M'' i) :=
  triple P P' P''

variable {U U' U'' : Set B.M} {V V' V'' : Set B'.M} {e : L.IsoOnto B U} {e' : L'.IsoOnto B U'}
  {e'' : L''.IsoOnto B U''} {d : M.IsoOnto B' V} {d' : M'.IsoOnto B' V'} {d'' : M''.IsoOnto B' V''}

variable (P P' P'' T e e' e'' d d' d'') in
/-- The coloured cobordism `T` is a disjoint union of three. -/
def IsUnionOfThree : Prop :=
  IsUnionOf (three P P' P'') T (U := triple (A := fun _ => Set B.M) U U' U'')
    (V := triple (A := fun _ => Set B'.M) V V' V'') (triple e e' e'') (triple d d' d'')

/-- A coloured cobordism with three parts that make it up. -/
theorem isUnionOfThree {h : T.mapClass.Rep} {u : P.space.W → T.space.W}
    {u' : P'.space.W → T.space.W} {u'' : P''.space.W → T.space.W}
    (F : P.toColouredXGraph.Part T.toColouredXGraph h u)
    (F' : P'.toColouredXGraph.Part T.toColouredXGraph h u')
    (F'' : P''.toColouredXGraph.Part T.toColouredXGraph h u'') (hu : IsInclusion u)
    (hu' : IsInclusion u') (hu'' : IsInclusion u'')
    (hb : Bijective (Sum.elim (Sum.elim u u') u''))
    (ha : Bijective (Sum.elim (Sum.elim F.arc F'.arc) F''.arc))
    (hc : Bijective (Sum.elim (Sum.elim F.coupon F'.coupon) F''.coupon))
    (hp : T.points = u '' P.points ∪ u' '' P'.points ∪ u'' '' P''.points)
    (hs : P.source.Carries T.source e u F.Keeps) (hs' : P'.source.Carries T.source e' u' F'.Keeps)
    (hs'' : P''.source.Carries T.source e'' u'' F''.Keeps)
    (ht : P.target.Carries T.target d u F.Keeps) (ht' : P'.target.Carries T.target d' u' F'.Keeps)
    (ht'' : P''.target.Carries T.target d'' u'' F''.Keeps) :
    IsUnionOfThree P P' P'' T e e' e'' d d' d'' := by
  let v : ∀ i, (three P P' P'' i).space.W → T.space.W := triple u u' u''
  let K : ∀ i, (three P P' P'' i).toColouredXGraph.Part T.toColouredXGraph h (v i) :=
    triple F F' F''
  refine ⟨h, v, K, ⟨?_, bijective_option hb, bijective_option (f := fun i => (K i).arc) ha,
    bijective_option (f := fun i => (K i).coupon) hc, ?_⟩, ?_⟩
  · rintro (_ | _ | _)
    exacts [hu'', hu', hu]
  · rw [hp, iUnion_option, union_comm]
    exact congrArg (u'' '' P''.points ∪ ·)
      (iSup_bool_eq (f := fun b => v (some b) '' (three P P' P'' (some b)).points)).symm
  · rintro (_ | _ | _)
    exacts [⟨hs'', ht''⟩, ⟨hs', ht'⟩, ⟨hs, ht⟩]

/-- Inclusions of components are composed. -/
theorem isInclusion_comp {V W Z : HQFT.Cobordism.{0} 2} {u : V.W → W.W} {v : W.W → Z.W}
    (hv : IsInclusion v) (hu : IsInclusion u) : IsInclusion (v ∘ u) where
  isLocalDiffeomorph w := (hu.isLocalDiffeomorph w).comp _ _ (hv.isLocalDiffeomorph _)
  injective := hv.injective.comp hu.injective
  isPreserving := hv.isPreserving.comp hu.isPreserving
    (hv.isLocalDiffeomorph.mdifferentiable (by simp))
    (hu.isLocalDiffeomorph.mdifferentiable (by simp))
  mem_boundaryPoints w := (hv.mem_boundaryPoints _).trans (hu.mem_boundaryPoints w)

section Left

variable {D₁ : L.DisjointUnion L' A} {D₂ : A.DisjointUnion L'' B} {E₁ : M.DisjointUnion M' A'}
  {E₂ : A'.DisjointUnion M'' B'} {Q : ColouredCobordism A A'}

/-- The disjoint union with a disjoint union on the left is one of three cobordisms. -/
theorem isUnionOf_left (K : ColouredCobordism.DisjointUnion D₁ E₁ P P' Q)
    (K' : ColouredCobordism.DisjointUnion D₂ E₂ Q P'' T) (hU : D₂.i.toFun '' D₁.U = U)
    (hU' : D₂.i.toFun '' D₁.V = U') (hV : E₂.i.toFun '' E₁.U = V)
    (hV' : E₂.i.toFun '' E₁.V = V') : IsUnionOfThree P P' P'' T (D₁.i.trans D₂.i hU)
      (D₁.j.trans D₂.i hU') D₂.j (E₁.i.trans E₂.i hV) (E₁.j.trans E₂.i hV') E₂.j := by
  have hi := isInclusion_i K.toManifoldUnion
  have hj := isInclusion_i K.toManifoldUnion.symm
  have hi' := isInclusion_i K'.toManifoldUnion
  obtain ⟨F, ha, hc, hF⟩ := exists_trans K.part₀ K'.part₀ hi hi' fun w =>
    ((isUnion_pairPart K).mem_support_iff (i := true)).1
  obtain ⟨F', ha', hc', hF'⟩ := exists_trans K.part₁ K'.part₀ hj hi' fun w =>
    ((isUnion_pairPart K).mem_support_iff (i := false)).1
  refine isUnionOfThree F F' K'.part₁ (isInclusion_comp hi' hi) (isInclusion_comp hi' hj)
    (isInclusion_i K'.toManifoldUnion.symm)
    (bijective_left (bijective_disjointUnion K) (bijective_disjointUnion K')) ?_ ?_ ?_
    (carries_comp hU hi hi' hF K.source_i K'.source_i)
    (carries_comp hU' hj hi' hF' K.source_j K'.source_i) K'.source_j
    (carries_comp hV hi hi' hF K.target_i K'.target_i)
    (carries_comp hV' hj hi' hF' K.target_j K'.target_i) K'.target_j
  · rw [ha, ha']
    exact bijective_left K.bijective_arc K'.bijective_arc
  · rw [hc, hc']
    exact bijective_left K.bijective_coupon K'.bijective_coupon
  · rw [K'.points_eq, K.points_eq, image_union]
    exact congrArg₂ (fun A B => A ∪ B ∪ K'.j '' P''.points) (image_comp _ _ _).symm
      (image_comp _ _ _).symm

end Left

section Right

variable {D₁ : L'.DisjointUnion L'' A} {D₂ : L.DisjointUnion A B} {E₁ : M'.DisjointUnion M'' A'}
  {E₂ : M.DisjointUnion A' B'} {Q : ColouredCobordism A A'}

/-- The disjoint union with a disjoint union on the right is one of three cobordisms. -/
theorem isUnionOf_right (K : ColouredCobordism.DisjointUnion D₁ E₁ P' P'' Q)
    (K' : ColouredCobordism.DisjointUnion D₂ E₂ P Q T) (hU : D₂.j.toFun '' D₁.U = U')
    (hU' : D₂.j.toFun '' D₁.V = U'') (hV : E₂.j.toFun '' E₁.U = V')
    (hV' : E₂.j.toFun '' E₁.V = V'') : IsUnionOfThree P P' P'' T D₂.i (D₁.i.trans D₂.j hU)
      (D₁.j.trans D₂.j hU') E₂.i (E₁.i.trans E₂.j hV) (E₁.j.trans E₂.j hV') := by
  have hi := isInclusion_i K.toManifoldUnion
  have hj := isInclusion_i K.toManifoldUnion.symm
  have hj' := isInclusion_i K'.toManifoldUnion.symm
  obtain ⟨F, ha, hc, hF⟩ := exists_trans K.part₀ K'.part₁ hi hj' fun w =>
    ((isUnion_pairPart K).mem_support_iff (i := true)).1
  obtain ⟨F', ha', hc', hF'⟩ := exists_trans K.part₁ K'.part₁ hj hj' fun w =>
    ((isUnion_pairPart K).mem_support_iff (i := false)).1
  refine isUnionOfThree K'.part₀ F F' (isInclusion_i K'.toManifoldUnion) (isInclusion_comp hj' hi)
    (isInclusion_comp hj' hj)
    (bijective_right (bijective_disjointUnion K) (bijective_disjointUnion K')) ?_ ?_ ?_
    K'.source_i (carries_comp hU hi hj' hF K.source_i K'.source_j)
    (carries_comp hU' hj hj' hF' K.source_j K'.source_j) K'.target_i
    (carries_comp hV hi hj' hF K.target_i K'.target_j)
    (carries_comp hV' hj hj' hF' K.target_j K'.target_j)
  · rw [ha, ha']
    exact bijective_right K.bijective_arc K'.bijective_arc
  · rw [hc, hc']
    exact bijective_right K.bijective_coupon K'.bijective_coupon
  · rw [K'.points_eq, K.points_eq, image_union, ← union_assoc]
    exact congrArg₂ (fun A B => K'.i '' P.points ∪ A ∪ B) (image_comp _ _ _).symm
      (image_comp _ _ _).symm

end Right

omit [RightRigidCategory C] in
/-- The parts of a surface in a disjoint union of three cover it. -/
theorem iUnion_triple {D₁ : L'.DisjointUnion L'' A} {D₂ : L.DisjointUnion A B}
    (h : D₂.j.toFun '' D₁.V = U'') :
    ⋃ i, triple (A := fun _ => Set B.M) D₂.U (D₂.j.toFun '' D₁.U) U'' i = univ := by
  subst h
  refine eq_univ_of_forall fun m => mem_iUnion.2 ?_
  obtain hm | hm : m ∈ D₂.U ∪ D₂.V := D₂.isCompl.sup_eq_top.ge (mem_univ m)
  · exact ⟨some true, hm⟩
  · obtain ⟨n, rfl⟩ := D₂.j.range_eq.ge hm
    obtain hn | hn : n ∈ D₁.U ∪ D₁.V := D₁.isCompl.sup_eq_top.ge (mem_univ n)
    exacts [⟨some false, n, hn, rfl⟩, ⟨none, n, hn, rfl⟩]

/-- The disjoint unions `(L ⊔ L') ⊔ L''` and `L ⊔ (L' ⊔ L'')` are the same surface. -/
structure IsAssoc (D₁ : L.DisjointUnion L' A) (D₂ : A.DisjointUnion L'' B)
    (D₁' : L'.DisjointUnion L'' A') (D₂' : L.DisjointUnion A' B) : Prop where
  image_left : D₂.i.toFun '' D₁.U = D₂'.U
  image_middle : D₂.i.toFun '' D₁.V = D₂'.j.toFun '' D₁'.U
  image_right : D₂'.j.toFun '' D₁'.V = D₂.V
  left : D₁.i.trans D₂.i image_left = D₂'.i
  middle : D₁.j.trans D₂.i image_middle = D₁'.i.trans D₂'.j rfl
  right : D₂.j = D₁'.j.trans D₂'.j image_right

/-- **Disjoint unions are associative**: `(P ⊔ P') ⊔ P''` and `P ⊔ (P' ⊔ P'')` represent the same
morphism. -/
theorem sameMorphism_assoc {N N' : ColouredSurface S φ} {D₁ : L.DisjointUnion L' A}
    {D₂ : A.DisjointUnion L'' B} {D₁' : L'.DisjointUnion L'' N} {D₂' : L.DisjointUnion N B}
    {E₁ : M.DisjointUnion M' A'} {E₂ : A'.DisjointUnion M'' B'} {E₁' : M'.DisjointUnion M'' N'}
    {E₂' : M.DisjointUnion N' B'} (hD : IsAssoc D₁ D₂ D₁' D₂') (hE : IsAssoc E₁ E₂ E₁' E₂')
    {Q : ColouredCobordism A A'} {Q' : ColouredCobordism N N'} {T' : ColouredCobordism B B'}
    (K : ColouredCobordism.DisjointUnion D₁ E₁ P P' Q)
    (K₁ : ColouredCobordism.DisjointUnion D₂ E₂ Q P'' T)
    (K' : ColouredCobordism.DisjointUnion D₁' E₁' P' P'' Q')
    (K₁' : ColouredCobordism.DisjointUnion D₂' E₂' P Q' T') : T.SameMorphism T' := by
  have h₁ := isUnionOf_left K K₁ hD.image_left hD.image_middle hE.image_left hE.image_middle
  have h₂ := isUnionOf_right K' K₁' rfl hD.image_right rfl hE.image_right
  rw [hD.left, hD.middle, hD.right, hE.left, hE.middle, hE.right] at h₁
  exact h₁.sameMorphism h₂ (iUnion_triple hD.image_right) (iUnion_triple hE.image_right)

end Supplements.GraphHQFT
