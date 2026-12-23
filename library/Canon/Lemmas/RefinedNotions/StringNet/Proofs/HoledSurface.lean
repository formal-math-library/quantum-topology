import Canon.Lemmas.BordismPresentation.StringNet.Marked.Directions
import Canon.Lemmas.RefinedNotions.StringNet.CrossQuotient
import Canon.Lemmas.RefinedNotions.StringNet.DualEquivalence
import Canon.Lemmas.RefinedNotions.StringNet.LoopOperator
import Canon.Lemmas.RefinedNotions.StringNet.Proofs.ForwardMapBijective
import Canon.Lemmas.StringNet.ExtendedFunctorial
import Canon.TensorCat.DrinfeldCenter.InducedPivotal

/-!
# String nets on a surface with holes and with the discs glued back

A surface with boundary circles becomes a closed surface when a disc is glued to each circle. The
string nets on the first surface with boundary values from the Drinfeld centre, Kirillov's display
(7.3), are the string nets with marked points on the second one, his display (7.4), which
`StringNet.extendedClosedSpace` describes for a surface that is cut into cells.

## Main results

* `RefinedNotions.StringNet.nonempty_quotient_equiv`: string nets with one strand to each circle, where
  a loop along a circle is its dimension, are string nets with marked points.
* `RefinedNotions.StringNet.exists_boundarySpace_equiv_of_dual_iso`: Kirillov's Theorem 7.2.
* `RefinedNotions.StringNet.exists_boundarySpace_equiv_extendedClosedSpace`: Kirillov's Theorem 7.2
  with the objects of the centre on the strands that leave the marked points.
-/

open CategoryTheory MonoidalCategory Set Function Filter Topology TensorCat Idempotents
open BordismPresentation.StringNet BordismPresentation.StringNets Published5.StringNet
open FurtherTheorems.AnnularNets
open _root_.StringNet (extendedClosedSpace)
open scoped Manifold

noncomputable section

namespace RefinedNotions.StringNet

universe w s t r v u

section Parts

variable {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
  [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {τ : SurfaceOrientation T} {A : Type} {h : A → ℂ → T}
  {D V E F : Type r} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- The edge from the marked point of a face runs up the disc round this point. -/
theorem sameStart_ray {Δ : CellDecomposition τ M base} {Φ : Set F} {f : Φ} {a : A}
    {time place : D → ℝ} {q : ℝ} (H : IsLegSquare Δ f (h a) time place (5 / 8) q) :
    SameStart (ray h a) (markedArc Δ f) :=
  ⟨1, ⟨one_pos, le_rfl⟩, id, fun t => q * t, ⟨rfl, strictMonoOn_id, continuousOn_id, mapsTo_id _⟩,
    ⟨mul_zero _, fun _ _ _ _ h => mul_lt_mul_of_pos_left h H.leg_place.1, by fun_prop, fun t ht =>
      ⟨mul_nonneg H.leg_place.1.le ht.1, by nlinarith [H.leg_place.1, H.leg_place.2, ht.1, ht.2]⟩⟩,
    fun t ht => (H.leg t ⟨ht.1, by linarith [ht.2]⟩).symm⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]

/-- Relations that are carried to those that pull strands across the marked points. -/
theorem nonempty_quotient_equiv_of_map_eq {v : A → ℝ → T} {Z : A → Center C} {X : Type*}
    [AddCommGroup X] [Module k X] {N : Submodule k X} {P : Set T} (hP : P = range fun a => v a 0)
    (Θ : X ≃ₗ[k] MarkedSpace k τ P v fun a => (Z a).1)
    (hΘ : N.map Θ.toLinearMap = pullRelations k τ P v Z) :
    Nonempty ((X ⧸ N) ≃ₗ[k] ExtendedSpace k τ v Z) := by
  subst hP
  exact ⟨Submodule.Quotient.equiv _ _ Θ hΘ⟩

variable [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} [Fintype A] {c : Collars σ A}
  {ι : S → T}

/-- **The drawn string nets on the surface with holes and with the discs glued back.** When every
loop along a boundary circle is its dimension, strands may be pulled across the marked points. -/
theorem nonempty_quotient_equiv (H : IsFilling c τ ι h) (Y : A → DrinfeldCenter C)
    (Δ : CellDecomposition τ M base) {Φ : Set F} (e : A ≃ Φ)
    (he : Injective fun f : Φ => M.vert (base.1 f))
    (hΔ : ∀ a, ∃ time place q, IsLegSquare Δ (e a) (h a) time place (5 / 8) q) :
    Nonempty ((SpaceWithLegs k σ c.interior (c.value fun a => oneLeg (Y a)) ⧸ loopRelations k c Y)
      ≃ₗ[k] ExtendedSpace k τ (ray h) fun a => ((Y a)ᘁ : DrinfeldCenter C)) := by
  have := τ.t2Space
  have hb := H.forwardMap_bijective (k := k) (points_oneLeg Y) (isUnitCentral_of_isFusion k C)
  refine nonempty_quotient_equiv_of_map_eq (congrArg range (funext fun a => (ray_zero h a).symm))
    (.ofBijective (H.forwardMap k (points_oneLeg Y)) hb) ?_
  rw [loopRelations_eq_span_dual]
  exact map_span_eq_pullRelations Δ (he.comp e.injective) (isUnitCentral_of_isFusion k C) hΔ
    (fun _ _ _ => rfl) _ rfl hb.2 (H.exists_frequently_crossLoop k Y)

end Parts

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- **String nets on a surface with holes and with the discs glued back** (Kirillov, Theorem 7.2).
The surface `T` is the surface `S` with a disc `h a` glued to each boundary circle. It is cut into
cells such that the centre of the disc `h a` is the marked point of a face `e a` and the strand from
there into the face runs up the disc. Then the string nets on `S` with the boundary values `K (Z a)`
are those on `T` with a strand to each marked point that is coloured by `Z a`, and so leaves the
marked point with the colour `Y (e a)`, the dual of `Z a`. -/
theorem exists_boundarySpace_equiv_of_dual_iso :
    ∃ K : DrinfeldCenter C ≌ Karoubi (Mat_ (CircleCat k C)),
      ∀ {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
        [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type} [Fintype A]
        {c : Collars σ A} {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
        [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {τ : SurfaceOrientation T} {ι : S → T}
        {h : A → ℂ → T} (_ : IsFilling c τ ι h) {D V E F : Type r} [Finite D]
        {M : CombinatorialMapB D V E F} (o : _root_.StringNet.Orientation M)
        {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition τ M base)
        (Y : F → Option (DrinfeldCenter C)) (e : A ≃ {f | (Y f).isSome})
        (_ : ∀ a, ∃ time place q, IsLegSquare Δ (e a) (h a) time place (5 / 8) q)
        (Z : A → DrinfeldCenter C)
        (_ : ∀ a, Nonempty (((Z a)ᘁ : DrinfeldCenter C) ≅ (Y (e a)).get (e a).2)),
        Nonempty (BoundarySpace k c (boxProduct k fun a => K.functor.obj (Z a)) ≃ₗ[k]
          extendedClosedSpace k C M o base Y) := by
  obtain ⟨K, hK⟩ := exists_boundarySpace_equiv k C
  refine ⟨K, fun {S} _ _ _ {σ A} _ {c T} _ _ _ {τ ι h} H {D V E F} _ {M} o {base} Δ Y e hΔ Z hZ
    => ?_⟩
  have := τ.t2Space
  have hY : Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f) :=
    (e.injective_comp _).1 fun a b hab => H.injective (by
      obtain ⟨_, _, _, ha⟩ := hΔ a
      obtain ⟨_, _, _, hb⟩ := hΔ b
      exact ha.centre.trans ((congrArg Δ.point hab).trans hb.centre.symm))
  obtain ⟨e₁⟩ := hK c Z
  obtain ⟨e₂⟩ := nonempty_quotient_equiv (k := k) H Z Δ e hY hΔ
  set X : A → Center C := fun a => ((Z a)ᘁ : DrinfeldCenter C)
  let Y' : F → Option (Center C) := extend (fun a => (e a : F)) (fun a => some (X a)) fun _ => none
  have hX : ∀ a, Y' (e a) = some (X a) :=
    (Subtype.val_injective.comp e.injective).extend_apply _ _
  have hn : ∀ f, ¬(Y f).isSome → Y' f = none := fun f hf =>
    extend_apply' _ _ _ fun ⟨a, ha⟩ => hf (ha ▸ (e a).2)
  have hY' : ∀ f, (Y' f).isSome ↔ (Y f).isSome := fun f => by
    by_cases h : (Y f).isSome
    · obtain ⟨a, ha⟩ := e.surjective ⟨f, h⟩
      obtain rfl : (e a : F) = f := by rw [ha]
      exact iff_of_true (hX a ▸ rfl) h
    · exact iff_of_false (by simp [hn f h]) h
  have hget : ∀ a h', (Y' (e a)).get h' = X a := fun a h' =>
    Option.some_injective _ ((Option.some_get h').trans (hX a))
  have hs : ∀ a, SameStart (ray h a) (markedArc Δ (e a)) := fun a =>
    let ⟨_, _, _, h'⟩ := hΔ a
    sameStart_ray h'
  obtain ⟨e₃⟩ := nonempty_linearEquiv_of_sameStart (k := k) (σ := τ) (v := ray h)
    (v' := fun f : {f | (Y' f).isSome} => markedArc Δ f)
    (Y := X) (Y' := fun f => (Y' f).get f.2)
    (fun a => ⟨⟨e a, (hY' _).2 (e a).2⟩, hs a, hget _ _⟩) fun f => by
      obtain ⟨a, ha⟩ := e.surjective ⟨f, (hY' _).1 f.2⟩
      have ha : (e a : F) = f := by rw [ha]
      obtain rfl : ⟨e a, (hY' _).2 (e a).2⟩ = f := Subtype.ext ha
      exact ⟨a, hs a, hget _ _⟩
  obtain ⟨e₄, -⟩ := exists_extendedClosedEquiv (k := k) (o := o) (Y := Y') Δ
    (fun f g hfg => by
      have h := @hY ⟨f, (hY' _).1 f.2⟩ ⟨g, (hY' _).1 g.2⟩ hfg
      exact Subtype.ext (by simpa using h)) (isUnitCentral_of_isFusion k C)
  obtain ⟨e₅⟩ := _root_.StringNet.nonempty_extendedClosed_equiv_of_rel (k := k) (M := M) (o := o)
    (base := base.1) (Y := Y') (Y' := Y) fun f => by
      by_cases h : (Y f).isSome
      · obtain ⟨a, ha⟩ := e.surjective ⟨f, h⟩
        obtain rfl : (e a : F) = f := by rw [ha]
        rw [hX, ← Option.some_get h]
        exact .some (hZ a)
      · rw [Option.not_isSome_iff_eq_none.1 h, hn f h]
        exact .none
  exact ⟨e₁ ≪≫ₗ e₂ ≪≫ₗ e₃ ≪≫ₗ e₄.symm ≪≫ₗ e₅⟩

/-- **String nets on a surface with holes and with the discs glued back** (Kirillov, Theorem 7.2),
with the same object of the Drinfeld centre on a boundary circle and on the strand that leaves the
marked point of its disc. The equivalence `K` is that of `exists_boundarySpace_equiv_of_dual_iso`
after an equivalence of the centre that takes each object to its dual. -/
theorem exists_boundarySpace_equiv_extendedClosedSpace :
    ∃ K : DrinfeldCenter C ≌ Karoubi (Mat_ (CircleCat k C)),
      ∀ {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
        [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type} [Fintype A]
        {c : Collars σ A} {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
        [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {τ : SurfaceOrientation T} {ι : S → T}
        {h : A → ℂ → T} (_ : IsFilling c τ ι h) {D V E F : Type r} [Finite D]
        {M : CombinatorialMapB D V E F} (o : _root_.StringNet.Orientation M)
        {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition τ M base)
        (Y : F → Option (DrinfeldCenter C)) (e : A ≃ {f | (Y f).isSome})
        (_ : ∀ a, ∃ time place q, IsLegSquare Δ (e a) (h a) time place (5 / 8) q),
        Nonempty (BoundarySpace k c (boxProduct k fun a => K.functor.obj ((Y (e a)).get (e a).2))
          ≃ₗ[k] extendedClosedSpace k C M o base Y) := by
  obtain ⟨K, hK⟩ := exists_boundarySpace_equiv_of_dual_iso k C
  obtain ⟨F, hF⟩ := exists_centreDualEquivalence k C
  refine ⟨F.trans K, fun {S} _ _ _ {σ A} _ {c T} _ _ _ {τ ι h} H {D V E F'} _ {M} o {base} Δ Y e
    hΔ => hK H o Δ Y e hΔ (fun a => F.functor.obj ((Y (e a)).get (e a).2)) fun a => ?_⟩
  obtain ⟨i⟩ := hF ((Y (e a)).get (e a).2)
  exact ⟨⟨rightAdjointMate i.inv, rightAdjointMate i.hom, by simp [← comp_rightAdjointMate],
    by simp [← comp_rightAdjointMate]⟩ ≪≫ (PivotalCategoryB.pivotalIso _).symm⟩

end RefinedNotions.StringNet
