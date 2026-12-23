import Canon.Lemmas.BordismPresentation.StringNet.Marked.LoopColour
import Canon.Lemmas.BordismPresentation.StringNet.Marked.LoopIso
import Canon.Lemmas.Published5.StringNet.CentreProjectorDual
import Canon.Lemmas.Published5.StringNet.CrossingAbove
import Canon.Lemmas.Published5.StringNet.CrossingClass
import Canon.Lemmas.Published5.StringNet.ExtendedBoundary
import Canon.Lemmas.Published5.StringNet.InsertedLoop
import Canon.Lemmas.Published5.StringNet.InsertionStraight
import Canon.Lemmas.Published5.StringNet.MarkedCollars
import Canon.Lemmas.Published5.StringNet.MovedDiscs
import Canon.Lemmas.Published5.StringNet.RingCrossing
import Canon.Lemmas.Published5.StringNet.StraightLoop
import Canon.Lemmas.Published5.StringNet.StraightNear
import Canon.Lemmas.Published5.StringNet.Unreversed
import Canon.Lemmas.StringNet.CentreReplace

/-!
# String nets with boundary values in the centre are those of the extended surface

Kirillov's Theorem 7.2: the string nets of a surface with boundary circles, with objects of the
Drinfeld centre as boundary values, are the string nets of the closed surface with marked points
that are labelled by these objects. The surface with boundary circles is the closed surface without
small squares round the marked points, and its collars are the rings round these squares.

## Main results

* `Published5.StringNet.exists_addsCrossLoop_insertAt`: the string nets with one leg at every circle
  are those off the marked points, and a loop in a collar is a small loop round the marked point.
* `Published5.StringNet.nonempty_squareCollars_equiv_extendedClosedSpace`: the theorem.
* `Published5.StringNet.exists_boundarySpace_equiv_extendedClosedSpace`: there are such squares.
-/

open CategoryTheory MonoidalCategory TensorCat Idempotents Set Function Autonomous
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Supplements.StringNet
open _root_.StringNet (extendedClosedSpace)
open scoped Manifold

universe w s v u t

namespace Published5.StringNet

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : _root_.StringNet.Orientation M)
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {A : Type} [Fintype A]

include o in
/-- **A loop in a collar is a small loop round the marked point.** Given discs round the marked
points can be moved inside themselves so that the string nets of the surface without small squares
in the new discs, with one leg at every circle, are the string nets off the marked points. Then a
loop that crosses the leg in the collar of a circle is a small loop round the marked point. -/
theorem exists_addsCrossLoop_insertAt [Nonempty S] {Y : F → Option (Center C)}
    (Δ : CellDecomposition σ M base)
    (hΦ : Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f))
    (α : A ≃ {f | (Y f).isSome}) (Z : A → DrinfeldCenter C)
    (hZ : ∀ a, (Y (α a)).get (α a).2 = ((Z a)ᘁ : DrinfeldCenter C))
    (hX : ∀ a b, ((Z a).1ᘁ : C) = ((Z b).1ᘁ : C) → (Z a).1 = (Z b).1)
    {g : A → ℂ → S} (hd₀ : ∀ a, IsEmbeddedDisc σ univ (g a))
    (hg₀ : Pairwise fun a b => Disjoint (g a '' unitSquare) (g b '' unitSquare))
    (hc : ∀ a, g a squareCentre = Δ.point (M.vert (base.1 (α a)))) :
    ∃ (h : A → ℂ → S) (hd : ∀ a, IsEmbeddedDisc σ univ (h a))
      (hg : Pairwise fun a b => Disjoint (h a '' unitSquare) (h b '' unitSquare))
      (Θ : SpaceWithLegs k (openOrientation σ (holedSurface hd)) (squareCollars hd hg).interior
        ((squareCollars hd hg).value fun a => onePoint ((DrinfeldCenter.forget C).obj (Z a))) ≃ₗ[k]
          MarkedSpace k σ (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ)
            (discColour Y)),
      (∀ a, ∃ R : ℂ ≃ₜ ℂ, IsPlaneAut R ∧
        ∀ z ∈ collarBox, h a z = g a (R z)) ∧
      ∀ a (X : C), AddsCrossLoop k Δ (α a) (Xᘁ : C) (Θ.conj ((squareCollars hd hg).insertAt k
        (fun a => onePoint ((DrinfeldCenter.forget C).obj (Z a))) a
          (centreLoop k (V := onePoint ((DrinfeldCenter.forget C).obj (Z a))) (Y := Z a)
            (ρ_ ((DrinfeldCenter.forget C).obj (Z a))) X))) := by
  classical
  have hC := isUnitCentral_of_isFusion k C
  have hcol : ∀ a, discColour Y (α a) = ((Z a).1ᘁ : C) := fun a => by
    rw [discColour, hZ]
    rfl
  obtain ⟨W, -, hWc, hsq⟩ := exists_loopSquare (k := k) Δ hΦ o
    (P := range fun X : C => (Xᘁ : C))
    (fun X => ⟨_, ⟨(Xᘁ : C), rfl⟩, ⟨PivotalCategoryB.pivotalIso X⟩⟩) hC fun f => by
      obtain ⟨a, rfl⟩ := α.surjective f
      exact ⟨_, (hcol a).symm⟩
  choose h time place q hh hm hR hG hT using fun a => hsq (α a) (g a) (hd₀ a) (hc a)
  have hd : ∀ a, IsEmbeddedDisc σ univ (h a) := fun a => (hh a).disc
  have hg : Pairwise fun a b => Disjoint (h a '' unitSquare) (h b '' unitSquare) := fun a b hab =>
    (hg₀ hab).mono (hm a).image_subset (hm b).image_subset
  have hleg : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, markedArc Δ (α a) (q a * t) = straightLeg (h a) t :=
    fun a t ht => by
      rw [(hh a).leg t ⟨ht.1, by linarith [ht.2]⟩, lineMap_squareCentre_rim]
      exact congrArg (h a) (by congr 1; ring)
  have h8 : (1 / 8 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by norm_num
  obtain ⟨Θ, hΘ⟩ := exists_markedCollarsEquiv (D := fun X : C => (Xᘁ : C)) (fun X => Iso.refl _) k
    hC hd hg h8 (fun a => (DrinfeldCenter.forget C).obj (Z a)) hX
    (W := fun a => onePoint ((DrinfeldCenter.forget C).obj (Z a))) (fun a => rfl) α
    (v := markedArc Δ) (V := discColour Y) fun a => ⟨SameStart.of_time ⟨1, ⟨one_pos, le_rfl⟩,
      fun t => q a * t, mul_zero _, fun x _ y _ hxy =>
        mul_lt_mul_of_pos_left hxy (hh a).leg_place.1, (continuous_const.mul
          continuous_id).continuousOn, fun t ht => ⟨mul_nonneg (hh a).leg_place.1.le ht.1, by
            nlinarith [(hh a).leg_place.1, (hh a).leg_place.2, ht.1, ht.2]⟩, hleg a⟩, hcol a⟩
  refine ⟨h, hd, hg, Θ, hR, fun a X => hT a _ _ fun G hGW => ?_⟩
  have hlegs : ∀ b, IsLegIn (h b) (markedArc Δ (α b)) ((Z b).1ᘁ : C) G.1.toGraphData := fun b =>
    hcol b ▸ (hG b G hGW).1
  have hGs : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∃ K ⊆ outerPart h t, IsCompact K ∧
      G.1.AgreeOutside (strands (straightLegs h fun b => ((Z b).1ᘁ : C))) K := fun t ht =>
    exists_agree_strands_of_isLegIn hd hg (fun b => (hh b).leg_place) hleg G.1 hlegs ht
  obtain ⟨Γ, hΓG, K, hK, hK1, hKs⟩ := exists_unreversed (D := fun X : C => (Xᘁ : C))
    (fun X => Iso.refl _) hd hg (fun a => (DrinfeldCenter.forget C).obj (Z a)) hX
    (W := fun a => onePoint ((DrinfeldCenter.forget C).obj (Z a))) (fun a => rfl) G.1
    (hGs _ (by norm_num)) fun e => (hWc G hGW e).imp fun X hX => hX.symm
  have hr : ringRadius (1 / 8) ∈ Ioc (2 * (1 / 8) : ℝ) 1 := by
    rw [ringRadius_eq (by norm_num)]
    norm_num
  have hr' : ringRadius (1 / 8) ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  obtain ⟨L, hL⟩ := (hG a G hGW).2 (Xᘁ : C) _ hr'
  refine ⟨_, hr', L, hL, ?_⟩
  rw [hZ a] at hL
  have hLs := exists_agree_strands_of_isCrossLoop hd hg h8 (hGs _ h8) (a := a)
    (y := ((Z a)ᘁ : DrinfeldCenter C)) rfl hr hL fun w hw => by
      obtain ⟨p, e, hp, -, hpc, -⟩ := L.2.leg (α a)
      rwa [L.1.vertex_injective (hw.trans ((hh a).centre.trans (hp.trans
        (markedArc_zero Δ (α a))).symm))]
  have hq : q a ∈ Ioo (0 : ℝ) 1 := ⟨(hh a).leg_place.1, by linarith [(hh a).leg_place.2]⟩
  have eG := hΘ _ ⟨G.1, hGs _ h8⟩ G rfl hΓG
  have eL := hΘ _ ⟨L.1, hLs⟩ L rfl (agreeOutside_inserted_crossing hd hg _
    (identityGraph_agreeOutside_crossingGraph (Z a) X) (isRingCross_crossingGraph (hd a) (Z a) X) hq
    (hleg a) (hlegs a) hL ((squareCollars hd hg).insertion_identity_agreeOutside Γ hK hK1 hKs) hΓG)
  refine eL.symm.trans ?_
  rw [LinearEquiv.conj_apply_apply, ← eG, LinearEquiv.symm_apply_apply]
  refine congrArg Θ (((squareCollars hd hg).insertSpace_mk k _ Γ).symm.trans ?_)
  rw [← mk_crossingGraph (Z a) X k, Collars.insertAt, MultilinearMap.toLinearMap_apply]
  refine congrArg (fun f => (squareCollars hd hg).insertSpace k f (SpaceWithLegs.mk k Γ))
    (funext fun b => ?_)
  by_cases hb : b = a
  · subst hb
    simp
  · simp [hb]

include o in
/-- The theorem for objects of the centre that are the duals of `Z a`, when these have equal
underlying objects if their duals do. -/
theorem nonempty_squareCollars_equiv_of_dual [Nonempty S] {Y : F → Option (Center C)}
    (Δ : CellDecomposition σ M base)
    (hΦ : Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f))
    (α : A ≃ {f | (Y f).isSome}) (Z : A → DrinfeldCenter C)
    (hZ : ∀ a, (Y (α a)).get (α a).2 = ((Z a)ᘁ : DrinfeldCenter C))
    (hX : ∀ a b, ((Z a).1ᘁ : C) = ((Z b).1ᘁ : C) → (Z a).1 = (Z b).1)
    {B : A → Karoubi (Mat_ (CircleCat k C))}
    (hB : ∀ a, ∃ (s : B a ⟶ (circleEmbedding k C).obj (CircleCat.obj k (onePoint
        ((DrinfeldCenter.forget C).obj (Z a)))))
      (r : (circleEmbedding k C).obj (CircleCat.obj k (onePoint
        ((DrinfeldCenter.forget C).obj (Z a)))) ⟶ B a),
      s ≫ r = 𝟙 _ ∧ r ≫ s = (circleEmbedding k C).map (centreProjector k (Y := Z a)
        (V := onePoint ((DrinfeldCenter.forget C).obj (Z a))) (ρ_ _)))
    {g : A → ℂ → S} (hd : ∀ a, IsEmbeddedDisc σ univ (g a))
    (hg : Pairwise fun a b => Disjoint (g a '' unitSquare) (g b '' unitSquare))
    (hc : ∀ a, g a squareCentre = Δ.point (M.vert (base.1 (α a)))) :
    Nonempty (BoundarySpace k (squareCollars hd hg) (boxProduct k B) ≃ₗ[k]
      extendedClosedSpace k C M o base Y) := by
  obtain ⟨h, hd', hh, Θ, hR, hΘ⟩ := exists_addsCrossLoop_insertAt (k := k) o Δ hΦ α Z hZ hX hd hg hc
  choose R hR hgh using hR
  choose s r h1 h2 using hB
  obtain ⟨φ, hφ⟩ := exists_isCollarIso hd hg hd' hh hR hgh
  have := nonempty_holedSurface hd hg
  obtain ⟨e⟩ := hφ.nonempty_boundarySpace_equiv k (boxProduct k B)
  obtain ⟨e'⟩ := nonempty_boundarySpace_equiv_extendedClosedSpace Δ hΦ α h1
    (ℓ := fun a X => centreLoop k (Y := Z a) (V := onePoint ((DrinfeldCenter.forget C).obj (Z a)))
      (ρ_ _) (Xᘁ : C))
    (fun a => (h2 a).trans (congrArg _ (centreProjector_eq_dual k _))) Θ fun a X =>
      (hΘ a (Xᘁ : C)).of_iso (o := o) Δ hΦ (isUnitCentral_of_isFusion k C)
        (PivotalCategoryB.pivotalIso X).symm
  exact ⟨e.trans e'⟩

/-- **String nets with boundary values in the centre are those of the extended surface**, Kirillov's
Theorem 7.2. The objects `Y f` of the Drinfeld centre label marked points of a closed surface with a
cell decomposition. Take small squares round the marked points away, which lie in disjoint discs
`g a`. Then the surface so obtained, with the dual of `Y f` as the boundary value at the circle
round the marked point of `f`, has the string nets of the extended surface. Here `E` is an
equivalence as in `exists_centreEquivalence`. -/
theorem nonempty_squareCollars_equiv_extendedClosedSpace [Nonempty S]
    {Y : F → Option (DrinfeldCenter C)} {E : DrinfeldCenter C ≌ Karoubi (Mat_ (CircleCat k C))}
    (hE : ∀ (Y : DrinfeldCenter C) (V : CircleValue C)
      (v : listObj (fun X => X) V.colours ≅ (DrinfeldCenter.forget C).obj Y),
      ∃ (s : E.functor.obj Y ⟶ (circleEmbedding k C).obj (CircleCat.obj k V))
        (r : (circleEmbedding k C).obj (CircleCat.obj k V) ⟶ E.functor.obj Y),
        s ≫ r = 𝟙 _ ∧ r ≫ s = (circleEmbedding k C).map (centreProjector k v))
    (Δ : CellDecomposition σ M base)
    (hΦ : Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f))
    (α : A ≃ {f | (Y f).isSome}) {g : A → ℂ → S} (hd : ∀ a, IsEmbeddedDisc σ univ (g a))
    (hg : Pairwise fun a b => Disjoint (g a '' unitSquare) (g b '' unitSquare))
    (hc : ∀ a, g a squareCentre = Δ.point (M.vert (base.1 (α a)))) :
    Nonempty (BoundarySpace k (squareCollars hd hg) (boxProduct k fun a => E.functor.obj
      (ᘁ((Y (α a)).get (α a).2) : DrinfeldCenter C)) ≃ₗ[k] extendedClosedSpace k C M o base Y) := by
  obtain ⟨z, hz, hz', hX⟩ := _root_.StringNet.exists_center_representative_rightDual C
  let d : DrinfeldCenter C → Center C := fun y => ((z y)ᘁ : DrinfeldCenter C)
  have hY : {f | ((Y f).map d).isSome} = {f | (Y f).isSome} := Set.ext fun f => by
    rw [mem_ofPred_eq, Option.isSome_map]
    rfl
  obtain ⟨e⟩ := nonempty_squareCollars_equiv_of_dual (k := k) o
    (Y := fun f => (Y f).map d) Δ
    (fun f g hfg => Subtype.ext (congrArg (fun x : {f | (Y f).isSome} => (x : F))
      (@hΦ ⟨f, hY ▸ f.2⟩ ⟨g, hY ▸ g.2⟩ hfg)))
    (α.trans (Equiv.setCongr hY.symm)) (fun a => z ((Y (α a)).get (α a).2))
    (fun a => Option.get_map) (fun a b => hX _ _)
    (B := fun a => E.functor.obj (ᘁ((Y (α a)).get (α a).2) : DrinfeldCenter C)) (fun a => by
      obtain ⟨i⟩ := hz ((Y (α a)).get (α a).2)
      obtain ⟨s, t, h1, h2⟩ := hE (z ((Y (α a)).get (α a).2))
        (onePoint ((DrinfeldCenter.forget C).obj (z ((Y (α a)).get (α a).2)))) (ρ_ _)
      refine ⟨(E.functor.mapIso i).hom ≫ s, t ≫ (E.functor.mapIso i).inv, ?_, ?_⟩
      · rw [Category.assoc, reassoc_of% h1, Iso.hom_inv_id]
      · rw [Category.assoc, Iso.inv_hom_id_assoc, h2]) hd hg hc
  obtain ⟨e'⟩ := _root_.StringNet.nonempty_linearEquiv_extendedClosedSpace_map k M o base Y
    (r := d) hz'
  exact ⟨e.trans e'.symm⟩

/-- **There are disjoint discs round the marked points**, and the surface without small squares in
them has the string nets of the extended surface. -/
theorem exists_boundarySpace_equiv_extendedClosedSpace [Nonempty S]
    {Y : F → Option (DrinfeldCenter C)} {E : DrinfeldCenter C ≌ Karoubi (Mat_ (CircleCat k C))}
    (hE : ∀ (Y : DrinfeldCenter C) (V : CircleValue C)
      (v : listObj (fun X => X) V.colours ≅ (DrinfeldCenter.forget C).obj Y),
      ∃ (s : E.functor.obj Y ⟶ (circleEmbedding k C).obj (CircleCat.obj k V))
        (r : (circleEmbedding k C).obj (CircleCat.obj k V) ⟶ E.functor.obj Y),
        s ≫ r = 𝟙 _ ∧ r ≫ s = (circleEmbedding k C).map (centreProjector k v))
    (Δ : CellDecomposition σ M base)
    (hΦ : Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f))
    (α : A ≃ {f | (Y f).isSome}) :
    ∃ (h : A → ℂ → S) (hd : ∀ a, IsEmbeddedDisc σ univ (h a))
      (hg : Pairwise fun a b => Disjoint (h a '' unitSquare) (h b '' unitSquare)),
      (∀ a, h a squareCentre = Δ.point (M.vert (base.1 (α a)))) ∧
      Nonempty (BoundarySpace k (squareCollars hd hg) (boxProduct k fun a => E.functor.obj
        (ᘁ((Y (α a)).get (α a).2) : DrinfeldCenter C)) ≃ₗ[k]
        extendedClosedSpace k C M o base Y) := by
  obtain ⟨h, hd, hg, hc, -⟩ := exists_straightDiscs Δ hΦ
  have hc a := (hc (α a)).trans (markedArc_zero Δ (α a))
  exact ⟨fun a => h (α a), fun a => hd (α a), fun a b hab => hg (α.injective.ne hab), hc,
    nonempty_squareCollars_equiv_extendedClosedSpace o hE Δ hΦ α _ _ hc⟩

end Published5.StringNet
