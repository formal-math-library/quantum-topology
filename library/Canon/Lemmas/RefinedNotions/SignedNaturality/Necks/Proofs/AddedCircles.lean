/-
Circles on a torus that takes the place of a disc, and maps to the circle.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassTwist
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.LastCircles
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ClassLifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BentSystems

/-!
# Circles on the torus and maps to the circle

A torus takes the place of a disc of a surface, and families of circles off the disc get one more
circle each on the torus.  Every class of degree one of the surface has a map to the circle that is
one on the disc, and this map extends by one to the torus.  So discs of the new surface over discs
of the old one have the same windings.

## Main results

* `RefinedNotions.SignedNaturality.mul_eq_mul_of_isMapOver`: the signs by which the characters of two
  maps to the circle differ, for circles over each other.
* `RefinedNotions.SignedNaturality.hasLastPoint_marked`: the crossing of the coordinate circles.
* `RefinedNotions.SignedNaturality.isMapOver_addCircle`,
  `RefinedNotions.SignedNaturality.exists_isMapOver_addCircle`: maps to the circle over each other.
-/

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality FurtherProofs.NeckTriangles
open Bruschlinsky RefinedNotions.SignedNecks
open FloerTheory.AbsoluteGrading (mem_newMap_source)
open FloerAnalysis.Degeneration (Gen Cls)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

open EdgeSigns

section Over

variable {S S' : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [T2Space S'] [ChartedSpace ℂ S'] {d d' : ℕ} {a b : Fin d → Circle → S}
  {a' b' : Fin d' → Circle → S'} {i : S → S'} {j : Fin d → Fin d'} {W V : C(S, Circle)}
  {W' V' : C(S', Circle)} {A : Set (Fin d → Circle → S)} {A' : Set (Fin d' → Circle → S')}
  {δ : Gen a b → ℤˣ} {δ' : Gen a' b' → ℤˣ}

/-- **Circles over each other**: two maps to the circle with equal windings modulo two, and two maps
over them.  The signs by which the characters differ are equal, up to one sign for joined points. -/
theorem mul_eq_mul_of_isMapOver (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (ha' : IsCurveFamily a') (hb' : IsCurveFamily b') (hj : Function.Injective j)
    (hia : ∀ k θ, a' (j k) θ = i (a k θ)) (hib : ∀ k θ, b' (j k) θ = i (b k θ))
    (h : ∀ κ : H1 S, ∃ W W', cls W = κ ∧ IsMapOver j a a' W W' ∧ IsMapOver j b b' W W')
    (hW : IsMapOver j a a' W W' ∧ IsMapOver j b b' W W')
    (hV : IsMapOver j a a' V V' ∧ IsMapOver j b b' V V')
    (hWV : ∀ l ∈ windingSpan (range (range ∘ a)) ⊓ windingSpan (range (range ∘ b)),
      l (cls V) ≡ l (cls W) [ZMOD 2]) (haA : a ∈ A) (hbA : b ∉ A) (haA' : a' ∈ A') (hbA' : b' ∉ A')
    (hδ : ∀ {x y : Gen a b} (φ : Cls a b x y),
      (classTwist V A).disc φ = δ x * δ y * (classTwist W A).disc φ)
    (hδ' : ∀ {x y : Gen a' b'} (φ : Cls a' b' x y),
      (classTwist V' A').disc φ = δ' x * δ' y * (classTwist W' A').disc φ)
    {x y : Gen a b} {x' y' : Gen a' b'}
    (hx : ∀ p ∈ SymmetricProductSpace.points x.1, i p ∈ SymmetricProductSpace.points x'.1)
    (hy : ∀ p ∈ SymmetricProductSpace.points y.1, i p ∈ SymmetricProductSpace.points y'.1)
    (φ : Cls a b x y) (φ' : Cls a' b' x' y') : δ' x' * δ x = δ' y' * δ y := by
  obtain ⟨l, hl, e⟩ := exists_winding_disc_over ha hb ha' hb' hj hia hib h hx hy φ φ'
  have h₁ := e W W' hW.1 hW.2 A A' haA hbA haA' hbA'
  have h₂ := e V V' hV.1 hV.2 A A' haA hbA haA' hbA'
  rw [hδ, hδ', h₁, negOnePow_eq_of_modEq (hWV l hl)] at h₂
  have alg : ∀ p q r s t u : ℤˣ, p * q * (t * u) = t * (r * s * u) → p * r = q * s := by decide
  exact alg _ _ _ _ _ _ h₂

end Over

section Maps

variable {E : PointedDiagram} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}

/-- **Every class** has a map that is one on the disc. -/
theorem exists_cls_eq_of_disc (hc : IsShrunkCoordinate c N.coord (1 / 2)) (κ : H1 E.Surface) :
    ∃ v : C(E.Surface, Circle), cls v = κ ∧ ∀ x ∈ (c.coord 0).source, v x = 1 := by
  obtain ⟨u, rfl⟩ := cls_surjective κ
  have := E.isOfType.compactSpace
  have hb : closedBall (0 : ℂ) 2 ⊆ (N.coord.coord 0).target :=
    N.target ▸ closedBall_subset_ball (by norm_num)
  let e : closedBall (0 : ℂ) 2 → E.Surface := fun z => (N.coord.coord 0).symm z
  have hec : Continuous e := ((N.coord.coord 0).continuousOn_symm.mono hb).domRestrict
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 2)
  have he : Topology.IsClosedEmbedding e := hec.isClosedEmbedding fun z w h =>
    Subtype.ext ((N.coord.coord 0).symm.injOn (hb z.2) (hb w.2) h)
  have := (convex_closedBall (0 : ℂ) 2).contractibleSpace ⟨0, by simp⟩
  obtain ⟨f, hf⟩ := isNull_of_contractibleSpace (u.comp ⟨e, hec⟩)
  obtain ⟨v, hv, hv1⟩ := exists_eventually_eq_one he u (f := f) hf
  refine ⟨v, hv, fun x hx => ?_⟩
  obtain ⟨h₁, h₂⟩ := (hc.mem_source x).1 hx
  have h := (hv1 ⟨N.coord.coord 0 x, mem_closedBall_zero_iff.2 (by linarith)⟩).self_of_nhds
  rwa [show e _ = x from (N.coord.coord 0).left_inv h₁] at h

end Maps

section Points

variable {E : PointedDiagram} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {a b : CircleFamily E}

/-- The last circle. -/
theorem addCircle_last (a : CircleFamily E) (δ : Circle → AngleTorus) :
    N.addCircle hc a δ (Fin.last E.d) = newMap c ∘ δ :=
  Fin.snoc_last (α := fun _ => Circle → ModelSurface c) _ _

/-- The other circles. -/
theorem addCircle_castSucc (a : CircleFamily E) (δ : Circle → AngleTorus) (i : Fin E.d) :
    N.addCircle hc a δ i.castSucc = oldMap c ∘ a i :=
  Fin.snoc_castSucc (α := fun _ => Circle → ModelSurface c) _ _ i

/-- **The crossing of the coordinate circles** is the last point of all common points. -/
theorem hasLastPoint_marked (ha : N.Misses a)
    {ha' : IsDiagramFamily (N.model hc) (N.addCircle hc a torusLower)}
    {hb' : IsDiagramFamily (N.model hc) (N.addCircle hc b torusUpper)}
    {hx' : Crosses (N.addCircle hc a torusLower) (N.addCircle hc b torusUpper)}
    (Y : MarkedSurface (N.model hc).Surface) :
    HasLastPoint (d := E.d) (markedDiagram (withCircles ha' hb' hx') Y).lower
      (markedDiagram (withCircles ha' hb' hx') Y).upper (Y.map (newMap c (AngleTorus.mk 1 1))) := by
  intro x hx
  have hu (t) : (markedDiagram (withCircles ha' hb' hx') Y).upper (Fin.last E.d) t =
      Y.map (newMap c (torusUpper t)) :=
    congrArg Y.map (congrFun (addCircle_last (hc := hc) b torusUpper) t)
  have key (i : Fin (E.d + 1)) (s t) (h : N.addCircle hc a torusLower i s =
      newMap c (torusUpper t)) : i = Fin.last E.d ∧ t = 1 := by
    have hn := mem_newMap_source hc.target
      (mk_notMem_torusCoord_source t).2
    revert h
    refine Fin.lastCases (fun h => ?_) (fun i h => ?_) i
    · rw [addCircle_last] at h
      exact ⟨rfl, (congrArg Prod.snd ((newMap c).injOn (mem_newMap_source
        hc.target (mk_notMem_torusCoord_source s).1) hn h)).symm⟩
    · rw [addCircle_castSucc] at h
      exact (newMap_notMem_oldMap_target c hn (mk_notMem_torusCoord_source t).2 (h ▸
        (oldMap c).map_source (hc.mem_oldMap_source fun h => ha i s h.1))).elim
  have e := crossingPerm_spec (markedDiagram (withCircles ha' hb' hx') Y).isCurveFamily_lower
    (markedDiagram (withCircles ha' hb' hx') Y).isCurveFamily_upper hx (Fin.last E.d)
  obtain ⟨h₁, h₂⟩ := key _ _ _ (Y.map.injective (e.symm.trans (hu _)))
  rw [h₁, hu, h₂] at e
  exact ⟨e.symm, (hu _).trans (congrArg (fun t => Y.map (newMap c (torusUpper t))) h₂)⟩

variable {Z : MarkedSurface E.Surface} {Y : MarkedSurface (N.model hc).Surface}

/-- Points of a tuple over the marked surfaces. -/
theorem mem_points_gluePoint {x : SymmetricProductSpace E.Surface E.d}
    {y : SymmetricProductSpace (N.model hc).Surface (N.model hc).d} {q : ModelSurface c}
    (hy : y = gluePoint (oldMap c) (x, q)) (p)
    (hp : p ∈ SymmetricProductSpace.points (SymmetricProductSpace.map Z.map x)) :
    Y.map (oldMap c (Z.map.symm p)) ∈
      SymmetricProductSpace.points (SymmetricProductSpace.map Y.map y) := by
  subst hy
  rw [SymmetricProductSpace.points_map] at hp
  obtain ⟨p, hpx, rfl⟩ := Multiset.mem_map.1 hp
  rw [Z.map.symm_apply_apply]
  exact Multiset.mem_of_le (SymmetricProductSpace.points_map Y.map _).ge
    (Multiset.mem_map_of_mem _ (Multiset.mem_of_le (points_gluePoint _).ge
      (Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hpx))))

/-- The coordinate circles are off the disc of the torus. -/
theorem notMem_source_of_mem_range {y : AngleTorus} (hy : y ∈ range torusLower ∪ range torusUpper) :
    y ∉ (torusCoordinates.coord 0).source := by
  rcases hy with ⟨t, rfl⟩ | ⟨t, rfl⟩
  exacts [(mk_notMem_torusCoord_source t).1, (mk_notMem_torusCoord_source t).2]

/-- Maps to the circle over each other, on marked surfaces. -/
theorem isMapOver_addCircle (ha : N.Misses a) (hb : N.Misses b) {V : C(Z.Carrier, Circle)}
    {V' : C(Y.Carrier, Circle)}
    (hV : ∀ x ∉ (N.coord.coord 0).source, V' (Y.map (oldMap c x)) = V (Z.map x))
    (hV' : ∀ y ∈ range torusLower ∪ range torusUpper, V' (Y.map (newMap c y)) = 1) :
    IsMapOver (Fin.castSucc : Fin E.d → Fin (E.d + 1)) (fun k => Z.map ∘ a k)
        (fun k => Y.map ∘ N.addCircle hc a torusLower k) V V' ∧
      IsMapOver (Fin.castSucc : Fin E.d → Fin (E.d + 1)) (fun k => Z.map ∘ b k)
        (fun k => Y.map ∘ N.addCircle hc b torusUpper k) V V' := by
  have key {a : CircleFamily E} (ha : N.Misses a) {δ : Circle → AngleTorus}
      (hδ : ∀ t, δ t ∈ range torusLower ∪ range torusUpper) :
      IsMapOver (Fin.castSucc : Fin E.d → Fin (E.d + 1)) (fun k => Z.map ∘ a k)
        (fun k => Y.map ∘ N.addCircle hc a δ k) V V' := by
    refine ⟨fun k t => ?_, fun k hk t => ?_⟩
    · exact (congrArg (fun p => V' (Y.map p)) (congrFun (addCircle_castSucc a δ k) t)).trans
        (hV _ (ha k t))
    · obtain rfl : k = Fin.last E.d := by
        by_contra h
        exact hk ⟨k.castPred h, k.castSucc_castPred h⟩
      exact (congrArg (fun p => V' (Y.map p)) (congrFun (addCircle_last a δ) t)).trans
        (hV' _ (hδ t))
  exact ⟨key ha fun t => .inl ⟨t, rfl⟩, key hb fun t => .inr ⟨t, rfl⟩⟩

/-- **Every class** of a marked surface has a map with a map over it. -/
theorem exists_isMapOver_addCircle (Z : MarkedSurface E.Surface)
    (Y : MarkedSurface (N.model hc).Surface) (ha : N.Misses a) (hb : N.Misses b)
    (κ : H1 Z.Carrier) : ∃ (V : C(Z.Carrier, Circle)) (V' : C(Y.Carrier, Circle)), cls V = κ ∧
      IsMapOver (Fin.castSucc : Fin E.d → Fin (E.d + 1)) (fun k => Z.map ∘ a k)
        (fun k => Y.map ∘ N.addCircle hc a torusLower k) V V' ∧
      IsMapOver (Fin.castSucc : Fin E.d → Fin (E.d + 1)) (fun k => Z.map ∘ b k)
        (fun k => Y.map ∘ N.addCircle hc b torusUpper k) V V' := by
  obtain ⟨w, rfl⟩ := cls_surjective κ
  obtain ⟨v, hv, hv₁⟩ := exists_cls_eq_of_disc hc (cls (w.comp
    (Z.map.toHomeomorph : C(E.Surface, Z.Carrier))))
  obtain ⟨v', hv', hv₁'⟩ := exists_model_circleMap hv₁
  refine ⟨v.comp (Z.map.symm.toHomeomorph : C(Z.Carrier, E.Surface)),
    ContinuousMap.comp (β := (N.model hc).Surface) v'
      (Y.map.symm.toHomeomorph : C(Y.Carrier, (N.model hc).Surface)), ?_,
    isMapOver_addCircle ha hb (fun x hx => ?_) fun y hy => ?_⟩
  · rw [← pullback_cls, hv, pullback_cls]
    exact congrArg cls (ContinuousMap.ext fun p => congrArg w (Z.map.apply_symm_apply p))
  · exact (congrArg v' (Y.map.symm_apply_apply _)).trans ((hv' x (hc.mem_oldMap_source
      fun h => hx h.1)).trans (congrArg v (Z.map.symm_apply_apply x)).symm)
  · exact (congrArg v' (Y.map.symm_apply_apply _)).trans (hv₁' y
      (mem_newMap_source hc.target (notMem_source_of_mem_range hy)))

end Points

end RefinedNotions.SignedNaturality
