/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.RestrictedIso
import Canon.Lemmas.Supplements.GraphHQFT.Union.Tracks
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Disjoint unions of coloured graphs are unique

## Main definitions

* `Supplements.GraphHQFT.IsUnion`: a coloured graph is the disjoint union of some parts.

## Main results

* `Supplements.GraphHQFT.IsUnion.exists_iso`: two disjoint unions of the same coloured graphs are
  isomorphic.
* `Supplements.GraphHQFT.sameMorphism_of_isUnion`: two disjoint unions of the same coloured
  cobordisms represent the same morphism, if their ends are the unions of the same surfaces.
-/

open Set Function Topology HQFT RibbonGraphB CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT
open FieldTheoryResults.SurgeryHQFT (box)

/-- Every point is in exactly one piece. -/
theorem bijective_pieces {ι W : Type*} {V : ι → Type*} {u : ∀ i, V i → W}
    (hu : ∀ i, Injective (u i)) (hd : Pairwise fun i i' => Disjoint (range (u i)) (range (u i')))
    (hc : ⋃ i, range (u i) = univ) : Bijective fun y : Σ i, V i => u y.1 y.2 := by
  refine ⟨fun ⟨i, v⟩ ⟨i', v'⟩ h => ?_, fun w => ?_⟩
  · obtain rfl : i = i' := by
      by_contra hi
      exact (hd hi).ne_of_mem (mem_range_self _) (mem_range_self _) h
    exact congrArg _ (hu i h)
  · obtain ⟨i, v, rfl⟩ := mem_iUnion.1 (hc.ge (mem_univ w))
    exact ⟨⟨i, v⟩, rfl⟩

/-- Homotopies of the restrictions to open pieces give a homotopy. -/
theorem homotopicRel_of_openPieces {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)] {f g : C(Y, X)} {S : Set Y}
    (j : ∀ i, C(Z i, Y)) (hj : ∀ i, IsOpenEmbedding (j i))
    (hb : Bijective fun y : Σ i, Z i => j y.1 y.2) {T : ∀ i, Set (Z i)}
    (hT : ∀ i, j i ⁻¹' S ⊆ T i) (H : ∀ i, (f.comp (j i)).HomotopicRel (g.comp (j i)) (T i)) :
    f.HomotopicRel g S := by
  let F i := (H i).some
  let e := (Equiv.ofBijective _ hb).symm
  have he : ∀ i z, e (j i z) = ⟨i, z⟩ := fun i z => (Equiv.ofBijective _ hb).symm_apply_apply ⟨i, z⟩
  let K : I × Y → X := fun p => F (e p.2).1 (p.1, (e p.2).2)
  have hK : ∀ i t z, K (t, j i z) = F i (t, z) := fun i t z =>
    congrArg (fun y : Σ i, Z i => F y.1 (t, y.2)) (he i z)
  have hs : ∀ y, ∃ i z, j i z = y := fun y => ⟨_, _, (Equiv.ofBijective _ hb).apply_symm_apply y⟩
  refine ⟨⟨⟨⟨K, continuous_iff_continuousAt.2 ?_⟩, fun y => ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩
  · rintro ⟨t, y⟩
    obtain ⟨i, z, rfl⟩ := hs y
    exact ((IsOpenEmbedding.id.prodMap (hj i)).continuousAt_iff (x := (t, z))).1
      ((funext fun p => hK i p.1 p.2 : K ∘ Prod.map id (j i) = F i) ▸ (F i).continuous.continuousAt)
  · obtain ⟨i, z, rfl⟩ := hs y
    exact (hK i 0 z).trans ((F i).map_zero_left z)
  · obtain ⟨i, z, rfl⟩ := hs y
    exact (hK i 1 z).trans ((F i).map_one_left z)
  · obtain ⟨i, z, rfl⟩ := hs y
    exact (hK i t z).trans ((F i).prop t z (hT i hy))

section Diffeomorph

variable {ι : Type*} {V : ι → HQFT.Cobordism.{0} 2} {W W' : HQFT.Cobordism.{0} 2}
  {u : ∀ i, (V i).W → W.W} {u' : ∀ i, (V i).W → W'.W} (hu : ∀ i, IsInclusion (u i))
  (hu' : ∀ i, IsInclusion (u' i)) (hb : Bijective fun y : Σ i, (V i).W => u y.1 y.2)
  (hb' : Bijective fun y : Σ i, (V i).W => u' y.1 y.2)

include hu hu' hb hb'

/-- Two manifolds with the same components are diffeomorphic. -/
theorem exists_diffeomorph_pieces : ∃ f : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.W,
    (∀ i v, f (u i v) = u' i v) ∧ W.orientation.IsPreserving W'.orientation f := by
  let e := (Equiv.ofBijective _ hb).symm.trans (Equiv.ofBijective _ hb')
  have he : ∀ i v, e (u i v) = u' i v := fun i v =>
    congrArg (Equiv.ofBijective _ hb') ((Equiv.ofBijective _ hb).symm_apply_apply ⟨i, v⟩)
  have hs : ∀ w, ∃ i v, u i v = w := fun w => ⟨_, _, (Equiv.ofBijective _ hb).apply_symm_apply w⟩
  have hd : IsLocalDiffeomorph (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e := fun w => by
    obtain ⟨i, v, rfl⟩ := hs w
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq ((hu i).isLocalDiffeomorph v)
      ((hu' i).isLocalDiffeomorph v) (.of_forall (he i))
  refine ⟨hd.diffeomorphOfBijective e.bijective, he, ?_⟩
  rw [ManifoldOrientation.isPreserving_iff_preservesAt]
  intro w
  obtain ⟨i, v, rfl⟩ := hs w
  exact Manifold.Orientation.PreservesAt.of_comp_right
    ((ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 (hu i).isPreserving v)
    (((ManifoldOrientation.isPreserving_iff_preservesAt _ _).1
      (hu' i).isPreserving v).congr_of_eventuallyEq (.of_forall fun v => (he i v).symm))
    (hd.mdifferentiable (by simp) _)
    ((hu i).isLocalDiffeomorph.mdifferentiable (by simp) v)

end Diffeomorph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {ι : Type*} {P : ι → ColouredXGraph S φ}

/-- The coloured graph `Q` is the disjoint union of its parts `P i`: these are on components that
cover its manifold, and it has no other strata and base points. -/
structure IsUnion {Q : ColouredXGraph S φ} {h : Q.mapClass.Rep} {u : ∀ i, (P i).space.W → Q.space.W}
    (F : ∀ i, (P i).Part Q h (u i)) : Prop where
  isInclusion : ∀ i, IsInclusion (u i)
  bijective : Bijective fun y : Σ i, (P i).space.W => u y.1 y.2
  bijective_arc : Bijective fun y : Σ i, Fin (P i).graph.arcs => (F y.1).arc y.2
  bijective_coupon : Bijective fun y : Σ i, Fin (P i).graph.coupons => (F y.1).coupon y.2
  points_eq : Q.points = ⋃ i, u i '' (P i).points

namespace IsUnion

variable {Q : ColouredXGraph S φ} {h : Q.mapClass.Rep} {u : ∀ i, (P i).space.W → Q.space.W}
  {F : ∀ i, (P i).Part Q h (u i)} (K : IsUnion F)

include K

/-- A stratum of the union is one of a part. -/
theorem exists_stratum (e : Q.graph.Stratum) : ∃ i, ∃ d : (P i).graph.Stratum,
    (embeddingOfPart (F i) (K.isInclusion i)).toGraphEmbedding.stratum d = e := by
  rcases e with r | c
  · obtain ⟨⟨i, r⟩, rfl⟩ := K.bijective_arc.2 r
    exact ⟨i, .inl r, rfl⟩
  · obtain ⟨⟨i, c⟩, rfl⟩ := K.bijective_coupon.2 c
    exact ⟨i, .inr c, rfl⟩

theorem mem_support_iff {i : ι} {w : (P i).space.W} :
    u i w ∈ Q.graph.support ↔ w ∈ (P i).graph.support := by
  refine ⟨fun hw => ?_,
    (embeddingOfPart (F i) (K.isInclusion i)).toGraphEmbedding.mem_support⟩
  obtain ⟨e, p, hp, he⟩ := Q.graph.mem_support_iff.1 hw
  obtain ⟨i', d, hd⟩ := K.exists_stratum e
  have hp' := (embeddingOfPart (F i') (K.isInclusion i')).toGraphEmbedding.face_eq hd ▸ hp
  have h' := (embeddingOfPart (F i') (K.isInclusion i')).toGraphEmbedding.apply_rise hd hp'
    (z := 0) (by norm_num)
  cases K.bijective.1 (a₁ := ⟨i', _⟩) (a₂ := ⟨i, w⟩) (h'.trans he)
  exact (P _).graph.mem_support_iff.2 ⟨d, p, hp', rfl⟩

theorem mem_points_iff {i : ι} {w : (P i).space.W} : u i w ∈ Q.points ↔ w ∈ (P i).points := by
  rw [K.points_eq]
  refine ⟨fun hw => ?_, fun hw => mem_iUnion.2 ⟨i, w, hw, rfl⟩⟩
  obtain ⟨i', w', hw', he⟩ := mem_iUnion.1 hw
  cases K.bijective.1 (a₁ := ⟨i', w'⟩) (a₂ := ⟨i, w⟩) he
  exact hw'

/-- The complement of the graph of a part in that of the union. -/
def offGraph (i : ι) : C(↥(P i).graph.supportᶜ, ↥Q.graph.supportᶜ) :=
  ⟨fun w => ⟨u i w, fun hw => w.2 (K.mem_support_iff.1 hw)⟩,
    ((K.isInclusion i).isOpenEmbedding.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem isOpenEmbedding_offGraph (i : ι) : IsOpenEmbedding (K.offGraph i) :=
  .of_comp _ Q.graph.isClosed_support.isOpen_compl.isOpenEmbedding_subtypeVal
    ((K.isInclusion i).isOpenEmbedding.comp
      (P i).graph.isClosed_support.isOpen_compl.isOpenEmbedding_subtypeVal)

theorem bijective_offGraph :
    Bijective fun y : Σ i, ↥(P i).graph.supportᶜ => K.offGraph y.1 y.2 := by
  refine ⟨fun ⟨i, w⟩ ⟨i', w'⟩ h => ?_, fun ⟨w, hw⟩ => ?_⟩
  · have he := K.bijective.1 (a₁ := ⟨i, w⟩) (a₂ := ⟨i', w'⟩) (congrArg Subtype.val h)
    obtain rfl : i = i' := congrArg Sigma.fst he
    exact congrArg _ (Subtype.ext (eq_of_heq (Sigma.mk.inj he).2))
  · obtain ⟨⟨i, w⟩, rfl⟩ := K.bijective.2 w
    exact ⟨⟨i, w, fun h => hw (K.mem_support_iff.2 h)⟩, rfl⟩

/-- Maps that restrict to maps in the classes of the parts are in the class of the union. -/
theorem mk_eq_mapClass {g : BasedMap X x ↥Q.graph.supportᶜ
      (Subtype.val ⁻¹' (boundaryPoints Q.space ∪ Q.points))} {g' : ∀ i, (P i).mapClass.Rep}
    (hg : ∀ i w, g.1 (K.offGraph i w) = (g' i).1.1 w) :
    BasedMap.HomotopyClass.mk g = Q.mapClass := by
  refine Eq.trans (Quotient.sound (homotopicRel_of_openPieces K.offGraph K.isOpenEmbedding_offGraph
    K.bijective_offGraph (fun i w hw => hw.imp ((K.isInclusion i).mem_boundaryPoints _).1
      K.mem_points_iff.1) fun i => ?_)) h.2
  have h₁ : (g' i).1.1.HomotopicRel (F i).map.1.1 _ :=
    Quotient.exact ((g' i).2.trans (F i).map.2.symm)
  rwa [← show g.1.comp (K.offGraph i) = (g' i).1.1 from ContinuousMap.ext (hg i),
    ← show h.1.1.comp (K.offGraph i) = (F i).map.1.1 from
      ContinuousMap.ext fun w => (F i).isPart.2.2.2 w _ rfl] at h₁

variable {Q' : ColouredXGraph S φ} {h' : Q'.mapClass.Rep} {u' : ∀ i, (P i).space.W → Q'.space.W}
  {F' : ∀ i, (P i).Part Q' h' (u' i)} (K' : IsUnion F')

include K'

/-- **The graphs of two unions of the same parts are isomorphic.** -/
theorem exists_graphIso : ∃ f : Q.toXGraph.Iso Q'.toXGraph,
    (∀ i w, f.toDiffeomorph (u i w) = u' i w) ∧ (∀ i r, f.arc ((F i).arc r) = (F' i).arc r) ∧
      ∀ i c, f.coupon ((F i).coupon c) = (F' i).coupon c := by
  obtain ⟨f, hf, ho⟩ :=
    exists_diffeomorph_pieces K.isInclusion K'.isInclusion K.bijective K'.bijective
  let a := (Equiv.ofBijective _ K.bijective_arc).symm.trans (Equiv.ofBijective _ K'.bijective_arc)
  let b := (Equiv.ofBijective _ K.bijective_coupon).symm.trans
    (Equiv.ofBijective _ K'.bijective_coupon)
  have ha : ∀ i r, a ((F i).arc r) = (F' i).arc r := fun i r =>
    congrArg (Equiv.ofBijective _ K'.bijective_arc)
      ((Equiv.ofBijective _ K.bijective_arc).symm_apply_apply ⟨i, r⟩)
  have hb : ∀ i c, b ((F i).coupon c) = (F' i).coupon c := fun i c =>
    congrArg (Equiv.ofBijective _ K'.bijective_coupon)
      ((Equiv.ofBijective _ K.bijective_coupon).symm_apply_apply ⟨i, c⟩)
  let E i := (embeddingOfPart (F i) (K.isInclusion i)).toGraphEmbedding
  let E' i := (embeddingOfPart (F' i) (K'.isInclusion i)).toGraphEmbedding
  have hs : ∀ e : Q.graph.Stratum, ∃ i, ∃ d : (P i).graph.Stratum,
      (E i).stratum d = e ∧ (E' i).stratum d = e.map a b := fun e => by
    obtain ⟨i, d, rfl⟩ := K.exists_stratum e
    refine ⟨i, d, rfl, ?_⟩
    cases d
    exacts [congrArg Sum.inl (ha i _).symm, congrArg Sum.inr (hb i _).symm]
  have hr : ∀ e, ∀ p ∈ Q.graph.face e, ∀ z ∈ Icc (-1 : ℝ) 1,
      f (Q.graph.rise e p z) = Q'.graph.rise (e.map a b) p z := fun e p hp z hz => by
    obtain ⟨i, d, hd, hd'⟩ := hs e
    have hp' := (E i).face_eq hd ▸ hp
    exact (congrArg f ((E i).apply_rise hd hp' hz)).symm.trans
      ((hf i _).trans ((E' i).apply_rise hd' hp' hz))
  have hi : ∀ {A : Set Q.space.W} {A' : Set Q'.space.W}, (∀ i w, u i w ∈ A ↔ u' i w ∈ A') →
      f '' A = A' := fun {A A'} h => by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨⟨i, v⟩, rfl⟩ := K.bijective.2 w
      exact mem_of_eq_of_mem (hf i v) ((h i v).1 hw)
    · obtain ⟨⟨i, v⟩, rfl⟩ := K'.bijective.2 w
      exact ⟨u i v, (h i v).2 hw, hf i v⟩
  let t : C(↥Q.graph.supportᶜ, ↥Q'.graph.supportᶜ) := ⟨fun w => ⟨f w, fun hw => w.2 (by
      obtain ⟨⟨i, v⟩, hv⟩ := K.bijective.2 (w : Q.space.W)
      rw [← hv] at hw ⊢
      exact K.mem_support_iff.2 (K'.mem_support_iff.1 (mem_of_eq_of_mem (hf i v).symm hw)))⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hx := hi fun i w => ((K.isInclusion i).mem_boundaryPoints w).trans
    ((K'.isInclusion i).mem_boundaryPoints w).symm
  have hy := hi fun i w => K.mem_points_iff.trans (K'.mem_points_iff (w := w)).symm
  let g : BasedMap X x ↥Q.graph.supportᶜ
      (Subtype.val ⁻¹' (boundaryPoints Q.space ∪ Q.points)) :=
    ⟨h'.1.1.comp t, fun w hw => h'.1.2 (t w) (hw.imp
      (fun hw => hx.subset (mem_image_of_mem f hw)) fun hw => hy.subset (mem_image_of_mem f hw))⟩
  have hg : BasedMap.HomotopyClass.mk g = Q.mapClass := K.mk_eq_mapClass
    (g' := fun i => (F' i).map) fun i w => (F' i).isPart.2.2.2 w _ (hf i w)
  have hface : ∀ e : Q.graph.Stratum, Q'.graph.face (e.map a b) = Q.graph.face e := fun e => by
    cases e <;> rfl
  refine ⟨⟨f, ho, hx, hy, a, b, fun c top => ?_, fun e => ?_, fun e p hp q hq he => ?_,
    ⟨⟨g, hg⟩, h', fun w w' hw => congrArg h'.1.1 (Subtype.ext hw)⟩⟩, hf, ha, hb⟩
  · obtain ⟨⟨i, d⟩, rfl⟩ := K.bijective_coupon.2 c
    have hab : Prod.map a id ∘ Prod.map (F i).arc id = (Prod.map (F' i).arc id : _ × Bool → _) :=
      funext fun r => Prod.ext (ha i r.1) rfl
    rw [hb, (F' i).isPart.legs_eq, (F i).isPart.legs_eq, List.map_map, hab]
  · rw [image_image, hface]
    exact image_congr fun p hp => hr e p hp 0 (by norm_num)
  · have hq' := Q.graph.face_subset e (hface e ▸ hq) (z := 0) (by norm_num)
    have hpq := Q'.graph.injOn_thick (e.map a b) (Q.graph.face_subset e hp (by norm_num)) hq'
      ((hr e p hp 0 (by norm_num)).symm.trans he)
    obtain rfl : p = q := Prod.ext (congrArg (fun y : ℝ × ℝ × ℝ => y.1) hpq)
      (congrArg (fun y : ℝ × ℝ × ℝ => y.2.1) hpq)
    exact ⟨fun _ => Iff.rfl, velocity_congr (hr e p hp) ▸ .refl _⟩

end IsUnion

/-- An isomorphism of two graphs that have a part on the same components keeps its elements. -/
theorem keepsElements_of_isInclusion {P Q Q' : ColouredXGraph S φ} {h : Q.mapClass.Rep}
    {h' : Q'.mapClass.Rep} {j : P.space.W → Q.space.W} {j' : P.space.W → Q'.space.W}
    (F : P.Part Q h j) (F' : P.Part Q' h' j') (hj : IsInclusion j)
    (hp : ∀ w, j w ∈ Q.points → w ∈ P.points) {f : Q.toXGraph.Iso Q'.toXGraph}
    (hf : ∀ w, f.toDiffeomorph (j w) = j' w) : KeepsElements φ f F.map h F'.map h'
      (Sum.map F.arc F.coupon) (Sum.map F'.arc F'.coupon) := by
  intro p q q' s δ γ γ' hγ a ha
  have hs : f.KeepsMiddle (s.map F.arc F.coupon) := fun z hz => by
    have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hz.1], hz.2⟩
    rw [f.map_eq_of_mapsTrack hγ, F.isPart.rise_mid s hz', hf, ← F'.isPart.rise_mid s hz']
  obtain ⟨c, c', rfl, rfl, hc⟩ := hs.exists_eq_mk (f.map_eq_of_mapsTrack hγ).symm hγ
  have hcopy : (Q.graph.copy (s.map F.arc F.coupon) : Q.space.W) = j (P.graph.copy s : P.space.W) :=
    F.isPart.rise_mid s (z := 1) (by norm_num)
  obtain ⟨ε, hε⟩ := exists_lift hj.isOpenEmbedding.isEmbedding hj.isClopen_range
    ⟨fun u => (c u : Q.space.W), by fun_prop⟩ (t := 1)
      ⟨_, hcopy.symm.trans (congrArg Subtype.val c.target.symm)⟩
  have hn : ∀ u, ε u ∈ P.graph.supportᶜ := fun u hu =>
    (c u).2 (mem_of_eq_of_mem (hε u).symm ((embeddingOfPart F hj).mem_support hu))
  have h₀ : j (ε 0) = q.1 := (hε 0).trans (congrArg Subtype.val c.source)
  let q₀ : P.Point := ⟨⟨ε 0, hn 0⟩, q.2.imp
    (fun hq => (hj.mem_boundaryPoints _).1 (mem_of_eq_of_mem h₀ hq))
    fun hq => hp _ (mem_of_eq_of_mem h₀ hq)⟩
  let ε' : Path q₀.1 (P.graph.copy s) := ⟨⟨fun u => ⟨ε u, hn u⟩, by fun_prop⟩, rfl,
    Subtype.ext (hj.injective ((hε 1).trans ((congrArg Subtype.val c.target).trans hcopy)))⟩
  let β : P.Detour q₀ p := Path.Homotopic.Quotient.trans (.mk ε') (.symm δ)
  have hβ : β.trans δ = .mk ε' := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  obtain rfl := differsBy_unique ha (differsBy_mul_elem
    (GGraph.differsBy_one fun u => F.isPart.2.2.2 (ε' u) (c u) (hε u).symm) β hβ)
  refine differsBy_mul_elem (GGraph.differsBy_one fun u => F'.isPart.2.2.2 (ε' u) (c' u) ?_) β hβ
  rw [hc]
  exact (congrArg f.toDiffeomorph (hε u)).symm.trans (hf _)

namespace IsUnion

variable {Q Q' : ColouredXGraph S φ} {h : Q.mapClass.Rep} {h' : Q'.mapClass.Rep}
  {u : ∀ i, (P i).space.W → Q.space.W} {u' : ∀ i, (P i).space.W → Q'.space.W}
  {F : ∀ i, (P i).Part Q h (u i)} {F' : ∀ i, (P i).Part Q' h' (u' i)} (K : IsUnion F)
  (K' : IsUnion F') {f : Q.toXGraph.Iso Q'.toXGraph}
  (hf : ∀ i w, f.toDiffeomorph (u i w) = u' i w) (ha : ∀ i r, f.arc ((F i).arc r) = (F' i).arc r)
  (hc : ∀ i c, f.coupon ((F i).coupon c) = (F' i).coupon c)

include K hf

theorem keepsElements (i : ι) : KeepsElements φ f (F i).map h (F' i).map h'
    (Sum.map (F i).arc (F i).coupon) (Sum.map (F' i).arc (F' i).coupon) :=
  keepsElements_of_isInclusion (F i) (F' i) (K.isInclusion i) (fun _ => K.mem_points_iff.1) (hf i)

include ha

/-- The colours of a track and of its image are compared as in all parts. -/
theorem exists_isBridges {q : Q.Point} {q' : Q'.Point} {r : Fin Q.graph.arcs}
    {r' : Fin Q'.graph.arcs} (hr : r' = f.arc r) (γ : Q.Track q (.inl r))
    (γ' : Q'.Track q' (.inl r')) (H : f.MapsTrack γ γ') :
    ∃ e : Q.colouring.colour γ ≅ Q'.colouring.colour γ', ∀ i, IsBridge (F i) (F' i) e := by
  obtain ⟨⟨i, r⟩, rfl⟩ := K.bijective_arc.2 r
  obtain rfl := hr.trans (ha i r)
  have hi : ∀ {i' r'}, (F i).arc r = (F i').arc r' →
      (⟨i, r⟩ : Σ i, Fin (P i).graph.arcs) = ⟨i', r'⟩ := fun {i' r'} he => K.bijective_arc.1 he
  obtain ⟨e, he⟩ := exists_isBridge (F i) (F' i) (fun r r' he => by
    cases K.bijective_arc.1 (a₁ := ⟨i, r⟩) (a₂ := ⟨i, r'⟩) he
    rfl) γ γ' rfl rfl fun δ a => K.keepsElements hf i (.inl r) δ γ γ' H a
  refine ⟨e, fun i' {p r'} δ hr => ?_⟩
  cases hi hr
  exact he δ hr

include hc

/-- **The isomorphism of the coloured graphs** of two unions. -/
def iso : Q.Iso Q' where
  toGraphIso := f
  colourIso hr γ γ' H := (K.exists_isBridges hf ha hr γ γ' H).choose
  colourIso_detour {p p' q q' r r'} hr β β' hβ γ γ' H ρ ρ' hρ hρ' H' b hb hb' := by
    have h₁ := (K.exists_isBridges hf ha hr γ γ' H).choose_spec
    have h₂ := (K.exists_isBridges hf ha hr ρ ρ' H').choose_spec
    obtain ⟨⟨i, r⟩, rfl⟩ := K.bijective_arc.2 r
    exact IsBridge.detour (h₁ i) (h₂ i) rfl (hr.trans (ha i r)) (KeepsElements.differsBy
      (K.keepsElements hf i) rfl (congrArg Sum.inl (hr.trans (ha i r))) H) β hρ β' hρ' b hb hb'
  hom_comp {p q c} γ γ' hγ H := by
    have h₁ := fun top i => (K.exists_isBridges hf ha (congrArg Prod.fst
      (RibbonGraph.get_of_eq_map (f.legs_eq c top) i)) _ _ (H top i)).choose_spec
    have hl := fun top => RibbonGraph.length_of_eq_map (f.legs_eq c top)
    have hs : ∀ top i, (((Q'.graph.legs (f.coupon c) top).get i).2 != top) =
        (((Q.graph.legs c top).get (i.cast (hl top))).2 != top) := fun top i => by
      rw [RibbonGraph.get_of_eq_map (f.legs_eq c top) i]
      rfl
    obtain ⟨⟨i, d⟩, hd⟩ := K.bijective_coupon.2 c
    exact hom_comp_of_isBridge hl hs _ (fun top l => h₁ top l i) hd.symm (hd ▸ hc i d)
      (KeepsElements.differsBy (K.keepsElements hf i) (congrArg Sum.inr hd.symm)
        (congrArg Sum.inr (hd ▸ hc i d)) hγ)

omit hf ha hc

include K' in
/-- **Two unions of the same parts are isomorphic.** -/
theorem exists_iso : ∃ f : Q.Iso Q', (∀ i w, f.toDiffeomorph (u i w) = u' i w) ∧
    (∀ i r, f.arc ((F i).arc r) = (F' i).arc r) ∧
      ∀ {q : Q.Point} {q' : Q'.Point} {r : Fin Q.graph.arcs} {r' : Fin Q'.graph.arcs}
        (hr : r' = f.arc r) (γ : Q.Track q (.inl r)) (γ' : Q'.Track q' (.inl r'))
        (H : f.MapsTrack γ γ') (i), IsBridge (F i) (F' i) (f.colourIso hr γ γ' H) := by
  obtain ⟨f, hf, ha, hc⟩ := K.exists_graphIso K'
  exact ⟨K.iso hf ha hc, hf, ha, fun hr γ γ' H => (K.exists_isBridges hf ha hr γ γ' H).choose_spec⟩

end IsUnion

section Ends

variable {P Q Q' : ColouredXGraph S φ} {h : Q.mapClass.Rep} {h' : Q'.mapClass.Rep}
  {j : P.space.W → Q.space.W} {j' : P.space.W → Q'.space.W} (F : P.Part Q h j)
  (F' : P.Part Q' h' j') (hj : IsInclusion j) (hj' : IsInclusion j') {N L : ColouredSurface S φ}
  {U : Set L.M} (e : N.IsoOnto L U) {o : Bool} {r : N.EndIso P o} {s : L.EndIso Q o}
  {s' : L.EndIso Q' o}

include hj

/-- The end of an arc at a marked point of a part of an end. -/
theorem tip_mark (hs : ∀ m, s.toFun (e.toFun m) = j (r.toFun m)) (a : N.marks) :
    s.tip (e.mark a) = (F.arc (r.tip a).1, (r.tip a).2) :=
  Q.graph.end_injective ((s.toFun_mark (e.mark a)).symm.trans ((hs a).trans
    ((congrArg j (r.toFun_mark a)).trans ((embeddingOfPart F hj).arc_eq _ _
      ⟨by norm_num, RibbonGraph.level_mem _, by norm_num⟩).symm)))

/-- The tracks that a track of a marked point determines in a part and in the union have the same
image. -/
theorem differsBy_end (hs : ∀ m, s.toFun (e.toFun m) = j (r.toFun m)) {p : N.Point} {a : N.marks}
    (γ : N.Track p a) :
    GGraph.DiffersBy φ h F.map (s.track (e.track γ)) (r.track γ) 1 := by
  have H := differsBy_of_partTrack F hj e r hs (congrArg Prod.fst (tip_mark F hj e hs a))
    (s.mapsTrack_iff (γ := e.track γ).2 rfl) γ
  rwa [MarkedSurface.Track.quot_self, MarkedSurface.elem_refl] at H

include hj'

/-- The colours of a surface that is a part of the end of both larger graphs. -/
theorem colourIso_of_carries (hs : r.Carries s e j F.Keeps) (hs' : r.Carries s' e j' F'.Keeps)
    {p : N.Point} {a : N.marks} (γ : N.Track p a)
    {E : Q.colouring.colour (s.track (e.track γ)) ≅ Q'.colouring.colour (s'.track (e.track γ))}
    (hE : IsBridge F F' E) :
    s'.colourIso (e.track γ) (s'.track (e.track γ)) (s'.mapsTrack_iff.2 rfl) =
      s.colourIso (e.track γ) (s.track (e.track γ)) (s.mapsTrack_iff.2 rfl) ≪≫ E := by
  have hr := congrArg Prod.fst (tip_mark F hj e hs.1 a)
  have hr' := congrArg Prod.fst (tip_mark F' hj' e hs'.1 a)
  have ha := differsBy_end F hj e hs.1 γ
  have ha' := differsBy_end F' hj' e hs'.1 γ
  have h₁ := hs.2 γ (r.track γ) (r.mapsTrack_iff.2 rfl) (s.track (e.track γ))
    (s.mapsTrack_iff.2 rfl) (F.colourIso _ _ hr 1 ha ≪≫ S.action.unitIso.app _).symm ⟨hr, ha, rfl⟩
  have h₂ := hs'.2 γ (r.track γ) (r.mapsTrack_iff.2 rfl) (s'.track (e.track γ))
    (s'.mapsTrack_iff.2 rfl)
    (F'.colourIso _ _ hr' 1 ha' ≪≫ S.action.unitIso.app _).symm ⟨hr', ha', rfl⟩
  rw [hE _ hr hr' 1 ha ha'] at h₁
  ext
  have h₁ := congrArg Iso.hom h₁
  have h₂ := congrArg Iso.hom h₂
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv] at h₁ h₂ ⊢
  rw [← cancel_epi (e.colourIso γ _ rfl).hom, h₂, reassoc_of% h₁]
  simp

end Ends

/-- The isomorphism of two unions carries their ends to each other, if these are unions of the ends
of the parts. -/
theorem IsUnion.carries {Q Q' : ColouredXGraph S φ} {h : Q.mapClass.Rep} {h' : Q'.mapClass.Rep}
    {u : ∀ i, (P i).space.W → Q.space.W} {u' : ∀ i, (P i).space.W → Q'.space.W}
    {F : ∀ i, (P i).Part Q h (u i)} {F' : ∀ i, (P i).Part Q' h' (u' i)} (K : IsUnion F)
    (K' : IsUnion F') {N : ι → ColouredSurface S φ} {L : ColouredSurface S φ} {U : ι → Set L.M}
    {e : ∀ i, (N i).IsoOnto L (U i)} (hU : ⋃ i, U i = univ) {o : Bool}
    {r : ∀ i, (N i).EndIso (P i) o} {s : L.EndIso Q o} {s' : L.EndIso Q' o}
    (hs : ∀ i, (r i).Carries s (e i) (u i) (F i).Keeps)
    (hs' : ∀ i, (r i).Carries s' (e i) (u' i) (F' i).Keeps) {f : Q.Iso Q'}
    (hf : ∀ i w, f.toDiffeomorph (u i w) = u' i w)
    (H : ∀ {q : Q.Point} {q' : Q'.Point} {a : Fin Q.graph.arcs} {a' : Fin Q'.graph.arcs}
      (ha : a' = f.arc a) (γ : Q.Track q (.inl a)) (γ' : Q'.Track q' (.inl a'))
      (H : f.MapsTrack γ γ') (i), IsBridge (F i) (F' i) (f.colourIso ha γ γ' H)) :
    s.Carries s' (.refl L rfl) f.toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h, g = f.colourIso hr τ τ' h := by
  have hc : ∀ m, ∃ i n, (e i).toFun n = m := fun m => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hU.ge (mem_univ m))
    exact ⟨i, (e i).range_eq.ge hi⟩
  refine ColouredSurface.EndIso.carries_iff.2 ⟨fun m => ?_, fun {p a} γ ha hγ => ?_⟩
  · obtain ⟨i, n, rfl⟩ := hc m
    rw [(hs' i).1, (hs i).1, hf]
  · obtain ⟨i, b, rfl⟩ : ∃ i, ∃ b : (N i).marks, (e i).mark b = a := by
      obtain ⟨i, n, hn⟩ := hc a
      exact ⟨i, ⟨n, ((e i).mem_marks n).1 (hn ▸ a.2)⟩, Subtype.ext hn⟩
    induction γ using Quot.ind with | mk γ =>
    obtain ⟨q, γ₀, hγ₀⟩ := exists_arrival (e i).toMarkedIso γ
    obtain rfl : p = (e i).point q := Subtype.ext (Subtype.ext
      (γ.1.source.symm.trans ((hγ₀ 0).symm.trans (congrArg (e i).toFun γ₀.1.source))))
    obtain rfl : (e i).arrival γ₀ = γ := Subtype.ext (Path.ext (funext hγ₀))
    exact colourIso_of_carries (F i) (F' i) (K.isInclusion i) (K'.isInclusion i) (e i) (hs i)
      (hs' i) γ₀.track (H ha _ _ hγ i)

/-- **Two unions of the same coloured cobordisms** represent the same morphism, if their ends are
the unions of the same surfaces. -/
theorem sameMorphism_of_isUnion {N N' : ι → ColouredSurface S φ} {L M : ColouredSurface S φ}
    {P : ∀ i, ColouredCobordism (N i) (N' i)} {Q Q' : ColouredCobordism L M} {h : Q.mapClass.Rep}
    {h' : Q'.mapClass.Rep} {u : ∀ i, (P i).space.W → Q.space.W}
    {u' : ∀ i, (P i).space.W → Q'.space.W}
    {F : ∀ i, (P i).toColouredXGraph.Part Q.toColouredXGraph h (u i)}
    {F' : ∀ i, (P i).toColouredXGraph.Part Q'.toColouredXGraph h' (u' i)} (K : IsUnion F)
    (K' : IsUnion F') {U : ι → Set L.M} {V : ι → Set M.M} {e : ∀ i, (N i).IsoOnto L (U i)}
    {d : ∀ i, (N' i).IsoOnto M (V i)} (hU : ⋃ i, U i = univ) (hV : ⋃ i, V i = univ)
    (hs : ∀ i, (P i).source.Carries Q.source (e i) (u i) (F i).Keeps)
    (hs' : ∀ i, (P i).source.Carries Q'.source (e i) (u' i) (F' i).Keeps)
    (ht : ∀ i, (P i).target.Carries Q.target (d i) (u i) (F i).Keeps)
    (ht' : ∀ i, (P i).target.Carries Q'.target (d i) (u' i) (F' i).Keeps) : Q.SameMorphism Q' := by
  obtain ⟨f, hf, -, H⟩ := K.exists_iso K'
  exact .isomorphism f ⟨K.carries K' hU hs hs' hf H, K.carries K' hV ht ht' hf H⟩

end Supplements.GraphHQFT
