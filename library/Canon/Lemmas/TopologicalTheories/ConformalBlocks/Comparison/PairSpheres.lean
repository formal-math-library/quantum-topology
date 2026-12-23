/-
Two labelled spheres glue to a sphere, and three glue in either order.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxSpheres
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.DoubleGlueing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.GlueingLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.GlueingUnionRight
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PairStar
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.RankZero

/-!
# Glueings of labelled spheres

Two spheres glue at a point of each to a sphere, which takes the labels of the other points.
Three spheres in a line, or in a star, glue in two orders to one labelled sphere, and the
iterated components of the two orders agree.

## Main results

* `FarTopology.ConformalBlocks.exists_isPairLabelling`: two labelled spheres glue to one.
* `FarTopology.ConformalBlocks.exists_pairComponent_assoc`: three spheres in a line.
* `FarTopology.ConformalBlocks.exists_pairComponent_leftComm`: three spheres in a star.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface AlgebraicTopology Set Module
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

/-- A sphere has no first cohomology. -/
theorem IsSphere.subsingleton_cohomology {S : MarkedSurface} (h : IsSphere S) :
    Subsingleton (singularCohomologyB ℤ S.surface.carrier ℤ 1) := by
  have := h.1
  obtain ⟨x⟩ : Nonempty S.surface.carrier := inferInstance
  have := finite_singularCohomologyB_one_of_compactSpace (𝓡 2) S.surface.carrier
  have := isTorsionFree_singularCohomologyB_one S.surface.carrier
  have hx := h.2 x
  rw [componentClasses_eq_top_of_connected, finrank_top, mul_zero, Nat.le_zero] at hx
  exact Module.finrank_zero_iff.1 hx

/-- A marked sphere is a sphere. -/
theorem isSphere_markedSphere (P : Finset (ClosedOrientedManifold.sphere 2).carrier)
    (r : ∀ p : P, Module.RaySpace
      (TangentSpace (𝓡 2) (p : (ClosedOrientedManifold.sphere 2).carrier))) :
    IsSphere (markedSphere P r) := by
  have : Subsingleton (singularCohomologyB ℤ (markedSphere P r).surface.carrier ℤ 1) :=
    subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl
  exact ⟨isConnected_iff_connectedSpace.1
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one),
    fun x => by rw [Module.finrank_zero_of_subsingleton]⟩

/-- Diffeomorphisms of marked surfaces carry spheres to spheres. -/
theorem IsSphere.of_markedDiffeo {S T : MarkedSurface} (f : Morphism.MarkedDiffeo S T)
    (h : IsSphere S) : IsSphere T :=
  have := h.1
  ⟨f.1.surjective.connectedSpace f.1.continuous, h.2.of_markedDiffeo f⟩

/-- Two spheres glue at a point of each onto a sphere. -/
theorem exists_glueing_union_isSphere {S T : MarkedSurface} (hS : IsSphere S) (hT : IsSphere T)
    (a : S.points) (b : T.points) :
    ∃ (Z : MarkedSurface) (c : _) (_ : (S.union T).Glueing (sumInl S T a) (sumInr S T b) c Z),
      IsSphere Z := by
  have := hS.1
  have := hT.1
  obtain ⟨f, -⟩ := exists_markedDiffeo_standardSphere hS.2 _ (Fintype.equivFin S.points).symm
  obtain ⟨g, -⟩ := exists_markedDiffeo_standardSphere hT.2 _ (Fintype.equivFin T.points).symm
  let a₀ : standardPoints (Fintype.card S.points) :=
    ⟨f.1 a, (f.2.apply_mem_points_iff a).2 a.2⟩
  let b₀ : standardPoints (Fintype.card T.points) :=
    ⟨g.1 b, (g.2.apply_mem_points_iff b).2 b.2⟩
  obtain ⟨c₀, hc₀⟩ :=
    StandardSpheres.exists_isGlueingMap_pair _ _ (standardRay _) (standardRay _) a₀ b₀
  obtain ⟨P, r, ⟨G₀⟩⟩ := StandardSpheres.exists_glueing_markedSphere _ _ _ _ a₀ b₀ c₀ hc₀
  have hP := isSphere_markedSphere P r
  have := hP.subsingleton_cohomology
  let F : Morphism.MarkedDiffeo (S.union T)
      ((standardSphere (Fintype.card S.points)).union (standardSphere (Fintype.card T.points))) :=
    f.sum g
  obtain ⟨p', q', c, G, hp, hq, -⟩ :=
    exists_glueing_of_source_markedDiffeo G₀ ⟨F.1.symm, F.2.symm⟩
  obtain rfl : p' = sumInl S T a :=
    Subtype.ext (hp.symm.trans (F.1.symm_apply_apply (Sum.inl a.1)))
  obtain rfl : q' = sumInr S T b :=
    Subtype.ext (hq.symm.trans (F.1.symm_apply_apply (Sum.inr b.1)))
  exact ⟨_, c, G, hP⟩

/-- A surface glued from two spheres at a point of each is a sphere. -/
theorem isSphere_of_glueing {S T Z : MarkedSurface} (hS : IsSphere S) (hT : IsSphere T)
    {a : S.points} {b : T.points} {c : _}
    (G : (S.union T).Glueing (sumInl S T a) (sumInr S T b) c Z) : IsSphere Z := by
  obtain ⟨Z₀, c₀, G₀, hZ₀⟩ := exists_glueing_union_isSphere hS hT a b
  obtain ⟨f, -⟩ := exists_isGluedMorphism G₀ G
    ⟨Diffeomorph.refl _ _ _, Morphism.isMarkedDiffeo_refl _⟩ rfl rfl
  exact hZ₀.of_markedDiffeo f

variable {Λ : Type} [LabelSet Λ]

/-- The labels of a glueing are those which correspond along the collapse. -/
theorem label_eq_of_collapse {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') {L : S.points → Λ} {l : S'.points → Λ} {μ : Λ} (hp : L p = μ)
    (hq : L q = LabelSet.dual μ)
    (h : ∀ (y : S'.points) (x : S.points), G.collapse y = x → l y = L x) (x : S.points) :
    G.label l μ x = L x := by
  by_cases h₁ : x = p
  · rw [h₁, G.label_left, hp]
  by_cases h₂ : x = q
  · rw [h₂, G.label_right, hq]
  obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq x h₁ h₂
  exact (G.label_collapse l μ y x hy).trans (h y x hy)

/-- Dual labels at the two glued points give a labelling of the glued surface. -/
theorem exists_isPairLabelling_of_glueing {A B : Labeled Λ} {S' : MarkedSurface}
    {a : A.toMarkedSurface.points} {b : B.toMarkedSurface.points} {c : _}
    (G : (A.toMarkedSurface.union B.toMarkedSurface).Glueing (sumInl _ _ a) (sumInr _ _ b) c S')
    (h : B.label b = LabelSet.dual (A.label a)) :
    ∃ l : S'.points → Λ, IsPairLabelling (Z := Labeled.mk S' l) G :=
  ⟨fun y => (A.sum B).label ⟨G.collapse y, ((G.mem_points_iff y).1 y.2).2⟩,
    label_eq_of_collapse (L := (A.sum B).label) G rfl h
      fun _ _ e => congrArg (A.sum B).label (Subtype.ext e)⟩

/-- **Two labelled spheres with dual labels at a point of each glue to a labelled sphere.** -/
theorem exists_isPairLabelling (A B : Labeled Λ) (hA : IsSphere A.toMarkedSurface)
    (hB : IsSphere B.toMarkedSurface) (a : A.toMarkedSurface.points)
    (b : B.toMarkedSurface.points) (h : B.label b = LabelSet.dual (A.label a)) :
    ∃ (Z : Labeled Λ) (c : _) (G : (A.toMarkedSurface.union B.toMarkedSurface).Glueing
        (sumInl _ _ a) (sumInr _ _ b) c Z.toMarkedSurface),
      IsPairLabelling G ∧ IsSphere Z.toMarkedSurface := by
  obtain ⟨Z, c, G, hZ⟩ := exists_glueing_union_isSphere hA hB a b
  obtain ⟨l, hl⟩ := exists_isPairLabelling_of_glueing G h
  exact ⟨Labeled.mk Z l, c, G, hl, hZ⟩

variable [Finite Λ]

/-- **Three spheres in a line**, `C` at `A` and `A` at `B`: both orders of glueing give one
labelled sphere, and the iterated components agree. -/
theorem exists_pairComponent_assoc {C A B AB CA : Labeled Λ} {p : C.toMarkedSurface.points}
    {j a : A.toMarkedSurface.points} {b : B.toMarkedSurface.points}
    {a' : CA.toMarkedSurface.points} {j' : AB.toMarkedSurface.points}
    (hC : IsSphere C.toMarkedSurface) (hA : IsSphere A.toMarkedSurface)
    (hB : IsSphere B.toMarkedSurface) (hja : j ≠ a)
    {c : _} {G : (C.toMarkedSurface.union A.toMarkedSurface).Glueing
      (sumInl _ _ p) (sumInr _ _ j) c CA.toMarkedSurface} (h : IsPairLabelling G)
    {d : _} {H : (A.toMarkedSurface.union B.toMarkedSurface).Glueing
      (sumInl _ _ a) (sumInr _ _ b) d AB.toMarkedSurface} (k : IsPairLabelling H)
    (ha' : G.collapse a' = Sum.inr a.1) (hj' : H.collapse j' = Sum.inl j.1) :
    ∃ (Z : Labeled Λ) (c₂ : _) (d₁ : _)
      (G' : (C.toMarkedSurface.union AB.toMarkedSurface).Glueing
        (sumInl _ _ p) (sumInr _ _ j') c₂ Z.toMarkedSurface) (h' : IsPairLabelling G')
      (H' : (CA.toMarkedSurface.union B.toMarkedSurface).Glueing
        (sumInl _ _ a') (sumInr _ _ b) d₁ Z.toMarkedSurface) (k' : IsPairLabelling H'),
      IsSphere Z.toMarkedSurface ∧ ∀ (U : BordismB.ModularFunctor Λ) (z : U.obj Z),
        TensorProduct.assoc ℂ _ _ _ (TensorProduct.map (pairComponent U h) LinearMap.id
          (pairComponent U k' z)) =
        TensorProduct.map LinearMap.id (pairComponent U k) (pairComponent U h' z) := by
  have hAB := isSphere_of_glueing hA hB H
  have hCA := isSphere_of_glueing hC hA G
  have := hC.subsingleton_cohomology
  have := hAB.subsingleton_cohomology
  have := subsingleton_cohomology_union C.toMarkedSurface AB.toMarkedSurface
  obtain ⟨_, G₁, hG₁⟩ := exists_glueing_union G B.toMarkedSurface
  obtain ⟨_, G₂', hG₂'⟩ := exists_glueing_union_right (T := C.toMarkedSurface) H
  let σ : Morphism.MarkedDiffeo
      ((C.toMarkedSurface.union A.toMarkedSurface).union B.toMarkedSurface)
      (C.toMarkedSurface.union (A.toMarkedSurface.union B.toMarkedSurface)) :=
    ⟨ClosedOrientedManifold.sumAssoc _ _ _, isMarkedDiffeo_sumAssoc _ _ _⟩
  obtain ⟨a₀, b₀, _, G₂, ha₀, hb₀, hG₂⟩ :=
    exists_glueing_of_source_markedDiffeo G₂' ⟨σ.1.symm, σ.2.symm⟩
  obtain rfl : a₀ = sumInl _ _ (sumInr _ _ a) := Subtype.ext ha₀.symm
  obtain rfl : b₀ = sumInr _ _ b := Subtype.ext hb₀.symm
  have hσ : ∀ w, σ.1 (G₂.collapse w) = Sum.map id H.collapse w := fun w => by
    rw [hG₂]
    exact (σ.1.apply_symm_apply _).trans (hG₂' w)
  obtain ⟨Z, d₀, G₀, hZ⟩ := exists_glueing_union_isSphere hCA hB a' b
  have := hZ.subsingleton_cohomology
  have ha : G₁.collapse (sumInl _ _ a').1 = (sumInl _ _ (sumInr _ _ a)).1 :=
    (hG₁ _).trans (congrArg Sum.inl ha')
  have hb : G₁.collapse (sumInr _ _ b).1 = (sumInr _ _ b).1 := hG₁ _
  have hp : G₂.collapse (sumInl _ _ p).1 = (sumInl _ _ (sumInl _ _ p)).1 :=
    σ.1.injective (hσ _)
  have hq : G₂.collapse (sumInr _ _ j').1 = (sumInl _ _ (sumInr _ _ j)).1 :=
    σ.1.injective ((hσ _).trans (congrArg Sum.inr hj'))
  obtain ⟨d₁, c₂, H', G', hG⟩ := exists_doubleGlueing G₁ G₂ G₀
    ⟨fun e => Sum.inl_ne_inr (Sum.inl_injective (congrArg Subtype.val e)),
      fun e => Sum.inl_ne_inr (congrArg Subtype.val e),
      fun e => hja (Subtype.ext (Sum.inr_injective (Sum.inl_injective (congrArg Subtype.val e)))),
      fun e => Sum.inl_ne_inr (congrArg Subtype.val e)⟩ ha hb hp hq
  have hν : CA.label a' = A.label a :=
    (G.label_collapse _ _ a' (sumInr _ _ a) ha').symm.trans (h _)
  obtain ⟨l, k'⟩ := exists_isPairLabelling_of_glueing H'
    (k.label_right.trans (congrArg LabelSet.dual hν.symm))
  -- the labels of the two orders
  let L := ((C.sum A).sum B).label
  have h₁ : ∀ x, G₁.label (CA.sum B).label (C.label p) x = L x :=
    label_eq_of_collapse G₁ rfl h.label_right fun y x e => by
      replace e := (hG₁ _).symm.trans e
      rcases y with ⟨u | v, hu⟩ <;> rcases x with ⟨w | w, hw⟩
      · exact (G.label_collapse _ _ ⟨u, Finset.inl_mem_disjSum.1 hu⟩
          ⟨w, Finset.inl_mem_disjSum.1 hw⟩ (Sum.inl_injective e)).symm.trans (h _)
      · exact absurd e Sum.inl_ne_inr
      · exact absurd e Sum.inr_ne_inl
      · exact congrArg B.label (Subtype.ext (Sum.inr_injective e))
  have h₂ : ∀ x, G₂.label (C.sum AB).label (A.label a) x = L x :=
    label_eq_of_collapse G₂ rfl k.label_right fun y x e => by
      replace e := (hσ _).symm.trans (congrArg σ.1 e)
      rcases y with ⟨u | v, hu⟩ <;> rcases x with ⟨(w | w) | w, hw⟩
      · exact congrArg C.label (Subtype.ext (Sum.inl_injective e))
      · exact absurd e Sum.inl_ne_inr
      · exact absurd e Sum.inl_ne_inr
      · exact absurd e Sum.inr_ne_inl
      · exact (H.label_collapse _ _ ⟨v, Finset.inr_mem_disjSum.1 hu⟩
          (sumInl _ _ ⟨w, Finset.inr_mem_disjSum.1 (Finset.inl_mem_disjSum.1 hw)⟩)
          (Sum.inr_injective e)).symm.trans (k _)
      · exact (H.label_collapse _ _ ⟨v, Finset.inr_mem_disjSum.1 hu⟩
          (sumInr _ _ ⟨w, Finset.inr_mem_disjSum.1 hw⟩) (Sum.inr_injective e)).symm.trans (k _)
  have hlab := label_label_eq_of_doubleCut G₁ H' G₂ G' ha hb hp hq hG l (C.label p) (A.label a)
  have h' : IsPairLabelling (Z := Labeled.mk Z l) G' := fun x =>
    congrFun (eq_of_label_eq G₂ (μ := A.label a) fun y => ((hlab y).symm.trans
      ((congrArg (fun m => G₁.label m (C.label p) y) (funext (hν ▸ k'))).trans (h₁ y))).trans
        (h₂ y).symm) x
  refine ⟨Labeled.mk Z l, c₂, d₁, G', h', H', k', hZ, fun U z =>
    pairComponent_assoc_of_doubleCut h k h' k' ha' hj' (fun y hy hy' => ?_) U z⟩
  refine ((congrArg σ.1 (hG₁ (H'.collapse y))).symm.trans
    (congrArg σ.1 (hG y hy fun hw => hy' ?_))).trans (hσ _)
  have key : ∀ u : CA.toMarkedSurface.surface.carrier ⊕ B.toMarkedSurface.surface.carrier,
      Sum.map G.collapse id u = Sum.inl (Sum.inl p.1) →
      u ∈ Sum.inl '' range G.seam := by
    rintro (u | u) e
    · exact ⟨u, (G.mem_range_seam_iff u).2 (Sum.inl_injective e), rfl⟩
    · exact absurd e Sum.inr_ne_inl
  exact key _ ((hG₁ _).symm.trans ((G₁.mem_range_seam_iff _).1 hw))

/-- **Three spheres in a star**, `C` and `A` both at `B`: both orders of glueing give one labelled
sphere, and in a functor whose exchange of two summands exchanges the factors the iterated
components agree. -/
theorem exists_pairComponent_leftComm {C A B CB AB : Labeled Λ} {p : C.toMarkedSurface.points}
    {a : A.toMarkedSurface.points} {i b : B.toMarkedSurface.points}
    {b' : CB.toMarkedSurface.points} {i' : AB.toMarkedSurface.points}
    (hC : IsSphere C.toMarkedSurface) (hA : IsSphere A.toMarkedSurface)
    (hB : IsSphere B.toMarkedSurface) (hib : i ≠ b)
    {c : _} {G : (C.toMarkedSurface.union B.toMarkedSurface).Glueing
      (sumInl _ _ p) (sumInr _ _ i) c CB.toMarkedSurface} (h : IsPairLabelling G)
    {d : _} {H : (A.toMarkedSurface.union B.toMarkedSurface).Glueing
      (sumInl _ _ a) (sumInr _ _ b) d AB.toMarkedSurface} (k : IsPairLabelling H)
    (hb' : G.collapse b' = Sum.inr b.1) (hi' : H.collapse i' = Sum.inr i.1) :
    ∃ (Z : Labeled Λ) (c₂ : _) (d₁ : _)
      (G' : (C.toMarkedSurface.union AB.toMarkedSurface).Glueing
        (sumInl _ _ p) (sumInr _ _ i') c₂ Z.toMarkedSurface) (h' : IsPairLabelling G')
      (H' : (A.toMarkedSurface.union CB.toMarkedSurface).Glueing
        (sumInl _ _ a) (sumInr _ _ b') d₁ Z.toMarkedSurface) (k' : IsPairLabelling H'),
      IsSphere Z.toMarkedSurface ∧ ∀ (U : BordismB.ModularFunctor Λ), HasSymmetricUnion U →
        ∀ z : U.obj Z,
        TensorProduct.leftComm ℂ _ _ _ (TensorProduct.map LinearMap.id (pairComponent U h)
          (pairComponent U k' z)) =
        TensorProduct.map LinearMap.id (pairComponent U k) (pairComponent U h' z) := by
  have hAB := isSphere_of_glueing hA hB H
  have hCB := isSphere_of_glueing hC hB G
  have := hC.subsingleton_cohomology
  have := hA.subsingleton_cohomology
  have := hB.subsingleton_cohomology
  have := hAB.subsingleton_cohomology
  have := hCB.subsingleton_cohomology
  have := subsingleton_cohomology_union A.toMarkedSurface CB.toMarkedSurface
  obtain ⟨_, G₁', hG₁'⟩ := exists_glueing_union_right (T := A.toMarkedSurface) G
  obtain ⟨_, G₂, hG₂⟩ := exists_glueing_union_right (T := C.toMarkedSurface) H
  obtain ⟨τ, hτ₁, hτ₂, hτ₃⟩ :=
    exists_markedDiffeo_leftExchange A.toMarkedSurface C.toMarkedSurface B.toMarkedSurface
  obtain ⟨p₀, q₀, _, G₁, hp₀, hq₀, hG₁⟩ := exists_glueing_of_source_markedDiffeo G₁' τ
  obtain rfl : p₀ = sumInl _ _ p := Subtype.ext (hp₀.symm.trans (hτ₂ _))
  obtain rfl : q₀ = sumInr _ _ (sumInr _ _ i) := Subtype.ext (hq₀.symm.trans (hτ₃ _))
  have hτ : ∀ w, G₁.collapse w =
      Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
        (Sum.map id G.collapse w) := fun w => by
    have key : ∀ u, τ.1 u =
        Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) u := by
      rintro (u | u | u)
      exacts [hτ₁ u, hτ₂ u, hτ₃ u]
    exact (hG₁ w).trans ((congrArg τ.1 (hG₁' w)).trans (key _))
  obtain ⟨Z, d₀, G₀, hZ⟩ := exists_glueing_union_isSphere hA hCB a b'
  have := hZ.subsingleton_cohomology
  have ha : G₁.collapse (sumInl _ _ a).1 = (sumInr _ _ (sumInl _ _ a)).1 := hτ _
  have hb : G₁.collapse (sumInr _ _ b').1 = (sumInr _ _ (sumInr _ _ b)).1 :=
    (hτ _).trans (congrArg (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) hb')
  have hp : G₂.collapse (sumInl _ _ p).1 = (sumInl _ _ p).1 := hG₂ _
  have hq : G₂.collapse (sumInr _ _ i').1 = (sumInr _ _ (sumInr _ _ i)).1 :=
    (hG₂ _).trans (congrArg Sum.inr hi')
  obtain ⟨d₁, c₂, H', G', hG⟩ := exists_doubleGlueing G₁ G₂ G₀
    ⟨fun e => Sum.inl_ne_inr (congrArg Subtype.val e),
      fun e => Sum.inl_ne_inr (congrArg Subtype.val e),
      fun e => Sum.inr_ne_inl (Sum.inr_injective (congrArg Subtype.val e)),
      fun e => hib (Subtype.ext (Sum.inr_injective (Sum.inr_injective (congrArg Subtype.val e))))⟩
    ha hb hp hq
  have hbb : CB.label b' = B.label b :=
    (G.label_collapse _ _ b' (sumInr _ _ b) hb').symm.trans (h _)
  obtain ⟨l, k'⟩ := exists_isPairLabelling_of_glueing H' (hbb.trans k.label_right)
  -- the labels of the two orders
  let L := (C.sum (A.sum B)).label
  have h₁ : ∀ x, G₁.label (A.sum CB).label (C.label p) x = L x :=
    label_eq_of_collapse G₁ rfl h.label_right fun y x e => by
      replace e := (hτ _).symm.trans e
      rcases y with ⟨u | v, hu⟩
      · rcases x with ⟨w | w | w, hw⟩
        · exact absurd e Sum.inr_ne_inl
        · exact congrArg A.label (Subtype.ext (Sum.inl_injective (Sum.inr_injective e)))
        · exact absurd (Sum.inr_injective e) Sum.inl_ne_inr
      · rcases hs : G.collapse v with s | s <;>
          replace e := (congrArg (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) hs).symm.trans e <;>
            rcases x with ⟨w | w | w, hw⟩
        · exact (G.label_collapse _ _ ⟨v, Finset.inr_mem_disjSum.1 hu⟩
            (sumInl _ _ ⟨w, Finset.inl_mem_disjSum.1 hw⟩)
            (hs.trans (congrArg Sum.inl (Sum.inl_injective e)))).symm.trans (h _)
        · exact absurd e Sum.inl_ne_inr
        · exact absurd e Sum.inl_ne_inr
        · exact absurd e Sum.inr_ne_inl
        · exact absurd (Sum.inr_injective e) Sum.inr_ne_inl
        · exact (G.label_collapse _ _ ⟨v, Finset.inr_mem_disjSum.1 hu⟩
            (sumInr _ _ ⟨w, Finset.inr_mem_disjSum.1 (Finset.inr_mem_disjSum.1 hw)⟩)
            (hs.trans (congrArg Sum.inr (Sum.inr_injective (Sum.inr_injective e))))).symm.trans
              (h _)
  have h₂ : ∀ x, G₂.label (C.sum AB).label (A.label a) x = L x :=
    label_eq_of_collapse G₂ rfl k.label_right fun y x e => by
      replace e := (hG₂ _).symm.trans e
      rcases y with ⟨u | v, hu⟩ <;> rcases x with ⟨w | w, hw⟩
      · exact congrArg C.label (Subtype.ext (Sum.inl_injective e))
      · exact absurd e Sum.inl_ne_inr
      · exact absurd e Sum.inr_ne_inl
      · exact (H.label_collapse _ _ ⟨v, Finset.inr_mem_disjSum.1 hu⟩
          ⟨w, Finset.inr_mem_disjSum.1 hw⟩ (Sum.inr_injective e)).symm.trans (k _)
  have hlab := label_label_eq_of_doubleCut G₁ H' G₂ G' ha hb hp hq hG l (C.label p) (A.label a)
  have h' : IsPairLabelling (Z := Labeled.mk Z l) G' := fun x =>
    congrFun (eq_of_label_eq G₂ (μ := A.label a) fun y => ((hlab y).symm.trans
      ((congrArg (fun m => G₁.label m (C.label p) y) (funext k')).trans (h₁ y))).trans
        (h₂ y).symm) x
  refine ⟨Labeled.mk Z l, c₂, d₁, G', h', H', k', hZ, fun U hU z =>
    pairComponent_leftComm_of_doubleCut h k h' k' hb' hi' (fun y hy hy' => ?_) U hU z⟩
  refine ((hτ (H'.collapse y)).symm.trans (hG y hy fun hw => hy' ?_)).trans (hG₂ _)
  have key : ∀ u : A.toMarkedSurface.surface.carrier ⊕ CB.toMarkedSurface.surface.carrier,
      Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
          (Sum.map id G.collapse u) = Sum.inl p.1 →
        u ∈ Sum.inr '' range G.seam := by
    rintro (u | u) e
    · exact absurd e Sum.inr_ne_inl
    · refine ⟨u, (G.mem_range_seam_iff u).2 ?_, rfl⟩
      rcases hs : G.collapse u with s | s <;>
        replace e := (congrArg (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) hs).symm.trans e
      · exact congrArg Sum.inl (Sum.inl_injective e)
      · exact absurd e Sum.inr_ne_inl
  exact key _ ((hτ _).symm.trans ((G₁.mem_range_seam_iff _).1 hw))

end FarTopology.ConformalBlocks

end
