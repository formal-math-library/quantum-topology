/-
Homotopies of maps on both parts of a composite of coloured cobordisms.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.CompositeIso
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConsistsOf
import Canon.Lemmas.FurtherTheory.GraphHQFT.SurfaceMaps
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Punctures

/-!
# The homotopy class of a map that is glued from two

A composite of coloured cobordisms has a map that is put together from maps of both parts.  Over a
space of type `K(G, 1)` its homotopy class depends only on the classes of these: both parts meet in
a surface off its marked points, where two homotopies that fix the base points are themselves
homotopic.

## Main definitions

* `Supplements.GraphHQFT.bothGraphs`: the points of the graphs of both parts of a composite.
* `Supplements.GraphHQFT.bothPoints`: the base points of both parts.

## Main results

* `Supplements.GraphHQFT.homotopicRel_of_pieces`: maps that are homotopic on two closed pieces.
* `Supplements.GraphHQFT.homotopicRel_of_parts`: maps that are homotopic on both parts.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat HQFT Manifold
open FurtherTheory.GraphHQFT
open scoped unitInterval Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

section Pieces

variable {A B Y S X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y]
  [TopologicalSpace S] [TopologicalSpace X] {i : C(A, Y)} {j : C(B, Y)} (hi : IsClosedEmbedding i)
  (hj : IsClosedEmbedding j) (hij : range i ∪ range j = univ) {T : Set A} {T' : Set B}

include hi hj hij

/-- Homotopies on two closed pieces that agree where these meet paste to one. -/
theorem homotopicRel_of_agree {h h' : C(Y, X)} (F : (h.comp i).HomotopyRel (h'.comp i) T)
    (F' : (h.comp j).HomotopyRel (h'.comp j) T') (hF : ∀ t a b, i a = j b → F (t, a) = F' (t, b)) :
    h.HomotopicRel h' (i '' T ∪ j '' T') := by
  obtain ⟨L, h₀, h₁⟩ := HQFT.Model.exists_continuousMap_sumElim
    ((IsClosedEmbedding.id (X := I)).prodMap hi) ((IsClosedEmbedding.id (X := I)).prodMap hj)
    (eq_univ_of_forall fun ⟨t, y⟩ => by
      rcases (hij.symm ▸ mem_univ y : y ∈ range i ∪ range j) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      exacts [.inl ⟨(t, a), rfl⟩, .inr ⟨(t, b), rfl⟩]) F.toHomotopy.toContinuousMap
    F'.toHomotopy.toContinuousMap (by
      rintro ⟨t, a⟩ ⟨t', b⟩ e
      obtain rfl : t = t' := (Prod.ext_iff.1 e).1
      exact hF t a b (Prod.ext_iff.1 e).2)
  refine ⟨⟨⟨L, fun y => ?_, fun y => ?_⟩, ?_⟩⟩
  · rcases (hij.symm ▸ mem_univ y : y ∈ range i ∪ range j) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    exacts [(h₀ (0, a)).trans (F.apply_zero a), (h₁ (0, b)).trans (F'.apply_zero b)]
  · rcases (hij.symm ▸ mem_univ y : y ∈ range i ∪ range j) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    exacts [(h₀ (1, a)).trans (F.apply_one a), (h₁ (1, b)).trans (F'.apply_one b)]
  · rintro t _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    exacts [(h₀ (t, a)).trans (F.eq_fst t ha), (h₁ (t, b)).trans (F'.eq_fst t hb)]

/-- **Maps that are homotopic on two closed pieces.**  Let the pieces meet in a subspace `S` that
has a collar in the second one, and let homotopies of a map on `S` to itself that fix the points of
a set be homotopic, with fixed ends, to the constant one.  Then maps that are homotopic on both
pieces, relative to sets that contain these points, are homotopic relative to both sets. -/
theorem homotopicRel_of_pieces {c : S × I → B} (hc : IsClosedEmbedding c)
    (ho : IsOpen (c '' {p | p.2 < 1})) {s : C(S, A)} (hs : ∀ m, i (s m) = j (c (m, 0)))
    (hm : ∀ a b, i a = j b → ∃ m, s m = a ∧ c (m, 0) = b) {U : Set S} (hU : ∀ m ∈ U, s m ∈ T)
    (hU' : ∀ m ∈ U, c (m, 0) ∈ T')
    (hT' : T' ⊆ (fun m => c (m, 0)) '' U ∪ (c '' {p | p.2 < 1})ᶜ)
    (hX : ∀ (f : C(S, X)) (K : f.Homotopy f), (∀ m ∈ U, ∀ t, K (t, m) = f m) →
      ∃ Q : C(S × I × I, X), (∀ m t, Q (m, 0, t) = K (t, m)) ∧ (∀ m t, Q (m, 1, t) = f m) ∧
        ∀ m s, Q (m, s, 0) = f m ∧ Q (m, s, 1) = f m)
    {h h' : C(Y, X)} (hA : (h.comp i).HomotopicRel (h'.comp i) T)
    (hB : (h.comp j).HomotopicRel (h'.comp j) T') :
    h.HomotopicRel h' (i '' T ∪ j '' T') := by
  obtain ⟨F⟩ := hA
  obtain ⟨F'⟩ := hB
  -- the homotopy of the first piece extends to the second one
  let H : ((h.comp i).comp s).HomotopyRel ((h'.comp i).comp s) U :=
    ⟨F.toHomotopy.compContinuousMap s, fun t m hm => F.eq_fst t (hU m hm)⟩
  obtain ⟨g, L, hL⟩ := exists_homotopyRel_collar hc ho (g := h.comp j) (f := (h.comp i).comp s)
    (fun m => congrArg h (hs m).symm) H
  have hg : ∀ m, g (c (m, 0)) = h' (j (c (m, 0))) := fun m =>
    (L.apply_one _).symm.trans ((hL 1 m).trans ((H.apply_one m).trans (congrArg h' (hs m))))
  let L' : (h.comp j).HomotopyRel g T' := ⟨L.toHomotopy, fun t b hb => L.eq_fst t (hT' hb)⟩
  -- the way back along it and then along the given homotopy is trivial on the subspace
  let D : g.HomotopyRel (h'.comp j) T' := L'.symm.trans F'
  let c₀ : C(S, B) := ⟨fun m => c (m, 0), hc.continuous.comp (by fun_prop)⟩
  obtain ⟨Q, hQ₀, hQ₁, hQ⟩ := hX (g.comp c₀) ((D.toHomotopy.compContinuousMap c₀).cast rfl
    (ContinuousMap.ext fun m => (hg m).symm)) fun m hm t => D.eq_fst t (hU' m hm)
  obtain ⟨E⟩ := homotopicRel_of_square hc ho (A := T' ∩ (c '' {p | p.2 < 1})ᶜ)
    (disjoint_left.2 fun b hb => hb.2) ⟨D.toHomotopy, fun t b hb => D.eq_fst t hb.1⟩ Q hQ₀ hQ₁
    (fun m s => (hQ m s).1) fun m s => (hQ m s).2.trans (hg m)
  have hE : T' ⊆ (range fun m => c (m, 0)) ∪ T' ∩ (c '' {p | p.2 < 1})ᶜ := fun b hb =>
    (hT' hb).imp (fun ⟨m, _, h⟩ => ⟨m, h⟩) fun h => ⟨hb, h⟩
  -- the map between
  obtain ⟨h₁, hi₁, hj₁⟩ := HQFT.Model.exists_continuousMap_sumElim hi hj hij (h'.comp i) g
    fun a b e => by
      obtain ⟨m, -, rfl⟩ := hm a b e
      exact (congrArg h' e).trans (hg m).symm
  have hi₁ : h₁.comp i = h'.comp i := ContinuousMap.ext hi₁
  have hj₁ : h₁.comp j = g := ContinuousMap.ext hj₁
  let E' : g.HomotopyRel (h'.comp j) T' := ⟨E.toHomotopy, fun t b hb => E.eq_fst t (hE hb)⟩
  refine (homotopicRel_of_agree hi hj hij (F.cast rfl hi₁.symm) (L'.cast rfl hj₁.symm)
    fun t a b e => ?_).trans (homotopicRel_of_agree hi hj hij
      ((ContinuousMap.HomotopyRel.refl (h'.comp i) T).cast hi₁.symm rfl) (E'.cast hj₁.symm rfl)
        fun t a b e => ?_)
  · obtain ⟨m, rfl, rfl⟩ := hm a b e
    exact (hL t m).symm
  · obtain ⟨m, -, rfl⟩ := hm a b e
    exact ((congrArg h' e).trans (hg m).symm).trans (E.eq_fst t (.inl ⟨m, rfl⟩)).symm

end Pieces

/-- An end of a 3-manifold has a collar off a closed set `K`.  It contains no other point of the
boundary and no point of a component that does not meet the end. -/
theorem exists_collar_end {N : Type*} [TopologicalSpace N] [CompactSpace N]
    [TopologicalSpace.MetrizableSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
    (W : HQFT.Cobordism.{0} 2) {c : EuclideanHalfSpace 1 × N → W.W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hci : Function.Injective c)
    {i : N → W.W} (hi : ∀ m, c (halfLineMk 0, m) = i m) {K : Set W.W} (hK : IsClosed K) :
    ∃ c' : {m // i m ∉ K} × I → ↥Kᶜ, IsClosedEmbedding c' ∧ IsOpen (c' '' {p | p.2 < 1}) ∧
      (∀ m, c' (m, 0) = ⟨i m, m.2⟩) ∧ ∀ p, (c' p : W.W) ∉ range i →
        (c' p : W.W) ∉ (𝓡∂ (2 + 1)).boundary W.W ∧
          ¬Disjoint (connectedComponent (c' p : W.W)) (range i) := by
  obtain rfl : i = fun m => c (halfLineMk 0, m) := funext fun m => (hi m).symm
  have hcc : Continuous c := hc.contMDiff.continuous
  have := continuous_halfLineMk
  have hmk : ∀ r r' : I, halfLineMk r = halfLineMk r' → r = r' := fun r r' h => by
    have h := congrArg halfLineCoord h
    rw [halfLineCoord_mk_of_nonneg r.2.1, halfLineCoord_mk_of_nonneg r'.2.1] at h
    exact Subtype.ext h
  -- the points of the collar on the boundary are those of the end
  have hb : ∀ (r : I) m, c (halfLineMk r, m) ∈ (𝓡∂ (2 + 1)).boundary W.W → r = 0 := fun r m h => by
    have h : (halfLineMk r, m) ∈ ((𝓡∂ 1).prod (𝓡 2)).boundary (EuclideanHalfSpace 1 × N) :=
      (hc.preimage_boundary (by simp)).subset h
    rw [ModelWithCorners.boundary_of_boundaryless_right] at h
    have h := (mem_boundary_euclideanHalfSpace_iff _).1 h.1
    exact hmk r 0 (halfLine_ext (h.trans (by simp)))
  let c₀ : N × I → W.W := fun p => c (halfLineMk p.2, p.1)
  have hc₀ : Continuous c₀ := by fun_prop
  obtain ⟨c', hc', ho', hc'₀, hc'r⟩ := exists_collar_off (c := c₀) hc₀ (fun p q h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hci h)
    exact Prod.ext h₂ (hmk _ _ h₁)) (fun U hU hUo => by
    have hV : IsOpen {p : EuclideanHalfSpace 1 × N | halfLineCoord p.1 < 1 ∧
        (p.2, projIcc 0 1 zero_le_one (halfLineCoord p.1)) ∈ U} := by
      have hf := continuous_halfLineCoord.comp (continuous_fst (Y := N))
      exact (isOpen_lt hf continuous_const).inter
        (hUo.preimage (continuous_snd.prodMk (continuous_projIcc.comp hf)))
    convert hc.isOpenMap _ hV using 1
    ext w
    constructor
    · rintro ⟨⟨m, r⟩, hp, rfl⟩
      have hr := halfLineCoord_mk_of_nonneg r.2.1
      refine ⟨_, ⟨hr.trans_lt (hU hp), ?_⟩, rfl⟩
      show (m, projIcc 0 1 zero_le_one (halfLineCoord (halfLineMk r))) ∈ U
      rwa [hr, projIcc_val]
    · rintro ⟨⟨h, m⟩, ⟨hh, hp⟩, rfl⟩
      refine ⟨_, hp, congrArg (fun h => c (h, m)) ?_⟩
      show halfLineMk (projIcc 0 1 zero_le_one (halfLineCoord h)) = h
      rw [projIcc_of_mem _ ⟨halfLineCoord_nonneg h, hh.le⟩, halfLineMk_coord]) hK
  refine ⟨c', hc', ho', fun m => Subtype.ext (hc'₀ m), fun p h => ?_⟩
  obtain ⟨r, hr⟩ := hc'r p
  refine ⟨fun hp => ?_, fun hd => disjoint_left.1 hd (IsPreconnected.subset_connectedComponent
    (isPreconnected_range (f := fun s : I => c₀ (p.1, s * r)) (by fun_prop)) ⟨1, ?_⟩ ⟨0, rfl⟩)
    ⟨p.1, ?_⟩⟩
  · rw [hr] at h hp
    obtain rfl := hb r p.1 hp
    exact h ⟨p.1, rfl⟩
  · rw [hr]
    exact congrArg (fun r => c₀ (p.1, r)) (one_mul r)
  · exact congrArg (fun r => c₀ (p.1, r)) (zero_mul r).symm


variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q : ColouredCobordism L N}

/-- The points of the graphs of both parts of a composite. -/
def bothGraphs (K : P.Composite R Q) : Set Q.space.W :=
  K.j₀ '' P.graph.support ∪ K.j₁ '' R.graph.support

/-- The base points of both parts of a composite. -/
def bothPoints (K : P.Composite R Q) : Set Q.space.W :=
  K.j₀ '' (boundaryPoints P.space ∪ P.points) ∪ K.j₁ '' (boundaryPoints R.space ∪ R.points)

/-- Both parts meet in the surface between them. -/
theorem exists_toFun_eq (K : P.Composite R Q) {p : P.space.W} {q : R.space.W}
    (h : K.j₀ p = K.j₁ q) : ∃ m, P.target.toFun m = p ∧ R.source.toFun m = q := by
  obtain ⟨m, rfl, rfl⟩ := ColouredXGraph.exists_eq_of_gluing K.toManifoldGluing h
  exact ⟨P.target.toDiffeomorph.symm m,
    congrArg P.space.incl₁ (P.target.toDiffeomorph.apply_symm_apply m), rfl⟩

/-- The graphs of both parts have the same points in this surface, its marked points. -/
theorem mem_support_iff (K : P.Composite R Q) {p : P.space.W} {q : R.space.W}
    (h : K.j₀ p = K.j₁ q) : p ∈ P.graph.support ↔ q ∈ R.graph.support := by
  obtain ⟨m, rfl, rfl⟩ := exists_toFun_eq K h
  exact (P.target.mem_marks m).trans (R.source.mem_marks m).symm

/-- **Maps that are homotopic on both parts of a composite.**  Over a space of type `K(G, 1)`, maps
off the graphs of both parts whose restrictions to the parts are homotopic, relative to the base
points, are homotopic relative to the base points of both parts. -/
theorem homotopicRel_of_parts (hX : IsEilenbergMacLaneOneB G X) (K : P.Composite R Q)
    {h h' : C(↥(bothGraphs K)ᶜ, X)} {g g' : C(↥P.graph.supportᶜ, X)}
    {r r' : C(↥R.graph.supportᶜ, X)}
    (hg : ∀ (w : ↥(bothGraphs K)ᶜ) (v : ↥P.graph.supportᶜ),
      (w : Q.space.W) = K.j₀ (v : P.space.W) → h w = g v ∧ h' w = g' v)
    (hr : ∀ (w : ↥(bothGraphs K)ᶜ) (v : ↥R.graph.supportᶜ),
      (w : Q.space.W) = K.j₁ (v : R.space.W) → h w = r v ∧ h' w = r' v)
    (hG : g.HomotopicRel g' (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points)))
    (hR : r.HomotopicRel r' (Subtype.val ⁻¹' (boundaryPoints R.space ∪ R.points))) :
    h.HomotopicRel h' (Subtype.val ⁻¹' bothPoints K) := by
  have hj₀ := K.isClosedEmbedding₀
  have hj₁ := K.isClosedEmbedding₁
  have h₀ : K.j₀ ⁻¹' (bothGraphs K)ᶜ = P.graph.supportᶜ := by
    ext p
    refine not_congr ⟨?_, fun h => .inl ⟨p, h, rfl⟩⟩
    rintro (⟨p', hp, e⟩ | ⟨q, hq, e⟩)
    exacts [hj₀.injective e ▸ hp, (mem_support_iff K e.symm).2 hq]
  have h₁ : K.j₁ ⁻¹' (bothGraphs K)ᶜ = R.graph.supportᶜ := by
    ext q
    refine not_congr ⟨?_, fun h => .inr ⟨q, h, rfl⟩⟩
    rintro (⟨p, hp, e⟩ | ⟨q', hq, e⟩)
    exacts [(mem_support_iff K e).1 hp, hj₁.injective e ▸ hq]
  -- the complements of the graphs in both parts
  let i : C(↥P.graph.supportᶜ, ↥(bothGraphs K)ᶜ) :=
    ⟨fun v => ⟨K.j₀ (v : P.space.W), h₀.symm.subset v.2⟩,
      (hj₀.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let j : C(↥R.graph.supportᶜ, ↥(bothGraphs K)ᶜ) :=
    ⟨fun v => ⟨K.j₁ (v : R.space.W), h₁.symm.subset v.2⟩,
      (hj₁.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hi : IsClosedEmbedding i :=
    (hj₀.restrictPreimage (bothGraphs K)ᶜ).comp (Homeomorph.setCongr h₀.symm).isClosedEmbedding
  have hj : IsClosedEmbedding j :=
    (hj₁.restrictPreimage (bothGraphs K)ᶜ).comp (Homeomorph.setCongr h₁.symm).isClosedEmbedding
  have hij : range i ∪ range j = univ := eq_univ_of_forall fun ⟨w, hw⟩ => by
    rcases (K.range_union.symm ▸ mem_univ w : w ∈ range K.j₀ ∪ range K.j₁) with ⟨p, rfl⟩ | ⟨q, rfl⟩
    exacts [.inl ⟨⟨p, h₀.subset hw⟩, rfl⟩, .inr ⟨⟨q, h₁.subset hw⟩, rfl⟩]
  obtain rfl : h.comp i = g := ContinuousMap.ext fun v => (hg (i v) v rfl).1
  obtain rfl : h'.comp i = g' := ContinuousMap.ext fun v => (hg (i v) v rfl).2
  obtain rfl : h.comp j = r := ContinuousMap.ext fun v => (hr (j v) v rfl).1
  obtain rfl : h'.comp j = r' := ContinuousMap.ext fun v => (hr (j v) v rfl).2
  -- the surface between the parts, off its marked points
  let e : M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ R.space.base₀.M := R.source.toDiffeomorph
  have he : ∀ n, R.source.toFun (e.symm n) = R.space.incl₀ n := fun n =>
    congrArg R.space.incl₀ (e.apply_symm_apply n)
  have hA : ∀ n, R.space.incl₀ n ∈ R.graph.support ↔ e.symm n ∈ M.marks := fun n =>
    he n ▸ R.source.mem_marks (e.symm n)
  have hs : ∀ n, K.j₀ (P.target.toFun (e.symm n)) = K.j₁ (R.space.incl₀ n) := fun n =>
    he n ▸ K.glue_apply (e.symm n)
  have hb : ∀ n ∈ R.space.base₀.basepoints, e.symm n ∈ M.basepoints := fun n hn => by
    obtain ⟨m, hm, rfl⟩ := R.source.image_basepoints.symm.subset hn
    exact (congrArg (· ∈ M.basepoints) (e.symm_apply_apply m)).mpr hm
  have := Manifold.metrizableSpace (𝓡 2) R.space.base₀.M
  obtain ⟨c, hc, hci, hc₀⟩ : ∃ c : EuclideanHalfSpace 1 × R.space.base₀.M → R.space.W,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c ∧ Function.Injective c ∧
        ∀ m, c (halfLineMk 0, m) = R.space.incl₀ m := R.bare.exists_baseCollar₀
  obtain ⟨c', hc', ho, hc'₀, hc'b⟩ :=
    exists_collar_end R.space hc hci hc₀ R.graph.isClosed_support
  let s : C({n // R.space.incl₀ n ∉ R.graph.support}, ↥P.graph.supportᶜ) :=
    ⟨fun n => ⟨P.target.toFun (e.symm n.1), fun h => n.2 ((mem_support_iff K (hs n.1)).1 h)⟩,
      (P.space.isClosedEmbedding₁.continuous.comp (P.target.toDiffeomorph.continuous.comp
        (e.symm.continuous.comp continuous_subtype_val))).subtype_mk _⟩
  have hm : ∀ a b, i a = j b → ∃ n, s n = a ∧ c' (n, 0) = b := fun a b h => by
    obtain ⟨m, ha, hb⟩ := exists_toFun_eq K (congrArg Subtype.val h)
    refine ⟨⟨e m, fun h => b.2 (hb ▸ h)⟩, Subtype.ext ?_, (hc'₀ _).trans (Subtype.ext hb)⟩
    exact (congrArg P.target.toFun (e.symm_apply_apply m)).trans ha
  -- no base point of the second part is in the collar, but for those of the surface
  have hT : ∀ p, (c' p : R.space.W) ∈ boundaryPoints R.space ∪ R.points →
      ∃ n ∈ R.space.base₀.basepoints, R.space.incl₀ n = c' p := by
    rintro p ((h | ⟨n, -, h⟩) | h)
    · exact h
    · exact ((hc'b p (h ▸ disjoint_right.1 R.space.disjoint_range ⟨n, rfl⟩)).1
        (R.space.range_union.subset (.inr ⟨n, h⟩))).elim
    · have hd := GGraph.disjoint_points h (subset_union_left.trans R.space.range_union.subset)
      exact ((hc'b p hd.1).2 hd.2).elim
  obtain ⟨F⟩ := homotopicRel_of_pieces hi hj hij hc' ho (s := s)
    (fun n => (Subtype.ext (hs n)).trans (congrArg j (hc'₀ n).symm)) hm
    (U := Subtype.val ⁻¹' R.space.base₀.basepoints)
    (fun n hn => .inl (.inr ⟨_, P.target.image_basepoints.subset ⟨_, hb n hn, rfl⟩, rfl⟩))
    (fun n hn => (hc'₀ n).symm ▸ .inl (.inl ⟨n, hn, rfl⟩)) (fun v hv => by
      by_cases h : v ∈ c' '' {p | p.2 < 1}
      · obtain ⟨p, -, rfl⟩ := h
        obtain ⟨n, hn, h⟩ := hT p hv
        exact .inl ⟨⟨n, fun hs => (c' p).2 (h ▸ hs)⟩, hn, (hc'₀ _).trans (Subtype.ext h)⟩
      · exact .inr h)
    (fun _ => exists_square_refl_off hX le_rfl R.space.base₀
      ((M.finite_marks.preimage e.symm.injective.injOn).subset fun n => (hA n).1)
      (disjoint_left.2 fun n hn h => disjoint_left.1 M.disjoint_marks ((hA n).1 hn) (hb n h)))
    hG hR
  refine ⟨⟨F.toHomotopy, fun t w hw => F.eq_fst t ?_⟩⟩
  rcases hw with ⟨p, hp, h⟩ | ⟨q, hq, h⟩
  exacts [.inl ⟨⟨p, fun hs => w.2 (.inl ⟨p, hs, h⟩)⟩, hp, Subtype.ext h⟩,
    .inr ⟨⟨q, fun hs => w.2 (.inr ⟨q, hs, h⟩)⟩, hq, Subtype.ext h⟩]

end Supplements.GraphHQFT
