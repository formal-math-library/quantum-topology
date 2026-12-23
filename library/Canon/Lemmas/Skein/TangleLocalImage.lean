/-
The image of a stated tangle under a map that is an embedding near the tangle, and the stated
tangles of a glued surface that do not meet the glued edge.
-/
import Canon.Lemmas.Skein.MullerEmbedding
import Canon.Lemmas.Skein.TangleStates
import Canon.Lemmas.Skein.TangleGluingUnique
import Canon.Skein.TangleGluing

/-!
# Images of stated tangles under maps that are embeddings near the tangle

A smooth orientation preserving map `j : S → S'` between surfaces need not be injective, nor
send the boundary to the boundary: the map that glues two boundary edges of a surface is such a
map.  It still carries the stated tangles that stay away from the places where it fails to be an
embedding of marked surfaces to stated tangles of `S'`.

For the map `j : S₁ → S` that glues two boundary components of a surface, a stated tangle of `S₁`
that does not lie over the points glued to other points is the only stated tangle that its image
is cut into.

## Main results

* `Skein.StatedTangle.exists_image_of_injOn`: the image of a stated tangle whose bands lie over
  a set on which `j` is injective and keeps the boundary.
* `Skein.StatedTangle.isSelfGluing_of_image`, `Skein.StatedTangle.eq_of_isSelfGluing_image`: the
  image of a stated tangle that lies over points glued to no other point is cut into that tangle
  and into no other one.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

section Image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H S'] [IsManifold I ∞ S']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I S'} {j : S → S'} {V : Set S}

/-- A smooth orientation preserving map `j : S → S'` which, on a set `V`, is injective, sends
boundary points to boundary points and does not join two components of the boundary, carries a
boundary tangle of `S` whose bands lie over `V` to a boundary tangle of `S'`. -/
theorem IsTangleParam.comp_of_injOn (hj : ContMDiff I I ∞ j) (ho : o.Preserves o' j)
    (hinj : InjOn j V) (hbd : ∀ x ∈ V, x ∈ I.boundary S → j x ∈ I.boundary S')
    (hcomp : ∀ x ∈ V, ∀ y ∈ V, x ∈ I.boundary S → y ∈ I.boundary S →
      connectedComponentIn (I.boundary S') (j x) = connectedComponentIn (I.boundary S') (j y) →
        connectedComponentIn (I.boundary S) x = connectedComponentIn (I.boundary S) y)
    {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hc : IsTangleParam I (I.boundary S) c a) (hV : ∀ p ∈ bandSystemSet c a, p.1 ∈ V) :
    IsTangleParam I (I.boundary S') (fun i => Prod.map j (id : ℝ → ℝ) ∘ c i)
      (fun k => Prod.map j (id : ℝ → ℝ) ∘ a k) := by
  have hΦ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map j (id : ℝ → ℝ)) :=
    hj.prodMap contMDiff_id
  have hoΦ : (thickenedOrientation o).Preserves (thickenedOrientation o')
      (Prod.map j (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap ho
      (fun x => Manifold.Orientation.preservesAt_id _ x)
      (hj.mdifferentiable (by simp)) mdifferentiable_id
  have hinjΦ : InjOn (Prod.map j (id : ℝ → ℝ)) (bandSystemSet c a) := by
    intro p hp q hq hpq
    have h1 : j p.1 = j q.1 := congrArg (fun z : S' × ℝ => z.1) hpq
    have h2 : p.2 = q.2 := congrArg (fun z : S' × ℝ => z.2) hpq
    exact Prod.ext (hinj (hV p hp) (hV q hq) h1) h2
  have hbdΦ : ∀ p ∈ bandSystemSet c a,
      (Prod.map j (id : ℝ → ℝ) p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S' × ℝ) ↔
        p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) := by
    intro p hp
    rw [TangleStack.mem_boundary_prod_real_iff, TangleStack.mem_boundary_prod_real_iff]
    refine ⟨fun hx => ?_, hbd p.1 (hV p hp)⟩
    by_contra hx'
    have h1 : I.IsInteriorPoint p.1 := by
      rw [← ModelWithCorners.compl_interior] at hx'
      exact not_not.1 hx'
    have h2 : I.IsInteriorPoint (j p.1) := isInteriorPoint_of_preserves hj ho h1
    have hx2 : j p.1 ∈ I.boundary S' := hx
    rw [← ModelWithCorners.compl_interior] at hx2
    exact hx2 h2
  have hcs : bandSet c ⊆ bandSystemSet c a := subset_union_left
  have has : arcBandSet a ⊆ bandSystemSet c a := subset_union_right
  have hmem : ∀ k, ∀ p ∈ bandRect, a k p ∈ bandSystemSet c a := fun k p hp =>
    has (mem_iUnion.2 ⟨k, p, hp, rfl⟩)
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, hends, hmono, hheight⟩ := hc
  refine ⟨⟨?_, fun k => hΦ.comp_contMDiffOn (h2 k), fun k p hp => ?_,
    fun k k' p hp p' hp' heq => h4 k k' p hp p' hp' (hinjΦ (hmem k p hp) (hmem k' p' hp') heq),
    fun k p hp => (hbdΦ _ (hmem k p hp)).trans (h5 k p hp), ?_⟩,
    fun k t ht s hs => ?_, fun k t ht => hmono k t ht, ?_⟩
  · exact h1.comp_of_injOn hΦ (hinjΦ.mono hcs)
      (fun x _ => injective_mfderiv_of_preserves hoΦ x)
      (fun x hx => isInteriorPoint_of_preserves hΦ hoΦ
        (HalfPlaneBand.bandSet_subset_interior h1 hx))
  · have hd : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map j (id : ℝ → ℝ))
        (a k p) := hΦ.mdifferentiableAt (by simp)
    rw [mfderiv_comp_mfderivWithin p hd (((h2 k).mdifferentiableOn (by simp)) p hp)
      (TangleStack.uniqueMDiffOn_bandRect p hp)]
    exact (injective_mfderiv_of_preserves hoΦ _).comp (h3 k p hp)
  · rw [TangleStack.bandSet_comp, TangleStack.arcBandSet_comp, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hxy' : y = x := hinjΦ (has hy) (hcs hx) hxy
    exact Set.disjoint_left.1 h6 hx (hxy' ▸ hy)
  · have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with rfl | rfl <;> simp
    have h2' := hends k t ht s hs
    exact ⟨hbd _ (hV _ (hmem k (t, s) ⟨ht', hs⟩)) h2'.1, congrArg j h2'.2⟩
  · rw [TangleStack.bandSystemSet_comp]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpb hqb hpq hh
    have hpb' := (hbdΦ p hp).1 hpb
    have hqb' := (hbdΦ q hq).1 hqb
    have hp1 : p.1 ∈ I.boundary S := TangleStack.mem_boundary_prod_real_iff.1 hpb'
    have hq1 : q.1 ∈ I.boundary S := TangleStack.mem_boundary_prod_real_iff.1 hqb'
    rw [hheight p hp q hq hpb' hqb' (hcomp p.1 (hV p hp) q.1 (hV q hq) hp1 hq1 hpq) hh]

/-- **The image of a stated tangle under a map that is an embedding near it.**  Let `j : S → S'`
be a smooth orientation preserving map which, on a set `V`, is injective, sends boundary points
to boundary points and does not join two components of the boundary.  A stated tangle of `S`
whose bands lie over `V` has an image: the stated tangle of `S'` whose bands and labelled ends
are the images of its bands and labelled ends under `(x, t) ↦ (j x, t)`. -/
theorem StatedTangle.exists_image_of_injOn {L : Type*} (hj : ContMDiff I I ∞ j)
    (ho : o.Preserves o' j) (hinj : InjOn j V)
    (hbd : ∀ x ∈ V, x ∈ I.boundary S → j x ∈ I.boundary S')
    (hcomp : ∀ x ∈ V, ∀ y ∈ V, x ∈ I.boundary S → y ∈ I.boundary S →
      connectedComponentIn (I.boundary S') (j x) = connectedComponentIn (I.boundary S') (j y) →
        connectedComponentIn (I.boundary S) x = connectedComponentIn (I.boundary S) y)
    (T : StatedTangle I (I.boundary S) L) (hT : ∀ p ∈ T.1.1, p.1 ∈ V) :
    ∃ T' : StatedTangle I (I.boundary S') L,
      T'.1.1 = Prod.map j (id : ℝ → ℝ) '' T.1.1 ∧
        ∀ l, T'.1.2 l = Prod.map j (id : ℝ → ℝ) '' T.1.2 l := by
  obtain ⟨n, m, c, a, σ, hc, hB, he⟩ := T.2
  have hV : ∀ p ∈ bandSystemSet c a, p.1 ∈ V := fun p hp => hT p (hB ▸ hp)
  refine ⟨⟨(Prod.map j (id : ℝ → ℝ) '' T.1.1, fun l => Prod.map j (id : ℝ → ℝ) '' T.1.2 l),
    n, m, fun i => Prod.map j (id : ℝ → ℝ) ∘ c i, fun k => Prod.map j (id : ℝ → ℝ) ∘ a k, σ,
    IsTangleParam.comp_of_injOn hj ho hinj hbd hcomp hc hV, ?_, ?_⟩, rfl, fun _ => rfl⟩
  · rw [TangleStack.bandSystemSet_comp, hB]
  · funext l
    rw [TangleStack.bandEnds_comp, he]

end Image

section SelfGluing

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S₁ : Type u} [TopologicalSpace S] [ChartedSpace H S]
  [TopologicalSpace S₁] [ChartedSpace H S₁] {L : Type*} {j : S₁ → S} {V : Set S₁}

/-- A stated tangle of a surface `S₁` whose bands lie over points that the gluing map
`j : S₁ → S` identifies with no other point, and whose image is a stated tangle `T` of the glued
surface, is `T` cut open. -/
theorem StatedTangle.isSelfGluing_of_image (hj : IsBoundarySelfGluing I j)
    (hV : ∀ x ∈ V, ∀ y, j y = j x → y = x)
    {T₁ : StatedTangle I (I.boundary S₁) L} (hT : ∀ p ∈ T₁.1.1, p.1 ∈ V)
    {T : StatedTangle I (I.boundary S) L} (h1 : T.1.1 = Prod.map j (id : ℝ → ℝ) '' T₁.1.1)
    (h2 : ∀ l, T.1.2 l = Prod.map j (id : ℝ → ℝ) '' T₁.1.2 l) : T.IsSelfGluing j T₁ := by
  have hends : ∀ l, ∀ p ∈ T₁.1.2 l, p.1 ∈ V := fun l p hp =>
    hT p (T₁.ends_subset_inter_boundary l hp).1
  refine ⟨hj, ?_, fun l p _ => ⟨fun hp => ?_, fun hp => ?_⟩, fun l p p' hpp hh => ?_⟩
  · ext p
    rw [h1]
    constructor
    · intro hp
      exact ⟨p, hp, rfl⟩
    · rintro ⟨q, hq, hqp⟩
      have e1 : j q.1 = j p.1 := congrArg (fun z : S × ℝ => z.1) hqp
      have e2 : q.2 = p.2 := congrArg (fun z : S × ℝ => z.2) hqp
      have : p = q := Prod.ext (hV q.1 (hT q hq) p.1 e1.symm) e2.symm
      rw [this]
      exact hq
  · rw [h2]
    exact ⟨p, hp, rfl⟩
  · rw [h2] at hp
    obtain ⟨q, hq, hqp⟩ := hp
    have e1 : j q.1 = j p.1 := congrArg (fun z : S × ℝ => z.1) hqp
    have e2 : q.2 = p.2 := congrArg (fun z : S × ℝ => z.2) hqp
    have : p = q := Prod.ext (hV q.1 (hends l q hq) p.1 e1.symm) e2.symm
    rw [this]
    exact hq
  · constructor
    · intro hp
      have : p' = p := Prod.ext (hV p.1 (hends l p hp) p'.1 hpp.symm) hh.symm
      rw [this]
      exact hp
    · intro hp'
      have : p = p' := Prod.ext (hV p'.1 (hends l p' hp') p.1 hpp) hh
      rw [this]
      exact hp'

/-- The image `T` of a stated tangle `T₁` whose bands lie over points that the gluing map
`j : S₁ → S` identifies with no other point, and sends to the boundary when they are boundary
points, is cut open in one way only: every stated tangle that is `T` cut open is `T₁`. -/
theorem StatedTangle.eq_of_isSelfGluing_image (hV : ∀ x ∈ V, ∀ y, j y = j x → y = x)
    (hbd : ∀ x ∈ V, x ∈ I.boundary S₁ → j x ∈ I.boundary S)
    {T₁ : StatedTangle I (I.boundary S₁) L} (hT : ∀ p ∈ T₁.1.1, p.1 ∈ V)
    {T : StatedTangle I (I.boundary S) L} (h1 : T.1.1 = Prod.map j (id : ℝ → ℝ) '' T₁.1.1)
    (h2 : ∀ l, T.1.2 l = Prod.map j (id : ℝ → ℝ) '' T₁.1.2 l)
    {T₁' : StatedTangle I (I.boundary S₁) L} (h : T.IsSelfGluing j T₁') : T₁' = T₁ := by
  obtain ⟨-, hB, hl, -⟩ := h
  have hbands : T₁'.1.1 = T₁.1.1 := by
    rw [hB, h1]
    ext p
    constructor
    · rintro ⟨q, hq, hqp⟩
      have e1 : j q.1 = j p.1 := congrArg (fun z : S × ℝ => z.1) hqp
      have e2 : q.2 = p.2 := congrArg (fun z : S × ℝ => z.2) hqp
      have : p = q := Prod.ext (hV q.1 (hT q hq) p.1 e1.symm) e2.symm
      rw [this]
      exact hq
    · intro hp
      exact ⟨p, hp, rfl⟩
  refine Subtype.ext (Prod.ext hbands (funext fun l => ?_))
  ext p
  constructor
  · intro hp
    have hp1 : p ∈ T₁.1.1 := hbands ▸ (T₁'.ends_subset_inter_boundary l hp).1
    have hpb : p.1 ∈ I.boundary S₁ := T₁'.fst_mem_of_mem_ends hp
    have hjb : j p.1 ∈ I.boundary S := hbd p.1 (hT p hp1) hpb
    have hm : (j p.1, p.2) ∈ T.1.2 l := (hl l p hjb).1 hp
    rw [h2] at hm
    obtain ⟨q, hq, hqp⟩ := hm
    have e1 : j q.1 = j p.1 := congrArg (fun z : S × ℝ => z.1) hqp
    have e2 : q.2 = p.2 := congrArg (fun z : S × ℝ => z.2) hqp
    have : q = p := Prod.ext ((hV p.1 (hT p hp1) q.1 e1)) e2
    rw [← this]
    exact hq
  · intro hp
    have hp1 : p ∈ T₁.1.1 := (T₁.ends_subset_inter_boundary l hp).1
    have hpb : p.1 ∈ I.boundary S₁ := T₁.fst_mem_of_mem_ends hp
    have hjb : j p.1 ∈ I.boundary S := hbd p.1 (hT p hp1) hpb
    refine (hl l p hjb).2 ?_
    rw [h2]
    exact ⟨p, hp, rfl⟩

end SelfGluing

end Skein
