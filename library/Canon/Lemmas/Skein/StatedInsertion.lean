/-
Inserting the stated tangles of one surface next to a fixed stated tangle of another surface.
-/
import Canon.Lemmas.Skein.ReturnArcImage
import Canon.Lemmas.Skein.BallCompress
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Lemmas.Skein.PuncturedHalfPlane
import Canon.Lemmas.Skein.StackAbove
import Canon.Lemmas.Skein.StatedStack
import Canon.Lemmas.Skein.TangleSkeinStack

/-!
# Inserting stated tangles next to a fixed tangle

Let `j : S → S'` be an embedding of surfaces with boundary, `g` a change of heights and `U` a
stated tangle of `S'` that does not meet the image of `(x, t) ↦ (j x, g t)` and has no end, over
a boundary component met by `j`, at a height between two values of `g`.  Then every stated tangle
`A` of `S` can be *inserted* next to `U`: the union of the image of `A` with `U` is a stated
tangle of `S'`.  Insertion respects isotopy and the defining relations of the stated skein
module, so it induces a linear map of stated skein modules.  Every identity of the stated skein
module of the half-plane therefore holds next to an arbitrary tangle, at every boundary point of
every surface.

As an application the value `-q^(-5/2)` of the trivial arc with the states `-` and `+`, proved in
the half-plane, holds for a trivial arc next to an arbitrary stated tangle: Lê's identity (17) in
its local form.

## Main definitions and statements

* `Skein.IsInsertionRoom j g U`: the set `U` leaves room for insertion along `j` and `g`.
* `Skein.StatedTangle.insert`: the stated tangle `A` inserted next to `U`.
* `Skein.StatedTangle.IsotopicB.insert`, `Skein.StatedTangle.IsSkeinTriple.insert`,
  `Skein.StatedTangle.IsTrivialLoopUnion.insert`, `Skein.StatedTangle.IsTrivialArcUnion.insert`,
  `Skein.StatedTangle.IsStateExchange.insert`: insertion respects isotopy and the relations.
* `Skein.StatedSkein.exists_linearMap_insert`: the linear map of stated skein modules.
* `Skein.scaledCompress`, `Skein.halfDiscCompress`: compressions of the line into an interval
  and of the half-plane into the standard half-disc, the identity on a smaller interval and on a
  smaller half-disc.
* `Skein.StatedTangle.exists_pos_forall_notMem_Icc`: the ends of a stated tangle leave room
  around an interval of heights that contains none of them.
* `Skein.StatedSkein.mk_trivialArc_neg_pos`: a trivial arc with the states `-` and `+` next to
  an arbitrary stated tangle has the value `-r⁻⁵`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The image of a set under a chart and a change of heights, followed by `(x, t) ↦ (j x, g t)`,
is its image under the composed chart and the composed change of heights. -/
theorem image_prodMap_comp_comp {X Y Z : Type*} (j : Y → Z) (g : ℝ → ℝ) (ψ : X → Y) (f : ℝ → ℝ)
    (A : Set (X × ℝ)) :
    Prod.map (j ∘ ψ) (g ∘ f) '' A = Prod.map j g '' (Prod.map ψ f '' A) := by
  rw [image_image]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {j : S → S'} {g : ℝ → ℝ}

variable (I I') in
/-- The subset `U` of the thickened surface `S' × ℝ` *leaves room for insertion* along the map
`j : S → S'` and the change of heights `g`: it does not meet the image of `(x, t) ↦ (j x, g t)`,
and a boundary point of `U` over the boundary component of a point `j x`, with `x` a boundary
point of `S`, has no height between two values of `g`. -/
structure IsInsertionRoom (j : S → S') (g : ℝ → ℝ) (U : Set (S' × ℝ)) : Prop where
  disjoint : Disjoint (range (Prod.map j g)) U
  ends : ∀ q ∈ U, q.1 ∈ I'.boundary S' → ∀ x ∈ I.boundary S,
    connectedComponentIn (I'.boundary S') (j x) = connectedComponentIn (I'.boundary S') q.1 →
    ∀ t t', ¬(g t ≤ q.2 ∧ q.2 ≤ g t')

namespace IsInsertionRoom

variable {U : Set (S' × ℝ)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [FiniteDimensional ℝ E'] [IsManifold I' ∞ S'] in
/-- The image of a set under `(x, t) ↦ (j x, g t)` does not meet a set that leaves room. -/
theorem inter_image (hU : IsInsertionRoom I I' j g U) (A : Set (S × ℝ)) :
    U ∩ Prod.map j g '' A = ∅ :=
  eq_empty_of_forall_notMem fun _ hq =>
    disjoint_left.1 hU.disjoint (image_subset_range _ _ hq.2) hq.1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [FiniteDimensional ℝ E'] [IsManifold I' ∞ S'] in
/-- The part of an inserted set inside the image of a set. -/
theorem union_inter_image (hU : IsInsertionRoom I I' j g U)
    (hinj : Function.Injective (Prod.map j g)) (A B : Set (S × ℝ)) :
    (Prod.map j g '' A ∪ U) ∩ Prod.map j g '' B = Prod.map j g '' (A ∩ B) := by
  rw [union_inter_distrib_right, hU.inter_image, union_empty, image_inter hinj]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [FiniteDimensional ℝ E'] [IsManifold I' ∞ S'] in
/-- The part of an inserted set outside the image of a set. -/
theorem union_diff_image (hU : IsInsertionRoom I I' j g U)
    (hinj : Function.Injective (Prod.map j g)) (A B : Set (S × ℝ)) :
    (Prod.map j g '' A ∪ U) \ Prod.map j g '' B = Prod.map j g '' (A \ B) ∪ U := by
  rw [union_sdiff_distrib, image_sdiff hinj,
    sdiff_eq_left.2 (disjoint_iff_inter_eq_empty.2 (hU.inter_image B))]

end IsInsertionRoom

/-! ### The thickened map -/

namespace IsMarkedEmbedding

variable (h : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary S') j)
  (hg : ContDiff ℝ ∞ g) (hd : ∀ t, 0 < deriv g t)

include h hd in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The map `(x, t) ↦ (j x, g t)` given by an embedding of marked surfaces and a change of
heights is injective. -/
theorem injective_prodMap_height : Function.Injective (Prod.map j g) :=
  h.injective.prodMap (strictMono_of_deriv_pos hd).injective

include h in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The map `(x, t) ↦ (j x, g t)` sends a point to a boundary point exactly when the point is a
boundary point. -/
theorem prodMap_height_mem_boundary_iff {p : S × ℝ} :
    Prod.map j g p ∈ (I'.prod 𝓘(ℝ, ℝ)).boundary (S' × ℝ) ↔
      p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  rw [TangleStack.mem_boundary_prod_real_iff, TangleStack.mem_boundary_prod_real_iff]
  exact h.mem_boundary_iff

variable {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S' × ℝ} {a' : Fin m' → ℝ × ℝ → S' × ℝ}

include h hg hd in
/-- An embedding of marked surfaces followed by a change of heights carries a boundary tangle to
a boundary tangle. -/
theorem isTangleParam_height (hc : IsTangleParam I (I.boundary S) c a) :
    IsTangleParam I' (I'.boundary S') (fun i => Prod.map j g ∘ c i)
      (fun k => Prod.map j g ∘ a k) :=
  TangleStack.isTangleParam_push (h.isTangleParam hc) hg hd

include h hg hd in
/-- A boundary tangle of `S`, carried to `S'` by an embedding of marked surfaces and a change of
heights, forms a boundary tangle together with a boundary tangle of `S'` that leaves room. -/
theorem isTangleParam_insert (hc : IsTangleParam I (I.boundary S) c a)
    (hc' : IsTangleParam I' (I'.boundary S') c' a')
    (hU : IsInsertionRoom I I' j g (bandSystemSet c' a')) :
    IsTangleParam I' (I'.boundary S') (Fin.append (fun i => Prod.map j g ∘ c i) c')
      (Fin.append (fun k => Prod.map j g ∘ a k) a') := by
  refine TangleStack.isTangleParam_append_of_ends (h.isTangleParam_height hg hd hc) hc' ?_ ?_
  · rw [TangleStack.bandSystemSet_comp]
    exact hU.disjoint.mono_left (image_subset_range _ _)
  · rw [TangleStack.bandSystemSet_comp]
    rintro _ ⟨p, -, rfl⟩ q hq hpb hqb hcomp
    have hp' : p.1 ∈ I.boundary S :=
      TangleStack.mem_boundary_prod_real_iff.1 (h.prodMap_height_mem_boundary_iff.1 hpb)
    intro e
    exact hU.ends q hq (TangleStack.mem_boundary_prod_real_iff.1 hqb) p.1 hp' hcomp p.2 p.2
      ⟨e.le, e.ge⟩

end IsMarkedEmbedding

/-! ### The inserted tangle -/

namespace StatedTangle

variable {L : Type*} (h : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary S') j)
  (hg : ContDiff ℝ ∞ g) (hd : ∀ t, 0 < deriv g t) (U : StatedTangle I' (I'.boundary S') L)
  (hU : IsInsertionRoom I I' j g U.1.1)

/-- The stated tangle `A` of the surface `S` *inserted* next to the stated tangle `U` of the
surface `S'`, along an embedding `j : S → S'` of surfaces with boundary and a change of heights
`g` for which `U` leaves room: the union of `U` with the image of `A` under
`(x, t) ↦ (j x, g t)`, the ends keeping their labels. -/
def insert (A : StatedTangle I (I.boundary S) L) : StatedTangle I' (I'.boundary S') L :=
  ⟨(Prod.map j g '' A.1.1 ∪ U.1.1, fun l => Prod.map j g '' A.1.2 l ∪ U.1.2 l), by
    obtain ⟨n, m, c, a, σ, hc, hB, he⟩ := A.2
    obtain ⟨n', m', c', a', σ', hc', hB', he'⟩ := U.2
    refine ⟨n + n', m + m', Fin.append (fun i => Prod.map j g ∘ c i) c',
      Fin.append (fun k => Prod.map j g ∘ a k) a', Fin.append σ σ',
      h.isTangleParam_insert hg hd hc hc' (hB' ▸ hU), ?_, ?_⟩
    · rw [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp, hB, hB']
    · funext l
      rw [TangleStack.bandEnds_append, TangleStack.bandEnds_comp, he, he']⟩

/-- The bands of an inserted tangle. -/
theorem insert_fst (A : StatedTangle I (I.boundary S) L) :
    (insert h hg hd U hU A).1.1 = Prod.map j g '' A.1.1 ∪ U.1.1 :=
  rfl

/-- The ends with a given label of an inserted tangle. -/
theorem insert_snd (A : StatedTangle I (I.boundary S) L) (l : L) :
    (insert h hg hd U hU A).1.2 l = Prod.map j g '' A.1.2 l ∪ U.1.2 l :=
  rfl

/-- An inserted tangle, given by parametrisations of the two tangles. -/
theorem insert_eq_of_eq {A : StatedTangle I (I.boundary S) L} {n m n' m' : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → L}
    {c' : Fin n' → ℝ × ℝ → S' × ℝ} {a' : Fin m' → ℝ × ℝ → S' × ℝ} {σ' : Fin m' → Bool → L}
    (hA : A.1 = (bandSystemSet c a, bandEnds a σ))
    (hU' : U.1 = (bandSystemSet c' a', bandEnds a' σ')) :
    (insert h hg hd U hU A).1 =
      (bandSystemSet (Fin.append (fun i => Prod.map j g ∘ c i) c')
        (Fin.append (fun k => Prod.map j g ∘ a k) a'),
      bandEnds (Fin.append (fun k => Prod.map j g ∘ a k) a') (Fin.append σ σ')) := by
  refine Prod.ext ?_ (funext fun l => ?_)
  · rw [insert_fst, hA, hU', TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp]
  · rw [insert_snd, hA, hU']
    exact ((TangleStack.bandEnds_append (fun k => Prod.map j g ∘ a k) a' σ σ' l).trans
      (congrArg (· ∪ bandEnds a' σ' l) (TangleStack.bandEnds_comp (Prod.map j g) a σ l))).symm

/-- Insertion carries isotopic tangles to isotopic tangles. -/
theorem IsotopicB.insert {A A' : StatedTangle I (I.boundary S) L} (hA : A.IsotopicB A') :
    (insert h hg hd U hU A).IsotopicB (insert h hg hd U hU A') := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, h0, h1⟩ := hA
  obtain ⟨n', m', c', a', σ', hc', hU'⟩ : ∃ (n' m' : ℕ) (c' : Fin n' → ℝ × ℝ → S' × ℝ)
      (a' : Fin m' → ℝ × ℝ → S' × ℝ) (σ' : Fin m' → Bool → L),
      IsTangleParam I' (I'.boundary S') c' a' ∧ U.1 = (bandSystemSet c' a', bandEnds a' σ') := by
    obtain ⟨n', m', c', a', σ', hc', hB', he'⟩ := U.2
    exact ⟨n', m', c', a', σ', hc', Prod.ext hB' he'⟩
  have hG : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map j g) :=
    h.contMDiff.prodMap hg.contMDiff
  have hroom : IsInsertionRoom I I' j g (bandSystemSet c' a') := by
    have e : U.1.1 = bandSystemSet c' a' := congrArg Prod.fst hU'
    exact e ▸ hU
  refine ⟨n + n', m + m', fun u => Fin.append (fun i => Prod.map j g ∘ c u i) c',
    fun u => Fin.append (fun k => Prod.map j g ∘ a u k) a', Fin.append σ σ',
    TangleStack.isSmoothBandDeformation_append
      ⟨fun i => hG.comp (hsm.1 i), fun k => hG.comp_contMDiffOn (hsm.2 k)⟩
      (TangleStack.isSmoothBandDeformation_const hc'.1),
    fun u hu => h.isTangleParam_insert hg hd (hpar u hu) hc' hroom,
    insert_eq_of_eq h hg hd U hU h0 hU', insert_eq_of_eq h hg hd U hU h1 hU'⟩

/-- Insertion carries skein triples to skein triples. -/
theorem IsSkeinTriple.insert {Tp T0 Ti : StatedTangle I (I.boundary S) L}
    (hT : IsSkeinTriple o Tp T0 Ti) :
    IsSkeinTriple o' (insert h hg hd U hU Tp) (insert h hg hd U hU T0)
      (insert h hg hd U hU Ti) := by
  obtain ⟨φ, hφ, ⟨n, m, c, a, hc, hTp, hover, hunder⟩, hp, h0, hi, hp0, hpi, he0, hei⟩ := hT
  obtain ⟨n', m', c', a', σ', hc', hB', -⟩ := U.2
  have hinj := h.injective_prodMap_height hd
  have hball : IsOrientedBall (thickenedOrientation o') (Prod.map j g ∘ φ) :=
    TangleStack.isOrientedBall_push
      (hφ.comp h.contMDiff_prodMap h.injective_prodMap h.preserves_prodMap) hg hd
  refine ⟨Prod.map j g ∘ φ, hball,
    ⟨n + n', m + m', Fin.append (fun i => Prod.map j g ∘ c i) c',
      Fin.append (fun k => Prod.map j g ∘ a k) a',
      h.isTangleParam_insert hg hd hc hc' (hB' ▸ hU), ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [insert_fst, hTp, hB', TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp]
  · exact hover.imp (TangleStack.isCrossStrip_append_comp _ _)
      (TangleStack.isArcCrossStrip_append_comp _ _)
  · exact hunder.imp (TangleStack.isCrossStrip_append_comp _ _)
      (TangleStack.isArcCrossStrip_append_comp _ _)
  · rw [insert_fst, image_comp, hU.union_inter_image hinj, hp, image_comp]
  · rw [insert_fst, image_comp, hU.union_inter_image hinj, h0, image_comp]
  · rw [insert_fst, image_comp, hU.union_inter_image hinj, hi, image_comp]
  · rw [insert_fst, insert_fst, image_comp, hU.union_diff_image hinj, hU.union_diff_image hinj,
      hp0]
  · rw [insert_fst, insert_fst, image_comp, hU.union_diff_image hinj, hU.union_diff_image hinj,
      hpi]
  · funext l
    rw [insert_snd, insert_snd, he0]
  · funext l
    rw [insert_snd, insert_snd, hei]

/-- Insertion carries the union of a tangle with a trivial loop to the union of the inserted
tangle with a trivial loop. -/
theorem IsTrivialLoopUnion.insert {T T' : StatedTangle I (I.boundary S) L}
    (hT : IsTrivialLoopUnion o T T') :
    IsTrivialLoopUnion o' (insert h hg hd U hU T) (insert h hg hd U hU T') := by
  obtain ⟨φ, hφ, hdisj, hT', he⟩ := hT
  have hinj := h.injective_prodMap_height hd
  have hball : IsOrientedBall (thickenedOrientation o') (Prod.map j g ∘ φ) :=
    TangleStack.isOrientedBall_push
      (hφ.comp h.contMDiff_prodMap h.injective_prodMap h.preserves_prodMap) hg hd
  refine ⟨Prod.map j g ∘ φ, hball, ?_, ?_, ?_⟩
  · rw [insert_fst, image_comp, disjoint_union_right]
    exact ⟨(disjoint_image_iff hinj).2 hdisj,
      hU.disjoint.mono_left (image_subset_range _ _)⟩
  · rw [insert_fst, insert_fst, hT', image_union, image_comp, union_right_comm]
  · funext l
    rw [insert_snd, insert_snd, he]

include h hd in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Two consecutive ends stay consecutive after insertion. -/
theorem noEndBetween_insert {B : Set (S × ℝ)} {W : Set (S' × ℝ)}
    (hW : IsInsertionRoom I I' j g W) {x : S} (hx : x ∈ I.boundary S) {V V' : Set (S × ℝ)}
    (hno : NoEndBetween I B x V V') :
    NoEndBetween I' (Prod.map j g '' B ∪ W) (j x) (Prod.map j g '' V) (Prod.map j g '' V') := by
  have hmono : StrictMono g := strictMono_of_deriv_pos hd
  rintro p (⟨p₀, hp₀, rfl⟩ | hp) hpb hpc q ⟨q₀, hq₀, rfl⟩ q' ⟨q₀', hq₀', rfl⟩
  · have hp₀b : p₀.1 ∈ I.boundary S := h.mem_boundary_iff.1 hpb
    intro hh
    exact hno p₀ hp₀ hp₀b (h.component p₀.1 hp₀b x hx hpc) q₀ hq₀ q₀' hq₀'
      ⟨hmono.le_iff_le.1 hh.1, hmono.le_iff_le.1 hh.2⟩
  · exact fun hh => hW.ends p hp hpb x hx hpc.symm _ _ ⟨hh.1, hh.2⟩

/-- Insertion carries the union of a stated tangle with a trivial arc at the boundary to the
union of the inserted tangle with a trivial arc at the boundary, with the same states. -/
theorem IsTrivialArcUnion.insert {μ ν : L} {T T' : StatedTangle I (I.boundary S) L}
    (hT : IsTrivialArcUnion o μ ν T T') :
    IsTrivialArcUnion o' μ ν (insert h hg hd U hU T) (insert h hg hd U hU T') := by
  obtain ⟨ψ, f, hψ, ⟨hf, hf'⟩, hdisj, hno, hB, he⟩ := hT
  have hinj := h.injective_prodMap_height hd
  refine ⟨j ∘ ψ, g ∘ f, hψ.mapEmbedding h,
    ⟨hg.comp hf, StatedStack.deriv_comp_pos hf hg hf' hd⟩, ?_, ?_, ?_, ?_⟩
  · rw [image_prodMap_comp_comp, insert_fst, disjoint_union_right]
    exact ⟨(disjoint_image_iff hinj).2 hdisj,
      hU.disjoint.mono_left (image_subset_range _ _)⟩
  · rw [image_prodMap_comp_comp, image_prodMap_comp_comp, insert_fst]
    exact noEndBetween_insert h hd hU ((hψ.2.2.2 0).2 rfl) hno
  · rw [image_prodMap_comp_comp, insert_fst, insert_fst, hB, image_union, union_right_comm]
  · rw [image_prodMap_comp_comp, image_prodMap_comp_comp]
    change (fun l => Prod.map j g '' T'.1.2 l ∪ U.1.2 l) = _
    rw [he]
    exact StatedStack.addEnds_image_union _ _ _ _ _ _ _

/-- Insertion carries an exchange of states at the boundary to an exchange of states at the
boundary, with the same states. -/
theorem IsStateExchange.insert {μ ν : L} {T₁ T₂ T₃ : StatedTangle I (I.boundary S) L}
    (hT : IsStateExchange o μ ν T₁ T₂ T₃) :
    IsStateExchange o' μ ν (insert h hg hd U hU T₁) (insert h hg hd U hU T₂)
      (insert h hg hd U hU T₃) := by
  obtain ⟨ψ, f, hψ, ⟨hf, hf'⟩, h1, h3, h13, h21, hno, he1, he2⟩ := hT
  have hinj := h.injective_prodMap_height hd
  refine ⟨j ∘ ψ, g ∘ f, hψ.mapEmbedding h,
    ⟨hg.comp hf, StatedStack.deriv_comp_pos hf hg hf' hd⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_prodMap_comp_comp, image_prodMap_comp_comp, insert_fst,
      hU.union_inter_image hinj, h1]
  · rw [image_prodMap_comp_comp, image_prodMap_comp_comp, insert_fst,
      hU.union_inter_image hinj, h3]
  · rw [image_prodMap_comp_comp, insert_fst, insert_fst, hU.union_diff_image hinj,
      hU.union_diff_image hinj, h13]
  · rw [insert_fst, insert_fst, h21]
  · rw [image_prodMap_comp_comp, image_prodMap_comp_comp, insert_fst]
    exact noEndBetween_insert h hd hU ((hψ.2.2.2 0).2 rfl) hno
  · rw [image_prodMap_comp_comp, image_prodMap_comp_comp]
    change (fun l => Prod.map j g '' T₁.1.2 l ∪ U.1.2 l) = _
    rw [he1]
    exact StatedStack.addEnds_image_union _ _ _ _ _ _ _
  · rw [image_prodMap_comp_comp, image_prodMap_comp_comp]
    change (fun l => Prod.map j g '' T₂.1.2 l ∪ U.1.2 l) = _
    rw [he2]
    exact StatedStack.addEnds_image_union _ _ _ _ _ _ _

end StatedTangle

/-! ### The linear map of stated skein modules -/

namespace StatedSkein

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **Insertion induces a linear map of stated skein modules.**  Let `j : S → S'` be an embedding
of surfaces with boundary, `g` a change of heights, and `U` a stated tangle of `S'` that leaves
room for insertion along `j` and `g`.  Then there is a linear map from the stated skein module of
`S` to the stated skein module of `S'` that sends the class of every stated tangle `A` of `S` to
the class of `A` inserted next to `U`.  So a linear relation between classes of stated tangles
of `S` holds for the same tangles inserted next to `U`. -/
theorem exists_linearMap_insert
    (h : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary S') j) (hg : ContDiff ℝ ∞ g)
    (hd : ∀ t, 0 < deriv g t) (U : StatedTangle I' (I'.boundary S') ℤˣ)
    (hU : IsInsertionRoom I I' j g U.1.1) :
    ∃ F : StatedSkein o R r →ₗ[R] StatedSkein o' R r,
      ∀ A : StatedTangle I (I.boundary S) ℤˣ,
        F (mk o R r A) = mk o' R r (StatedTangle.insert h hg hd U hU A) :=
  exists_lift o R r (fun A => mk o' R r (StatedTangle.insert h hg hd U hU A))
    (fun _ _ hT => mk_eq_of_isotopic (hT.insert h hg hd U hU))
    (fun _ _ _ hT => mk_skein (hT.insert h hg hd U hU))
    (fun _ _ hT => mk_loop (hT.insert h hg hd U hU))
    (fun _ _ hT => mk_trivialArc (hT.insert h hg hd U hU))
    (fun _ _ hT => mk_trivialArc_eq_zero
      (hT.imp (fun hT => hT.insert h hg hd U hU) (fun hT => hT.insert h hg hd U hU)))
    (fun _ _ _ hT => mk_stateExchange (hT.insert h hg hd U hU))

end StatedSkein

/-! ### Compressing the half-plane into the standard half-disc -/

/-- The compression of the line around the point `m` at the scale `w`: a smooth increasing
function which is the identity on `[m - 3 w, m + 3 w]` and takes its values in the interval
`(m - (3 + ε) w, m + (3 + ε) w)`. -/
def scaledCompress (m w ε t : ℝ) : ℝ :=
  m + w * compressLine ε ((t - m) / w)

/-- The compression of the line around a point is smooth. -/
theorem contDiff_scaledCompress (m w ε : ℝ) : ContDiff ℝ ∞ (scaledCompress m w ε) :=
  contDiff_const.add (contDiff_const.mul
    ((contDiff_compressLine ε).comp ((contDiff_id.sub contDiff_const).div_const w)))

/-- The compression of the line around `m` at the scale `w` is the identity on
`[m - 3 w, m + 3 w]`. -/
theorem scaledCompress_of_abs_le {m w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) {t : ℝ}
    (ht : |t - m| ≤ 3 * w) : scaledCompress m w ε t = t := by
  have h : |(t - m) / w| ≤ 3 := by
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
    exact ht
  rw [scaledCompress, compressLine_of_abs_le hε h]
  field_simp
  ring

/-- The compression of the line around `m` at the scale `w` takes its values in
`(m - (3 + ε) w, m + (3 + ε) w)`. -/
theorem abs_scaledCompress_sub_lt {m w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (t : ℝ) :
    |scaledCompress m w ε t - m| < (3 + ε) * w := by
  have h := abs_compressLine_lt hε ((t - m) / w)
  rw [scaledCompress, add_sub_cancel_left, abs_mul, abs_of_pos hw, mul_comm]
  exact mul_lt_mul_of_pos_right h hw

/-- The derivative of the compression of the line around a point. -/
theorem hasDerivAt_scaledCompress {m w ε : ℝ} (hw : w ≠ 0) (t : ℝ) :
    HasDerivAt (scaledCompress m w ε) (deriv (compressLine ε) ((t - m) / w)) t := by
  have h1 : HasDerivAt (compressLine ε) (deriv (compressLine ε) ((t - m) / w)) ((t - m) / w) :=
    ((contDiff_compressLine ε).differentiable (by simp) _).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => (t - m) / w) (1 / w) t :=
    ((hasDerivAt_id t).sub_const m).div_const w
  have h3 := ((h1.comp t h2).const_mul w).const_add m
  refine h3.congr_deriv ?_
  field_simp

/-- The compression of the line around a point has positive derivative. -/
theorem deriv_scaledCompress_pos {m w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (t : ℝ) :
    0 < deriv (scaledCompress m w ε) t := by
  rw [(hasDerivAt_scaledCompress hw.ne' t).deriv]
  exact deriv_compressLine_pos hε _

/-- The compression of the plane into the open square of half-side `8/3`, coordinate by
coordinate; it is the identity on the square of half-side `2`. -/
def planeCompress (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun k => scaledCompress 0 (2 / 3) 1 (z k)

/-- The coordinates of the compression of the plane. -/
theorem planeCompress_apply (z : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    planeCompress z k = scaledCompress 0 (2 / 3) 1 (z k) :=
  rfl

/-- The compression of the plane is smooth. -/
theorem contDiff_planeCompress : ContDiff ℝ ∞ planeCompress := by
  rw [contDiff_euclidean]
  intro k
  exact (contDiff_scaledCompress _ _ _).comp (contDiff_euclidean.1 contDiff_id k)

/-- The derivative of the compression of the plane is diagonal. -/
theorem fderiv_planeCompress_apply (z v : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    fderiv ℝ planeCompress z v k = deriv (scaledCompress 0 (2 / 3) 1) (z k) * v k := by
  have hd : DifferentiableAt ℝ planeCompress z :=
    contDiff_planeCompress.differentiable (by simp) z
  have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
    hd.hasFDerivAt.hasFDerivWithinAt k).hasFDerivAt Filter.univ_mem
  have hl : HasDerivAt (scaledCompress 0 (2 / 3) 1) (deriv (scaledCompress 0 (2 / 3) 1) (z k))
      (z k) := ((contDiff_scaledCompress _ _ _).differentiable (by simp) (z k)).hasDerivAt
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y k)
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h2 := hl.comp_hasFDerivAt z hp
  have h3 := h1.unique h2
  have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) h3
  simpa [mul_comm] using h4

/-- The derivative of the compression of the plane has positive determinant. -/
theorem det_fderiv_planeCompress_pos (z : EuclideanSpace ℝ (Fin 2)) :
    0 < LinearMap.det (fderiv ℝ planeCompress z :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  rw [HalfPlaneBoundary.det_eq, fderiv_planeCompress_apply, fderiv_planeCompress_apply,
    fderiv_planeCompress_apply, fderiv_planeCompress_apply]
  have h0 := deriv_scaledCompress_pos (m := 0) (w := 2 / 3) (ε := 1) (by norm_num) one_pos (z 0)
  have h1 := deriv_scaledCompress_pos (m := 0) (w := 2 / 3) (ε := 1) (by norm_num) one_pos (z 1)
  simpa using mul_pos h0 h1

/-- The compression of the line used for the half-disc is strictly increasing. -/
theorem strictMono_scaledCompress {m w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) :
    StrictMono (scaledCompress m w ε) :=
  strictMono_of_deriv_pos (deriv_scaledCompress_pos hw hε)

/-- The compression of the half-plane into the standard half-disc: the map
`(x₀, x₁) ↦ (s x₀, s x₁)`, for a smooth increasing function `s` which is the identity on
`[-2, 2]` and has its values in `(-8/3, 8/3)`. -/
def halfDiscCompress (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨planeCompress x.1, by
    rw [planeCompress_apply]
    have h0 : scaledCompress 0 (2 / 3) 1 0 = 0 :=
      scaledCompress_of_abs_le (by norm_num) one_pos (by norm_num)
    have h := (strictMono_scaledCompress (m := 0) (w := 2 / 3) (ε := 1) (by norm_num)
      one_pos).monotone x.2
    rwa [h0] at h⟩

/-- The coordinates of the image of a point under the compression of the half-plane. -/
theorem halfDiscCompress_val (x : EuclideanHalfSpace 2) (k : Fin 2) :
    (halfDiscCompress x).val k = scaledCompress 0 (2 / 3) 1 (x.val k) :=
  rfl

/-- Read through the model, the compression of the half-plane is the compression of the
plane. -/
theorem model_halfDiscCompress {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ range (𝓡∂ 2)) :
    (𝓡∂ 2) (halfDiscCompress ((𝓡∂ 2).symm y)) = planeCompress y := by
  obtain ⟨x, rfl⟩ := hy
  rw [(𝓡∂ 2).left_inv]
  rfl

/-- The compression of the half-plane is continuous. -/
theorem continuous_halfDiscCompress : Continuous halfDiscCompress :=
  (contDiff_planeCompress.continuous.comp continuous_subtype_val).subtype_mk _

/-- The compression of the half-plane is smooth. -/
theorem contMDiff_halfDiscCompress : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ halfDiscCompress := by
  rw [Manifold.contMDiff_modelSpace_iff]
  exact contDiff_planeCompress.contDiffOn.congr fun y hy => model_halfDiscCompress hy

/-- The compression of the half-plane preserves the standard orientation. -/
theorem preserves_halfDiscCompress :
    halfPlaneOrientation.Preserves halfPlaneOrientation halfDiscCompress :=
  (Manifold.Orientation.preserves_ofModel_iff _ continuous_halfDiscCompress
    (contDiff_planeCompress.differentiable (by simp)) fun _ hy => model_halfDiscCompress hy).2
    fun _ => det_fderiv_planeCompress_pos _

/-- The compression of the half-plane is injective. -/
theorem injective_halfDiscCompress : Function.Injective halfDiscCompress := by
  intro x y hxy
  have hinj := (strictMono_scaledCompress (m := 0) (w := 2 / 3) (ε := 1) (by norm_num)
    one_pos).injective
  refine PuncturedHalfPlane.ext_val (hinj ?_) (hinj ?_)
  · rw [← halfDiscCompress_val, ← halfDiscCompress_val, hxy]
  · rw [← halfDiscCompress_val, ← halfDiscCompress_val, hxy]

/-- The compression of the half-plane fixes the points both of whose coordinates lie in
`[-2, 2]`. -/
theorem halfDiscCompress_of_abs_le {x : EuclideanHalfSpace 2} (hx : ∀ k, |x.val k| ≤ 2) :
    halfDiscCompress x = x := by
  have key : ∀ k, (halfDiscCompress x).val k = x.val k := fun k => by
    rw [halfDiscCompress_val]
    exact scaledCompress_of_abs_le (by norm_num) one_pos (by rw [sub_zero]; linarith [hx k])
  exact PuncturedHalfPlane.ext_val (key 0) (key 1)

/-- The compression of the half-plane takes its values in the standard half-disc. -/
theorem halfDiscCompress_mem_standardHalfDisc (x : EuclideanHalfSpace 2) :
    halfDiscCompress x ∈ standardHalfDisc := by
  intro k
  have h := abs_scaledCompress_sub_lt (m := 0) (w := 2 / 3) (ε := 1) (by norm_num) one_pos
    (x.val k)
  rw [sub_zero] at h
  change |scaledCompress 0 (2 / 3) 1 (x.val k)| ≤ 3
  linarith

/-- The compression of the half-plane sends exactly the boundary points to boundary points. -/
theorem halfDiscCompress_val_zero_eq_zero_iff (x : EuclideanHalfSpace 2) :
    (halfDiscCompress x).val 0 = 0 ↔ x.val 0 = 0 := by
  have h0 : scaledCompress 0 (2 / 3) 1 0 = 0 :=
    scaledCompress_of_abs_le (by norm_num) one_pos (by norm_num)
  have hinj := (strictMono_scaledCompress (m := 0) (w := 2 / 3) (ε := 1) (by norm_num)
    one_pos).injective
  rw [halfDiscCompress_val]
  constructor
  · intro h
    exact hinj (h.trans h0.symm)
  · intro h
    rw [h, h0]

/-! ### Room around two consecutive ends -/

section Room

variable {L : Type*}

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ S'] in
/-- If no end of a stated tangle over a boundary component has its height in the interval
`[α, β]`, then none has its height in a slightly larger interval `[α - δ, β + δ]`: the ends are
finitely many compact segments. -/
theorem StatedTangle.exists_pos_forall_notMem_Icc (T : StatedTangle I' (I'.boundary S') L)
    (x₀ : S') {α β : ℝ} (hαβ : α ≤ β)
    (hT : ∀ q ∈ T.1.1, q.1 ∈ I'.boundary S' →
      connectedComponentIn (I'.boundary S') q.1 = connectedComponentIn (I'.boundary S') x₀ →
      q.2 ∉ Icc α β) :
    ∃ δ > 0, ∀ q ∈ T.1.1, q.1 ∈ I'.boundary S' →
      connectedComponentIn (I'.boundary S') q.1 = connectedComponentIn (I'.boundary S') x₀ →
      q.2 ∉ Icc (α - δ) (β + δ) := by
  obtain ⟨n, m, c, a, σ, hc, hB, -⟩ := T.2
  let P : Set (Fin m × Bool) := {e | connectedComponentIn (I'.boundary S')
    (a e.1 (endParam e.2, 0)).1 = connectedComponentIn (I'.boundary S') x₀}
  let K : Set ℝ := ⋃ e ∈ P, Prod.snd '' endSegment a e
  have hK : IsCompact K := (Set.toFinite P).isCompact_biUnion fun e _ =>
    (hc.isCompact_endSegment e).image continuous_snd
  have hsegT : ∀ e, endSegment a e ⊆ T.1.1 := by
    rintro e _ ⟨s, hs, rfl⟩
    rw [hB]
    exact Or.inr (mem_iUnion.2 ⟨e.1, _, endParam_mem_bandRect e.2 hs, rfl⟩)
  have hsub : Icc α β ⊆ Kᶜ := by
    intro k hk hkK
    obtain ⟨e, he, q, hq, rfl⟩ := mem_iUnion₂.1 hkK
    have h1 : q.1 = (a e.1 (endParam e.2, 0)).1 := hc.fst_eq_of_mem_endSegment hq
    refine hT q (hsegT e hq) ?_ ?_ hk
    · rw [h1]
      exact hc.end_mem e
    · rw [h1]
      exact he
  obtain ⟨δ, hδ, hδK⟩ := isCompact_Icc.exists_cthickening_subset_open hK.isClosed.isOpen_compl hsub
  refine ⟨δ, hδ, fun q hq hqb hqc hmem => ?_⟩
  have hqK : q.2 ∈ K := by
    obtain ⟨k, t, ht, s, hs, rfl⟩ := hc.exists_end_of_mem_boundary (hB ▸ hq)
      (TangleStack.mem_boundary_prod_real_iff.2 hqb)
    have hseg : ∃ b : Bool, a k (t, s) ∈ endSegment a (k, b) := by
      rcases ht with rfl | ht
      · exact ⟨false, s, hs, rfl⟩
      · rw [mem_singleton_iff] at ht
        subst ht
        exact ⟨true, s, hs, rfl⟩
    obtain ⟨b, hb⟩ := hseg
    refine mem_iUnion₂.2 ⟨(k, b), ?_, _, hb, rfl⟩
    change connectedComponentIn (I'.boundary S') (a k (endParam b, 0)).1 = _
    rw [← hc.fst_eq_of_mem_endSegment hb]
    exact hqc
  refine hδK (Metric.mem_cthickening_of_dist_le q.2 (max α (min q.2 β)) δ _ ?_ ?_) hqK
  · exact ⟨le_max_left _ _, max_le hαβ (min_le_right _ _)⟩
  · rw [Real.dist_eq, abs_le]
    obtain ⟨h1, h2⟩ := hmem
    constructor
    · rcases le_total q.2 β with h | h
      · rw [min_eq_left h]
        rcases le_total α q.2 with h' | h'
        · rw [max_eq_right h']
          linarith
        · rw [max_eq_left h']
          linarith
      · rw [min_eq_right h]
        rcases le_total α β with h' | h'
        · rw [max_eq_right h']
          linarith
        · rw [max_eq_left h']
          linarith
    · rcases le_total q.2 β with h | h
      · rw [min_eq_left h]
        rcases le_total α q.2 with h' | h'
        · rw [max_eq_right h']
          linarith
        · rw [max_eq_left h']
          linarith
      · rw [min_eq_right h]
        rcases le_total α β with h' | h'
        · rw [max_eq_right h']
          linarith
        · rw [max_eq_left h']
          linarith

end Room

/-! ### The trivial arc with the states `-` and `+` next to a tangle -/

section TrivialArc

omit [FiniteDimensional ℝ E'] in
/-- An orientation-preserving chart at a boundary point, after the compression of the half-plane
into the standard half-disc, is an embedding of the half-plane with its boundary line. -/
theorem IsOrientedHalfDisc.isMarkedEmbedding_comp_halfDiscCompress
    {ψ : EuclideanHalfSpace 2 → S'} (hψ : IsOrientedHalfDisc o' ψ) :
    IsMarkedEmbedding halfPlaneOrientation o' ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (I'.boundary S') (ψ ∘ halfDiscCompress) := by
  obtain ⟨h1, h2, h3, h4⟩ := hψ
  have hinj : Function.Injective (ψ ∘ halfDiscCompress) := fun x y hxy =>
    injective_halfDiscCompress (h3 (halfDiscCompress_mem_standardHalfDisc x)
      (halfDiscCompress_mem_standardHalfDisc y) hxy)
  refine IsOrientedHalfDisc.isMarkedEmbedding ⟨h1.comp contMDiff_halfDiscCompress, fun x => ?_,
    hinj.injOn, fun x => (h4 _).trans (halfDiscCompress_val_zero_eq_zero_iff x)⟩ hinj
  exact (h2 (halfDiscCompress x)).comp (preserves_halfDiscCompress x)
    (h1.mdifferentiableAt (by simp)) (contMDiff_halfDiscCompress.mdifferentiableAt (by simp))

namespace StatedSkein

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **The trivial arc with the states `-` and `+` next to a tangle** (Lê, Lemma 2.3, identity
(17)).  If the stated tangle `V` is the stated tangle `T` together with a trivial arc at the
boundary whose higher end has the state `-` and whose lower end has the state `+`, then the class
of `V` is `-r⁻⁵`, that is `-q^(-5/2)`, times the class of `T`.  The trivial arc with these states
in the half-plane has this value; it is inserted next to `T` through the chart of the trivial
arc, after a compression of the half-plane into the standard half-disc and a compression of the
heights into a neighbourhood of those of the arc in which no end of `T` lies. -/
theorem mk_trivialArc_neg_pos {T V : StatedTangle I' (I'.boundary S') ℤˣ}
    (hTV : StatedTangle.IsTrivialArcUnion o' (-1) 1 T V) :
    mk o' R r V = -((((r ^ 5)⁻¹ : Rˣ) : R) • mk o' R r T) := by
  obtain ⟨ψ, f, hψ, ⟨hf, hf'⟩, hdisj, hno, hB, he⟩ := hTV
  have hfmono : StrictMono f := strictMono_of_deriv_pos hf'
  -- no end of `T` over the boundary component of the arc has its height in `[f (-1/4), f (5/4)]`
  have hlow : Prod.map ψ f (HalfPlaneBoundary.bpt 1, (-1 / 4 : ℝ)) ∈ Prod.map ψ f '' lowerEnd :=
    mem_image_of_mem _ ⟨HalfPlaneBoundary.bpt_val_zero 1, HalfPlaneBoundary.bpt_val_one 1,
      by norm_num [abs_le]⟩
  have hupp : Prod.map ψ f (HalfPlaneBoundary.bpt (-1), (5 / 4 : ℝ)) ∈
      Prod.map ψ f '' upperEnd :=
    mem_image_of_mem _ ⟨HalfPlaneBoundary.bpt_val_zero (-1), HalfPlaneBoundary.bpt_val_one (-1),
      by norm_num [abs_le]⟩
  obtain ⟨δ, hδ, hroom⟩ := T.exists_pos_forall_notMem_Icc (ψ 0)
    (hfmono.monotone (by norm_num : (-1 / 4 : ℝ) ≤ 5 / 4))
    fun q hq hqb hqc => hno q hq hqb hqc _ hlow _ hupp
  -- a compression of the heights into a neighbourhood of `[-1/4, 5/4]` whose image under `f`
  -- stays in `(f (-1/4) - δ, f (5/4) + δ)`
  obtain ⟨η₁, hη₁, hc₁⟩ := Metric.continuousAt_iff.1 (hf.continuous.continuousAt (x := -1 / 4))
    δ hδ
  obtain ⟨η₂, hη₂, hc₂⟩ := Metric.continuousAt_iff.1 (hf.continuous.continuousAt (x := 5 / 4))
    δ hδ
  obtain ⟨ε, hε, hε₁, hε₂⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < η₁ ∧ ε < η₂ :=
    ⟨min η₁ η₂ / 2, by positivity, by linarith [min_le_left η₁ η₂, lt_min hη₁ hη₂],
      by linarith [min_le_right η₁ η₂, lt_min hη₁ hη₂]⟩
  obtain ⟨ε', hε', hε'1, hε'ε⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ 1 ∧ ε' ≤ ε :=
    ⟨min 1 ε, lt_min one_pos hε, min_le_left _ _, min_le_right _ _⟩
  have hw : (0 : ℝ) < 1 / 4 := by norm_num
  let τ : ℝ → ℝ := scaledCompress (1 / 2) (1 / 4) ε'
  have hτ : ∀ t, |τ t - 1 / 2| < (3 + ε') * (1 / 4) := abs_scaledCompress_sub_lt hw hε'
  have hfa : f (-1 / 4) - δ < f (-1 / 4 - ε' / 4) := by
    have h := hc₁ (x := -1 / 4 - ε' / 4) (by
      rw [Real.dist_eq, show (-1 / 4 - ε' / 4 - -1 / 4 : ℝ) = -(ε' / 4) by ring, abs_neg,
        abs_of_pos (by positivity)]
      linarith)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.1 h).1]
  have hfb : f (5 / 4 + ε' / 4) < f (5 / 4) + δ := by
    have h := hc₂ (x := 5 / 4 + ε' / 4) (by
      rw [Real.dist_eq, show (5 / 4 + ε' / 4 - 5 / 4 : ℝ) = ε' / 4 by ring,
        abs_of_pos (by positivity)]
      linarith)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.1 h).2]
  -- the embedding and the change of heights of the insertion
  have hj := hψ.isMarkedEmbedding_comp_halfDiscCompress
  have hg : ContDiff ℝ ∞ (f ∘ τ) := hf.comp (contDiff_scaledCompress _ _ _)
  have hd : ∀ t, 0 < deriv (f ∘ τ) t :=
    StatedStack.deriv_comp_pos (contDiff_scaledCompress _ _ _) hf
      (deriv_scaledCompress_pos hw hε') hf'
  have h0 : halfDiscCompress 0 = 0 := halfDiscCompress_of_abs_le fun k => by
    have : (0 : EuclideanHalfSpace 2).val k = 0 := rfl
    rw [this, abs_zero]
    norm_num
  have hU : IsInsertionRoom (𝓡∂ 2) I' (ψ ∘ halfDiscCompress) (f ∘ τ) T.1.1 := by
    refine ⟨hdisj.mono_left ?_, fun q hq hqb x hx hcomp t t' hh => ?_⟩
    · rintro _ ⟨p, rfl⟩
      refine ⟨(halfDiscCompress p.1, τ p.2), ⟨halfDiscCompress_mem_standardHalfDisc p.1, ?_⟩, rfl⟩
      have h := abs_lt.1 (hτ p.2)
      constructor <;> nlinarith [h.1, h.2]
    · have hbd : ∀ y ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2),
          (ψ ∘ halfDiscCompress) y ∈ I'.boundary S' := hj.boundary
      have hpre : IsPreconnected ((ψ ∘ halfDiscCompress) ''
          (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :=
        isPreconnected_boundary_halfPlane.image _ hj.contMDiff.continuous.continuousOn
      have hzero : (0 : EuclideanHalfSpace 2) ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
        (Manifold.mem_boundary_euclideanHalfSpace_iff 0).2 rfl
      have hx' : (ψ ∘ halfDiscCompress) x ∈ connectedComponentIn (I'.boundary S') (ψ 0) := by
        have hsubF : (ψ ∘ halfDiscCompress) '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ⊆
            I'.boundary S' := by
          rintro _ ⟨y, hy, rfl⟩
          exact hbd y hy
        have h := hpre.subset_connectedComponentIn (mem_image_of_mem _ hzero) hsubF
          (mem_image_of_mem _ hx)
        rwa [Function.comp_apply, h0] at h
      have hqc : connectedComponentIn (I'.boundary S') q.1 =
          connectedComponentIn (I'.boundary S') (ψ 0) := by
        rw [← hcomp]
        exact (connectedComponentIn_eq hx').symm
      refine hroom q hq hqb hqc ⟨?_, ?_⟩
      · have h := abs_lt.1 (hτ t)
        have h1 : f (-1 / 4 - ε' / 4) < f (τ t) := hfmono (by linarith [h.1])
        have h2 : f (τ t) ≤ q.2 := hh.1
        linarith
      · have h := abs_lt.1 (hτ t')
        have h1 : f (τ t') < f (5 / 4 + ε' / 4) := hfmono (by linarith [h.2])
        have h2 : q.2 ≤ f (τ t') := hh.2
        linarith
  -- on the box containing the arc nothing is compressed
  have hbox : ∀ p : EuclideanHalfSpace 2 × ℝ, (∀ k, |p.1.val k| ≤ 2) → |p.2 - 1 / 2| ≤ 3 / 4 →
      Prod.map (ψ ∘ halfDiscCompress) (f ∘ τ) p = Prod.map ψ f p := by
    intro p hp1 hp2
    refine Prod.ext (congrArg ψ (halfDiscCompress_of_abs_le hp1)) (congrArg f ?_)
    exact scaledCompress_of_abs_le hw hε' (by linarith)
  have hupper : ∀ p ∈ upperEnd, Prod.map (ψ ∘ halfDiscCompress) (f ∘ τ) p = Prod.map ψ f p := by
    rintro p ⟨h0, h1, h2⟩
    refine hbox p (fun k => ?_) ?_
    · fin_cases k
      · change |p.1.val 0| ≤ 2
        rw [h0]
        norm_num
      · change |p.1.val 1| ≤ 2
        rw [h1]
        norm_num
    · have := abs_le.1 h2
      rw [abs_le]
      constructor <;> linarith [this.1, this.2]
  have hlower : ∀ p ∈ lowerEnd, Prod.map (ψ ∘ halfDiscCompress) (f ∘ τ) p = Prod.map ψ f p := by
    rintro p ⟨h0, h1, h2⟩
    refine hbox p (fun k => ?_) ?_
    · fin_cases k
      · change |p.1.val 0| ≤ 2
        rw [h0]
        norm_num
      · change |p.1.val 1| ≤ 2
        rw [h1]
        norm_num
    · have := abs_le.1 h2
      rw [abs_le]
      constructor <;> linarith [this.1, this.2]
  have harc : ∀ p ∈ returnArc, Prod.map (ψ ∘ halfDiscCompress) (f ∘ τ) p = Prod.map ψ f p := by
    rintro p ⟨h1, h2⟩
    have hx0 : 0 ≤ p.1.val 0 := p.1.2
    have hx1 : |p.1.val 1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
    refine hbox p (fun k => ?_) ?_
    · fin_cases k
      · change |p.1.val 0| ≤ 2
        rw [abs_of_nonneg hx0]
        nlinarith [sq_nonneg (p.1.val 1)]
      · change |p.1.val 1| ≤ 2
        linarith
    · have h3 := abs_le.1 h2
      have h4 := abs_le.1 hx1
      rw [abs_le]
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  obtain ⟨F, hF⟩ := exists_linearMap_insert R r hj hg hd T hU
  have e1 : V = StatedTangle.insert hj hg hd T hU (returnTangle (-1) 1) := by
    refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
    · rw [hB, StatedTangle.insert_fst, returnTangle_bands, union_comm]
      exact congrArg (· ∪ T.1.1) (image_congr harc).symm
    · rw [he, StatedTangle.insert_snd]
      ext q
      simp only [addEnds, mem_union, mem_ofPred_eq, mem_image]
      constructor
      · rintro ((hq | ⟨⟨p, hp, rfl⟩, hl⟩) | ⟨⟨p, hp, rfl⟩, hl⟩)
        · exact Or.inr hq
        · exact Or.inl ⟨p, (mem_returnTangle_ends _ _ l p).2 (Or.inl ⟨hp, hl⟩), hupper p hp⟩
        · exact Or.inl ⟨p, (mem_returnTangle_ends _ _ l p).2 (Or.inr ⟨hp, hl⟩), hlower p hp⟩
      · rintro (⟨p, hp, rfl⟩ | hq)
        · rcases (mem_returnTangle_ends _ _ l p).1 hp with ⟨hu, hl⟩ | ⟨hu, hl⟩
          · exact Or.inl (Or.inr ⟨⟨p, hu, (hupper p hu).symm⟩, hl⟩)
          · exact Or.inr ⟨⟨p, hu, (hlower p hu).symm⟩, hl⟩
        · exact Or.inl (Or.inl hq)
  have e2 : T = StatedTangle.insert hj hg hd T hU (emptyHalfPlaneTangle ℤˣ) := by
    refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
    · exact ((congrArg (· ∪ T.1.1) (image_empty _)).trans (empty_union _)).symm
    · exact ((congrArg (· ∪ T.1.2 l) (image_empty _)).trans (empty_union _)).symm
  calc mk o' R r V = F (mk halfPlaneOrientation R r (returnTangle (-1) 1)) := by rw [hF, ← e1]
    _ = -((((r ^ 5)⁻¹ : Rˣ) : R) • F (mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ))) := by
      rw [mk_returnTangle_neg_pos, map_neg, map_smul]
    _ = -((((r ^ 5)⁻¹ : Rˣ) : R) • mk o' R r T) := by rw [hF, ← e2]

end StatedSkein

end TrivialArc

end Skein
