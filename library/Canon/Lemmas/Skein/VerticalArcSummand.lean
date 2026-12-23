/-
The part of a vertical arc over a summand of the surface.
-/
import Canon.Lemmas.Skein.VerticalArcEmbedding
import Canon.Lemmas.Skein.StatedDisjointSum

/-!
# A vertical arc that starts over a summand lies over it

A vertical arc of a thickened surface is connected.  So when its first end point lies over a
summand of the surface (`Skein.IsSummand`), the whole arc lies over the summand: its part over
the summand is a vertical arc of the thickened summand, and the arc is the image of this part
under the inclusion of the summand.

## Main statements

* `Skein.IsSummand.isVerticalArc_boundaryPart`: the part over a summand of a vertical arc which
  starts over the summand is a vertical arc, and the arc is its image.
* `Skein.TangleSkein.mk_mapEmbedding_eq_of_class_eq`: tangles in one isotopy class have images
  with one class in the skein module of tangles, under an embedding of marked surfaces.
* `Skein.IsSummand.mk_eq_of_isVerticalArc_of_class_eq`: two vertical arcs which start over a
  summand and whose parts over it are in one isotopy class have the same class in the skein
  module of tangles of the surface.
-/

open scoped Manifold ContDiff
open Set Function

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o₁ : Manifold.Orientation I S₁} {o : Manifold.Orientation I S} {j : S₁ → S} {r : S → S₁}
  {L : Type*}

/-- **A vertical arc that starts over a summand.**  Let `T` be a vertical arc of the thickened
surface `S × ℝ` from `p₁` to `p₂` whose first end point `p₁` lies over a summand `S₁` of `S`.
Then the part of `T` over the summand is a vertical arc of `S₁ × ℝ`, from the point over the
retraction of `p₁` to the point over the retraction of `p₂`, with the same heights and labels,
and `T` is the image of this part under the inclusion of the summand. -/
theorem IsSummand.isVerticalArc_boundaryPart (h : IsSummand o₁ o j r)
    {T : StatedTangle I (I.boundary S) L} {p₁ p₂ : S × ℝ} {ε₁ ε₂ : L}
    (hT : T.IsVerticalArc p₁ p₂ ε₁ ε₂) (hp : p₁.1 ∈ range j) :
    (T.boundaryPart h).IsVerticalArc (Prod.map r id p₁) (Prod.map r id p₂) ε₁ ε₂ ∧
      (T.boundaryPart h).mapEmbedding h.isMarkedEmbedding_boundary = T := by
  obtain ⟨a, ha, hT1, hvert, hmono, hinj, rfl, rfl⟩ := hT
  -- the band is connected and starts over the summand, so it lies over the summand
  have hcont : ContinuousOn a bandRect := (ha.1.2.1 0).continuousOn
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
  have hp' : a (0, 0) ∈ range (Prod.map j (id : ℝ → ℝ)) := by
    obtain ⟨x, hx⟩ := hp
    exact ⟨(x, (a (0, 0)).2), Prod.ext hx rfl⟩
  have hmem : ∀ p ∈ bandRect, a p ∈ range (Prod.map j (id : ℝ → ℝ)) := fun p hpr =>
    (isPreconnected_bandRect.image a hcont).subset_isClopen h.isClopen_range_prodMap
      ⟨a (0, 0), mem_image_of_mem a h00, hp'⟩ (mem_image_of_mem a hpr)
  have hmem' : ∀ i : Fin 1, ∀ p ∈ bandRect,
      (fun _ : Fin 1 => a) ((id : Fin 1 → Fin 1) i) p ∈ range (Prod.map j (id : ℝ → ℝ)) :=
    fun _ => hmem
  have hsurj' : ∀ i : Fin 1, ∀ p ∈ bandRect,
      (fun _ : Fin 1 => a) i p ∈ range (Prod.map j (id : ℝ → ℝ)) →
        ∃ l, (id : Fin 1 → Fin 1) l = i := fun i _ _ _ => ⟨i, rfl⟩
  have hc : (fun i : Fin 0 => Prod.map r (id : ℝ → ℝ) ∘
      (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S × ℝ)) ((id : Fin 0 → Fin 0) i)) =
      fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S₁ × ℝ) := funext fun i => i.elim0
  have hpar := h.isTangleParam_corestrict ha (e := (id : Fin 0 → Fin 0))
    (e' := (id : Fin 1 → Fin 1)) injective_id injective_id (fun i => i.elim0) hmem'
  have hB := h.bandSystemSet_corestrict (c := fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S × ℝ))
    (a := fun _ : Fin 1 => a) (e := (id : Fin 0 → Fin 0)) (e' := (id : Fin 1 → Fin 1))
    (fun i => i.elim0) hmem' (fun i => i.elim0) hsurj'
  have hE := fun l => h.bandEnds_corestrict (a := fun _ : Fin 1 => a)
    (e' := (id : Fin 1 → Fin 1)) (fun _ b => bif b then ε₂ else ε₁) l hmem' hsurj'
  rw [hc] at hpar hB
  rw [h.preimage_boundary] at hpar
  have hT11 : T.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a) :=
    congrArg Prod.fst hT1
  have hT12 : T.1.2 = bandEnds (fun _ : Fin 1 => a) (fun _ b => bif b then ε₂ else ε₁) :=
    congrArg Prod.snd hT1
  refine ⟨⟨Prod.map r (id : ℝ → ℝ) ∘ a, hpar, Prod.ext ?_ (funext fun l => ?_),
    fun t ht s hs => congrArg r (hvert t ht s hs), hmono, fun t ht t' ht' e => ?_, rfl, rfl⟩,
    Subtype.ext (Prod.ext ?_ (funext fun l => ?_))⟩
  · rw [StatedTangle.boundaryPart_fst, hT11]
    exact hB.symm
  · rw [StatedTangle.boundaryPart_snd, hT12]
    exact (hE l).symm
  · -- the retraction is injective on the summand
    have ht0 : ((t, (0 : ℝ)) : ℝ × ℝ) ∈ bandRect := ⟨ht, by norm_num, by norm_num⟩
    have ht0' : ((t', (0 : ℝ)) : ℝ × ℝ) ∈ bandRect := ⟨ht', by norm_num, by norm_num⟩
    obtain ⟨x, hx⟩ := hmem _ ht0
    obtain ⟨x', hx'⟩ := hmem _ ht0'
    refine hinj ht ht' ?_
    change (a (t, 0)).1 = (a (t', 0)).1
    have e1 : r (a (t, 0)).1 = r (a (t', 0)).1 := e
    rw [← hx, ← hx'] at e1 ⊢
    change r (j x.1) = r (j x'.1) at e1
    rw [h.leftInverse, h.leftInverse] at e1
    change j x.1 = j x'.1
    rw [e1]
  · rw [StatedTangle.mapEmbedding_fst, StatedTangle.boundaryPart_fst,
      image_preimage_eq_of_subset]
    rw [hT11]
    rintro _ (⟨i, -⟩ | hq)
    · exact i.elim0
    · obtain ⟨-, p, hpr, rfl⟩ := mem_iUnion.1 hq
      exact hmem p hpr
  · rw [StatedTangle.mapEmbedding_snd, StatedTangle.boundaryPart_snd,
      image_preimage_eq_of_subset]
    rw [hT12]
    rintro _ ⟨-, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact hmem _ ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    · exact hmem _ ⟨⟨zero_le_one, le_rfl⟩, hs⟩

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- Two stated boundary tangles with the same isotopy class have images with the same class in
the skein module of tangles, under an embedding of marked surfaces. -/
theorem TangleSkein.mk_mapEmbedding_eq_of_class_eq {P₁ : Set S₁} {P : Set S}
    (h : IsMarkedEmbedding o₁ o P₁ P j) {T T' : StatedTangle I P₁ L}
    (hT : (Quot.mk _ T : StatedTangle.Class I P₁ L) = Quot.mk _ T') :
    TangleSkein.mk o P L R A (T.mapEmbedding h) =
      TangleSkein.mk o P L R A (T'.mapEmbedding h) := by
  have hE := Quot.eqvGen_exact hT
  clear hT
  induction hE with
  | rel T T' hTT' => exact TangleSkein.mk_eq_of_isotopicB o P L R A (hTT'.mapEmbedding h)
  | refl T => rfl
  | symm T T' _ ih => exact ih.symm
  | trans T T' T'' _ _ ih ih' => exact ih.trans ih'

/-- **Vertical arcs over a summand with the same class there have the same class.**  Two
vertical arcs of a thickened surface which start over a summand of the surface, and whose parts
over the summand are in the same isotopy class of stated tangles of the summand, have the same
class in the skein module of tangles of the surface. -/
theorem IsSummand.mk_eq_of_isVerticalArc_of_class_eq (h : IsSummand o₁ o j r)
    {K K' : StatedTangle I (I.boundary S) L} {p₁ p₂ q₁ q₂ : S × ℝ} {ε₁ ε₂ ε₁' ε₂' : L}
    (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂) (hK' : K'.IsVerticalArc q₁ q₂ ε₁' ε₂')
    (hp : p₁.1 ∈ range j) (hq : q₁.1 ∈ range j)
    (hcl : (Quot.mk _ (K.boundaryPart h) : StatedTangle.Class I (I.boundary S₁) L) =
      Quot.mk _ (K'.boundaryPart h)) :
    TangleSkein.mk o (I.boundary S) L R A K = TangleSkein.mk o (I.boundary S) L R A K' := by
  have e := TangleSkein.mk_mapEmbedding_eq_of_class_eq R A h.isMarkedEmbedding_boundary hcl
  rwa [(h.isVerticalArc_boundaryPart hK hp).2, (h.isVerticalArc_boundaryPart hK' hq).2] at e

end Skein
