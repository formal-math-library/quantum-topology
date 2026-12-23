import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.RimData
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Separation

/-!
# Markings of surfaces made of polygons

Let each part of a surface with boundary be open and closed and be a polygon surface, the free rim
going to the boundary. Then at each boundary point the surface has a boundary relation and is
marked or is there a disc: the input of the index one step for surfaces.

## Main results

* `Canon.boundaryData_of_polygon`, `Canon.boundaryData_of_presentation`
-/

noncomputable section

open Set Function Topology
open Path.Homotopic (Quotient)

namespace Canon

open PolygonScheme

variable {A F : Type*} [TopologicalSpace A] [TopologicalSpace F] {i : C(A, F)} {α : Type}
  {G : Type*} {P : PolygonScheme Unit α G}

/-- A clopen part of a surface that is a polygon surface, its free rim being the boundary in the
part, gives the boundary data at the boundary points in it. -/
theorem boundaryData_of_polygon (hi : IsEmbedding i) (hP : P.IsSeparated) {U : Set F}
    (hU : IsClopen U) (h : P.unshift.Realisation ≃ₜ U)
    (hrim : ∀ x, (h x : F) ∈ range i ↔ x ∈ P.freeRim) {a : A} (ha : i a ∈ U) :
    Nonempty (BoundaryRelation i a) ∧ (Nonempty (BoundaryMarking i a) ∨
      Subsingleton (FundamentalGroup F (i a)) ∧ ∀ y, Joined (i a) (i y) → Joined a y) := by
  let j : C(P.unshift.Realisation, F) :=
    ⟨fun x => h x, continuous_subtype_val.comp h.continuous⟩
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp h.isEmbedding
  have hjr : IsClopen (range j) := by
    rwa [show range j = U from (range_comp (Subtype.val : U → F) h).trans (by
      rw [h.surjective.range_eq, image_univ, Subtype.range_coe])]
  choose f hf using fun x : P.freeRim => (hrim x).2 x.2
  have hfc : Continuous f := hi.isInducing.continuous_iff.2
    ((funext hf : i ∘ f = fun x : P.freeRim => j x) ▸ j.continuous.comp continuous_subtype_val)
  let jA : C(P.freeRim, A) := ⟨f, hfc⟩
  have hcomm : ∀ x, j (P.rimIncl x) = i (jA x) := fun x => (hf x).symm
  have hjA : IsEmbedding jA := IsEmbedding.of_comp jA.continuous i.continuous <| by
    rw [(funext hf : i ∘ jA = fun x : P.freeRim => j x)]
    exact hj.comp IsEmbedding.subtypeVal
  have hjAr : range jA = i ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      show i (f x) ∈ U
      rw [hf x]
      exact (h x).2
    · intro hy
      have hx : h.symm ⟨i y, hy⟩ ∈ P.freeRim :=
        (hrim _).1 ⟨y, by rw [h.apply_symm_apply]⟩
      exact ⟨⟨_, hx⟩, hi.injective ((hf _).trans (by simp))⟩
  have hjAc : IsClopen (range jA) := hjAr ▸ hU.preimage i.continuous
  obtain ⟨x, rfl⟩ : a ∈ range jA := hjAr.ge ha
  obtain ⟨R⟩ := hP.nonempty_boundaryRelation x
  refine ⟨R.nonempty_pushforward hjA hjAc hcomm, ?_⟩
  rcases hP.nonempty_boundaryMarking_or x with ⟨⟨M⟩⟩ | ⟨hsub, hjoin⟩
  · refine Or.inl (M.nonempty_pushforward hj hjr hjA hjAc hcomm fun y hy => hjAr.ge ?_)
    obtain ⟨z, hz⟩ := hy
    show i y ∈ U
    rw [← hz]
    exact (h z).2
  · refine Or.inr ⟨(bijective_mapOfEq_of_isClopen_range hj hjr (hcomm x)).surjective.subsingleton,
      fun y hy => ?_⟩
    have hyU : i y ∈ U := by
      obtain ⟨p⟩ := hy
      exact (isPreconnected_range p.continuous).subset_isClopen hU ⟨_, ⟨0, p.source⟩, ha⟩
        ⟨1, p.target⟩
    obtain ⟨z, rfl⟩ := hjAr.ge hyU
    refine (hjoin z (joined_of_joined_map hj hjr ?_)).map jA.continuous
    rwa [hcomm, hcomm]

/-- The free points of a separated polygon are its free rim. -/
theorem PolygonScheme.IsSeparated.isFreePoint_iff {Q : PolygonScheme Unit α PUnit.{1}}
    (hQ : Q.IsSeparated) (q : Q.Realisation) :
    Q.IsFreePoint q ↔ (q : Q.unshift.Realisation) ∈ Q.freeRim := by
  set n := (Q.word ()).length
  constructor
  · rintro ⟨c, s, hc, hs, ⟨⟩, k, hk, rfl⟩
    refine ⟨k, fun ⟨c', hc', hf⟩ => ?_, k + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
    rw [Nat.mod_eq_of_lt hk.lt_length] at hc'
    obtain rfl : c = c' := Option.some.inj (hk.symm.trans hc')
    exact hc ⟨⟨(), hk.mem⟩, (), hf⟩
  · rintro ⟨k, hk, t, ht, rfl⟩
    have hkn : k % n < n := Nat.mod_lt _ hQ.length_pos
    have hside : Q.IsSide () (k % n) (Q.word ())[k % n] := List.getElem?_eq_getElem hkn
    refine ⟨_, t - k, fun hg => hk ⟨_, hside, ?_⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      (), k % n, hside, congrArg (Q.pt 1 ())
        ((polygonPoint_eq_polygonPoint_iff hQ.length_pos.ne').2 ⟨-(k / n : ℕ), ?_⟩)⟩
    · obtain ⟨⟨⟩, h⟩ := hg.2
      exact h
    · have : ((k % n : ℕ) : ℝ) + ((k / n : ℕ) : ℝ) * n = k := by
        exact_mod_cast Nat.mod_add_div' k n
      rw [Int.cast_neg, Int.cast_natCast]
      linarith

/-- A clopen part of a surface presented by a separated polygon, the boundary being the boundary
in the part, gives the boundary data at the boundary points in it. -/
theorem boundaryData_of_presentation (hi : IsEmbedding i) {Q : PolygonScheme Unit α PUnit.{1}}
    (hQ : Q.IsSeparated) {U : Set F} (hU : IsClopen U) (Φ : Q.Realisation ≃ₜ U) {Y : Set U}
    (h : IsPresentation Q Φ (Subtype.val ⁻¹' range i) Y) {a : A} (ha : i a ∈ U) :
    Nonempty (BoundaryRelation i a) ∧ (Nonempty (BoundaryMarking i a) ∨
      Subsingleton (FundamentalGroup F (i a)) ∧ ∀ y, Joined (i a) (i y) → Joined a y) :=
  boundaryData_of_polygon hi hQ hU Φ (fun q => (h.boundary q).trans (hQ.isFreePoint_iff q)) ha

end Canon
