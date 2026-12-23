/-
Decomposed cylinders along a common subdivision of two triangulations.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Proofs.Linked
import Canon.Lemmas.TuraevViro.CylinderCells.Proofs.Refinement

/-!
# Decomposed cylinders and common subdivisions

Two piecewise linear triangulations of a cylinder have a common subdivision, which is linked to both
of them.  So the properties of decomposed cylinders that the moves of Balsam and Kirillov keep pass
from one to the other, if the first triangulation refines the second one at the ends.

## Main definitions

* `TuraevViro.endFaces`: the simplices of a triangulated cylinder at its two ends.

## Main results

* `TuraevViro.HasCylinder.of_plHomeomorph`: the passage between two triangulations.
* `TuraevViro.IsCylinderTriangulation.exists_hasCylinder`: every triangulated cylinder is reached
  from the prism over a triangulated surface.
-/

open Set
open scoped Manifold

namespace Canon.Stellar

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {L : AbstractSimplicialComplex W} {K : AbstractSimplicialComplex V} {g : PLHomeomorph L K}
  {A : Set (Finset (Label W))} {e : Label W → Label V} {p : Label W → W → ℝ}

omit [Fintype W] [DecidableEq V] [DecidableEq W] in
/-- The nonzero coordinates of a centre of nonnegative vectors. -/
theorem centre_ne_zero_iff {ι : Type*} {s : Finset ι} {q : ι → W → ℝ} (hq : ∀ x ∈ s, 0 ≤ q x)
    {w : W} : (∑ x ∈ s, (s.card : ℝ)⁻¹ • q x) w ≠ 0 ↔ ∃ x ∈ s, q x w ≠ 0 := by
  rw [Finset.sum_apply]
  have := Finset.sum_eq_zero_iff_of_nonneg (s := s) (f := fun x => ((s.card : ℝ)⁻¹ • q x) w)
    fun x hx => mul_nonneg (inv_nonneg.2 s.card.cast_nonneg) (hq x hx w)
  rw [ne_eq, this]
  push Not
  refine exists_congr fun x => and_congr_right fun hx => ?_
  have : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hx)
  simp [this]

/-- A simplex of the common subdivision has a point inside.  The union of the carriers of its
vertices carries this point, on either side. -/
theorem exists_inner_point (hc : Carried carrier (baseFaces L) A)
    (hp : ∀ x ∈ verts A,
      p x ∈ closedSimplex (carrier x) ∧ g.toFun (p x) ∈ closedSimplex (carrier (e x)))
    (hlin : ∀ s ∈ A, ∀ a : Label W → ℝ, (∀ x ∈ s, 0 ≤ a x) → ∑ x ∈ s, a x = 1 →
      g.toFun (∑ x ∈ s, a x • p x) = ∑ x ∈ s, a x • g.toFun (p x))
    (hs : ∀ x ∈ verts A, (∀ w, w ∈ carrier x ↔ p x w ≠ 0) ∧
      ∀ v, v ∈ carrier (e x) ↔ g.toFun (p x) v ≠ 0)
    {s : Finset (Label W)} (hsA : s ∈ A) (hne : s.Nonempty) :
    ∃ z ∈ L.stdRealization, (∀ w, z w ≠ 0 ↔ w ∈ s.biUnion carrier) ∧
      ∀ v, g.toFun z v ≠ 0 ↔ v ∈ (s.image e).biUnion carrier := by
  have hv (x) (hx : x ∈ s) : x ∈ verts A := ⟨s, hsA, hx⟩
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hne)
  have h1 : ∑ _x ∈ s, (s.card : ℝ)⁻¹ = 1 := by simp [hcard]
  have hz (w) : (∑ x ∈ s, (s.card : ℝ)⁻¹ • p x) w ≠ 0 ↔ w ∈ s.biUnion carrier := by
    rw [centre_ne_zero_iff fun x hx => (hp x (hv x hx)).1.1.1, Finset.mem_biUnion]
    exact exists_congr fun x => and_congr_right fun hx => ((hs x (hv x hx)).1 w).symm
  refine ⟨∑ x ∈ s, (s.card : ℝ)⁻¹ • p x, mem_iUnion₂.2 ⟨s.biUnion carrier, (hc s hsA).resolve_left
    ?_, ?_, fun w hw => not_not.1 fun h => hw ((hz w).1 h)⟩, hz, fun v => ?_⟩
  · exact (hne.biUnion fun x _ => carrier_nonempty x).ne_empty
  · exact (convex_stdSimplex ℝ W).sum_mem (fun _ _ => inv_nonneg.2 s.card.cast_nonneg) h1
      fun x hx => (hp x (hv x hx)).1.1
  · rw [hlin s hsA _ (fun _ _ => inv_nonneg.2 s.card.cast_nonneg) h1,
      centre_ne_zero_iff fun x hx => (hp x (hv x hx)).2.1.1, Finset.image_biUnion,
      Finset.mem_biUnion]
    exact exists_congr fun x => and_congr_right fun hx => ((hs x (hv x hx)).2 v).symm

end Canon.Stellar

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {Q : TriangulationB X}

theorem simplex_empty_subset (s : Set X) : Q.simplex ∅ ⊆ s := by
  rintro _ ⟨x, hx, rfl⟩
  have := hx.1.2
  simp [hx.2] at this

/-- The points of the prism at the height `0`. -/
theorem prismTriangulation_snd_eq_zero_iff {z : Q.prismComplex.stdRealization} :
    (Q.prismTriangulation.toHomeomorph z).2 = 0 ↔ ∀ k, z.1 (Fin.natAdd _ k) = 0 := by
  have h : 0 ≤ z.1 := (Q.prismComplex.realization_subset_stdSimplex z.2).1
  have := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun k _ => h (Fin.natAdd _ k)
  exact Subtype.ext_iff.trans (this.trans (by simp))

/-- The points of the prism at the height `1`. -/
theorem prismTriangulation_snd_eq_one_iff {z : Q.prismComplex.stdRealization} :
    (Q.prismTriangulation.toHomeomorph z).2 = 1 ↔ ∀ k, z.1 (Fin.castAdd _ k) = 0 := by
  have h := Q.prismComplex.realization_subset_stdSimplex z.2
  have h₁ := (Fin.sum_univ_add z.1).symm.trans h.2
  have := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun k _ => h.1 (Fin.castAdd _ k)
  refine Subtype.ext_iff.trans (Iff.trans ?_ (this.trans (by simp)))
  change ∑ k, z.1 (Fin.natAdd _ k) = 1 ↔ _
  constructor <;> intro h <;> linarith

end TriangulationB

namespace TuraevViro

open BordismPresentation.StringNet Canon.Stellar DecomposedCylinder PreAbstractSimplicialComplex

section Ends

variable {S : Type*} [TopologicalSpace S] {T : TriangulationB (S × Icc (0 : ℝ) 1)}

variable (T) in
/-- The simplices at the heights `0` and `1`, with the empty set. -/
def endFaces : Set (Finset (Fin T.numVertices)) :=
  {s | ∃ i : Icc (0 : ℝ) 1, (i = 0 ∨ i = 1) ∧ T.simplex s ⊆ Prod.snd ⁻¹' {i}}

theorem isLowerSet_endFaces : IsLowerSet (endFaces T) :=
  fun _ _ hts ⟨i, hi, hs⟩ => ⟨i, hi, (T.simplex_mono hts).trans hs⟩

theorem empty_mem_endFaces : ∅ ∈ endFaces T :=
  ⟨0, .inl rfl, TriangulationB.simplex_empty_subset _⟩

/-- The simplices of a prism at its two ends. -/
theorem mem_endFaces_prismTriangulation_iff {Q : TriangulationB S}
    {s : Finset (Fin (Q.numVertices + Q.numVertices))} (hs : s ∈ Q.prismTriangulation.faces) :
    s ∈ endFaces Q.prismTriangulation ↔
      (∃ a ∈ Q.faces, a.image (Fin.castAdd Q.numVertices) = s) ∨
        ∃ a ∈ Q.faces, a.image (Fin.natAdd Q.numVertices) = s := by
  have hz {f : Fin Q.numVertices → Fin (Q.numVertices + Q.numVertices)} {k}
      (hk : ∀ j, f j ≠ k) {a : Finset (Fin Q.numVertices)} {z : Q.prismComplex.stdRealization}
      (hz : z.1 ∈ AbstractSimplicialComplex.closedFace (a.image f)) : z.1 k = 0 :=
    hz.2 k fun h => have ⟨j, _, hj⟩ := Finset.mem_image.1 h; hk j hj
  constructor
  · rintro ⟨i, hi, hsi⟩
    have hv {k l} (h : (Q.prismComplex.vertex k).1 l = 0) : k ≠ l := by
      rintro rfl
      rw [AbstractSimplicialComplex.coe_vertex, Pi.single_eq_same] at h
      exact one_ne_zero h
    have hv' {k} (hk : k ∈ s) :
        (Q.prismTriangulation.toHomeomorph (Q.prismComplex.vertex k)).2 = i := by
      refine hsi ⟨_, ⟨Q.prismComplex.realization_subset_stdSimplex (Subtype.property _),
        fun l hl => ?_⟩, rfl⟩
      rw [AbstractSimplicialComplex.coe_vertex]
      exact Pi.single_eq_of_ne (ne_of_mem_of_not_mem hk hl).symm _
    have him {f : Fin Q.numVertices → Fin (Q.numVertices + Q.numVertices)}
        (h : ∀ k ∈ s, f (TriangulationB.prismProj _ k) = k) :
        ∃ a ∈ Q.faces, a.image f = s :=
      ⟨_, hs.1, Finset.image_image.trans ((Finset.image_congr h).trans Finset.image_id)⟩
    refine hi.imp (fun hi => him fun k hk => ?_) fun hi => him fun k hk => ?_
    · have h := TriangulationB.prismTriangulation_snd_eq_zero_iff.1 ((hv' hk).trans hi)
      induction k using Fin.addCases with
      | left j => rw [TriangulationB.prismProj_castAdd]
      | right j => exact absurd rfl (hv (h j))
    · have h := TriangulationB.prismTriangulation_snd_eq_one_iff.1 ((hv' hk).trans hi)
      induction k using Fin.addCases with
      | left j => exact absurd rfl (hv (h j))
      | right j => rw [TriangulationB.prismProj_natAdd]
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · refine ⟨0, .inl rfl, ?_⟩
      rintro _ ⟨z, h, rfl⟩
      exact TriangulationB.prismTriangulation_snd_eq_zero_iff.2 fun k =>
        hz (fun j => TriangulationB.castAdd_ne_natAdd j k) h
    · refine ⟨1, .inr rfl, ?_⟩
      rintro _ ⟨z, h, rfl⟩
      exact TriangulationB.prismTriangulation_snd_eq_one_iff.2 fun k =>
        hz (fun j => (TriangulationB.castAdd_ne_natAdd k j).symm) h

end Ends

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {L T : TriangulationB (S × Icc (0 : ℝ) 1)} {q : DecomposedCylinder σ → Prop}

/-- The ends of a decomposed cylinder are carried by another triangulation. -/
theorem HasCylinder.of_subset {V : Type} [DecidableEq V] {p : V}
    {C : PreAbstractSimplicialComplex V} {car : V → Finset (Fin L.numVertices)}
    {car' : V → Finset (Fin T.numVertices)} (h : HasCylinder L p car q C)
    (hc : ∀ a b c, {a, b, c, p} ∈ C.faces →
      L.simplex (car a ∪ car b ∪ car c) ⊆ T.simplex (car' a ∪ car' b ∪ car' c)) :
    HasCylinder T p car' q C := by
  obtain ⟨P, hC, hP, X, κ, out, hX, hcar, hq⟩ := h
  have key (y) : {(out y).1.1, (out y).1.2.1, (out y).1.2.2, p} ∈ C.faces := by
    have : out y ∈ ((hP.isPositiveOrder hC).darts p).outer := hX.range_out ▸ mem_range_self y
    have := (hP.1 _ this).2
    rwa [image_vec] at this
  exact ⟨P, hC, hP, X, κ, out, hX, ⟨fun x => (hcar.source_cell x).trans (hc _ _ _ (key _)),
    fun x => (hcar.target_cell x).trans (hc _ _ _ (key _))⟩, hq⟩

/-- **From one triangulation of a cylinder to another one.**  The map `g` keeps all points of the
cylinder where they are, and `L` refines `T` at the ends. -/
theorem HasCylinder.of_plHomeomorph [T2Space S] {g : Canon.PLHomeomorph L.complex T.complex}
    (hg : ∀ z : L.complex.stdRealization,
      T.toHomeomorph ⟨g.toFun z, g.mapsTo z.2⟩ = L.toHomeomorph z)
    (hend : ∀ z : L.complex.stdRealization,
      (L.toHomeomorph z).2 = 0 ∨ (L.toHomeomorph z).2 = 1 →
        (Finset.univ.filter fun i => z.1 i ≠ 0) ∈ endFaces L ∧
        (Finset.univ.filter fun i => g.toFun z i ≠ 0) ∈ endFaces T ∧
        L.simplex (Finset.univ.filter fun i => z.1 i ≠ 0) ⊆
          T.simplex (Finset.univ.filter fun i => g.toFun z i ≠ 0))
    (hq : ∀ X Y, Erases X Y → (q X ↔ q Y))
    (h : HasCylinder L none (fun x => x.elim ∅ carrier) q
      (generated (closeUp carrier (endFaces L) (labelledFaces L.complex)))) :
    HasCylinder T none (fun x => x.elim ∅ carrier) q
      (generated (closeUp carrier (endFaces T) (labelledFaces T.complex))) := by
  obtain ⟨A, e, p, hLA, he, hTA, hp, hlin, hs⟩ := exists_common_subdivision g
  have hA : IsComplex A :=
    (isComplex_iff_of_linked hLA).1 (isComplex_image (isComplex_baseFaces _) _)
  have key {s} (hsA : s ∈ A) :
      ((s.image e).biUnion carrier ∈ endFaces T ↔ s.biUnion carrier ∈ endFaces L) ∧
        (s.biUnion carrier ∈ endFaces L →
          L.simplex (s.biUnion carrier) ⊆ T.simplex ((s.image e).biUnion carrier)) := by
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨iff_of_true empty_mem_endFaces empty_mem_endFaces,
        fun _ => TriangulationB.simplex_empty_subset _⟩
    obtain ⟨z, hz, hzL, hzT⟩ := exists_inner_point hLA.carried_of_base hp hlin hs hsA hne
    have hend := hend ⟨z, hz⟩
    simp only [hzL, hzT, Finset.filter_mem_eq_inter, Finset.univ_inter] at hend
    have h₁ (h : s.biUnion carrier ∈ endFaces L) :=
      have ⟨i, hi, h⟩ := h
      have hzi : (L.toHomeomorph ⟨z, hz⟩).2 = i := h ⟨⟨z, hz⟩,
        ⟨L.complex.realization_subset_stdSimplex hz, fun w hw => not_not.1
          fun h => hw ((hzL w).1 h)⟩, rfl⟩
      hend (hzi ▸ hi)
    refine ⟨⟨fun ⟨i, hi, h⟩ => ?_, fun h => (h₁ h).2.1⟩, fun h => (h₁ h).2.2⟩
    have hzi : (L.toHomeomorph ⟨z, hz⟩).2 = i := h ⟨⟨g.toFun z, g.mapsTo hz⟩,
      ⟨T.complex.realization_subset_stdSimplex (g.mapsTo hz),
        fun w hw => not_not.1 fun h => hw ((hzT w).1 h)⟩, hg ⟨z, hz⟩⟩
    exact (hend (hzi ▸ hi)).1
  rw [hasCylinder_iff_of_linked hq isLowerSet_endFaces empty_mem_endFaces hTA,
    closeUp_image_of_iff fun s hs => (key hs).1,
    generated_image (hA.closeUp isLowerSet_endFaces empty_mem_endFaces),
    hasCylinder_map_iff (car := fun x => x.elim ∅ (carrier ∘ e))]
  · rw [hasCylinder_iff_of_linked hq isLowerSet_endFaces empty_mem_endFaces hLA] at h
    refine h.of_subset fun a b c habc => ?_
    have := (mem_generated (hA.closeUp isLowerSet_endFaces empty_mem_endFaces)).1 habc
    have hu {V : Type} [DecidableEq V] (f : Label (Fin L.numVertices) → Finset V) :
        a.elim ∅ f ∪ b.elim ∅ f ∪ c.elim ∅ f = (Finset.eraseNone {a, b, c, none}).biUnion f := by
      ext v
      cases a <;> cases b <;> cases c <;> simp
    simp only [hu]
    convert (key this.2.1).2 (this.2.2 (by simp)) using 2
    rw [Finset.image_biUnion]
    rfl
  · exact (injOn_map_verts_closeUp he).mono vertices_generated_subset
  · simp
  · rintro (_ | x) _
    exacts [rfl, rfl]

/-- **From the prism over a triangulated surface to a triangulated cylinder.**  The moves of Balsam
and Kirillov lead from one to the other. -/
theorem IsCylinderTriangulation.exists_hasCylinder {D V E F D' V' E' F' : Type} [Finite D]
    [Finite D'] {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
    {base : {b : F → D // ∀ f, M.face (b f) = f}} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'}
    {W : CombinatorialCobordism M M'} {v : (Σ p, W.manifold.Dart p) → Fin 4 → Fin T.numVertices}
    (h : IsCylinderTriangulation Δ Δ' W T v) :
    ∃ Q : TriangulationB S, PL.IsPLMap 𝓘(ℝ, ℂ) Q.toHomeomorph ∧
      ∀ q : DecomposedCylinder σ → Prop, (∀ X Y, Erases X Y → (q X ↔ q Y)) →
        HasCylinder Q.prismTriangulation none (fun x => x.elim ∅ carrier) q
          (generated (closeUp carrier (endFaces Q.prismTriangulation)
            (labelledFaces Q.prismTriangulation.complex))) →
        HasCylinder T none (fun x => x.elim ∅ carrier) q
          (generated (closeUp carrier (endFaces T) (labelledFaces T.complex))) := by
  have : T2Space (S × Icc (0 : ℝ) 1) := T.toHomeomorph.symm.isEmbedding.t2Space
  have : T2Space S := (isEmbedding_prodMkLeft (0 : Icc (0 : ℝ) 1)).t2Space
  obtain ⟨Q, hQ, hp⟩ := h.exists_refinement
  obtain ⟨h₁, h₂⟩ := TriangulationB.isPLMap_prismTriangulation hQ
  obtain ⟨g, hg⟩ := TriangulationB.exists_plHomeomorph h₁ h₂ h.isPLMap_fst h.isPLMap_snd
  refine ⟨Q, hQ, fun q => HasCylinder.of_plHomeomorph hg fun z hz => ?_⟩
  set i := (Q.prismTriangulation.toHomeomorph z).2 with hi
  set x := (Q.prismMap z).1 with hx
  have hL (z' : Q.prismComplex.stdRealization) (hz' : ∀ k, z.1 k = 0 → z'.1 k = 0) :
      (Q.prismTriangulation.toHomeomorph z').2 = i := by
    rcases hz with h | h <;> rw [h]
    · exact TriangulationB.prismTriangulation_snd_eq_zero_iff.2 fun k =>
        hz' _ (TriangulationB.prismTriangulation_snd_eq_zero_iff.1 h k)
    · exact TriangulationB.prismTriangulation_snd_eq_one_iff.2 fun k =>
        hz' _ (TriangulationB.prismTriangulation_snd_eq_one_iff.1 h k)
  refine ⟨⟨i, hz, ?_⟩, ⟨i, hz, ?_⟩, ?_⟩
  · rintro _ ⟨z', hz', rfl⟩
    exact hL z' fun k hk => hz'.2 k (by simpa using hk)
  · obtain ⟨s, hs, ⟨y, hy, hys⟩, hsi⟩ := h.exists_mem_simplex hz (Q.toHomeomorph x)
    refine (T.simplex_mono fun w hw => ?_).trans (hsi.trans (range_subset_iff.2 fun _ => rfl))
    obtain rfl : y = ⟨g.toFun z.1, g.mapsTo z.2⟩ :=
      T.toHomeomorph.injective (hys.trans (hg z).symm)
    exact by_contra fun h => (Finset.mem_filter.1 hw).2 (hy.2 w h)
  · rintro _ ⟨z', hz', rfl⟩
    have hz' (k) (hk : z.1 k = 0) : z'.1 k = 0 := hz'.2 k (by simpa using hk)
    obtain ⟨q, hq⟩ := hp i hz
    have hgz : T.toHomeomorph.symm (Q.toHomeomorph x, i) = ⟨g.toFun z.1, g.mapsTo z.2⟩ :=
      T.toHomeomorph.symm_apply_eq.2 (hg z).symm
    have hi' : Q.prismTriangulation.toHomeomorph z' = (Q.toHomeomorph (Q.prismMap z').1, i) :=
      Prod.ext rfl (hL z' hz')
    refine ⟨T.toHomeomorph.symm (Q.prismTriangulation.toHomeomorph z'),
      ⟨T.complex.realization_subset_stdSimplex (Subtype.property _), fun w hw => by_contra fun h =>
        hw (Finset.mem_filter.2 ⟨Finset.mem_univ w, ?_⟩)⟩, T.toHomeomorph.apply_symm_apply _⟩
    rw [hi'] at h
    obtain ⟨j, hj, hqj⟩ := ((hq _).2 w).1 h
    have := ((hq x).2 w).2 ⟨j, fun h => hj ?_, hqj⟩
    · rwa [hgz] at this
    have hpos := (Q.prismComplex.realization_subset_stdSimplex z.2).1
    obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (hpos _) (hpos _)).1 h
    exact (congrArg₂ (· + ·) (hz' _ h₁) (hz' _ h₂)).trans (zero_add 0)

end TuraevViro
