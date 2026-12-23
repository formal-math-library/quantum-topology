/-
The rim of a surface in a polyhedral 3-manifold.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.CommonTriangulation
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.TopManifold.Boundary
import Canon.TopManifold.Submanifold

/-!
# The rim of a surface

A proper surface meets the boundary of a 3-manifold in a set that receives no injective image of
an open piece of the plane, since a boundary chart puts it on a line. So if manifold and surface
are polyhedra, the rim is a finite graph of segments.

## Main results

* `Manifold3.Hyperbolisation.not_injOn_mapsTo_rim`.
* `Manifold3.Hyperbolisation.exists_rim_graph`.
-/

open Set Geometry Geometry.SimplicialComplex TopManifold

namespace Manifold3.Hyperbolisation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- No open set of the plane goes injectively into the rim of a proper surface. -/
theorem not_injOn_mapsTo_rim {A S : Set E}
    (hp : IsProperSubmanifold 3 2 (Subtype.val ⁻¹' S : Set A))
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hne : U.Nonempty)
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : ContinuousOn f U) (hinj : InjOn f U) :
    ¬MapsTo f U (S ∩ Subtype.val '' boundary 3 A) := by
  classical
  intro hm
  obtain ⟨u, hu⟩ := hne
  obtain ⟨hxS, x, hxb, hxu⟩ := hm hu
  have hA : ∀ v ∈ U, f v ∈ A := fun v hv => by
    obtain ⟨-, y, -, hy⟩ := hm hv
    exact hy ▸ y.2
  let g : EuclideanSpace ℝ (Fin 2) → A := fun v => if h : f v ∈ A then ⟨f v, h⟩ else x
  have hg : EqOn (Subtype.val ∘ g) f U := fun v hv => by simp [g, hA v hv]
  have hgc : ContinuousOn g U :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.2 (hf.congr hg)
  have hgu : g u = x := Subtype.ext ((hg hu).trans hxu.symm)
  rcases hp.2.2 x (show (x : E) ∈ S from hxu ▸ hxS) with ⟨Φ, hx, -⟩ | ⟨-, Φ, hx, -, hΦ⟩
  · exact notMem_boundary_of_mem_source Φ hx hxb
  set V := U ∩ g ⁻¹' Φ.source
  have hV : IsOpen V := hgc.isOpen_inter_preimage hU Φ.open_source
  have hline : ∀ v ∈ V, (Φ (g v)).1 0 = 0 ∧ (Φ (g v)).1 2 = 0 := fun v hv => by
    obtain ⟨hvS, y, hyb, hy⟩ := hm hv.1
    have hyv : g v = y := Subtype.ext ((hg hv.1).trans hy.symm)
    refine ⟨(mem_boundary_iff_of_mem_source Φ hv.2).1 (hyv ▸ hyb), ?_⟩
    have hmem : Φ (g v) ∈ Φ '' (Φ.source ∩ Subtype.val ⁻¹' S) := mem_image_of_mem _
      ⟨hv.2, show (g v : E) ∈ S by rw [show (g v : E) = f v from hg hv.1]; exact hvS⟩
    rw [hΦ] at hmem
    exact hmem.2 2 le_rfl
  have hc : Continuous fun z : EuclideanHalfSpace 3 => z.1 1 := by fun_prop
  have hle := Brouwer.finrank_le_of_continuousOn_injOn hV
    (f := fun v => (Φ (g v)).1 1) ⟨u, hu, show g u ∈ Φ.source from hgu.symm ▸ hx⟩
    (hc.comp_continuousOn (Φ.continuousOn.comp (hgc.mono inter_subset_left) fun v hv => hv.2))
    fun v hv w hw h => by
      have e : Φ (g v) = Φ (g w) := by
        refine Subtype.ext (PiLp.ext fun i => ?_)
        fin_cases i
        · exact (hline v hv).1.trans (hline w hw).1.symm
        · exact h
        · exact (hline v hv).2.trans (hline w hw).2.symm
      exact hinj hv.1 hw.1 (by
        rw [← hg hv.1, ← hg hw.1, Function.comp_apply, Function.comp_apply,
          Φ.injOn hv.2 hw.2 e])
  simp at hle

/-- An independent set with at least three points has its hull outside the rim. -/
theorem card_le_two_of_convexHull_subset_rim {A S : Set E}
    (hp : IsProperSubmanifold 3 2 (Subtype.val ⁻¹' S : Set A)) {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E))
    (hR : convexHull ℝ (s : Set E) ⊆ S ∩ Subtype.val '' boundary 3 A) : s.card ≤ 2 := by
  by_contra! h
  obtain ⟨ι⟩ : Nonempty (Fin 3 ↪ s) := Function.Embedding.nonempty_of_card_le (by simpa using Nat.succ_le_of_lt h)
  have hi : AffineIndependent ℝ fun i => (ι i : E) := hs.comp_embedding ι
  let p : Fin 3 → E := fun i => ι i
  let f : EuclideanSpace ℝ (Fin 2) → E := fun u =>
    (1 - u 0 - u 1) • p 0 + u 0 • p 1 + u 1 • p 2
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {u | 0 < u 0 ∧ 0 < u 1 ∧ u 0 + u 1 < 1}
  have hU : IsOpen U := by
    simp only [U, ofPred_and]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))
  have hmaps : MapsTo f U (S ∩ Subtype.val '' boundary 3 A) := fun u hu => by
    refine hR ?_
    have := (convex_convexHull ℝ (s : Set E)).sum_mem
      (w := ![1 - u 0 - u 1, u 0, u 1]) (t := Finset.univ) (z := p)
      (fun i _ => by fin_cases i <;> simp <;> linarith [hu.1, hu.2.1, hu.2.2])
      (by simp [Fin.sum_univ_three]; ring) fun i _ => subset_convexHull ℝ _ (ι i).2
    simpa [Fin.sum_univ_three, f] using this
  refine not_injOn_mapsTo_rim hp hU
    ⟨WithLp.toLp 2 ![1 / 4, 1 / 4], by norm_num [U]⟩ (by fun_prop) (fun u _ v _ huv => ?_) hmaps
  set w : Fin 3 → ℝ := ![(v 0 - u 0) + (v 1 - u 1), u 0 - v 0, u 1 - v 1]
  have hw0 : ∑ i, w i = 0 := by simp [w, Fin.sum_univ_three]; ring
  have hwp : ∑ i, w i • p i = 0 := by
    rw [← sub_eq_zero.2 huv]
    simp only [w, f, Fin.sum_univ_three, Matrix.cons_val]
    module
  have h0 := affineIndependent_iff.1 hi Finset.univ w hw0 hwp
  refine PiLp.ext fun i => ?_
  fin_cases i
  · simpa [w, sub_eq_zero] using h0 1 (Finset.mem_univ _)
  · simpa [w, sub_eq_zero] using h0 2 (Finset.mem_univ _)

variable [FiniteDimensional ℝ E]

/-- **The rim of a polyhedral proper surface in a polyhedral 3-manifold is a finite graph**: a
compact polyhedron covered by finitely many segments and points. -/
theorem exists_rim_graph {A S : Set E} (hA : IsCompactPolyhedron A) (hS : IsCompactPolyhedron S)
    (hSA : S ⊆ A) (hM : IsTopologicalManifold 3 A)
    (hp : IsProperSubmanifold 3 2 (Subtype.val ⁻¹' S : Set A)) :
    IsCompactPolyhedron (S ∩ Subtype.val '' boundary 3 A) ∧
      ∃ 𝒯 : Set (Finset E), 𝒯.Finite ∧ (∀ t ∈ 𝒯, t.card ≤ 2) ∧
        S ∩ Subtype.val '' boundary 3 A = ⋃ t ∈ 𝒯, convexHull ℝ (t : Set E) := by
  classical
  set B := Subtype.val '' boundary 3 A
  obtain ⟨K, hK, -, hfull⟩ := Canon.CommonTriangulation.exists_triangulation hA (B := ![S, B])
    (Fin.forall_fin_two.2 ⟨hS, Canon.CommonTriangulation.isCompactPolyhedron_boundary hA hM⟩)
    (Fin.forall_fin_two.2 ⟨hSA, Subtype.coe_image_subset A _⟩)
  have hfS : ⋃ s ∈ {s ∈ K.faces | ↑s ⊆ S}, convexHull ℝ (s : Set E) = S := hfull 0
  have hfB : ⋃ s ∈ {s ∈ K.faces | ↑s ⊆ B}, convexHull ℝ (s : Set E) = B := hfull 1
  set 𝒯 := {s ∈ K.faces | ↑s ⊆ S ∧ ↑s ⊆ B}
  have h𝒯 : 𝒯.Finite := hK.subset (sep_subset _ _)
  have hin : ∀ s ∈ 𝒯, convexHull ℝ (s : Set E) ⊆ S ∩ B := fun s hs => subset_inter
    ((subset_biUnion_of_mem (u := fun t : Finset E => convexHull ℝ (t : Set E))
      (show s ∈ {s ∈ K.faces | ↑s ⊆ S} from ⟨hs.1, hs.2.1⟩)).trans hfS.subset)
    ((subset_biUnion_of_mem (u := fun t : Finset E => convexHull ℝ (t : Set E))
      (show s ∈ {s ∈ K.faces | ↑s ⊆ B} from ⟨hs.1, hs.2.2⟩)).trans hfB.subset)
  have heq : S ∩ B = ⋃ t ∈ 𝒯, convexHull ℝ (t : Set E) := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset hin)
    obtain ⟨a, ⟨ha, haS⟩, hxa⟩ := mem_iUnion₂.1 (hfS.symm.subset hx.1)
    obtain ⟨b, ⟨hb, hbB⟩, hxb⟩ := mem_iUnion₂.1 (hfB.symm.subset hx.2)
    have hx' := K.inter_subset_convexHull ha hb ⟨hxa, hxb⟩
    rw [← Finset.coe_inter] at hx'
    have hne : (a ∩ b).Nonempty :=
      Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hx'⟩)
    exact mem_biUnion (x := a ∩ b) ⟨K.down_closed ha Finset.inter_subset_left hne,
      (Finset.coe_subset.2 Finset.inter_subset_left).trans haS,
      (Finset.coe_subset.2 Finset.inter_subset_right).trans hbB⟩ hx'
  exact ⟨heq ▸ Canon.GluingSpines.isCompactPolyhedron_biUnion_convexHull h𝒯, 𝒯, h𝒯,
    fun s hs => card_le_two_of_convexHull_subset_rim hp (K.indep hs.1) (hin s hs), heq⟩

end Manifold3.Hyperbolisation
