/-
Threading along a framed knot: images under embeddings and invariance under isotopy.
-/
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.CableInvariance
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.Threading

/-!
# Threading, embeddings and isotopies

Threading polynomials along the bands of a framed link is compatible with the homomorphisms of
skein modules induced by embeddings: the image of a threading is the threading along the image
bands.  Threading one polynomial along a framed knot depends only on the isotopy class of the
knot: the parallel copies of a band move with the band along an isotopy.

## Main results

* `Skein.SkeinModule.map_thread_comp`: the induced homomorphism sends a threading along bands
  to the threading along their images.
* `Skein.FramedLink.IsotopicB.cable_const`: isotopic framed links have isotopic cables, every
  component being taken the same number of times.
* `Skein.thread_knot_eq_of_isotopicB`: threading a polynomial along two isotopic framed knots
  gives the same element of the skein module.
-/

open scoped Manifold ContDiff
open Set Polynomial

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

section Map

variable [IsManifold I ∞ M] [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- **Threading and embeddings.**  The homomorphism of skein modules induced by a smooth
injective orientation-preserving map `j` sends the threading of polynomials along a family of
bands to the threading of the same polynomials along the images of the bands under `j`. -/
theorem SkeinModule.map_thread_comp [T2Space M] [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j)
    (hinj : Function.Injective j) (ho : o.Preserves o' j) {n : ℕ} (P : Fin n → R[X])
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    SkeinModule.map o o' R A j (threadFamily o A P b) = threadFamily o' A P (fun i p => j (b i p)) := by
  unfold threadFamily
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  congr 1
  refine SkeinModule.map_mk_of_coe_eq hj hinj ho ?_
  rw [coe_cable (hb.comp_of_preserves hj hinj ho) k, coe_cable hb k]
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨b i (s, t), ⟨i, s, t, ht, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨i, s, t, ht, rfl⟩

end Map

section Isotopy

variable [IsManifold I ∞ M] [T2Space M]

/-- **Cables of isotopic framed links.**  If two framed links are isotopic, then the cables in
which every band is taken `m` times, for any parametrisations of the bands of the two links, are
isotopic. -/
theorem FramedLink.IsotopicB.cable_const {L L' : FramedLink I M} (h : L.IsotopicB L') (m : ℕ) :
    ∀ {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}, IsBandFamily I b →
      IsBandFamily I b' → (L : Set M) = bandSet b → (L' : Set M) = bandSet b' →
      (cable I b fun _ => m).IsotopicB (cable I b' fun _ => m) := by
  induction h with
  | rel L L' h =>
    intro n n' b b' hb hb' hL hL'
    obtain ⟨N, F, hF, hfam, h0, h1⟩ := h
    have hF0 : IsBandFamily I (F 0) := hfam 0 (left_mem_Icc.2 zero_le_one)
    have hF1 : IsBandFamily I (F 1) := hfam 1 (right_mem_Icc.2 zero_le_one)
    have e0 : (cable I b fun _ => m).IsotopicB (cable I (F 0) fun _ => m) :=
      FramedLink.isotopic_cable_const hF0 hb (h0.symm.trans hL) m
    have e1 : (cable I (F 1) fun _ => m).IsotopicB (cable I b' fun _ => m) :=
      FramedLink.isotopic_cable_const hb' hF1 (hL'.symm.trans h1) m
    have e : (cable I (F 0) fun _ => m).IsotopicB (cable I (F 1) fun _ => m) :=
      Relation.EqvGen.rel _ _ (FramedLink.bandIsotopic_of_cableBands_family hF hfam (fun _ => m)
        _ _ (coe_cable_eq_bandSet_cableBands hF0 _) (coe_cable_eq_bandSet_cableBands hF1 _))
    exact Relation.EqvGen.trans _ _ _ e0 (Relation.EqvGen.trans _ _ _ e e1)
  | refl L =>
    intro n n' b b' hb hb' hL hL'
    exact FramedLink.isotopic_cable_const hb' hb (hL'.symm.trans hL) m
  | symm L L' _ ih =>
    intro n n' b b' hb hb' hL hL'
    exact Relation.EqvGen.symm _ _ (ih hb' hb hL' hL)
  | trans L L' L'' _ _ ih ih' =>
    intro n n' b b' hb hb' hL hL'
    obtain ⟨n₁, b₁, hb₁, hL₁⟩ := L'.exists_bands
    exact Relation.EqvGen.trans _ _ _ (ih hb hb₁ hL hL₁) (ih' hb₁ hb' hL₁ hL')

variable (o : Manifold.Orientation I M) {R : Type*} [CommRing R] (A : Rˣ)

/-- **Threading along a framed knot is an isotopy invariant.**  If the framed knots swept out by
two bands are isotopic, threading a polynomial along one band or the other gives the same
element of the skein module. -/
theorem thread_knot_eq_of_isotopicB {β β' : ℝ × ℝ → M}
    (hβ : IsBandFamily I fun _ : Fin 1 => β) (hβ' : IsBandFamily I fun _ : Fin 1 => β')
    {L L' : FramedLink I M} (hL : (L : Set M) = bandSet fun _ : Fin 1 => β)
    (hL' : (L' : Set M) = bandSet fun _ : Fin 1 => β') (h : L.IsotopicB L') (p : R[X]) :
    threadFamily o A (fun _ : Fin 1 => p) (fun _ => β) =
      threadFamily o A (fun _ : Fin 1 => p) fun _ => β' := by
  rw [thread_knot, thread_knot]
  have hk : ∀ k : ℕ, SkeinModule.mk o R A (cable I (fun _ : Fin 1 => β) fun _ => k) =
      SkeinModule.mk o R A (cable I (fun _ : Fin 1 => β') fun _ => k) := fun k =>
    SkeinModule.mk_eq_of_isotopic o R A (h.cable_const k hβ hβ' hL hL')
  simp only [hk]

end Isotopy

end Skein
