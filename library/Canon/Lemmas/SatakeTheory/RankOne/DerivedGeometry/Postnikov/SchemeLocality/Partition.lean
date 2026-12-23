import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.SchemeLocality.OpenAt
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph

/-!
# Points that split into points of given Zariski opens

For Zariski opens `P i` of a left fibration over animated algebras, the points whose spectrum is
split into closed-open parts, the `i`-th inside the open of `P i`, for `i` below a bound.  They are
closed under targets of edges, and under sources of edges that are homeomorphisms on spectra, as
are the maps with a retraction with nilpotent kernel.

## Main definitions and results

* `DerivedGeometry.isHomeomorph_comap_of_retraction`: maps with nilpotent retraction.
* `DerivedGeometry.partitionSet`: the points.
* `DerivedGeometry.mem_partitionSet_iff_of_isHomeomorph`: detection along edges.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat SSet

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

/-- A ring map with a retraction with nilpotent kernel is a homeomorphism on spectra. -/
theorem isHomeomorph_comap_of_retraction {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (π : S →+* R) (h : π.comp f = RingHom.id R) (hk : IsNilpotent (RingHom.ker π)) :
    IsHomeomorph (PrimeSpectrum.comap f) := by
  obtain ⟨m, hm⟩ := hk
  have hnil : RingHom.ker π ≤ nilradical S := fun x hx => ⟨m, by
    have := Ideal.pow_mem_pow hx m
    rwa [hm] at this⟩
  have hπ : IsHomeomorph (PrimeSpectrum.comap π) :=
    PrimeSpectrum.isHomeomorph_comap π
      (fun x => ⟨1, one_pos, f x, by rw [pow_one, ← RingHom.comp_apply, h, RingHom.id_apply]⟩) hnil
  have hid : PrimeSpectrum.comap f ∘ PrimeSpectrum.comap π = id := funext fun q => by
    rw [Function.comp_apply, ← PrimeSpectrum.comap_comp_apply, h]
    rfl
  let e := hπ.homeomorph
  have hf : PrimeSpectrum.comap f = e.symm := funext fun q => by
    obtain ⟨r, rfl⟩ := hπ.surjective q
    exact (congrFun hid r).trans (e.symm_apply_apply r).symm
  exact hf ▸ e.symm.isHomeomorph

variable {k : Type u} [CommRing k] {W : Over (animatedAlgebras k : SSet.{u + 1})} {n : ℕ}
  {P : Fin n → Set (W.left _⦋0⦌)}
  (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) W.hom (P i))

/-- The points split into points of the opens of index below `m`. -/
def partitionSet (m : ℕ) : Set (W.left _⦋0⦌) :=
  {x | ∃ g : LocallyConstant (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) W.hom x))
    (Fin n), ∀ q, (g q : ℕ) < m ∧ q ∈ openAt (hP (g q)) x}

variable {hP} {m : ℕ}

/-- The points of an open of small index are split. -/
theorem subset_partitionSet {i : Fin n} (hi : (i : ℕ) < m) : P i ⊆ partitionSet hP m :=
  fun _ hx => ⟨LocallyConstant.const _ i, fun q =>
    ⟨hi, (mem_iff_openAt_eq_univ (hP i)).1 hx q⟩⟩

/-- Splitting is monotone. -/
theorem partitionSet_mono {m' : ℕ} (h : m ≤ m') : partitionSet hP m ⊆ partitionSet hP m' :=
  fun _ ⟨g, hg⟩ => ⟨g, fun q => ⟨(hg q).1.trans_le h, (hg q).2⟩⟩

/-- With one index, a split point lies in that open. -/
theorem partitionSet_one_subset {i : Fin n} (hi : (i : ℕ) = 0) : partitionSet hP 1 ⊆ P i :=
  fun _ ⟨g, hg⟩ => (mem_iff_openAt_eq_univ (hP i)).2 fun q => by
    have h : g q = i := Fin.ext (by have := (hg q).1; omega)
    exact h ▸ (hg q).2

/-- **Split points are closed under targets.** -/
theorem partitionSet_forward (hW : leftFibrations W.hom) (x y : W.left _⦋0⦌) (e : Edge x y)
    (hx : x ∈ partitionSet hP m) : y ∈ partitionSet hP m := by
  obtain ⟨g, hg⟩ := hx
  let f := (pointMap (animatedAlgebras.piZero k) W.hom e).hom.toRingHom
  exact ⟨g.comap ⟨PrimeSpectrum.comap f, PrimeSpectrum.continuous_comap f⟩, fun q =>
    ⟨(hg _).1, (mem_openAt_of_edge (hP _) hW e q).2 (hg _).2⟩⟩

/-- **Split points are detected along edges that are homeomorphisms on spectra.** -/
theorem mem_partitionSet_iff_of_isHomeomorph (hW : leftFibrations W.hom) {x y : W.left _⦋0⦌}
    (e : Edge x y) (he : IsHomeomorph (PrimeSpectrum.comap
      (pointMap (animatedAlgebras.piZero k) W.hom e).hom.toRingHom)) :
    x ∈ partitionSet hP m ↔ y ∈ partitionSet hP m := by
  refine ⟨partitionSet_forward hW x y e, fun ⟨g, hg⟩ => ?_⟩
  let h := he.homeomorph
  refine ⟨g.comap ⟨h.symm, h.symm.continuous⟩, fun q => ⟨(hg _).1, ?_⟩⟩
  have := (mem_openAt_of_edge (hP _) hW e (h.symm q)).1 (hg _).2
  rwa [show PrimeSpectrum.comap _ (h.symm q) = q from h.apply_symm_apply q] at this

/-- **An open is detected along edges that are homeomorphisms on spectra.** -/
theorem mem_iff_of_isHomeomorph (hW : leftFibrations W.hom) {Q : Set (W.left _⦋0⦌)}
    (hQ : IsZariskiOpen (animatedAlgebras.piZero k) W.hom Q) {x y : W.left _⦋0⦌}
    (e : Edge x y) (he : IsHomeomorph (PrimeSpectrum.comap
      (pointMap (animatedAlgebras.piZero k) W.hom e).hom.toRingHom)) : x ∈ Q ↔ y ∈ Q := by
  refine ⟨hQ.mem_of_edge e, fun hy => (mem_iff_openAt_eq_univ hQ).2 fun q => ?_⟩
  obtain ⟨r, rfl⟩ := he.surjective q
  exact (mem_openAt_of_edge hQ hW e r).1 ((mem_iff_openAt_eq_univ hQ).1 hy r)

end SatakeTheory.RankOne.DerivedGeometry

end
