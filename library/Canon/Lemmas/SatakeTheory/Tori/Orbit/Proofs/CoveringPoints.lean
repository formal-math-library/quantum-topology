import Canon.Lemmas.DerivedGeometry.ZariskiDescent.BasicCovers

/-!
# Derived stacks are local along covering sets of points

Let a set of points of a prestack be closed under maps and contain, near each prime of the ring of
each point, the points where some function outside the prime is invertible.  Then a map from the
prestack of these points to a derived stack extends, uniquely up to equivalence, to all points.

See more: Toën–Vezzosi, *Homotopical algebraic geometry II*, 1.3.2.

## Main results

* `SatakeTheory.Tori.isLocalAlong_fullSubcomplex`
-/

universe u

open CategoryTheory Simplicial Opposite DerivedGeometry
open InfinityCat.LeftLocalization hiding edgeClass

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **A derived stack is local along a set of points that covers.** -/
theorem isLocalAlong_fullSubcomplex (hT : InfinityCat.IsEquivalence (toAnimated k))
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : IsDerivedStack W) {X : SSet.{u + 1}}
    {p : X ⟶ animatedAlgebras k} (hp : SSet.leftFibrations p) {P : Set (X _⦋0⦌)}
    (hP : ∀ {a b : X _⦋0⦌}, SSet.Edge a b → a ∈ P → b ∈ P)
    (h : ∀ (x : X _⦋0⦌) (q : Ideal (pointRing (animatedAlgebras.piZero k) p x)) [q.IsPrime],
      ∃ r, r ∉ q ∧ ∀ {z : X _⦋0⦌} (e : SSet.Edge x z),
        IsUnit ((pointMap (animatedAlgebras.piZero k) p e).hom r) → z ∈ P) :
    SSet.IsLocalAlong (subι p (InfinityCat.fullSubcomplex X P)) W := by
  have := animatedAlgebras.quasicategory k
  refine SSet.isLocalAlong_of_restricts hW.1 (restricts_of_slices hp _ hW.1 fun x => ?_)
  -- finitely many functions generating the unit ideal
  let F : Set (pointRing (animatedAlgebras.piZero k) p x) := {r | ∀ {z : X _⦋0⦌}
    (e : SSet.Edge x z), IsUnit ((pointMap (animatedAlgebras.piZero k) p e).hom r) → z ∈ P}
  have hF : Ideal.span F = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hFm⟩ := Ideal.exists_le_maximal _ hne
    have := hm.isPrime
    obtain ⟨r, hr, hrP⟩ := h x m
    exact hr (hFm (Ideal.subset_span hrP))
  obtain ⟨T, hTF, hT₁⟩ := (Ideal.span_eq_top_iff_finite F).1 hF
  obtain ⟨n, f, -, hf⟩ := T.finite_toSet.fin_param
  rw [← hf] at hTF hT₁
  -- the arrows out of the image of the point that lift to arrows into the set
  let Q : Set ((slice (p.app _ x)) _⦋0⦌) :=
    {b | ∃ c : (slice x) _⦋0⦌, (sliceMap p x).app _ c = b ∧ (sliceEnd x).app _ c ∈ P}
  have hlift : ∀ b : (slice (p.app _ x)) _⦋0⦌, ∃ c : (slice x) _⦋0⦌,
      (sliceMap p x).app _ c = b := fun b => by
    obtain ⟨l, -, hl⟩ := InfinityCat.exists_lift_of_rlp_mono (rlp_sliceMap hp x)
      ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex).ι)
      (default : ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1}) ⟶ slice x)
      (SSet.yonedaEquiv.symm b) (Subsingleton.elim _ _)
    exact ⟨SSet.yonedaEquiv l, by rw [← SSet.yonedaEquiv_comp, hl, Equiv.apply_symm_apply]⟩
  have hQ : ∀ {a b : (slice (p.app _ x)) _⦋0⦌}, SSet.Edge a b → a ∈ Q → b ∈ Q := by
    rintro a b e ⟨c, rfl, hc⟩
    obtain ⟨c', rfl⟩ := hlift b
    obtain ⟨e'⟩ := nonempty_edge_of_sliceMap hp e
    exact ⟨c', rfl, hP (e'.map (sliceEnd x)) hc⟩
  refine ⟨InfinityCat.fullSubcomplex _ Q,
    preimage_fullSubcomplex_eq _ _ fun c => ⟨?_, fun hc => ⟨c, rfl, hc⟩⟩, ?_⟩
  · rintro ⟨c', hc', hP'⟩
    obtain ⟨e⟩ := nonempty_edge_of_sliceMap hp ((SSet.Edge.id _).ofEq rfl hc')
    exact hP (e.map (sliceEnd x)) hP'
  · refine restricts_of_unitArrows_subset _ hW.1 hQ f ?_
      (restricts_unitArrows_of_isDerivedStack hT hW _ n f hT₁)
      fun z _ => restricts_unitArrows_of_isDerivedStack hT hW _ _ _ (span_range_map _ hT₁)
    rintro b ⟨i, hi⟩
    obtain ⟨c, rfl⟩ := hlift b
    exact ⟨c, rfl, hTF ⟨i, rfl⟩ (sliceEdge c)
      ((isUnit_edgeMap_congr _ _ _ (map_sliceEdge_edge p x c) _).2 hi)⟩

end SatakeTheory.Tori

end
