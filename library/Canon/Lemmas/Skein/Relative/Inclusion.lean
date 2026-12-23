/-
The relative skein module of a region maps to that of every larger region.
-/
import Canon.Lemmas.Skein.Relative.Classes

/-!
# Inclusions of regions and relative skein modules

Let `N ⊆ N'` be regions of `W` and let the framed points `ξ` lie on the boundary of both.  A
relative framed link in `N` is a relative framed link in `N'`, isotopies of bands in `N` are
isotopies of bands in `N'`, and skein triples and unions with trivial framed knots in `N` are
such in `N'`.  Hence the inclusion induces a linear map of relative skein modules,
`Skein.Directed.RelSkeinModule.inclusion`, which sends the class of a relative framed link in `N` to
its class in `N'`.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- A point of a region `N` which lies on the boundary of a larger region `N'` lies on the
boundary of `N`. -/
theorem mem_regionBoundary_of_subset {N N' : Set W} (hN : N ⊆ N') {x : W} (hx : x ∈ N)
    (hx' : x ∈ regionBoundary I N') : x ∈ regionBoundary I N := by
  rcases hx' with hf | hb
  · exact Or.inl ⟨subset_closure hx, fun hi => hf.2 (interior_mono hN hi)⟩
  · exact Or.inr ⟨hx, hb.2⟩

variable [T2Space W] [IsManifold I ∞ W] {N N' : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- Bands of a relative framed link in a region `N` are bands of a relative framed link in a
larger region `N'`, provided the framed points lie on the boundary of `N'`. -/
theorem IsRelLinkParam.of_subset (hN : N ⊆ N') (hξ : IsFramedPoints I N' ξ) {n m : ℕ}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a) :
    IsRelLinkParam I N' ξ b a := by
  obtain ⟨hb, hbN, ha, hda, hinj, hba, haN, hends, hall⟩ := h
  refine ⟨hb, fun i s t ht => interior_mono hN (hbN i s t ht), ha, hda, hinj, hba,
    fun j p hp => ⟨hN (haN j p hp).1, fun hp' => ?_, fun hp' => ?_⟩, hends, hall⟩
  · exact (haN j p hp).2.1 (mem_regionBoundary_of_subset hN (haN j p hp).1 hp')
  · obtain ⟨i, i', hi⟩ := hends j
    have hneg : -p.2 ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg hp.2.2, neg_le.1 hp.2.1⟩
    rcases hp' with h0 | h1
    · rw [show p = (0, p.2) from Prod.ext h0 rfl, (hi p.2 hp.2).1]
      exact hξ.2.2.2 i _ hneg
    · rw [show p = (1, p.2) from Prod.ext h1 rfl, (hi p.2 hp.2).2]
      exact hξ.2.2.2 i' _ hp.2

/-- A relative framed link in a region `N` is a relative framed link in a larger region `N'`,
provided the framed points lie on the boundary of `N'`. -/
theorem Directed.IsRelLink.of_subset (hN : N ⊆ N') (hξ : IsFramedPoints I N' ξ) {L : Set W}
    (h : Directed.IsRelLink I N ξ L) : Directed.IsRelLink I N' ξ L := by
  obtain ⟨n, m, b, a, hp, hL⟩ := h
  exact ⟨n, m, b, a, hp.of_subset hN hξ, hL⟩

/-- An isotopy of bands in a region `N` is an isotopy of bands in a larger region `N'`, provided
the framed points lie on the boundary of `N'`. -/
theorem Directed.RelBandIsotopic.of_subset (hN : N ⊆ N') (hξ : IsFramedPoints I N' ξ) {L L' : Set W}
    (h : Directed.RelBandIsotopic I N ξ L L') : Directed.RelBandIsotopic I N' ξ L L' := by
  obtain ⟨n, m, b, a, hb, ha, hp, hL, hL'⟩ := h
  exact ⟨n, m, b, a, hb, ha, fun u hu => (hp u hu).of_subset hN hξ, hL, hL'⟩

variable {o : Manifold.Orientation I W}

/-- A skein triple of relative framed links in a region `N` is a skein triple in a larger region
`N'`, provided the framed points lie on the boundary of `N'`. -/
theorem Directed.IsRelSkeinTriple.of_subset (hN : N ⊆ N') (hξ : IsFramedPoints I N' ξ)
    {Lp L0 Li : Set W} (h : Directed.IsRelSkeinTriple o N ξ Lp L0 Li) :
    Directed.IsRelSkeinTriple o N' ξ Lp L0 Li := by
  obtain ⟨h0, hi, φ, hφ, hφN, ⟨n, m, b, a, hp, hstrips⟩, hpieces⟩ := h
  exact ⟨h0.of_subset hN hξ, hi.of_subset hN hξ, φ, hφ, hφN.trans (interior_mono hN),
    ⟨n, m, b, a, hp.of_subset hN hξ, hstrips⟩, hpieces⟩

/-- The union of a relative framed link with a trivial framed knot in a region `N` is such a
union in a larger region `N'`, provided the framed points lie on the boundary of `N'`. -/
theorem Directed.IsRelTrivialUnion.of_subset (hN : N ⊆ N')
    (hξ : IsFramedPoints I N' ξ) {L L' : Set W}
    (h : Directed.IsRelTrivialUnion o N ξ L L') : Directed.IsRelTrivialUnion o N' ξ L L' := by
  obtain ⟨hL, hL', φ, hφ, hφN, hunion⟩ := h
  exact ⟨hL.of_subset hN hξ, hL'.of_subset hN hξ, φ, hφ, hφN.trans (interior_mono hN), hunion⟩

namespace Directed.RelSkeinModule

variable (o) (R : Type*) [CommRing R] (A : Rˣ)

/-- The linear map of relative skein modules induced by an inclusion `N ⊆ N'` of regions, for
framed points on the boundary of both: it sends the class of a relative framed link in `N` to
the class of the same link in `N'`, see `Skein.Directed.RelSkeinModule.inclusion_mk`. -/
def inclusion (hN : N ⊆ N') (hξ : IsFramedPoints I N' ξ) :
    Directed.RelSkeinModule o N ξ R A →ₗ[R] Directed.RelSkeinModule o N' ξ R A :=
  lift (mk o N' ξ R A)
    (fun _ _ h => mk_eq_mk_of_relBandIsotopic o N' ξ R A (h.of_subset hN hξ))
    (fun _ _ _ h => mk_eq_of_isRelSkeinTriple o N' ξ R A (h.of_subset hN hξ))
    (fun _ _ h => mk_eq_of_isRelTrivialUnion o N' ξ R A (h.of_subset hN hξ))

/-- The map induced by an inclusion of regions sends the class of a relative framed link to its
class in the larger region. -/
theorem inclusion_mk (hN : N ⊆ N') (hξ : IsFramedPoints I N' ξ) {L : Set W}
    (hL : Directed.IsRelLink I N ξ L) :
    inclusion o R A hN hξ (mk o N ξ R A L) = mk o N' ξ R A L :=
  lift_mk _ _ _ _ hL

end Directed.RelSkeinModule

end Skein
