import Canon.Lemmas.DerivedGeometry.ZariskiDescent.IdempotentSplitting
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.SchemeLocality.Partition

/-!
# Splitting a point along an idempotent

The spectrum of a ring splits along an idempotent into those of the two rings that split it and
its complement off.  So a point is split into opens when its two pushforwards along such maps are,
and a split point is cut by an idempotent into a point of the last open and one split into the
others.

## Main results

* `DerivedGeometry.isOpenEmbedding_comap_of_splitsOff`: the embedding.
* `DerivedGeometry.mem_partitionSet_of_splitsOff`: gluing.
* `DerivedGeometry.exists_idempotent_of_mem_partitionSet_succ`: cutting.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat SSet

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

/-- A map that splits off an idempotent is an open embedding onto the idempotent's open. -/
theorem isOpenEmbedding_comap_of_splitsOff {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S}
    {e : R} (h : SplitsOff φ e) :
    Topology.IsOpenEmbedding (PrimeSpectrum.comap φ) ∧
      Set.range (PrimeSpectrum.comap φ) = (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) := by
  let := φ.toAlgebra
  have := isLocalization_of_splitsOff h
  exact ⟨PrimeSpectrum.localization_away_isOpenEmbedding S e,
    PrimeSpectrum.localization_away_comap_range S e⟩

/-- The open of the complement of an idempotent is the complement of its open. -/
theorem mem_basicOpen_one_sub_iff {R : Type u} [CommRing R] {e : R} (he : IsIdempotentElem e)
    (q : PrimeSpectrum R) :
    q ∈ PrimeSpectrum.basicOpen (1 - e) ↔ q ∉ PrimeSpectrum.basicOpen e := by
  simp only [PrimeSpectrum.mem_basicOpen, not_not]
  refine ⟨fun h => (q.isPrime.mem_or_mem ?_).resolve_right h, fun h h' => ?_⟩
  · rw [mul_sub, mul_one, he, sub_self]
    exact q.asIdeal.zero_mem
  · exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
      have := q.asIdeal.add_mem h' h
      rwa [sub_add_cancel] at this))

variable {k : Type u} [CommRing k] {W : Over (animatedAlgebras k : SSet.{u + 1})} {n : ℕ}
  {P : Fin n → Set (W.left _⦋0⦌)}
  {hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) W.hom (P i)} {m : ℕ}

/-- **Gluing.**  A point is split when its pushforwards along maps splitting off complementary
idempotents are. -/
theorem mem_partitionSet_of_splitsOff (hW : leftFibrations W.hom) {x y₀ y₁ : W.left _⦋0⦌}
    (d₀ : Edge x y₀) (d₁ : Edge x y₁)
    {E : pointRing (animatedAlgebras.piZero k) W.hom x} (hE : IsIdempotentElem E)
    (h₀ : SplitsOff (pointMap (animatedAlgebras.piZero k) W.hom d₀).hom.toRingHom E)
    (h₁ : SplitsOff (pointMap (animatedAlgebras.piZero k) W.hom d₁).hom.toRingHom (1 - E))
    (hy₀ : y₀ ∈ partitionSet hP m) (hy₁ : y₁ ∈ partitionSet hP m) : x ∈ partitionSet hP m := by
  classical
  obtain ⟨g₀, hg₀⟩ := hy₀
  obtain ⟨g₁, hg₁⟩ := hy₁
  obtain ⟨hc₀, hr₀⟩ := isOpenEmbedding_comap_of_splitsOff h₀
  obtain ⟨hc₁, hr₁⟩ := isOpenEmbedding_comap_of_splitsOff h₁
  let c₀ := PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) W.hom d₀).hom.toRingHom
  let c₁ := PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) W.hom d₁).hom.toRingHom
  have hor : ∀ q, q ∈ Set.range c₀ ∨ q ∈ Set.range c₁ := fun q => by
    by_cases h : q ∈ PrimeSpectrum.basicOpen E
    · exact Or.inl (hr₀.symm ▸ h)
    · exact Or.inr (hr₁.symm ▸ (mem_basicOpen_one_sub_iff hE q).2 h)
  have hnot : ∀ r, c₁ r ∉ Set.range c₀ := fun r hr =>
    (mem_basicOpen_one_sub_iff hE _).1
      (show c₁ r ∈ (PrimeSpectrum.basicOpen (1 - E) : Set _) from hr₁ ▸ ⟨r, rfl⟩)
      (show c₁ r ∈ (PrimeSpectrum.basicOpen E : Set _) from hr₀ ▸ hr)
  let g : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) W.hom x) → Fin n := fun q =>
    if h : q ∈ Set.range c₀ then g₀ h.choose else g₁ ((hor q).resolve_left h).choose
  have hgc₀ : ∀ r, g (c₀ r) = g₀ r := fun r => by
    have h : c₀ r ∈ Set.range c₀ := ⟨r, rfl⟩
    exact (dif_pos h).trans (congrArg g₀ (hc₀.injective h.choose_spec))
  have hgc₁ : ∀ r, g (c₁ r) = g₁ r := fun r =>
    (dif_neg (hnot r)).trans (congrArg g₁
      (hc₁.injective ((hor (c₁ r)).resolve_left (hnot r)).choose_spec))
  have hloc : IsLocallyConstant g := IsLocallyConstant.iff_isOpen_fiber.2 fun i => by
    have e : g ⁻¹' {i} = c₀ '' (g₀ ⁻¹' {i}) ∪ c₁ '' (g₁ ⁻¹' {i}) := Set.ext fun q => by
      refine ⟨fun hq => ?_, ?_⟩
      · rcases hor q with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact Or.inl ⟨r, (hgc₀ r).symm.trans hq, rfl⟩
        · exact Or.inr ⟨r, (hgc₁ r).symm.trans hq, rfl⟩
      · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
        · exact (hgc₀ r).trans hr
        · exact (hgc₁ r).trans hr
    rw [e]
    exact (hc₀.isOpenMap _ (g₀.isLocallyConstant.isOpen_fiber i)).union
      (hc₁.isOpenMap _ (g₁.isLocallyConstant.isOpen_fiber i))
  refine ⟨⟨g, hloc⟩, fun q => ?_⟩
  show (g q : ℕ) < m ∧ q ∈ openAt (hP (g q)) x
  rcases hor q with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [hgc₀]
    exact ⟨(hg₀ r).1, (mem_openAt_of_edge (hP _) hW d₀ r).1 (hg₀ r).2⟩
  · rw [hgc₁]
    exact ⟨(hg₁ r).1, (mem_openAt_of_edge (hP _) hW d₁ r).1 (hg₁ r).2⟩

/-- **Cutting.**  A split point is cut by an idempotent, taken below along a map that is a
homeomorphism on spectra, into a point of the last open and a point split into the others. -/
theorem exists_idempotent_of_mem_partitionSet_succ (hW : leftFibrations W.hom) (hm : m < n)
    {x : W.left _⦋0⦌} (hx : x ∈ partitionSet hP (m + 1)) {R : Type u} [CommRing R]
    (A : R →+* pointRing (animatedAlgebras.piZero k) W.hom x)
    (hA : IsHomeomorph (PrimeSpectrum.comap A)) :
    ∃ e : R, IsIdempotentElem e ∧
      (∀ (y : W.left _⦋0⦌) (d : Edge x y), SplitsOff
        (pointMap (animatedAlgebras.piZero k) W.hom d).hom.toRingHom (A e) → y ∈ P ⟨m, hm⟩) ∧
      ∀ (y : W.left _⦋0⦌) (d : Edge x y), SplitsOff
        (pointMap (animatedAlgebras.piZero k) W.hom d).hom.toRingHom (1 - A e) →
          y ∈ partitionSet hP m := by
  obtain ⟨g, hg⟩ := hx
  let i : Fin n := ⟨m, hm⟩
  let h := hA.homeomorph (PrimeSpectrum.comap A)
  obtain ⟨e, he, hCe⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen
    ((g.isLocallyConstant.isClopen_fiber i).preimage h.symm.continuous)
  have hmem : ∀ q, q ∈ PrimeSpectrum.basicOpen (A e) ↔ g q = i := fun q => by
    have : PrimeSpectrum.comap A q ∈ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) ↔
        g q = i := by
      rw [← hCe]
      show g (h.symm (h q)) = i ↔ g q = i
      rw [Homeomorph.symm_apply_apply]
    exact this
  refine ⟨e, he, fun y d hd => ?_, fun y d hd => ?_⟩
  · refine (mem_iff_openAt_eq_univ (hP i)).2 fun q => (mem_openAt_of_edge (hP i) hW d q).2 ?_
    have h : PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k) W.hom d).hom.toRingHom q ∈
        (PrimeSpectrum.basicOpen (A e) : Set _) :=
      (isOpenEmbedding_comap_of_splitsOff hd).2 ▸ ⟨q, rfl⟩
    exact (hmem _).1 h ▸ (hg _).2
  · let f := (pointMap (animatedAlgebras.piZero k) W.hom d).hom.toRingHom
    refine ⟨g.comap ⟨PrimeSpectrum.comap f, PrimeSpectrum.continuous_comap f⟩, fun q => ⟨?_,
      (mem_openAt_of_edge (hP _) hW d q).2 (hg _).2⟩⟩
    have h : PrimeSpectrum.comap f q ∈ (PrimeSpectrum.basicOpen (1 - A e) : Set _) :=
      (isOpenEmbedding_comap_of_splitsOff hd).2 ▸ ⟨q, rfl⟩
    have hne := (mem_basicOpen_one_sub_iff (he.map A) _).1 h
    rw [hmem] at hne
    have hlt := (hg (PrimeSpectrum.comap f q)).1
    have : (g (PrimeSpectrum.comap f q) : ℕ) ≠ m := fun h' => hne (Fin.ext h')
    show (g (PrimeSpectrum.comap f q) : ℕ) < m
    omega

end SatakeTheory.RankOne.DerivedGeometry

end
