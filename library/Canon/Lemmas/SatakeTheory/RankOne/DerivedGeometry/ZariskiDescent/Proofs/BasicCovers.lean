import Canon.Lemmas.DerivedGeometry.Sieves.EtaleDescent
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.EtaleLift.ZariskiCover
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SupportConditions.ChartAtlas.LocalisationSmooth
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ZariskiDescent.Proofs.IdempotentCover

/-!
# Descent along covers by basic opens

Two elements `g + h = 1` of `π₀` of an animated algebra give an étale faithfully flat map whose
`π₀` is the product of the two localisations.  The arrows inverting `g` or `h` lie in its sieve,
and on the sieve complementary idempotents refine them.  So maps into a derived stack descend along
binary covers by basic opens, and hence along all finite ones.

## Main results

* `DerivedGeometry.exists_etale_zariskiCover`: the étale faithfully flat map.
* `DerivedGeometry.restricts_unitArrows_of_isDerivedStack`: descent along covers by basic opens.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

/-- An arrow receives an edge from a coCartesian one as soon as it factors through it below. -/
theorem nonempty_edge_of_isCoCartesianEdge {k : Type u} [CommRing k] {B : SSet.{u + 1}}
    [SSet.Quasicategory B] {π : B ⟶ nerve (CommAlgCat.{u} k)} {s : B _⦋0⦌}
    {v z : (slice s) _⦋0⦌} (hv : IsCoCartesianEdge π (LeftLocalization.sliceEdge v).edge)
    (ψ : pointRing π (𝟙 B) ((sliceEnd s).app _ v) ⟶ pointRing π (𝟙 B) ((sliceEnd s).app _ z))
    (h : edgeMap π (LeftLocalization.sliceEdge v) ≫ ψ = edgeMap π (LeftLocalization.sliceEdge z)) :
    Nonempty (SSet.Edge v z) := by
  obtain ⟨r, -, ⟨t⟩⟩ := hv.exists_comp_eq (LeftLocalization.sliceEdge z) ψ h
  exact ⟨(exists_edge_of_compStruct t).choose⟩

/-- Along an edge of arrows the images of an element correspond. -/
theorem edgeMap_sliceEdge_apply {k : Type u} [CommRing k] {B : SSet.{u + 1}}
    (π : B ⟶ nerve (CommAlgCat.{u} k)) {s : B _⦋0⦌} {a b : (slice s) _⦋0⦌} (ε : SSet.Edge a b)
    (r : pointRing π (𝟙 B) s) :
    (edgeMap π (LeftLocalization.sliceEdge b)).hom r =
      (edgeMap π (ε.map (sliceEnd s))).hom ((edgeMap π (LeftLocalization.sliceEdge a)).hom r) :=
  (congrArg (fun φ : pointRing π (𝟙 B) s ⟶ _ => φ.hom r) (edgeMap_sliceEdge_comp π ε)).symm

/-- Descent along some elements follows from descent to a larger sieve and, at each of its
arrows, along their images. -/
theorem restricts_unitArrows_of_subset_sieve {k : Type u} [CommRing k] {B : SSet.{u + 1}}
    [SSet.Quasicategory B] (π : B ⟶ nerve (CommAlgCat.{u} k)) {W : Over B}
    (hW : SSet.leftFibrations W.hom) {s : B _⦋0⦌} {Q : Set ((slice s) _⦋0⦌)}
    (hQ : ∀ {a b : (slice s) _⦋0⦌}, SSet.Edge a b → a ∈ Q → b ∈ Q) {n : ℕ}
    (f : Fin n → pointRing π (𝟙 B) s) (hfQ : unitArrows π f ⊆ Q)
    (hQW : Restricts (subι (sliceEnd s) (fullSubcomplex _ Q)) W)
    (h : ∀ z ∈ Q, Restricts (subι (sliceEnd ((sliceEnd s).app _ z)) (fullSubcomplex _
      (unitArrows π fun j ↦ (edgeMap π (LeftLocalization.sliceEdge z)).hom (f j)))) W) :
    Restricts (subι (sliceEnd s) (fullSubcomplex _ (unitArrows π f))) W := by
  have hle : fullSubcomplex (slice s) (unitArrows π f) ≤ fullSubcomplex (slice s) Q :=
    fun _ _ hz v => hfQ (hz v)
  have e : subInclusion (sliceEnd s) hle ≫ subι (sliceEnd s) (fullSubcomplex _ Q) =
      subι (sliceEnd s) (fullSubcomplex _ (unitArrows π f)) := by
    ext1
    rfl
  rw [← e]
  exact (restricts_subInclusion_inter π hW hQ f (Set.inter_eq_right.2 hfQ).symm h).comp hQW

/-- The product of two localisations has the idempotent of the first factor, a multiple of the
first element with complement a multiple of the second. -/
theorem exists_idempotent_pi_away {R : Type u} [CommRing R] (f : Fin 2 → R) :
    ∃ e x y : ∀ i, Localization.Away (f i), IsIdempotentElem e ∧
      algebraMap R _ (f 0) * x = e ∧ algebraMap R _ (f 1) * y = 1 - e := by
  refine ⟨Pi.single 0 1, Pi.single 0 (IsLocalization.Away.invSelf (f 0)),
    Pi.single 1 (IsLocalization.Away.invSelf (f 1)), ?_, ?_, ?_⟩ <;>
  · ext i
    fin_cases i <;> simp [IsLocalization.Away.mul_invSelf]

/-- A map inverting one of some elements factors through the product of their localisations. -/
theorem exists_factor_pi_away {k R T : Type u} [CommRing k] [CommRing R] [CommRing T]
    [Algebra k R] [Algebra k T] {n : ℕ} (f : Fin n → R) (χ : R →ₐ[k] T) {i : Fin n}
    (hi : IsUnit (χ (f i))) :
    ∃ ψ : (∀ i, Localization.Away (f i)) →ₐ[k] T,
      ψ.comp (IsScalarTower.toAlgHom k R _) = χ := by
  let l : Localization.Away (f i) →+* T := IsLocalization.Away.lift (f i) hi
  have hl : ∀ r, l (algebraMap R _ r) = χ r := IsLocalization.Away.lift_eq (f i) hi
  refine ⟨⟨l.comp (Pi.evalRingHom _ i), fun c => ?_⟩, AlgHom.ext hl⟩
  change l (algebraMap k (Localization.Away (f i)) c) = _
  rw [IsScalarTower.algebraMap_apply k R (Localization.Away (f i)), hl, AlgHom.commutes]

/-- A composite of three maps from composites of two. -/
theorem comp_comp_eq_of_eq {C : Type*} [Category C] {a b c d : C} {f : a ⟶ b} {g : b ⟶ c}
    {h : c ⟶ d} {p : a ⟶ c} {q : a ⟶ d} (hp : f ≫ g = p) (hq : p ≫ h = q) : f ≫ g ≫ h = q := by
  rw [← Category.assoc, hp, hq]

/-- The structure map of an étale algebra is étale. -/
theorem etale_toAlgHom (k R P : Type u) [CommRing k] [CommRing R] [CommRing P] [Algebra k R]
    [Algebra k P] [Algebra R P] [IsScalarTower k R P] [Algebra.Etale R P] :
    (IsScalarTower.toAlgHom k R P).toRingHom.Etale :=
  RingHom.etale_algebraMap.2 inferInstance

/-- The localisation at an element is étale. -/
theorem etale_away {R : Type u} [CommRing R] (f : R) : Algebra.Etale R (Localization.Away f) :=
  have : Algebra.IsStandardEtale R (Localization.Away f) := .of_isLocalizationAway f
  inferInstance

/-- A map isomorphic to a faithfully flat algebra is faithfully flat, and complementary idempotents
that are multiples of two elements have images with this property. -/
theorem faithfullyFlat_and_exists_idempotent {k R P T : Type u} [CommRing k] [CommRing R]
    [CommRing P] [CommRing T] [Algebra k R] [Algebra k P] [Algebra k T] [Algebra R P]
    [Module.FaithfullyFlat R P] {a b : R} (h : ∃ e x y : P, IsIdempotentElem e ∧
      algebraMap R P a * x = e ∧ algebraMap R P b * y = 1 - e) (g : R →ₐ[k] T)
    (j : P ≃ₐ[k] T) (hj : ∀ r, g r = j (algebraMap R P r)) :
    g.toRingHom.FaithfullyFlat ∧ ∃ e x y : T, IsIdempotentElem e ∧ g a * x = e ∧
      g b * y = 1 - e := by
  constructor
  · have h : g.toRingHom = j.toRingEquiv.toRingHom.comp (algebraMap R P) := RingHom.ext hj
    rw [h]
    exact RingHom.FaithfullyFlat.respectsIso.1 _ _
      (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)
  · obtain ⟨e, x, y, he, hx, hy⟩ := h
    exact ⟨j e, j x, j y, he.map j, by rw [hj, ← map_mul, hx],
      by rw [hj, ← map_mul, hy, map_sub, map_one]⟩

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **A binary cover of the spectrum is one by an étale faithfully flat map.** Its sieve contains
the arrows inverting one of the two elements, and on `π₀` of its end complementary idempotents
are multiples of them. -/
theorem exists_etale_zariskiCover (hT : InfinityCat.IsEquivalence (toAnimated k))
    (s : (animatedAlgebras k) _⦋0⦌)
    (f : Fin 2 → pointRing (animatedAlgebras.piZero k) (𝟙 _) s)
    (hf : Ideal.span (Set.range f) = ⊤) :
    ∃ v : (slice s) _⦋0⦌, animatedAlgebras.IsEtale (LeftLocalization.sliceEdge v).edge ∧
      animatedAlgebras.IsFaithfullyFlat (LeftLocalization.sliceEdge v).edge ∧
      (∀ z ∈ unitArrows (animatedAlgebras.piZero k) f, Nonempty (SSet.Edge v z)) ∧
      ∃ e x y : pointRing (animatedAlgebras.piZero k) (𝟙 _) ((sliceEnd s).app _ v),
        IsIdempotentElem e ∧
        (edgeMap (animatedAlgebras.piZero k) (LeftLocalization.sliceEdge v)).hom (f 0) * x = e ∧
        (edgeMap (animatedAlgebras.piZero k) (LeftLocalization.sliceEdge v)).hom (f 1) * y =
        1 - e := by
  have := animatedAlgebras.quasicategory k
  have := fun i => etale_away (f i)
  obtain ⟨t, ε, i, hε, hc, hi⟩ := animatedAlgebras.exists_etale_edge hT s (CommAlgCat.ofHom _)
    (etale_toAlgHom k (pointRing (animatedAlgebras.piZero k) (𝟙 _) s)
      (∀ i, Localization.Away (f i)))
  obtain ⟨v, rfl, hv⟩ := exists_sliceEdge_eq ε
  obtain rfl : ε = LeftLocalization.sliceEdge v := SSet.Edge.ext hv.symm
  have hm := (Iso.eq_comp_inv i).2 hi
  have := Module.FaithfullyFlat.pi_away _ hf
  obtain ⟨hflat, he⟩ := faithfullyFlat_and_exists_idempotent (exists_idempotent_pi_away f)
    (edgeMap (animatedAlgebras.piZero k) (LeftLocalization.sliceEdge v)).hom
    (CommAlgCat.algEquivOfIso i).symm fun r => congrArg (fun g => g.hom r) hm
  refine ⟨v, hε, ⟨hε.1, piZeroMap_of_edgeMap (P := fun g ↦ g.FaithfullyFlat) _ hflat⟩,
    fun z ⟨a, ha⟩ => ?_, he⟩
  obtain ⟨ψ, hψ⟩ := exists_factor_pi_away (k := k) f
    (edgeMap (animatedAlgebras.piZero k) (LeftLocalization.sliceEdge z)).hom ha
  exact nonempty_edge_of_isCoCartesianEdge hc (i.hom ≫ CommAlgCat.ofHom ψ)
    (comp_comp_eq_of_eq hi (CommAlgCat.hom_ext hψ))

variable {W : Over (animatedAlgebras k)}

/-- A cover by two elements that complementary idempotents refine has descent. -/
theorem restricts_unitArrows_of_refines (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hW : IsDerivedStack W) (s : (animatedAlgebras k) _⦋0⦌)
    {f : Fin 2 → pointRing (animatedAlgebras.piZero k) (𝟙 _) s}
    {e x y : pointRing (animatedAlgebras.piZero k) (𝟙 _) s} (he : IsIdempotentElem e)
    (hx : f 0 * x = e) (hy : f 1 * y = 1 - e) :
    Restricts (subι (sliceEnd s) (fullSubcomplex _
      (unitArrows (animatedAlgebras.piZero k) f))) W := by
  have := animatedAlgebras.quasicategory k
  refine restricts_of_unitArrows_subset _ hW.1 (mem_unitArrows_of_edge _) ![e, 1 - e] ?_
    (restricts_unitArrows_of_isIdempotentElem hT hW s he) fun w _ => ?_
  · rintro w ⟨i, hw⟩
    fin_cases i
    · refine ⟨0, isUnit_of_mul_isUnit_left (y := (edgeMap _ (LeftLocalization.sliceEdge w)).hom x)
        ?_⟩
      rw [← map_mul, hx]
      exact hw
    · refine ⟨1, isUnit_of_mul_isUnit_left (y := (edgeMap _ (LeftLocalization.sliceEdge w)).hom y)
        ?_⟩
      rw [← map_mul, hy]
      exact hw
  · let φ := (edgeMap (animatedAlgebras.piZero k) (LeftLocalization.sliceEdge w)).hom
    have hφ : (fun j => φ (![e, 1 - e] j)) = ![φ e, 1 - φ e] := by
      funext j
      fin_cases j
      exacts [rfl, (map_sub φ 1 e).trans (congrArg (· - φ e) (map_one φ))]
    rw [hφ]
    exact restricts_unitArrows_of_isIdempotentElem hT hW _ (he.map φ)

/-- **Descent along covers by basic opens.** Maps into a derived stack descend along the sieve of
the arrows inverting one of finitely many elements of `π₀` that generate the unit ideal. -/
theorem restricts_unitArrows_of_isDerivedStack (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hW : IsDerivedStack W) (s : (animatedAlgebras k) _⦋0⦌) (n : ℕ)
    (f : Fin n → pointRing (animatedAlgebras.piZero k) (𝟙 _) s)
    (hf : Ideal.span (Set.range f) = ⊤) :
    Restricts (subι (sliceEnd s) (fullSubcomplex _
      (unitArrows (animatedAlgebras.piZero k) f))) W := by
  have := animatedAlgebras.quasicategory k
  refine restricts_unitArrows_of_binary _ hW.1 (fun t ht => restricts_empty_of_subsingleton hW t ht)
    (fun t g h hgh => ?_) s n f hf
  have hspan : Ideal.span (Set.range ![g, h]) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hgh]
    exact add_mem (Ideal.subset_span ⟨0, rfl⟩) (Ideal.subset_span ⟨1, rfl⟩)
  obtain ⟨v, hv, hv', hsub, e, x, y, he, hx, hy⟩ := exists_etale_zariskiCover hT t ![g, h] hspan
  let Q : Set ((slice t) _⦋0⦌) := {z | ∃ _ : Unit, Nonempty (SSet.Edge v z)}
  have hQ : ∀ {a b : (slice t) _⦋0⦌}, SSet.Edge a b → a ∈ Q → b ∈ Q := by
    rintro a b e ⟨i, ⟨e'⟩⟩
    exact Exists.intro i (nonempty_edge_trans e' e)
  have hPQ : unitArrows (animatedAlgebras.piZero k) ![g, h] ⊆ Q := fun z hz =>
    Exists.intro () (hsub z hz)
  have hstep : ∀ z ∈ Q, Restricts (subι (sliceEnd ((sliceEnd t).app _ z)) (fullSubcomplex _
      (unitArrows (animatedAlgebras.piZero k) fun j =>
        (edgeMap (animatedAlgebras.piZero k) (LeftLocalization.sliceEdge z)).hom (![g, h] j)))) W :=
        by
    rintro z ⟨-, ⟨ε⟩⟩
    let ψ := (edgeMap (animatedAlgebras.piZero k) (ε.map (sliceEnd t))).hom
    refine restricts_unitArrows_of_refines hT hW _ (e := ψ e) (x := ψ x) (y := ψ y)
      (he.map ψ) ?_ ?_
    · rw [edgeMap_sliceEdge_apply _ ε, ← map_mul]
      exact congrArg ψ hx
    · rw [edgeMap_sliceEdge_apply _ ε, ← map_mul, ← map_one ψ, ← map_sub]
      exact congrArg ψ hy
  have hsieve : Restricts (subι (sliceEnd t) (fullSubcomplex _ Q)) W :=
    HasEtaleDescent.restricts_sieve hT hW.1 hW.2.2 v hv hv'
  exact restricts_unitArrows_of_subset_sieve _ hW.1 hQ _ hPQ hsieve hstep

end SatakeTheory.RankOne.DerivedGeometry
