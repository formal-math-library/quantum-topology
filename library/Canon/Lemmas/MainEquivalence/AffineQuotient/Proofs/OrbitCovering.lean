import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.QuotientModelClasses
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.OrbitPoints
import Canon.Lemmas.MainEquivalence.Reducible.EtaleSections

/-!
# A point covers its open orbit

Let an affine algebraic group act on an affine scheme, and let the orbit of a point `v` be open.
Each point of the quotient stack in the orbit has an étale covering over which it is `v`.

## Main results

* `MainEquivalence.IsAffineQuotient.exists_comp_orbitMap_eq`: points of the scheme that become `v`
  in the quotient are translates of `v`.
* `MainEquivalence.IsOpenOrbit.exists_covering_edge`: the coverings.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry LanglandsSpectral
open SatakeTheory.CoarseFunctor SatakeTheory.DerivedFoundations

noncomputable section

namespace MainEquivalence

/-- An étale covering of the functions on a point comes from one of the point. -/
theorem exists_etaleCovering {k : Type u} [CommRing k] [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {X : SSet.{u + 1}} {p : X ⟶ animatedAlgebras k}
    (hp : leftFibrations p) (y : X _⦋0⦌) {B : CommAlgCat.{u} k}
    (g : pointRing (animatedAlgebras.piZero k) p y ⟶ B) (hg : g.hom.toRingHom.Etale)
    (hg' : g.hom.toRingHom.FaithfullyFlat) :
    ∃ (y' : X _⦋0⦌) (e : SSet.Edge y y') (i : pointRing (animatedAlgebras.piZero k) p y' ≅ B),
      p.app _ e.edge ∈ etaleCoverings k ∧
        pointMap (animatedAlgebras.piZero k) p e ≫ i.hom = g := by
  obtain ⟨B, e, i, he, -, hi⟩ := animatedAlgebras.exists_etale_edge hT (p.app _ y) g hg
  obtain ⟨y', e', rfl, he'⟩ := hp.exists_edge_lift y e
  obtain rfl : e'.map p = e := SSet.Edge.ext he'
  have hff : (nerve.homEquiv ((e'.map p).map
      (animatedAlgebras.piZero k))).hom.toRingHom.FaithfullyFlat := by
    rw [(Iso.eq_comp_inv i).2 hi]
    exact RingHom.FaithfullyFlat.respectsIso.1 _ (CommAlgCat.algEquivOfIso i.symm).toRingEquiv hg'
  exact ⟨y', e', i, ⟨he, he.1, (animatedAlgebras.homEquiv_map_piZero_iff
    RingHom.FaithfullyFlat.respectsIso (e'.map p)).1 hff⟩, hi⟩

/-- A square with two corners changed by isomorphisms. -/
theorem comp_eq_of_iso {C : Type*} [Category* C] {A A' B X Y Y' : C} (w : A ≅ A') (i : Y ≅ Y')
    {d : A ⟶ X} {e : X ⟶ Y} {b : A ⟶ Y} (hb : d ≫ e = b) {u' : X ⟶ Y'} (he : e ≫ i.hom = u')
    {u : A' ⟶ B} {ψ : B ⟶ Y'} (hψ : u ≫ ψ = (w.inv ≫ d) ≫ u') : w.hom ≫ u ≫ ψ ≫ i.inv = b := by
  rw [reassoc_of% hψ, ← hb, ← he, Category.assoc, i.hom_inv_id, Category.comp_id,
    w.hom_inv_id_assoc]

variable {k H R P : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing R] [Algebra k R] [CommRing P] [HopfAlgebra k P]
  {BG Z : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} {c : AffineCoaction k H R}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ BG}
  {v : R →ₐ[k] k} {π : H →ₐc[k] P} {I : Ideal R}

/-- A discrete point of the quotient stack over a point `κ` of the scheme and over the point `v`
lies in the orbit: `κ` is a translate of `v`. -/
theorem IsAffineQuotient.exists_comp_orbitMap_eq (hη : IsClassifyingStack k H η)
    (hζ : IsAffineQuotient η c ζ f) {z : DiscretePoint Z.proj}
    (a : SSet.Edge (imagePoint ζ (quotientPoint c (.of k R) (AlgHom.id k R))) z.pt)
    (b : SSet.Edge (imagePoint ζ (quotientPoint c (.of k k) v)) z.pt) :
    ∃ g : H →ₐ[k] z.R, g.comp (orbitMap c v) = (DiscretePoint.hom
      (x := discreteImage ζ (quotientPoint c (.of k R) (AlgHom.id k R))) a).hom := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Z.obj.left := quasicategory_of_leftFibrations Z.property
  have := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  let w := discreteImage ζ (quotientPoint c (.of k R) (AlgHom.id k R))
  let κ : CommAlgCat.of k R ⟶ z.R := DiscretePoint.hom (x := w) a
  let w' := discreteImage ζ (quotientPoint c z.R κ.hom)
  let e : SSet.Edge w.pt w'.pt := imageEdge ζ (quotientPointMap c κ.hom)
  have he : DiscretePoint.hom e = κ :=
    DiscretePoint.hom_eq_of_edge (hom_app_imageEdge ζ (quotientPointMap c κ.hom))
  obtain ⟨d, hd, -⟩ := DiscretePoint.exists_factor (x := w) (y := w') (z := z) Z.property e a
    (φ := 𝟙 z.R) ((Category.comp_id _).trans he)
  have : IsIso (DiscretePoint.hom (x := w') (y := z) d) := by
    rw [DiscretePoint.hom_eq_of_edge (x := w') (y := z) hd]
    exact inferInstanceAs (IsIso (𝟙 z.R))
  obtain ⟨J⟩ := IsInvertibleEdge.nonempty_invStruct
    (DiscretePoint.isInvertibleEdge (x := w') (y := z) Z.property d)
  obtain ⟨l, -⟩ := InfinityCat.exists_compStruct b J.inv
  obtain ⟨n, -⟩ := exists_homotopyHom_imageEdge_eq_quotient η f.hom hζ.comp_points
    hζ.leftFibrations_points hη hζ.isUniversalMapTo (coyonedaIsoSchemePoints (.of k R))
    (b := quotientPoint c (.of k k) v) (b' := quotientPoint c z.R κ.hom) l
  refine ⟨algHom n.elem, ?_⟩
  rw [← translate_ofId_comp]
  refine Eq.trans ?_ (congrArg CommAlgCat.Hom.hom (show _ = κ from n.act_map))
  exact congrArg (fun x : k →ₐ[k] z.R => translate c.coact (algHom n.elem) (x.comp v))
    (Subsingleton.elim _ _)

omit [CharZero k] [Algebra.FiniteType k H] in
/-- A prime over the ideal of an open orbit has no translate of `v` over it. -/
theorem IsOpenOrbit.not_map_le (hv : IsOpenOrbit c v π I) {A B K : CommAlgCat.{u} k}
    (hK : IsField K) (ρ : CommAlgCat.of k R ⟶ A) (ε : A ⟶ B) (ψ : B ⟶ K) {g : H →ₐ[k] K}
    (hg : g.comp (orbitMap c v) = (ρ ≫ ε ≫ ψ).hom) {q : PrimeSpectrum A}
    (hq : ∀ Q, PrimeSpectrum.comap ε.hom.toRingHom Q = q) : ¬ I.map ρ.hom ≤ q.asIdeal := fun h => by
  have hbot : (⊥ : Ideal K).IsPrime :=
    let := hK.toField
    Ideal.isPrime_bot
  have hI : I.map (orbitMap c v) ≤ RingHom.ker g := Ideal.map_le_iff_le_comap.2 fun r hr => by
    have h₁ : ρ.hom r ∈ q.asIdeal := h (Ideal.mem_map_of_mem _ hr)
    rw [← hq (PrimeSpectrum.comap ψ.hom.toRingHom ⟨⊥, hbot⟩)] at h₁
    exact (AlgHom.congr_fun hg r).trans (Ideal.mem_bot.1 h₁)
  rw [map_orbitMap_eq_top hv.coact_mem hv.map_eq_top] at hI
  exact hbot.ne_top ((Ideal.eq_top_iff_one _).2
    ((map_one g).symm.trans (hI Submodule.mem_top)))

/-- The ideal of an open orbit generates the functions on a point of the orbit under a point of the
quotient. -/
theorem IsOpenOrbit.map_pointMap_eq_top (hη : IsClassifyingStack k H η)
    (hζ : IsAffineQuotient η c ζ f) (hv : IsOpenOrbit c v π I) {y : Z.points _⦋0⦌}
    (d : SSet.Edge (imagePoint ζ (quotientPoint c (.of k R) (AlgHom.id k R))) y)
    {ρ : CommAlgCat.of k R ⟶ pointRing (animatedAlgebras.piZero k) Z.proj y}
    (hρ : (discreteImage ζ (quotientPoint c (.of k R) (AlgHom.id k R))).ringIso.inv ≫
      pointMap (animatedAlgebras.piZero k) Z.proj d = ρ)
    (hy : y ∈ coveredLocus (animatedAlgebras.piZero k) Z.proj fun _ : PUnit.{u + 2} =>
      imagePoint ζ (quotientPoint c (.of k k) v)) : I.map ρ.hom = ⊤ := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Z.obj.left := quasicategory_of_leftFibrations Z.property
  by_contra h
  obtain ⟨q, hq, hIq⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨z, e, hz, he⟩ := exists_field_point Z.property y ⟨q, hq.isPrime⟩
  obtain ⟨z', hz', ⟨e'⟩, -, ⟨b⟩⟩ := (mem_coveredLocus_iff_fields Z.property).1 hy z hz e
  obtain ⟨a₁, ⟨t₁⟩⟩ := InfinityCat.exists_compStruct d e
  obtain ⟨a, ⟨t⟩⟩ := InfinityCat.exists_compStruct a₁ e'
  obtain ⟨g, hg⟩ := hζ.exists_comp_orbitMap_eq hη (v := v) a b
  refine hv.not_map_le hz' ρ (pointMap (animatedAlgebras.piZero k) Z.proj e)
    (pointMap (animatedAlgebras.piZero k) Z.proj e' ≫ z'.ringIso.hom)
    (q := ⟨q, hq.isPrime⟩) (hg.trans (congrArg CommAlgCat.Hom.hom ?_)) he hIq
  rw [DiscretePoint.hom, ← pointMap_compStruct _ _ t, ← pointMap_compStruct _ _ t₁, ← hρ]
  simp only [Category.assoc]
  exact (Category.assoc _ _ _).symm

omit [CharZero k] [Algebra.FiniteType k H] in
/-- A point `κ` of the scheme that is a translate of `v` receives an edge from `v`. -/
theorem nonempty_edge_of_comp_orbitMap {B : CommAlgCat.{u} k} {κ : R →ₐ[k] B} (s : H →ₐ[k] B)
    (hs : s.comp (orbitMap c v) = κ) : Nonempty (SSet.Edge
      (imagePoint ζ (quotientPoint c (.of k k) v)) (imagePoint ζ (quotientPoint c B κ))) :=
  ⟨imageEdge ζ (ActedFunctor.QuotientPoint.Hom.mk (A := affineAction c)
    (CommAlgCat.ofHom (Algebra.ofId k B)) (HopfAlgebra.Points.ofAlgHom k H s)
    (CommAlgCat.hom_ext ((translate_ofId_comp (A := B) (v := v) s).trans hs)))⟩

omit [Algebra.FiniteType k H] in
/-- An étale map `κ` to an algebra gives an edge to each point of the quotient stack whose map from
the universal point of the scheme factors through `κ`. -/
theorem nonempty_edge_of_etale {B : CommAlgCat.{u} k} {κ : CommAlgCat.of k R ⟶ B}
    (hκ : κ.hom.toRingHom.Etale) {y : Z.points _⦋0⦌}
    (b : SSet.Edge (imagePoint ζ (quotientPoint c (.of k R) (AlgHom.id k R))) y)
    {χ : B ⟶ pointRing (animatedAlgebras.piZero k) Z.proj y}
    (h : (discreteImage ζ (quotientPoint c (.of k R) (AlgHom.id k R))).ringIso.hom ≫ κ ≫ χ =
      pointMap (animatedAlgebras.piZero k) Z.proj b) :
    Nonempty (SSet.Edge (imagePoint ζ (quotientPoint c B κ.hom)) y) := by
  have := animatedAlgebras.quasicategory k
  let a := imageEdge ζ (quotientPointMap c κ.hom)
  have hco : IsCoCartesianEdge (animatedAlgebras.piZero k) (a.map Z.proj).edge :=
    animatedAlgebras.isCoCartesianEdge_of_isEtale (isEquivalence_toAnimated (k := k))
      ((congrArg animatedAlgebras.IsEtale (hom_app_imageEdge ζ (quotientPointMap c κ.hom))).mpr
        (isEtale_ofAlgebra _ hκ))
  obtain ⟨q, -, ⟨σ⟩⟩ := hco.exists_comp_eq (b.map Z.proj)
    ((discreteImage ζ (quotientPoint c B κ.hom)).ringIso.hom ≫ χ)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ χ)
      (pointMap_quotientPointMap c ζ κ.hom)).trans ((Category.assoc _ _ _).trans h)))
  exact ⟨(Z.property.exists_edge_over_compStruct a b σ rfl rfl).choose⟩

/-- **The point `v` covers its open orbit étale locally.** -/
theorem IsOpenOrbit.exists_covering_edge (hη : IsClassifyingStack k H η)
    (hζ : IsAffineQuotient η c ζ f) (hv : IsOpenOrbit c v π I) {z : Z.points _⦋0⦌}
    (hz : z ∈ coveredLocus (animatedAlgebras.piZero k) Z.proj fun _ : PUnit.{u + 2} =>
      imagePoint ζ (quotientPoint c (.of k k) v)) :
    ∃ (y : Z.points _⦋0⦌) (e : SSet.Edge z y), Z.proj.app _ e.edge ∈ etaleCoverings k ∧
      Nonempty (SSet.Edge (imagePoint ζ (quotientPoint c (.of k k) v)) y) := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Z.obj.left := quasicategory_of_leftFibrations Z.property
  obtain ⟨y, e, he, ⟨d⟩⟩ := hζ.exists_covering_edge z
  let w := discreteImage ζ (quotientPoint c (.of k R) (AlgHom.id k R))
  let ρ : CommAlgCat.of k R ⟶ pointRing (animatedAlgebras.piZero k) Z.proj y :=
    w.ringIso.inv ≫ pointMap (animatedAlgebras.piZero k) Z.proj d
  obtain ⟨S, B, κ, s, g', χ, hκ, hs, hg₁, hg₂, hχ⟩ := hv.exists_etale_sections
    (hv.map_pointMap_eq_top hη hζ d (ρ := ρ) rfl (coveredLocus_forward Z.property e hz))
  obtain ⟨y', e', i, he', hi⟩ := exists_etaleCovering hT Z.property y g' hg₁ hg₂
  obtain ⟨l⟩ := nonempty_edge_of_comp_orbitMap (ζ := ζ) s hs
  obtain ⟨b, ⟨t⟩⟩ := InfinityCat.exists_compStruct d e'
  obtain ⟨g, ⟨tg⟩⟩ := InfinityCat.exists_compStruct e e'
  obtain ⟨q⟩ := nonempty_edge_of_etale (ζ := ζ) hκ b (χ := χ ≫ i.inv)
    (comp_eq_of_iso w.ringIso i (pointMap_compStruct (animatedAlgebras.piZero k) Z.proj t) hi hχ)
  obtain ⟨l', -⟩ := InfinityCat.exists_compStruct l q
  refine ⟨y', g, ?_, ⟨l'⟩⟩
  have hf : (e.map Z.proj).edge ∈ etaleCoverings k := he
  have hg : (e'.map Z.proj).edge ∈ etaleCoverings k := he'
  have h₁ := animatedAlgebras.IsEtale.comp (tg.map Z.proj) hf.1 hg.1
  have h₂ := animatedAlgebras.IsFaithfullyFlat.comp (tg.map Z.proj) hf.2 hg.2
  exact ⟨h₁, h₂⟩

end MainEquivalence

end
