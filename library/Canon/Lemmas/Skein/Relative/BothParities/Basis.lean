/-
The skein module of all relative framed links over two framed points.
-/
import Canon.Lemmas.FurtherNotions.DirectedBracket.Basis
import Canon.Lemmas.Skein.Relative.BothParities

/-!
# The relative skein module of two framed points

The bands of a relative framed link run through the framed points in either direction.  When there
are two framed points, the band that joins them has an even or an odd number of half twists, and no
isotopy and no skein relation changes this parity.  So the module of all relative framed links is
the product of two modules of links that respect directions of the framed points.  Przytycki's
Theorem 3.10 describes each of them, and the module of all links has twice as many basis elements.

## Main results

* `Skein.BothParities.exists_linearEquiv_prod`: the product of the modules for the two parities.
* `Skein.BothParities.exists_basis`: the basis over a bundle of intervals.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.BothParities

open EitherWay FamilySkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

section Turn

variable {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {δ : Fin k → ℝ}

/-- The bands of a relative framed link run through the framed points in either direction. -/
private theorem isRelBandSystem_of_turn (hδ : ∀ i, |δ i| = 1) {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (h : IsRelBandSystem I N (fun i t => ξ i (δ i * t)) b a) :
    IsRelBandSystem I N ξ b a := by
  obtain ⟨⟨δ', hδ', hp⟩, ht⟩ := h
  exact ⟨⟨fun i => δ i * δ' i, fun i => by rw [abs_mul, hδ, hδ', one_mul],
    by simpa only [mul_assoc] using hp⟩, ht⟩

/-- A relative framed link is one for all directions of the framed points. -/
private theorem isRelLink_of_turn (hδ : ∀ i, |δ i| = 1) {L : Set W}
    (h : IsRelLink I N (fun i t => ξ i (δ i * t)) L) : IsRelLink I N ξ L := by
  obtain ⟨n, m, b, a, h, hL⟩ := h
  exact ⟨n, m, b, a, isRelBandSystem_of_turn hδ h, hL⟩

/-- The links of a family for some directions of the framed points map to the module of all relative
framed links. -/
private theorem exists_linearMap_turn (hδ : ∀ i, |δ i| = 1) (o : Manifold.Orientation I W)
    (R : Type*) [CommRing R] (A : Rˣ) (𝓛 : Set (Set W)) :
    ∃ T : FamilySkeinModule o N (fun i t => ξ i (δ i * t)) R A 𝓛 →ₗ[R]
        FamilySkeinModule o N ξ R A {K | IsRelLink I N ξ K},
      ∀ L ∈ 𝓛, IsRelLink I N (fun i t => ξ i (δ i * t)) L →
        T (.mk o N _ R A 𝓛 L) = .mk o N ξ R A _ L := by
  have hl : ∀ L : Link I N (fun i t => ξ i (δ i * t)) 𝓛, IsRelLink I N ξ L.1.1 := fun L =>
    isRelLink_of_turn hδ L.1.2
  let ι : Link I N (fun i t => ξ i (δ i * t)) 𝓛 → Link I N ξ {K | IsRelLink I N ξ K} := fun L =>
    .ofMem (hl L) (hl L)
  refine ⟨FamilySkeinModule.lift (FamilySkeinModule.mk o N ξ R A {K | IsRelLink I N ξ K})
    (fun L L' h => ?_) (fun Lp L0 Li h => ?_) (fun L L' h => ?_), fun L hL hL' =>
    FamilySkeinModule.lift_mk _ _ _ _ (Link.ofMem hL' hL)⟩
  · obtain ⟨n, m, b, a, h1, h2, h, h3⟩ := h
    exact mk_eq_mk_of_relBandIsotopic o N ξ R A _
      ⟨n, m, b, a, h1, h2, fun u hu => isRelBandSystem_of_turn hδ (h u hu), h3⟩
  · obtain ⟨-, -, φ, h1, h2, ⟨n, m, b, a, h, h3⟩, h4⟩ := h
    exact mk_eq_of_isRelSkeinTriple o N ξ R A _ (Lp := ι Lp) (L0 := ι L0) (Li := ι Li)
      ⟨hl L0, hl Li, φ, h1, h2, ⟨n, m, b, a, isRelBandSystem_of_turn hδ h, h3⟩, h4⟩
  · exact mk_eq_of_isRelTrivialUnion o N ξ R A _ (L := ι L) (L' := ι L') ⟨hl L, hl L', h.2.2⟩

end Turn

variable {ξ : Fin 2 → ℝ → W}

/-- **The module of all relative framed links over two framed points.**  Every relative framed link
respects either the given directions of the two framed points or those with the first one reversed.
The skein module of all relative framed links is the product of the modules of these two families of
links. -/
theorem exists_linearEquiv_prod [FiniteDimensional ℝ E] (hξ : IsFramedPoints I univ ξ)
    (o : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ) :
    (∀ L, IsRelLink I univ ξ L ↔
      IsDirectedRelLink I univ ξ L ∨ IsDirectedRelLink I univ (turned ξ) L) ∧
    ∃ e : FamilySkeinModule o univ ξ R A {K | IsRelLink I univ ξ K} ≃ₗ[R]
        FamilySkeinModule o univ ξ R A {K | IsDirectedRelLink I univ ξ K} ×
          FamilySkeinModule o univ (turned ξ) R A {K | IsDirectedRelLink I univ (turned ξ) K},
      (∀ L, IsDirectedRelLink I univ ξ L → e (.mk o univ ξ R A _ L) = (.mk o univ ξ R A _ L, 0)) ∧
      ∀ L, IsDirectedRelLink I univ (turned ξ) L →
        e (.mk o univ ξ R A _ L) = (0, .mk o univ (turned ξ) R A _ L) := by
  have hδ : ∀ i, |(![-1, 1] : Fin 2 → ℝ) i| = 1 := fun i => by fin_cases i <;> simp
  have hη : IsFramedPoints I univ (turned ξ) := FurtherNotions.TransverseEnds.isFramedPoints_turn hξ hδ
  have hlink : ∀ L, IsRelLink I univ ξ L ↔
      IsDirectedRelLink I univ ξ L ∨ IsDirectedRelLink I univ (turned ξ) L := fun L =>
    ⟨fun ⟨n, m, b, a, ⟨⟨δ, hδ, hp⟩, ht⟩, hL⟩ =>
      EitherWay.redirect_cases hδ (p := (IsDirectedRelLink I univ · L)) (fun _ h => h.comp_neg)
        ⟨⟨n, m, b, a, hp.isRelBandSystem ht, hL⟩, n, m, b, a, hp, hL⟩,
      fun h => h.elim And.left fun h => isRelLink_of_turn hδ h.1⟩
  refine ⟨hlink, ?_⟩
  -- the maps between the modules
  have h1 := exists_linearMap_turn (N := univ) (ξ := ξ) (δ := 1) (by simp) o R A
    {K | IsDirectedRelLink I univ ξ K}
  have h2 := exists_linearMap o R A hξ (δ := 1) (by simp)
  have h3 := exists_linearMap_turn (N := univ) (ξ := ξ) hδ o R A
    {K | IsDirectedRelLink I univ (turned ξ) K}
  have h4 := exists_linearMap o R A hξ hδ
  rw [show (fun i t => ξ i ((1 : Fin 2 → ℝ) i * t)) = ξ by simp] at h1 h2
  rw [show (fun i t => ξ i ((![-1, 1] : Fin 2 → ℝ) i * t)) = turned ξ from rfl] at h3 h4
  obtain ⟨T, hT⟩ := h1
  obtain ⟨G, hG⟩ := h2
  obtain ⟨T', hT'⟩ := h3
  obtain ⟨G', hG'⟩ := h4
  obtain ⟨e, he⟩ := FurtherNotions.DirectedBracket.exists_linearEquiv hξ o R A
  obtain ⟨e', he'⟩ := FurtherNotions.DirectedBracket.exists_linearEquiv hη o R A
  have h1 : ∀ L, IsDirectedRelLink I univ ξ L → (e.symm (G (.mk o univ ξ R A _ L)),
      e'.symm (G' (.mk o univ ξ R A _ L))) = (.mk o univ ξ R A _ L, 0) := fun L h => by
    rw [hG L h.1, hG' L h.1, Directed.RelSkeinModule.mk_eq_zero_of_not_isRelLink _ _ _ _ _
      (not_isRelLink_turned hξ h.2), map_zero, ← he L h, e.symm_apply_apply]
  have h2 : ∀ L, IsDirectedRelLink I univ (turned ξ) L → (e.symm (G (.mk o univ ξ R A _ L)),
      e'.symm (G' (.mk o univ ξ R A _ L))) = (0, .mk o univ (turned ξ) R A _ L) := fun L h => by
    have hL := (hlink L).2 (.inr h)
    rw [hG L hL, hG' L hL, Directed.RelSkeinModule.mk_eq_zero_of_not_isRelLink _ _ _ _ _
      fun h' => not_isRelLink_turned hξ h' h.2, map_zero]
    exact congrArg _ (e'.symm_apply_eq.2 (he' L h).symm)
  refine ⟨.ofLinearMap ((e.symm.toLinearMap ∘ₗ G).prod (e'.symm.toLinearMap ∘ₗ G'))
    (T.coprod T') (LinearMap.prod_ext ?_ ?_) ?_, h1, h2⟩
  · refine hom_ext fun L h hL => ?_
    simpa [hT L h hL] using h1 L h
  · refine hom_ext fun L h hL => ?_
    simpa [hT' L h hL] using h2 L h
  · refine hom_ext fun L hL _ => ?_
    rcases (hlink L).1 hL with h | h
    · simpa [Prod.mk.inj (h1 L h)] using hT L h h.1
    · simpa [Prod.mk.inj (h2 L h)] using hT' L h h.1

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {p : W → F} {s : F → W}

/-- **The basis for bands of both parities.**  Let `W` be an oriented bundle of intervals with zero
section `s` over a surface `F` every component of which meets the boundary, and let there be two
framed points whose centres lie on the zero section over the boundary of `F`.  For each isotopy
class `c` of smooth relative multicurves with these end points choose framings `L c` and `L' c` of
members of `c`, which respect the given directions of the framed points and those with the first one
reversed.  The classes of all links `L c` and `L' c` form a basis of the skein module of all
relative framed links. -/
theorem exists_basis (hI : Module.finrank ℝ E = 3) (o : Manifold.Orientation I W)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hF : ∀ x : F, ∃ y ∈ connectedComponent x, y ∈ (𝓡∂ 2).boundary F) (R : Type*) [CommRing R]
    (A : Rˣ) (hξ : IsFramedPoints I univ ξ) (hc : ∀ i, ξ i 0 ∈ s '' (𝓡∂ 2).boundary F)
    (L L' : Surface.SmoothRelMulticurveClass {x : F | ∃ i, s x = ξ i 0} → Set W)
    (hL : ∀ c, ∃ C ∈ c, IsRelFramingOf I univ ξ (L c) (s '' C))
    (hL' : ∀ c, ∃ C ∈ c, IsRelFramingOf I univ (turned ξ) (L' c) (s '' C)) :
    ∃ B : Module.Basis (Surface.SmoothRelMulticurveClass {x : F | ∃ i, s x = ξ i 0} ⊕
        Surface.SmoothRelMulticurveClass {x : F | ∃ i, s x = ξ i 0}) R
        (FamilySkeinModule o univ ξ R A {K | IsRelLink I univ ξ K}),
      (∀ c, B (.inl c) = .mk o univ ξ R A _ (L c)) ∧
        ∀ c, B (.inr c) = .mk o univ ξ R A _ (L' c) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hI
  have hη : IsFramedPoints I univ (turned ξ) := FurtherNotions.TransverseEnds.isFramedPoints_turn hξ
    fun i => by fin_cases i <;> simp
  have hP : {x : F | ∃ i, s x = turned ξ i 0} = {x : F | ∃ i, s x = ξ i 0} := by simp [turned]
  obtain ⟨-, e, he, he'⟩ := exists_linearEquiv_prod hξ o R A
  have h := (FurtherNotions.DirectedBracket.free_and_basis hI o hps hF R A hξ).2 hc L hL
  have h' := (FurtherNotions.DirectedBracket.free_and_basis hI o hps hF R A hη).2
  rw [hP] at h'
  have h' := h' (by simpa [turned] using hc) L' hL'
  refine ⟨((Module.Basis.mk h.1 h.2.ge).prod (Module.Basis.mk h'.1 h'.2.ge)).map e.symm,
    fun c => ?_, fun c => ?_⟩
  · obtain ⟨C, -, hK, n, m, b, a, hp, hab, -⟩ := hL c
    simpa [LinearEquiv.symm_apply_eq] using (he (L c) ⟨hK, n, m, b, a, hp, hab⟩).symm
  · obtain ⟨C, -, hK, n, m, b, a, hp, hab, -⟩ := hL' c
    simpa [LinearEquiv.symm_apply_eq] using (he' (L' c) ⟨hK, n, m, b, a, hp, hab⟩).symm

end Skein.BothParities
