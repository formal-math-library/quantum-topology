/-
Graded complexes with actions over other rings.
-/
import Canon.Lemmas.MonopoleFloer.Complex.HomotopyInverse
import Canon.Lemmas.MonopoleFloer.Levels.Coefficients
import Canon.Lemmas.MonopoleFloer.Levels.PolynomialHomology

/-!
# Graded complexes over other rings

A map of rings turns a complex with an action into one over the second ring.  Equivalences stay
equivalences if they commute with the actions up to a homotopy of chains.

## Main results

* `MonopoleFloer.IsGradedComplex.map`: graded complexes.
* `MonopoleFloer.IsEquivalenceBelow.map`: **equivalences in low degrees**.
* `MonopoleFloer.IsUnfolding.map`: unfolded complexes.
* `MonopoleFloer.nonempty_polynomialHomology_mapEntries_equiv`: homotopy equivalences.
-/

open Finsupp HeegaardFloer
open scoped Polynomial

namespace MonopoleFloer

open LevelComplex

variable {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') {G G' : Type*} {deg : G → ℤ}
  {deg' : G' → ℤ} {δ V : Module.End R (G →₀ R)} {δ' V' : Module.End R (G' →₀ R)}

/-- Over the same ring nothing changes. -/
theorem mapEntries_ringHomId (f : (G →₀ R) →ₗ[R] (G' →₀ R)) : mapEntries (.id R) f = f :=
  lhom_ext' fun x => LinearMap.ext_ring <| Finsupp.ext fun y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, lsingle_apply, mapEntries_single]
    simp

theorem HasDegree.map {j : ℤ} {f : (G →₀ R) →ₗ[R] (G' →₀ R)} (h : HasDegree deg deg' j f) :
    HasDegree deg deg' j (mapEntries φ f) := fun x => by
  rw [mapEntries_single]
  exact fun y hy => h x (support_mapRange hy)

/-- Maps that commute over another ring. -/
theorem commute_mapEntries {f g : Module.End R (G →₀ R)} (h : Commute f g) :
    Commute (mapEntries φ f) (mapEntries φ g) :=
  (mapEntries_comp φ g f).symm.trans ((congrArg (mapEntries φ) h.eq).trans (mapEntries_comp φ f g))

/-- **Graded complexes** over another ring. -/
theorem IsGradedComplex.map (h : IsGradedComplex deg δ V) :
    IsGradedComplex deg (mapEntries φ δ) (mapEntries φ V) where
  finite := h.finite
  hasDegree_differential := h.hasDegree_differential.map φ
  hasDegree_action := h.hasDegree_action.map φ
  differential_apply_differential x := by
    have h1 : δ ∘ₗ δ = 0 := LinearMap.ext h.differential_apply_differential
    rw [← LinearMap.comp_apply, ← mapEntries_comp, h1, map_zero, LinearMap.zero_apply]
  commute := commute_mapEntries φ h.commute

/-- **Equivalences in low degrees** over another ring, if they commute with the actions up to a
homotopy. -/
theorem IsEquivalenceBelow.map {N : ℤ} {f L : (G →₀ R) →ₗ[R] (G' →₀ R)}
    (hf : IsEquivalenceBelow N deg δ V deg' δ' V' f) (h : IsGradedComplex deg δ V)
    (h' : IsGradedComplex deg' δ' V') (hL : f ∘ₗ V - V' ∘ₗ f = δ' ∘ₗ L + L ∘ₗ δ) :
    IsEquivalenceBelow (N - 1) deg (mapEntries φ δ) (mapEntries φ V) deg' (mapEntries φ δ')
      (mapEntries φ V') (mapEntries φ f) := by
  obtain ⟨g, s, s', hg, -, -, hs, hs'⟩ := hf.exists_inverse h h'
  have hf' (x : G →₀ R') (hx : x ∈ supported R' R' {x | deg x ≤ N - 1}) :
      mapEntries φ f (mapEntries φ δ x) = mapEntries φ δ' (mapEntries φ f x) := by
    have h1 := mapEntries_congr (φ := φ) (F := f ∘ₗ δ) (F' := δ' ∘ₗ f) (fun x hx =>
      hf.map_differential x (supported_mono (fun a (ha : deg a ≤ N - 1) =>
        show deg a ≤ N by omega) hx)) hx
    rwa [mapEntries_comp, mapEntries_comp] at h1
  have hg' (y : G' →₀ R') (hy : y ∈ supported R' R' {y | deg' y ≤ N - 1}) :
      mapEntries φ g (mapEntries φ δ' y) = mapEntries φ δ (mapEntries φ g y) := by
    have h1 := mapEntries_congr (φ := φ) (F := g ∘ₗ δ') (F' := δ ∘ₗ g) hg.map_differential hy
    rwa [mapEntries_comp, mapEntries_comp] at h1
  have hgf (x : G →₀ R') (hx : x ∈ supported R' R' {x | deg x < N - 1}) :
      mapEntries φ g (mapEntries φ f x) - x =
        mapEntries φ δ (mapEntries φ s x) + mapEntries φ s (mapEntries φ δ x) := by
    have h1 := mapEntries_congr (φ := φ) (F := g ∘ₗ f - .id) (F' := δ ∘ₗ s + s ∘ₗ δ) hs hx
    rwa [mapEntries_sub, mapEntries_id, map_add, mapEntries_comp, mapEntries_comp,
      mapEntries_comp] at h1
  have hfg (y : G' →₀ R') (hy : y ∈ supported R' R' {y | deg' y < N - 1}) :
      mapEntries φ f (mapEntries φ g y) - y =
        mapEntries φ δ' (mapEntries φ s' y) + mapEntries φ s' (mapEntries φ δ' y) := by
    have h1 := mapEntries_congr (φ := φ) (F := f ∘ₗ g - .id) (F' := δ' ∘ₗ s' + s' ∘ₗ δ') hs' hy
    rwa [mapEntries_sub, mapEntries_id, map_add, mapEntries_comp, mapEntries_comp,
      mapEntries_comp] at h1
  exact
  { hasDegree := hf.hasDegree.map φ
    map_differential := hf'
    mem_range := fun x hx h0 ⟨w, hw⟩ => by
      obtain ⟨w, hw', h1⟩ := (h'.hasDegree_differential.map φ).exists_apply_eq
        (s := Set.Iio (N - 1)) (x := w) (hw ▸ (hf.hasDegree.map φ).apply_mem
          (fun a (ha : deg a < N - 1) b hb => show deg' b < N - 1 by omega) hx)
      refine ⟨mapEntries φ g w - mapEntries φ s x, ?_⟩
      have h2 := hgf x hx
      rw [← hw, ← h1, hg' w (supported_mono (fun a (ha : deg' a + -1 < N - 1) =>
        show deg' a ≤ N - 1 by omega) hw'), h0, map_zero, add_zero] at h2
      rw [map_sub, ← h2, sub_sub_cancel]
    exists_sub_mem_range := fun y hy h0 => ⟨mapEntries φ g y,
      (hg.hasDegree.map φ).apply_mem (fun a (ha : deg' a < N - 1) b hb =>
        show deg b < N - 1 by omega) hy, by
        rw [← hg' y (supported_mono (fun a (ha : deg' a < N - 1) => ha.le) hy), h0, map_zero],
      mapEntries φ s' y, by rw [hfg y hy, h0, map_zero, add_zero]⟩
    map_action := fun x _ h0 => ⟨mapEntries φ L x, by
      have h1 := LinearMap.congr_fun (congrArg (mapEntries φ) hL) x
      rw [mapEntries_sub, map_add, mapEntries_comp, mapEntries_comp, mapEntries_comp,
        mapEntries_comp] at h1
      simpa [h0] using h1.symm⟩ }

/-- **Bijections** between the chains of some generators over another ring. -/
theorem bijOn_mapEntries {f : (G →₀ R) →ₗ[R] (G' →₀ R)} {s : Set G} {t : Set G'}
    (h : Set.BijOn f (supported R R s) (supported R R t)) :
    Set.BijOn (mapEntries φ f) (supported R' R' s) (supported R' R' t) := by
  classical
  choose! g hg hfg using fun y (hy : y ∈ t) => h.surjOn (single_mem_supported R 1 hy)
  have h1 : ∀ y ∈ supported R R t, linearCombination R g y ∈ supported R R s ∧
      f (linearCombination R g y) = y := fun y hy => by
    rw [supported_eq_span_single] at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y, hy, rfl⟩ := hy
      simpa using ⟨hg y hy, hfg y hy⟩
    | zero => simp
    | add y z _ _ hy hz => exact ⟨by simpa using add_mem hy.1 hz.1, by simp [hy.2, hz.2]⟩
    | smul r y _ hy => exact ⟨by simpa using Submodule.smul_mem _ r hy.1, by simp [hy.2]⟩
  refine Set.InvOn.bijOn (f' := mapEntries φ (linearCombination R g))
    ⟨fun x hx => ?_, fun y hy => ?_⟩ (fun x hx => mapEntries_mem (fun x hx => h.mapsTo hx) hx)
    fun y hy => mapEntries_mem (fun y hy => (h1 y hy).1) hy
  · have h2 := mapEntries_congr (φ := φ) (F := linearCombination R g ∘ₗ f) (F' := .id) (fun x hx =>
      h.injOn (h1 _ (h.mapsTo hx)).1 hx (h1 _ (h.mapsTo hx)).2) hx
    rwa [mapEntries_comp, mapEntries_id] at h2
  · have h2 := mapEntries_congr (φ := φ) (F := f ∘ₗ linearCombination R g) (F' := .id) (fun y hy =>
      (h1 y hy).2) hy
    rwa [mapEntries_comp, mapEntries_id] at h2

/-- A bijective map over another ring. -/
theorem bijective_mapEntries {f : (G →₀ R) →ₗ[R] (G' →₀ R)} (h : Function.Bijective f) :
    Function.Bijective (mapEntries φ f) := by
  have h1 := bijOn_mapEntries φ (f := f) (s := .univ) (t := .univ) (by simpa using h.bijOn_univ)
  simpa using h1

/-- A map of complexes on homology, if its composite with a second one is homotopic to an
isomorphism. -/
private theorem exists_sub_mem_range {M M' : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] {δ : Module.End R M} {δ' : Module.End R M'} {F : M →ₗ[R] M'}
    {F' : M' →ₗ[R] M} {Θ H : Module.End R M} (h : Θ - F' ∘ₗ F = H ∘ₗ δ + δ ∘ₗ H)
    (hΘ : Function.Bijective Θ) (hδ : δ ∘ₗ δ = 0) (hF : F ∘ₗ δ = δ' ∘ₗ F)
    (hF' : F' ∘ₗ δ' = δ ∘ₗ F') :
    (∀ x, δ x = 0 → F x ∈ LinearMap.range δ' → x ∈ LinearMap.range δ) ∧
      ∀ y, δ y = 0 → ∃ x, δ' x = 0 ∧ F' x - y ∈ LinearMap.range δ := by
  replace hF (x) : F (δ x) = δ' (F x) := LinearMap.congr_fun hF x
  replace hF' (x) : F' (δ' x) = δ (F' x) := LinearMap.congr_fun hF' x
  have h0 (x) : δ (δ x) = 0 := LinearMap.congr_fun hδ x
  have h1 (x) : Θ x = F' (F x) + (H (δ x) + δ (H x)) :=
    sub_eq_iff_eq_add'.1 (LinearMap.congr_fun h x)
  have h2 (x) : Θ (δ x) = δ (Θ x) := by
    simp [h1, h0, hF, hF']
  refine ⟨fun x hx ⟨y, hy⟩ => ?_, fun y hy => ?_⟩
  · obtain ⟨z, hz⟩ := hΘ.2 (F' y + H x)
    refine ⟨z, hΘ.1 ?_⟩
    rw [h2, hz, map_add, ← hF', hy, h1, hx, map_zero, zero_add]
  · obtain ⟨z, rfl⟩ := hΘ.2 y
    have h3 : δ z = 0 := hΘ.1 (by rw [h2, hy, map_zero])
    refine ⟨F z, by rw [← hF, h3, map_zero], -H z, ?_⟩
    rw [h1, h3, map_zero, zero_add, map_neg, sub_add_cancel_left]

/-- **Homotopy equivalences**, up to isomorphisms, induce isomorphisms of the homologies with their
actions over all rings, if they commute with the actions up to a homotopy. -/
theorem nonempty_polynomialHomology_mapEntries_equiv {δ V : Module.End R (G →₀ R)}
    {δ' V' : Module.End R (G' →₀ R)} (hδ : δ ∘ₗ δ = 0) (hδ' : δ' ∘ₗ δ' = 0) (hV : Commute V δ)
    (hV' : Commute V' δ') {F L : (G →₀ R) →ₗ[R] (G' →₀ R)} {F' : (G' →₀ R) →ₗ[R] (G →₀ R)}
    (hF : F ∘ₗ δ = δ' ∘ₗ F) (hF' : F' ∘ₗ δ' = δ ∘ₗ F')
    (hL : F ∘ₗ V - V' ∘ₗ F = δ' ∘ₗ L + L ∘ₗ δ) {Θ H : Module.End R (G →₀ R)}
    (hΘ : Function.Bijective Θ) (h : Θ - F' ∘ₗ F = H ∘ₗ δ + δ ∘ₗ H)
    {Θ' H' : Module.End R (G' →₀ R)} (hΘ' : Function.Bijective Θ')
    (h' : Θ' - F ∘ₗ F' = H' ∘ₗ δ' + δ' ∘ₗ H') :
    Nonempty (polynomialHomology (mapEntries φ V) (mapEntries φ δ) ≃ₗ[R'[X]]
      polynomialHomology (mapEntries φ V') (mapEntries φ δ')) := by
  have e1 : mapEntries φ δ ∘ₗ mapEntries φ δ = 0 := by rw [← mapEntries_comp, hδ, map_zero]
  have e1' : mapEntries φ δ' ∘ₗ mapEntries φ δ' = 0 := by rw [← mapEntries_comp, hδ', map_zero]
  have e2 : mapEntries φ F ∘ₗ mapEntries φ δ = mapEntries φ δ' ∘ₗ mapEntries φ F := by
    rw [← mapEntries_comp, ← mapEntries_comp, hF]
  have e2' : mapEntries φ F' ∘ₗ mapEntries φ δ' = mapEntries φ δ ∘ₗ mapEntries φ F' := by
    rw [← mapEntries_comp, ← mapEntries_comp, hF']
  obtain ⟨a1, -⟩ := exists_sub_mem_range (F' := mapEntries φ F') (H := mapEntries φ H) (by
    rw [← mapEntries_comp, ← mapEntries_sub, h, map_add, mapEntries_comp, mapEntries_comp])
    (bijective_mapEntries φ hΘ) e1 e2 e2'
  obtain ⟨-, a2⟩ := exists_sub_mem_range (F' := mapEntries φ F) (H := mapEntries φ H') (by
    rw [← mapEntries_comp, ← mapEntries_sub, h', map_add, mapEntries_comp, mapEntries_comp])
    (bijective_mapEntries φ hΘ') e1' e2' e2
  have hc := commute_mapEntries φ hV
  refine nonempty_polynomialHomology_equiv_of_cycles hc (commute_mapEntries φ hV') le_rfl
    (fun x hx => ?_) (T := mapEntries φ F) (fun x hx => ?_) (fun x hx => ⟨mapEntries φ L x, ?_⟩)
    (fun x hx => ⟨a1 x hx, ?_⟩) (fun x hx => ⟨x, hx, by simp⟩) a2
  · exact (LinearMap.congr_fun hc.eq x).symm.trans
      ((congrArg (mapEntries φ V) hx).trans (map_zero _))
  · exact (LinearMap.congr_fun e2 x).symm.trans ((congrArg (mapEntries φ F) hx).trans (map_zero _))
  · have h1 := LinearMap.congr_fun (congrArg (mapEntries φ) hL) x
    rw [mapEntries_sub, map_add, mapEntries_comp, mapEntries_comp, mapEntries_comp,
      mapEntries_comp] at h1
    have h2 : mapEntries φ δ x = 0 := hx
    simpa [h2] using h1.symm
  · rintro ⟨y, rfl⟩
    exact ⟨mapEntries φ F y, (LinearMap.congr_fun e2 y).symm⟩

variable {A K : Type*} {O S U Q : Set A} {n nb m mb : A → A → R}

/-- The map of a matrix with finite rows over another ring. -/
theorem mapEntries_matrixEndomorphism {k : G → G → R} (hk : ∀ x, (Function.support (k x)).Finite) :
    mapEntries φ (matrixEndomorphism k) = matrixEndomorphism fun x y => φ (k x y) := by
  refine lhom_ext' fun x => LinearMap.ext_ring <| Finsupp.ext fun y => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, lsingle_apply, mapEntries_single, mapRange_apply,
    matrixEndomorphism_single_apply (hk x), matrixEndomorphism_single_apply ((hk x).subset
      fun y hy h => hy ((congrArg φ h).trans (map_zero φ)))]

theorem IsGradedCount.map {deg : A → ℤ} {r : ℤ} (h : IsGradedCount O S U deg r n nb) :
    IsGradedCount O S U deg r (fun x y => φ (n x y)) fun x y => φ (nb x y) where
  interior x y hx hy h0 := h.interior x y hx hy fun h1 => h0 ((congrArg φ h1).trans (map_zero φ))
  stable x y hx hy h0 := h.stable x y hx hy fun h1 => h0 ((congrArg φ h1).trans (map_zero φ))
  unstable x c hx hc h0 := h.unstable x c hx hc fun h1 => h0 ((congrArg φ h1).trans (map_zero φ))

/-- **Unfolded complexes** over another ring. -/
theorem IsUnfolding.map {N : ℤ} {deg : A → ℤ} {deg' : K → ℤ} {k v : K → K → R} {i j : A → K}
    (h : IsUnfolding N O S U Q deg n nb m mb deg' k v i j) :
    IsUnfolding N O S U Q deg (fun x y => φ (n x y)) (fun x y => φ (nb x y)) (fun x y => φ (m x y))
      (fun x y => φ (mb x y)) deg' (fun x y => φ (k x y)) (fun x y => φ (v x y)) i j :=
  { h with
    differential_left := fun x y hx hy => by
      rw [h.differential_left x y hx hy]
      split_ifs <;> simp
    differential_right := fun x c hx hc => by
      rw [h.differential_right x c hx hc]
      split_ifs <;> simp
    action_left := fun x y hx hy => by
      rw [h.action_left x y hx hy]
      split_ifs <;> simp
    action_right := fun x c hx hc => by
      rw [h.action_right x c hx hc]
      split_ifs <;> simp }

end MonopoleFloer
