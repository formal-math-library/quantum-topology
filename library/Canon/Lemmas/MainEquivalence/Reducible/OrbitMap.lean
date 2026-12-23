import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Subgroup.Cosets
import Canon.Lemmas.MainEquivalence.ParabolicComodules.LocalSections
import Canon.MainEquivalence.OpenOrbit
import Mathlib.RingTheory.RingHom.Flat

/-!
# Orbit maps of open orbits

Let an affine group `G` act on an affine scheme, and let the orbit of a point `v` be open with
stabiliser `P`.  The orbit map `g ↦ g v` is flat, its image lies in the orbit, and its fibres are
the cosets of `P`.

## Main results

* `MainEquivalence.map_orbitMap_eq_top`: the image lies in the orbit.
* `MainEquivalence.IsStabiliser.comp_orbitMap_eq_iff`: the fibres of the orbit map.
* `MainEquivalence.IsOpenOrbit.of_exists_section`: an orbit map with sections over open pieces is a
  flat covering.
-/

noncomputable section

universe u

open DerivedGeometry HopfAlgebra SatakeTheory.DerivedFoundations
open Algebra.TensorProduct (includeLeft includeRight map productMap)
open scoped TensorProduct

namespace MainEquivalence

variable {k H R P : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing P] [HopfAlgebra k P] {c : AffineCoaction k H R} {v : R →ₐ[k] k} {π : H →ₐc[k] P}
  {I : Ideal R}

/-- The translate of `v` by a point. -/
theorem comp_orbitMap_eq_translate {A : Type u} [CommRing A] [Algebra k A] (g : H →ₐ[k] A) :
    g.comp (orbitMap c v) = translate c.coact g ((Algebra.ofId k A).comp v) :=
  (comp_translate c.coact g _ _).trans (congrArg₂ (translate c.coact) (AlgHom.comp_id g)
    (congrArg (AlgHom.comp · v) (Subsingleton.elim (g.comp (Algebra.ofId k H)) _)))

/-- The translate of `v` by a product. -/
theorem algHom_mul_comp_orbitMap {A : Type u} [CommRing A] [Algebra k A]
    (g h : HopfAlgebra.Points k H A) : (algHom (g * h)).comp (orbitMap c v) =
      translate c.coact (algHom g) ((algHom h).comp (orbitMap c v)) := by
  rw [comp_orbitMap_eq_translate, comp_orbitMap_eq_translate, algHom_mul, translate_mul]

/-- The translate of `v` by the unit. -/
theorem algHom_one_comp_orbitMap {A : Type u} [CommRing A] [Algebra k A] :
    (algHom (1 : HopfAlgebra.Points k H A)).comp (orbitMap c v) = (Algebra.ofId k A).comp v :=
  (comp_orbitMap_eq_translate _).trans (translate_one c _)

section Ideal

variable (hI : ∀ {r : R}, r ∈ I → c.coact r ∈ I.map (includeRight : R →ₐ[k] H ⊗[k] R))

include hI

/-- A stable ideal on the translates of a point. -/
theorem map_translate_le {A : Type u} [CommRing A] [Algebra k A] (g : H →ₐ[k] A) (x : R →ₐ[k] A) :
    I.map (translate c.coact g x) ≤ I.map x := by
  refine Ideal.map_le_iff_le_comap.2 fun r hr => ?_
  have h := Ideal.mem_map_of_mem (productMap g x) (hI hr)
  rw [Ideal.map_mapₐ, Algebra.TensorProduct.productMap_right] at h
  exact h

/-- The orbit misses the zeros of the ideal. -/
theorem map_orbitMap_eq_top (hv : I.map v = ⊤) : I.map (orbitMap c v) = ⊤ := by
  let g : HopfAlgebra.Points k H H := Points.ofAlgHom k H (AlgHom.id k H)
  have h : translate c.coact (algHom g⁻¹) (orbitMap c v) = (Algebra.ofId k H).comp v := by
    have h := algHom_mul_comp_orbitMap (c := c) (v := v) g⁻¹ g
    rw [inv_mul_cancel, algHom_one_comp_orbitMap] at h
    exact h.symm
  refine top_le_iff.1 (le_trans (le_of_eq ?_) (map_translate_le hI (algHom g⁻¹) _))
  rw [h, ← Ideal.map_mapₐ, hv, Ideal.map_top]

end Ideal

namespace IsStabiliser

variable (hv : IsStabiliser c v π)

include hv

/-- The fibres of the orbit map are the cosets of the stabiliser. -/
theorem comp_orbitMap_eq_iff {A : CommAlgCat.{u} k} (g₁ g₂ : HopfAlgebra.Points k H A) :
    (g₁ : WithConv (H →ₐ[k] A)).ofConv.comp (orbitMap c v) =
      (g₂ : WithConv (H →ₐ[k] A)).ofConv.comp (orbitMap c v) ↔
        g₁⁻¹ * g₂ ∈ subgroupPoints π A := by
  refine Iff.trans (b := (algHom (g₁⁻¹ * g₂)).comp (orbitMap c v) = (Algebra.ofId k A).comp v)
    ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun ⟨p, hp⟩ => ?_⟩
  · rw [algHom_mul_comp_orbitMap]
    refine (congrArg _ h.symm).trans ((algHom_mul_comp_orbitMap g₁⁻¹ g₁).symm.trans ?_)
    rw [inv_mul_cancel, algHom_one_comp_orbitMap]
  · have h₁ := algHom_mul_comp_orbitMap (c := c) (v := v) g₁ (g₁⁻¹ * g₂)
    rw [mul_inv_cancel_left, h, ← comp_orbitMap_eq_translate] at h₁
    exact h₁.symm
  · obtain ⟨p, hp⟩ := hv.exists_comp_eq h
    exact ⟨Points.ofAlgHom k P p, algHom_injective hp⟩
  · rw [← hp]
    exact (congrArg (algHom p).comp hv.comp_orbitMap).trans
      (congrArg (AlgHom.comp · v) (Subsingleton.elim ((algHom p).comp (Algebra.ofId k P)) _))

/-- Where it has a section, the orbit map is flat. -/
theorem flat_of_section {r : R} {s : H →ₐ[k] Localization.Away r}
    (hs : s.comp (orbitMap c v) = IsScalarTower.toAlgHom k R (Localization.Away r)) :
    ((algebraMap H (Localization.Away (orbitMap c v r))).comp (orbitMap c v).toRingHom).Flat := by
  let L := Localization.Away r
  let M := Localization.Away (orbitMap c v r)
  let e : H →ₐ[k] M := IsScalarTower.toAlgHom k H M
  obtain ⟨o, ho⟩ := exists_liftAway (e.comp (orbitMap c v))
    (IsLocalization.Away.algebraMap_isUnit (S := M) (orbitMap c v r))
  -- a point `g` of the group is the product of the section at `g v` and a point of the stabiliser
  obtain ⟨p, hp⟩ := (hv.comp_orbitMap_eq_iff (A := .of k M) (Points.ofAlgHom k H (o.comp s))
    (Points.ofAlgHom k H e)).1 (AlgHom.ext fun x =>
      (congrArg o (DFunLike.congr_fun hs x)).trans (ho x))
  let N := L ⊗[k] P
  let g₁ : HopfAlgebra.Points k H N := Points.ofAlgHom k H (includeLeft.comp s)
  let q : HopfAlgebra.Points k P N := Points.ofAlgHom k P includeRight
  let g₂ : HopfAlgebra.Points k H N := g₁ * pointsPrecomp π (.of k N) q
  have hg (x : R) : algHom g₂ (orbitMap c v x) = algebraMap R L x ⊗ₜ 1 :=
    (DFunLike.congr_fun ((hv.comp_orbitMap_eq_iff (A := .of k N) g₁ g₂).2
      ⟨q, (inv_mul_cancel_left _ _).symm⟩) x).symm.trans
        (congrArg (includeLeft : L →ₐ[k] N) (DFunLike.congr_fun hs x))
  obtain ⟨Φ, hΦ⟩ := exists_liftAway (r := orbitMap c v r) (algHom g₂) (hg r ▸
    (IsLocalization.Away.algebraMap_isUnit (S := L) r).map (includeLeft : L →ₐ[k] N))
  let Ψ : N →ₐ[k] M := productMap o (algHom p)
  have hΨ : ∀ m, Ψ (Φ m) = m := liftAway_ext (f := Ψ.comp Φ) (g := AlgHom.id k M) fun b => by
    refine (congrArg Ψ (hΦ b)).trans ?_
    have h₁ : pointsMap k H Ψ g₁ = Points.ofAlgHom k H (o.comp s) :=
      algHom_injective (congrArg (AlgHom.comp · s) (Algebra.TensorProduct.productMap_left o _))
    have h₂ : pointsMap k P Ψ q = p :=
      algHom_injective (Algebra.TensorProduct.productMap_right o _)
    have h := pointsMap_mul_pointsPrecomp (π := π) Ψ g₁ q
    rw [h₁, h₂] at h
    exact congrArg (fun x => algHom x b) (h.trans (eq_inv_mul_iff_mul_eq.1 hp))
  have hΦo : ∀ l, Φ (o l) = l ⊗ₜ 1 := liftAway_ext (f := Φ.comp o) (g := includeLeft) fun x =>
    (congrArg Φ (ho x)).trans ((hΦ _).trans (hg x))
  let _ : Algebra L M := o.toRingHom.toAlgebra
  have h : o.toRingHom.Flat := Module.Flat.of_retract (R := L) (M := N) (N := M)
    { Φ.toLinearMap with
      map_smul' := fun l m => (map_mul Φ (o l) m).trans
        ((congrArg (· * Φ m) (hΦo l)).trans (Algebra.smul_def l (Φ m)).symm) }
    { Ψ.toLinearMap with
      map_smul' := fun l n => (congrArg Ψ (Algebra.smul_def l n)).trans ((map_mul Ψ _ _).trans
        (congrArg (· * Ψ n) (DFunLike.congr_fun (Algebra.TensorProduct.productMap_left o _) l))) }
    (LinearMap.ext hΨ)
  have h₁ : (algebraMap R L).Flat :=
    RingHom.flat_algebraMap_iff.2 (IsLocalization.flat L (.powers r))
  exact (congrArg RingHom.Flat (RingHom.ext ho)).mp (h₁.comp h)

end IsStabiliser

/-- The orbit is open if the orbit map has sections over open pieces. -/
theorem IsOpenOrbit.of_exists_section (hv : IsStabiliser c v π)
    (hI : ∀ {r : R}, r ∈ I → c.coact r ∈ I.map (includeRight : R →ₐ[k] H ⊗[k] R))
    (hIv : I.map v = ⊤)
    (h : ∀ {q : PrimeSpectrum R}, ¬ I ≤ q.asIdeal → ∃ r ∉ q.asIdeal,
      ∃ s : H →ₐ[k] Localization.Away r,
        s.comp (orbitMap c v) = IsScalarTower.toAlgHom k R (Localization.Away r)) :
    IsOpenOrbit c v π I where
  toIsStabiliser := hv
  coact_mem := hI
  map_eq_top := hIv
  flat_orbitMap := by
    let T : Set R := {r | ∃ s : H →ₐ[k] Localization.Away r,
      s.comp (orbitMap c v) = IsScalarTower.toAlgHom k R (Localization.Away r)}
    refine RingHom.Flat.ofLocalizationSpanTarget _ (orbitMap c v '' T) ?_ ?_
    · by_contra hT
      obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ hT
      obtain ⟨r, hr, hs⟩ := h
        (q := PrimeSpectrum.comap (orbitMap c v).toRingHom ⟨Q, hQ.isPrime⟩) fun hIQ =>
          hQ.ne_top (top_le_iff.1 (map_orbitMap_eq_top hI hIv ▸ Ideal.map_le_iff_le_comap.2 hIQ))
      exact hr (hle (Ideal.subset_span ⟨r, hs, rfl⟩))
    · rintro ⟨_, r, ⟨s, hs⟩, rfl⟩
      exact hv.flat_of_section hs
  mem_range {q} hq := by
    obtain ⟨r, hr, s, hs⟩ := h hq
    obtain ⟨Q, rfl⟩ := (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).ge hr
    refine ⟨PrimeSpectrum.comap s.toRingHom Q, ?_⟩
    rw [← PrimeSpectrum.comap_comp_apply]
    exact congrArg (fun f : R →ₐ[k] Localization.Away r => PrimeSpectrum.comap f.toRingHom Q) hs

end MainEquivalence
