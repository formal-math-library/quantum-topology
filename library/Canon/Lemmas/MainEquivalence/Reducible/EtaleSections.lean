import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.Checks.RingTheory.SmoothEtaleCovering
import Canon.Lemmas.MainEquivalence.Reducible.OrbitMap
import Mathlib.RingTheory.Etale.Descent

/-!
# Étale sections of orbit maps

Let an affine algebraic group `G` act on an affine scheme over a field of characteristic zero, and
let the orbit of a point `v` be open with stabiliser `P`.  The product of `G` with itself over the
orbit is the product of `G` and `P`.  As `P` is smooth, so is the orbit map, and it has sections
over étale coverings of the orbit.

## Main results

* `MainEquivalence.exists_etale_algHom_of_smooth_self`: flat algebras which are smooth over
  themselves have étale local sections.
* `MainEquivalence.IsStabiliser.nonempty_tensorProduct_algEquiv`: the product of `G` with itself.
* `MainEquivalence.IsOpenOrbit.exists_etale_section`: the sections near a point.
* `MainEquivalence.IsOpenOrbit.exists_etale_sections`: a section over a covering of a scheme over
  the orbit.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry HopfAlgebra SatakeTheory.DerivedFoundations
open Algebra.TensorProduct (includeLeft includeRight productMap)
open scoped TensorProduct

namespace MainEquivalence

section Rings

variable {R H : Type u} [CommRing R] [CommRing H] [Algebra R H] [Module.Flat R H]

/-- A flat algebra that is smooth after the base change to itself is smooth over the open parts of
its image. -/
theorem smooth_tensorProduct_away (hH : Algebra.Smooth H (H ⊗[R] H)) {r : R}
    (hr : ∀ q : PrimeSpectrum R, r ∉ q.asIdeal →
      q ∈ Set.range (PrimeSpectrum.comap (algebraMap R H)))
    (L : Type u) [CommRing L] [Algebra R L] [IsLocalization.Away r L] :
    Algebra.Smooth L (L ⊗[R] H) := by
  let T := L ⊗[R] H
  have : Module.FaithfullyFlat L T := .of_comap_surjective fun p =>
    Checks.SmoothEtale.mem_range_comap_tensorProduct (hr _
      ((PrimeSpectrum.localization_away_comap_range L r).le ⟨p, rfl⟩))
  let _ : Algebra H T := (includeRight : H →ₐ[R] T).toRingHom.toAlgebra
  have : IsScalarTower R H T := .of_algebraMap_eq fun x =>
    ((includeRight : H →ₐ[R] T).commutes x).symm
  have : Algebra.Smooth T (T ⊗[L] T) :=
    .of_equiv ((Algebra.TensorProduct.cancelBaseChange R H T T H).trans
      (Algebra.TensorProduct.cancelBaseChange R L T T H).symm)
  exact .of_smooth_tensorProduct_of_faithfullyFlat T

/-- Such an algebra has sections over étale coverings of its image. -/
theorem exists_etale_algHom_of_smooth_self (hH : Algebra.Smooth H (H ⊗[R] H)) {r : R}
    (hr : ∀ q : PrimeSpectrum R, r ∉ q.asIdeal →
      q ∈ Set.range (PrimeSpectrum.comap (algebraMap R H))) {q : PrimeSpectrum R}
    (hq : r ∉ q.asIdeal) : ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S), Algebra.Etale R S ∧
      q ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) ∧ Nonempty (H →ₐ[R] S) := by
  obtain ⟨L, _, _, _⟩ : ∃ (L : Type u) (_ : CommRing L) (_ : Algebra R L),
    IsLocalization.Away r L := ⟨Localization.Away r, inferInstance, inferInstance, inferInstance⟩
  have := smooth_tensorProduct_away hH hr L
  obtain ⟨p, rfl⟩ := (PrimeSpectrum.localization_away_comap_range L r).ge hq
  obtain ⟨p', rfl⟩ := Checks.SmoothEtale.mem_range_comap_tensorProduct (hr _ hq)
  obtain ⟨S, _, _, hS, ⟨p'', hp''⟩, ⟨s⟩⟩ :=
    Checks.SmoothEtale.exists_etale_algHom_over (R := L) (A := L ⊗[R] H) p'
  let _ : Algebra R S := ((algebraMap L S).comp (algebraMap R L)).toAlgebra
  have : IsScalarTower R L S := .of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale R L := .of_isLocalizationAway r
  exact ⟨S, inferInstance, inferInstance, .comp R L S, ⟨p'', by rw [← hp'']; rfl⟩,
    ⟨(s.restrictScalars R).comp includeRight⟩⟩

end Rings

variable {k H R P : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing P] [HopfAlgebra k P] {c : AffineCoaction k H R} {v : R →ₐ[k] k} {π : H →ₐc[k] P}
  {I : Ideal R}

/-- **The product of the group with itself over an orbit** is its product with the stabiliser. -/
theorem IsStabiliser.nonempty_tensorProduct_algEquiv (hv : IsStabiliser c v π) [Algebra R H]
    [IsScalarTower k R H] (hφ : IsScalarTower.toAlgHom k R H = orbitMap c v) :
    Nonempty (H ⊗[k] P ≃ₐ[H] H ⊗[R] H) := by
  have hφ' (x : R) : orbitMap c v x = algebraMap R H x := (DFunLike.congr_fun hφ x).symm
  let M := H ⊗[R] H
  let i₁ : H →ₐ[k] M := (includeLeft : H →ₐ[R] M).restrictScalars k
  let i₂ : H →ₐ[k] M := (includeRight : H →ₐ[R] M).restrictScalars k
  -- the two points of the product differ by a point of the stabiliser
  obtain ⟨p, hp⟩ := (hv.comp_orbitMap_eq_iff (A := .of k M) (Points.ofAlgHom k H i₁)
    (Points.ofAlgHom k H i₂)).1 (AlgHom.ext fun x => by
      change i₁ (orbitMap c v x) = i₂ (orbitMap c v x)
      rw [hφ']
      exact ((includeLeft : H →ₐ[R] M).commutes x).trans
        ((includeRight : H →ₐ[R] M).commutes x).symm)
  let N := H ⊗[k] P
  let g₁ : HopfAlgebra.Points k H N := Points.ofAlgHom k H includeLeft
  let q : HopfAlgebra.Points k P N := Points.ofAlgHom k P includeRight
  let g₂ : HopfAlgebra.Points k H N := g₁ * pointsPrecomp π (.of k N) q
  have hg (x : R) : algHom g₂ (algebraMap R H x) = algebraMap R H x ⊗ₜ 1 := by
    rw [← hφ']
    exact (DFunLike.congr_fun ((hv.comp_orbitMap_eq_iff (A := .of k N) g₁ g₂).2
      ⟨q, (inv_mul_cancel_left _ _).symm⟩) x).symm
  let Φ : M →ₐ[H] N := Algebra.TensorProduct.lift (Algebra.ofId H N)
    { algHom g₂ with commutes' := hg } fun _ _ => .all _ _
  let Ψ : N →ₐ[H] M := Algebra.TensorProduct.lift (Algebra.ofId H M) (algHom p) fun _ _ => .all _ _
  have hΨp (x : P) : Ψ (1 ⊗ₜ x) = algHom p x :=
    (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, one_mul])
  have hΦp (x : H) : Φ (1 ⊗ₜ x) = algHom g₂ x :=
    (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, one_mul]; rfl)
  have hp' : Points.ofAlgHom k H i₁ * pointsPrecomp π (.of k M) p = Points.ofAlgHom k H i₂ :=
    eq_inv_mul_iff_mul_eq.1 hp
  have h₁ (x : H) : Ψ (algHom g₂ x) = i₂ x := by
    have h := pointsMap_mul_pointsPrecomp (π := π) (Ψ.restrictScalars k) g₁ q
    have h₁ : pointsMap k H (Ψ.restrictScalars k) g₁ = Points.ofAlgHom k H i₁ :=
      algHom_injective (AlgHom.ext fun y => Ψ.commutes y)
    have h₂ : pointsMap k P (Ψ.restrictScalars k) q = p := algHom_injective (AlgHom.ext hΨp)
    rw [h₁, h₂] at h
    exact congrArg (fun y => algHom y x) (h.trans hp')
  have h₂ (x : P) : Φ (algHom p x) = 1 ⊗ₜ x := by
    have h := pointsMap_mul_pointsPrecomp (π := π) (Φ.restrictScalars k) (Points.ofAlgHom k H i₁) p
    have h₁ : pointsMap k H (Φ.restrictScalars k) (Points.ofAlgHom k H i₁) = g₁ :=
      algHom_injective (AlgHom.ext fun y => Φ.commutes y)
    have h₂ : pointsMap k H (Φ.restrictScalars k) (Points.ofAlgHom k H i₂) = g₂ :=
      algHom_injective (AlgHom.ext hΦp)
    rw [hp', h₁, h₂] at h
    have h₃ : pointsPrecomp π (.of k N) q =
        pointsPrecomp π (.of k N) (pointsMap k P (Φ.restrictScalars k) p) :=
      (mul_right_inj g₁).1 h
    exact congrArg (fun y => algHom y x)
      (pointsPrecomp_injective π hv.surjective (.of k N) h₃).symm
  have e₁ : Ψ.comp Φ = AlgHom.id H M := AlgHom.ext fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b =>
      have h : a ⊗ₜ[R] b = a • (1 ⊗ₜ[R] b : M) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h, map_smul, map_smul]
      exact congrArg (a • ·) ((congrArg Ψ (hΦp b)).trans (h₁ b))
  have e₂ : Φ.comp Ψ = AlgHom.id H N := AlgHom.ext fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b =>
      have h : a ⊗ₜ[k] b = a • (1 ⊗ₜ[k] b : N) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h, map_smul, map_smul]
      exact congrArg (a • ·) ((congrArg Φ (hΨp b)).trans (h₂ b))
  exact ⟨.ofAlgHom Ψ Φ e₁ e₂⟩

/-- **Orbit maps have sections** over étale coverings of an open orbit. -/
theorem IsOpenOrbit.exists_etale_section [CharZero k] [Algebra.FiniteType k H]
    (hv : IsOpenOrbit c v π I) {q : PrimeSpectrum R} (hq : ¬ I ≤ q.asIdeal) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra R S) (_ : IsScalarTower k R S)
      (s : H →ₐ[k] S), Algebra.Etale R S ∧
        q ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) ∧
          s.comp (orbitMap c v) = IsScalarTower.toAlgHom k R S := by
  obtain ⟨r, hrI, hr⟩ := SetLike.not_le_iff_exists.1 hq
  have : Algebra.FiniteType k P := .of_surjective (π : H →ₐ[k] P) hv.surjective
  have := HopfAlgebra.smooth_of_finiteType_of_charZero k P
  let _ : Algebra R H := (orbitMap c v).toRingHom.toAlgebra
  have : IsScalarTower k R H := .of_algebraMap_eq fun x => ((orbitMap c v).commutes x).symm
  have : Module.Flat R H := hv.flat_orbitMap
  obtain ⟨e⟩ := hv.nonempty_tensorProduct_algEquiv rfl
  obtain ⟨S, _, _, hS, hqS, ⟨s⟩⟩ := exists_etale_algHom_of_smooth_self (.of_equiv e)
    (fun p hp => hv.mem_range fun h => hp (h hrI)) hr
  let _ : Algebra k S := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq fun _ => rfl
  exact ⟨S, inferInstance, inferInstance, inferInstance, this, s.restrictScalars k, hS, hqS,
    AlgHom.ext fun x => s.commutes x⟩

/-- Over a scheme with a map to an open orbit, the orbit map has a section after one étale
covering, which comes from an étale algebra over the whole scheme. -/
theorem IsOpenOrbit.exists_etale_sections [CharZero k] [Algebra.FiniteType k H]
    (hv : IsOpenOrbit c v π I) {A : CommAlgCat.{u} k} {ρ : CommAlgCat.of k R ⟶ A}
    (hI : I.map ρ.hom = ⊤) :
    ∃ (S B : CommAlgCat.{u} k) (κ : CommAlgCat.of k R ⟶ S) (s : H →ₐ[k] S) (g : A ⟶ B) (χ : S ⟶ B),
      κ.hom.toRingHom.Etale ∧ s.comp (orbitMap c v) = κ.hom ∧ g.hom.toRingHom.Etale ∧
        g.hom.toRingHom.FaithfullyFlat ∧ κ ≫ χ = ρ ≫ g := by
  have key (Q : PrimeSpectrum A) := hv.exists_etale_section
    (q := PrimeSpectrum.comap ρ.hom.toRingHom Q) fun h =>
      Q.2.ne_top (top_le_iff.1 (hI ▸ Ideal.map_le_iff_le_comap.2 h))
  choose S _ _ _ _ s hS hQ hs using key
  have hopen (Q) : IsOpen (PrimeSpectrum.comap ρ.hom.toRingHom ⁻¹'
      Set.range (PrimeSpectrum.comap (algebraMap R (S Q)))) :=
    have := hS Q
    (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := R)
      (S := S Q)).isOpen_range.preimage (PrimeSpectrum.continuous_comap _)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen fun Q _ =>
    Set.mem_iUnion.2 ⟨Q, hQ Q⟩
  have (Q : t) : Algebra.Etale R (S Q) := hS Q
  let T := ∀ Q : t, S Q
  let _ : Algebra R A := ρ.hom.toRingHom.toAlgebra
  have : IsScalarTower k R A := .of_algebraMap_eq fun x => (ρ.hom.commutes x).symm
  have hF : Module.FaithfullyFlat A (A ⊗[R] T) := .of_comap_surjective fun Q =>
    Checks.SmoothEtale.mem_range_comap_tensorProduct (by
      obtain ⟨Q', hQ', y, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ Q))
      refine ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun Q : t => S Q) ⟨Q', hQ'⟩) y, ?_⟩
      rw [← PrimeSpectrum.comap_comp_apply]
      exact hy)
  refine ⟨.of k T, .of k (A ⊗[R] T), CommAlgCat.ofHom (IsScalarTower.toAlgHom k R T),
    AlgHom.pi fun Q : t => s Q, CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (A ⊗[R] T)),
    CommAlgCat.ofHom ((includeRight : T →ₐ[R] A ⊗[R] T).restrictScalars k),
    RingHom.etale_algebraMap.2 inferInstance,
    AlgHom.ext fun x => funext fun Q : t => DFunLike.congr_fun (hs Q) x,
    RingHom.etale_algebraMap.2 inferInstance, RingHom.faithfullyFlat_algebraMap_iff.2 hF,
    CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)⟩
  exact ((includeRight : T →ₐ[R] A ⊗[R] T).commutes x).trans
    (IsScalarTower.algebraMap_apply R A (A ⊗[R] T) x)

end MainEquivalence

end
