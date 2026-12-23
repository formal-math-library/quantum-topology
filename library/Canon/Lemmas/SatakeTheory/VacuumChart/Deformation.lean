import Canon.Lemmas.AffineGroup.Torsor.HomInjective
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.InducedTorsors
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightFunctions

/-!
# Families over the line of maps to torsors of a torus

A torus acts on the maps from a torsor of a group to torsors of the torus, on both sides. If a
map does not lower the degrees for a cocharacter, then the maps moved by the cocharacter extend
over the origin of the line.

## Main definitions

* `SatakeTheory.CoarseFunctor.IsBounded`: maps that do not lower degrees.
* `SatakeTheory.CoarseFunctor.IsMoved`: maps moved by a cocharacter.

## Main results

* `SatakeTheory.CoarseFunctor.exists_scaled_homAlong`: **scaling the functions of weights**.
* `SatakeTheory.CoarseFunctor.IsBounded.exists_deformation`: **the family of a bounded map**.
-/

noncomputable section

open TensorProduct RightComodule Coalgebra WithConv
open HopfAlgebra (AffineTorsor)
open LanglandsSpectral (HomAlong exists_induced)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H Λ B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'}
  {π : H →ₐc[k] AddMonoidAlgebra k Λ} {T : AffineTorsor k H B}
  {U V : AffineTorsor k (AddMonoidAlgebra k Λ) B} {V' : AffineTorsor k (AddMonoidAlgebra k Λ) B'}
  (r : HomAlong π (AlgHom.id k B) T U)

/-- The parts of weights are linear over the base. -/
theorem weightPart_smul (χ : Λ) (b : B) (v : V) :
    weightPart V.coaction χ (b • v) = b • weightPart V.coaction χ v := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact ((V.isAlgebraCoaction.isEquivariant_mulLeft
    (V.isTorsor.isInvariantOver b)).reynolds_apply _ v).symm

/-- Functions with the same parts of all weights agree. -/
theorem ext_weightPart {u v : V}
    (h : ∀ χ, weightPart V.coaction χ u = weightPart V.coaction χ v) : u = v := by
  classical
  obtain ⟨s, hs⟩ := exists_sum_weightPart V.coaction u
  obtain ⟨t, ht⟩ := exists_sum_weightPart V.coaction v
  rw [← hs (s ∪ t) Finset.subset_union_left, ← ht (s ∪ t) Finset.subset_union_right]
  exact Finset.sum_congr rfl fun χ _ ↦ h χ

/-- A torus acts on the maps from an induced torsor to its torsors. -/
theorem exists_scaled_homAlong [Algebra.FiniteType k H] {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) (f : HomAlong π ψ T V') (ε : Multiplicative Λ →* B') :
    ∃ f' : HomAlong π ψ T V', ∀ χ, ∀ x ∈ weightFunctions r χ,
      f'.toAlgHom x = ε (.ofAdd χ) • f.toAlgHom x := by
  obtain ⟨N, c, σ, hc, hσ, -, htop⟩ := HopfAlgebra.exists_isSelfPairing_det_eq_one k H
  obtain ⟨W, ⟨s⟩⟩ := exists_induced π hσ hc hμ htop V'
  obtain ⟨g, hg, -⟩ := s.existsUnique_lift hμ f
  obtain ⟨g', hg'⟩ := exists_scaled_hom r hσ hc hμ htop g ε
  refine ⟨s.compHom g' fun _ ↦ rfl, fun χ x hx ↦ (congrArg s.toAlgHom (hg' χ x hx)).trans ?_⟩
  rw [map_mul, s.map_algebraMap, ← hg, Algebra.smul_def]
  rfl

/-- A map along a map of groups restricts to the source of an injective map of torsors that contains
its image. -/
theorem exists_restrict {B'' : Type u} [CommRing B''] [Algebra k B''] {χ : B →ₐ[k] B''}
    {φ : B' →ₐ[k] B''} {V'' : AffineTorsor k (AddMonoidAlgebra k Λ) B''}
    (j : AffineTorsor.Hom φ V' V'') (hφ : Function.Injective φ) (hχ : ∀ b, χ b = φ (ψ b))
    (f : HomAlong π χ T V'') (hf : ∀ x, f.toAlgHom x ∈ j.toAlgHom.range) :
    ∃ g : HomAlong π ψ T V', ∀ x, j.toAlgHom (g.toAlgHom x) = f.toAlgHom x := by
  have hj := j.injective hφ
  let g : T →ₐ[k] V' := (AlgEquiv.ofInjective j.toAlgHom hj).symm.toAlgHom.comp
    (f.toAlgHom.codRestrict _ hf)
  have hg (x) : j.toAlgHom (g x) = f.toAlgHom x := congrArg Subtype.val
    ((AlgEquiv.ofInjective j.toAlgHom hj).apply_symm_apply (f.toAlgHom.codRestrict _ hf x))
  refine ⟨⟨g, fun x ↦ ?_, fun b ↦ hj ?_⟩, hg⟩
  · refine Module.Flat.rTensor_preserves_injective_linearMap (M := AddMonoidAlgebra k Λ)
      j.toAlgHom.toLinearMap hj ?_
    rw [j.isEquivariant.apply, AlgHom.toLinearMap_apply, hg, f.coact_apply]
    induction T.coaction.coact x with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x a => simp [hg]
  · rw [hg, f.map_algebraMap, j.map_algebraMap, hχ]

/-- A map to a torsor of a torus is bounded by a cocharacter if it does not lower the degrees. -/
def IsBounded (l : Λ →+ ℤ) (f : HomAlong π (AlgHom.id k B) T V) : Prop :=
  ∀ χ, ∀ x ∈ weightFunctions r χ, ∀ ω, l ω < l χ → weightPart V.coaction ω (f.toAlgHom x) = 0

/-- The map `g` is the map `f` moved by the cocharacter `l` at the time `t`: a part of weight `ω` of
the value at a function of weight `χ` is scaled by `t ^ (l ω - l χ)`. -/
def IsMoved (f : HomAlong π (AlgHom.id k B) T V) (l : Λ →+ ℤ) (t : B') (j : V →ₐ[k] V')
    (g : T →ₐ[k] V') : Prop :=
  ∀ χ, ∀ x ∈ weightFunctions r χ, ∀ ω, weightPart V'.coaction ω (g x) =
    t ^ (l ω - l χ).toNat • j (weightPart V.coaction ω (f.toAlgHom x))

variable {r} in
/-- The map after the motion is determined. -/
theorem IsMoved.unique {f : HomAlong π (AlgHom.id k B) T V} {l : Λ →+ ℤ} {t : B'} {j : V →ₐ[k] V'}
    {g g' : T →ₐ[k] V'} (h : IsMoved r f l t j g) (h' : IsMoved r f l t j g') : g = g' :=
  algHom_ext_of_weightFunctions r fun χ x hx ↦
    ext_weightPart fun ω ↦ (h χ x hx ω).trans (h' χ x hx ω).symm

/-- The maps moved by a cocharacter. -/
theorem exists_laurent [Algebra.FiniteType k H] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (l : Λ →+ ℤ) (f : HomAlong π ψ T V') (t : B'ˣ) :
    ∃ g : HomAlong π ψ T V', ∀ χ, ∀ x ∈ weightFunctions r χ, ∀ ω,
      weightPart V'.coaction ω (g.toAlgHom x) =
        (t ^ (l ω - l χ) : B'ˣ) • weightPart V'.coaction ω (f.toAlgHom x) := by
  let ε (s : B'ˣ) : Multiplicative Λ →* B' :=
    (Units.coeHom B').comp ((zpowersHom B'ˣ s).comp l.toMultiplicative)
  obtain ⟨f', hf'⟩ := exists_scaled_homAlong r hμ f (ε t⁻¹)
  obtain ⟨u, hu⟩ := exists_scaled_torusHom (AffineTorsor.Hom.id V') (ε t)
  refine ⟨f'.homComp u fun _ ↦ rfl, fun χ x hx ω ↦ ?_⟩
  refine (u.isEquivariant.reynolds_apply _ (f'.toAlgHom x)).symm.trans ?_
  refine (hu ω _ (coact_weightPart V'.coaction ω (f'.toAlgHom x))).trans ?_
  rw [hf' χ x hx, weightPart_smul, ← Algebra.smul_def, AffineTorsor.Hom.id_toAlgHom,
    AlgHom.id_apply, smul_smul, Units.smul_def]
  congr 1
  simp only [ε, sub_eq_add_neg, zpow_add, zpow_neg]
  simp

variable {r} in
/-- **A bounded map extends to a family over the line.** -/
theorem IsBounded.exists_deformation [Algebra.FiniteType k H] {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) {l : Λ →+ ℤ} {f : HomAlong π (AlgHom.id k B) T V}
    (hf : IsBounded r l f) (j : AffineTorsor.Hom ψ V V') (t : B') :
    ∃ g : HomAlong π ψ T V', IsMoved r f l t j.toAlgHom g.toAlgHom := by
  let c : B →ₐ[k] Polynomial B := IsScalarTower.toAlgHom k B (Polynomial B)
  let φ : Polynomial B →ₐ[k] LaurentPolynomial B := Polynomial.toLaurentAlg.restrictScalars k
  have hφ : Function.Injective φ := Polynomial.toLaurent_injective
  let W := V.baseChange c
  let i : AffineTorsor.Hom c V W := V.baseChangeHom c
  let i' : AffineTorsor.Hom φ W (W.baseChange φ) := W.baseChangeHom φ
  let s : (LaurentPolynomial B)ˣ := (LaurentPolynomial.isUnit_T 1).unit
  obtain ⟨g, hg⟩ := exists_laurent r hμ l (f.homComp (i'.comp i (χ := φ.comp c) fun _ ↦ rfl)
    (χ := φ.comp c) fun _ ↦ rfl) s
  have key (χ x) (hx : x ∈ weightFunctions r χ) (ω) :
      weightPart (W.baseChange φ).coaction ω (g.toAlgHom x) = i'.toAlgHom
        ((Polynomial.X : Polynomial B) ^ (l ω - l χ).toNat •
          i.toAlgHom (weightPart V.coaction ω (f.toAlgHom x))) := by
    have h : weightPart (W.baseChange φ).coaction ω (i'.toAlgHom (i.toAlgHom (f.toAlgHom x))) =
        i'.toAlgHom (i.toAlgHom (weightPart V.coaction ω (f.toAlgHom x))) :=
      ((i'.comp i (χ := φ.comp c) fun _ ↦ rfl).isEquivariant.reynolds_apply _ _).symm
    refine (hg χ x hx ω).trans ((congrArg _ h).trans ?_)
    rcases lt_or_ge (l ω) (l χ) with hω | hω
    · rw [hf χ x hx ω hω]
      simp
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hω)
      rw [hn, Int.toNat_natCast, zpow_natCast, Algebra.smul_def, map_mul, i'.map_algebraMap,
        Units.smul_def, Algebra.smul_def]
      congr 2
      rw [map_pow, Units.val_pow_eq_pow_val]
      exact congrArg (· ^ n) (Polynomial.toLaurent_X (R := B)).symm
  have hr (x : T) : g.toAlgHom x ∈ i'.toAlgHom.range := by
    have hx : x ∈ ⨆ χ, weightFunctions r χ := by rw [iSup_weightFunctions]; trivial
    induction hx using Submodule.iSup_induction' with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mem χ x hx =>
      obtain ⟨s, hs⟩ := exists_sum_weightPart (W.baseChange φ).coaction (g.toAlgHom x)
      rw [← hs s subset_rfl]
      exact sum_mem fun ω _ ↦ ⟨_, (key χ x hx ω).symm⟩
  obtain ⟨g', hg'⟩ := exists_restrict (ψ := c) i' hφ (fun _ ↦ rfl) g hr
  let e : Polynomial B →ₐ[k] B' := Polynomial.eval₂AlgHom ψ t fun _ ↦ Commute.all _ _
  obtain ⟨u, hu, -⟩ := i.existsUnique_extend (χ := e) (χ' := ψ)
    (fun b ↦ (Polynomial.eval₂_C (ψ : B →+* B') t).symm) j
  refine ⟨g'.homComp u fun b ↦ (Polynomial.eval₂_C (ψ : B →+* B') t).symm, fun χ x hx ω ↦ ?_⟩
  have h : weightPart W.coaction ω (g'.toAlgHom x) = (Polynomial.X : Polynomial B) ^
      (l ω - l χ).toNat • i.toAlgHom (weightPart V.coaction ω (f.toAlgHom x)) := by
    refine i'.injective hφ ((i'.isEquivariant.reynolds_apply _ _).trans ?_)
    exact (congrArg (weightPart (W.baseChange φ).coaction ω) (hg' x)).trans (key χ x hx ω)
  refine (u.isEquivariant.reynolds_apply _ (g'.toAlgHom x)).symm.trans
    ((congrArg u.toAlgHom h).trans ?_)
  rw [Algebra.smul_def, map_mul, u.map_algebraMap, ← hu, Algebra.smul_def]
  refine congrArg (algebraMap B' V' · * _) ((map_pow e _ _).trans (congrArg (· ^ _) ?_))
  exact Polynomial.eval₂_X (ψ : B →+* B') t

end SatakeTheory.CoarseFunctor
