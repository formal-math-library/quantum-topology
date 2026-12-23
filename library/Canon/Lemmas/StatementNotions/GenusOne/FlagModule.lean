/-
Modules with connections over a family of flags.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ChartFields
import Canon.Lemmas.StatementNotions.GenusOne.FlagBundle
import Canon.Lemmas.StatementNotions.GenusOne.SliceBasis

/-!
# Modules with connections over a family of flags

Lemmas only.  Let `E` be the functions on the pairs of an element of a reductive group near a
semisimple element `s` and its eigenvalues.  A finite module over `E` on which the torus and the
root vectors act by the Leibniz rule gives a vector bundle over the family of flags, if it is free
up to torsion on a slice at the highest line.  The rank is the same.

## Main results

* `StatementNotions.GenusOne.projective_span_range_of_slice`
-/

open HopfAlgebra IsLocalRing Module TensorProduct
open Multiplicative (ofAdd)

universe u

namespace StatementNotions.GenusOne

variable {k H L R E : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum k H ι X Y} {b : D.P.Base} (hb : ∀ i ∈ D.lpos, b.IsPos i) {r : Y}
  (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) (hD : Function.Surjective D.torus) {d : ℕ}
  {c : Fin d → Fin d → H} (hc : FDComod.IsComatrix (k := k) c) {χ : Fin d → X}
  (hχ : ∀ i j, D.torus (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0)
  {i₀ : Fin d} (hi₀ : ∀ i ≠ i₀, D.P.toLinearMap (χ i) r < D.P.toLinearMap (χ i₀) r)
  [CommRing R] [Algebra k R] [Algebra H R] [IsScalarTower k H R] [Algebra.FormallyEtale H R]
  [Field L] [Algebra k L] [Algebra H L] [Algebra R L] [IsScalarTower k H L] [IsScalarTower k R L]
  [IsScalarTower H R L] [Algebra.FormallyEtale H L] [CommRing E] [Algebra k E] [Algebra E L]
  [IsFractionRing E L] {M W : Type*} [AddCommGroup M] [Module E M] [Module.Finite E M]
  [AddCommGroup W] [Module E W] [Module L W] [IsScalarTower E L W] {π : M →ₗ[E] W}
  (hπ : IsBaseChange L π) {x : Fin d → L} {u : L}

include hb hr hD hc hχ hi₀ hπ

/-- **Modules with connections over the family of flags** give vector bundles near the fibre over
the point `s` of the torus, if they are free up to torsion on a slice at the highest line.  The rank
is the same. -/
theorem projective_span_range_of_slice [Finite ι] [D.P.IsReduced] [IsAlgClosed k]
    (s : Multiplicative X →* k)
    (hs : ∀ w ∈ Subgroup.closure (Set.range D.P.reflection),
      (∀ x, s (ofAdd (w x)) = s (ofAdd x)) →
        w ∈ Subgroup.closure (D.P.reflection '' {i | s (ofAdd (D.P.root i)) = 1}))
    [IsLocalRing R] (p : R →ₐ[k] k) (hp : ∀ f, p (algebraMap H R f) = (D.tor s).toAlgHom f)
    {K : Type*} [CommRing K] [IsLocalRing K] [Algebra k K] [Algebra K L] [IsScalarTower k K L]
    {t : Multiplicative X →* K} (ht : ∀ z, t z - algebraMap k K (s z) ∈ maximalIdeal K)
    (ht' : Function.Injective ((algebraMap K L : K →* L).comp t)) {a : ι → L}
    (ha : (D.flagPt ((algebraMap K L : K →* L).comp t) a).toAlgHom = IsScalarTower.toAlgHom k H L)
    (hx : ∀ j, x j = u * (D.lowerPt a).toAlgHom (c j i₀)) (hx0 : ∀ j, x j ≠ 0)
    (hK : ∀ i (f : K), algebraMap K L f ∈ chartRing R x i) [IsRegularRing (chartRing R x i₀)]
    [Algebra R E] [Module.Finite R E] [IsScalarTower R E L] [Algebra E (chartRing R x i₀)]
    [IsScalarTower E (chartRing R x i₀) L] [Module R W] [IsScalarTower R L W]
    {S : Set (End E M)} (hM : ∀ v ∈ insert (torusLie D.torus ((Int.castAddHom k).comp
        ((D.P.toLinearMap.flip r).toAddMonoidHom))) (Set.range D.rootDerivation),
      ∃ η : Derivation k E E, (∀ f, v.conjugationField.etaleExtension L (algebraMap E L f) =
        algebraMap E L (η f)) ∧ ∃ F : M →+ M, (∀ (f : E) m, F (f • m) = η f • m + f • F m) ∧
          ∀ T ∈ S, ∀ m, F (T m) = T (F m))
    {J : Type*} [Fintype J]
    (hS : ∀ φ : chartRing R x i₀ →ₐ[k] k, (∀ f, φ (algebraMap R _ f) = p f) →
      (∀ j (h : x j / x i₀ ∈ chartRing R x i₀), φ ⟨_, h⟩ = if j = i₀ then 1 else 0) →
      ∀ [(RingHom.ker φ).IsPrime] (O : Type u) [CommRing O] [IsRegularLocalRing O] [Algebra k O]
        [Algebra (chartRing R x i₀) O] [IsScalarTower k (chartRing R x i₀) O]
        [IsLocalization.AtPrime O (RingHom.ker φ)] [Algebra O L]
        [IsScalarTower (chartRing R x i₀) O L] [Algebra E O]
        [IsScalarTower E (chartRing R x i₀) O] (ξ : ι → Derivation k O O),
      (∀ i f, algebraMap O L (ξ i f) =
        (D.rootDerivation i).conjugationField.etaleExtension L (algebraMap O L f)) →
      ∃ (n : ℕ) (y : Fin n → O) (i : Fin n → ι) (e : J → O ⊗[E] M),
        (∀ j, y j ∈ maximalIdeal O) ∧ IsUnit (Matrix.of fun l j => ξ (i l) (y j)).det ∧
        (∀ m, ∃ s ∉ Ideal.span (Set.range y), ∃ a : J → O,
          s • (m - ∑ i, a i • e i) ∈ Ideal.span (Set.range y) • (⊤ : Submodule O (O ⊗[E] M))) ∧
        (∀ s ∉ Ideal.span (Set.range y), ∀ a : J → O,
          s • ∑ i, a i • e i ∈ Ideal.span (Set.range y) • (⊤ : Submodule O (O ⊗[E] M)) →
            ∀ i, a i ∈ Ideal.span (Set.range y)) ∧
        ∀ T ∈ S, ∀ m, ∃ s ∉ Ideal.span (Set.range y),
          s • T.baseChange O m ∈ Ideal.span (Set.range y) • (⊤ : Submodule O (O ⊗[E] M))) :
    finrank L W = Fintype.card J ∧ (∀ T ∈ S, ∀ m, π (T m) = 0) ∧
      ∀ i, Projective (chartRing R x i) (Submodule.span (chartRing R x i) (Set.range π)) := by
  have : IsScalarTower R E W := .of_algebraMap_smul fun f w => by
    rw [← algebraMap_smul L (algebraMap R E f), ← IsScalarTower.algebraMap_apply, algebraMap_smul]
  have : FiniteDimensional L W := Module.Finite.equiv hπ.equiv
  have key (φ : chartRing R x i₀ →ₐ[k] k) (hφ : ∀ f, φ (algebraMap R _ f) = p f)
      (hφx : ∀ j (h : x j / x i₀ ∈ chartRing R x i₀), φ ⟨_, h⟩ = if j = i₀ then 1 else 0) :
      finrank L W = Fintype.card J ∧ (∀ T ∈ S, ∀ m, π (T m) = 0) ∧
        ∃ e : Fin (finrank L W) → M, (finBasis L W).det (fun i => π (e i)) ≠ 0 ∧ ∀ m, ∃ f,
          f ∉ RingHom.ker φ ∧
            f • π m ∈ Submodule.span (chartRing R x i₀) (Set.range fun i => π (e i)) := by
    have hP : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime _
    obtain ⟨O, _, _, _, _⟩ : ∃ (O : Type u) (_ : CommRing O) (_ : Algebra (chartRing R x i₀) O),
        IsRegularLocalRing O ∧ IsLocalization.AtPrime O (RingHom.ker φ) :=
      ⟨Localization.AtPrime (RingHom.ker φ), _, _,
        IsRegularRing.isRegularLocalRing_localization _, inferInstance⟩
    let _ : Algebra k O := ((algebraMap (chartRing R x i₀) O).comp
      (algebraMap k (chartRing R x i₀))).toAlgebra
    have : IsScalarTower k (chartRing R x i₀) O := .of_algebraMap_eq fun _ => rfl
    let _ : Algebra E O := ((algebraMap (chartRing R x i₀) O).comp
      (algebraMap E (chartRing R x i₀))).toAlgebra
    have : IsScalarTower E (chartRing R x i₀) O := .of_algebraMap_eq fun _ => rfl
    have hu (f : (RingHom.ker φ).primeCompl) : IsUnit (algebraMap (chartRing R x i₀) L f) :=
      isUnit_iff_ne_zero.2 fun h => f.2 ((show f.1 = 0 from Subtype.ext h) ▸ zero_mem _)
    let _ : Algebra O L := (IsLocalization.lift hu).toAlgebra
    have : IsScalarTower (chartRing R x i₀) O L :=
      .of_algebraMap_eq fun f => (IsLocalization.lift_eq hu f).symm
    have : IsScalarTower k O L := .of_algebraMap_eq fun f => by
      rw [IsScalarTower.algebraMap_apply k (chartRing R x i₀) O, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
    have : IsScalarTower E O L := .of_algebraMap_eq fun f => by
      rw [IsScalarTower.algebraMap_apply E (chartRing R x i₀) O, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
    let _ : Algebra ℚ O := ((algebraMap k O).comp (algebraMap ℚ k)).toAlgebra
    let _ : Module O W := Module.compHom W (algebraMap O L)
    have : IsScalarTower O L W := .of_algebraMap_smul fun _ _ => rfl
    have := faithfulSMul_atPrime (RingHom.ker φ) O
    have hinj := FaithfulSMul.algebraMap_injective O L
    have : IsFractionRing O L := .of_field O L fun z => by
      obtain ⟨f, g, -, rfl⟩ := IsFractionRing.div_surjective E z
      exact ⟨algebraMap E O f, algebraMap E O g, by
        rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]⟩
    have : IsScalarTower (chartRing R x i₀) O W := .of_algebraMap_smul fun f w => by
      change algebraMap O L (algebraMap _ O f) • w = _
      rw [← IsScalarTower.algebraMap_apply]
      rfl
    have : Algebra.FormallyEtale R L := .of_restrictScalars (R := H)
    have hξ (j : ι) : ∃ ξ : Derivation k O O, ∀ f, algebraMap O L (ξ f) =
        (D.rootDerivation j).conjugationField.etaleExtension L (algebraMap O L f) := by
      obtain ⟨θ, hθ⟩ := exists_etaleExtension_coordinates hb hr hD hc hχ hi₀ ht' ha hx
        (D.rootDerivation j)
      exact exists_derivation_atPrime
        (A := Matrix.of fun i l => PointDerivation.toForm k H (D.rootDerivation j) (c i l))
        (fun f : R => ⟨_, Derivation.etaleExtension_apply_algebraMap _ f⟩) hθ (hx0 i₀)
        (RingHom.ker φ)
    choose ξ hξ using hξ
    obtain ⟨n, y, l, e, hy, hA, he, he', hT⟩ := hS φ hφ hφx O ξ hξ
    choose η hη F hF hFT using fun j => hM _ (.inr ⟨l j, rfl⟩)
    refine exists_basis_of_slice (RingHom.ker φ) hπ hy (fun j => (ξ (l j)).restrictScalars ℤ) hA
      (fun j => (η j).restrictScalars ℤ) (fun j f => hinj ?_) F hF e he he'
      (fun T hT j => hFT j T hT) hT (finBasis L W)
    refine (hξ (l j) _).trans ?_
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact hη j f
  obtain ⟨φ, hφ, hφx⟩ := exists_algHom_chartRing hb hr hD hc hχ hi₀ s p hp ht ha hx hs ht' hx0 hK
  refine ⟨(key φ hφ hφx).1, (key φ hφ hφx).2.1, fun i => projective_span_of_connection
    (N := (LinearMap.range π).restrictScalars R) hb hr hD hc hχ hi₀ s p hp ht ha hx hs ht' hx0 hK
    (finBasis L W) (Module.Finite.iff_fg.1 inferInstance).restrictScalars (fun v hv => ?_)
    (fun φ hφ hφx => ?_) i⟩
  · obtain ⟨η, hη, F, hF, -⟩ := hM v hv
    obtain ⟨F', h1, h2, -⟩ := exists_connection_baseChange hπ hη F hF
    refine ⟨F', h1, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact ⟨F m, (h2 m).symm⟩
  · obtain ⟨-, -, e, h1, h2⟩ := key φ hφ hφx
    refine ⟨fun j => π (e j), fun j => ⟨_, rfl⟩, h1, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact h2 m

end StatementNotions.GenusOne
