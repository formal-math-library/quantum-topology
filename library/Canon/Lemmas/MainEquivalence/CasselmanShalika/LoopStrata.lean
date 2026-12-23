import Canon.Lemmas.MainEquivalence.CasselmanShalika.ImmersedFamilies
import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitFamilies
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SelfDual
import Canon.Lemmas.SatakeTheory.PointWindow.LevelExhaustion

/-!
# Loops over domains are translations on an open part

A family of loops over a domain lies over a non-empty open part in one orbit of the group of arcs on
the affine Grassmannian.

## Main results

* `SatakeTheory.MainEquivalence.exists_value_away`: values of immersed families.
* `SatakeTheory.MainEquivalence.exists_eq_arc_tpow_arc`: translations up to arcs.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement SatakeTheory.OneLabel
open LaurentSeries (mapCoeffAlgHom)
open Multiplicative (ofAdd)

/-- A locally closed set of primes of a domain that contains the generic point contains an open
part. -/
theorem PrimeSpectrum.exists_basicOpen_subset_of_isLocallyClosed {R : Type*} [CommRing R]
    [IsDomain R] {W : Set (PrimeSpectrum R)} (hW : IsLocallyClosed W) (h : ⊥ ∈ W) :
    ∃ s : R, s ≠ 0 ∧ (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum R)) ⊆ W := by
  obtain ⟨U, Z, hU, hZ, rfl⟩ := hW
  have hZ' : Z = Set.univ := Set.eq_univ_of_forall fun p =>
    hZ.closure_subset_iff.2 (Set.singleton_subset_iff.2 h.2)
      (specializes_iff_mem_closure.1 ((PrimeSpectrum.le_iff_specializes ⊥ p).1 bot_le))
  obtain ⟨_, ⟨s, rfl⟩, hs, hsU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h.1 hU
  exact ⟨s, fun h0 => hs (by simp [h0]), fun p hp => ⟨hsU hp, hZ' ▸ trivial⟩⟩

/-- Products of root points without polar part are arcs. -/
theorem HopfAlgebra.CellDatum.monomialLoop_mem_range {k : Type u} [Field k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : CellDatum k H ι X Y) {R : Type u} [CommRing R] [Algebra k R] {d : ℕ} {r : Fin d → ι × ℤ}
    (hr : ∀ a, 0 ≤ (r a).2) (c : Fin d → R) :
    D.monomialLoop r c ∈ (ArcGroup.toLoopGroup k H R).range := by
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
  refine ⟨D.x (r i).1 (PowerSeries.monomial (r i).2.toNat (c i)), (D.map_x _ _ _).trans
    (congrArg _ (HahnSeries.ext (funext fun m => (PowerSeries.coeff_coe _ m).trans ?_)))⟩
  have := hr i
  rw [HahnSeries.coeff_single, PowerSeries.coeff_monomial]
  split_ifs <;> first | rfl | omega

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

include hH in
/-- **Over an open part of a domain a loop is a value** of one of finitely many immersed families
that have all rational points of a level. -/
theorem exists_value_away (P : BorelTorus k H X) {ρ : MatrixRealisation k H} {N : ℕ} {Λ : Type*}
    [Finite Λ] {v : LoopGroup k H k} {A : Λ → CommAlgCat.{u} k} {U : ∀ a, LoopGroup k H (A a)}
    (hU : ∀ a, OneLabel.HasLevel ρ N (constantLoop k H (A a) v * U a))
    [∀ a, IsImmersion (windowPoint (hU a))]
    (h : ∀ g : LoopGroup k H k, ρ.IsBounded N (v * g) → ∃ a, ∃ f : A a →ₐ[k] k,
      (pointsMap k H (mapCoeffAlgHom f) (U a))⁻¹ * g ∈ (ArcGroup.toLoopGroup k H k).range)
    {R : CommAlgCat.{u} k} [IsDomain R] {g : LoopGroup k H R}
    (hg : OneLabel.HasLevel ρ N (constantLoop k H R v * g)) :
    ∃ s : R, s ≠ 0 ∧ ∃ a, ∀ (S : CommAlgCat.{u} k) [_root_.IsReduced S] (φ : R →ₐ[k] S),
      IsUnit (φ s) → ∃ f : A a →ₐ[k] S, (pointsMap k H (mapCoeffAlgHom f) (U a))⁻¹ *
        pointsMap k H (mapCoeffAlgHom φ) g ∈ (ArcGroup.toLoopGroup k H S).range := by
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (range_windowPoint_subset_iUnion hH P hU h hg
    ⟨(⊥ : PrimeSpectrum R), rfl⟩)
  obtain ⟨s, hs, hsa⟩ := PrimeSpectrum.exists_basicOpen_subset_of_isLocallyClosed
    ((windowPoint (hU a)).isLocallyClosed_range.preimage (windowPoint hg).continuous) ha
  refine ⟨s, hs, a, fun S _ φ hφ => ?_⟩
  have e : pointsMap k H (mapCoeffAlgHom φ) (constantLoop k H R v * g) =
      constantLoop k H S v * pointsMap k H (mapCoeffAlgHom φ) g := by
    rw [map_mul]
    exact congrArg (· * _) (map_constantLoop k H (CommAlgCat.ofHom φ) v)
  have hφg := e ▸ hg.map φ
  refine exists_value_of_range_subset (hU a) hφg ?_
  have e' {x y : LoopGroup k H S} (h : x = y) (hx : OneLabel.HasLevel ρ N x)
      (hy : OneLabel.HasLevel ρ N y) :
      Set.range (windowPoint hx) = Set.range (windowPoint hy) := by subst h; rfl
  rw [← e' e (hg.map φ), ← map_windowPoint hg φ]
  rintro _ ⟨p, rfl⟩
  exact hsa (a := Spec.map (CommRingCat.ofHom φ.toRingHom) p)
    fun h => p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h hφ)

variable {P : BorelTorus k H X} {ι : Type u} [Finite ι] (D : CellDatum k H ι X (X →+ ℤ))
  [D.P.IsReduced] (F : RootDecomposition P.torus D.P) (hroot : D.root = F.rootCurve)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) (b : D.P.Base)
  (hpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

include hH hroot hev htor hpos in
/-- **A loop over a domain is a translation up to arcs** over a non-empty open part. -/
theorem exists_eq_arc_tpow_arc {R : CommAlgCat.{u} k} [IsDomain R] (g : LoopGroup k H R) :
    ∃ s : R, s ≠ 0 ∧ ∃ μ : X →+ ℤ, b.IsDominantCoweight μ ∧ ∀ (S : CommAlgCat.{u} k)
      [_root_.IsReduced S] (φ : R →ₐ[k] S), IsUnit (φ s) → ∃ a c : ArcGroup k H S,
        pointsMap k H (mapCoeffAlgHom φ) g = ArcGroup.toLoopGroup k H S a *
          constantLoop k H S (D.tpow (ofAdd μ)) * ArcGroup.toLoopGroup k H S c := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ρ, -⟩ := exists_isSelfDual (k := k) (H := H)
  obtain ⟨v, d, U, hU, hν⟩ := exists_orbitFamilies hH D F hroot hev htor b hpos ρ (m := 0)
    one_pos (w := 0) fun i => by simp
  obtain ⟨N, hN⟩ := exists_hasLevel ρ (constantLoop k H R v * g)
  obtain ⟨t, ht, ht'⟩ := hU N
  choose hl himm using ht
  have (l : t) := himm l l.2
  obtain ⟨s, hs, l, hl'⟩ := exists_value_away hH P (Λ := t) (A := fun l => .of k _)
    (fun l => hl l l.2) (fun g hg => by
      obtain ⟨l, h, f, hf⟩ := ht' g hg
      exact ⟨⟨l, h⟩, f, hf⟩) (hN N le_rfl)
  obtain ⟨ν, ⟨n, r, c, hr, a, ha⟩, -⟩ := hν l
  obtain ⟨μ, hμ, e, e', he⟩ := D.exists_cartan b (D.tpow (ofAdd ν))
  refine ⟨s, hs, μ, hμ, fun S _ φ hφ => ?_⟩
  obtain ⟨f, a', ha'⟩ := hl' S φ hφ
  let T := ArcGroup.toLoopGroup k H S
  have hc (x : ArcGroup k H k) : constantLoop k H S (ArcGroup.toLoopGroup k H k x) ∈ T.range :=
    map_mem_range_toLoopGroup ⟨x, rfl⟩ (Algebra.ofId k S)
  obtain ⟨a₁, ha₁⟩ := map_mem_range_toLoopGroup ⟨a, rfl⟩ f
  obtain ⟨e₁, he₁⟩ := hc e
  obtain ⟨e₂, he₂⟩ := hc e'
  obtain ⟨m, hm⟩ := D.monomialLoop_mem_range (r := r) (fun i => by simpa using (hr i).nonneg)
    (f ∘ c)
  have h₁ := congrArg (pointsMap k H (mapCoeffAlgHom f)) ha
  rw [map_mul, map_inv, CellDatum.map_cellLoop, ← ha₁, eq_inv_mul_iff_mul_eq,
    CellDatum.cellLoop, ← hm] at h₁
  have h₂ : constantLoop k H S (D.tpow (ofAdd ν)) =
      T e₁ * constantLoop k H S (D.tpow (ofAdd μ)) * T e₂ := by
    rw [he₁, he₂, he]
    let C := pointsMap k H (mapCoeffAlgHom (Algebra.ofId k S))
    exact (map_mul C _ _).trans (congrArg (· * _) (map_mul C _ _))
  refine ⟨m * e₁, e₂ * a₁ * a', ?_⟩
  rw [← mul_inv_cancel_left (pointsMap k H (mapCoeffAlgHom f) (U l))
    (pointsMap k H (mapCoeffAlgHom φ) g), ← ha', ← h₁]
  refine (congrArg (fun x => T m * x * T a₁ * T a') h₂).trans ?_
  simp only [map_mul, mul_assoc, T]

end SatakeTheory.MainEquivalence
