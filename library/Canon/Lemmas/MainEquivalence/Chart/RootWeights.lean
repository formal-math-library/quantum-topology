import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.MainEquivalence.Chart.RootDerivations
import Canon.Lemmas.MainEquivalence.Chart.TwistedGrading

/-!
# Weights and extensions of root derivations

The derivations over the base of a torsor with a trivialisation have coordinates: an additive map on
the characters of the torus and one coordinate for each root. Their weights under a cocharacter are
those of the roots. On a curve with two charts, and trivialisations over the charts that differ by a
point of the torus, a derivation over the overlap is a difference of derivations over the charts if
its coordinates are trivial cocycles of the lines of the roots.

## Main results

* `HopfAlgebra.CellDatum.root_mem_positiveRoots_or`: the roots are positive or negative.
* `SatakeTheory.CoarseFunctor.cellDerivation_mem_weightDerivations_iff`: weights.
* `SatakeTheory.CoarseFunctor.cellDerivation_mem_sup_extensions_iff`: differences of derivations over
  the charts.
-/

noncomputable section

universe u

open HopfAlgebra TensorProduct ClassicalLanglands.BunG
open HopfAlgebra.AffineTorsor (translateLeft unit)
open ClassicalLanglands.Picard (TwoChartCurve)
open Multiplicative (ofAdd)

namespace HopfAlgebra.CellDatum

/-- The roots of a cell datum for the torus of a Borel subgroup are positive or negative. -/
theorem root_mem_positiveRoots_or {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ) (hG : IsReductive k H)
    {ι Y : Type u} [Fintype ι] [AddCommGroup Y] (D : CellDatum k H ι Λ Y) (hD : D.torus = P.torus)
    (i : ι) : D.P.root i ∈ P.positiveRoots ∨ -D.P.root i ∈ P.positiveRoots := by
  classical
  have := hG.1
  obtain ⟨ι', _, D', b, F, -, -, -, -, -, -, -, -, -, hpos⟩ := P.exists_cellDatum hG
  have h : D.P.root i ∈ P.roots := by
    refine ⟨D.P.ne_zero i, fun h ↦ ?_⟩
    have h₁ := (Submodule.eq_bot_iff _).1 h (PointDerivation.mk ((D.isRootHom i).rootTangent k).1
      ((D.isRootHom i).rootTangent k).2) (P.mem_weightSpace_iff_forall_lie.2 fun l ↦ hD ▸
        (D.isRootHom i).lie_torusLie (fun f ↦ (D.isRootHom i).coe_rootTangent f) l)
    have h₂ : D.tangent k (0, Pi.single i 1) = 0 := by
      rw [D.tangent_apply, map_zero, zero_add,
        Finset.sum_eq_single i (by simp +contextual) (by simp)]
      simpa using Subtype.ext (congrArg (PointDerivation.toForm k H) h₁)
    simpa using congrFun (congrArg Prod.snd ((D.tangent k).map_eq_zero_iff.1 h₂)) i
  rw [← F.range_root] at h
  obtain ⟨j, hj⟩ := h
  rw [hpos, ← hj]
  exact (RootPairing.Base.IsPos.or_neg b j).imp (fun h ↦ ⟨j, h, rfl⟩) fun h ↦
    ⟨D'.P.reflectionPerm j j, h, by simp⟩

end HopfAlgebra.CellDatum

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι Λ Y : Type u} [Fintype ι]
  [AddCommGroup Λ] [AddCommGroup Y] (D : CellDatum k H ι Λ Y)

/-- **The weights of root derivations**: a cocharacter acts on a coordinate by its pairing with the
root. -/
theorem cellDerivation_mem_weightDerivations_iff {B : Type u} [CommRing B] [Algebra k B]
    {P : AffineTorsor k H B} (σ : AffineTorsor.Hom (Algebra.ofId k B) (unit k H) P) {ν : Λ →+ ℤ}
    {e : Module.End k P} (he : e = (cellDerivation D σ ((Int.castAddHom B).comp ν, 0)).1) (m : ℤ)
    (c : Λ →+ B) (a : ι → B) :
    (cellDerivation D σ (c, a)).1 ∈ weightDerivations P e m ↔
      (m : k) • c = 0 ∧ ∀ i, ((m + ν (D.P.root i) : ℤ) : k) • a i = 0 := by
  have h₁ := cellDerivation_commutator D σ ((Int.castAddHom B).comp ν) c a
  rw [← he] at h₁
  have h₂ : (cellDerivation D σ (c, a)).1 ∈ weightDerivations P e m ↔
      e ∘ₗ (cellDerivation D σ (c, a)).1 - (cellDerivation D σ (c, a)).1 ∘ₗ e =
        (m : k) • (cellDerivation D σ (c, a)).1 :=
    ⟨fun h ↦ LinearMap.ext h.2, fun h ↦ ⟨Subtype.property _, LinearMap.congr_fun h⟩⟩
  rw [h₂, h₁, neg_eq_iff_add_eq_zero]
  have h₃ : (cellDerivation D σ (0, fun i ↦ (Int.castAddHom B).comp ν (D.P.root i) * a i)).1 +
      (m : k) • (cellDerivation D σ (c, a)).1 = (cellDerivation D σ ((m : k) • c,
        fun i ↦ ((m + ν (D.P.root i) : ℤ) : k) • a i)).1 := by
    rw [← Submodule.coe_smul, ← map_smul, ← Submodule.coe_add, ← map_add]
    refine congrArg (fun p ↦ (cellDerivation D σ p).1) (Prod.ext (zero_add _) (funext fun i ↦ ?_))
    show ((ν (D.P.root i) : ℤ) : B) * a i + (m : k) • a i = ((m + ν (D.P.root i) : ℤ) : k) • a i
    rw [Int.cast_add, add_smul, add_comm, Int.cast_smul_eq_zsmul k (ν _), zsmul_eq_mul]
  rw [h₃, Submodule.coe_eq_zero, map_eq_zero_iff _ (cellDerivation D σ).injective, Prod.mk_eq_zero,
    funext_iff]
  rfl

/-- The coordinates of the derivations that extend one along a map of torsors. -/
theorem cellDerivation_mem_extensions_iff {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
    [Algebra k B'] {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
    (i : AffineTorsor.Hom ψ P P') (τ : AffineTorsor.Hom (Algebra.ofId k B) (unit k H) P)
    (x : (Λ →+ B') × (ι → B')) :
    (cellDerivation D (i.mapTrivialisation τ) x).1 ∈ extensions i ↔
      ∃ (c : Λ →+ B) (a : ι → B), ((ψ : B →+ B').comp c, ψ ∘ a) = x := by
  constructor
  · rintro ⟨h, δ, hδ, hr⟩
    obtain ⟨⟨c, a⟩, hc⟩ := (cellDerivation D τ).surjective ⟨δ, hδ⟩
    refine ⟨c, a, (cellDerivation D (i.mapTrivialisation τ)).injective (Subtype.ext ?_)⟩
    refine IsTorsorDerivation.ext_of_apply i (e := AffineTorsor.Hom.id P') (d := 0)
      (Subtype.property _) h fun y ↦ ?_
    rw [hr, ← apply_cellDerivation, hc]
  · rintro ⟨c, a, rfl⟩
    exact ⟨Subtype.property _, _, (cellDerivation D τ (c, a)).2, fun y ↦
      (apply_cellDerivation D τ i c a y).symm⟩

variable {C : TwoChartCurve k} {T₀ : TwoChartTorsor H C k}
  {τ₀ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₀}
  {τ₁ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₁} {t : Multiplicative Λ →* C.A}

/-- The point of the torus over the overlap, for any parameters. -/
abbrev overlapPoint (t : Multiplicative Λ →* C.A) (R : Type u) [CommRing R] [Algebra k R] :
    Points k H (R ⊗[k] C.A) :=
  D.tor ((Algebra.TensorProduct.includeRight : C.A →ₐ[k] R ⊗[k] C.A).toMonoidHom.comp t)

/-- **Differences of derivations over the charts**: a derivation over the overlap is one if its
coordinates are trivial cocycles of the lines of the roots. -/
theorem cellDerivation_mem_sup_extensions_iff
    (hT : translateLeft (overlapPoint D t k) (T₀.ι₁.mapTrivialisation τ₁) =
      T₀.ι₀.mapTrivialisation τ₀) (a : ι → C.A) :
    (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀) (0, fun i ↦ 1 ⊗ₜ a i)).1 ∈
        extensions T₀.ι₀ ⊔ extensions T₀.ι₁ ↔
      ∀ i, a i ∈ LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range
        (LinearMap.mulLeft k (t (ofAdd (D.P.root i))) ∘ₗ C.i₁.toLinearMap) := by
  have hσ (c : Λ →+ k ⊗[k] C.A) (b : ι → k ⊗[k] C.A) :
      cellDerivation D (T₀.ι₀.mapTrivialisation τ₀)
        (c, fun i ↦ (1 ⊗ₜ t (ofAdd (D.P.root i))) * b i) =
      cellDerivation D (T₀.ι₁.mapTrivialisation τ₁) (c, b) := by
    rw [← hT]
    exact cellDerivation_translateLeft D _ _ c b
  have hinj : Function.Injective fun f : C.A ↦ (1 : k) ⊗ₜ[k] f := fun f g h ↦ by
    simpa using congrArg (Algebra.TensorProduct.lid k C.A) h
  constructor
  · intro h i
    obtain ⟨ε₀, h₀, ε₁, h₁, h⟩ := Submodule.mem_sup.1 h
    obtain ⟨x₀, rfl⟩ : ∃ x, (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀) x).1 = ε₀ :=
      ((cellDerivation D _).surjective ⟨ε₀, h₀.1⟩).imp fun _ h ↦ congrArg Subtype.val h
    obtain ⟨x₁, rfl⟩ : ∃ x, (cellDerivation D (T₀.ι₁.mapTrivialisation τ₁) x).1 = ε₁ :=
      ((cellDerivation D _).surjective ⟨ε₁, h₁.1⟩).imp fun _ h ↦ congrArg Subtype.val h
    obtain ⟨c₀, a₀, rfl⟩ := (cellDerivation_mem_extensions_iff D _ _ _).1 h₀
    obtain ⟨c₁, a₁, rfl⟩ := (cellDerivation_mem_extensions_iff D _ _ _).1 h₁
    rw [← hσ, ← Submodule.coe_add, ← map_add] at h
    obtain ⟨u, hu⟩ := (Algebra.TensorProduct.lid k C.A₀).symm.surjective (a₀ i)
    obtain ⟨v, hv⟩ := (Algebra.TensorProduct.lid k C.A₁).symm.surjective (a₁ i)
    have := congrFun (congrArg Prod.snd ((cellDerivation D _).injective (Subtype.ext h))) i
    refine Submodule.mem_sup.2 ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, hinj (.trans ?_ this)⟩
    simp [← hu, ← hv, tmul_add, TwoChartCurve.res₀, TwoChartCurve.res₁]
  · intro h
    choose y hy z hz h using fun i ↦ Submodule.mem_sup.1 (h i)
    choose u hu using hy
    choose v hv using hz
    have h₀ := (cellDerivation_mem_extensions_iff D T₀.ι₀ τ₀ _).2 ⟨0, fun i ↦ 1 ⊗ₜ u i, rfl⟩
    have h₁ := (cellDerivation_mem_extensions_iff D T₀.ι₁ τ₁ _).2 ⟨0, fun i ↦ 1 ⊗ₜ v i, rfl⟩
    refine Submodule.mem_sup.2 ⟨_, h₀, _, h₁, ?_⟩
    rw [← hσ, ← Submodule.coe_add, ← map_add]
    refine congrArg (fun x ↦ (cellDerivation D _ x).1) (Prod.ext ?_ (funext fun i ↦ ?_))
    · ext; simp
    · simp [← h, ← hu, ← hv, tmul_add, TwoChartCurve.res₀, TwoChartCurve.res₁]

end SatakeTheory.CoarseFunctor
