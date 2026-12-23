/-
The dimension of families of commuting pairs in a reductive group.
-/
import Canon.Lemmas.Hopf.DualRepComodule
import Canon.Lemmas.RingTheory.AffineDimension.Differentials
import Canon.Lemmas.RingTheory.DerivationTranscendence
import Canon.Lemmas.StatementNotions.CommutingPairs.TraceForm
import Canon.Lemmas.StatementNotions.GenusOne.CommutingRank
import Canon.Lemmas.StatementNotions.GenusOne.TorusEigenvalues
import Canon.Lemmas.StatementNotions.SurfaceRelations.NonZeroDivisor
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler

/-!
# The dimension of families of commuting pairs

Lemmas only.  Let `x` and `y` be points of a connected reductive group `G` over a domain that their
coordinates generate, with `y x = z x y` for a constant point `z`.  Then the dimension of the domain
is at most the dimension of `G` plus that of a maximal torus.  More precisely, the second summand
can be replaced by the number of parameters of the class functions of `x`.

## Main results

* `StatementNotions.GenusOne.ringKrullDim_le_add_finrank_torusDerivative`
* `StatementNotions.GenusOne.ringKrullDim_le_of_commute`
-/

noncomputable section

open AffineGroup Module TensorProduct StatementNotions.SurfaceRelations
open HopfAlgebra hiding Points

universe u

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

namespace StatementNotions.GenusOne

/-- The trace form of a faithful representation of a reductive group, in matrices. -/
theorem eq_zero_of_forall_trace {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) {N : ℕ} {c : Fin N → Fin N → H} (hc : FDComod.IsComatrix (k := k) c)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin N × Fin N => c p.1 p.2) = ⊤)
    {y : Matrix (Fin N) (Fin N) k}
    (hy : y ∈ LinearMap.range ((formMatrix hc).comp (lieAlgebra k H).incl).toLinearMap)
    (h : ∀ z ∈ LinearMap.range ((formMatrix hc).comp (lieAlgebra k H).incl).toLinearMap,
      (y * z).trace = 0) : y = 0 := by
  obtain ⟨X, _, _, _, φ, hφ, hmax⟩ := exists_minimal_isTorus_ker (k := k) (H := H)
  obtain ⟨δ, rfl⟩ := hy
  let M := FDComod.ofMatrix c hc
  have hact (η : PointDerivation k H) : M.lieAction η = (formMatrix hc η.1).toLin' :=
    LinearMap.ext fun v => funext fun i => FDComod.act_ofMatrix_apply _ c hc v i
  have hM : Algebra.adjoin k (FDComod.coeffSpan (FDComod.ofMatrix c hc) : Set H) = ⊤ := by
    refine top_le_iff.1 (hgen.ge.trans (Algebra.adjoin_mono ?_))
    rw [FDComod.coeffSpan_eq_span_of_basis _ (Pi.basisFun k (Fin N)) c fun j => by
      simpa only [Pi.basisFun_apply] using FDComod.ofMatrix_coact_single c hc j]
    exact Submodule.subset_span
  obtain ⟨ξ, hξ⟩ : ∃ ξ : PointDerivation k H, ξ.1 = δ.1 := ⟨⟨δ, δ.2⟩, rfl⟩
  have h0 := hH.eq_zero_of_forall_traceForm (ξ := ξ) hφ hM
    (fun _ ↦ hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax) fun η => by
      change LinearMap.trace k _ (M.lieAction ξ ∘ₗ M.lieAction η) = 0
      rw [hact, hact, ← Matrix.toLin'_mul, hξ]
      exact (Matrix.trace_toLin'_eq _).trans (h _ ⟨⟨η.1, η.2⟩, rfl⟩)
  change formMatrix hc δ.1 = 0
  rw [← hξ, h0]
  exact map_zero (formMatrix hc)

/-- The dimension of an affine domain is the rank of the derivations of an algebraic closure of its
fraction field. -/
theorem ringKrullDim_eq_finrank_derivation (k B : Type u) [Field k] [CharZero k] [CommRing B]
    [IsDomain B] [Algebra k B] [Algebra.FiniteType k B] :
    ringKrullDim B = finrank (AlgebraicClosure (FractionRing B))
      (Derivation k (AlgebraicClosure (FractionRing B)) (AlgebraicClosure (FractionRing B))) := by
  let K := FractionRing B
  let E := AlgebraicClosure K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.FormallyEtale K E := .of_isSeparable K E
  rw [Algebra.FiniteType.natCast_finrank_kaehlerDifferential k,
    ← (KaehlerDifferential.linearMapEquivDerivation k E).finrank_eq, Subspace.dual_finrank_eq,
    ← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k K E).finrank_eq,
    Module.finrank_baseChange]

/-- A derivation of an algebraic closure that kills a domain kills everything. -/
theorem derivation_eq_zero_of_forall {k B : Type*} [Field k] [CharZero k] [CommRing B] [IsDomain B]
    [Algebra k B]
    {D : Derivation k (AlgebraicClosure (FractionRing B)) (AlgebraicClosure (FractionRing B))}
    (h : ∀ b : B, D (algebraMap B _ b) = 0) : D = 0 := by
  let K := FractionRing B
  let E := AlgebraicClosure K
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let f : B →+* Algebra.adjoin k (Set.range (algebraMap B E)) :=
    (algebraMap B E).codRestrict _ fun b => Algebra.subset_adjoin ⟨b, rfl⟩
  have hB : Function.Injective (algebraMap B E) := by
    rw [IsScalarTower.algebraMap_eq B K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective B K)
  have : Algebra.IsAlgebraic B K := IsLocalization.isAlgebraic K (nonZeroDivisors B)
  have : Algebra.IsAlgebraic B E := .trans B K E
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (algebraMap B E))) E := ⟨fun a => by
    obtain ⟨p, hp, hpa⟩ := Algebra.IsAlgebraic.isAlgebraic (R := B) a
    refine ⟨p.map f, (Polynomial.map_ne_zero_iff fun a b h => hB (congrArg Subtype.val h)).2 hp, ?_⟩
    rwa [Polynomial.aeval_def, Polynomial.eval₂_map]⟩
  refine D.eq_zero_of_isAlgebraic_adjoin (Set.range (algebraMap B E)) ?_ Function.injective_id
  rintro _ ⟨b, rfl⟩
  exact h b

/-- A derivation that kills the values at generators kills all values. -/
theorem derivation_apply_eq_zero {k A E : Type*} [Field k] [CommRing A] [Algebra k A] [Field E]
    [Algebra k E] (f : A →ₐ[k] E) (D : Derivation k E E) {s : Set A} (hs : Algebra.adjoin k s = ⊤)
    (h : ∀ a ∈ s, D (f a) = 0) (a : A) : D (f a) = 0 := by
  have ha : a ∈ Algebra.adjoin k s := hs ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap r => rw [AlgHom.commutes, D.map_algebraMap]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul a b _ _ ha hb => rw [map_mul, D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]

section Torus

variable {k X E : Type*} [Field k] [AddCommGroup X] [Field E] [Algebra k E]

theorem torus_point_add (s : AddMonoidAlgebra k X →ₐ[k] E) (γ δ : X) :
    s (AddMonoidAlgebra.single (γ + δ) 1) =
      s (AddMonoidAlgebra.single γ 1) * s (AddMonoidAlgebra.single δ 1) := by
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]

theorem torus_point_neg (s : AddMonoidAlgebra k X →ₐ[k] E) (γ : X) :
    s (AddMonoidAlgebra.single (-γ) 1) * s (AddMonoidAlgebra.single γ 1) = 1 := by
  rw [← torus_point_add, neg_add_cancel, ← AddMonoidAlgebra.one_def, map_one]

/-- The logarithmic derivative of a point of a torus. -/
def torusDerivative (s : AddMonoidAlgebra k X →ₐ[k] E) : Derivation k E E →ₗ[E] X →ₗ[ℤ] E where
  toFun D := AddMonoidHom.toIntLinearMap <| AddMonoidHom.mk'
    (fun γ => s (AddMonoidAlgebra.single (-γ) 1) * D (s (AddMonoidAlgebra.single γ 1)))
    fun γ δ => by
      rw [neg_add, torus_point_add, torus_point_add, D.leibniz, smul_eq_mul, smul_eq_mul]
      linear_combination (s (AddMonoidAlgebra.single (-γ) 1) *
        D (s (AddMonoidAlgebra.single γ 1))) * torus_point_neg s δ +
        (s (AddMonoidAlgebra.single (-δ) 1) * D (s (AddMonoidAlgebra.single δ 1))) *
          torus_point_neg s γ
  map_add' D D' := LinearMap.ext fun γ => mul_add _ _ _
  map_smul' a D := LinearMap.ext fun γ => mul_left_comm _ _ _

theorem derivation_eq_zero_of_torusDerivative {s : AddMonoidAlgebra k X →ₐ[k] E}
    {D : Derivation k E E} (h : torusDerivative s D = 0) (γ : X) :
    D (s (AddMonoidAlgebra.single γ 1)) = 0 :=
  (mul_eq_zero.1 (LinearMap.congr_fun h γ)).resolve_left
    (left_ne_zero_of_mul_eq_one (torus_point_neg s γ))

end Torus

variable {k H B : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing B] [IsDomain B]
  [Algebra k B] [Algebra.FiniteType k B] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}

/-- **The dimension of a family of pairs of points that commute up to a constant**, by the
parameters of a point of the torus with the class functions of the first member. -/
theorem ringKrullDim_le_add_finrank_torusDerivative (hH : IsReductive k H) {x y : Points k H B}
    {z : Points k H k} (hxy : y * x = Points.map (Algebra.ofId k B) z * x * y)
    (hgen : Algebra.adjoin k (Set.range x.hom ∪ Set.range y.hom) = ⊤)
    {s : AddMonoidAlgebra k X →ₐ[k] AlgebraicClosure (FractionRing B)}
    (hs : ∀ f ∈ SatakeCategory.classFunctions k H, s (φ f) = algebraMap B _ (x.hom f)) :
    ringKrullDim B ≤ (finrank k (lieAlgebra k H) +
      finrank (AlgebraicClosure (FractionRing B)) (LinearMap.range (torusDerivative s)) : ℕ) := by
  let E := AlgebraicClosure (FractionRing B)
  obtain ⟨N, c, hc, hcgen⟩ := exists_comatrix_adjoin_eq_top k H
  let ι : B →ₐ[k] E := IsScalarTower.toAlgHom k B E
  let M : Points k H B →* GL (Fin N) E := (pointMatrix hc E).comp (Points.map ι)
  let Z : GL (Fin N) E := pointMatrix hc E (Points.map (Algebra.ofId k E) z)
  let 𝔤 := extendScalars E
    (LinearMap.range ((formMatrix hc).comp (lieAlgebra k H).incl).toLinearMap)
  have h𝔤 : finrank E 𝔤 = finrank k (lieAlgebra k H) := by
    rw [finrank_extendScalars]
    exact LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun δ hδ =>
      Subtype.ext (eq_zero_of_formMatrix hc hcgen δ.2 hδ))
  have htr : ∀ u ∈ 𝔤, (∀ v ∈ 𝔤, (u * v).trace = 0) → u = 0 := fun u hu huv => by
    refine Matrix.ext fun i j => (Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ => ?_
    refine congrFun (congrFun (eq_zero_of_forall_trace hH hc hcgen (mem_extendScalars_iff.1 hu ψ)
      fun v hv => ?_) i) j
    have h1 := congrArg ψ (huv _ (Submodule.subset_span ⟨v, hv, rfl⟩))
    rw [map_zero] at h1
    rw [← h1, Matrix.trace, Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ψ (u i j) * v j i = ψ (u i j * algebraMap k E (v j i))
    rw [mul_comm (u i j), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hM : M y * M x = Z * M x * M y := by
    rw [← map_mul, hxy, map_mul, map_mul]
    rfl
  have h := finrank_range_prod_logDerivative_le htr (k := k) (X := M x) (Y := M y) (Z := Z)
    (congrArg Units.val hM) (fun D => ?_) (logDerivative_mem hc rfl) (logDerivative_mem hc rfl)
    (torusDerivative s) fun D hD a ha => ?_
  · rw [ringKrullDim_eq_finrank_derivation k, ← h𝔤]
    refine Nat.cast_le.2 (h.trans' (LinearMap.finrank_range_of_inj ?_).ge)
    refine (injective_iff_map_eq_zero _).2 fun D hD => derivation_eq_zero_of_forall fun b => ?_
    have hc0 {w : Points k H B} (hw : logDerivative (M w) D = 0) (f : H) : D (ι (w.hom f)) = 0 :=
      derivation_apply_eq_zero (ι.comp w.hom) D hcgen (by
        rintro _ ⟨p, rfl⟩
        exact congrFun (congrFun (logDerivative_eq_zero_iff.1 hw) p.1) p.2) f
    refine derivation_apply_eq_zero ι D hgen ?_ b
    rintro _ (⟨f, rfl⟩ | ⟨f, rfl⟩)
    exacts [hc0 (congrArg Prod.fst hD) f, hc0 (congrArg Prod.snd hD) f]
  · ext i j
    exact D.map_algebraMap _
  · have : IsReduced H := isReduced_of_charZero (k := k)
    obtain ⟨γ, rfl⟩ := exists_character_eq_of_isRoot_charpoly φ hc (x := ι.comp x.hom) hs ha
    exact derivation_eq_zero_of_torusDerivative hD γ

/-- **The dimension of a family of pairs of points that commute up to a constant** is at most the
dimension of the group plus that of the torus. -/
theorem ringKrullDim_le_of_commute (hH : IsReductive k H) {x y : Points k H B}
    {z : Points k H k} (hxy : y * x = Points.map (Algebra.ofId k B) z * x * y)
    (hgen : Algebra.adjoin k (Set.range x.hom ∪ Set.range y.hom) = ⊤)
    (hφ : Function.Surjective φ) (hinj : ∀ f ∈ SatakeCategory.classFunctions k H, φ f = 0 → f = 0) :
    ringKrullDim B ≤ (finrank k (lieAlgebra k H) + finrank ℤ X : ℕ) := by
  let E := AlgebraicClosure (FractionRing B)
  have : UniqueSums X :=
    (Module.Free.chooseBasis ℤ X).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  have : IsReduced H := isReduced_of_charZero (k := k)
  obtain ⟨s, hs⟩ := exists_torus_point φ hφ hinj ((IsScalarTower.toAlgHom k B E).comp x.hom)
  refine (ringKrullDim_le_add_finrank_torusDerivative hH hxy hgen hs).trans (Nat.cast_le.2 ?_)
  have h := ((Module.finBasis ℤ X).constr E (M' := E)).finrank_eq
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  have : FiniteDimensional E (X →ₗ[ℤ] E) := ((Module.finBasis ℤ X).constr E).finiteDimensional
  exact Nat.add_le_add_left ((LinearMap.range (torusDerivative s)).finrank_le.trans_eq h.symm) _

end StatementNotions.GenusOne

end
