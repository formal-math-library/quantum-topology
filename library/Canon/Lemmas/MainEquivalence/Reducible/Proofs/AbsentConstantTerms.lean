import Canon.Lemmas.MainEquivalence.CasselmanShalika.DualWeights
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.CarriedConstantTerms
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.CarriedValues
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.IntegralDegrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.PointEvaluation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.VacuumData

/-!
# Crystals without constant terms beyond an edge

Let `V n` be the irreducible representation of the dual group of highest weight `n μ`.  The left
adjoint of a Langlands functor takes the product of its value at a point of the curve with some
colours to a half-twisted crystal.  If the colours have negative weight in total, and `n` is large,
this crystal has no constant term at the bundles for the Levi subgroup of `μ` whose degree is the
one that belongs to weight zero.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.isCarriedOver_prod`: the bundles that carry the crystal.
* `SatakeTheory.MainEquivalence.exists_forall_hasNoConstantTerm`: it has no constant term.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory LanglandsSpectral ClassicalLanglands
  HopfAlgebra SatakeTheory.Parabolic SatakeTheory.CoarseFunctor _root_.MainEquivalence MonoidalCategory
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {θ : X.left.Modules}
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  (x : point k ⟶ schemeDeRham X) {μ : Module.Dual ℤ Λ}

section Weight

omit [ConnectedSpace (PrimeSpectrum Hd)]

include hG hdual

/-- A dominant cocharacter of the dual group is a dominant weight. -/
theorem exists_isDominantWeight {l : Module.Dual ℤ Λ →+ ℤ} (hl : Pd.toBorelTorus.IsDominant l)
    (hlμ : ∀ α ∈ Pd.toBorelTorus.positiveRoots, ∀ c, Pd.toBorelTorus.IsCoroot α c →
      (l α = 0 ↔ c μ = 0)) : ∃ χ : Λ, (∀ d, l d = d χ) ∧ P.toBorelTorus.IsDominantWeight χ ∧
        ∀ α ∈ P.toBorelTorus.simpleRoots, ∀ c, P.toBorelTorus.IsCoroot α c → μ α = 0 → c χ = 0 := by
  have hχ (d : Module.Dual ℤ Λ) : l d = d ((Module.evalEquiv ℤ Λ).symm l.toIntLinearMap) :=
    (Module.apply_evalEquiv_symm_apply ℤ Λ d l.toIntLinearMap).symm
  refine ⟨_, hχ, fun c hc => ?_, fun α hα c hc h₀ => ?_⟩
  · have h := hdual.mem_closure_positiveRoots hG (l := c.toIntLinearMap)
      (AddSubmonoid.subset_closure ((sub_zero c).symm ▸ hc))
    refine (hχ c.toIntLinearMap) ▸ AddSubmonoid.closure_induction (motive := fun x _ => 0 ≤ l x)
      (fun x hx => hl x hx) (map_zero l).ge (fun x y _ _ hx hy => ?_) h
    rw [map_add]
    exact add_nonneg hx hy
  · obtain ⟨ι, _, R, b, hev, hR, hRd⟩ := hdual
    obtain ⟨i, hi, rfl⟩ := hR.image_support.ge hα
    have h₁ : R.coroot i ∈ Pd.toBorelTorus.positiveRoots :=
      Pd.simpleRoots_subset (hRd.image_support.le ⟨i, hi, rfl⟩)
    have h₂ := (hlμ _ h₁ _ (hRd.isCoroot i)).2 ((hev _ _).trans h₀)
    rw [hχ] at h₂
    rw [hc.unique _ (hR.isCoroot i)]
    exact (hev _ _).trans h₂

end Weight

section Joint

variable {l : Module.Dual ℤ Λ →+ ℤ} (hl : Pd.toBorelTorus.IsDominant l)
  (hlμ : ∀ α ∈ Pd.toBorelTorus.positiveRoots, ∀ c, Pd.toBorelTorus.IsCoroot α c →
    (l α = 0 ↔ c μ = 0)) {t : ℤ} (ht : Scheme.Modules.HasLineDegree X.hom θ t) {m : ℕ}
  {U : ℕ → FDComod.{u, u} k Hd} [∀ n, Simple (U n)]
  (hU : ∀ n : ℕ, Pd.toBorelTorus.IsHighestWeight (U n) (n • μ)) {y : ℕ → SheafClasses BG}
  (hy : ∀ n, IsRepresentationClass η (degreeZero (U n)) (y n))
  {V : Labels.{u} m → FDComod.{u, u} k Hd} {v : Labels.{u} m → SheafClasses BG}
  (hv : ∀ i, IsRepresentationClass η (degreeZero (V i)) (v i))
  {N : Labels.{u} m → StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} 0)))}
  {E : Labels.{u} m → (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
  (hE : ∀ i, IsColour (Tori.universalMap X BG) (fun _ : Labels.{u} 0 => v i) (N i) (hoObj (E i)))

include hθω hG hGd hdual hη hL hS hcoeff hc hc' adj hy hv hE ht hU

/-- **The bundles that carry** the image of a value at a point and of some colours. -/
theorem isCarriedOver_prod (n : ℕ) (s : Finset (Labels.{u} m)) :
    IsCarriedOver (ofBorelDegree P.toBorelTorus {d | ∀ (l : Module.Dual ℤ Λ →+ ℤ) (w : _ → ℤ),
      (∀ i ∈ s, HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) (w i)
        (V i).toComod) → l (startDegree P t - n • μ) ≤ l d + ∑ i ∈ s, w i})
      (e.obj ((hoTensor (pullbackClass (evaluationAt x BG) (y n) *
        ∏ i ∈ s, sheafClass (E i))).obj (unitObject _))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := isCarriedOver_value hθω hG hGd hdual hη hS hcoeff hc' adj x ht (hU n) (hy n)
    rw [Finset.prod_empty, mul_one]
    refine h.mono (ofBorelDegree_mono ?_)
    rintro _ rfl l w -
    simp
  | insert i s hi ih =>
    obtain ⟨j⟩ := Tori.nonempty_tensorClass_mul_iso
      (pullbackClass (evaluationAt x BG) (y n) * ∏ i ∈ s, sheafClass (E i)) (sheafClass (E i))
    have : pullbackClass (evaluationAt x BG) (y n) * ∏ i ∈ insert i s, sheafClass (E i) =
        pullbackClass (evaluationAt x BG) (y n) * (∏ i ∈ s, sheafClass (E i)) *
          sheafClass (E i) := by
      rw [Finset.prod_insert hi, mul_assoc, mul_comm (sheafClass (E i))]
    rw [this]
    refine (isCarriedOver_colour hG hGd hdual hη hS hL hc hc' adj (hv i) (hE i) ?_ ih).of_iso
      (e.mapIso (j.app _))
    intro d hd d' hd' l w hw
    rw [Finset.sum_insert hi]
    have h₁ := hd l w fun j hj => hw j (Finset.mem_insert_of_mem hj)
    have h₂ := hd' l (w i) (hw i (Finset.mem_insert_self _ _))
    omega

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

include hl hlμ

/-- **Beyond the edge there are no constant terms** at the bundles for the Levi subgroup of the
degree that belongs to weight zero. -/
theorem exists_forall_hasNoConstantTerm {w : Labels.{u} m → ℤ} (hw : ∑ i, w i < 0)
    {b : Labels.{u} m → ℕ}
    (hV : ∀ i, HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus)
      (w i + b i * l μ) (V i).toComod) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (M : BunPoint X (leviGroup (innerAction P.torus) μ.toAddMonoidHom))
      [Algebra.Smooth k M.algebra], HasBorelDegree (leviBorelTorus hG P.toBorelTorus _) M
          (t • ∑ᶠ β ∈ P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ) -
            (n + ∑ i, b i) • μ.toAddMonoidHom) →
        HasNoConstantTerm P.torus _ (e.obj ((hoTensor (pullbackClass (evaluationAt x BG)
          (y n) * ∏ i, sheafClass (E i))).obj (unitObject _))) M := by
  have hμ : P.toBorelTorus.IsDominant μ.toAddMonoidHom :=
    isDominant_of_isHighestWeight hG hGd hdual (one_nsmul μ ▸ hU 1)
  obtain ⟨χ, hlχ, hχ, hχμ⟩ := exists_isDominantWeight hG hdual hl hlμ
  obtain ⟨a, ha⟩ := exists_hasNoConstantTerm_of_isCarriedOver (L := L) hG hμ hχ hχμ
  -- bounds for the weights of the representations at the roots
  have hC (i : Labels.{u} m) (α : Λ) : ∃ c : ℤ, HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k
      (-(Module.Dual.eval ℤ Λ α).toAddMonoidHom)).comp Pd.torus) c (V i).toComod := by
    obtain ⟨c, hc⟩ := ((FDComod.finite_setOf_weightSpace_ne_bot Pd.torus (V i)).image
      fun d => - d α).bddAbove
    exact ⟨c, hasWeightsLE_comp_iff.2 fun d hd => by_contra fun h => hd.not_ge (hc ⟨d, h, rfl⟩)⟩
  choose C hC using hC
  obtain ⟨n₀, hn₀⟩ := (P.toBorelTorus.finite_positiveRoots.image fun α =>
    startDegree P t α + ∑ i, |C i α| + |a|).bddAbove
  refine ⟨n₀.toNat, fun n hn M _ hM => ?_⟩
  have key (α) (hα : α ∈ P.toBorelTorus.positiveRoots) (h : 0 < μ α) :
      startDegree P t α + ∑ i, |C i α| + |a| ≤ n * μ α := by
    have h₁ := hn₀ ⟨α, hα, rfl⟩
    nlinarith [Int.toNat_le.1 hn]
  have hC' (α : Λ) : ∑ i, C i α ≤ ∑ i, |C i α| := Finset.sum_le_sum fun i _ => le_abs_self _
  have hC₀ (α : Λ) : 0 ≤ ∑ i, |C i α| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ha (q := startDegree P t - (n + ∑ i, b i) • μ) (fun α hα h => ?_) (fun d hd => ⟨?_,
    fun α hα h => ?_⟩) (isCarriedOver_prod hθω hG hGd hdual hη hL hS hcoeff hc hc' adj x ht hU hy
      hv hE n Finset.univ) M ?_
  · have h₁ := key α hα h
    have h₂ := hC₀ α
    have h₃ := neg_abs_le a
    have h₄ : (0 : ℤ) ≤ (∑ i, b i : ℕ) * μ α := by positivity
    rw [LinearMap.sub_apply, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_add, add_mul]
    omega
  · have h₁ := hd l _ fun i _ => hV i
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, map_sub, map_nsmul, hlχ, hlχ, hlχ,
      nsmul_eq_mul] at h₁
    rw [LinearMap.sub_apply, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_add, Nat.cast_sum,
      add_mul]
    linarith
  · have h₁ : -(startDegree P t α - (n • μ) α) ≤ -d α + ∑ i, C i α := hd _ _ fun i _ => hC i α
    rw [LinearMap.smul_apply, nsmul_eq_mul] at h₁
    linarith [key α hα h, hC' α, abs_nonneg a]
  · convert hM using 1
    ext x
    simp

end Joint

end SatakeTheory.MainEquivalence

end
