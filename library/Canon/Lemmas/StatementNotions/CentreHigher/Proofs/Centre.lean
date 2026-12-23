/-
The centre of the quantised character variety of a surface that is no torus.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.Proofs.Fibre
import Canon.Lemmas.StatementNotions.CentreHigher.GoodFunction
import Canon.Lemmas.StatementNotions.CentreHigher.LocalCentre
import Canon.Lemmas.StatementNotions.CentreHigher.Nullstellensatz
import Canon.Lemmas.StatementNotions.CentreHigher.Sphere
import Canon.Lemmas.StatementNotions.FrobeniusKernel.Injective
import Canon.Lemmas.StatementNotions.QuantumReduction.Finite
import Canon.Lemmas.StatementNotions.SurfaceRelations.Normal
import Canon.Lemmas.StatementNotions.Thickening.Proofs.TorsionFree

/-!
# The centre of the quantised character variety

Let the genus be at least two.  A central element of the quantised character variety is a fraction
of functions on the character variety, since the quantised character variety is an Azumaya algebra
where a function of one handle does not vanish.  It is integral over these functions, so its
numerator is divisible by the denominator on the representations of the surface group, and there is
no torsion.

## Main results

* `StatementNotions.CentreHigher.center_le_range`
-/

open AffineGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety Module QuantumGroup
open Polynomial ShortProofs ShortProofs.GoodLocus StatementNotions.SurfaceRelations TensorProduct

noncomputable section

namespace StatementNotions.CentreHigher

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  {FrS : CoordinateRing (ClassicalFunctions G) g →ₐ[ℂ] quantumCharacterVariety D g}

/-- A function whose product with an invariant function that is no zero divisor is invariant is
invariant itself. -/
theorem mem_coordinateRing_of_mul_mem {H : Type} [CommRing H] [HopfAlgebra ℂ H]
    {f c : RepRing H g} (hf : f ∈ CoordinateRing H g) (hf0 : ∀ a, f * a = 0 → a = 0)
    (hc : f * c ∈ CoordinateRing H g) : c ∈ CoordinateRing H g := by
  have h1 : conjAction H g c - c ⊗ₜ 1 = 0 := by
    have h2 : (f ⊗ₜ[ℂ] (1 : H)) * (conjAction H g c - c ⊗ₜ 1) = 0 := by
      have h3 : conjAction H g f = f ⊗ₜ 1 := hf
      have h4 : conjAction H g (f * c) = (f * c) ⊗ₜ 1 := hc
      rw [mul_sub, ← h3, ← map_mul, h4, h3, Algebra.TensorProduct.tmul_mul_tmul, one_mul, sub_self]
    have h3 : Function.Injective (LinearMap.rTensor H (LinearMap.mulLeft ℂ f)) :=
      Module.Flat.rTensor_preserves_injective_linearMap _
        ((injective_iff_map_eq_zero _).2 fun a ha => hf0 a ha)
    refine h3 (Eq.trans ?_ (map_zero _).symm)
    rw [← h2]
    generalize conjAction H g c - c ⊗ₜ 1 = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add s t hs ht => rw [map_add, mul_add, hs, ht]
  exact sub_eq_zero.1 h1

/-- The values of the quantum Frobenius of a closed surface are central. -/
theorem mul_comm_of_isReducedFrobeniusMap (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (hFrS : IsReducedFrobeniusMap D g FrS) (s : CoordinateRing (ClassicalFunctions G) g)
    (a : quantumCharacterVariety D g) : FrS s * a = a * FrS s := by
  obtain ⟨Fr, hFr, hS⟩ := hFrS
  obtain ⟨s, hs⟩ := s
  obtain ⟨f, rfl⟩ : ∃ f, RepRing.mk (ClassicalFunctions G) g f = s := Ideal.Quotient.mk_surjective s
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ a.1
  refine Subtype.ext ?_
  have h1 : (FrS ⟨_, hs⟩ * a).1 = Submodule.Quotient.mk (Fr f * b) :=
    (congrArg (quantumCharacterVariety.mulRight a) (hS f hs)).trans (congrArg (Fr f • ·) hb.symm)
  have h2 : (a * FrS ⟨_, hs⟩).1 = Submodule.Quotient.mk (b * Fr f) :=
    (congrArg (quantumCharacterVariety.mulRight _) hb.symm).trans (congrArg (b • ·) (hS f hs))
  rw [h1, h2]
  exact congrArg _ (Subalgebra.mem_center_iff.1 (SmallHopf.range_le_center hD hFr ⟨f, rfl⟩) b).symm

/-- **The centre of the quantised character variety** of a surface that is no torus consists of the
values of the quantum Frobenius. -/
theorem center_le_range (hGq : SatisfiesRootOfUnityAssumption G q) (hD : IsFactorisableBraiding D)
    (hg : g ≠ 1) (hFrS : IsReducedFrobeniusMap D g FrS) :
    Subalgebra.center ℂ (quantumCharacterVariety D g) ≤ FrS.range := by
  intro z hz
  obtain rfl | hg : g = 0 ∨ 2 ≤ g := by omega
  · exact mem_range_zero FrS z
  have hq := Fact.mk hGq.isFrobeniusOrder
  have hb := hD.bicharacter_nsmul_left hGq.isFrobeniusOrder
  have hc := mul_comm_of_isReducedFrobeniusMap hb hFrS
  have := finiteType_classicalFunctions G
  have := isDomain_classicalFunctions G
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_classicalFunctions G
  have hinj := FrobeniusKernel.injective_of_isReducedFrobeniusMap hGq hb g hFrS
  let n : Fin g := ⟨0, by omega⟩
  have hmn : (⟨1, by omega⟩ : Fin g) ≠ n := by simp [n]
  obtain ⟨F, hF0, hF, hFρ⟩ := exists_forall_isGood G n
  let _ := FrS.toRingHom.toAlgebra' hc
  have : Module.Finite (CoordinateRing (ClassicalFunctions G) g) (quantumCharacterVariety D g) :=
    QuantumReduction.moduleFinite_quantumCharacterVariety hGq.isFrobeniusOrder hb hc hFrS
  -- denominators of the central element
  let d : Ideal (CoordinateRing (ClassicalFunctions G) g) :=
    { carrier := {s | ∃ r, FrS s * z = FrS r}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {s t} ⟨r, hr⟩ ⟨r', hr'⟩ =>
        ⟨r + r', by rw [map_add, map_add, add_mul, hr, hr']⟩
      smul_mem' := fun c s ⟨r, hr⟩ =>
        ⟨c * r, by rw [smul_eq_mul, map_mul, map_mul, mul_assoc, hr]⟩ }
  obtain ⟨N, r, hr⟩ : (⟨_, hF⟩ : CoordinateRing (ClassicalFunctions G) g) ∈ d.radical := by
    refine mem_radical_of_forall_eval hμ fun ρ hρ => ?_
    by_contra h0
    have hA : IsAzumaya (Localization.AtPrime ρ.character.asIdeal)
        (Localization.AtPrime ρ.character.asIdeal ⊗[CoordinateRing (ClassicalFunctions G) g]
          quantumCharacterVariety D g) :=
      AzumayaFibre.isAzumaya_of_mem_goodLocus hGq hD hFrS hc hinj ρ.character
        ⟨ρ, hFρ ρ h0, rfl⟩ ρ.character.toPrimeSpectrum le_rfl
    obtain ⟨s, hs, r, hr⟩ := exists_notMem_algebraMap_mul_eq (p := ρ.character.asIdeal) (z := z)
      fun a => (Subalgebra.mem_center_iff.1 hz a).symm
    exact hs (hρ s ⟨r, hr⟩)
  -- the element is a fraction
  let J := relationIdeal (ClassicalFunctions G) g
  let f := handleFunction n F ^ N
  have hf (a) (ha : a * f ∈ J) : a ∈ J := by
    have h (N : ℕ) : ∀ a, a * handleFunction n F ^ N ∈ J → a ∈ J := by
      induction N with
      | zero => exact fun a ha => by simpa using ha
      | succ N ih =>
        exact fun a ha => mem_relationIdeal_of_mul_mem (isKilling_characterKernel G) hmn hF0
          (ih _ (by rwa [pow_succ', ← mul_assoc] at ha))
    exact h N a ha
  obtain ⟨r, hr1⟩ := r
  obtain ⟨r, rfl⟩ : ∃ r', RepRing.mk (ClassicalFunctions G) g r' = r :=
    Ideal.Quotient.mk_surjective r
  obtain ⟨p, hp, hpz⟩ := IsIntegral.of_finite (CoordinateRing (ClassicalFunctions G) g) z
  have hr' : (p.scaleRoots (⟨_, hF⟩ ^ N)).eval ⟨RepRing.mk _ g r, hr1⟩ = 0 := by
    refine hinj (Eq.trans ?_ (map_zero FrS).symm)
    have h := scaleRoots_eval₂_mul_of_commute FrS.toRingHom z (⟨_, hF⟩ ^ N) (hc _ z)
      (p := p) fun a b => hc a _
    rw [show eval₂ FrS.toRingHom z p = 0 from hpz, mul_zero] at h
    exact (eval₂_at_apply FrS.toRingHom _).symm.trans
      ((congrArg (fun x => eval₂ FrS.toRingHom x _) hr.symm).trans h)
  let v : CoordinateRing (ClassicalFunctions G) g →+* FramedRing (ClassicalFunctions G) g ⧸ J :=
    (CoordinateRing (ClassicalFunctions G) g).val.toRingHom
  have hs : ((p.map v).scaleRoots (Ideal.Quotient.mk _ f)).eval (Ideal.Quotient.mk _ r) = 0 := by
    nontriviality FramedRing (ClassicalFunctions G) g ⧸ relationIdeal (ClassicalFunctions G) g
    have h : v (⟨_, hF⟩ ^ N) = Ideal.Quotient.mk _ f := (map_pow (Ideal.Quotient.mk _) _ _).symm
    rw [← h, ← map_scaleRoots _ _ _ (by rw [hp.leadingCoeff, map_one]; exact one_ne_zero), eval_map]
    exact (eval₂_at_apply v _).trans ((congrArg v hr').trans (map_zero v))
  obtain ⟨c, hc0⟩ := exists_sub_mul_mem_relationIdeal
    (isKilling_characterKernel G) hg hf (hp.map v) hs
  -- its numerator is divisible by the denominator
  obtain ⟨Fr, hFr, hS⟩ := id hFrS
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ z.1
  have hfS : (⟨_, hF⟩ ^ N : CoordinateRing (ClassicalFunctions G) g).1 = RepRing.mk _ g f :=
    (map_pow (RepRing.mk (ClassicalFunctions G) g) _ _).symm
  have hfS' : RepRing.mk _ g f ∈ CoordinateRing (ClassicalFunctions G) g := hfS ▸ (⟨_, hF⟩ ^ N :
    CoordinateRing (ClassicalFunctions G) g).2
  have hfr : RepRing.mk (ClassicalFunctions G) g f * RepRing.mk _ g c = RepRing.mk _ g r := by
    rw [← map_mul]
    exact (Ideal.Quotient.eq.2 hc0).symm
  have h1 : Fr f * a - Fr r ∈ momentIdeal D g := by
    refine (Submodule.Quotient.eq _).1 (Eq.trans ?_ (hS r hr1))
    rw [← hr, show (⟨_, hF⟩ ^ N : CoordinateRing (ClassicalFunctions G) g) = ⟨_, hfS'⟩ from
      Subtype.ext hfS]
    refine Eq.trans ?_ (congrArg (quantumCharacterVariety.mulRight z) (hS f hfS')).symm
    exact congrArg (Fr f • ·) ha
  have h2 : a - Fr c ∈ momentIdeal D g := by
    refine Thickening.mem_momentIdeal_of_mul_mem hD hFr hg (f := f)
      (fun b hb => hf b (mul_comm f b ▸ hb)) ?_
    have h3 : Fr (r - f * c) = Fr r - Fr f * Fr c :=
      (map_sub Fr r _).trans (congrArg (Fr r - ·) (map_mul Fr f c))
    have h4 := add_mem h1 (h3.subst (motive := (· ∈ momentIdeal D g))
      (hFr.map_relationIdeal_le_of_bicharacter hb hc0))
    rwa [sub_add_sub_cancel, ← mul_sub] at h4
  have hcS : RepRing.mk _ g c ∈ CoordinateRing (ClassicalFunctions G) g := by
    refine mem_coordinateRing_of_mul_mem hfS' (fun b hb => ?_) (hfr ▸ hr1)
    obtain ⟨b, rfl⟩ : ∃ b', RepRing.mk (ClassicalFunctions G) g b' = b :=
      Ideal.Quotient.mk_surjective b
    rw [mul_comm, ← map_mul] at hb
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hf b (Ideal.Quotient.eq_zero_iff_mem.1 hb))
  exact ⟨⟨_, hcS⟩, Subtype.ext ((hS c hcS).trans (((Submodule.Quotient.eq _).2 h2).symm.trans ha))⟩

end StatementNotions.CentreHigher
