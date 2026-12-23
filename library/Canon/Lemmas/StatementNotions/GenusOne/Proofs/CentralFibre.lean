/-
Central elements of the quantum character variety of the torus with one boundary circle are
fractions of functions at the commuting pairs whose first member is regular in general.
-/
import Canon.Lemmas.StatementNotions.GenusOne.CommutingFamily
import Canon.Lemmas.StatementNotions.GenusOne.CommutingReduced
import Canon.Lemmas.StatementNotions.GenusOne.GenericPairs
import Canon.Lemmas.StatementNotions.GenusOne.GenericPoints
import Canon.Lemmas.StatementNotions.GenusOne.LoopClasses
import Canon.Lemmas.StatementNotions.GenusOne.MatrixFibre
import Canon.Lemmas.StatementNotions.GenusOne.MomentDimension
import Canon.Lemmas.StatementNotions.GenusOne.Proofs.FrobeniusVanishing

/-!
# Central elements at the general commuting pairs

Let `p` be a component of the scheme of commuting pairs whose general member has a regular first
point.  The fibre of the quotient of the moduli algebra by its moment ideal at a closed point of
`p` is small, and the class functions of both loops act on the quotient with as many eigenvalues
as there is room for.  So an endomorphism that commutes with the class functions, such as the
multiplication by a central element of the quantum character variety, is a fraction of functions
of the `l`-centre at the generic point of `p`.

## Main result

* `StatementNotions.GenusOne.exists_mul_sub_mem_momentIdeal`
-/

open AffineGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety Module QuantumGroup
open FurtherNotions.QuantumGroup.ReductiveDatum SatakeCategory ShortProofs ShortProofs.GoodLocus
open StatementNotions.CommutingPairs
open HopfAlgebra hiding Points pointMatrix pointMatrix_mul

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1}
  {FrS : CoordinateRing (ClassicalFunctions G) 1 →ₐ[ℂ] quantumCharacterVariety D 1}

/-- **Central elements are fractions of functions** at each component of the commuting pairs whose
general member has a regular first point. -/
theorem exists_mul_sub_mem_momentIdeal [DecidableEq I] (hGq : SatisfiesRootOfUnityAssumption G q)
    (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D 1 Fr)
    (hS : ∀ (f : FramedRing (ClassicalFunctions G) 1)
      (hf : RepRing.mk (ClassicalFunctions G) 1 f ∈ CoordinateRing (ClassicalFunctions G) 1),
      (FrS ⟨_, hf⟩).1 = Submodule.Quotient.mk (Fr f))
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ₀ : IsWeightTorus G φ₀)
    (F : RootDecomposition φ₀ (rootDatum G)) {Δ : ClassicalFunctions G} (hΔ : IsDiscriminant φ₀ Δ)
    {z : quantumCharacterVariety D 1} (hz : z ∈ Subalgebra.center ℂ (quantumCharacterVariety D 1))
    {x : moduliAlgebra D 1} (hx : Submodule.Quotient.mk x = z.1)
    {p : Ideal (FramedRing (ClassicalFunctions G) 1)}
    (hp : p ∈ (relationIdeal (ClassicalFunctions G) 1).minimalPrimes)
    (hpΔ : (universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom Δ ∉ p) :
    ∃ a ∉ p, ∃ b, Fr a * x - Fr b ∈ momentIdeal D 1 := by
  have hq := hGq.isFrobeniusOrder
  have : Fact (G.IsFrobeniusOrder q) := ⟨hq⟩
  have hb := hD.bicharacter_nsmul_left hGq.isFrobeniusOrder
  have hZ := SmallHopf.range_le_center hb hFr
  have := finiteType_classicalFunctions G
  have := isDomain_classicalFunctions G
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  obtain ⟨hΔ, hΔτ, hΔx⟩ := hΔ
  have hc (f) (a : moduliAlgebra D 1) : Fr.toRingHom f * a = a * Fr.toRingHom f :=
    (Subalgebra.mem_center_iff.1 (hZ ⟨f, rfl⟩) a).symm
  let _ := Fr.toRingHom.toAlgebra' hc
  have : IsScalarTower ℂ (FramedRing (ClassicalFunctions G) 1) (moduliAlgebra D 1) :=
    .of_algebraMap_eq fun c => (Fr.commutes c).symm
  have := Thickening.moduleFinite_moduliAlgebra hD hFr hc
  obtain ⟨τ, σ, n, v, X, a, b, j, hτ, hσ, hn, hv, hvτ, hvn, hX, ha, hb', hj, hjχ, hjf⟩ :=
    exists_commutingFamily F (isReductive_classicalFunctions G) hΔ hΔτ hΔx hp hpΔ
  -- the closed point
  let y : Loops 1 → Points ℂ (ClassicalFunctions G) ℂ :=
    Sum.elim (fun _ => torusPoints φ₀ τ) fun _ => n
  let ρ : Representation (ClassicalFunctions G) 1 := ⟨y, by
    simpa [commutatorProduct, commutatorElement_eq_one_iff_commute, y] using hn⟩
  let χ := framedLift y
  obtain ⟨V, _, _, _, _, π, φ, h⟩ :=
    AzumayaFibre.exists_isFibreRep hD hFr χ fun f hf => hjχ f (hp.1.2 hf)
  let e := Module.finBasis ℂ V
  let θ := (algEquivMatrix e).toAlgHom.comp π
  have hθ : Function.Surjective θ := (algEquivMatrix e).surjective.comp h.surjective
  have hθχ (f) : θ (Fr f) = algebraMap ℂ _ (χ f) :=
    (congrArg _ (h.map_frobenius f)).trans ((algEquivMatrix e).commutes _)
  have hker (r) (hr : θ r = 0) : r ∈ Ideal.map (algebraMap _ (moduliAlgebra D 1)) (RingHom.ker χ) :=
    h.mem_span r ((algEquivMatrix e).injective (hr.trans (map_zero _).symm))
  have hdim : finrank ℂ V ≠ 0 := finrank_pos.ne'
  have hM := finrank_momentQuotient_le hGq hD hFr hφ₀ (ρ := ρ) (τ := τ) rfl
    (fun i h => hτ i (congrArg Units.val h)) (v := v)
    ⟨hv, fun x => Units.ext (hvτ x), fun β hβ => (hτ β (congrArg Units.val hβ)).elim⟩ hvn
    (fun f => rfl) hdim (χ := χ) (fun f => rfl) hθχ
  -- the general point
  let H := AddMonoidAlgebra (ClassicalFunctions G) (X × X)
  have : UniqueSums X := (finBasis ℤ X).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  have : IsDomain H := NoZeroDivisors.to_isDomain _
  let L := FractionRing H
  let ι := IsScalarTower.toAlgHom ℂ H L
  have hι : Function.Injective ι := IsFractionRing.injective H L
  have hj' (f) : (ι.comp j) f = 0 ↔ f ∈ p := (map_eq_zero_iff ι hι).trans (hj f)
  have hjχ' : RingHom.ker (ι.comp j) ≤ RingHom.ker χ := fun f hf => hjχ f ((hj' f).1 hf)
  have hl := (zero_lt_one.trans hq.one_lt).ne'
  have := finite_closure_reflection (P := rootDatum G)
  obtain ⟨c₁, hc₁⟩ := exists_classFunctions_loop hb hFr hφ₀ (.inl 0)
  obtain ⟨c₂, hc₂⟩ := exists_classFunctions_loop hb hFr hφ₀ (.inr 0)
  obtain ⟨r, hrp, hr⟩ := exists_forall_mul_mem_relationIdeal F hΔ hΔτ hΔx hp hpΔ
  have hz' (c : quantumCharacterVariety D 1) : Commute (quantumCharacterVariety.mulRight z)
      (quantumCharacterVariety.mulRight c) := by
    have h1 := Subalgebra.mem_center_iff.1 hz c
    exact (mulRight_mul c z).symm.trans ((congrArg _ h1).trans (mulRight_mul z c))
  have hred : ∃ f, (ι.comp j) f ≠ 0 ∧ ∀ a, (ι.comp j) a = 0 →
      ∀ m : moduliAlgebra D 1 ⧸ momentIdeal D 1, (f * a) • m = 0 := by
    refine ⟨r, fun h => hrp ((hj' r).1 h), fun f hf m => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    change Fr (r * f) * x ∈ _
    rw [show Fr (r * f) * x = x * Fr (r * f) from hc _ x]
    exact Ideal.mul_mem_left _ x
      (IsFrobeniusMap.map_relationIdeal_le_of_bicharacter hFr hb (hr f ((hj' f).1 hf)))
  have hne (f) (hf : ∀ m : moduliAlgebra D 1 ⧸ momentIdeal D 1, f • m = 0) : (ι.comp j) f = 0 := by
    refine (hj' f).2 (mem_of_frobenius_mem_momentIdeal hGq hD hFr hS F hΔ (fun τ => (hΔτ τ).1) hΔx
      hp hpΔ ((Submodule.Quotient.mk_eq_zero _).1 ((congrArg Submodule.Quotient.mk ?_).trans
        (hf (Submodule.Quotient.mk 1)))))
    exact (mul_one (Fr f)).symm
  have key {c : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection)) →ₐ[ℂ]
      quantumCharacterVariety D 1} {s : Loops 1} {τ' : AddMonoidAlgebra ℂ Λ →ₐ[ℂ] H}
      (hc' : ∀ δ ∈ classFunctions ℂ (ClassicalFunctions G), ∀ f, f.1 = φ₀ δ →
        (c (powerInvariants _ (orderOf q) f)).1 =
          Submodule.Quotient.mk (Fr ((universalPoint (ClassicalFunctions G) 1 s).hom δ)))
      (hτ' : ∀ δ ∈ classFunctions ℂ (ClassicalFunctions G),
        j ((universalPoint (ClassicalFunctions G) 1 s).hom δ) = τ' (φ₀ δ))
      (f : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection))) :
      ∃ b, (ι.comp j) b = (ι.comp τ') f ∧
        ∀ m, mulRightHom c.toRingHom (powerInvariants _ (orderOf q) f) m = b • m := by
    have : (F.cellDatum (base G)).P.IsReduced := inferInstanceAs (rootDatum G).IsReduced
    obtain ⟨δ, hδ, hδf⟩ := (map_classFunctions (F.cellDatum (base G)) F (base G) rfl).ge f.2
    refine ⟨_, congrArg ι ((hτ' δ hδ).trans (congrArg τ' hδf)), fun m => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    refine (mulRight_mk _ x).trans ((congrArg (x • ·) (hc' δ hδ f hδf.symm)).trans ?_)
    exact congrArg Submodule.Quotient.mk (hc _ x).symm
  obtain ⟨s, t, hs, hst⟩ := exists_smul_eq_smul_of_powerInvariants (L := L)
    (W := Subgroup.closure (Set.range (rootDatum G).reflection)) hl ha hb'
    (CharacterVariety.Model.injective_of_isFrobeniusMap hFr) hdim hθ hθχ hker (hX ▸ hM)
    (j := ι.comp j) hjχ' hred hne
    (τ₁ := ι.comp (torusFamily _ τ ((AddMonoidHom.inl X X).comp a)))
    (τ₂ := ι.comp (torusFamily _ σ ((AddMonoidHom.inr X X).comp b)))
    (exists_torusFamily_mul_eq_pow_iff (H := ClassicalFunctions G) (L := L) hl τ σ a b)
    (fun w hw h => exists_pow_eq_one_of_torusFamily hGq (H := ClassicalFunctions G)
      (fun β _ => hτ β) hw fun x => hι (h x))
    (fun w hw h => exists_pow_eq_one_of_torusFamily hGq (H := ClassicalFunctions G)
      (fun β _ => hσ β) hw fun x => hι (h x))
    (f₁ := mulRightHom c₁.toRingHom) (f₂ := mulRightHom c₂.toRingHom)
    (key hc₁ fun δ hδ => (hjf δ hδ).1) (key hc₂ fun δ hδ => (hjf δ hδ).2)
    (z := quantumCharacterVariety.mulRight z) (fun f => hz' _) (fun f => hz' _)
  refine ⟨s, fun h => hs ((hj' s).2 h), t, (Submodule.Quotient.eq _).1 ?_⟩
  have h1 := hst (Submodule.Quotient.mk 1)
  rw [mulRight_mk, one_smul, ← hx] at h1
  refine Eq.trans ?_ (h1.trans ?_)
  · rfl
  · exact congrArg Submodule.Quotient.mk (mul_one (Fr t))

end StatementNotions.GenusOne

end
