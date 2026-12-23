import Canon.Lemmas.StatementNotions.GenusOne.BaseRing
import Canon.Lemmas.StatementNotions.GenusOne.EtaleCovering
import Canon.Lemmas.StatementNotions.GenusOne.GermConjugation
import Mathlib.RingTheory.RingHom.Flat

/-!
# The base ring near a commuting pair

The base ring `R` of the quantum groups of a covering group is étale over the functions on a group.
Near a commuting pair whose first member lies in the torus, `R` maps to the complete local ring `S`
of the pair.  Conjugation by the second member acts on the germs of functions on the torus by an
element of the Weyl group.

## Main results

* `StatementNotions.GenusOne.injective_of_forall_expandInvariants`: the germs inject into `R`.
* `StatementNotions.GenusOne.exists_baseMap`: the map from `R` to `S`.
-/

open AffineGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety IsLocalRing
open Multiplicative QuantumGroup SatakeCategory ShortProofs StatementNotions.CommutingPairs
open TensorProduct FurtherNotions.QuantumGroup.ReductiveDatum
open HopfAlgebra hiding Points universalPoint

noncomputable section

namespace StatementNotions.GenusOne

/-- The functions on the pairs of points are flat over those on the first point. -/
theorem flat_universalPoint {H : Type*} [CommRing H] [HopfAlgebra ℂ H] :
    (universalPoint H 1 (.inl 0)).hom.toRingHom.Flat := by
  let ρ : Loops 1 → Points ℂ H (H ⊗[ℂ] H) :=
    Sum.elim (fun _ => .of Algebra.TensorProduct.includeLeft)
      fun _ => .of Algebra.TensorProduct.includeRight
  let b : H ⊗[ℂ] H →ₐ[ℂ] FramedRing H 1 := Algebra.TensorProduct.lift
    (universalPoint H 1 (.inl 0)).hom (universalPoint H 1 (.inr 0)).hom fun _ _ => .all _ _
  have hρ (i) : (framedLift ρ).comp (universalPoint H 1 i).hom = (ρ i).hom :=
    congrArg Points.hom (map_framedLift_universalPoint ρ i)
  have h1 : (framedLift ρ).comp b = .id ℂ _ := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun a => ?_) (AlgHom.ext fun a => ?_)
    · simpa [b, ρ] using DFunLike.congr_fun (hρ (.inl 0)) a
    · simpa [b, ρ] using DFunLike.congr_fun (hρ (.inr 0)) a
  have h2 : b.comp (framedLift ρ) = .id ℂ _ := by
    refine PiTensorProduct.algHom_ext fun i => AlgHom.ext fun a => ?_
    have h3 : framedLift ρ ((universalPoint H 1 i).hom a) = (ρ i).hom a :=
      DFunLike.congr_fun (hρ i) a
    refine (congrArg b h3).trans ?_
    match i with
    | .inl 0 => simp [ρ, b, universalPoint]
    | .inr 0 => simp [ρ, b, universalPoint]
  let e : H ⊗[ℂ] H ≃ₐ[ℂ] FramedRing H 1 := .ofAlgHom b (framedLift ρ) h2 h1
  have h3 : (universalPoint H 1 (.inl 0)).hom.toRingHom =
      (e : H ⊗[ℂ] H →+* FramedRing H 1).comp (algebraMap H (H ⊗[ℂ] H)) := by
    ext a
    simp [e, b]
  rw [h3]
  refine RingHom.Flat.comp ?_ (.of_bijective e.bijective)
  exact RingHom.flat_algebraMap_iff.2 inferInstance

/-- A map of an étale algebra to a complete local ring over the same point. -/
theorem exists_flat_algHom_comp_eq {k O R S : Type*} [Field k] [CommRing O] [CommRing R]
    [CommRing S] [Algebra k O] [Algebra k R] [Algebra k S] [IsLocalRing S]
    [IsAdicComplete (maximalIdeal S) S] {y : O →ₐ[k] R} (hy : y.toRingHom.FormallyEtale)
    (hy' : y.toRingHom.EssFiniteType) {x : O →ₐ[k] S} (hx : x.toRingHom.Flat) {π : R →ₐ[k] k}
    {ε : S →ₐ[k] k} (h : ∀ a, ε (x a) = π (y a)) :
    ∃ F : R →ₐ[k] S, (∀ a, F (y a) = x a) ∧ (∀ r, ε (F r) = π r) ∧ F.toRingHom.Flat := by
  obtain ⟨F, ⟨hF, hF'⟩, -⟩ := existsUnique_algHom_comp_eq hy h
  refine ⟨F, DFunLike.congr_fun hF, DFunLike.congr_fun hF', ?_⟩
  algebraize [y.toRingHom, x.toRingHom, F.toRingHom]
  have : IsScalarTower O R S := .of_algebraMap_eq fun a => (DFunLike.congr_fun hF a).symm
  exact Algebra.FormallyUnramified.flat_of_restrictScalars O R S

/-- **Maps of unramified flat algebras** `B` over a domain `A` are injective if they are so on
`A`. -/
theorem injective_of_formallyUnramified {A B R : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [CommRing R] [Algebra A B] [Module.Flat A B] [Algebra.FormallyUnramified A B]
    [Algebra.EssFiniteType A B] {κ : B →+* R} (h : ∀ a, κ (algebraMap A B a) = 0 → a = 0) :
    Function.Injective κ := by
  let K := FractionRing A
  let g : B →ₐ[A] K ⊗[A] B := Algebra.TensorProduct.includeRight
  have hg : Function.Injective g :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective A K)
  have : Module.Finite K (K ⊗[A] B) := Algebra.FormallyUnramified.finite_of_free K _
  refine (injective_iff_map_eq_zero κ).2 fun b hb => ?_
  by_contra hb0
  have h1 : IsAlgebraic K (g b) := (Algebra.IsIntegral.isIntegral (g b)).isAlgebraic
  have h2 : IsAlgebraic A b :=
    (isAlgebraic_algHom_iff g hg).1 ((IsFractionRing.isAlgebraic_iff A K _).2 h1)
  exact Ideal.comap_ne_bot_of_algebraic_mem hb0 (I := RingHom.ker κ) hb h2
    ((Submodule.eq_bot_iff _).2 fun a ha => h a ha)

/-- **Maps of the germs at a point of a torus** are injective if they are so on the invariant
functions. -/
theorem injective_of_forall_expandInvariants {k Λ R : Type*} [Field k] [CharZero k] [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Finite W]
    {s : Multiplicative Λ →* kˣ} {m : ℕ} (hm : m ≠ 0) [CommRing R] {κ : stableGerms W s →+* R}
    (h : ∀ f : torusInvariants k W, κ (expandInvariants W s m f) = 0 → f = 0) :
    Function.Injective κ := by
  let _ : Algebra (torusInvariants k W) (stableGerms W s) :=
    (expandInvariants W s m).toRingHom.toAlgebra
  obtain ⟨_, _, _⟩ := etale_stableGerms W s hm fun f => rfl
  have := torusGerm.isDomain_addMonoidAlgebra (k := k) (Λ := Λ)
  exact injective_of_formallyUnramified h

/-- The values of functions at a point of a torus. -/
theorem torusValue_torusCharacter {M : Type} [AddCommGroup M]
    (σ : Points ℂ (AddMonoidAlgebra ℂ M) ℂ) : torusValue (torusCharacter σ) = σ.hom :=
  AddMonoidAlgebra.algHom_ext (fun _ => (torusValue_single _ _ _).trans (one_mul _))
    (Subsingleton.elim _ _)

variable {I : Type} [Fintype I] [DecidableEq I] {Λ M : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {G : ReductiveDatum I Λ} {G' : ReductiveDatum I M}

/-- **The base ring maps to the complete local ring of a commuting pair.** -/
theorem exists_baseMap (hC : G'.cartan = G.cartan) {g : Λ →+ M}
    (hroot : ∀ i, g (G.root i) = G'.root i) (hcoroot : ∀ i x, G'.coroot i (g x) = G.coroot i x)
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}
    {φ' : ClassicalFunctions G' →ₐc[ℂ] AddMonoidAlgebra ℂ M} (hφ' : IsWeightTorus G' φ')
    {ι : ClassicalFunctions G →ₐc[ℂ] ClassicalFunctions G'}
    (hφι : ∀ a, φ' (ι a) = AddMonoidAlgebra.mapDomain g (φ₀ a))
    (hfin : (ι : ClassicalFunctions G →+* ClassicalFunctions G').Finite)
    (het : (ι : ClassicalFunctions G →+* ClassicalFunctions G').Etale)
    {W : Subgroup (M ≃ₗ[ℤ] M)} (hW : W = Subgroup.closure (Set.range (rootDatum G').reflection))
    -- the pair
    {χ : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ} {τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ}
    (hτ : (universalPoint (ClassicalFunctions G) 1 (.inl 0)).map χ = torusPoints φ₀ τ)
    {s : Multiplicative M →* ℂˣ}
    (hs : s.comp (AddMonoidHom.toMultiplicative g) = torusCharacter τ) {v : Λ ≃ₗ[ℤ] Λ}
    (hvs : ∀ x, torusCharacter τ (ofAdd (v x)) = torusCharacter τ (ofAdd x))
    (hvχ : ∀ l : Λ →+ ℂ, PointDerivation.adjoint
      ((universalPoint (ClassicalFunctions G) 1 (.inr 0)).map χ).hom (torusLie φ₀ l) =
        torusLie φ₀ (l.comp (v : Λ →+ Λ)))
    {v' : M ≃ₗ[ℤ] M} (hv'W : v' ∈ W) (hv' : ∀ x, v' (g x) = g (v x))
    -- the base ring
    {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℂ R] [Algebra (ClassicalFunctions G') R]
    [IsScalarTower ℂ (ClassicalFunctions G') R] [Algebra.FormallyEtale (ClassicalFunctions G') R]
    [Algebra.EssFiniteType (ClassicalFunctions G') R] [Algebra (stableGerms W s) R]
    [IsLocalHom (algebraMap (stableGerms W s) R)] {π : R →ₐ[ℂ] ℂ} [IsLocalHom π]
    (hπ : ∀ a, π (algebraMap (ClassicalFunctions G') R a) = torusValue s (φ' a)) {m : ℕ}
    (hm : m ≠ 0)
    (hκ : ∀ f : torusInvariants ℂ W, ∀ a ∈ classFunctions ℂ (ClassicalFunctions G'), φ' a = f →
      algebraMap (stableGerms W s) R (expandInvariants W s m f) =
        algebraMap (ClassicalFunctions G') R a)
    -- the complete local ring
    {S : Type} [CommRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S] [Algebra ℂ S]
    [Algebra (FramedRing (ClassicalFunctions G) 1) S]
    [IsScalarTower ℂ (FramedRing (ClassicalFunctions G) 1) S]
    [Module.Flat (FramedRing (ClassicalFunctions G) 1) S] {ε : S →ₐ[ℂ] ℂ}
    (hε : ∀ f, ε (algebraMap _ S f) = χ f) {x y u : Points ℂ (ClassicalFunctions G) S}
    (hx : x = (universalPoint _ 1 (.inl 0)).map (IsScalarTower.toAlgHom ℂ _ _))
    (hy : y = (universalPoint _ 1 (.inr 0)).map (IsScalarTower.toAlgHom ℂ _ _))
    (hu : ∀ a, u.hom a - algebraMap ℂ S (Coalgebra.counit a) ∈ maximalIdeal S) {ψ : S ≃ₐ[ℂ] S}
    (hψ : x.map ψ.toAlgHom = (u * y) * x * (u * y)⁻¹) :
    Function.Injective (algebraMap (stableGerms W s) R) ∧
      ∃ F : R →ₐ[ℂ] S, (∀ a, F (algebraMap _ R (ι a)) = x.hom a) ∧ (∀ r, ε (F r) = π r) ∧
        F.toRingHom.Flat ∧
        ∀ b b' : stableGerms W s, (b' : torusGerm ℂ M) = v' • (b : torusGerm ℂ M) →
          ψ (F (algebraMap _ R b)) = F (algebraMap _ R b') := by
  have := GoodLocus.finiteType_classicalFunctions G'
  have := GoodLocus.isDomain_classicalFunctions G
  have := GoodLocus.isDomain_classicalFunctions G'
  have : IsNoetherianRing (ClassicalFunctions G') := Algebra.FiniteType.isNoetherianRing ℂ _
  have : Finite G'.cartan.roots := G'.isFiniteType.finite_roots
  have : Finite W := hW ▸ finite_closure_reflection
  have : Module.Flat (ClassicalFunctions G') R := Algebra.FormallySmooth.flat_of_essFiniteType _ R
  refine ⟨injective_of_forall_expandInvariants hm fun f hf => ?_, ?_⟩
  · obtain ⟨a, ha, haf⟩ := (hφ'.map_classFunctions hW).ge f.2
    rw [hκ f a ha haf, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ R)] at hf
    exact Subtype.ext (haf.symm.trans ((congrArg φ' hf).trans (map_zero φ')))
  -- the map
  algebraize [(ι : ClassicalFunctions G →+* ClassicalFunctions G')]
  have : IsScalarTower ℂ (ClassicalFunctions G) (ClassicalFunctions G') :=
    .of_algebraMap_eq fun c => ((ι : ClassicalFunctions G →ₐ[ℂ] ClassicalFunctions G').commutes
      c).symm
  let y₀ : ClassicalFunctions G →ₐ[ℂ] R := (IsScalarTower.toAlgHom ℂ (ClassicalFunctions G') R).comp
    (ι : ClassicalFunctions G →ₐ[ℂ] ClassicalFunctions G')
  let _ : Algebra (ClassicalFunctions G) R := y₀.toRingHom.toAlgebra
  have : IsScalarTower (ClassicalFunctions G) (ClassicalFunctions G') R :=
    .of_algebraMap_eq fun _ => rfl
  have hxf : x.hom.toRingHom.Flat := by
    rw [hx]
    exact (flat_universalPoint (H := ClassicalFunctions G)).comp
      (RingHom.flat_algebraMap_iff.2 inferInstance)
  have hxπ (a) : ε (x.hom a) = π (y₀ a) := by
    rw [hx]
    refine (hε _).trans ((DFunLike.congr_fun (congrArg Points.hom hτ) a).trans ?_)
    refine Eq.trans ?_ (hπ (ι a)).symm
    rw [hφι, torusValue_mapDomain (f := g) fun x => DFunLike.congr_fun hs (ofAdd x),
      torusValue_torusCharacter]
    rfl
  obtain ⟨F, hF, hF', hFf⟩ := exists_flat_algHom_comp_eq (y := y₀)
    (Algebra.FormallyEtale.comp (ClassicalFunctions G) (ClassicalFunctions G') R)
    (Algebra.EssFiniteType.comp (ClassicalFunctions G) (ClassicalFunctions G') R) hxf hxπ
  refine ⟨F, hF, hF', hFf, fun b b' hb => ?_⟩
  -- the germs
  have hεm : RingHom.ker ε = maximalIdeal S :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ε fun a => ⟨algebraMap ℂ S a, by simp⟩)
  have hsub (a : S) (c : ℂ) : a - algebraMap ℂ S c ∈ maximalIdeal S ↔ ε a = c := by
    rw [← hεm, RingHom.mem_ker, map_sub, sub_eq_zero, AlgHom.commutes,
      Algebra.algebraMap_self_apply]
  obtain ⟨σ, rfl⟩ : ∃ σ, torusCharacter σ = s := ⟨.of (torusValue s), MonoidHom.ext fun x =>
    Units.ext ((torusValue_single _ _ _).trans (one_mul _))⟩
  have hu' : u.map ε = 1 := Points.ext fun a => ((hsub _ _).1 (hu a)).trans (by simp)
  have hy' : (u * y).map ε = (universalPoint (ClassicalFunctions G) 1 (.inr 0)).map χ := by
    rw [map_mul, hu', one_mul, hy]
    exact Points.ext fun a => hε _
  refine apply_germ_eq (FaithfulSMul.algebraMap_injective _ _) (fun _ => rfl) hφι
    (fun _ => hφ'.eq_zero_of_mem_classFunctions) (hφ'.map_classFunctions hW) (fun w hw =>
      (exists_forall_apply_eq_of_covering hC hroot hcoroot (c := 1) (by
        rwa [pointWeylGroup_one, ← hW])).2) hv'W hv' hvχ (s := σ) (fun x => ?_)
    (J := maximalIdeal S) (x := .of (F.comp (IsScalarTower.toAlgHom ℂ _ R))) (fun a => ?_)
    (g := u * y) (fun a => ?_) (ψ := ψ) (fun a ha => ?_) (fun a => ?_) hm
    (h := (F : R →+* S).comp (algebraMap (stableGerms W (torusCharacter σ)) R)) (fun b hb => ?_)
    (fun f a ha haf => congrArg F (hκ f a ha haf)) hb
  · exact congrArg Units.val ((DFunLike.congr_fun hs (ofAdd (v x))).trans
      ((hvs x).trans (DFunLike.congr_fun hs (ofAdd x)).symm))
  · refine (hsub _ _).2 ((hF' _).trans ((hπ a).trans ?_))
    rw [torusValue_torusCharacter]
    rfl
  · exact (hsub _ _).2 (congrArg (fun p => p.hom a) hy')
  · rw [mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
    exact fun h => ha ((isUnit_map_iff ψ a).1 h)
  · have h1 : Points.of ((F.comp (IsScalarTower.toAlgHom ℂ (ClassicalFunctions G') R)).comp
        (ι : ClassicalFunctions G →ₐ[ℂ] ClassicalFunctions G')) = x := Points.ext hF
    exact (congrArg ψ (hF a)).trans ((congrArg (fun p => p.hom a) hψ).trans (by rw [← h1]; rfl))
  · rw [← hεm, RingHom.mem_ker]
    refine (hF' _).trans (by_contra fun h => hb ?_)
    exact isUnit_of_map_unit (algebraMap (stableGerms W (torusCharacter σ)) R) _
      (isUnit_of_map_unit π _ (isUnit_iff_ne_zero.2 h))

end StatementNotions.GenusOne

end
