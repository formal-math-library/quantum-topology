/-
The twist near a commuting pair on the blocks of the quantum group of a covering group.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeBaseChange
import Canon.Lemmas.StatementNotions.GenusOne.AdditiveFunctions
import Canon.Lemmas.StatementNotions.GenusOne.BlockPermutation
import Canon.Lemmas.StatementNotions.GenusOne.CoveringRep
import Canon.Lemmas.StatementNotions.GenusOne.CoveringWeyl
import Canon.Lemmas.StatementNotions.GenusOne.LatticeBlocks
import Canon.Lemmas.StatementNotions.GenusOne.PairTwist
import Canon.Lemmas.StatementNotions.GenusOne.PowerCentre

/-!
# The twist near a commuting pair on the blocks

Let `S` be a complete local ring of functions near a commuting pair, and `U` the quantum group of a
covering group at a root of unity.  Over `S` there is a twist `θ` of `U`.  It permutes the blocks of
`U` over a point of the torus, and torsion modulo the moment ideal is seen in the twisted cocentres
of the blocks that it fixes.

## Main results

* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.exists_twist_covering`: the twist of `U`.
* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.exists_twist_blocks`: the twist on the blocks.
-/

open AffineGroup IsLocalRing Module Multiplicative QuantumGroup TensorProduct
open ChainFactorization ClassicalCharacterVariety FurtherTheory.CharacterVariety
open ShortProofs ShortProofs.GoodLocus StatementNotions.SmallHopf
open FurtherNotions.QuantumGroup.ReductiveDatum (rootDatum)
open Uq (latticeSpecialization)

noncomputable section

namespace StatementNotions.GenusOne

attribute [local instance] TensorProduct.Algebra.module

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- Values on the invariant functions of a covering group whose characters are weights of the
group. -/
theorem mem_span_of_mem_range_mapDomain {M : Type*} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] {G' : ReductiveDatum I M} (hC : G'.cartan = G.cartan)
    {f : Λ →+ M} (hf : Function.Injective f) (hroot : ∀ i, f (G.root i) = G'.root i)
    (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x) {W : Subgroup (M ≃ₗ[ℤ] M)}
    (hW : W = Subgroup.closure (Set.range (rootDatum G').reflection)) {B : Type*} [AddCommGroup B]
    [Module ℂ B] {h : torusInvariants ℂ W →ₗ[ℂ] B} {c : FreeLusztigRep G ℂ q → B}
    (hh : ∀ V (b : torusInvariants ℂ W),
      (b : AddMonoidAlgebra ℂ M) = AddMonoidAlgebra.mapDomain f (repCharacter V) → h b = c V)
    {b : torusInvariants ℂ W}
    (hb : b.1 ∈ (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ f.range.subtype).range) :
    h b ∈ Submodule.span ℂ (Set.range c) := by
  obtain ⟨a', ha'⟩ := hb
  let g (y : f.range) : Λ := y.2.choose
  let a := AddMonoidAlgebra.mapDomain g a'
  have h1 : AddMonoidAlgebra.mapDomain f a = b.1 :=
    (DFunLike.congr_fun (AddMonoidAlgebra.mapDomainLinearMap_comp (R := ℂ) (S := ℂ) g f)
      a').symm.trans ((congrArg (AddMonoidAlgebra.mapDomain · a')
        (funext fun y : f.range => y.2.choose_spec)).trans ha')
  have h2 (x) : a.coeff x = b.1.coeff (f x) := by
    rw [← h1]
    exact (Finsupp.mapDomain_apply hf _ x).symm
  have h3 : a ∈ torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection)) := by
    intro w hw
    rw [← pointWeylGroup_one] at hw
    obtain ⟨w', hw', h3⟩ := exists_covering_forall_apply_eq hC hroot hcoroot (c := 1) hw
    rw [pointWeylGroup_one, ← hW] at hw'
    ext x
    have h4 := congrArg (fun b : AddMonoidAlgebra ℂ M => b.coeff (f x)) (b.2 w' hw')
    rw [AddMonoidAlgebra.coeff_domCongr] at h4 ⊢
    rw [h2, h2, ← h4]
    refine congrArg _ (w'.injective ?_)
    refine (h3 _).trans ((congrArg f (w.apply_symm_apply x)).trans (w'.apply_symm_apply _).symm)
  have h4 : Submodule.span ℂ (Set.range (repCharacter (G := G) (q := q))) ≤
      (((Submodule.span ℂ (Set.range c)).comap h).map (torusInvariants ℂ W).val.toLinearMap).comap
        (AddMonoidAlgebra.mapDomainLinearMap ℂ ℂ f) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨V, rfl⟩
    refine ⟨⟨AddMonoidAlgebra.mapDomain f (repCharacter V), ?_⟩,
      Submodule.subset_span ⟨V, (hh V _ rfl).symm⟩, rfl⟩
    rw [← repCharacter_coveringRep hC hroot hcoroot hf, hW]
    exact repCharacter_mem_torusInvariants _
  obtain ⟨b', hb', h5⟩ := h4 (mem_span_repCharacter q (mem_torusInvariants_iff.1 h3))
  rwa [← show b' = b from Subtype.ext (h5.trans h1)]

variable [hq : Fact (G.IsFrobeniusOrder q)] {D : RibbonDatum G ℂ q}
  {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1} {P : HalfRMatrix G q}
  {j₀ : ClassicalFunctions G →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q}

/-- **The twist near a commuting pair on the quantum group of a covering group.**  Here `M` are the
weights of the covering group, `Z` is the `l`-centre of its quantum group, and `R` is a ring over it
that maps to the local ring `S` of the pair. -/
theorem HalfRMatrix.IsRMatrix.exists_twist_covering (hP : P.IsRMatrix)
    (hR : IsRMatrixLeg D (fun V => weightAction D V.obj) P.lowerMatrix P.upperMatrix)
    (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D 1 Fr)
    (hc : ∀ f a, Fr.toRingHom f * a = a * Fr.toRingHom f)
    -- the commuting pair
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ₀ : IsWeightTorus G φ₀)
    {χ : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ}
    (hχ : relationIdeal (ClassicalFunctions G) 1 ≤ RingHom.ker χ) {t : Multiplicative Λ →* ℂˣ}
    (ht : ∀ f x, φ₀ f = AddMonoidAlgebra.single x 1 →
      χ ((universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom f) = ((t (.ofAdd x))⁻¹ ^ 2 : ℂˣ))
    -- the local ring
    {S : Type} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Algebra ℂ S] [Algebra (FramedRing (ClassicalFunctions G) 1) S]
    [IsScalarTower ℂ (FramedRing (ClassicalFunctions G) 1) S]
    [Module.Flat (FramedRing (ClassicalFunctions G) 1) S] {ε : S →ₐ[ℂ] ℂ}
    (hε : ∀ f, ε (algebraMap _ S f) = χ f)
    -- the twist of the local ring
    {x y u : Points ℂ (ClassicalFunctions G) S}
    (hx : x = (universalPoint _ 1 (.inl 0)).map (IsScalarTower.toAlgHom ℂ _ _))
    (hy : y = (universalPoint _ 1 (.inr 0)).map (IsScalarTower.toAlgHom ℂ _ _))
    (hu : IsLowerFactor (maximalIdeal S) (x * y * x⁻¹ * y⁻¹) u) {ψ : S ≃ₐ[ℂ] S}
    (hψ : x.map ψ.toAlgHom = (u * y) * x * (u * y)⁻¹)
    (hJ : ∀ s, ψ s - s ∈ Ideal.span (Set.range fun f => ψ (x.hom f) - x.hom f))
    (hj₀ : P.IsClassicalMap hq.1 j₀) (hj₀' : Function.Injective j₀)
    -- the covering group
    {M : Type} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] {C' : CartanDatum I}
    (hC : C' = G.cartan) (hC' : C'.IsFiniteType) {C : LatticeDatum C' M} {f : Λ →+ M}
    (hf : Function.Injective f) (hroot : ∀ i, f (G.weightDatum.root i) = C.root i)
    (hpair : ∀ i x, C.pairing i (f x) = G.weightDatum.pairing i x) {N : ℕ}
    (hN : N.Coprime (orderOf q)) (hM : ∀ y, N • y ∈ f.range)
    {ι : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] latticeSpecialization ℂ C q}
    (hιE : ∀ i, ι (latticeSpecialization.E ℂ _ q i) = latticeSpecialization.E ℂ _ q i)
    (hιF : ∀ i, ι (latticeSpecialization.F ℂ _ q i) = latticeSpecialization.F ℂ _ q i)
    (hιK : ∀ x, ι (latticeSpecialization.K ℂ _ q x) = latticeSpecialization.K ℂ _ q (f x))
    -- the `l`-centre and the base ring
    {w : List I} (hw : C'.IsLongestWord w) (hg : Uq.IsGoodValue C' q) {Z : Type}
    [CommRing Z] [Algebra ℂ Z] [Algebra Z (latticeSpecialization ℂ C q)]
    [IsScalarTower ℂ Z (latticeSpecialization ℂ C q)]
    (hZ : Function.Injective (algebraMap Z (latticeSpecialization ℂ C q)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization ℂ C q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        latticeSpecialization.monomial C hC' hg hw (orderOf q • p)))
    {R : Type} [CommRing R] [Algebra ℂ R] [Algebra Z R] [IsScalarTower ℂ Z R] [Algebra R S]
    [IsScalarTower ℂ R S]
    (hix : ∀ z a, algebraMap Z (latticeSpecialization ℂ C q) z = ι (j₀ a) →
      algebraMap R S (algebraMap Z R z) = x.hom a)
    (hit : ∀ z y, algebraMap Z (latticeSpecialization ℂ C q) z =
      latticeSpecialization.K ℂ _ q (orderOf q • f y) →
        ε (algebraMap R S (algebraMap Z R z)) = t (.ofAdd y)) :
    letI := Fr.toRingHom.toAlgebra' hc
    ∃ (n : ℕ) (e : moduliAlgebra D 1 →ₐ[FramedRing (ClassicalFunctions G) 1] End S (Fin n → S))
      (p : Dual S (Fin n → S))
      (l : S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ C q) →ₐ[S] End S (Fin n → S))
      (i τ : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ]
        S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ C q))
      (θ : S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ C q) ≃+*
        S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ C q)), 0 < n ∧ IsBaseChange S e.toLinearMap ∧
      (Function.Bijective fun f => p ∘ₗ l f) ∧ (∀ s, θ (s ⊗ₜ 1) = ψ s ⊗ₜ 1) ∧
      (∀ u, i u = 1 ⊗ₜ (1 ⊗ₜ ι u)) ∧ (∀ u, θ (i u) = τ u) ∧
      (∀ f, p ∘ₗ l f ∈ dualSpan e (momentIdeal D 1) ↔
        f ∈ twistedCommutators S (θ : S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ C q) →+* _)) ∧
      -- torsion modulo the moment ideal
      (∀ g x, (∀ m : S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ C q), algebraMap _ S g • m ∈
        twistedCommutators S (θ : S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ C q) →+* _) →
          m ∈ twistedCommutators S (θ : S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ C q) →+* _)) →
        Fr g * x ∈ momentIdeal D 1 → ∃ s, χ s ≠ 0 ∧ Fr s * x ∈ momentIdeal D 1) ∧
      -- the class functions
      (∀ V, τ (entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V)) =
        i (entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V))) ∧
      -- the other loop
      ∀ (V : FreeLusztigRep G ℂ q) (Δ : S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ C q) →ₐ[ℂ]
          End ℂ V.obj.V ⊗[ℂ] (S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ C q))),
        (∀ s, Δ (s ⊗ₜ 1) = 1 ⊗ₜ (s ⊗ₜ 1)) →
        (∀ u, Δ (i u) = secondLeg _ i (firstLeg (weightAction D V.obj) u)) →
        ∃ Θ : (End ℂ V.obj.V ⊗[ℂ] (S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ C q)))ˣ,
          (∀ u, Θ * Δ (τ u) = secondLeg _ τ (firstLeg (weightAction D V.obj) u) * Θ) ∧
          Θ * secondLeg _ i (P.matrix V) = secondLeg _ τ (P.matrix V) * Θ := by
  subst hC
  obtain rfl : ι = latticeSpecialization.map f hroot hpair := by
    refine AlgHom.ext_of_adjoin_eq_top (latticeSpecialization.adjoin_eq_top) ?_
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨x, rfl⟩)
    · rw [hιE, latticeSpecialization.map_E]
    · rw [hιF, latticeSpecialization.map_F]
    · rw [hιK, latticeSpecialization.map_K]
  have hζ : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)
  have hCinj : Function.Injective (Uq.rootSum C) := by
    rw [← Uq.comp_rootSum hroot]
    exact hf.comp (injective_rootSum_weightDatum G)
  obtain ⟨Z₀, _, _, _, _, hZ₀, hZ₀'⟩ := latticeSpecialization.exists_powerCentre G.isFiniteType
    hq.1.one_lt hq.1.odd hq.1.coprime hζ hg hw (injective_rootSum_weightDatum G)
  obtain ⟨φ, hφ⟩ := latticeSpecialization.exists_ringHom_map G.isFiniteType hg hw hroot hpair
    hZ₀' hZ hZ'
  have hφc (c : ℂ) : φ (algebraMap ℂ Z₀ c) = algebraMap ℂ Z c := hZ (by
    rw [hφ, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, AlgHom.commutes])
  let : Algebra Z₀ Z := φ.toAlgebra
  let : Algebra Z₀ R := ((algebraMap Z R).comp φ).toAlgebra
  let : Algebra Z₀ S := ((algebraMap R S).comp (algebraMap Z₀ R)).toAlgebra
  let : Algebra Z₀ (latticeSpecialization ℂ C q) := Algebra.compHom _ φ
  have : IsScalarTower Z₀ Z (latticeSpecialization ℂ C q) := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Z₀ Z R := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Z₀ R S := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℂ Z₀ R := .of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply ℂ Z R c).trans (congrArg _ (hφc c).symm)
  have : IsScalarTower ℂ Z₀ S := .of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply ℂ R S c).trans
      (congrArg _ (IsScalarTower.algebraMap_apply ℂ Z₀ R c))
  have hrange : (IsScalarTower.toAlgHom ℂ Z₀
      (latticeSpecialization ℂ G.weightDatum q)).range = powerPart G q := by
    refine Subalgebra.toSubmodule.injective ?_
    rw [toSubmodule_powerPart hq.1 hw hg]
    exact Submodule.ext hZ₀'
  have : Module.Finite Z₀ (latticeSpecialization ℂ G.weightDatum q) :=
    (latticeSpecialization.free_and_finite_and_finrank G.isFiniteType hq.1.one_lt hq.1.odd
      hq.1.coprime hζ hg hw (injective_rootSum_weightDatum G) hZ₀ hZ₀').2.1
  let jM : latticeSpecialization ℂ G.weightDatum q →ₐ[Z₀] latticeSpecialization ℂ C q :=
    ⟨(latticeSpecialization.map f hroot hpair).toRingHom, fun z => (hφ z).symm⟩
  let j : latticeSpecialization ℂ G.weightDatum q →ₐ[Z₀] R ⊗[Z] latticeSpecialization ℂ C q :=
    (Algebra.TensorProduct.includeRight.restrictScalars Z₀).comp jM
  have h1 : IsBaseChange Z jM.toLinearMap :=
    latticeSpecialization.isBaseChange_map G.isFiniteType hq.1.one_lt hq.1.odd hq.1.coprime hζ
      hg hw hCinj hf hroot hpair hN hM hZ₀ hZ₀' hZ hZ' fun _ => rfl
  have h2 := h1.comp (TensorProduct.isBaseChange Z (latticeSpecialization ℂ C q) R)
  have h3 : j.toLinearMap = (TensorProduct.mk Z R (latticeSpecialization ℂ C q)
      1).restrictScalars Z₀ ∘ₗ jM.toLinearMap := LinearMap.ext fun _ => rfl
  have hj : IsBaseChange R j.toLinearMap := by
    rw [h3]
    exact h2
  have hi₀ (a) : ∃ z, algebraMap Z₀ (latticeSpecialization ℂ G.weightDatum q) z = j₀ a :=
    hrange.ge (hj₀.mem a).1
  choose i₀ hi₀ using hi₀
  let i : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ]
      S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ C q) :=
    (Algebra.TensorProduct.includeRight.restrictScalars ℂ).comp (j.restrictScalars ℂ)
  obtain ⟨n, e, p, l, τ, θ, hn, he, hp, hθψ, hθ, hI, hV, hΘ⟩ := hP.exists_twist hR hD hFr hc
    hφ₀ hχ ht hε hx hy hu hψ hJ hZ₀ hrange hj₀ hj₀' hi₀ hj (i := i) (fun _ => rfl)
    (fun a => hix _ _ ((hφ _).trans (congrArg _ (hi₀ a)))) (fun z y hz => hit _ _ (by
      rw [hφ, hz, latticeSpecialization.map_K, map_nsmul]))
  refine ⟨n, e, p, l, i, τ, θ, hn, he, hp, hθψ, fun _ => rfl, hθ, hI, fun g x hg hx => ?_, hV, hΘ⟩
  refine exists_mul_mem_of_twistedCommutators hc (fun a ha => ?_) hp.2 hg he hI hx
  rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
  exact fun h => (h.map ε).ne_zero ((hε a).trans ha)

/-- **The twist near a commuting pair on the blocks of the quantum group of a covering group.**  The
blocks over the point `s` of the torus belong to the points `c i`.  The twist induces automorphisms
`η i` of the blocks whose point `v` fixes, and torsion modulo the moment ideal is seen on these
blocks. -/
theorem HalfRMatrix.IsRMatrix.exists_twist_blocks (hP : P.IsRMatrix)
    (hR : IsRMatrixLeg D (fun V => weightAction D V.obj) P.lowerMatrix P.upperMatrix)
    (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D 1 Fr)
    (hc : ∀ f a, Fr.toRingHom f * a = a * Fr.toRingHom f)
    -- the commuting pair
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ₀ : IsWeightTorus G φ₀)
    {χ : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ}
    (hχ : relationIdeal (ClassicalFunctions G) 1 ≤ RingHom.ker χ) {t : Multiplicative Λ →* ℂˣ}
    (ht : ∀ f x, φ₀ f = AddMonoidAlgebra.single x 1 →
      χ ((universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom f) = ((t (.ofAdd x))⁻¹ ^ 2 : ℂˣ))
    -- the local ring
    {S : Type} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [Algebra ℂ S] [Algebra (FramedRing (ClassicalFunctions G) 1) S]
    [IsScalarTower ℂ (FramedRing (ClassicalFunctions G) 1) S]
    [Module.Flat (FramedRing (ClassicalFunctions G) 1) S] {ε : S →ₐ[ℂ] ℂ}
    (hε : ∀ f, ε (algebraMap _ S f) = χ f)
    -- the twist of the local ring
    {x y u : Points ℂ (ClassicalFunctions G) S}
    (hx : x = (universalPoint _ 1 (.inl 0)).map (IsScalarTower.toAlgHom ℂ _ _))
    (hy : y = (universalPoint _ 1 (.inr 0)).map (IsScalarTower.toAlgHom ℂ _ _))
    (hu : IsLowerFactor (maximalIdeal S) (x * y * x⁻¹ * y⁻¹) u) {ψ : S ≃ₐ[ℂ] S}
    (hψ : x.map ψ.toAlgHom = (u * y) * x * (u * y)⁻¹)
    (hJ : ∀ s, ψ s - s ∈ Ideal.span (Set.range fun f => ψ (x.hom f) - x.hom f))
    (hj₀ : P.IsClassicalMap hq.1 j₀) (hj₀' : Function.Injective j₀)
    -- the covering group
    {M : Type} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] {G' : ReductiveDatum I M}
    (hC : G'.cartan = G.cartan) {f : Λ →+ M} (hf : Function.Injective f)
    (hroot : ∀ i, f (G.root i) = G'.root i) (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x)
    {N : ℕ} (hN : N.Coprime (orderOf q)) (hM : ∀ y, N • y ∈ f.range)
    {ι : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] latticeSpecialization ℂ G'.weightDatum q}
    (hιE : ∀ i, ι (latticeSpecialization.E ℂ _ q i) = latticeSpecialization.E ℂ _ q i)
    (hιF : ∀ i, ι (latticeSpecialization.F ℂ _ q i) = latticeSpecialization.F ℂ _ q i)
    (hιK : ∀ x, ι (latticeSpecialization.K ℂ _ q x) = latticeSpecialization.K ℂ _ q (f x))
    -- the `l`-centre and the base ring
    {w : List I} (hw : G'.cartan.IsLongestWord w) (hg : Uq.IsGoodValue G'.cartan q) {Z : Type}
    [CommRing Z] [Algebra ℂ Z] [Algebra Z (latticeSpecialization ℂ G'.weightDatum q)]
    [IsScalarTower ℂ Z (latticeSpecialization ℂ G'.weightDatum q)]
    (hZ : Function.Injective (algebraMap Z (latticeSpecialization ℂ G'.weightDatum q)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization ℂ G'.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        latticeSpecialization.monomial G'.weightDatum G'.isFiniteType hg hw (orderOf q • p)))
    {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra Z R] [IsScalarTower ℂ Z R]
    [Module.Flat Z R] [Algebra.FormallyUnramified Z R] [Algebra.EssFiniteType Z R] [Algebra R S]
    [IsScalarTower ℂ R S] [Module.Flat R S]
    (hix : ∀ z a, algebraMap Z (latticeSpecialization ℂ G'.weightDatum q) z = ι (j₀ a) →
      algebraMap R S (algebraMap Z R z) = x.hom a)
    (hit : ∀ z y, algebraMap Z (latticeSpecialization ℂ G'.weightDatum q) z =
      latticeSpecialization.K ℂ _ q (orderOf q • f y) →
        ε (algebraMap R S (algebraMap Z R z)) = t (.ofAdd y))
    -- the points of the blocks
    {W : Subgroup (M ≃ₗ[ℤ] M)} (hW : W = Subgroup.closure (Set.range (rootDatum G').reflection))
    {s : Multiplicative M →* ℂˣ} {m : ℕ} (hm : m ≠ 0) {B : Type} [Finite B] [DecidableEq B]
    {c : B → Multiplicative M →* ℂˣ} (hcs : ∀ i, c i ^ orderOf q = s)
    (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j)
    (hsurj : ∀ d, d ^ orderOf q = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d)
    -- the germs and the class functions
    [Algebra (stableGerms W s) R] (hκ : Function.Injective (algebraMap (stableGerms W s) R))
    {ξ : torusInvariants ℂ W →+* Z} (hξ : ∀ b, algebraMap (stableGerms W s) R
      (expandInvariants W s (orderOf q * m) b) = algebraMap Z R (ξ b))
    {h : torusInvariants ℂ W →ₐ[ℂ] latticeSpecialization ℂ G'.weightDatum q}
    (hh : ∀ b u, h b * u = u * h b)
    (hhξ : ∀ b, h (powerInvariants W (orderOf q) b) = algebraMap Z _ (ξ b))
    (hhP : ∀ (V : FreeLusztigRep G ℂ q) (b : torusInvariants ℂ W),
      (b : AddMonoidAlgebra ℂ M) = AddMonoidAlgebra.mapDomain f (repCharacter V) →
        h b = ι (entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V)))
    -- the element of the Weyl group
    {v : Λ ≃ₗ[ℤ] Λ} (hvs : ∀ x, s (.ofAdd (f (v x))) = s (.ofAdd (f x))) {v' : M ≃ₗ[ℤ] M}
    (hv'W : v' ∈ W) (hv' : ∀ x, v' (f x) = f (v x))
    (hvc : ∀ i, ∀ u ∈ pointStabiliser W s,
      (∀ x, movePoint (v' * u) (c i) (.ofAdd (f x)) = c i (.ofAdd (f x))) →
        ∀ x, c i (.ofAdd (f (v x))) = c i (.ofAdd (f x)))
    (hψv : ∀ b b' : stableGerms W s, (b' : torusGerm ℂ M) = v' • (b : torusGerm ℂ M) →
      ψ (algebraMap R S (algebraMap _ R b)) = algebraMap R S (algebraMap _ R b')) :
    letI := Fr.toRingHom.toAlgebra' hc
    ∃ (F : B → Type) (_ : ∀ i, Ring (F i)) (_ : ∀ i, Algebra ℂ (F i)) (_ : ∀ i, Algebra R (F i))
      (_ : ∀ i, IsScalarTower ℂ R (F i)) (_ : ∀ i, Algebra (stableGerms W (c i)) (F i))
      (p : ∀ i, R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q →ₐ[R] F i)
      (γ : (∀ i, stableGerms W (c i)) →+*
        Subring.center (R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q))
      (n : ℕ) (e : moduliAlgebra D 1 →ₐ[FramedRing (ClassicalFunctions G) 1] End S (Fin n → S))
      (p₀ : Dual S (Fin n → S))
      (l : S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q) →ₐ[S] End S (Fin n → S))
      (i τ : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ]
        S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q))
      (θ : S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q) ≃+*
        S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q))
      (π : Equiv.Perm B) (η : ∀ i, S ⊗[R] F i ≃+* S ⊗[R] F i),
      -- the blocks
      ((∀ i, Function.Surjective (p i)) ∧
        (∀ i a, p i a = 0 ↔ (γ (Pi.single i 1) :
          R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q) * a = 0) ∧
        (∀ i z, p i (γ z) = algebraMap (stableGerms W (c i)) (F i) (z i)) ∧
        (∀ b, (γ fun i => Subalgebra.inclusion (stableGerms_le W (hcs i)) b :
          R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q) = algebraMap _ R b ⊗ₜ 1) ∧
        (∀ b, (γ fun i => expandInvariants W (c i) m b :
          R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q) = 1 ⊗ₜ h b) ∧
        ∀ i, Module.Finite R (F i) ∧ Module.Projective R (F i) ∧
          (∃ β : F i →ₗ[R] R, (∀ a b, β (a * b) = β (b * a)) ∧
            ∀ f : F i →ₗ[R] R, ∃! d, ∀ b, f b = β (b * d)) ∧
          (∀ N : ModuleCat.{0} (F i),
            CategoryTheory.HasProjectiveDimensionLT N (2 * w.length + finrank ℤ M + 1)) ∧
          CategoryTheory.HasProjectiveDimensionLT (ModuleCat.of (F i ⊗[ℂ] (F i)ᵐᵒᵖ) (F i))
            (2 * w.length + finrank ℤ M + 1) ∧
          ∃ n, ∀ N : ModuleCat.{0} (F i ⊗[ℂ] (F i)ᵐᵒᵖ),
            CategoryTheory.HasProjectiveDimensionLT N (n + 1)) ∧
      -- the twist
      (0 < n ∧ IsBaseChange S e.toLinearMap ∧ (Function.Bijective fun f => p₀ ∘ₗ l f) ∧
        (∀ s, θ (s ⊗ₜ 1) = ψ s ⊗ₜ 1) ∧ (∀ u, i u = 1 ⊗ₜ (1 ⊗ₜ ι u)) ∧ (∀ u, θ (i u) = τ u) ∧
        (∀ f, p₀ ∘ₗ l f ∈ dualSpan e (momentIdeal D 1) ↔ f ∈ twistedCommutators S
          (θ : S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q) →+* _)) ∧
        ∀ (V : FreeLusztigRep G ℂ q)
          (Δ : S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q) →ₐ[ℂ]
            End ℂ V.obj.V ⊗[ℂ] (S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q))),
          (∀ s, Δ (s ⊗ₜ 1) = 1 ⊗ₜ (s ⊗ₜ 1)) →
          (∀ u, Δ (i u) = secondLeg _ i (firstLeg (weightAction D V.obj) u)) →
          ∃ Θ : (End ℂ V.obj.V ⊗[ℂ]
              (S ⊗[R] (R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q)))ˣ,
            (∀ u, Θ * Δ (τ u) = secondLeg _ τ (firstLeg (weightAction D V.obj) u) * Θ) ∧
            Θ * secondLeg _ i (P.matrix V) = secondLeg _ τ (P.matrix V) * Θ) ∧
      -- the permutation of the blocks
      (∀ i, (∃ u ∈ pointStabiliser W s,
          ∀ x, movePoint (v' * u) (c i) (.ofAdd (f x)) = c (π i) (.ofAdd (f x))) ∧
        θ (1 ⊗ₜ (γ (Pi.single i 1) : R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q)) =
          1 ⊗ₜ (γ (Pi.single (π i) 1) : R ⊗[Z] latticeSpecialization ℂ G'.weightDatum q)) ∧
      -- the blocks that the twist fixes
      (∀ i, (∀ x, c i (.ofAdd (f (v x))) = c i (.ofAdd (f x))) →
        (∀ a, η i (Algebra.TensorProduct.map (.id S S) (p i) a) =
          Algebra.TensorProduct.map (.id S S) (p i) (θ a)) ∧
        (∀ s, η i (s ⊗ₜ 1) = ψ s ⊗ₜ 1) ∧
        ∀ z z' : stableGerms W (c i), (z' : torusGerm ℂ M) = v' • (z : torusGerm ℂ M) →
          η i (1 ⊗ₜ algebraMap _ (F i) z) = 1 ⊗ₜ algebraMap _ (F i) z') ∧
      -- torsion modulo the moment ideal
      ∀ g x, (∀ i, (∀ x, c i (.ofAdd (f (v x))) = c i (.ofAdd (f x))) → ∀ a : S ⊗[R] F i,
        algebraMap _ S g • a ∈ twistedCommutators S (η i : S ⊗[R] F i →+* S ⊗[R] F i) →
          a ∈ twistedCommutators S (η i : S ⊗[R] F i →+* S ⊗[R] F i)) →
        Fr g * x ∈ momentIdeal D 1 → ∃ s, χ s ≠ 0 ∧ Fr s * x ∈ momentIdeal D 1 := by
  have hζ : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)
  have hWf : ∀ w ∈ W, ∀ x, w x - x ∈ f.range := fun w hw =>
    (exists_forall_apply_eq_of_covering hC hroot hcoroot (c := 1) (by
      rwa [pointWeylGroup_one, ← hW])).2
  have : Finite G'.cartan.roots := G'.isFiniteType.finite_roots
  have : Finite W := hW ▸ finite_closure_reflection
  obtain ⟨n, e, p₀, l, i, τ, θ, hn, he, hp₀, hθψ, hi, hθ, hI, htors, hV, hΘ⟩ :=
    hP.exists_twist_covering hR hD hFr hc hφ₀ hχ ht hε hx hy hu hψ hJ hj₀ hj₀' hC
      G'.isFiniteType (C := G'.weightDatum) hf hroot (fun i x => by
        change (G'.cartan.d i : ℤ) • G'.coroot i (f x) = (G.cartan.d i : ℤ) • G.coroot i x
        rw [hC, hcoroot]) hN hM hιE hιF hιK hw hg hZ hZ' hix hit
  obtain ⟨F, b1, b2, b3, b4, b5, p, γ, h1, h2, h3, h4, h5, h6⟩ :=
    exists_blocks_latticeSpecialization G'.isFiniteType hq.1.one_lt hq.1.odd (hC ▸ hq.1.coprime) hζ
      hg hw (injective_rootSum_weightDatum G') hZ hZ' hm hcs hinj hsurj hξ (h := h.toRingHom) hh hhξ
  have : Module.Free Z (latticeSpecialization ℂ G'.weightDatum q) :=
    (latticeSpecialization.free_and_finite_and_finrank G'.isFiniteType hq.1.one_lt hq.1.odd
      (hC ▸ hq.1.coprime) hζ hg hw (injective_rootSum_weightDatum G') hZ hZ').1
  have hκS (y : stableGerms W s) (hy : y ≠ 0) :
      algebraMap R S (algebraMap _ R y) ∈ nonZeroDivisors S := by
    have h7 := mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ hκ).2 hy)
    refine mem_nonZeroDivisors_iff_right.2 fun a ha =>
      Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S) h7 ?_
    change algebraMap _ R y • a = algebraMap _ R y • 0
    rw [smul_zero, Algebra.smul_def, mul_comm, ha]
  have hθh (b : torusInvariants ℂ W)
      (hb : b.1 ∈ (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ f.range.subtype).range) :
      θ (1 ⊗ₜ (1 ⊗ₜ h b)) = 1 ⊗ₜ (1 ⊗ₜ h b) := by
    have h7 := mem_span_of_mem_range_mapDomain hC hf hroot hcoroot hW (h := h.toLinearMap) hhP hb
    rw [← Function.comp_def ι, Set.range_comp] at h7
    obtain ⟨z, hz, h8⟩ := (Submodule.map_span ι.toLinearMap _).ge h7
    rw [← show ι z = h b from h8, ← hi, hθ]
    exact LinearMap.eqOn_span (f := τ.toLinearMap) (g := i.toLinearMap)
      (by rintro _ ⟨V, rfl⟩; exact hV V) hz
  obtain ⟨π, hπ, hπ1, hπv⟩ := exists_perm_twist_tmul_single_eq hWf hN hM
    (Nat.ne_zero_of_lt hq.1.one_lt) hm hcs hinj hsurj (κ := algebraMap (stableGerms W s) R) (S := S)
    hκS (h := fun b => 1 ⊗ₜ[Z] h b) h4 h5 hv'W (v := v')
    (by rintro _ ⟨x, rfl⟩; rw [hv', hvs]) hθψ hψv hθh
  have h7 (i : B) (hi : ∀ x, c i (.ofAdd (f (v x))) = c i (.ofAdd (f x))) := hπv i (by
    rintro _ ⟨x, rfl⟩
    rw [hv', hi])
  have h8 (i : B) : ∃ η : S ⊗[R] F i ≃+* S ⊗[R] F i,
      (∀ x, c i (.ofAdd (f (v x))) = c i (.ofAdd (f x))) →
        ∀ a, η (Algebra.TensorProduct.map (.id S S) (p i) a) =
          Algebra.TensorProduct.map (.id S S) (p i) (θ a) := by
    by_cases hi : ∀ x, c i (.ofAdd (f (v x))) = c i (.ofAdd (f x))
    · refine (exists_block_ringEquiv ?_ (h1 i) (h2 i) (h7 i hi 1 1 (smul_one _).symm)).imp
        fun _ h _ => h
      rw [← Subring.coe_mul, ← map_mul, ← Pi.single_mul, one_mul]
    · exact ⟨.refl _, fun h => (hi h).elim⟩
  choose η hη using h8
  refine ⟨F, b1, b2, b3, b4, b5, p, γ, n, e, p₀, l, i, τ, θ, π, η, ⟨h1, h2, h3, h4, h5, h6⟩,
    ⟨hn, he, hp₀, hθψ, hi, hθ, hI, hΘ⟩, fun i => ⟨?_, hπ1 i⟩, fun i hi => ⟨hη i hi, fun s => ?_,
      fun z z' hz => ?_⟩, fun g x hg hx => htors g x (fun a ha => ?_) hx⟩
  · obtain ⟨u, hu, h8⟩ := hπ i
    exact ⟨u, hu, fun x => h8 _ ⟨x, rfl⟩⟩
  · have h8 := hη i hi (s ⊗ₜ 1)
    rwa [hθψ, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one] at h8
  · have h8 := hη i hi (1 ⊗ₜ (γ (Pi.single i z)))
    rwa [h7 i hi z z' hz, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one,
      h3, h3, Pi.single_eq_same, Pi.single_eq_same] at h8
  · refine mem_twistedCommutators_of_fixed_blocks h1 h2 hπ1 (fun i hi θ' hθ' => ?_) ha
    have h8 : ∀ x, c i (.ofAdd (f (v x))) = c i (.ofAdd (f x)) := by
      obtain ⟨u, hu, h8⟩ := hπ i
      exact hvc i u hu fun x => (h8 _ ⟨x, rfl⟩).trans (by rw [hi])
    obtain rfl : θ' = η i := RingEquiv.ext ((Algebra.TensorProduct.map_surjective (.id S S) (p i)
      Function.surjective_id (h1 i)).forall.2 fun a => (hθ' a).trans (hη i h8 a).symm)
    exact hg i h8

end StatementNotions.GenusOne

end
