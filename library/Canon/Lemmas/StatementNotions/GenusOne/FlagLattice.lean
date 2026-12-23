/-
The lattice of a representation of a quantum group on the scheme of flags.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeRank
import Canon.Lemmas.StatementNotions.GenusOne.BlockLattice
import Canon.Lemmas.StatementNotions.GenusOne.FamilyCokernel
import Canon.Lemmas.StatementNotions.GenusOne.FlagModule
import Canon.Lemmas.StatementNotions.GenusOne.HandleAction
import Canon.Lemmas.StatementNotions.GenusOne.RootConnection
import Canon.Lemmas.StatementNotions.GenusOne.SliceCentre

/-!
# The lattice of a representation

Lemmas only.  Over the scheme of flags of a reductive group `G` an idempotent `e` of rank one splits
off a baby Verma module from the quantum group of `G`.  Each object `V` of `Rep_q(G)` twists it to
a bimodule: a lattice, that is projective over the functions on the scheme of flags, and on which
the centre acts through the translation by the lowest weight of `V`.

## Main result

* `StatementNotions.GenusOne.HalfRMatrix.IsQuasi.exists_flagLattice`
-/

open AffineGroup ChainFactorization HopfAlgebra IsLocalRing Module QuantumGroup SatakeCategory
open TensorProduct Uq
open FurtherNotions.QuantumGroup.ReductiveDatum ShortProofs.GoodLocus
open Multiplicative (ofAdd)
open StatementNotions.SmallHopf (quantumTrace)
open scoped Matrix.Module Polynomial

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  [hq : Fact (G.IsFrobeniusOrder q)] {P : HalfRMatrix G q} {w : List I}

/-- **The lattice of a representation** on the scheme of flags. -/
theorem HalfRMatrix.IsQuasi.exists_flagLattice (hP : P.IsQuasi)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {j : ClassicalFunctions G →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q}
    (hj : P.IsClassicalMap hq.1 j) (hj' : Function.Injective j) (hw : G.cartan.IsLongestWord w)
    (hg : IsGoodValue G.cartan q)
    -- the two parts of the centre
    {Z : Type} [CommRing Z] [Algebra ℂ Z] [Algebra Z (latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower ℂ Z (latticeSpecialization ℂ G.weightDatum q)]
    (hZ : Function.Injective (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        latticeSpecialization.monomial G.weightDatum G.isFiniteType hg hw (orderOf q • p)))
    {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} (hW : W = Subgroup.closure (Set.range (rootDatum G).reflection))
    {h : torusInvariants ℂ W →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q}
    (hh : ∀ V (f : torusInvariants ℂ W), (f : AddMonoidAlgebra ℂ Λ) = repCharacter V →
      h f = entriesOf (P.matrix V) (quantumTrace G.twoRhoCoweight V))
    -- the torus, and a representation with its highest weight
    (hG : ∀ μ : I → ℤ, ∃ x, ∀ i, G.coroot i x = μ i)
    {φ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ : IsWeightTorus G φ)
    [Finite G.cartan.roots] [Algebra.FiniteType ℂ (ClassicalFunctions G)]
    [ConnectedSpace (PrimeSpectrum (ClassicalFunctions G))] (F : RootDecomposition φ (rootDatum G))
    {r : Module.Dual ℤ Λ} (hr : ∀ i, (base G).IsPos i → 0 < (rootDatum G).root' i r)
    (hr' : r ∈ AddSubgroup.closure (Set.range (rootDatum G).coroot)) {N : ℕ}
    {c : Fin N → Fin N → ClassicalFunctions G} (hc : FDComod.IsComatrix (k := ℂ) c)
    {χ : Fin N → Λ}
    (hχ : ∀ i j, φ (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0) {i₀ : Fin N}
    (hi₀ : ∀ i ≠ i₀, (rootDatum G).toLinearMap (χ i) r < (rootDatum G).toLinearMap (χ i₀) r)
    -- the base ring
    {s : Multiplicative Λ →* ℂˣ}
    (hs : ∀ β, s (ofAdd ((rootDatum G).root β)) = 1 → (rootDatum G).coroot' β (χ i₀) ≠ 0)
    {m : ℕ} (hm : m ≠ 0) {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [Algebra ℂ R]
    [Algebra (ClassicalFunctions G) R] [IsScalarTower ℂ (ClassicalFunctions G) R]
    [Algebra.FormallyEtale (ClassicalFunctions G) R]
    [Algebra.EssFiniteType (ClassicalFunctions G) R] [Algebra Z R] [IsScalarTower ℂ Z R]
    (hZR : ∀ z a, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z = j a →
      algebraMap Z R z = algebraMap (ClassicalFunctions G) R a) {ε : R →ₐ[ℂ] ℂ}
    (hε : ∀ a, ε (algebraMap (ClassicalFunctions G) R a) = torusValue s (φ a))
    {c₀ : Multiplicative Λ →* ℂˣ}
    (ht : ∀ z x, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
      latticeSpecialization.K ℂ _ q (orderOf q • x) →
        ε (algebraMap Z R z) = (c₀ (ofAdd x) ^ orderOf q : ℂˣ))
    -- the functions on the pairs
    {H : Type} [CommRing H] [Algebra ℂ H] [Algebra R H] [IsScalarTower ℂ R H] [Module.Finite R H]
    [Algebra Z H] [IsScalarTower Z R H] [Algebra (torusGerm ℂ Λ) H]
    [IsScalarTower ℂ (torusGerm ℂ Λ) H]
    (hH : Algebra.adjoin R (Set.range (algebraMap (torusGerm ℂ Λ) H)) = ⊤)
    (hcl : ∀ f ∈ classFunctions ℂ (ClassicalFunctions G),
      algebraMap R H (algebraMap (ClassicalFunctions G) R f) =
        algebraMap (torusGerm ℂ Λ) H (torusGerm.expand s (orderOf q * m) (φ f)))
    -- the field of flags
    {L : Type} [Field L] [Algebra ℂ L] [Algebra (ClassicalFunctions G) L]
    [IsScalarTower ℂ (ClassicalFunctions G) L] [FaithfulSMul (ClassicalFunctions G) L]
    [Algebra R L] [IsScalarTower ℂ R L] [IsScalarTower (ClassicalFunctions G) R L]
    [FaithfulSMul R L] [Algebra.IsAlgebraic R L]
    [Algebra (torusGerm ℂ Λ) L] [IsScalarTower ℂ (torusGerm ℂ Λ) L]
    [FaithfulSMul (torusGerm ℂ Λ) L] [Algebra H L] [IsScalarTower R H L]
    [IsScalarTower (torusGerm ℂ Λ) H L] [IsFractionRing H L]
    {a : G.cartan.roots → L}
    (ha : ∀ f, ((F.cellDatum (base G)).flagPt ((algebraMap (torusGerm ℂ Λ) L : _ →* L).comp
      (torusGerm.point s (orderOf q * m))) a).toAlgHom f = algebraMap (ClassicalFunctions G) L f)
    {x : Fin N → L} (hx0 : ∀ i, x i ≠ 0) {u : L}
    (hx : ∀ i, x i = u * ((F.cellDatum (base G)).lowerPt a).toAlgHom (c i i₀))
    (hxH : ∀ i (f : H), algebraMap H L f ∈ chartRing R x i) [IsRegularRing (chartRing R x i₀)]
    -- the quantum group over the pairs
    {A : Type} [CommRing A] [Algebra Z A] [Algebra A (latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower Z A (latticeSpecialization ℂ G.weightDatum q)] [Algebra A H]
    [IsScalarTower Z A H] {b₀ : Multiplicative Λ →* ℂˣ} (hb₀ : b₀ ^ orderOf q = s)
    (hbc : ∀ x, b₀ (ofAdd x) = q ^ (-G.twoRhoCoweight x) * c₀ (ofAdd (-(2 • x))))
    {a' : torusInvariants ℂ W → A}
    (ha' : ∀ f, algebraMap A (latticeSpecialization ℂ G.weightDatum q) (a' f) = h f ∧
      algebraMap A H (a' f) = algebraMap (torusGerm ℂ Λ) H (expandInvariants W b₀ m f))
    (hA : Algebra.adjoin Z (Set.range a') = ⊤)
    -- the idempotent
    {y : latticeSpecialization ℂ G.weightDatum q}
    (hy : latticeSpecialization.HasRankOne.{0} w (orderOf q) c₀ y) {g : R[X]}
    (hg' : IsIdempotentElem (Polynomial.aeval ((1 : R) ⊗ₜ[Z] y) g)) (hg0 : ε (g.eval 0) = 0)
    (hg1 : ε (g.eval 1) = 1) {e : H ⊗[A] latticeSpecialization ℂ G.weightDatum q}
    (he : e = Polynomial.aeval (1 ⊗ₜ y) g)
    -- the representation with its lowest weight
    (V : FreeLusztigRep G ℂ q) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ V.obj.V)
    {μ : Λ} {ν : ι → I →₀ ℕ}
    (hb : ∀ i, b i ∈ V.obj.weight (μ + Finsupp.linearCombination ℕ G.root (ν i))) {j₀ : ι}
    (hν : ∀ j, ν j = 0 ↔ j = j₀) {b₁ : Multiplicative Λ →* ℂˣ}
    (hb₁ : ∀ x, b₁ (ofAdd x) = b₀ (ofAdd x) * D.bicharacter (-(2 • x)) μ) :
    ∃ a : ℂ, ∀ {M N : Type} [AddCommGroup M] [Module H M] [AddCommGroup N] [Module R N]
      [Module H N] [Module L N] [IsScalarTower R L N] [IsScalarTower H L N] {i : M →ₗ[H] N}
      {p : (ι → Ideal.span {e}) →ₗ[H] M}, IsBaseChange L i → Function.Surjective p →
      (∀ w, p w = 0 ↔ ∃ u : ι → Ideal.span {e},
        w = (basisMatrix b (P.matrix V)).map (fun u => (1 : H) ⊗ₜ[A] u) • u -
          algebraMap (torusGerm ℂ Λ) H (a • torusGerm.point b₀ m (ofAdd μ)) • u) →
      Module.Finite H M ∧ finrank L N = orderOf q ^ w.length ∧
      (∀ f w, ∃ r : H, r ≠ 0 ∧ r • (p ((basisMatrix b (firstLeg (weightAction D V.obj) (h f))).map
        (fun u => (1 : H) ⊗ₜ[A] u) • w) -
          algebraMap (torusGerm ℂ Λ) H (expandInvariants W b₁ m f) • p w) = 0) ∧
      ∀ l, Projective (chartRing R x l) (Submodule.span (chartRing R x l) (Set.range i)) := by
  subst hW
  let U := latticeSpecialization ℂ G.weightDatum q
  let C := F.cellDatum (base G)
  have : C.P.IsReduced := inferInstanceAs (rootDatum G).IsReduced
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have : Algebra.FormallyEtale R L := formallyEtale_of_isAlgebraic
  have : Algebra.FormallyEtale (ClassicalFunctions G) L := .comp _ R L
  have : IsScalarTower ℂ Z H := .of_algebraMap_eq fun z => by
    rw [IsScalarTower.algebraMap_apply ℂ R H, IsScalarTower.algebraMap_apply ℂ Z R,
      ← IsScalarTower.algebraMap_apply Z R H]
  have hn : orderOf q * m ≠ 0 := mul_ne_zero (zero_lt_one.trans hq.1.one_lt).ne' hm
  have : IsScalarTower ℂ H L := .of_algebraMap_eq fun z => by
    rw [IsScalarTower.algebraMap_apply ℂ R L, IsScalarTower.algebraMap_apply R H L,
      ← IsScalarTower.algebraMap_apply ℂ R H]
  have : FaithfulSMul H L :=
    (faithfulSMul_iff_algebraMap_injective H L).2 (IsFractionRing.injective H L)
  -- the idempotent
  have he' : IsIdempotentElem e := by
    let θ : R ⊗[Z] U →ₐ[R] H ⊗[A] U := Algebra.TensorProduct.lift (Algebra.ofId R (H ⊗[A] U))
      ((Algebra.TensorProduct.includeRight : U →ₐ[A] H ⊗[A] U).restrictScalars Z)
      fun r _ => Algebra.commute_algebraMap_left r _
    have h1 : θ (1 ⊗ₜ y) = 1 ⊗ₜ y := by
      refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
      rw [map_one]
      exact one_mul _
    rw [he, ← h1, Polynomial.aeval_algHom_apply]
    exact hg'.map θ
  obtain ⟨a₀, ha₀⟩ := hP.exists_coker_slice hD hj hj' hw hg hZ hZ' rfl hh ha' hA hbc hy
    (g := g.map (algebraMap R H)) (he.trans (Polynomial.aeval_map_algebraMap H _ g).symm) he' V b hb
    hν hb₁
  refine ⟨a₀, fun {M N} _ _ _ _ _ _ _ _ i p hi hp hp0 => ?_⟩
  let S : Set (End H M) := {T | ∃ f, ∀ w, T (p w) =
    p ((basisMatrix b (firstLeg (weightAction D V.obj) (h f))).map (fun u => (1 : H) ⊗ₜ[A] u) • w) -
      algebraMap (torusGerm ℂ Λ) H (expandInvariants _ b₁ m f) • p w}
  have hfin : Module.Finite H M := by
    obtain ⟨-, _, -⟩ := latticeSpecialization.free_and_finite_and_finrank G.isFiniteType
      hq.1.one_lt hq.1.odd hq.1.coprime
      (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)) hg hw
      (injective_rootSum_weightDatum G) hZ hZ'
    have : Module.Finite A U := .of_restrictScalars_finite Z A U
    let π : H ⊗[A] U →ₗ[H] Ideal.span {e} :=
      { toFun u := ⟨u * e, Ideal.mem_span_singleton'.2 ⟨_, rfl⟩⟩
        map_add' u v := Subtype.ext (add_mul _ _ _)
        map_smul' c u := Subtype.ext (smul_mul_assoc _ _ _) }
    have : Module.Finite H (Ideal.span {e}) := .of_surjective π fun ⟨u, hu⟩ =>
      (Ideal.mem_span_singleton'.1 hu).imp fun _ => Subtype.ext
    exact .of_surjective p hp
  let _ : Algebra H (chartRing R x i₀) :=
    ((algebraMap H L).codRestrict (chartRing R x i₀) (hxH i₀)).toAlgebra
  have : IsScalarTower H (chartRing R x i₀) L := .of_algebraMap_eq fun _ => rfl
  have hKL (f : torusGerm ℂ Λ) : algebraMap (torusGerm ℂ Λ) L f =
      algebraMap H L (algebraMap (torusGerm ℂ Λ) H f) := IsScalarTower.algebraMap_apply _ H L f
  have hpt (x : Multiplicative Λ) : torusGerm.point s (orderOf q * m) x =
      torusGerm.point b₀ m x ^ orderOf q := by
    rw [torusGerm.point_apply, torusGerm.point_apply, ← map_pow, AddMonoidAlgebra.single_pow,
      mul_smul, ← hb₀]
    rfl
  have hM (v) (hv : v ∈ insert (torusLie C.torus ((Int.castAddHom ℂ).comp
        ((C.P.toLinearMap.flip r).toAddMonoidHom))) (Set.range C.rootDerivation)) :
      ∃ η : Derivation ℂ H H, (∀ f, v.conjugationField.etaleExtension L (algebraMap H L f) =
        algebraMap H L (η f)) ∧ ∃ F : M →+ M, (∀ (f : H) m, F (f • m) = η f • m + f • F m) ∧
          ∀ T ∈ S, ∀ m, F (T m) = T (F m) := by
    obtain ⟨η, hη, F₀, hF₀, hF⟩ := hP.exists_connection_flag hD hj hj' hw hg hZ hZ' rfl hh hφ F hr
      hr' hZR hH hn ha ha' hA V b he' hp hp0 hv
    refine ⟨η, hη, F₀, hF₀, ?_⟩
    rintro T ⟨f, hT⟩
    exact hF f T _ hT
  have hS : ∀ φ : chartRing R x i₀ →ₐ[ℂ] ℂ, (∀ f, φ (algebraMap R _ f) = ε f) →
      (∀ j (h : x j / x i₀ ∈ chartRing R x i₀), φ ⟨_, h⟩ = if j = i₀ then 1 else 0) →
      ∀ [(RingHom.ker φ).IsPrime] (O : Type) [CommRing O] [IsRegularLocalRing O] [Algebra ℂ O]
        [Algebra (chartRing R x i₀) O] [IsScalarTower ℂ (chartRing R x i₀) O]
        [IsLocalization.AtPrime O (RingHom.ker φ)] [Algebra O L]
        [IsScalarTower (chartRing R x i₀) O L] [Algebra H O]
        [IsScalarTower H (chartRing R x i₀) O] (ξ : G.cartan.roots → Derivation ℂ O O),
      (∀ i f, algebraMap O L (ξ i f) =
        (C.rootDerivation i).conjugationField.etaleExtension L (algebraMap O L f)) →
      ∃ (n : ℕ) (y : Fin n → O) (i : Fin n → G.cartan.roots)
        (e : (Fin w.length → Fin (orderOf q)) → O ⊗[H] M),
        (∀ j, y j ∈ maximalIdeal O) ∧ IsUnit (Matrix.of fun l j => ξ (i l) (y j)).det ∧
        (∀ m, ∃ s ∉ Ideal.span (Set.range y), ∃ a : (Fin w.length → Fin (orderOf q)) → O,
          s • (m - ∑ i, a i • e i) ∈ Ideal.span (Set.range y) • (⊤ : Submodule O (O ⊗[H] M))) ∧
        (∀ s ∉ Ideal.span (Set.range y), ∀ a : (Fin w.length → Fin (orderOf q)) → O,
          s • ∑ i, a i • e i ∈ Ideal.span (Set.range y) • (⊤ : Submodule O (O ⊗[H] M)) →
            ∀ i, a i ∈ Ideal.span (Set.range y)) ∧
        ∀ T ∈ S, ∀ m, ∃ s ∉ Ideal.span (Set.range y),
          s • T.baseChange O m ∈ Ideal.span (Set.range y) • (⊤ : Submodule O (O ⊗[H] M)) := by
    intro φ' hφ' hφx _ O _ _ _ _ _ _ _ _ _ _ ξ hξ
    obtain ⟨hεO, hloc, k, y', l, hy', hdet, hJ, hE, hK, 𝔮, h𝔮, hF, hτ⟩ := hj.exists_slice hj'
      hP.isRMatrix hw hg hZ hZ' hG hφ F hr hc hχ hi₀ hs hn hε (fun z a hz => by
        rw [IsScalarTower.algebraMap_apply Z R H, hZR z a hz]) hcl ha (hx0 i₀) hx hφ' hφx ξ hξ
    have : IsScalarTower ℂ H O := .of_algebraMap_eq fun z => by
      rw [IsScalarTower.algebraMap_apply ℂ (chartRing R x i₀) O,
        IsScalarTower.algebraMap_apply H (chartRing R x i₀) O]
      exact congrArg (algebraMap (chartRing R x i₀) O)
        (Subtype.ext (IsScalarTower.algebraMap_apply ℂ H L z))
    have hK₀ (z) (x : Λ) (hz : algebraMap Z U z =
        latticeSpecialization.K ℂ G.weightDatum q (orderOf q • x)) :
        algebraMap H O (algebraMap Z H z) - algebraMap ℂ O (c₀ (ofAdd x) ^ orderOf q : ℂˣ) ∈
          maximalIdeal O := by
      have h1 := hεO (algebraMap Z R z - algebraMap ℂ R (c₀ (ofAdd x) ^ orderOf q : ℂˣ)) (by
        rw [map_sub, ht z x hz, ε.commutes, Algebra.algebraMap_self_apply, sub_self])
      rwa [map_sub, map_sub, ← IsScalarTower.algebraMap_apply Z R H,
        ← IsScalarTower.algebraMap_apply ℂ R H, ← IsScalarTower.algebraMap_apply ℂ H O] at h1
    have hg0' : algebraMap H O ((g.map (algebraMap R H)).eval 0) ∈ maximalIdeal O := by
      rw [Polynomial.eval_zero_map]
      exact hεO _ hg0
    have hg1' : algebraMap H O ((g.map (algebraMap R H)).eval 1) - 1 ∈ maximalIdeal O := by
      have h1 := hεO (g.eval 1 - 1) (by rw [map_sub, hg1, map_one, sub_self])
      rwa [map_sub, map_sub, map_one, map_one, ← Polynomial.eval_one_map] at h1
    obtain ⟨e', h1, h2, h3⟩ := ha₀ hloc hK₀ hg0' hg1' hE (fun z x hz => (hK z x hz).trans (by
      rw [hpt, map_pow, map_pow, map_pow])) h𝔮 hF (fun x hx h => hτ x hx (by
        rw [hpt, map_pow, map_pow, map_pow, map_pow]
        exact h.pow _)) hp hp0
    exact ⟨k, y', l, e', hy', hdet, h1, h2, fun T ⟨f, hT⟩ => h3 f T hT⟩
  have hs' (v) (hv : v ∈ Subgroup.closure (Set.range C.P.reflection))
      (hvs : ∀ x, (Units.coeHom ℂ).comp s (ofAdd (v x)) = (Units.coeHom ℂ).comp s (ofAdd x)) :
      v ∈ Subgroup.closure (C.P.reflection '' {i | (Units.coeHom ℂ).comp s
        (ofAdd (C.P.root i)) = 1}) := by
    have h1 : v ∈ pointWeylGroup G s := by
      rw [← pointStabiliser_eq_pointWeylGroup hG]
      refine ⟨hv, MonoidHom.ext fun x => Units.ext ?_⟩
      have h1 := hvs (v.symm x.toAdd)
      rw [v.apply_symm_apply] at h1
      exact h1.symm
    have h2 : {i | (Units.coeHom ℂ).comp s (ofAdd (C.P.root i)) = 1} =
        {β | s (ofAdd ((rootDatum G).root β)) = 1} := Set.ext fun β => Units.val_eq_one
    rwa [h2]
  have hsK (z) : torusGerm.point s (orderOf q * m) z -
      algebraMap ℂ (torusGerm ℂ Λ) ((Units.coeHom ℂ).comp s z) ∈ maximalIdeal (torusGerm ℂ Λ) := by
    have h1 := torusGerm.expand_sub_algebraMap_mem s (orderOf q * m) (.single z.toAdd 1)
    rwa [torusValue_single, one_mul] at h1
  obtain ⟨h1, h2, h3⟩ := projective_span_range_of_slice (D := C) (S := S)
    (fun i => (mem_lpos_cellDatum F (base G)).1) hr hφ.surjective hc hχ hi₀ hi
    ((Units.coeHom ℂ).comp s) hs' ε hε (K := torusGerm ℂ Λ)
    (t := torusGerm.point s (orderOf q * m)) hsK
    ((FaithfulSMul.algebraMap_injective _ L).comp (torusGerm.point_injective s hn)) (AlgHom.ext ha)
    hx hx0 (fun l f => hKL f ▸ hxH l _) hM (J := Fin w.length → Fin (orderOf q)) hS
  refine ⟨hfin, by rw [h1]; simp, fun f u => ?_, h3⟩
  have : IsDomain H := (IsFractionRing.injective H L).isDomain
  have : IsLocalizedModule (nonZeroDivisors H) i :=
    (isLocalizedModule_iff_isBaseChange _ L i).2 hi
  let δ : U →+* Matrix ι ι (H ⊗[A] U) :=
    (Algebra.TensorProduct.includeRight : U →ₐ[A] H ⊗[A] U).toRingHom.mapMatrix.comp
      ((basisMatrix b).comp (firstLeg (weightAction D V.obj))).toRingHom
  have hδ (u : U) : δ.toIntAlgHom u * (basisMatrix b (P.matrix V)).map (fun u => (1 : H) ⊗ₜ[A] u) =
      (basisMatrix b (P.matrix V)).map (fun u => (1 : H) ⊗ₜ[A] u) * δ.toIntAlgHom u :=
    (((((hP.isRMatrixLeg D).isRMatrixOn V).commute_firstLeg u).map (basisMatrix b)).map
      (Algebra.TensorProduct.includeRight : U →ₐ[A] H ⊗[A] U).toRingHom.mapMatrix).eq.symm
  obtain ⟨_, _, _, hδ'⟩ := exists_module_coker (R := ℤ) hp hp0 hδ
  let T : End H M := toModuleEnd H M (h f) - algebraMap (torusGerm ℂ Λ) H
    (expandInvariants _ b₁ m f) • 1
  have hT (w) : T (p w) = p ((basisMatrix b (firstLeg (weightAction D V.obj) (h f))).map
      (fun u => (1 : H) ⊗ₜ[A] u) • w) -
        algebraMap (torusGerm ℂ Λ) H (expandInvariants _ b₁ m f) • p w :=
    congrArg (· - _) (hδ' (h f) w)
  obtain ⟨r, hr⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors H) i).1 (h2 T ⟨f, hT⟩ (p u))
  exact ⟨r, nonZeroDivisors.ne_zero r.2, by rwa [hT] at hr⟩

end StatementNotions.GenusOne
