/-
A cocycle whose cochain vanishes on the central parameters is a coboundary.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.Proofs.Deformation
import Canon.Lemmas.StatementNotions.SmallHopf.HomogeneousBasis
import Canon.Lemmas.StatementNotions.Thickening.Cochain

/-!
# Descent of cochains to the small quantum group

Let `τ` be a two-cocycle of the small quantum group with trivial coefficients, and let `κ` be a
cochain on the De Concini–Kac form `U` with coboundary `τ` that vanishes on the central parameters.
Then `κ` is a lift of the map from `U` to the extension that belongs to `τ`. The lift maps the
`ℓ`-centre to scalars, so together with the torus it spans a subalgebra whose dimension is at most
that of the small quantum group. This subalgebra is a section of the extension, so `τ` is a
coboundary.

## Main result

* `StatementNotions.Thickening.exists_cochain_smallHopf`: `τ` is a coboundary.
-/

open Coalgebra QuantumGroup

noncomputable section

namespace StatementNotions.Thickening

open SmallHopf AzumayaFibre

/-- A subalgebra that maps onto an algebra of at least its dimension gives a section. -/
private theorem exists_section_of_finrank_le {k B H : Type*} [Field k] [Ring B] [Algebra k B]
    [Ring H] [Algebra k H] [Module.Finite k H] {p : B →ₐ[k] H} {S : Subalgebra k B}
    [Module.Finite k S] (hS : S.map p = ⊤) (h : Module.finrank k S ≤ Module.finrank k H) :
    ∃ σ : H →ₐ[k] B, ∀ x, p (σ x) = x := by
  have h1 : Function.Surjective (p.comp S.val) := fun x => by
    obtain ⟨y, hy, rfl⟩ := hS.ge (Algebra.mem_top (x := x))
    exact ⟨⟨y, hy⟩, rfl⟩
  have h2 : Module.finrank k S = Module.finrank k H :=
    le_antisymm h (LinearMap.finrank_le_finrank_of_surjective (f := (p.comp S.val).toLinearMap) h1)
  let e := AlgEquiv.ofBijective (p.comp S.val)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (p.comp S.val).toLinearMap) h2).2 h1, h1⟩
  exact ⟨S.val.comp e.symm.toAlgHom, e.apply_symm_apply⟩

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]
  {N : Type*} [AddCommGroup N] [Module ℂ N] {τ : SmallHopf G q →ₗ[ℂ] SmallHopf G q →ₗ[ℂ] N}
  {κ : Uq.deConciniKacSpecialization ℂ G.cartan q →ₗ[ℂ] N}

/-- A cochain of a cocycle that vanishes on the torus vanishes on the generators. -/
private theorem cochain_eq_zero (h0 : ∀ μ a, τ (K G q μ) a = 0 ∧ τ a (K G q μ) = 0)
    (hκ : ∀ a b, κ (a * b) = Uq.counitSpec ℂ G.cartan q a • κ b +
      Uq.counitSpec ℂ G.cartan q b • κ a + τ (specToSmallHopf G q a) (specToSmallHopf G q b))
    {w : List I} (hκ0 : ∀ j, κ (centralParameter G q w j) = 0) :
    (∀ i, κ (Uq.deConciniKacSpecialization.E ℂ G.cartan q i) = 0) ∧
      (∀ i, κ (Uq.deConciniKacSpecialization.F ℂ G.cartan q i) = 0) ∧
      ∀ μ, κ (Uq.deConciniKacSpecialization.K ℂ G.cartan q μ) = 0 := by
  have hl (μ x) : κ (Uq.deConciniKacSpecialization.K ℂ G.cartan q μ * x) =
      κ x + Uq.counitSpec ℂ G.cartan q x • κ (Uq.deConciniKacSpecialization.K ℂ G.cartan q μ) := by
    rw [hκ, specToSmallHopf_K, (h0 _ _).1, Uq.counitSpec_K, one_smul, add_zero]
  have hr (μ x) : κ (x * Uq.deConciniKacSpecialization.K ℂ G.cartan q μ) =
      Uq.counitSpec ℂ G.cartan q x • κ (Uq.deConciniKacSpecialization.K ℂ G.cartan q μ) + κ x := by
    rw [hκ, specToSmallHopf_K, (h0 _ _).2, Uq.counitSpec_K, one_smul, add_zero]
  have h1 {μ x} {c : ℂ} (hc : c ≠ 1) (hx : Uq.counitSpec ℂ G.cartan q x = 0)
      (h : Uq.deConciniKacSpecialization.K ℂ G.cartan q μ * x =
        c • (x * Uq.deConciniKacSpecialization.K ℂ G.cartan q μ)) : κ x = 0 := by
    have h2 := congrArg κ h
    rw [map_smul, hl, hr, hx, zero_smul, add_zero, zero_add] at h2
    have h3 : (1 - c) • κ x = 0 := by rw [sub_smul, one_smul, ← h2, sub_self]
    exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hc.symm)
  have hrep := (Uq.isRep_generators (k := ℂ) (q := q) (R := RootDatum.rootLattice G.cartan)).map
    (Uq.specHom (isGoodValue (G := G) (q := q)))
  simp only [Uq.specHom_E, Uq.specHom_F, Uq.specHom_K] at hrep
  have hc (i) : ((q ^ (RootDatum.rootLattice G.cartan).pairing i (Finsupp.single i 1) : ℂˣ) : ℂ) ≠
      1 := fun h => (isGoodValue (G := G) (q := q)).sub_inv_ne_zero i (by
    have h2 : (RootDatum.rootLattice G.cartan).pairing i (Finsupp.single i 1) = _ :=
      Uq.pairing_root_self i
    rw [h2, Units.val_eq_one, two_mul, zpow_add, ← eq_inv_iff_mul_eq_one, zpow_natCast] at h
    rw [← h, sub_self])
  refine ⟨fun i => h1 (hc i) (Uq.counitSpec_E i) (hrep.g_e _ i), fun i => h1 (hc i)
    (Uq.counitSpec_F i) ((hrep.g_f (-Finsupp.single i 1) i).trans (by rw [neg_neg]; rfl)), ?_⟩
  let f : (I →₀ ℤ) →+ N := .mk' (fun μ => κ (Uq.deConciniKacSpecialization.K ℂ G.cartan q μ))
    fun μ ν => by rw [hrep.g_add, hl, Uq.counitSpec_K, one_smul, add_comm]
  suffices h : f = 0 from DFunLike.congr_fun h
  refine Finsupp.addHom_ext' fun i => AddMonoidHom.ext_int ?_
  have h2 : κ 1 = 0 := by
    rw [← hrep.g_zero]
    exact f.map_zero
  have h3 : orderOf q • f (Finsupp.single i 1) = 0 := by
    rw [← map_nsmul, Finsupp.smul_single, nsmul_one]
    refine Eq.trans ?_ (hκ0 (.inr i))
    exact (sub_zero _).symm.trans ((congrArg _ h2.symm).trans (map_sub κ _ _).symm)
  rw [← Nat.cast_smul_eq_nsmul ℂ] at h3
  exact (smul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 (by have := hq.1.one_lt; omega))

section Section

variable {B : Type*} [Ring B] [Algebra ℂ B]
  {Φ : Uq.deConciniKacSpecialization ℂ G.cartan q →ₐ[ℂ] B} {w : List I}
  (hΦ : ∀ j, Φ (centralParameter G q w j) = 0)
include hΦ

/-- A map that kills the central parameters maps the `ℓ`-centre to scalars. -/
private theorem exists_algebraMap_eq {z : Uq.deConciniKacSpecialization ℂ G.cartan q}
    (hz : z ∈ Uq.deConciniKacSpecialization.lCenter ℂ G.cartan q w (orderOf q)) :
    ∃ c : ℂ, algebraMap ℂ B c = Φ z := by
  have h1 (i) : Φ (Uq.deConciniKacSpecialization.K ℂ G.cartan q
      (Finsupp.single i (orderOf q : ℤ))) = 1 := by
    rw [← sub_eq_zero, ← map_one Φ, ← map_sub]
    exact hΦ (.inr i)
  suffices h : _ ≤ (⊥ : Subalgebra ℂ B).comap Φ from Algebra.mem_bot.1 (h hz)
  refine Algebra.adjoin_le fun x hx => (Subalgebra.mem_comap _ _ _).2 ?_
  obtain ((⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩ := hx
  · have h : Φ (Uq.deConciniKacSpecialization.posRootVector ℂ G.cartan q w r ^ orderOf q) = 0 :=
      hΦ (.inl (.inl r))
    rw [h]
    exact zero_mem _
  · obtain ⟨c, -, h⟩ := Uq.exists_negRootVector_eq_smul G.isFiniteType
      (isGoodValue (G := G) (q := q)) w r
    have h2 : Φ (Uq.chevalleySpec ℂ G.cartan q
        (Uq.deConciniKacSpecialization.posRootVector ℂ G.cartan q w r) ^ orderOf q) = 0 :=
      hΦ (.inl (.inr r))
    dsimp only
    rw [h, smul_pow, map_smul, h2, smul_zero]
    exact zero_mem _
  · dsimp only
    rw [h1]
    exact one_mem _
  · have hrep := (Uq.isRep_generators (k := ℂ) (q := q) (R := RootDatum.rootLattice G.cartan)).map
      (Φ.comp (Uq.specHom (isGoodValue (G := G) (q := q))))
    simp only [AlgHom.comp_apply, Uq.specHom_K] at hrep
    have h2 := hrep.g_add (Finsupp.single i (-(orderOf q : ℤ))) (Finsupp.single i (orderOf q : ℤ))
    rw [← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, hrep.g_zero, h1, mul_one] at h2
    dsimp only
    rw [← h2]
    exact one_mem _

variable (hw : G.cartan.IsLongestWord w) {t : SmallHopf G q → B}
  (ht : ∀ μ ν, t (K G q μ * K G q ν) = t (K G q μ) * t (K G q ν))
  (hK : ∀ μ, Φ (Uq.deConciniKacSpecialization.K ℂ G.cartan q μ) =
    t (K G q (Uq.rootSum G.latticeDatum μ)))
include hw ht hK

/-- The images of the monomials with small exponents and the torus span the products. -/
private theorem exists_span {R : Type*} {z : R → Λ →+ ℤ} (hz : ∀ μ, ∃ r, K G q (z r) = K G q μ) :
    ∃ f : (Fin w.length → Fin (orderOf q)) × (Fin w.length → Fin (orderOf q)) × R → B, ∀ x μ,
      Φ x * t (K G q μ) ∈ Submodule.span ℂ (Set.range f) := by
  refine ⟨fun a => Φ (Uq.specMonomial G.isFiniteType isGoodValue hw
    (fun r => a.1 r, 0, fun r => a.2.1 r)) * t (K G q (z a.2.2)), fun x μ => ?_⟩
  have hx := (Uq.span_specMonomial G.isFiniteType isGoodValue hw).ge (Submodule.mem_top (x := x))
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨a, ν, b⟩, rfl⟩ := hx
    have hℓ : 0 < orderOf q := Nat.zero_lt_one.trans hq.1.one_lt
    obtain ⟨y, hy, h⟩ := Uq.exists_specMonomial_eq_mul G.isFiniteType hq.1.one_lt hq.1.odd
      hq.1.coprime isPrimitiveRoot isGoodValue hw a b ν
    obtain ⟨c, hc⟩ := exists_algebraMap_eq hΦ hy
    have h1 := Uq.specMonomial_mul_K G.isFiniteType (isGoodValue (G := G) (q := q)) hw
      (fun r => a r % orderOf q) (fun r => b r % orderOf q)
      (ν.mapRange (· % (orderOf q : ℤ)) (Int.zero_emod _)) 0
    rw [zero_add] at h1
    obtain ⟨r, hr⟩ := hz (Uq.rootSum G.latticeDatum
      (ν.mapRange (· % (orderOf q : ℤ)) (Int.zero_emod _)) + μ)
    have h2 {c : ℂ} (hc : c ≠ 0) {x y} (h : x = c • y) : Φ y = c⁻¹ • Φ x := by
      rw [h, map_smul, inv_smul_smul₀ hc]
    rw [h, map_mul, ← hc, ← Algebra.smul_def, h2 (Units.ne_zero _) h1, map_mul, hK, smul_mul_assoc,
      smul_mul_assoc, mul_assoc, ← ht, ← K_add, ← hr]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨(fun r => ⟨a r % orderOf q, Nat.mod_lt _ hℓ⟩,
        fun r => ⟨b r % orderOf q, Nat.mod_lt _ hℓ⟩, r), rfl⟩))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul, smul_mul_assoc]; exact Submodule.smul_mem _ c hx

/-- **Sections**: a lift of the map from `U_q` that kills the central parameters, and a lift of the
torus, give a section of a map to the small quantum group. -/
private theorem exists_section {p : B →ₐ[ℂ] SmallHopf G q}
    (hpΦ : ∀ x, p (Φ x) = specToSmallHopf G q x) (hpt : ∀ a, p (t a) = a) (ht1 : t 1 = 1)
    (hE : ∀ μ i, t (K G q μ) * Φ (Uq.deConciniKacSpecialization.E ℂ G.cartan q i) =
      ((q ^ μ (G.root i) : ℂˣ) : ℂ) • (Φ (Uq.deConciniKacSpecialization.E ℂ G.cartan q i) *
        t (K G q μ)))
    (hF : ∀ μ i, t (K G q μ) * Φ (Uq.deConciniKacSpecialization.F ℂ G.cartan q i) =
      ((q ^ (-μ (G.root i)) : ℂˣ) : ℂ) • (Φ (Uq.deConciniKacSpecialization.F ℂ G.cartan q i) *
        t (K G q μ))) :
    ∃ σ : SmallHopf G q →ₐ[ℂ] B, ∀ x, p (σ x) = x := by
  let X : Set B := Set.range (fun i => Φ (Uq.deConciniKacSpecialization.E ℂ G.cartan q i)) ∪
    Set.range (fun i => Φ (Uq.deConciniKacSpecialization.F ℂ G.cartan q i)) ∪
      Set.range fun μ => t (K G q μ)
  have hX : (Algebra.adjoin ℂ X).map p = ⊤ := by
    rw [AlgHom.map_adjoin]
    refine eq_top_iff.2 fun x _ => triangular_induction (p := (· ∈ Algebra.adjoin ℂ (p '' X)))
      (fun _ _ => add_mem) (fun f hf k hk g hg => mul_mem (mul_mem ?_ ?_) ?_) x
    · refine Algebra.adjoin_mono ?_ hf
      rintro _ ⟨i, rfl⟩
      exact ⟨_, .inl (.inr ⟨i, rfl⟩), (hpΦ _).trans (specToSmallHopf_F i)⟩
    · refine Algebra.adjoin_mono ?_ hk
      rintro _ ⟨i, rfl⟩
      exact ⟨_, .inr ⟨i, rfl⟩, hpt _⟩
    · refine Algebra.adjoin_mono ?_ hg
      rintro _ ⟨i, rfl⟩
      exact ⟨_, .inl (.inl ⟨i, rfl⟩), (hpΦ _).trans (specToSmallHopf_E i)⟩
  have hX' : ∀ a ∈ Submonoid.closure X, ∃ x μ, Φ x * t (K G q μ) = a := by
    intro a ha
    induction ha using Submonoid.closure_induction_right with
    | one => exact ⟨1, 0, by rw [map_one, one_mul, K_zero, ht1]⟩
    | mul_right a _ b hb ha =>
      obtain ⟨x, μ, rfl⟩ := ha
      obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨ν, rfl⟩ := hb
      · refine ⟨((q ^ μ (G.root i) : ℂˣ) : ℂ) •
          (x * Uq.deConciniKacSpecialization.E ℂ G.cartan q i), μ, ?_⟩
        rw [map_smul, map_mul, mul_assoc, hE, smul_mul_assoc, mul_smul_comm, mul_assoc]
      · refine ⟨((q ^ (-μ (G.root i)) : ℂˣ) : ℂ) •
          (x * Uq.deConciniKacSpecialization.F ℂ G.cartan q i), μ, ?_⟩
        rw [map_smul, map_mul, mul_assoc, hF, smul_mul_assoc, mul_smul_comm, mul_assoc]
      · exact ⟨x, μ + ν, by rw [K_add, ht, mul_assoc]⟩
  have : NeZero (orderOf q) := ⟨(Nat.zero_lt_one.trans hq.1.one_lt).ne'⟩
  obtain ⟨z, hz⟩ := exists_K_eq (G := G) (q := q)
  obtain ⟨f, hf⟩ := exists_span hΦ hw ht hK hz
  have h : Subalgebra.toSubmodule (Algebra.adjoin ℂ X) ≤ Submodule.span ℂ (Set.range f) := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro a ha
    obtain ⟨x, μ, rfl⟩ := hX' a ha
    exact hf x μ
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
  have := Submodule.finiteDimensional_of_le h
  obtain ⟨b, -⟩ := exists_basis (q := q) hw
  refine exists_section_of_finrank_le hX ?_
  refine (Submodule.finrank_mono h).trans ((finrank_range_le_card _).trans ?_)
  rw [Module.finrank_eq_card_basis b]
  simp [ZMod.card]

end Section

/-- **Descent**: if the cochain of a cocycle vanishes on the central parameters, the cocycle is a
coboundary on the small quantum group. -/
theorem exists_cochain_smallHopf {w : List I} (hw : G.cartan.IsLongestWord w)
    (hτ : ∀ a b c, counit (R := ℂ) a • τ b c + τ a (b * c) =
      τ (a * b) c + counit (R := ℂ) c • τ a b)
    (hκ : ∀ a b, κ (a * b) = Uq.counitSpec ℂ G.cartan q a • κ b +
      Uq.counitSpec ℂ G.cartan q b • κ a + τ (specToSmallHopf G q a) (specToSmallHopf G q b))
    (hκ0 : ∀ j, κ (centralParameter G q w j) = 0) :
    ∃ κ' : SmallHopf G q →ₗ[ℂ] N, ∀ a b, κ' (a * b) =
      counit (R := ℂ) a • κ' b + counit (R := ℂ) b • κ' a + τ a b := by
  obtain ⟨c, τ', h1, hτ', h0⟩ := exists_normalized_smallHopf hτ
  let κ₁ := κ + c ∘ₗ (specToSmallHopf G q).toLinearMap
  have hκ₁ (a b) : κ₁ (a * b) = Uq.counitSpec ℂ G.cartan q a • κ₁ b +
      Uq.counitSpec ℂ G.cartan q b • κ₁ a +
        τ' (specToSmallHopf G q a) (specToSmallHopf G q b) := by
    simp only [κ₁, LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, hκ,
      h1, counit_specToSmallHopf, smul_add]
    abel
  have hκ₁0 (j) : κ₁ (centralParameter G q w j) = 0 := by
    rw [LinearMap.add_apply, hκ0, zero_add, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      specToSmallHopf_centralParameter hw, map_zero]
  obtain ⟨hE, hF, hK⟩ := cochain_eq_zero h0 hκ₁ hκ₁0
  obtain ⟨B, _, _, p, s, hp, hs⟩ :=
    exists_extension (ε := Bialgebra.counitAlgHom ℂ (SmallHopf G q)) hτ'
  obtain ⟨Φ, hΦ⟩ := exists_lift hp hs (specToSmallHopf G q) (κ := κ₁) fun a b => by
    rw [hκ₁, ← counit_specToSmallHopf, ← counit_specToSmallHopf]
    rfl
  obtain ⟨σ, hσ⟩ := exists_section (t := fun a => s (a, 0)) (p := p)
    (fun j => by
      rw [hΦ, hκ₁0, specToSmallHopf_centralParameter hw]
      exact map_zero s)
    hw (fun μ ν => by
      rw [extension_mul_left hs (counit_K μ) fun a => (h0 μ a).1, smul_zero, add_zero])
    (fun μ => by rw [hΦ, hK, specToSmallHopf_K]) (fun x => by rw [hΦ, hp]) (fun a => hp _)
    (extension_one hs fun a => by
      rw [← K_zero]
      exact (h0 0 a).1)
    (fun μ i => by
      rw [hΦ, hE, specToSmallHopf_E]
      exact extension_semiconj hs (counit_K μ) (h0 μ) 0 (counit_E i) (K_mul_E μ i))
    fun μ i => by
      rw [hΦ, hF, specToSmallHopf_F]
      exact extension_semiconj hs (counit_K μ) (h0 μ) 0 (counit_F i) (K_mul_F μ i)
  obtain ⟨κ', h⟩ := exists_cochain_of_lift hp hs σ hσ
  refine ⟨κ' - c, fun a b => ?_⟩
  rw [LinearMap.sub_apply, h, h1]
  simp only [LinearMap.sub_apply, smul_sub, Bialgebra.counitAlgHom_apply]
  abel

end StatementNotions.Thickening
