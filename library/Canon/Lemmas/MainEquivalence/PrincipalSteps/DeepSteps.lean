import Canon.Lemmas.MainEquivalence.CurveBundle.DeepParts
import Canon.Lemmas.MainEquivalence.PrincipalSteps.BundleSteps
import Canon.Lemmas.MainEquivalence.PrincipalSteps.TwistTests
import Canon.Lemmas.MainEquivalence.PrincipalSteps.TypeTwists

/-!
# Principal open sets of deep sequences

A deep sequence of degrees exhausts the stack of bundles on a curve by open parts. If it has
finitely many types up to twists, then all steps have the same number of principal open sets.

## Main results

* `MainEquivalence.exists_forall_isPrincipalStep`: steps of one type.
* `MainEquivalence.DeepSequence.exists_isPrincipalStep`: all steps.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet CurveField HopfAlgebra TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG DerivedGeometry LanglandsSpectral
open PositiveGradedBialgebra SatakeTheory.Parabolic
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {U U' : ObjectProperty X.obj}

/-- Points over the zero ring lie in every open part. -/
theorem IsOpenPart.of_subsingleton (hU : X.IsOpenPart U) (x : X.obj) [Subsingleton (X.p.obj x)] :
    U x := by
  have : Algebra.FiniteType k (X.p.obj x) := inferInstance
  obtain ⟨I, hI⟩ := hU.exists_ideal x
  exact (hI x (𝟙 x)).2 (Subsingleton.elim _ _)

/-- Nothing new is a step with any number of principal open sets. -/
theorem isPrincipalStep_of_le (hU' : X.IsOpenPart U') (h : U' ≤ U) (N : ℕ) :
    X.IsPrincipalStep N U U' := fun x _ p ↦ by
  refine ⟨x, 𝟙 x, ?_, ?_, 0, fun z f ↦ ⟨fun ⟨i, hi⟩ ↦ ?_, fun _ h₁ h₂ ↦ (h₂ (h z h₁)).elim⟩⟩
  · rw [X.p.map_id]
    exact .id _
  · rw [X.p.map_id]
    exact ⟨p, rfl⟩
  · have := subsingleton_iff_zero_eq_one.1 (isUnit_zero_iff.1 ((map_zero (X.p.map f).hom) ▸ hi))
    exact hU'.of_subsingleton z

/-- The number of principal open sets may be enlarged. -/
theorem IsPrincipalStep.mono {N N' : ℕ} (h : X.IsPrincipalStep N U U') (hU' : X.IsOpenPart U')
    (hN : N ≤ N') : X.IsPrincipalStep N' U U' := fun x _ p ↦ by
  obtain ⟨y, g, hg, hp, f, hf⟩ := h x p
  refine ⟨y, g, hg, hp, fun i ↦ if hi : i < N then f ⟨i, hi⟩ else 0, fun z h ↦
    ⟨fun ⟨i, hi⟩ ↦ ?_, fun h₁ h₂ h₃ ↦ ((hf z h).2 h₁ h₂ h₃).imp' (Fin.castLE hN) fun i hi ↦ ?_⟩⟩
  · dsimp only at hi
    split_ifs at hi with hiN
    · exact (hf z h).1 ⟨_, hi⟩
    · have := subsingleton_iff_zero_eq_one.1 (isUnit_zero_iff.1 ((map_zero (X.p.map h).hom) ▸ hi))
      exact hU'.of_subsingleton z
  · simpa using hi

end DerivedGeometry.ClassicalPrestack

namespace MainEquivalence

section Line

variable {k H Λ F : Type u} {ι Y : Type*} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] {D : CellDatum k H ι Λ Y} [D.P.IsReduced]
  {b : D.P.Base} [Field F] [Algebra k F] [IsCurveField k F] {C : TwoChartCurve k}
  [IsLocalRing (C.Jets 1)] {ψ : k ⊗[k] C.A →ₐ[k] F}

/-- **Finitely many subspaces test the bundles with given degrees** and their twists. -/
theorem exists_subspaces_lineDegreeLE (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
    (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.coord k)))) {n : ℕ} {c : Fin n → Fin n → H}
    {χ : Fin n → Λ} (hc : FDComod.IsComatrix (k := k) c)
    (hχ : ∀ p q, D.torus (c p q) = if p = q then AddMonoidAlgebra.single (χ p) 1 else 0)
    {S : Set (Λ →+ ℤ)} (hS : S.Finite) (θ : ℤ) :
    ∃ N : ℕ, ∀ (ν : Λ →+ ℤ) (a : ℤ), (∀ p, ν (χ p) ≤ a) → ∃ M : ℤ, ∀ m ≥ M, ∃ E : ℕ, ∀ e ≥ E,
      ∃ 𝓛 : Fin N → Submodule k (Fin n → C.Jets e),
        (∀ j, Module.finrank k
          ((𝓛 j).map (C.multiples e fun _ ↦ (m - (θ + δ * a - 1) / δ).toNat).mkQ) ≤
            genus k F + ((θ + δ * a - 1) % δ).toNat) ∧
        ∀ (W : TwoChartTorsor (H ⧸ fixedIdeal (innerAction D.torus) ν) C k)
          (T₀ T : TwoChartTorsor H C k),
          Nonempty (FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) _) T₀ W) →
          Nonempty (FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) _) T W.divisorTwist) →
          (∃ μ ∈ S, D.HasDegrees b (BialgHom.id k H) ψ T₀ μ) →
          T₀.LineDegreeLE c δ (genus k F) θ →
          ∀ f : T.JetFrame e, Function.Injective (f.values c m) ∧
            ∃ j, IsCompl (LinearMap.range (f.values c m)) (𝓛 j) := by
  obtain ⟨r, -, V, -⟩ := exists_weightRep D.torus
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  have hδ₁ : (1 : ℤ) ≤ δ := hδ ▸ (poleDivisor_spec (k := k) hψ.transcendental).2.2
  obtain ⟨K, hK⟩ := ((hS.prod (Set.finite_univ (α := Fin n))).image
    fun p ↦ |p.1 (χ p.2)|).bddAbove
  have hK (μ) (hμ : μ ∈ S) (p) : |μ (χ p)| ≤ K := hK ⟨(μ, p), ⟨hμ, Set.mem_univ p⟩, rfl⟩
  let m₀ := (θ - 1) / δ
  let A := max m₀ (2 * genus k F + max K 0)
  let B := max (-m₀) (K + 1)
  obtain ⟨N, hN⟩ := exists_subspaces (C := C) V hc hχ (A := A) (B := B) (m₀ := m₀)
    (le_max_left _ _) (neg_le.1 (le_max_left _ _)) (genus k F + ((θ - 1) % δ).toNat)
  refine ⟨N, fun ν a ha ↦ ⟨A + a, fun m hm ↦ ⟨max 1 (Finset.univ.sup fun p ↦
    (m - ν (χ p) + B).toNat), fun e he ↦ ?_⟩⟩⟩
  have h₀ : θ + δ * a - 1 = θ - 1 + a * δ := by ring
  rw [h₀, Int.add_mul_ediv_right _ _ (by omega), Int.add_mul_emod_self_right, ← sub_sub]
  obtain ⟨𝓛, h𝓛, h⟩ := hN ν a m e (by omega) ha hm fun p ↦ by
    have := (Finset.le_sup (f := fun p ↦ (m - ν (χ p) + B).toNat) (Finset.mem_univ p)).trans
      ((le_max_right _ _).trans he)
    omega
  refine ⟨𝓛, h𝓛, fun W T₀ T r₀ r ⟨μ, hμ, hT₀⟩ hθ ↦ h W T₀ T r₀ r ?_ ?_ hθ⟩
  · refine hT₀.surjective_cech hc hχ (e := id) Function.injective_id hψ hc fun p ↦ ?_
    have h1 := (le_abs_self _).trans (hK μ hμ p)
    have h2 := le_max_left K 0
    have h3 : 2 * (genus k F : ℤ) + max K 0 ≤ A := le_max_right _ _
    have h4 : (0 : ℤ) ≤ A := le_trans (by positivity) h3
    have h5 := le_mul_of_one_le_right h4 hδ₁
    rw [← hδ, id_eq]
    linarith
  · refine hT₀.sections_eq_bot hc hχ (e := id) Function.injective_id hψ hc fun p ↦ ?_
    have h1 := neg_le.1 ((neg_le_abs _).trans (hK μ hμ p))
    have h3 : K + 1 ≤ B := le_max_right _ _
    have h4 := (abs_nonneg _).trans (hK μ hμ p)
    have h5 := le_mul_of_one_le_right (by linarith : 0 ≤ B) hδ₁
    rw [← hδ, id_eq, neg_mul]
    linarith

end Line

section Steps

variable {k H Λ F : Type u} {ι Y : Type*} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] (hH : IsReductive k H) {b : D.P.Base}
  {n : b.support → ℕ} (V : ∀ i : b.support, D.FundamentalRep b i (n i)) [Field F] [Algebra k F]
  [IsCurveField k F] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} [IsLocalRing (C.toTwoChartCurve.Jets 1)]
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ)
  {δ : ℕ} (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  {r : ℕ} {κ : Fin r → H} {χ : Fin r → Λ}
  (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
  (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1)
  (hχ : ∀ x : Λ, ∃ N : ℕ, 0 < N ∧
    N • x ∈ AddSubgroup.closure (Set.range D.P.root ∪ Set.range χ))

include hH hψ hδ hκ hκχ hχ

/-- **Steps of one type** have the same number of principal open sets. -/
theorem exists_forall_isPrincipalStep : ∃ N : ℚ, ∀ (J : Set b.support) (θ : b.support → ℤ)
    (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, CellDatum.weightMatrix V i j * θ j) →
    ∃ N' : ℕ, ∀ ν : Λ →+ ℤ, (∀ j : b.support, 0 ≤ ν (D.P.root j)) →
      (∀ j ∉ J, ν (D.P.root j) = 0) →
      ∀ {U U' : ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))},
        (∀ e, D.HasDegreesLE V κ δ (genus k F) (fun i ↦ θ i + δ * ν ((V i).weight 0))
          (fun a ↦ d a + δ * ν (χ a)) (restriction C e).family → U' e) →
        (∀ e, Function.Bijective (algebraMap k e.algebra) → U' e → ¬ U e →
          D.HasDegreesLE V κ δ (genus k F) (fun i ↦ θ i + δ * ν ((V i).weight 0))
            (fun a ↦ d a + δ * ν (χ a)) (restriction C e).family ∧
          ∀ j ∈ J, ¬ (restriction C e).family.LineDegreeLE (V j).c δ (genus k F)
            (θ j + δ * ν ((V j).weight 0) - 1)) →
        (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).IsPrincipalStep N' U U' := by
  have := hH.1
  obtain ⟨N, hN⟩ := CellDatum.exists_forall_divisorTwist hψ hH V hκ hκχ hδ
  refine ⟨N, fun J θ d hθ ↦ ?_⟩
  have hS : (D.degreeSet V χ (genus k F) J θ d).Finite :=
    (CellDatum.finite_degrees V hχ (genus k F) θ d).subset fun μ hμ ↦ ⟨hμ.1, hμ.2.1, hμ.2.2.2⟩
  let I := b.support ⊕ Fin r ⊕ Fin r
  let n' : I → ℕ := Sum.elim (fun i ↦ n i + 1) fun _ ↦ 1
  let c : ∀ i : I, Fin (n' i) → Fin (n' i) → H := Sum.rec (fun i ↦ (V i).c)
    (Sum.rec (fun a _ _ ↦ κ a) fun a _ _ ↦ antipode k (κ a))
  let χ' : ∀ i : I, Fin (n' i) → Λ := Sum.rec (fun i ↦ (V i).weight)
    (Sum.rec (fun a _ ↦ χ a) fun a _ ↦ -χ a)
  let ω : I → Λ := Sum.elim (fun i ↦ (V i).weight 0) (Sum.elim χ (-χ))
  let θ' : I → ℤ := Sum.elim θ (Sum.elim d (-d))
  have hκχ' (a) : D.torus (antipode k (κ a)) = AddMonoidAlgebra.single (-χ a) 1 := by
    simp [LanglandsSpectral.map_antipode, hκχ, AddMonoidAlgebra.antipode_single]
  have hc : ∀ i, FDComod.IsComatrix (k := k) (c i) := Sum.rec (fun i ↦ (V i).isComatrix)
    (Sum.rec hκ fun a ↦ (hκ a).transpose_antipode)
  have hcχ : ∀ i p q, D.torus (c i p q) = if p = q then AddMonoidAlgebra.single (χ' i p) 1 else 0 :=
    Sum.rec (fun i ↦ (V i).torus_c) (Sum.rec
      (fun a p q ↦ (hκχ a).trans (if_pos (Subsingleton.elim (α := Fin 1) p q)).symm)
      fun a p q ↦ (hκχ' a).trans (if_pos (Subsingleton.elim (α := Fin 1) p q)).symm)
  have hle {R : Type u} [CommRing R] [Algebra k R] (T : TwoChartTorsor H C.toTwoChartCurve R)
      (ν : Λ →+ ℤ) : D.HasDegreesLE V κ δ (genus k F) (fun i ↦ θ i + δ * ν ((V i).weight 0))
        (fun a ↦ d a + δ * ν (χ a)) T ↔
          ∀ i, T.LineDegreeLE (c i) δ (genus k F) (θ' i + δ * ν (ω i)) := by
    have h (a) : -(d a + δ * ν (χ a)) = θ' (.inr (.inr a)) + δ * ν (ω (.inr (.inr a))) := by
      simp [θ', ω, add_comm]
    exact ⟨fun hT ↦ Sum.rec hT.weight_le (Sum.rec hT.character_le fun a ↦ h a ▸ hT.le_character a),
      fun hT ↦ ⟨fun i ↦ hT (.inl i), fun a ↦ hT (.inr (.inl a)),
        fun a ↦ (h a).symm ▸ hT (.inr (.inr a))⟩⟩
  choose N' hN' using fun i ↦ exists_subspaces_lineDegreeLE (b := b) hψ hδ (hc i) (hcχ i) hS (θ' i)
  refine ⟨Nat.card (∀ i, Fin (N' i)), fun ν hν hνJ U U' hU' hU ↦ isPrincipalStep_of_subspaces
    (S := {T | ∃ (W : TwoChartTorsor (H ⧸ fixedIdeal (innerAction D.torus) ν) C.toTwoChartCurve k)
        (T₀ : TwoChartTorsor H C.toTwoChartCurve k),
        Nonempty (FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) _) T₀ W) ∧
        Nonempty (FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) _) T W.divisorTwist) ∧
        (∃ μ ∈ D.degreeSet V χ (genus k F) J θ d, D.HasDegrees b (BialgHom.id k H) ψ T₀ μ) ∧
        ∀ i, T₀.LineDegreeLE (c i) δ (genus k F) (θ' i)})
    hc (fun i ↦ ?_) (fun e he ↦ hU' e ((hle _ ν).2 he)) fun e T he he' u hk ↦ ?_⟩
  · have hω (i : b.support) (p : Fin (n i + 1)) : ν ((V i).weight p) ≤ ν ((V i).weight 0) := by
      by_cases hp : p = 0
      · rw [hp]
      obtain ⟨m, -, h⟩ := (V i).exists_eq_add p hp
      rw [h, map_add, map_sum]
      refine le_add_of_nonneg_right (Finset.sum_nonneg fun j hj ↦ ?_)
      rw [map_nsmul]
      exact nsmul_nonneg (hν ⟨j, hj⟩) _
    obtain ⟨M, hM⟩ := hN' i ν (ν (ω i)) (Sum.rec (motive := fun i ↦ ∀ p, ν (χ' i p) ≤ ν (ω i)) hω
      (Sum.rec (fun a p ↦ le_rfl) fun a p ↦ le_rfl) i)
    refine ⟨M, fun m hm ↦ (hM m hm).imp fun E hE e he ↦ (hE e he).imp fun 𝓛 h ↦ ⟨h.1, ?_⟩⟩
    rintro T ⟨W, T₀, r₀, r, hμ, hT₀⟩
    exact h.2 W T₀ T r₀ r hμ (hT₀ i)
  · obtain ⟨h₁, h₂⟩ := hU e hk he he'
    have hT (i m q) := u.cohomologyLE_iff hk (hc i) m q
    obtain ⟨W, T₀, μ, r₀, r, hT₀, hμ, hle₀⟩ := hN hθ hν hνJ T
      ((hle T ν).2 fun i ↦ (hT i _ _).1 ((hle _ ν).1 h₁ i)) fun j hj h ↦
        h₂ j hj ((hT (.inl j) _ _).2 h)
    exact ⟨W, T₀, r₀, r, ⟨μ, hμ, hT₀⟩, by
      have := (hle T₀ 0).1 (by simpa using hle₀)
      simpa using this⟩

/-- **One number of principal open sets for all steps** of a deep sequence with finitely many types
up to twists. -/
theorem DeepSequence.exists_isPrincipalStep :
    ∃ N : ℚ, ∀ q : DeepSequence (CellDatum.weightMatrix V) N r, q.HasFiniteTypes V δ χ →
      ∃ N' : ℕ, ∀ m, (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).IsPrincipalStep N'
        (q.part V κ δ (genus k F) C m) (q.part V κ δ (genus k F) C (m + 1)) := by
  obtain ⟨N₁, hN₁⟩ := exists_forall_isPrincipalStep hH V hψ hδ hκ hκχ hχ
  obtain ⟨N₂, hN₂⟩ := exists_forall_not_part_iff V hκ hH hψ hδ hκχ
  refine ⟨max N₁ N₂, fun q ⟨E, hE⟩ ↦ ?_⟩
  let q' : DeepSequence (CellDatum.weightMatrix V) N₂ r :=
    { q with deep := fun m hm i ↦ (le_max_right _ _).trans (q.deep m hm i) }
  classical
  choose n hn using fun m (hm : m ∈ q.S) ↦ hN₁ (q.J m) (q.θ m) (q.d m)
    fun i ↦ (le_max_left _ _).trans (q.deep m hm i)
  refine ⟨E.sup fun m ↦ if hm : m ∈ q.S then n m hm else 0, fun m ↦ ?_⟩
  have hopen := q.isOpenPart_part V (δ := δ) (g := genus k F) (C := C) hκ (m + 1)
  by_cases hm : m ∈ q.S
  · obtain ⟨m₀, hE₀, hm₀, hJ, ν, hνJ, hν, hθ, hd⟩ := hE m hm
    have hn := hn m₀ hm₀ ν hν (hJ ▸ hνJ) (U := q.part V κ δ (genus k F) C m)
      (U' := q.part V κ δ (genus k F) C (m + 1))
    simp only [← hθ, ← hd, ← hJ] at hn
    refine (hn (fun e he y f _ ↦ ⟨⟨m, hm, m.lt_succ_self⟩,
      (CellDatum.isOpenPart_hasDegreesLE V hκ _ _ _).of_hom f he⟩)
      fun e he h₁ h₂ ↦ (hN₂ q' hm he h₁).1 h₂).mono hopen ?_
    have := Finset.le_sup (f := fun m ↦ if hm : m ∈ q.S then n m hm else 0) hE₀
    rwa [dif_pos hm₀] at this
  · refine ClassicalPrestack.isPrincipalStep_of_le hopen (fun e h y f hy ↦ ?_) _
    obtain ⟨⟨l, hl, hlm⟩, h'⟩ := h y f hy
    exact ⟨⟨l, hl, (Nat.lt_succ_iff.1 hlm).lt_of_ne fun h ↦ hm (h ▸ hl)⟩, h'⟩

end Steps

end MainEquivalence

end
