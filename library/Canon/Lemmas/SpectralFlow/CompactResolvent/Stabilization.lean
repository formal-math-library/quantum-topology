/-
The spectral flow of block triangular families of operators with compact resolvent.
-/
import Canon.Lemmas.SpectralFlow.CompactResolvent.Congruence
import Canon.Lemmas.SpectralFlow.DirectSum
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Stabilisation

A Hilbert space `𝓗₁` sits isometrically in `𝓗`, compatibly with the domains of operators with
compact resolvent.  A family in `𝓗` which is the sum of a family in `𝓗₁` and a fixed operator on
the orthogonal complement has the flow of the former.  So has a family `T₀ + ι K π` whose fixed
part `T₀` has an invertible complementary block and Schur complement `E₀`: it is congruent to the
sum of `E₀ + K` and that block, by a congruence which is connected to the identity.

## Main results

* `SpectralFlow.CompactResolvent.segmentFlow_eq_of_blockDiagonal`: the split case.
* `SpectralFlow.CompactResolvent.segmentFlow_eq_of_triangular`: the triangular case.
-/

open Module Filter Topology Set AffineMap ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow.CompactResolvent

variable {X X₁ 𝓗 𝓗₁ Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
  [NormedAddCommGroup 𝓗₁] [InnerProductSpace ℝ 𝓗₁] [CompleteSpace 𝓗₁]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {j : X →L[ℝ] 𝓗} {j₁ : X₁ →L[ℝ] 𝓗₁} (ι : 𝓗₁ →ₗᵢ[ℝ] 𝓗) (ιX : X₁ →L[ℝ] X) (π : X →L[ℝ] X₁)

omit [CompleteSpace X] [CompleteSpace X₁] in
theorem adjoint_isometry_apply (w : 𝓗₁) : adjoint ι.toContinuousLinearMap (ι w) = w := by
  refine ext_inner_right ℝ fun v => ?_
  rw [adjoint_inner_left]
  exact ι.inner_map_map w v

omit [CompleteSpace X] [CompleteSpace X₁] in
theorem proj_comp_incl (hinj : Function.Injective j₁) (hι : ∀ σ, j (ιX σ) = ι (j₁ σ))
    (hπ : ∀ a, adjoint ι.toContinuousLinearMap (j a) = j₁ (π a)) (σ : X₁) : π (ιX σ) = σ :=
  hinj (by rw [← hπ, hι, adjoint_isometry_apply])

omit [CompleteSpace X] [CompleteSpace X₁] [CompleteSpace 𝓗] [CompleteSpace 𝓗₁] in
/-- The identity plus a map of square zero is bijective. -/
theorem bijective_id_add_of_sq_zero {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (N : Z →L[ℝ] Z) (hN : ∀ z, N (N z) = 0) :
    Function.Bijective (ContinuousLinearMap.id ℝ Z + N) :=
  Function.bijective_iff_has_inverse.2 ⟨fun z => z - N z,
    fun z => by simp [hN], fun z => by simp [hN]⟩

variable {S : Y → X →L[ℝ] 𝓗} {E : Y → X₁ →L[ℝ] 𝓗₁} {C : Set Y}

/-- **A split family has the flow of its varying summand.** -/
theorem segmentFlow_eq_of_blockDiagonal (hι : ∀ σ, j (ιX σ) = ι (j₁ σ))
    (hπ : ∀ a, adjoint ι.toContinuousLinearMap (j a) = j₁ (π a)) (hC : Convex ℝ C)
    (hScr : ∀ p ∈ C, CompactResolvent j (S p))
    (hE : ContinuousOn E C) (hEcr : ∀ p ∈ C, CompactResolvent j₁ (E p)) (C₀ : X →L[ℝ] 𝓗)
    (hSE : ∀ p ∈ C, ∀ a, S p a = ι (E p (π a)) + C₀ (a - ιX (π a)))
    (hC₀ : ∀ b, π b = 0 → adjoint ι.toContinuousLinearMap (C₀ b) = 0)
    {x y : Y} (hx : x ∈ C) (hy : y ∈ C) : segmentFlow j S x y = segmentFlow j₁ E x y := by
  set P := adjoint ι.toContinuousLinearMap with hP
  set H₂ : Submodule ℝ 𝓗 := LinearMap.ker (P : 𝓗 →ₗ[ℝ] 𝓗₁)
  set Y₀ : Submodule ℝ X := LinearMap.ker (π : X →ₗ[ℝ] X₁)
  have hPι : ∀ w, P (ι w) = w := adjoint_isometry_apply ι
  have hinj₁ := (hEcr x hx).injective
  have hinj := (hScr x hx).injective
  have hπι : ∀ σ, π (ιX σ) = σ := proj_comp_incl ι ιX π hinj₁ hι hπ
  set f : Y₀ →ₗ[ℝ] H₂ := ((j : X →ₗ[ℝ] 𝓗).comp Y₀.subtype).codRestrict H₂ fun b => by
    show P (j b.1) = 0
    rw [hπ, show π b.1 = 0 from b.2, map_zero]
  set g : Y₀ →ₗ[ℝ] H₂ := ((C₀ : X →ₗ[ℝ] 𝓗).comp Y₀.subtype).codRestrict H₂ fun b => hC₀ b.1 b.2
  set T₂ : H₂ →ₗ.[ℝ] H₂ := (LinearMap.range (f.prod g)).toLinearPMap with hT₂
  have hf : Function.Injective f := fun a b h => Subtype.ext (hinj (congrArg Subtype.val h))
  set U : (𝓗₁ × H₂) ≃ₗ[ℝ] 𝓗 := LinearEquiv.ofBijective
    (ι.toLinearMap.coprod H₂.subtype) ⟨by
      refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
      simp only [LinearMap.coprod_apply, LinearIsometry.coe_toLinearMap, Submodule.subtype_apply]
        at hp
      have h1 : p.1 = 0 := by
        have := congrArg P hp
        rwa [map_add, hPι, show P p.2.1 = 0 from p.2.2, add_zero, map_zero] at this
      exact Prod.ext h1 (Subtype.ext (by simpa [h1] using hp)), fun v =>
      ⟨(P v, ⟨v - ι (P v), show P (v - ι (P v)) = 0 by rw [map_sub, hPι, sub_self]⟩), by simp⟩⟩
    with hU
  have hUapply : ∀ p, U p = ι p.1 + p.2.1 := fun p => rfl
  have heig : ∀ p ∈ C, ∀ μ, eigenspace (toPMap j (S p)) μ =
      (eigenspace (directSum (toPMap j₁ (E p)) T₂) μ).map (U : 𝓗₁ × H₂ →ₗ[ℝ] 𝓗) := by
    intro p hp μ
    rw [eigenspace_directSum, eigenspace_toPMap hinj, eigenspace_toPMap (hEcr p hp).injective, hT₂,
      eigenspace_range_prod f g hf]
    ext v
    simp only [Submodule.mem_map, Submodule.mem_prod, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, sub_eq_zero, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [hSE p hp] at ha
      have hb : π (a - ιX (π a)) = 0 := by rw [map_sub, hπι, sub_self]
      have h1 : E p (π a) = μ • j₁ (π a) := by
        have := congrArg P ha
        rwa [map_add, hPι, hC₀ _ hb, add_zero, map_smul, hπ] at this
      refine ⟨(j₁ (π a), f ⟨a - ιX (π a), hb⟩), ⟨⟨π a, h1, rfl⟩, ⟨_, ?_, rfl⟩⟩, ?_⟩
      · refine Subtype.ext ?_
        show C₀ (a - ιX (π a)) = μ • j (a - ιX (π a))
        rw [h1, map_smul] at ha
        rw [map_sub j, hι, smul_sub, ← ha]
        abel
      · rw [hUapply]
        show ι (j₁ (π a)) + j (a - ιX (π a)) = j a
        rw [map_sub, hι]
        abel
    · rintro ⟨⟨w, z⟩, ⟨⟨σ, hσ, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
      refine ⟨ιX σ + b.1, ?_, ?_⟩
      · have hb' : C₀ b.1 = μ • j b.1 := congrArg Subtype.val hb
        rw [hSE p hp, map_add π, hπι, show π b.1 = 0 from b.2, add_zero, add_sub_cancel_left, hσ,
          hb', map_smul, map_add, hι, smul_add]
      · rw [hUapply, map_add, hι]
        rfl
  -- the constant summand has flow zero
  obtain ⟨a, ha, -, ha1, ha2⟩ := (hScr x hx).exists_pos_level one_pos
  have hle : ∀ μ, (eigenspace T₂ μ).map H₂.subtype ≤ eigenspace (toPMap j (S x)) μ := by
    rintro μ _ ⟨z, hz, rfl⟩
    rw [heig x hx]
    refine ⟨(0, z), ?_, by simp [hUapply]⟩
    rw [eigenspace_directSum]
    exact ⟨Submodule.zero_mem _, hz⟩
  have hbot : ∀ μ : ℝ, Function.Injective ⇑(S x - μ • j) → eigenspace T₂ μ = ⊥ := fun μ h => by
    have := (hle μ).trans_eq ((eigenspace_toPMap_eq_bot_iff hinj).2 h)
    rw [le_bot_iff, ← Submodule.map_bot H₂.subtype] at this
    exact Submodule.map_injective_of_injective H₂.injective_subtype this
  have hfin : FiniteDimensional ℝ (spectralSubspace T₂ (Icc (-a) a)) := by
    have := (hScr x hx).finiteDimensional_spectralSubspace (-a) a
    have hmap : (spectralSubspace T₂ (Icc (-a) a)).map H₂.subtype ≤
        spectralSubspace (toPMap j (S x)) (Icc (-a) a) := by
      simp only [spectralSubspace, Submodule.map_iSup]
      exact iSup₂_mono fun μ _ => hle μ
    have := Submodule.finiteDimensional_of_le hmap
    exact LinearEquiv.finiteDimensional
      (Submodule.equivMapOfInjective _ H₂.injective_subtype _).symm
  have h₂ : IsSpectralFlow (fun _ : ℝ => T₂) 0 1 0 :=
    isSpectralFlow_constant zero_le_one ha (hbot a ha1) (hbot (-a) ha2) hfin
  set c : ℝ → ℝ := fun t => projIcc 0 1 zero_le_one t
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, c t = t := fun t ht => by simp [c, projIcc_of_mem _ ht]
  refine segmentFlow_eq (IsSpectralFlow.congr_family
    (D := fun t => toPMap j (S (lineMap x y (c t)))) (fun t ht => by rw [hc t ht]) ?_)
  refine IsSpectralFlow.of_eigenspace_eq_map
    (D := fun t => directSum (toPMap j₁ (E (lineMap x y (c t)))) T₂) U
    (fun t μ => heig _ (hC.lineMap_mem hx hy (projIcc 0 1 _ t).2) μ) ?_
  have h₁ := (isSpectralFlow_segmentFlow hC hE hEcr hx hy).congr_family
    (D' := fun t => toPMap j₁ (E (lineMap x y (c t)))) fun t ht => by rw [hc t ht]
  simpa using h₁.directSum h₂

variable {T₀ : X →L[ℝ] 𝓗} {E₀ : X₁ →L[ℝ] 𝓗₁}

/-- The complementary block of a triangular operator is onto. -/
theorem exists_complement_apply_eq (hι : ∀ σ, j (ιX σ) = ι (j₁ σ))
    (hπ : ∀ a, adjoint ι.toContinuousLinearMap (j a) = j₁ (π a)) (hT₀ : CompactResolvent j T₀)
    (hE₀ : CompactResolvent j₁ E₀) (hY : ∀ b w, π b = 0 → T₀ b = ι w → b = 0)
    (hschur : ∀ σ b w, π b = 0 → T₀ (ιX σ + b) = ι w → w = E₀ σ) (g : 𝓗) :
    ∃ b w, π b = 0 ∧ T₀ b = g + ι w := by
  have hπι : ∀ σ, π (ιX σ) = σ := proj_comp_incl ι ιX π hE₀.injective hι hπ
  obtain ⟨a, ha, -, hinj, -⟩ := hE₀.exists_pos_level one_pos
  set K : X →L[ℝ] 𝓗 := -a • (ι.toContinuousLinearMap ∘L j₁ ∘L π) with hK
  have hKs : ∀ b b', ⟪K b, j b'⟫ = ⟪j b, K b'⟫ := fun b b' => by
    simp only [hK, _root_.smul_apply, ContinuousLinearMap.comp_apply, real_inner_smul_left,
      real_inner_smul_right]
    rw [← adjoint_inner_right, hπ, ← adjoint_inner_left, hπ]
  have hKc : IsCompactOperator K :=
    ((hE₀.isCompactOperator.comp_clm π).clm_comp ι.toContinuousLinearMap).smul (-a)
  have hker : ∀ b w, (T₀ + K) b = ι w → E₀ (π b) - a • j₁ (π b) = w := fun b w hb => by
    have h0 : T₀ (ιX (π b) + (b - ιX (π b))) = ι (w + a • j₁ (π b)) := by
      rw [add_sub_cancel, map_add, map_smul, ← hb]
      simp [hK]
    rw [← hschur (π b) _ _ (by rw [map_sub, hπι, sub_self]) h0, add_sub_cancel_right]
  have hinjK : Function.Injective (T₀ + K) := by
    refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
    have h1 : π b = 0 := (injective_iff_map_eq_zero _).1 hinj _ (by
      simpa using hker b 0 (hb.trans (map_zero ι).symm))
    exact hY b 0 h1 (by simpa [hK, h1] using hb)
  have hsurj : Function.Surjective (T₀ + K) := by
    have hR := (hT₀.add hKc hKs).bijective_of_injective (c := 0) (by simpa using hinjK)
    simpa using hR.2
  obtain ⟨b₀, hb₀⟩ := hsurj g
  obtain ⟨b₁, hb₁⟩ := hsurj (ι (-(E₀ (π b₀) - a • j₁ (π b₀))))
  have h01 : π (b₀ + b₁) = 0 := by
    refine (injective_iff_map_eq_zero _).1 hinj _ ?_
    have h := hker b₁ _ hb₁
    simp only [_root_.sub_apply, _root_.smul_apply, map_add]
    linear_combination (norm := abel) h
  refine ⟨b₀ + b₁, -(E₀ (π b₀) - a • j₁ (π b₀)), h01, ?_⟩
  have h := congrArg₂ (· + ·) hb₀ hb₁
  simp only [← map_add] at h
  simpa [hK, h01] using h

/-- **A block triangular family has the flow of its Schur complement.**  If the complementary
block of `T₀` has no kernel and the Schur complement of `T₀` is `E₀`, the families `T₀ + ι K π`
and `E₀ + K` have one flow. -/
theorem segmentFlow_eq_of_triangular (hι : ∀ σ, j (ιX σ) = ι (j₁ σ))
    (hπ : ∀ a, adjoint ι.toContinuousLinearMap (j a) = j₁ (π a)) (hT₀ : CompactResolvent j T₀)
    (hE₀ : CompactResolvent j₁ E₀) (hY : ∀ b w, π b = 0 → T₀ b = ι w → b = 0)
    (hschur : ∀ σ b w, π b = 0 → T₀ (ιX σ + b) = ι w → w = E₀ σ)
    {K : Y → X₁ →L[ℝ] 𝓗₁} (hC : Convex ℝ C) (hK : ContinuousOn K C)
    (hKc : ∀ p ∈ C, IsCompactOperator (K p))
    (hKs : ∀ p ∈ C, ∀ σ σ', ⟪K p σ, j₁ σ'⟫ = ⟪j₁ σ, K p σ'⟫) {x y : Y} (hx : x ∈ C) (hy : y ∈ C) :
    segmentFlow j (fun p => T₀ + ι.toContinuousLinearMap ∘L K p ∘L π) x y =
      segmentFlow j₁ (fun p => E₀ + K p) x y := by
  set P := adjoint ι.toContinuousLinearMap with hP
  have hPι : ∀ w, P (ι w) = w := adjoint_isometry_apply ι
  have hπι : ∀ σ, π (ιX σ) = σ := proj_comp_incl ι ιX π hE₀.injective hι hπ
  set S : Y → X →L[ℝ] 𝓗 := fun p => T₀ + ι.toContinuousLinearMap ∘L K p ∘L π with hS
  have hScr : ∀ p ∈ C, CompactResolvent j (S p) := fun p hp =>
    hT₀.add (((hKc p hp).comp_clm π).clm_comp ι.toContinuousLinearMap) fun a b => by
      show ⟪ι (K p (π a)), j b⟫ = ⟪j a, ι (K p (π b))⟫
      rw [← LinearIsometry.coe_toContinuousLinearMap, ← adjoint_inner_right, hπ,
        ← adjoint_inner_left, hπ, hKs p hp]
  have hScont : ContinuousOn S C :=
    continuousOn_const.add (continuousOn_const.clm_comp (hK.clm_comp continuousOn_const))
  -- the inverse of the complementary block
  set Y₀ : Submodule ℝ X := LinearMap.ker (π : X →ₗ[ℝ] X₁)
  set H₂ : Submodule ℝ 𝓗 := LinearMap.ker (P : 𝓗 →ₗ[ℝ] 𝓗₁)
  have : CompleteSpace Y₀ :=
    (show IsClosed (Y₀ : Set X) from π.isClosed_ker).completeSpace_coe
  have : CompleteSpace H₂ :=
    (show IsClosed (H₂ : Set 𝓗) from P.isClosed_ker).completeSpace_coe
  set Q : 𝓗 →L[ℝ] H₂ := (ContinuousLinearMap.id ℝ 𝓗 - ι.toContinuousLinearMap ∘L P).codRestrict H₂
    fun z => show P (z - ι (P z)) = 0 by rw [map_sub, hPι, sub_self] with hQ
  have hQval : ∀ z, (Q z : 𝓗) = z - ι (P z) := fun z => rfl
  have hQι : ∀ w, Q (ι w) = 0 := fun w => Subtype.ext (by simp [hQval, hPι])
  set B : Y₀ →L[ℝ] H₂ := Q ∘L T₀ ∘L Y₀.subtypeL with hB
  have hBbij : Function.Bijective B := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun b hb => Subtype.ext (hY b.1 (P (T₀ b.1)) b.2 ?_),
      fun z => ?_⟩
    · exact sub_eq_zero.1 (congrArg Subtype.val hb)
    · obtain ⟨b, w, hb, hTb⟩ := exists_complement_apply_eq ι ιX π hι hπ hT₀ hE₀ hY hschur z.1
      refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
      show (Q (T₀ b) : 𝓗) = z
      rw [hTb, map_add, hQι, add_zero, hQval, show P z.1 = 0 from z.2, map_zero, sub_zero]
  set Binv : H₂ →L[ℝ] Y₀ :=
    ((ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.2 hBbij.1)
      (LinearMap.range_eq_top.2 hBbij.2)).symm : H₂ →L[ℝ] Y₀)
  have hBinv : ∀ z, Q (T₀ (Binv z).1) = z := fun z =>
    (ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.2 hBbij.1)
      (LinearMap.range_eq_top.2 hBbij.2)).apply_symm_apply z
  have hBinv' : ∀ b : Y₀, Binv (Q (T₀ b.1)) = b := fun b => hBbij.1 (hBinv _)
  set s : X₁ →L[ℝ] X := -(Y₀.subtypeL ∘L Binv ∘L Q ∘L T₀ ∘L ιX) with hs
  have hπs : ∀ σ, π (s σ) = 0 := fun σ => by
    rw [show s σ = -(Binv (Q (T₀ (ιX σ)))).1 from rfl, map_neg,
      show π (Binv (Q (T₀ (ιX σ)))).1 = 0 from (Binv (Q (T₀ (ιX σ)))).2, neg_zero]
  have hrow : ∀ σ, T₀ (ιX σ + s σ) = ι (E₀ σ) := fun σ => by
    have h0 : (Q (T₀ (ιX σ + s σ)) : 𝓗) = 0 := by
      rw [map_add, map_add, show s σ = -(Binv (Q (T₀ (ιX σ)))).1 from rfl, map_neg, map_neg,
        hBinv, add_neg_cancel]
      rfl
    rw [hQval, sub_eq_zero] at h0
    rw [h0, hschur σ (s σ) _ (hπs σ) h0]
  set R : 𝓗 →L[ℝ] 𝓗₁ := -(P ∘L T₀ ∘L Y₀.subtypeL ∘L Binv ∘L Q) with hR
  set κ : 𝓗₁ →L[ℝ] 𝓗 := adjoint R
  have hjs : ∀ σ, j (s σ) = κ (j₁ σ) := fun σ => by
    refine ext_inner_right ℝ fun z => ?_
    rw [adjoint_inner_left]
    set b := (Binv (Q z)).1
    have hb : π b = 0 := (Binv (Q z)).2
    have h1 : ⟪j (s σ), ι (P z)⟫ = 0 := by
      rw [← LinearIsometry.coe_toContinuousLinearMap, ← adjoint_inner_left, hπ, hπs, map_zero,
        inner_zero_left]
    have h2 : ⟪j (s σ), z⟫ = ⟪j (s σ), T₀ b⟫ := by
      have h3 : (Q (T₀ b) : 𝓗) = Q z := by rw [hBinv]
      rw [hQval, hQval] at h3
      have h4 : ⟪j (s σ), ι (P (T₀ b))⟫ = 0 := by
        rw [← LinearIsometry.coe_toContinuousLinearMap, ← adjoint_inner_left, hπ, hπs, map_zero,
          inner_zero_left]
      have h5 := congrArg (fun v => ⟪j (s σ), v⟫) h3
      simp only [inner_sub_right, h1, h4, sub_zero] at h5
      exact h5.symm
    have h6 : ⟪ι (E₀ σ), j b⟫ = 0 := by
      rw [← LinearIsometry.coe_toContinuousLinearMap, ← adjoint_inner_right, hπ, hb, map_zero,
        inner_zero_right]
    have h7 := hT₀.symm (ιX σ + s σ) b
    rw [hrow, h6, map_add, inner_add_left, hι] at h7
    rw [h2, show R z = -P (T₀ b) from rfl, inner_neg_right, hP, adjoint_inner_right]
    show ⟪j (s σ), T₀ b⟫ = -⟪ι (j₁ σ), T₀ b⟫
    linarith
  have hPκ : ∀ w, P (κ w) = 0 := fun w => by
    refine ext_inner_right ℝ fun v => ?_
    rw [hP, adjoint_inner_left, adjoint_inner_left, inner_zero_left]
    simp [hR, hQι]
  set Φ : ℝ → 𝓗 →L[ℝ] 𝓗 := fun θ => ContinuousLinearMap.id ℝ 𝓗 + θ • (κ ∘L P) with hΦ
  set ΦX : ℝ → X →L[ℝ] X := fun θ => ContinuousLinearMap.id ℝ X + θ • (s ∘L π) with hΦX
  have hpath := segmentFlow_congruence_path (j := j) hC hScont hScr Φ ΦX
    (by fun_prop) (by fun_prop) (fun θ _ => ⟨?_, ?_⟩) (fun θ _ a => by simp [hΦ, hΦX, hjs, hπ])
    hx hy
  · refine Eq.trans ?_ (hpath.trans ?_)
    · refine segmentFlow_congr j fun t => ContinuousLinearMap.ext fun a => ?_
      refine ext_inner_right ℝ fun z => ?_
      rw [inner_congruence_left]
      simp [hΦ, hΦX]
    · refine segmentFlow_eq_of_blockDiagonal ι ιX π hι hπ hC
        (fun p hp => ?_)
        (continuousOn_const.add hK) (fun p hp => hE₀.add (hKc p hp) (hKs p hp))
        ((H₂.subtypeL ∘L Q) ∘L T₀) (fun p hp a => ?_) (fun b _ => (Q (T₀ b)).2) hx hy
      · have hbij : Function.Bijective (Φ 1) ∧ Function.Bijective (ΦX 1) := ⟨?_, ?_⟩
        · exact compactResolvent_congruence (hScr p hp)
            (ContinuousLinearEquiv.ofBijective (Φ 1) (LinearMap.ker_eq_bot.2 hbij.1.1)
              (LinearMap.range_eq_top.2 hbij.1.2))
            (ContinuousLinearEquiv.ofBijective (ΦX 1) (LinearMap.ker_eq_bot.2 hbij.2.1)
              (LinearMap.range_eq_top.2 hbij.2.2))
            fun a => by simp [hΦ, hΦX, hjs, hπ]
        · exact bijective_id_add_of_sq_zero _ fun z => by simp [hPκ]
        · exact bijective_id_add_of_sq_zero _ fun z => by simp [hπs]
      · obtain ⟨σ, b, hb, rfl⟩ : ∃ σ b, π b = 0 ∧ ιX σ + b = a :=
          ⟨π a, a - ιX (π a), by rw [map_sub, hπι, sub_self], add_sub_cancel _ _⟩
        refine ext_inner_right ℝ fun z => ?_
        rw [inner_congruence_left]
        have hπa : π (ιX σ + b) = σ := by rw [map_add, hπι, hb, add_zero]
        have hΦa : ΦX 1 (ιX σ + b) = ιX σ + s σ + b := by
          simp [hΦX, hπa, add_assoc, add_comm b]
        have hS' : S p (ιX σ + s σ + b) = ι (E₀ σ + K p σ) + T₀ b := by
          simp only [hS, _root_.add_apply, ContinuousLinearMap.comp_apply, map_add π, hπι, hπs,
            hb, add_zero, map_add T₀ _ b, hrow, LinearIsometry.coe_toContinuousLinearMap, map_add ι]
          abel
        have hRT : R (T₀ b) = -P (T₀ b) := by
          rw [show R (T₀ b) = -P (T₀ (Binv (Q (T₀ b))).1) from rfl, hBinv' ⟨b, hb⟩]
        have e1 : ⟪ι (E₀ σ + K p σ), κ (P z)⟫ = 0 := by
          rw [← LinearIsometry.coe_toContinuousLinearMap, ← adjoint_inner_right, hPκ,
            inner_zero_right]
        have e2 : ⟪T₀ b, κ (P z)⟫ = -⟪ι (P (T₀ b)), z⟫ := by
          rw [adjoint_inner_right, hRT, inner_neg_left, hP, adjoint_inner_right]
          rfl
        rw [hΦa, hS', hπa, add_sub_cancel_left, Pi.add_apply, _root_.add_apply]
        simp only [one_smul, _root_.add_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.comp_apply, inner_add_left, inner_add_right, e1, e2,
          Submodule.coe_subtypeL, Submodule.subtype_apply, hQval, inner_sub_left]
        ring
  · exact bijective_id_add_of_sq_zero _ fun z => by simp [hPκ]
  · exact bijective_id_add_of_sq_zero _ fun z => by simp [hπs]

end SpectralFlow.CompactResolvent
