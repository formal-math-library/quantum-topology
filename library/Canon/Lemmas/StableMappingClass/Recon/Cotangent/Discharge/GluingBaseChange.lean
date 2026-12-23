/-
Push-forward by forgetting commutes with gluing.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Connected
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.FibreBaseChange
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.ProductHyperplanes
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.GluingSpan
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.PsiGluing
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Multiplicity.OppositeSection
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Multiplicity.SectionValue
import Canon.Lemmas.StableMappingClass.Recon.Givental.StrataDischarge

/-!
# Base change of forgetting against gluing

Near the fibres over glued curves the classes above degree two vanish, and over glued smooth
curves with a mark on each piece the classes of the sections at these marks span those of degree
two.  So base change against gluing holds once it holds for these classes, which is the base
change of sections.  With no mark on a piece it descends from one mark more.

## Main results

* `StableMappingClass.Recon.pullback_glueSep_of_isPushforward`: the separating case, for classes
  which need not come from a factor.
* `StableMappingClass.Recon.gluingBaseChange_of_sectionBaseChange`.
-/

open AlgebraicTopology DirectSum Function Set Topology ModuliIntersectionData
open StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g g' g₁ g₂ m n n₁ n₂ : ℕ}

/-- **An atlas of a pair** in which the pairs with a boundary point lie in hyperplanes; its
integral is a multiple of the integral over the pair. -/
theorem exists_isOrbifoldAtlas_pair_hyperplanes (hM : M.IsDeligneMumford)
    (h₁ : 2 < 2 * g₁ + n₁) (h₂ : 2 < 2 * g₂ + n₂) (hd₁ : 3 * g₁ + n₁ - 3 ≠ 0)
    (hd₂ : 3 * g₂ + n₂ - 3 ≠ 0) {d : ℕ} (hd : 3 * g₁ + n₁ - 3 + (3 * g₂ + n₂ - 3) = d) :
    ∃ (_ : T2Space (M.space g₁ n₁ × M.space g₂ n₂))
      (_ : CompactSpace (M.space g₁ n₁ × M.space g₂ n₂))
      (_ : ConnectedSpace (M.space g₁ n₁ × M.space g₂ n₂))
      (weight : M.space g₁ n₁ × M.space g₂ n₂ → ℕ)
      (chart : M.space g₁ n₁ × M.space g₂ n₂ →
        OrbifoldChart d (M.space g₁ n₁ × M.space g₂ n₂))
      (h : IsOrbifoldAtlas weight chart) (κ : ℂ), κ ≠ 0 ∧
        h.integral = κ • pairIntegral M g₁ n₁ g₂ n₂ ∧
        IsHyperplaneCovered chart {z | z.1 ∈ M.toModularGluingData.boundary g₁ n₁ ∨
          z.2 ∈ M.toModularGluingData.boundary g₂ n₂} := by
  subst hd
  obtain ⟨hT₁, hK₁, w₁, c₁, hA, hiA, hcA⟩ := exists_isOrbifoldAtlas_space_hyperplanes hM h₁ hd₁
  obtain ⟨hT₂, hK₂, w₂, c₂, hB, hiB, hcB⟩ := exists_isOrbifoldAtlas_space_hyperplanes hM h₂ hd₂
  have := connectedSpace_space hM h₁
  have := connectedSpace_space hM h₂
  obtain ⟨κ, hκ, hcross⟩ := hA.exists_integral_prod_cross hB (by omega)
    (hA.integral_ne_zero hd₁) (hB.integral_ne_zero hd₂)
  refine ⟨inferInstance, inferInstance, inferInstance, _, _, hA.prod hB, κ, hκ,
    LinearMap.ext fun x => ?_, IsHyperplaneCovered.prod hA hB hcA hcB
      (isClosed_boundary hM g₁ n₁) (isClosed_boundary hM g₂ n₂)⟩
  induction mem_span_pairClass (finiteDimensional_cohomology_space hM h₁) x
    using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, -, -, -, -, rfl⟩ := hz
    refine (hcross a b).trans ?_
    rw [LinearMap.smul_apply, smul_eq_mul, ← hiA, ← hiB, ← pairIntegral_cross hM]
    rfl
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
  | smul r u _ hu => rw [map_smul, map_smul, hu]

/-- Classes of the first factor push forward as they do on it. -/
theorem isPushforward_pullback_fst (hM : M.IsDeligneMumford) (hs₁ : 2 < 2 * g₁ + n₁)
    (hs₂ : 2 < 2 * g₂ + n₂) {a : ComplexCohomology (M.space g₁ (n₁ + 1))}
    {b : ComplexCohomology (M.space g₁ n₁)}
    (hab : IsPushforward (M.forget hs₁) (M.integral g₁ (n₁ + 1)) (M.integral g₁ n₁) a b) :
    IsPushforward ((M.forget hs₁).prodMap (ContinuousMap.id (M.space g₂ n₂)))
      (pairIntegral M g₁ (n₁ + 1) g₂ n₂) (pairIntegral M g₁ n₁ g₂ n₂)
      (ComplexCohomology.pullback
        (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ n₂, M.space g₁ (n₁ + 1))) a)
      (ComplexCohomology.pullback
        (ContinuousMap.fst : C(M.space g₁ n₁ × M.space g₂ n₂, M.space g₁ n₁)) b) := by
  simpa [pairClass] using isPushforward_pairClass hM (f₂ := ContinuousMap.id (M.space g₂ n₂)) hs₂
    hs₁ hs₂ hab (isPushforward_id _ 1)

/-- Classes of the second factor push forward as they do on it. -/
theorem isPushforward_pullback_snd (hM : M.IsDeligneMumford) (hs₁ : 2 < 2 * g₁ + n₁)
    (hs₂ : 2 < 2 * g₂ + n₂) {a : ComplexCohomology (M.space g₂ (n₂ + 1))}
    {b : ComplexCohomology (M.space g₂ n₂)}
    (hab : IsPushforward (M.forget hs₂) (M.integral g₂ (n₂ + 1)) (M.integral g₂ n₂) a b) :
    IsPushforward ((ContinuousMap.id (M.space g₁ n₁)).prodMap (M.forget hs₂))
      (pairIntegral M g₁ n₁ g₂ (n₂ + 1)) (pairIntegral M g₁ n₁ g₂ n₂)
      (ComplexCohomology.pullback
        (ContinuousMap.snd : C(M.space g₁ n₁ × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1))) a)
      (ComplexCohomology.pullback
        (ContinuousMap.snd : C(M.space g₁ n₁ × M.space g₂ n₂, M.space g₂ n₂)) b) := by
  simpa [pairClass] using isPushforward_pairClass hM (f₁ := ContinuousMap.id (M.space g₁ n₁))
    (by omega) hs₁ hs₂ (isPushforward_id _ 1) hab

variable (hM : M.IsDeligneMumford) (hS : SectionBaseChange M)
include hM hS

/-- **Non-separating gluing, with a mark and the curve not rigid.** -/
theorem isNonsepBaseChange_succ_of_sectionBaseChange (g' m : ℕ)
    (hd : 3 * g' + (m + 1 + 2) - 3 ≠ 0) : IsNonsepBaseChange M g' (m + 1) := by
  intro g h hs hs' α β hαβ
  have hR := relabelFacts_of_isDeligneMumford hM
  obtain ⟨pt⟩ : Nonempty (M.space 0 3) := (connectedSpace_space hM (by omega)).toNonempty
  obtain ⟨D, hD⟩ := exists_isPushforward_space hM (g := g) (n := m + 2) (by omega)
    (sectionMap M (0 : Fin (m + 1)) pt) (M.integral g (m + 1)) 1
  obtain ⟨D', hD'⟩ := exists_isPushforward_space hM (g := g') (n := m + 2 + 2) (by omega)
    (sectionMap M (m := m + 2) (0 : Fin (m + 1)).castSucc.castSucc pt)
    (M.integral g' (m + 2 + 1)) 1
  obtain ⟨T, hTD, -⟩ := exists_supported_sectionClass hM hs 0 pt hD
  have hpush := isPushforward_forget_sectionClass hM hs 0 pt hD
  rw [hTD] at hpush
  have hpull : IsPushforward (M.forget hs') (M.integral g' (m + 1 + 3))
      (M.integral g' (m + 1 + 2)) (ComplexCohomology.pullback (glueNonsepNew M h)
        (ComplexCohomology.of 2 (Submodule.Quotient.mk T))) 1 := by
    rw [← hTD, hS.nonsep g g' m h (by omega) 0 pt D D' hD hD']
    exact isPushforward_forget_sectionClass hM (m := m + 2) hs' _ pt hD'
  obtain ⟨hTY, hKY, wY, cY, hY, hiY⟩ :=
    exists_isOrbifoldAtlas_space hM (g := g) (n := m + 1) hs (by omega)
  obtain ⟨hTX, hKX, wX, cX, hX, hiX⟩ :=
    exists_isOrbifoldAtlas_space hM (g := g) (n := m + 1 + 1) (by omega) (by omega)
  have hatlas := exists_isOrbifoldAtlas_space_hyperplanes hM hs' hd
  obtain ⟨d, hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd
  rw [hd'] at hatlas
  obtain ⟨hTP, hKP, wP, cP, hP, hiP, hcov⟩ := hatlas
  have := connectedSpace_space hM hs
  have := connectedSpace_space hM hs'
  have hset : ∀ q, {x | (q, x) ∈ {z : M.space g' (m + 1 + 2) × M.space g (m + 1 + 1) |
      M.glueNonsep (n := m + 1) h z.1 = M.forget hs z.2}} =
        M.forget hs ⁻¹' {M.glueNonsep (n := m + 1) h q} := fun q => Set.ext fun x => eq_comm
  rw [hiX, hiY] at hαβ hpush
  rw [hiP]
  refine isPushforward_pullback_of_fibreSpan (ι := Unit) (e := fun _ => T) (b := fun _ => 1)
    hX hY hP (by omega) (by omega) (hP.integral_ne_zero d.succ_ne_zero)
    (f := M.forget hs) (g := (M.glueNonsep (n := m + 1) h).hom)
    (fun u => DFunLike.congr_fun (forget_comp_glueNonsepNew M hM h hs hs') u)
    (fun k hk a => ?_) (isClosed_boundary hM g' _) hcov (fun q _ j hj w hw => ?_)
    (fun q hq w hw => ?_) (fun _ => hpush) (fun _ => ?_) hαβ
  · exact (integralFacts_of_isDeligneMumford hM).integral_of g' (m + 1 + 3) (by omega) k a
      (by omega)
  · erw [hset] at hw ⊢
    exact isNullNear_forget_preimage hM hs _ hj hw
  · erw [hset] at hw
    obtain ⟨r, hr⟩ := exists_isNullNear_sub_smul_glueNonsep hM hR h hs hs' (by omega) hq hpull hw
    exact ⟨fun _ => r, by erw [hset]; rwa [Fintype.sum_unique]⟩
  · rw [map_one, ← hiP]
    exact hpull

/-- **Separating gluing, with a mark on each curve and no curve rigid.** -/
theorem isSepBaseChange_succ_of_sectionBaseChange (g₁ m₁ g₂ m₂ : ℕ)
    (hd₁ : 3 * g₁ + (m₁ + 2) - 3 ≠ 0) (hd₂ : 3 * g₂ + (m₂ + 2) - 3 ≠ 0) :
    IsSepBaseChange M g₁ (m₁ + 1) g₂ (m₂ + 1) := by
  intro g n h h' hs hs₁ hs₂ α β c₁ c₂ hαβ e₁ e₂
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨m₁ + m₂ + 1, by omega⟩
  obtain ⟨pt⟩ : Nonempty (M.space 0 3) := (connectedSpace_space hM (by omega)).toNonempty
  set i₁ := Fin.cast h' (Fin.castAdd (m₂ + 1) (0 : Fin (m₁ + 1)))
  set i₂ := Fin.cast h' (Fin.natAdd (m₁ + 1) (0 : Fin (m₂ + 1)))
  obtain ⟨D₁, hD₁⟩ := exists_isPushforward_space hM (g := g) (n := m + 2) (by omega)
    (sectionMap M i₁ pt) (M.integral g (m + 1)) 1
  obtain ⟨D₂, hD₂⟩ := exists_isPushforward_space hM (g := g) (n := m + 2) (by omega)
    (sectionMap M i₂ pt) (M.integral g (m + 1)) 1
  obtain ⟨E₁, hE₁⟩ := exists_isPushforward_space hM (g := g₁) (n := m₁ + 1 + 2) (by omega)
    (sectionMap M (0 : Fin (m₁ + 1)).castSucc pt) (M.integral g₁ (m₁ + 1 + 1)) 1
  obtain ⟨E₂, hE₂⟩ := exists_isPushforward_space hM (g := g₂) (n := m₂ + 1 + 2) (by omega)
    (sectionMap M (0 : Fin (m₂ + 1)).castSucc pt) (M.integral g₂ (m₂ + 1 + 1)) 1
  obtain ⟨T₁, hT₁, hTr₁⟩ := exists_supported_sectionClass hM hs i₁ pt hD₁
  obtain ⟨T₂, hT₂, hTr₂⟩ := exists_supported_sectionClass hM hs i₂ pt hD₂
  set L := glueSepLeft M h h'
  set R := glueSepRight M h h'
  have z₁ : singularCochainTransport ℂ R 2 T₁.1 = 0 :=
    transport_eq_zero_of_disjoint hTr₁ fun w ⟨z, hz⟩ =>
      glueSepRight_ne_sectionMap hM h h' 0 pt w z hz.symm
  have z₂ : singularCochainTransport ℂ L 2 T₂.1 = 0 :=
    transport_eq_zero_of_disjoint hTr₂ fun w ⟨z, hz⟩ =>
      glueSepLeft_ne_sectionMap hM h h' 0 pt w z hz.symm
  have hzero : ∀ {W : Type 1} [TopologicalSpace W] (f : C(W, M.space g (m + 1 + 1)))
      (T : singularCocyclesB ℂ (M.space g (m + 1 + 1)) ℂ 2),
      singularCochainTransport ℂ f 2 T.1 = 0 → ComplexCohomology.pullback f
        (ComplexCohomology.of 2 (Submodule.Quotient.mk T)) = 0 := fun f T hT => by
    rw [pullback_of_mk, show singularCocycleMap ℂ ℂ 2 f T = 0 from Subtype.ext hT,
      Submodule.Quotient.mk_zero]
    exact map_zero _
  have p₁ : ComplexCohomology.pullback L (ComplexCohomology.of 2 (Submodule.Quotient.mk T₁)) =
      ComplexCohomology.pullback (ContinuousMap.fst :
        C(M.space g₁ (m₁ + 1 + 2) × M.space g₂ (m₂ + 1 + 1), M.space g₁ (m₁ + 1 + 2))) E₁ :=
    hT₁ ▸ hS.left g m g₁ (m₁ + 1) g₂ (m₂ + 1) h h' hs₁ hs₂ 0 pt D₁ E₁ hD₁ hE₁
  have p₂ : ComplexCohomology.pullback R (ComplexCohomology.of 2 (Submodule.Quotient.mk T₂)) =
      ComplexCohomology.pullback (ContinuousMap.snd :
        C(M.space g₁ (m₁ + 1 + 1) × M.space g₂ (m₂ + 1 + 2), M.space g₂ (m₂ + 1 + 2))) E₂ :=
    hT₂ ▸ hS.right g m g₁ (m₁ + 1) g₂ (m₂ + 1) h h' hs₁ hs₂ 0 pt D₂ E₂ hD₂ hE₂
  have f₁ := isPushforward_forget_sectionClass hM (m := m₁ + 1) hs₁ _ pt hE₁
  have f₂ := isPushforward_forget_sectionClass hM (m := m₂ + 1) hs₂ _ pt hE₂
  have hb : ∀ i : Fin 2, IsPushforward (M.forget hs) (M.integral g (m + 1 + 1))
      (M.integral g (m + 1))
      (ComplexCohomology.of 2 (Submodule.Quotient.mk (![T₁, T₂] i))) 1 := fun i => by
    fin_cases i
    · exact hT₁ ▸ isPushforward_forget_sectionClass hM hs i₁ pt hD₁
    · exact hT₂ ▸ isPushforward_forget_sectionClass hM hs i₂ pt hD₂
  obtain ⟨hTY, hKY, wY, cY, hY, hiY⟩ :=
    exists_isOrbifoldAtlas_space hM (g := g) (n := m + 1) hs (by omega)
  obtain ⟨hTX, hKX, wX, cX, hX, hiX⟩ :=
    exists_isOrbifoldAtlas_space hM (g := g) (n := m + 1 + 1) (by omega) (by omega)
  obtain ⟨d, hd⟩ : ∃ d, 3 * g₁ + (m₁ + 1 + 1) - 3 + (3 * g₂ + (m₂ + 1 + 1) - 3) = d + 1 :=
    ⟨3 * g₁ + (m₁ + 1 + 1) - 3 + (3 * g₂ + (m₂ + 1 + 1) - 3) - 1, by omega⟩
  obtain ⟨hTP, hKP, hCP, wP, cP, hP, κ, hκ, hiP, hcov⟩ :=
    exists_isOrbifoldAtlas_pair_hyperplanes hM hs₁ hs₂ hd₁ hd₂ hd
  have := connectedSpace_space hM hs
  -- the sum of the two sides
  let inl : C(M.space g₁ (m₁ + 1 + 2) × M.space g₂ (m₂ + 1 + 1),
      (M.space g₁ (m₁ + 1 + 2) × M.space g₂ (m₂ + 1 + 1)) ⊕
        (M.space g₁ (m₁ + 1 + 1) × M.space g₂ (m₂ + 1 + 2))) := ⟨Sum.inl, continuous_inl⟩
  let inr : C(M.space g₁ (m₁ + 1 + 1) × M.space g₂ (m₂ + 1 + 2),
      (M.space g₁ (m₁ + 1 + 2) × M.space g₂ (m₂ + 1 + 1)) ⊕
        (M.space g₁ (m₁ + 1 + 1) × M.space g₂ (m₂ + 1 + 2))) := ⟨Sum.inr, continuous_inr⟩
  let fL := (M.forget hs₁).prodMap (ContinuousMap.id (M.space g₂ (m₂ + 1 + 1)))
  let fR := (ContinuousMap.id (M.space g₁ (m₁ + 1 + 1))).prodMap (M.forget hs₂)
  let G : C(_, M.space g (m + 1 + 1)) :=
    ⟨Sum.elim L R, L.continuous.sumElim R.continuous⟩
  let F : C(_, M.space g₁ (m₁ + 1 + 1) × M.space g₂ (m₂ + 1 + 1)) :=
    ⟨Sum.elim fL fR, fL.continuous.sumElim fR.continuous⟩
  let IL := pairIntegral M g₁ (m₁ + 1 + 2) g₂ (m₂ + 1 + 1)
  let IR := pairIntegral M g₁ (m₁ + 1 + 1) g₂ (m₂ + 1 + 2)
  let J : ComplexCohomology ((M.space g₁ (m₁ + 1 + 2) × M.space g₂ (m₂ + 1 + 1)) ⊕
      (M.space g₁ (m₁ + 1 + 1) × M.space g₂ (m₂ + 1 + 2))) →ₗ[ℂ] ℂ :=
    κ • (IL.comp (ComplexCohomology.pullback inl).toLinearMap +
      IR.comp (ComplexCohomology.pullback inr).toLinearMap)
  have hJ : ∀ x c, J (ComplexCohomology.pullback G x * ComplexCohomology.pullback F c) =
      κ * (IL (ComplexCohomology.pullback L x * ComplexCohomology.pullback fL c) +
        IR (ComplexCohomology.pullback R x * ComplexCohomology.pullback fR c)) := fun x c => by
    simp only [J, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, map_mul, singularCohomologyRingMap_map, smul_eq_mul]
    rfl
  have hset : ∀ q, {x | (q, x) ∈ {z : (M.space g₁ (m₁ + 1 + 1) × M.space g₂ (m₂ + 1 + 1)) ×
      M.space g (m + 1 + 1) | M.glueSep h h' z.1 = M.forget hs z.2}} =
        M.forget hs ⁻¹' {M.glueSep h h' q} := fun q => Set.ext fun x => eq_comm
  rw [hiX, hiY] at hαβ
  simp only [hiX, hiY] at hb
  have key : IsPushforward F J hP.integral (ComplexCohomology.pullback G α)
      (ComplexCohomology.pullback (M.glueSep h h').hom β) := by
    refine isPushforward_pullback_of_fibreSpan (ι := Fin 2) (e := ![T₁, T₂]) (b := fun _ => 1)
      hX hY hP (by omega) (by omega) (hP.integral_ne_zero d.succ_ne_zero)
      (f := M.forget hs) (fun u => ?_) (fun k hk a => ?_)
      (((isClosed_boundary hM g₁ (m₁ + 1 + 1)).preimage continuous_fst).union
        ((isClosed_boundary hM g₂ (m₂ + 1 + 1)).preimage continuous_snd))
      hcov (fun q _ j hj w hw => ?_) (fun q hq w hw => ?_) hb (fun i c => ?_) hαβ
    · rcases u with u | u
      · exact DFunLike.congr_fun (forget_comp_glueSepLeft M hM h h' hs hs₁) u
      · exact DFunLike.congr_fun (forget_comp_glueSepRight M hM h h' hs hs₂) u
    · show κ * (IL (ComplexCohomology.pullback inl (ComplexCohomology.of k a)) +
        IR (ComplexCohomology.pullback inr (ComplexCohomology.of k a))) = 0
      have hl : IL (ComplexCohomology.pullback inl (ComplexCohomology.of k a)) = 0 :=
        pairIntegral_of_ne hM (by omega) hs₂ (by omega) ⟨_, singularCohomologyRingMap_of ℂ inl k a⟩
      have hr : IR (ComplexCohomology.pullback inr (ComplexCohomology.of k a)) = 0 :=
        pairIntegral_of_ne hM hs₁ (by omega) (by omega) ⟨_, singularCohomologyRingMap_of ℂ inr k a⟩
      rw [hl, hr, add_zero, mul_zero]
    · erw [hset] at hw ⊢
      exact isNullNear_forget_preimage hM hs _ hj hw
    · erw [hset] at hw
      obtain ⟨r₁, r₂, hr⟩ := exists_isNullNear_sub_smul_glueSep hM h h' m₁.succ_ne_zero hs hs₁ hs₂
        hd₁ hd₂ (fun hb => hq (Or.inl hb)) (fun hb => hq (Or.inr hb)) p₁ f₁ z₁ p₂ f₂ z₂ hw
      refine ⟨![r₁, r₂], ?_⟩
      erw [hset]
      rw [Fin.sum_univ_two, ← sub_sub]
      exact hr
    · rw [map_one, hJ, hiP, LinearMap.smul_apply, smul_eq_mul]
      fin_cases i
      · show _ = κ * (IL (ComplexCohomology.pullback L
            (ComplexCohomology.of 2 (Submodule.Quotient.mk T₁)) * _) +
          IR (ComplexCohomology.pullback R
            (ComplexCohomology.of 2 (Submodule.Quotient.mk T₁)) * _))
        rw [hzero R T₁ z₁, zero_mul, map_zero, add_zero, p₁,
          ← isPushforward_pullback_fst hM hs₁ hs₂ f₁ c, map_one]
      · show _ = κ * (IL (ComplexCohomology.pullback L
            (ComplexCohomology.of 2 (Submodule.Quotient.mk T₂)) * _) +
          IR (ComplexCohomology.pullback R
            (ComplexCohomology.of 2 (Submodule.Quotient.mk T₂)) * _))
        rw [hzero L T₂ z₂, zero_mul, map_zero, zero_add, p₂,
          ← isPushforward_pullback_snd hM hs₁ hs₂ f₂ c, map_one]
  refine sub_eq_zero.1 (eq_zero_of_pairIntegral_mul hM hs₁ hs₂ fun c => ?_)
  have := key c
  rw [hiP, LinearMap.smul_apply, smul_eq_mul, hJ, ← e₁ c, ← e₂ c] at this
  rw [sub_mul, add_mul, map_sub, map_add, mul_left_cancel₀ hκ this, sub_self]

variable (hbc : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (h' : 2 < 2 * g + (n + 1))
    (α : ComplexCohomology (M.space g (n + 1))) (β : ComplexCohomology (M.space g n)),
      IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β →
        IsPushforward (M.forget h') (M.integral g (n + 2)) (M.integral g (n + 1))
          (ComplexCohomology.pullback (forgetPenultimate M h') α)
          (ComplexCohomology.pullback (M.forget h) β))
include hbc

/-- **Push-forward by forgetting against separating gluing**, for all stable types. -/
theorem pullback_glueSep_of_isPushforward (g n g₁ n₁ g₂ n₂ : ℕ) (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = n) (hs : 2 < 2 * g + n) (hs₁ : 2 < 2 * g₁ + (n₁ + 1))
    (hs₂ : 2 < 2 * g₂ + (n₂ + 1))
    (α : ComplexCohomology (M.space g (n + 1))) (β : ComplexCohomology (M.space g n))
    (c₁ c₂ : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)))
    (hαβ : IsPushforward (M.forget hs) (M.integral g (n + 1)) (M.integral g n) α β)
    (e₁ : IsPushforward ((M.forget hs₁).prodMap (ContinuousMap.id (M.space g₂ (n₂ + 1))))
      (pairIntegral M g₁ (n₁ + 2) g₂ (n₂ + 1)) (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
      (ComplexCohomology.pullback (glueSepLeft M h h') α) c₁)
    (e₂ : IsPushforward ((ContinuousMap.id (M.space g₁ (n₁ + 1))).prodMap (M.forget hs₂))
      (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 2)) (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
      (ComplexCohomology.pullback (glueSepRight M h h') α) c₂) :
    ComplexCohomology.pullback (M.glueSep h h').hom β = c₁ + c₂ :=
  have hR := relabelFacts_of_isDeligneMumford hM
  isSepBaseChange_of_succ_left hM hR hbc (isSepBaseChange_of_succ_right hM hR hbc
    (isSepBaseChange_succ_of_sectionBaseChange hM hS g₁ n₁ g₂ n₂ (by omega) (by omega)))
    g n h h' hs hs₁ hs₂ α β c₁ c₂ hαβ e₁ e₂

/-- **Base change of push-forward by forgetting against gluing**, from that of sections and that
of forgetting against forgetting. -/
theorem gluingBaseChange_of_sectionBaseChange : GluingBaseChange M where
  glueSep g n g₁ n₁ g₂ n₂ h h' hs hs₁ hs₂ α β _ _ _ _ hαβ e₁ e₂ p₁ p₂ :=
    pullback_glueSep_of_isPushforward hM hS hbc g n g₁ n₁ g₂ n₂ h h' hs hs₁ hs₂ α β _ _ hαβ
      (p₁ ▸ isPushforward_pullback_fst hM hs₁ hs₂ e₁)
      (p₂ ▸ isPushforward_pullback_snd hM hs₁ hs₂ e₂)
  glueNonsep g g' n h hs hs' α β hαβ :=
    isNonsepBaseChange_of_succ hM (relabelFacts_of_isDeligneMumford hM) hbc
      (isNonsepBaseChange_succ_of_sectionBaseChange hM hS g' n (by omega)) g h hs hs' α β hαβ

end StableMappingClass.Recon
