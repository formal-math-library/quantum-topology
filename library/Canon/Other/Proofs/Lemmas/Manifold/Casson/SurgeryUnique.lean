import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.LinkFiltration
import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Manifold.Casson.UnitSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Disc
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingUnique
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermTwist

/-!
# Surgeries with coefficient `±1` are unique

In a homology sphere no power of the meridian of a knot but the trivial one is null-homologous in
its complement, so two Seifert-framed tubes of the knot agree near it after a diffeomorphism and,
possibly, reversing both factors. Hence two surgeries with the same coefficient `±1` on the knot
differ by an orientation-preserving diffeomorphism.

## Main results

* `Canon.IsSeifertFramedTube.exists_germ_eq_near`
* `Canon.IsSeifertFramedTube.exists_diffeomorph_eq_near`
* `Canon.IsReciprocalSurgery.exists_diffeomorph_of_unit`
-/

noncomputable section

open Topology Set Function
open scoped Manifold ContDiff

namespace Canon

variable {M : OrientedHomologySphere} {K : Set M.carrier} {τ τ' : Circle × ℂ → M.carrier}

/-- The torus about a knot, in its complement. -/
def IsOrientedTube.torusMap (hτ : IsOrientedTube M.orientation K τ) : C(Torus, ↥Kᶜ) :=
  ⟨fun p => ⟨τ (p.1, p.2), hτ.notMem (Circle.coe_ne_zero p.2)⟩,
    (hτ.isOpenEmbedding.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

theorem IsOrientedTube.coe_torusMap (hτ : IsOrientedTube M.orientation K τ) (p : Torus) :
    (hτ.torusMap p : M.carrier) = τ (p.1, (p.2 : ℂ)) :=
  rfl

/-- In a homology sphere only the trivial power of the meridian is null-homologous. -/
theorem IsOrientedTube.eq_zero_of_isNullHomologousCurve_meridian
    (hτ : IsOrientedTube M.orientation K τ) {b : ℤ}
    (h : IsNullHomologousCurve (hτ.torusMap.comp (torusCurve b 0))) : b = 0 := by
  by_contra hb
  have hval : ∀ w : Circle, (hτ.torusMap (torusCurve b 0 w) : M.carrier) =
      τ (1, ((w ^ b : Circle) : ℂ)) := fun w => by
    show τ (w ^ (0 : ℤ), ((w ^ b : Circle) : ℂ)) = _
    rw [zpow_zero]
  have hKo : IsOpen Kᶜ := by
    rw [← hτ.range_core]
    exact (isCompact_range (hτ.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  have hcover : range τ ∪ Kᶜ = univ := eq_univ_iff_forall.2 fun x =>
    (em (x ∈ K)).elim (fun hx => .inl (by
      rw [← hτ.range_core] at hx
      obtain ⟨z, rfl⟩ := hx
      exact mem_range_self _)) .inr
  let γ : C(Circle, ↥(range τ ∩ Kᶜ)) :=
    ⟨fun w => ⟨(hτ.torusMap (torusCurve b 0 w) : M.carrier), hval w ▸ mem_range_self _,
      (hτ.torusMap (torusCurve b 0 w)).2⟩,
      (continuous_subtype_val.comp (hτ.torusMap.comp (torusCurve b 0)).continuous).subtype_mk _⟩
  have hγ : IsNullHomologousCurve γ := by
    refine isNullHomologousCurve_inter hτ.isOpenEmbedding.isOpen_range hKo hcover
      M.exists_boundary_eq γ ?_ h
    convert isNullHomologousCurve_of_factor (⟨fun w => ((w ^ b : Circle) : ℂ),
      continuous_subtype_val.comp (continuous_zpow b)⟩ : C(Circle, ℂ))
      (⟨fun v => ⟨τ (1, v), mem_range_self _⟩,
        (hτ.isOpenEmbedding.continuous.comp (Continuous.prodMk_right (1 : Circle))).subtype_mk _⟩ :
        C(ℂ, ↥(range τ))) using 1
    exact ContinuousMap.ext fun w => Subtype.ext (hval w)
  let e := hτ.isOpenEmbedding.isEmbedding.toHomeomorph
  have hne : ∀ p : ↥(range τ ∩ Kᶜ), (e.symm ⟨p.1, p.2.1⟩).2 ≠ 0 := fun p h0 => p.2.2 <| by
    refine hτ.range_core.subset ⟨(e.symm ⟨p.1, p.2.1⟩).1, ?_⟩
    show τ ((e.symm ⟨p.1, p.2.1⟩).1, 0) = _
    rw [show τ ((e.symm ⟨p.1, p.2.1⟩).1, 0) = τ (e.symm ⟨p.1, p.2.1⟩) from
      congrArg τ (Prod.ext rfl h0.symm)]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨p.1, p.2.1⟩)
  let π : C(↥(range τ ∩ Kᶜ), Circle) :=
    ⟨fun p => Manifold.CollaredDisc.direction (e.symm ⟨p.1, p.2.1⟩).2,
      Manifold.CollaredDisc.contMDiffOn_direction.continuousOn.comp_continuous (by fun_prop) hne⟩
  refine not_isNullHomologousCurve_of_winds π (c := 1) hb (fun w => ?_) hγ
  have he : e.symm ⟨(γ w).1, (γ w).2.1⟩ = (1, ((w ^ b : Circle) : ℂ)) :=
    e.symm_apply_eq.2 (Subtype.ext (hval w))
  refine Circle.ext ?_
  show (Manifold.CollaredDisc.direction (e.symm ⟨(γ w).1, (γ w).2.1⟩).2 : ℂ) = _
  rw [he, Manifold.CollaredDisc.coe_direction (Circle.coe_ne_zero _), Circle.norm_coe]
  simp

/-- The classes of the straight loops of the torus about a knot, in the abelianised fundamental
group of its complement. -/
theorem IsOrientedTube.exists_torusHom (hτ : IsOrientedTube M.orientation K τ) :
    ∃ F : FundamentalGroup Torus 1 →*
        Abelianization (FundamentalGroup ↥Kᶜ (hτ.torusMap 1)),
      ∀ p q : ℤ, IsNullHomologousCurve (hτ.torusMap.comp (torusCurve p q)) ↔
        F (torusBaseClass p q) = 1 := by
  refine ⟨Abelianization.of.comp (FundamentalGroup.mapOfEq hτ.torusMap rfl), fun p q => ?_⟩
  have hb : hτ.torusMap 1 = (hτ.torusMap.comp (torusCurve p q)) 1 :=
    congrArg hτ.torusMap (by simp [torusCurve, Prod.ext_iff])
  have e := mapOfEq_torusBaseClass hτ.torusMap (hτ.torusMap.comp (torusCurve p q)) p q
    (fun _ => rfl) hb
  have key : ∀ y (hy : hτ.torusMap 1 = y), (Abelianization.of
      (FundamentalGroup.mapOfEq hτ.torusMap hy (torusBaseClass p q)) = 1 ↔
      Abelianization.of
        (FundamentalGroup.mapOfEq hτ.torusMap rfl (torusBaseClass p q)) = 1) :=
    fun y hy => by subst hy; exact Iff.rfl
  refine Iff.trans ?_ (key _ hb)
  rw [e]
  exact Iff.rfl

/-- Two Seifert-framed tubes of a knot in a homology sphere agree near it, after a diffeomorphism
of the solid torus with compact support and, possibly, reversing both factors. -/
theorem IsSeifertFramedTube.exists_germ_eq_near
    (hτ : IsSeifertFramedTube M.orientation K τ) (hτ' : IsSeifertFramedTube M.orientation K τ') :
    ∃ (R D : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ)) (δ : ℝ),
      0 < δ ∧ (R = Diffeomorph.refl _ _ _ ∨ R = tubeReversal) ∧
      IsOrientedTube M.orientation K (τ' ∘ R) ∧
      (∃ c : ℝ, ∀ q : Circle × ℂ, c ≤ ‖q.2‖ → D q = q) ∧
      ∀ q : Circle × ℂ, ‖q.2‖ < δ → τ (D q) = τ' (R q) := by
  obtain ⟨hτo, hl⟩ := hτ
  obtain ⟨hτo', hl'⟩ := hτ'
  obtain ⟨R, b, D, hR, hRτ, hc, δ, hδ, hD⟩ := hτo.exists_germ_twist hτo'
  have hlink : IsFramedLinkTubes M.orientation fun _ : Unit => τ :=
    ⟨fun _ => by
      have h := hτo
      rwa [← hτo.range_core] at h,
      fun i j hij => absurd (Subsingleton.elim i j) hij, inferInstance⟩
  obtain ⟨Φ, hΦ, hΦτ⟩ := hlink.exists_diffeomorph (fun _ => D) fun _ => hc
  have hnear : ∀ q : Circle × ℂ, ‖q.2‖ < δ → Φ (τ q) = τ' (R (discTwist b q)) :=
    fun q hq => (hΦτ () q).trans (hD q hq)
  suffices hb : b = 0 by
    subst hb
    refine ⟨R, D, δ, hδ, hR, hRτ, hc, fun q hq => ?_⟩
    rw [hD q hq, discTwist_apply, zpow_zero, Circle.coe_one, one_mul]
  -- the diffeomorphism keeps the knot
  have hK : Φ '' K = K := by
    refine (congrArg (Φ '' ·) hτo.range_core.symm).trans ?_
    rw [← range_comp]
    refine Eq.trans (congrArg range (funext fun z => ?_)) hRτ.range_core
    show Φ (τ (z, 0)) = τ' (R (z, 0))
    rw [hnear _ (by simpa using hδ), discTwist_apply, mul_zero]
  let Φ' : C(↥Kᶜ, ↥Kᶜ) := ⟨fun p => ⟨Φ p.1, fun h => p.2 (by
      obtain ⟨y, hy, e⟩ := hK.symm.subset h
      exact Φ.injective e ▸ hy)⟩,
    (Φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  -- small push-off of the longitude of the first tube
  set r : ℝ := min (δ / 2) 1 with hr
  have hr0 : 0 < r := lt_min (by positivity) one_pos
  have hrs : ∀ s : unitInterval, 0 < (1 - (s : ℝ)) + (s : ℝ) * r := fun s => by
    rcases s.2.2.eq_or_lt with h | h
    · simp [h, hr0]
    · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg s.2.1 hr0.le)
  have hrd : ‖((r : ℝ) : ℂ)‖ < δ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  let H₁ : C(unitInterval × Circle, ↥Kᶜ) := ⟨fun x => Φ' ⟨τ (x.2,
      ((1 - (x.1 : ℝ) + (x.1 : ℝ) * r : ℝ) : ℂ)),
      hτo.notMem (Complex.ofReal_ne_zero.2 (hrs x.1).ne')⟩,
    Φ'.continuous.comp ((hτo.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _)⟩
  let H₂ : C(unitInterval × Circle, ↥Kᶜ) := ⟨fun x => ⟨τ' (R (discTwist b (x.2,
      ((1 - (x.1 : ℝ) + (x.1 : ℝ) * r : ℝ) : ℂ)))),
      hRτ.notMem (mul_ne_zero (Circle.coe_ne_zero _) (Complex.ofReal_ne_zero.2 (hrs x.1).ne'))⟩,
    (hτo'.isOpenEmbedding.continuous.comp (R.continuous.comp
      ((discTwist b).continuous.comp (by fun_prop)))).subtype_mk _⟩
  let g : C(Circle, ↥Kᶜ) := ⟨fun z => H₂ (1, z), by fun_prop⟩
  have h₁ : (Φ'.comp hτo.longitude).Homotopic g :=
    ⟨⟨H₁, fun z => Subtype.ext (by simp [H₁, IsOrientedTube.longitude]),
      fun z => Subtype.ext (by
        simp only [H₁, g, H₂, ContinuousMap.coe_mk, Icc.coe_one, sub_self, zero_add, one_mul]
        exact hnear _ hrd)⟩⟩
  let γ : C(Circle, ↥Kᶜ) := ⟨fun z => H₂ (0, z), by fun_prop⟩
  have h₂ : γ.Homotopic g := ⟨⟨H₂, fun _ => rfl, fun _ => rfl⟩⟩
  have hγ : IsNullHomologousCurve γ :=
    ((hl.comp Φ').of_homotopic h₁).of_homotopic h₂.symm
  obtain ⟨F, hF⟩ := hτo'.exists_torusHom
  have h01 : F (torusBaseClass 0 1) = 1 := (hF 0 1).1 <| by
    convert hl' using 1
    exact ContinuousMap.ext fun z => Subtype.ext (by
      simp [IsOrientedTube.coe_torusMap, IsOrientedTube.longitude, torusCurve])
  have hb0 : F (torusBaseClass b 0) = 1 := by
    have hb1 : F (torusBaseClass b 1) = 1 := by
      rcases hR with hR | hR
      · refine (hF b 1).1 ?_
        convert hγ using 1
        exact ContinuousMap.ext fun z => Subtype.ext (by
          simp [γ, H₂, hR, IsOrientedTube.coe_torusMap, torusCurve, discTwist_apply])
      · have := (hF (-b) (-1)).1 (by
          convert hγ using 1
          exact ContinuousMap.ext fun z => Subtype.ext (by
            simp [γ, H₂, hR, IsOrientedTube.coe_torusMap, torusCurve, discTwist_apply,
              tubeReversal_apply]
            rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow]))
        rw [torusBaseClass_neg, map_inv] at this
        exact inv_eq_one.1 this
    rw [show torusBaseClass b 1 = torusBaseClass b 0 * torusBaseClass 0 1 by
      rw [torusBaseClass_mul, add_zero, zero_add], map_mul, h01, mul_one] at hb1
    exact hb1
  exact hτo'.eq_zero_of_isNullHomologousCurve_meridian ((hF b 0).2 hb0)

/-- Two Seifert-framed tubes of a knot in a homology sphere agree near it, after a diffeomorphism
and, possibly, reversing both factors. -/
theorem IsSeifertFramedTube.exists_diffeomorph_eq_near
    (hτ : IsSeifertFramedTube M.orientation K τ) (hτ' : IsSeifertFramedTube M.orientation K τ') :
    ∃ (Φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier)
      (R : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ)) (δ : ℝ),
      IsOrientationPreserving M.orientation M.orientation Φ ∧ 0 < δ ∧
      (R = Diffeomorph.refl _ _ _ ∨ R = tubeReversal) ∧
      IsOrientedTube M.orientation K (τ' ∘ R) ∧
      ∀ q : Circle × ℂ, ‖q.2‖ < δ → Φ (τ q) = τ' (R q) := by
  obtain ⟨R, D, δ, hδ, hR, hRτ, hc, hD⟩ := hτ.exists_germ_eq_near hτ'
  have hlink : IsFramedLinkTubes M.orientation fun _ : Unit => τ :=
    ⟨fun _ => by
      have h := hτ.1
      rwa [← hτ.1.range_core] at h,
      fun i j hij => absurd (Subsingleton.elim i j) hij, inferInstance⟩
  obtain ⟨Φ, hΦ, hΦτ⟩ := hlink.exists_diffeomorph (fun _ => D) fun _ => hc
  exact ⟨Φ, R, δ, hΦ, hδ, hR, hRτ, fun q hq => (hΦτ () q).trans (hD q hq)⟩

variable {N N' : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
  [IsManifold (𝓡 3) ∞ N'] [T2Space N] {o₁ : ManifoldOrientation (𝓡 3) N}
  {o₂ : ManifoldOrientation (𝓡 3) N'} {ε : ℤˣ}

omit [T2Space N] in
/-- A surgery with coefficient `±1` is surgery on the twisted tube. -/
theorem IsReciprocalGluing.exists_isFramedSurgeryGluing {σ : Circle × ℂ → N}
    {ψ : M.carrier → N} (h : IsReciprocalGluing M.orientation o₁ K ε τ σ ψ) :
    ∃ σ', IsFramedSurgeryGluing M.orientation o₁ (fun _ : Unit => τ ∘ discTwist (ε : ℤ)) σ' ψ := by
  obtain ⟨hτ, -⟩ := id h.tube
  have hc : coreCircle (τ ∘ discTwist (ε : ℤ)) = K := (hτ.comp_discTwist _).range_core
  have hl : IsFramedLinkTubes M.orientation fun _ : Unit => τ ∘ discTwist (ε : ℤ) :=
    ⟨fun _ => hc.symm ▸ hτ.comp_discTwist _,
      fun i j hij => absurd (Subsingleton.elim i j) hij, inferInstance⟩
  refine ⟨_, IsReciprocalGluing.isFramedSurgeryGluing hl (ε := ε) (S := σ) ?_⟩
  have e : (fun p : Circle × ℂ => (τ ∘ discTwist (ε : ℤ))
      (p.1, p.2 * ((p.1 ^ (-(ε : ℤ)) : Circle) : ℂ))) = τ := funext fun p => by
    rw [Function.comp_apply, discTwist_apply, mul_comm p.2, ← mul_assoc, ← Circle.coe_mul,
      ← zpow_add, add_neg_cancel, zpow_zero, Circle.coe_one, one_mul]
  rw [hc, e]
  exact h

/-- Two surgeries with coefficient `±1` on a knot in a homology sphere differ by a diffeomorphism
that preserves orientation. -/
theorem IsReciprocalSurgery.exists_diffeomorph_of_unit
    (h : IsReciprocalSurgery M.orientation o₁ K ε) (h' : IsReciprocalSurgery M.orientation o₂ K ε) :
    ∃ f : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N', IsOrientationPreserving o₁ o₂ f := by
  obtain ⟨τ, σ, ψ, hg⟩ := h
  obtain ⟨τ', σ', ψ', hg'⟩ := h'
  obtain ⟨Φ, R, δ, hΦ, hδ, hR, hRτ, heq⟩ := hg.tube.exists_diffeomorph_eq_near hg'.tube
  obtain ⟨S, hS⟩ := hg.exists_isFramedSurgeryGluing
  obtain ⟨S', hS'⟩ := hg'.exists_isFramedSurgeryGluing
  have hR0 : ∀ q : Circle × ℂ, (R q).2 = 0 ↔ q.2 = 0 := by
    rcases hR with rfl | rfl
    · exact fun _ => Iff.rfl
    · exact fun q => by simp [tubeReversal_apply]
  have hRex : ∀ q : Circle × ℂ, q.2 ≠ 0 → R (exchangeCircles q) = exchangeCircles (R q) := by
    rcases hR with rfl | rfl
    · exact fun _ _ => rfl
    · exact fun q hq => tubeReversal_exchangeCircles hq
  have hRtw : ∀ q : Circle × ℂ, R (discTwist (ε : ℤ) q) = discTwist (ε : ℤ) (R q) := by
    rcases hR with rfl | rfl
    · exact fun _ => rfl
    · exact fun q => by
        simp [tubeReversal_apply, discTwist_apply, ← Circle.coe_inv_eq_conj]
  have htubes : (τ' ∘ discTwist (ε : ℤ)) ∘ R = (τ' ∘ R) ∘ discTwist (ε : ℤ) :=
    funext fun q => congrArg τ' (hRtw q).symm
  have hcR : coreCircle ((τ' ∘ discTwist (ε : ℤ)) ∘ R) = K :=
    htubes ▸ (hRτ.comp_discTwist _).range_core
  have hl : IsFramedLinkTubes M.orientation fun _ : Unit => (τ' ∘ discTwist (ε : ℤ)) ∘ R :=
    ⟨fun _ => by rw [hcR, htubes]; exact hRτ.comp_discTwist _,
      fun i j hij => absurd (Subsingleton.elim i j) hij, inferInstance⟩
  have h₂ := hS'.precomp (fun _ => R) (fun _ => R) hl (fun _ => hR0) (fun _ => hR0) fun _ => hRex
  obtain ⟨S₁, h₁⟩ := (hS.comp_diffeomorph Φ hΦ).of_germ hl (δ := fun _ => δ) (fun _ => hδ)
    fun _ q hq => by
      show τ' (discTwist (ε : ℤ) (R q)) = Φ (τ (discTwist (ε : ℤ) q))
      rw [heq _ (by simpa [discTwist_apply, Circle.norm_coe] using hq), hRtw]
  obtain ⟨f, hf, -⟩ := h₁.exists_diffeomorph h₂
  exact ⟨f, hf⟩

end Canon

end
