import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CocompactTranslation
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.ExistsFamily
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FilledEndGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.HolonomyConjugacy
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.SurgeryCoefficients
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.FormPairing
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.OrbitMeasure

/-!
# Fillings along a family of holonomies

Let representations of a group be close to the holonomy of a complete structure with one cusp and
normalised by the eigenvalue `exp (u / 2)` of the meridian. For small `u` they are conjugate to
holonomies of deformed structures, so for infinitely many `u` tending to zero their images in the
isometry group uniformize closed manifolds: the fillings along the coprime pairs which are the
coefficients of `u`. The kernel is then generated normally by the slope, and the elements fixing
the common fixed point of the peripheral pair form a cyclic group.

## Main results

* `Canon.IsCuspData.frequently_exists_fillingHolonomy`
-/

noncomputable section

open Complex Filter Set Topology
open scoped Matrix MatrixGroups

namespace Canon

open UpperHalfSpace3 DeformedEnd CoreCover IdealTetrahedron

namespace IsUniformizingGroup

variable {Δ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- The conjugate of a uniformizing group by an isometry uniformizes, compactly if it did. -/
theorem map_conj (hΔ : IsUniformizingGroup Δ (MulAction.orbitRel.Quotient Δ UpperHalfSpace3))
    (Q : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    IsUniformizingGroup (Δ.map (MulAut.conj Q).toMonoidHom)
      (MulAction.orbitRel.Quotient (Δ.map (MulAut.conj Q).toMonoidHom) UpperHalfSpace3) ∧
    (CompactSpace (MulAction.orbitRel.Quotient Δ UpperHalfSpace3) →
      CompactSpace
        (MulAction.orbitRel.Quotient (Δ.map (MulAut.conj Q).toMonoidHom) UpperHalfSpace3)) := by
  set Δ' := Δ.map (MulAut.conj Q).toMonoidHom
  let θ : Δ → Δ' := fun δ => ⟨Q * δ.1 * Q⁻¹, δ, δ.2, rfl⟩
  have hθ : ∀ γ : Δ', ∃ δ, θ δ = γ := fun ⟨_, δ, hδ, rfl⟩ => ⟨⟨δ, hδ⟩, rfl⟩
  have hact : ∀ (δ : Δ) p, θ δ • Q p = Q (δ • p) := fun δ p => by
    show (Q * δ.1 * Q⁻¹) (Q p) = Q (δ.1 p)
    simp [IsometryEquiv.mul_apply]
  refine ⟨⟨⟨fun {K L} hK hL => ?_⟩, fun γ p hp => ?_, ⟨Homeomorph.refl _⟩⟩, fun hc => ?_⟩
  · have := hΔ.properlyDiscontinuous
    refine ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Δ)
      (hK.image Q.symm.continuous) (hL.image Q.symm.continuous)).image θ).subset
        fun γ hγ => ?_
    obtain ⟨δ, rfl⟩ := hθ γ
    obtain ⟨_, ⟨x, hx, rfl⟩, hxL⟩ := hγ
    refine ⟨δ, ⟨δ • Q.symm x, ⟨_, mem_image_of_mem _ hx, rfl⟩, θ δ • x, hxL, ?_⟩, rfl⟩
    rw [← Q.apply_symm_apply x, hact, Q.symm_apply_apply, Q.symm_apply_apply]
  · obtain ⟨δ, rfl⟩ := hθ γ
    rw [← Q.apply_symm_apply p, hact, Q.apply_symm_apply] at hp
    have h1 := hΔ.eq_one_of_smul_eq δ (Q.symm p)
      (Q.injective (hp.trans (Q.apply_symm_apply p).symm))
    exact Subtype.ext (by simp [θ, h1])
  · let f : MulAction.orbitRel.Quotient Δ UpperHalfSpace3 →
        MulAction.orbitRel.Quotient Δ' UpperHalfSpace3 :=
      Quotient.map Q (by
        rintro p q ⟨δ, rfl⟩
        exact ⟨θ δ, hact δ q⟩)
    have hf : Continuous f := (continuous_quotient_mk'.comp Q.continuous).quotient_lift _
    have hfs : Function.Surjective f := fun x => by
      obtain ⟨p, rfl⟩ := Quotient.mk_surjective x
      exact ⟨Quotient.mk _ (Q.symm p), congrArg (Quotient.mk _) (Q.apply_symm_apply p)⟩
    exact hfs.compactSpace hf

end IsUniformizingGroup

namespace IsCuspData

variable {G : Type*} [Group G] {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {Φ : G ≃* Γ} {μ l : G} {h : ℝ} {τ : ℂ}

/-- The value of `vecDet` at the first basis vector and its image is the lower left entry. -/
private theorem vecDet_mulVec_first (A : Matrix (Fin 2) (Fin 2) ℂ) :
    vecDet ![1, 0] (A *ᵥ ![1, 0]) = A 1 0 := by
  simp [vecDet, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The matrices fixing the first basis vector up to scale form a subgroup. -/
private def fixingInfinity : Subgroup SL(2, ℂ) where
  carrier := {A | A.1 1 0 = 0}
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    show (A.1 * B.1) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, show A.1 1 0 = 0 from hA, show B.1 1 0 = 0 from hB]
  inv_mem' {A} hA := by
    show (A⁻¹).1 1 0 = 0
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simpa using hA

/-- The commutator of upper triangular matrices is a translation. -/
private theorem exists_commutator_eq {A B : SL(2, ℂ)} (hA : A ∈ fixingInfinity)
    (hB : B ∈ fixingInfinity) : ∃ b, A * B * A⁻¹ * B⁻¹ = translationMatrix b := by
  have dA := A.2
  have dB := B.2
  rw [Matrix.det_fin_two] at dA dB
  replace hA : A.1 1 0 = 0 := hA
  replace hB : B.1 1 0 = 0 := hB
  rw [hA, mul_zero, sub_zero] at dA
  rw [hB, mul_zero, sub_zero] at dB
  refine ⟨(A.1 * B.1 * A.1.adjugate * B.1.adjugate) 0 1, Subtype.ext ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.SpecialLinearGroup.coe_inv]
  simp only [Matrix.adjugate_fin_two, translationMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
  all_goals linear_combination (B.1 0 0 * B.1 1 1) * dA + dB

/-- The image of a commuting pair related by a coprime pair is cyclic. -/
private theorem exists_closure_eq_zpowers {H : Type*} [Group H] {a b : H} (hab : Commute a b)
    {p q : ℤ} (hpq : IsCoprime p q) (h1 : a ^ p * b ^ q = 1) :
    ∃ k : H, Subgroup.closure {a, b} = Subgroup.zpowers k := by
  obtain ⟨x, y, hxy⟩ := hpq
  refine ⟨a ^ (-y) * b ^ x, le_antisymm ((Subgroup.closure_le _).2 ?_)
    (Subgroup.zpowers_le.2 (mul_mem (zpow_mem (Subgroup.subset_closure (mem_insert a _)) _)
      (zpow_mem (Subgroup.subset_closure (mem_insert_of_mem a (mem_singleton b))) _)))⟩
  have hk : ∀ n : ℤ, (a ^ (-y) * b ^ x) ^ n = a ^ (-y * n) * b ^ (x * n) := fun n => by
    rw [(hab.zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul]
  have hrel : ∀ n : ℤ, a ^ (p * n) * b ^ (q * n) = 1 := fun n => by
    rw [zpow_mul, zpow_mul, ← (hab.zpow_zpow p q).mul_zpow, h1, one_zpow]
  intro z hz
  rcases hz with hz | hz <;> subst hz
  · refine ⟨-q, ?_⟩
    show (z ^ (-y) * b ^ x) ^ (-q) = z
    rw [hk, show -y * -q = 1 + p * -x by linear_combination hxy,
      show x * -q = q * -x by ring, zpow_add, zpow_one, mul_assoc, hrel, mul_one]
  · refine ⟨p, ?_⟩
    show (a ^ (-y) * z ^ x) ^ p = z
    rw [hk, show -y * p = p * -y by ring, show x * p = q * -y + 1 by linear_combination hxy,
      zpow_add, ← mul_assoc, hrel, one_mul, zpow_one]

/-- Near the complete structure every member of a normalised family is conjugate to the holonomy
of the deformed structure with the same length of the meridian. -/
private theorem eventually_conj_holonomy
    (hD : IsCuspData Γ (fun _ : Unit => (1 : SL(2, ℂ))) (fun _ => h) (fun _ => Φ μ) (fun _ => Φ l)
      (fun _ => τ))
    {ρ : ℂ → G →* SL(2, ℂ)} (hcont : ∀ g i j, ContinuousAt (fun u => (ρ u g).1 i j) 0)
    (hρ0 : ∀ g, (Φ g).1 = toIsometryEquiv (ρ 0 g))
    (hμ : ∀ᶠ u in 𝓝 (0 : ℂ), (ρ u μ).1 = !![exp (u / 2), 1; 0, exp (-(u / 2))])
    {K : (Unit → ℂ) → Γ → SL(2, ℂ)}
    {ρz : (Unit → ℂ) → Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {U : Set (Unit → ℂ)} {ε : ℝ}
    (hε : 0 < ε) {F : (Unit → ℂ) → HyperbolicDevelopingPair Γ}
    (hρz : ∀ z ∈ U, ∀ (γ : Γ) q, ρz z γ q = K z γ • γ • q)
    (htr : ∀ z ∈ U, ∀ i : Unit,
      (K z (Φ μ) * ((1 : SL(2, ℂ)) * translationMatrix 1 * (1 : SL(2, ℂ))⁻¹)).1.trace = 2 + z i)
    (hhol : ∀ u ∈ Metric.ball (0 : Unit → ℂ) ε, (F u).holonomy = ρz (traceParameter u))
    (hrig : ∃ S : Finset (Γ × UpperHalfSpace3), ∀ N ∈ 𝓝 (0 : Unit → ℂ), ∃ δ > (0 : ℝ),
      ∀ ρ' : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3),
        (∀ y ∈ S, dist (ρ' y.1 y.2) (y.1.1 y.2) < δ) →
        ∃ z ∈ N, z ∈ U ∧ ∃ C : SL(2, ℂ), ∀ γ p, ρ' γ (C • p) = C • ρz z γ p) :
    ∀ᶠ s in 𝓝 (0 : ℂ), ∃ C : SL(2, ℂ), toIsometryEquiv.comp (ρ s) =
      ((MulAut.conj (toIsometryEquiv C)).toMonoidHom.comp (F fun _ => s).holonomy).comp
        Φ.toMonoidHom := by
  obtain ⟨S, hS⟩ := hrig
  obtain ⟨δ, hδ, hδS⟩ := hS _ (image_traceParameter_mem_nhds
    (Metric.ball_mem_nhds (0 : Unit → ℂ) (lt_min hε one_pos)))
  have hnear : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ y ∈ S,
      dist (toIsometryEquiv (ρ s (Φ.symm y.1)) y.2) (y.1.1 y.2) < δ := by
    refine (Finset.eventually_all S).2 fun y _ => ?_
    have h1 : ContinuousAt (fun s => ρ s (Φ.symm y.1)) 0 :=
      IsInducing.subtypeVal.continuousAt_iff.2 (continuousAt_pi.2 fun i => continuousAt_pi.2
        fun j => hcont _ i j)
    have h2 : ContinuousAt (fun s => ρ s (Φ.symm y.1) • y.2) 0 :=
      (continuous_smul_point.continuousAt (x := (ρ 0 (Φ.symm y.1), y.2))).comp
        (f := fun s => (ρ s (Φ.symm y.1), y.2)) (h1.prodMk continuousAt_const)
    have h3 : y.1.1 y.2 = ρ 0 (Φ.symm y.1) • y.2 := by
      rw [← toIsometryEquiv_apply, ← hρ0, MulEquiv.apply_symm_apply]
    have h4 := h2.eventually (Metric.ball_mem_nhds _ hδ)
    filter_upwards [h4] with s hs
    rw [h3, toIsometryEquiv_apply]
    exact hs
  filter_upwards [hnear, hμ, Metric.ball_mem_nhds (0 : ℂ) (lt_min hε one_pos)] with s hs hsμ hsb
  obtain ⟨_, ⟨w, hw, rfl⟩, hwU, C, hC⟩ := hδS ((toIsometryEquiv.comp (ρ s)).comp
    Φ.symm.toMonoidHom) hs
  have hwn : ‖w ()‖ < 1 := (norm_le_pi_norm w ()).trans_lt
    ((mem_ball_zero_iff.1 hw).trans_le (min_le_right _ _))
  have hsn : ‖s‖ < 1 := (mem_ball_zero_iff.1 hsb).trans_le (min_le_right _ _)
  have hsε : (fun _ : Unit => s) ∈ Metric.ball (0 : Unit → ℂ) ε := by
    rw [mem_ball_zero_iff] at hsb ⊢
    exact (pi_norm_lt_iff hε).2 fun _ => hsb.trans_le (min_le_left _ _)
  have hconj : ∀ p : UpperHalfSpace3, ρ s μ • C • p = C •
      (K (traceParameter w) (Φ μ) * ((1 : SL(2, ℂ)) * translationMatrix 1 * (1 : SL(2, ℂ))⁻¹)) •
        p := fun p => by
    have h1 := hC (Φ μ) p
    rw [hρz _ hwU] at h1
    have h2 := hD.meridian_smul () p
    rw [one_smul, one_smul] at h2
    rw [mul_smul, one_mul, inv_one, mul_one, ← h2, ← h1]
    simp [toIsometryEquiv_apply]
  have hy : (ρ s μ).1.trace = 2 + (exp (s / 2) + exp (-(s / 2)) - 2) := by
    rw [hsμ, Matrix.trace_fin_two]
    simp
  have htp : traceParameter w = traceParameter fun _ : Unit => s :=
    (traceParameter_congr fun _ => eq_or_eq_neg_of_conj_of_trace hconj
      (htr _ hwU ()) hy hwn hsn).symm
  refine ⟨C, MonoidHom.ext fun g => IsometryEquiv.ext fun p => ?_⟩
  show toIsometryEquiv (ρ s g) p = (toIsometryEquiv C * (F fun _ => s).holonomy (Φ g) *
    (toIsometryEquiv C)⁻¹) p
  rw [hhol _ hsε, ← htp, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, ← map_inv]
  simp only [toIsometryEquiv_apply]
  rw [← hC (Φ g) (C⁻¹ • p), smul_inv_smul]
  show _ = toIsometryEquiv (ρ s (Φ.symm (Φ g))) p
  rw [MulEquiv.symm_apply_apply, toIsometryEquiv_apply]

/-- Along a normalised family of representations near the holonomy of a complete structure with
one cusp, infinitely many members tending to it are holonomies of closed fillings: for a coprime
pair `(p, q)` with `exp (u / 2) ^ p * L u ^ q = ± 1` the image in the isometry group uniformizes a
compact space, the kernel is generated normally by `μ ^ p * l ^ q`, and the elements fixing the
common fixed point of `μ` and `l` are the cyclic image of their group. -/
theorem frequently_exists_fillingHolonomy
    (hD : IsCuspData Γ (fun _ : Unit => (1 : SL(2, ℂ))) (fun _ => h) (fun _ => Φ μ) (fun _ => Φ l)
      (fun _ => τ))
    {ρ : ℂ → G →* SL(2, ℂ)} {L : ℂ → ℂ}
    (hcont : ∀ g i j, ContinuousAt (fun u => (ρ u g).1 i j) 0)
    (hρ0 : ∀ g, (Φ g).1 = toIsometryEquiv (ρ 0 g))
    (hμ : ∀ᶠ u in 𝓝 (0 : ℂ), (ρ u μ).1 = !![exp (u / 2), 1; 0, exp (-(u / 2))])
    (hl : ∀ᶠ u in 𝓝 (0 : ℂ), (ρ u l).1 *ᵥ ![1, 0] = L u • ![1, 0]) :
    ∃ᶠ u in 𝓝[≠] (0 : ℂ), ∃ p q : ℤ, IsCoprime p q ∧
      (exp (u / 2) ^ p * L u ^ q = 1 ∨ exp (u / 2) ^ p * L u ^ q = -1) ∧
      IsUniformizingGroup (toIsometryEquiv.comp (ρ u)).range
        (MulAction.orbitRel.Quotient (toIsometryEquiv.comp (ρ u)).range UpperHalfSpace3) ∧
      CompactSpace
        (MulAction.orbitRel.Quotient (toIsometryEquiv.comp (ρ u)).range UpperHalfSpace3) ∧
      (toIsometryEquiv.comp (ρ u)).ker = Subgroup.normalClosure {μ ^ p * l ^ q} ∧
      ∃ k : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3, k ≠ 1 ∧
        (Subgroup.closure {μ, l}).map (toIsometryEquiv.comp (ρ u)) = Subgroup.zpowers k ∧
        ∀ g, vecDet ![1, 0] ((ρ u g).1 *ᵥ ![1, 0]) = 0 ↔
          toIsometryEquiv (ρ u g) ∈ Subgroup.zpowers k := by
  have hΓ : IsUniformizingGroup Γ (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    ⟨hD.properlyDiscontinuous, hD.eq_one_of_smul_eq, ⟨Homeomorph.refl _⟩⟩
  obtain ⟨K, ρz, U, ε, F, k, T, -, -, hε, -, -, hρz, htr, hF, hhol, hT, -, -, -, hrig⟩ :=
    hD.exists_deformedStructures hΓ (𝕜 := ℝ) actsLinearly_real
  have hconj := eventually_conj_holonomy hD hcont hρ0 hμ hε hρz htr
    (fun u hu => (hhol u hu).2) hrig
  obtain ⟨ε₂, hε₂, hchart⟩ := CoefficientMap.exists_coefficientChart (τ := fun i u => T u i)
    (fun i => hT i 0 (Metric.mem_ball_self hε))
    (fun i => hF.modulus_im_ne_zero 0 (Metric.mem_ball_self hε) i)
  rw [frequently_nhdsWithin_iff]
  refine frequently_nhds_iff.2 fun V hV hVo => ?_
  obtain ⟨η, hη, hηV⟩ := Metric.mem_nhds_iff.1
    (inter_mem (hVo.mem_nhds hV) (hconj.and (hμ.and hl)))
  set r := min (min ε ε₂) η
  have hr : 0 < r := lt_min (lt_min hε hε₂) hη
  obtain ⟨-, hemb, -⟩ := hchart r hr ((min_le_left _ _).trans (min_le_right _ _))
  have hW : Set.range (fun u : Metric.ball (0 : Unit → ℂ) r =>
      fun i => CoefficientMap.coefficient (T u i) (u.1 i)) ∈
      𝓝 (fun _ : Unit => (OnePoint.infty : OnePoint (ℝ × ℝ))) :=
    hemb.isOpen_range.mem_nhds
      ⟨⟨0, Metric.mem_ball_self hr⟩, funext fun i => CoefficientMap.coefficient_zero _⟩
  obtain ⟨E, hE⟩ := exists_finset_forall_toReal_mem hW
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset ((E ()).image Prod.snd)
  let pq : {pq : ℤ × ℤ // IsCoprime pq.1 pq.2} := ⟨(1, n), isCoprime_one_left⟩
  obtain ⟨⟨u, hur⟩, hud⟩ := hE (fun _ => some pq) fun i pq' hi => by
    obtain rfl := Option.some.inj hi
    exact fun hm => hn (Finset.mem_image_of_mem Prod.snd hm)
  have huε : u ∈ Metric.ball (0 : Unit → ℂ) ε :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hur
  have hu0 : u () ≠ 0 := fun h0 => by
    have := congrFun hud ()
    simp only [h0, CoefficientMap.coefficient_zero] at this
    exact OnePoint.infty_ne_coe _ this
  have hpq : u () * (((1 : ℤ) : ℂ) + (n : ℂ) * T u ()) = 2 * Real.pi * Complex.I := by
    have := congrFun hud ()
    simp only [CoefficientMap.coefficient_of_ne_zero _ hu0] at this
    have h1 := (CoefficientMap.realCoords_eq_iff (hF.modulus_im_ne_zero u huε ()) hu0 _ _).2
      (OnePoint.coe_eq_coe.1 this).symm
    simp only [pq, ofReal_intCast] at h1
    linear_combination h1
  have hEnds : IsDevelopedEnds (fun _ => (1 : SL(2, ℂ))) (fun _ => τ) (fun _ => 2 * h)
      (F u) (k u) (T u) u :=
    hF.isDevelopedEnds huε (d := fun _ => some pq) fun _ => .inr ⟨pq, rfl, by
      linear_combination hpq⟩
  have hsV : u () ∈ Metric.ball (0 : ℂ) η := by
    rw [mem_ball_zero_iff] at hur ⊢
    exact ((norm_le_pi_norm u ()).trans_lt hur).trans_le (min_le_right _ _)
  obtain ⟨hV', ⟨C, hC⟩, hsμ, hsl⟩ := hηV hsV
  rw [show (fun _ : Unit => u ()) = u from funext fun _ => rfl] at hC
  refine ⟨u (), hV', ⟨1, n, isCoprime_one_left, ?_⟩, hu0⟩
  set π := toIsometryEquiv.comp (ρ (u ())) with hπdef
  set c := (MulAut.conj (toIsometryEquiv C)).toMonoidHom
  have hcinj : Function.Injective c := (MulAut.conj (toIsometryEquiv C)).injective
  have hker : π.ker = Subgroup.normalClosure {μ ^ (1 : ℤ) * l ^ n} := by
    have key : (Subgroup.normalClosure {μ ^ (1 : ℤ) * l ^ n}).map Φ.toMonoidHom =
        Subgroup.normalClosure {Φ μ ^ (1 : ℤ) * Φ l ^ n} := by
      rw [Subgroup.map_normalClosure _ _ Φ.surjective, Set.image_singleton]
      simp
    ext x
    rw [MonoidHom.mem_ker, hC]
    show c ((F u).holonomy (Φ x)) = 1 ↔ _
    rw [map_eq_one_iff c hcinj, ← MonoidHom.mem_ker,
      IsDevelopedEnds.ker_holonomy_eq_normalClosure hD hEnds (i := ()) hpq, ← key]
    exact Subgroup.mem_map_iff_mem Φ.injective
  have hrange : π.range = (F u).holonomy.range.map c := by
    rw [hC]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, ⟨Φ y, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨Φ.symm y, by simp⟩
  have hU := (hEnds.isUniformizingGroup_range hD).map_conj (toIsometryEquiv C)
  have hcpt := hU.2 (hEnds.compactSpace_quotient_range hD fun _ => hu0)
  rw [← hrange] at hcpt
  have hΔ := hU.1
  rw [← hrange] at hΔ
  have hslope : π (μ ^ (1 : ℤ) * l ^ n) = 1 := MonoidHom.mem_ker.1
    (hker ▸ Subgroup.subset_normalClosure (mem_singleton _))
  have hμ1 : π μ ≠ 1 := fun e => by
    have e' := eq_or_eq_neg_of_toIsometryEquiv_eq (A := ρ (u ()) μ) (B := 1)
      (by rw [map_one]; exact e)
    have h01 : (ρ (u ()) μ).1 0 1 = 1 := by rw [hsμ]; simp
    rcases e' with e' | e' <;> rw [e'] at h01 <;> simp at h01
  have hμfix : ρ (u ()) μ ∈ fixingInfinity := show (ρ (u ()) μ).1 1 0 = 0 by rw [hsμ]; simp
  have hlfix : ρ (u ()) l ∈ fixingInfinity := show (ρ (u ()) l).1 1 0 = 0 by
    have := congrFun hsl 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hcomm : Commute (π μ) (π l) := by
    have := (IsDevelopedEnds.commute_lattice hD ()).map (F u).holonomy
    rw [hC]
    exact this.map c
  have hmap : (Subgroup.closure {μ, l}).map π = Subgroup.closure {π μ, π l} := by
    rw [MonoidHom.map_closure, Set.image_pair]
  obtain ⟨k₀, hk₀⟩ := exists_closure_eq_zpowers hcomm isCoprime_one_left
    (by rw [← map_zpow, ← map_zpow, ← map_mul]; exact hslope)
  refine ⟨?_, hΔ, hcpt, hker, k₀, fun e => ?_, hmap.trans hk₀,
    fun g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · -- the eigenvalue of the slope
    have hL : (ρ (u ()) l).1 0 0 = L (u ()) := by
      have := congrFun hsl 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    let χ : fixingInfinity →* ℂ := {
      toFun := fun A => A.1.1 0 0
      map_one' := by simp
      map_mul' := fun A B => by
        show (A.1.1 * B.1.1) 0 0 = _
        simp [Matrix.mul_apply, Fin.sum_univ_two, show B.1.1 1 0 = 0 from B.2] }
    have hsl' : χ (⟨_, hμfix⟩ ^ (1 : ℤ) * ⟨_, hlfix⟩ ^ n) =
        exp (u () / 2) ^ (1 : ℤ) * L (u ()) ^ n := by
      rw [map_mul, map_zpow, map_zpow]
      simp [χ, hsμ, hL]
    rw [← hsl']
    rcases eq_or_eq_neg_of_toIsometryEquiv_eq (A := ρ (u ()) (μ ^ (1 : ℤ) * l ^ n)) (B := 1)
      (by rw [map_one]; exact hslope) with e | e <;> [left; right] <;>
      · show ((ρ (u ()) μ) ^ (1 : ℤ) * (ρ (u ()) l) ^ n).1 0 0 = _
        rw [← map_zpow, ← map_zpow, ← map_mul, e]
        simp
  · rw [e, Subgroup.zpowers_one_eq_bot, Subgroup.closure_eq_bot_iff] at hk₀
    exact hμ1 (hk₀ (mem_insert _ _))
  · -- an element fixing the end commutes with the meridian, as there are no parabolics
    rw [vecDet_mulVec_first] at hg
    obtain ⟨b, hb⟩ := exists_commutator_eq hg hμfix
    have h1 : π (g * μ * g⁻¹ * μ⁻¹) = 1 := congrArg Subtype.val
      (hΔ.eq_one_of_eq_translationMatrix (γ := ⟨_, g * μ * g⁻¹ * μ⁻¹, rfl⟩) (b := b) fun p => by
        show toIsometryEquiv (ρ (u ()) (g * μ * g⁻¹ * μ⁻¹)) p = _
        rw [toIsometryEquiv_apply]
        simp only [map_mul, map_inv, hb])
    have h2 : Commute (π g) (π μ) := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
      exact h1
    rw [hC] at h2 hμ1
    obtain ⟨x, hx⟩ := hEnds.exists_lattice_of_commute hD (i := ()) hu0
      (fun e => hμ1 (show c ((F u).holonomy (Φ μ)) = 1 by rw [e, map_one]))
      (δ := Φ g) (hcinj (by rw [map_mul, map_mul]; exact h2.eq))
    rw [← hk₀, ← hmap]
    refine ⟨μ ^ x.1 * l ^ x.2, mul_mem (zpow_mem (Subgroup.subset_closure (mem_insert μ _)) _)
      (zpow_mem (Subgroup.subset_closure (mem_insert_of_mem μ (mem_singleton l))) _), ?_⟩
    show π _ = π g
    rw [hC]
    show c ((F u).holonomy (Φ _)) = c ((F u).holonomy (Φ g))
    rw [hx, map_mul, map_zpow, map_zpow]
    rfl
  · rw [← hk₀, ← hmap] at hg
    obtain ⟨g', hg', he⟩ := hg
    have hfix : ρ (u ()) g' ∈ fixingInfinity := by
      refine (Subgroup.closure_le (K := fixingInfinity.comap (ρ (u ())))).2 ?_ hg'
      rintro _ (rfl | rfl)
      exacts [hμfix, hlfix]
    rw [vecDet_mulVec_first]
    rcases eq_or_eq_neg_of_toIsometryEquiv_eq (A := ρ (u ()) g)
        (B := ρ (u ()) g') he.symm with e | e
    · rw [e]; exact hfix
    · rw [e, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_eq_zero]; exact hfix

end IsCuspData

end Canon

end
