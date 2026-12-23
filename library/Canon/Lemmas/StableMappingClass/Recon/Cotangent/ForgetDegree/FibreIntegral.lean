/-
Push-forward by forgetting a point is the integral over a fibre.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Duality
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Connected
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.OrientationIntegral
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.SheetTest
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetFibre
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetDegree.Disc
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetDegree.FibreDisc
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetDegree.Local
import Canon.Lemmas.StableMappingClass.Recon.Framed.GoodPoints

/-!
# The degree of a class on a fibre

The curves with a further point of a smooth curve form the fibre of forgetting the point over it.
A class of degree two pushing forward to a number has this number as integral over the curve.

Route: at a point which no automorphism fixes a chart with one more mark gives a cocycle near the
fibre with one point, counted once, on each of the orbit; the cocycles near the fibre are a line.

## Main results

* `StableMappingClass.Recon.apply_eq_of_isPushforward`: the number is the integral on the curve.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Metric Topology Function DirectSum
open ModuliIntersectionData StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g n d : ℕ}

/-- A local universal family of any dimension name counts its centre. -/
theorem countsPoint_of_isLocalFamily {I : ComplexCohomology (M.space g n) →ₗ[ℂ] ℂ}
    {e : M.space g n ≃ₜ StableNodalCurve.Moduli g n}
    (hcount : ∀ (φ : ball (0 : Fin (3 * g + n - 3) → ℂ) 1 → StableNodalCurve.Moduli g n)
      (C : ball (0 : Fin (3 * g + n - 3) → ℂ) 1 → StableNodalCurve g n),
      StableNodalCurve.IsLocalFamily (3 * g + n - 3) φ C →
        CountsPoint (fun b => e.symm (φ b)) (C ⟨0, by simp⟩).automorphismCount I)
    (hd : 3 * g + n - 3 = d) {C : BallBase d → StableNodalCurve g n}
    (hC : StableNodalCurve.IsLocalFamily d (fun b => StableNodalCurve.Moduli.mk (C b)) C) :
    CountsPoint (fun b => e.symm (.mk (C b))) (C (ballCentre d)).automorphismCount I := by
  subst hd
  exact hcount _ _ hC

/-- Cocycles differing by one null near everything have the same class. -/
theorem mk_eq_smul_of_isNullNear {X : Type} [TopologicalSpace X]
    {w v : singularCocyclesB ℂ X ℂ 2} {c : ℂ} (h : IsNullNear univ (w.1 - c • v.1)) :
    (Submodule.Quotient.mk w : singularCohomologyB ℂ X ℂ 2) = c • Submodule.Quotient.mk v := by
  obtain ⟨N, -, hN, hk⟩ := h
  obtain ⟨β, -, hβ⟩ := hk.exists_primitive
  exact (singularCohomologyB.mk_eq_mk_iff (ψ := c • v)).2
    (mem_singularCoboundaries_succ_iff.2 ⟨β,
      (sub_eq_zero.1 (isVanishingOn_univ_iff.1 (hβ.mono hN))).symm⟩)

/-- **The degree on a fibre.**  A class of degree two pushing forward to `lam` has the integral
`lam` on every smooth curve at the centre of a local universal family, along the map placing a
further point. -/
theorem apply_eq_of_isPushforward (hM : M.IsDeligneMumford)
    (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n)
    (hf : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
      e g n (M.forget h x) = forgetClass h (e g (n + 1) x))
    (hcount : ∀ g n, 2 < 2 * g + n →
      ∀ (φ : ball (0 : Fin (3 * g + n - 3) → ℂ) 1 → StableNodalCurve.Moduli g n)
        (C : ball (0 : Fin (3 * g + n - 3) → ℂ) 1 → StableNodalCurve g n),
        StableNodalCurve.IsLocalFamily (3 * g + n - 3) φ C →
          CountsPoint (fun b => (e g n).symm (φ b)) (C ⟨0, by simp⟩).automorphismCount
            (M.integral g n))
    (h : 2 < 2 * g + n) (hd : 3 * g + n - 3 = d) (B : BallFamilyData g n d)
    (hφ : IsOpenEmbedding fun b => StableNodalCurve.Moduli.mk (B.curve b))
    {π : C((B.curve (ballCentre d)).carrier, M.space g (n + 1))}
    (hπ : ∀ x hx, e g (n + 1) (π x) = .mk (extraMark _ (B.nodes_eq (ballCentre d)) x hx))
    {J : ComplexCohomology (B.curve (ballCentre d)).carrier →ₗ[ℂ] ℂ} (hJ : CountsDiscs J)
    {ε : singularCocyclesB ℂ (M.space g (n + 1)) ℂ 2} {lam : ℂ}
    (hpush : IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (ComplexCohomology.of 2 (Submodule.Quotient.mk ε)) (lam • 1))
    {w : singularCocyclesB ℂ (B.curve (ballCentre d)).carrier ℂ 2}
    (hw : w.1 = singularCochainTransport ℂ π 2 ε.1) :
    J (ComplexCohomology.of 2 (Submodule.Quotient.mk w)) = lam := by
  classical
  have hC : (B.curve (ballCentre d)).nodes = 0 := B.nodes_eq _
  have := (B.curve (ballCentre d)).compactSpace
  have := connectedSpace_carrier_of_nodes_eq_zero (B.curve (ballCentre d)) hC
  have := StableMappingClass.Moduli.t2Space g (n + 1)
  have := StableMappingClass.Moduli.t2Space g n
  have := (e g (n + 1)).symm.t2Space
  have := (e g n).symm.t2Space
  have := finite_automorphisms h (B.curve (ballCentre d))
  have := Fintype.ofFinite (automorphisms (B.curve (ballCentre d)))
  -- a point which no automorphism fixes, and the charts there
  obtain ⟨F, hF, hmarks, hfix⟩ := exists_finite_forall_fixed h hC
  obtain ⟨x₀, -, hx₀F⟩ := ((infinite_of_isOpen_mem
    (isOpen_univ (X := (B.curve (ballCentre d)).carrier))
    (mem_univ (Classical.arbitrary (B.curve (ballCentre d)).carrier))).sdiff hF).nonempty
  have hx₀ : x₀ ∉ range (B.curve (ballCentre d)).mark := fun hm => hx₀F (hmarks hm)
  obtain ⟨r, hr, hsub, P, Ψc, ρ, hloc, hcentre, hρ, hmem, hΨc, hsnd, hd₁, hd₂, htarget, hP⟩ :=
    exists_isLocalFamily_extraMark h hd B hφ hx₀ fun f hf' => hfix f hf' x₀ hx₀F
  obtain ⟨φ₀, hφ₀d, hφ₀e, hφ₀0, hφ₀P⟩ :=
    exists_fibreDisc B hr hsub hρ hmem hΨc hsnd hd₁ hd₂ htarget hP
  have hc0 : ballShift hr hsub (ballCentre d) = ballCentre d :=
    Subtype.ext (by simp [ballShift])
  have hshift : IsOpenEmbedding (ballShift hr hsub) :=
    .of_continuous_injective_isOpenMap (continuous_ballShift hr hsub)
      (ballShift_injective hr hsub) fun U hU => by
        have := (isOpen_image_ballShift hr hsub hU).preimage
          (continuous_subtype_val (p := (· ∈ ball (0 : Fin d → ℂ) 1)))
        rwa [show (fun b => (ballShift hr hsub b : Fin d → ℂ)) '' U =
          Subtype.val '' (ballShift hr hsub '' U) by rw [image_image],
          Subtype.val_injective.preimage_image] at this
  have hΨ : IsOpenEmbedding fun b : BallBase d =>
      (e g n).symm (.mk (B.curve (ballShift hr hsub b))) :=
    (e g n).symm.isOpenEmbedding.comp (hφ.comp hshift)
  have hΦ : IsOpenEmbedding fun c : BallBase (d + 1) => (e g (n + 1)).symm (.mk (P.curve c)) :=
    (e g (n + 1)).symm.isOpenEmbedding.comp hloc.1
  set Φ : C(ball (0 : Fin (d + 1) → ℂ) 1, M.space g (n + 1)) := ⟨_, hΦ.continuous⟩ with hΦdef
  set Ψ : C(ball (0 : Fin d → ℂ) 1, M.space g n) := ⟨_, hΨ.continuous⟩ with hΨdef
  have hcomm : ∀ b, M.forget h (Φ b) = Ψ (ballFst d 1 b) := fun b => (e g n).injective (by
    obtain ⟨y, hy, hc, -⟩ := hP b
    rw [hf, hΦdef, hΨdef, ContinuousMap.coe_mk, ContinuousMap.coe_mk,
      Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, hc, forgetClass_extraMark]
    rfl)
  have hΨ0 : Ψ (ballZero d) = (e g n).symm (.mk (B.curve (ballCentre d))) :=
    congrArg (fun b => (e g n).symm (.mk (B.curve b))) hc0
  -- the multiplicities
  have ha : CountsPoint Φ 1 (M.integral g (n + 1)) := by
    have h1 := countsPoint_of_isLocalFamily (hcount g (n + 1) (by omega))
      (show 3 * g + (n + 1) - 3 = d + 1 by omega) hloc
    rwa [automorphismCount_eq_one_of_free hC hx₀ (fun f hf' => hfix f hf' x₀ hx₀F) hcentre] at h1
  have ha' : CountsPoint Ψ (Nat.card (automorphisms (B.curve (ballCentre d))))
      (M.integral g n) := by
    have h1 := countsPoint_of_isLocalFamily (hcount g n h) hd
      (C := (B.restrict hr hsub).curve)
      ⟨hφ.comp hshift, fun _ => rfl, (B.restrict hr hsub).isBallFamily⟩
    rwa [show ((B.restrict hr hsub).curve (ballCentre d)).automorphismCount =
        Nat.card (automorphisms (B.curve (ballCentre d))) from
      (congrArg (fun b => (B.curve b).automorphismCount) hc0).trans
        (automorphismCount_eq_card hC)] at h1
  -- the test cocycles
  obtain ⟨τ, hτ, hτ1⟩ := exists_ball_pointCocycle 1
  obtain ⟨q, hq⟩ := exists_isPositiveSimplexAtZero 1
  obtain ⟨sb, hsb⟩ := exists_isAffineSimplex (continuous_id (X := ball (0 : Fin 1 → ℂ) 1)) hq
  obtain ⟨p, hp⟩ := exists_isPositiveSimplexAtZero d
  obtain ⟨sa, hsa⟩ := exists_isAffineSimplex (continuous_id (X := ball (0 : Fin d → ℂ) 1)) hp
  obtain ⟨θ, hθ, hθ1⟩ : ∃ θ : singularCocyclesB ℂ (M.space g n) ℂ (2 * d),
      IsVanishingOn θ.1 {Ψ (ballZero d)}ᶜ ∧
        singularCochainTransport ℂ Ψ (2 * d) θ.1 sa = 1 := by
    rcases eq_or_ne d 0 with rfl | hd0
    · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
      have := subsingleton_space_zero_three hM
      exact ⟨constantCocycle ℂ _ (1 : ℂ), fun σ hσ => absurd (Subsingleton.elim _ _) (hσ default),
        rfl⟩
    · subst hd
      obtain ⟨_, _, weight, chart, hY, -⟩ := exists_isOrbifoldAtlas_space hM h hd0
      have hs : IsAffineSimplex Ψ p
          (SingularSimplex.ofMap (Ψ.comp (SingularSimplex.toMap sa))) := fun t ht =>
        (DFunLike.congr_fun
          (SingularSimplex.toMap_ofMap (Ψ.comp (SingularSimplex.toMap sa))) t).trans
            (congrArg Ψ (hsa t ht))
      obtain ⟨u, hu, hu1⟩ := hY.exists_pointCocycle hd0 hΨ hp hs
      exact ⟨u, mem_relativeCochains_iff_isVanishingOn.1 hu, hu1⟩
  obtain ⟨N, δ, hN, hFN, hΦN, hKN, hδ, hδK, hδΦ⟩ :=
    exists_sliceGerm (f := M.forget h) hΦ hΨ hcomm hτ
  set S := M.forget h ⁻¹' {Ψ (ballZero d)} with hSdef
  have hS : S = {x | forgetClass h (e g (n + 1) x) = .mk (B.curve (ballCentre d))} :=
    Set.ext fun x => by
    rw [hSdef, mem_preimage, mem_singleton_iff, hΨ0, mem_ofPred_eq, ← hf,
      Homeomorph.eq_symm_apply]
  have hδS : IsClosedNear S δ := ⟨N, hN, hFN, hδ⟩
  have hεS : IsClosedNear S ε.1 := ⟨univ, isOpen_univ, subset_univ S, isRelCocycleOn_univ_iff.2
    (by rw [mem_singularCocycles_iff.1 ε.2]; exact isVanishingOn_zero _ _)⟩
  have hne : ¬IsNullNear S δ := fun hnull => by
    have h0 := mul_eq_mul_of_isNullNear_sub_smul (e := 0) (lam := 0) (c := 1) hΦ hΨ hcomm ha ha'
      hθ hp hsa hθ1 hτ hq hsb (hτ1 q hq sb hsb) hN hFN hΦN hKN hδ hδK hδΦ
      (by
        intro γ
        rw [zero_smul, Submodule.Quotient.mk_zero]
        simp only [map_zero, zero_mul]
        exact (congrArg (fun z => M.integral g (n + 1) (z * _))
          ((ComplexCohomology.of 2).map_zero)).trans (by rw [zero_mul, map_zero]) |>.symm)
      (by
        rw [Submodule.coe_zero, zero_sub, one_smul, ← neg_one_smul ℂ δ]
        exact hnull.smul _)
    rw [zero_mul, one_mul, eq_comm, Nat.cast_eq_zero] at h0
    exact Nat.card_pos.ne' h0
  obtain ⟨c, hc⟩ : ∃ c : ℂ, IsNullNear S (ε.1 - c • δ) := by
    rw [hS] at hεS hδS hne ⊢
    exact exists_isNullNear_sub_smul_forgetClass (e g (n + 1)) h _ hC hεS hδS hne
  have hlam := mul_eq_mul_of_isNullNear_sub_smul hΦ hΨ hcomm ha ha' hθ hp hsa hθ1 hτ hq hsb
    (hτ1 q hq sb hsb) hN hFN hΦN hKN hδ hδK hδΦ hpush hc
  rw [Nat.cast_one, mul_one] at hlam
  -- the map of the curve is the fibre
  obtain ⟨π₀, hrange, hiff, hmk⟩ := exists_fibreMap h (B.curve (ballCentre d)) hC
  have hπ₀ : ∀ x, e g (n + 1) (π x) = π₀ x :=
    congrFun (Continuous.ext_on (dense_compl_of_finite (finite_range (B.curve (ballCentre d)).mark))
      ((e g (n + 1)).continuous.comp π.continuous) π₀.continuous fun x hx =>
        (hπ x hx).trans (hmk x hx).symm)
  have hπS : ∀ x, π x ∈ S := fun x => by
    rw [hS, mem_ofPred_eq, hπ₀]
    exact hrange.subset (mem_range_self x)
  have hπinv : ∀ σ ∈ automorphisms (B.curve (ballCentre d)), ∀ x, π (σ x) = π x := fun σ hσ x =>
    (e g (n + 1)).injective (by rw [hπ₀, hπ₀]; exact ((hiff _ _).2 ⟨σ, hσ, rfl⟩).symm)
  have hφ₀Φ : ∀ b : ball (0 : Fin 1 → ℂ) 1,
      π (φ₀ b) = Φ (ballPair d 1 (ballZero d, b)) := fun b => by
    obtain ⟨hy, hb⟩ := hφ₀P b
    exact (e g (n + 1)).injective ((hπ _ hy).trans
      (hb.symm.trans ((e g (n + 1)).apply_symm_apply _).symm))
  have h00 : ballPair d 1 (ballZero d, ballZero 1) = ballZero (d + 1) :=
    Subtype.ext ((splitCoord d 1).symm.map_zero)
  have hπx₀ : π x₀ = Φ (ballZero (d + 1)) := by
    rw [← hφ₀0, ← h00]
    exact hφ₀Φ (ballZero 1)
  -- its orbit
  set O : Finset (B.curve (ballCentre d)).carrier :=
    Finset.univ.image fun σ : automorphisms (B.curve (ballCentre d)) => σ.1 x₀
  have hOcard : O.card = Nat.card (automorphisms (B.curve (ballCentre d))) := by
    rw [Finset.card_image_of_injective, Finset.card_univ, Nat.card_eq_fintype_card]
    rintro ⟨σ, hσ⟩ ⟨σ', hσ'⟩ (heq : σ x₀ = σ' x₀)
    obtain ⟨f, hf', he⟩ := mem_automorphisms.1 (Subgroup.mul_mem _ (Subgroup.inv_mem _ hσ') hσ)
    refine Subtype.ext (Equiv.ext fun y => ?_)
    have h1 := hfix f hf' x₀ hx₀F (by rw [he, Equiv.Perm.mul_apply, heq]; simp) y
    rw [he, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq] at h1
    exact h1
  have hOiff : ∀ x, π x = Φ (ballZero (d + 1)) ↔ x ∈ O := fun x => by
    rw [← hπx₀]
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨σ, hσ, rfl⟩ := (hiff x₀ x).1 (by rw [← hπ₀, ← hπ₀, hx])
      exact Finset.mem_image.2 ⟨⟨σ, hσ⟩, Finset.mem_univ _, rfl⟩
    · obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hx
      exact hπinv σ.1 σ.2 x₀
  -- the germ on the curve
  set v : singularCocyclesB ℂ (B.curve (ballCentre d)).carrier ℂ 2 :=
    ⟨singularCochainTransport ℂ π 2 δ,
    mem_singularCocycles_iff.2 (by
      rw [← singularCochainTransport_singularCoboundary]
      exact isVanishingOn_univ_iff.1 ((isVanishingOn_transport π hδ.2).mono
        fun x _ => hFN (hπS x)))⟩
  have hv : J (ComplexCohomology.of 2 (Submodule.Quotient.mk v)) =
      Nat.card (automorphisms (B.curve (ballCentre d))) := by
    rw [← hOcard]
    refine hJ.apply_eq_card O hq v ((isVanishingOn_transport π hδK).mono fun x hx hxK =>
      hx ((hOiff x).1 (eq_of_mem_chartSlice hΨ hcomm hxK (hπS x)))) fun x hx => ?_
    obtain ⟨⟨σ, hσ⟩, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨f, hf', rfl⟩ := mem_automorphisms.1 hσ
    have hπf : ∀ b : ball (0 : Fin 1 → ℂ) 1,
        π (f.toEquiv (φ₀ b)) = Φ (ballPair d 1 (ballZero d, b)) := fun b =>
      (hπinv _ hσ _).trans (hφ₀Φ b)
    refine ⟨f.toEquiv ∘ φ₀, f.mdifferentiable_toFun.comp_mdifferentiableOn hφ₀d, ?_,
      congrArg f.toEquiv hφ₀0, fun b hb hbO => ?_, ?_⟩
    · exact (⟨f.toEquiv, f.mdifferentiable_toFun.continuous,
        f.mdifferentiable_invFun.continuous⟩ : (B.curve (ballCentre d)).carrier ≃ₜ
          (B.curve (ballCentre d)).carrier).isOpenEmbedding.comp hφ₀e
    · have h1 := congrArg (ballSnd d 1)
        (hΦ.injective (((hπf ⟨b, hb⟩).symm.trans ((hOiff _).2 hbO)).trans (congrArg Φ h00.symm)))
      rw [ballSnd_ballPair, ballSnd_ballPair] at h1
      exact congrArg Subtype.val h1
    let j : C(ball (0 : Fin 1 → ℂ) 1, (B.curve (ballCentre d)).carrier) :=
      ⟨fun b => f.toEquiv (φ₀ b), f.mdifferentiable_toFun.continuous.comp hφ₀e.continuous⟩
    refine ⟨SingularSimplex.ofMap (j.comp (SingularSimplex.toMap sb)), fun t ht =>
      (DFunLike.congr_fun (SingularSimplex.toMap_ofMap (j.comp (SingularSimplex.toMap sb))) t).trans
        (congrArg j (hsb t ht)), ?_⟩
    show singularCochainTransport ℂ j (2 * 1) (singularCochainTransport ℂ π (2 * 1) δ) sb = 1
    rw [singularCochainTransport_comp,
      show π.comp j = Φ.comp (ballAxis d 1) from ContinuousMap.ext hπf,
      ← singularCochainTransport_comp, hδΦ, singularCochainTransport_comp,
      show (ballSnd d 1).comp (ballAxis d 1) = ContinuousMap.id _ from
        ContinuousMap.ext fun b => ballSnd_ballPair (ballZero d, b),
      singularCochainTransport_id]
    exact hτ1 q hq sb hsb
  have hclass := mk_eq_smul_of_isNullNear (w := w) (v := v) (c := c) (by
    have h1 := hc.transport π
    rw [map_sub, map_smul, ← hw] at h1
    exact h1.mono fun x _ => hπS x)
  rw [hclass]
  refine (congrArg J ((ComplexCohomology.of 2).map_smul c _)).trans ((J.map_smul c _).trans ?_)
  rw [hv, smul_eq_mul, hlam]

end StableMappingClass.Recon
