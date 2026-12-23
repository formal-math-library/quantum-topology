import Canon.Other.Proofs.Knot.SmoothRationalSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Class
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermGluing

/-!
# Moving smooth rational surgery to another tube

A smooth surgery depends on its tube only near the core, up to reversing both factors, and may be
carried along an orientation-preserving diffeomorphism of the sphere.

## Main results

* `Canon.IsRationalSurgeryGluing.comp_diffeomorph`
* `Canon.IsRationalSurgeryGluing.of_germ`
-/

noncomputable section

open Topology Module Set Filter Function
open scoped Manifold ContDiff ComplexConjugate

attribute [local instance] finrank_real_complex_fact'

namespace Canon

/-- An orientation-preserving diffeomorphism carries a Seifert-framed tube to one of the image
of the knot. -/
theorem IsSeifertFramedTube.comp_diffeomorph {K : Set SphereThree}
    {τ : Circle × ℂ → SphereThree} {o : ManifoldOrientation (𝓡 3) SphereThree}
    (h : IsSeifertFramedTube o K τ) (D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (hD : IsOrientationPreserving o o D) : IsSeifertFramedTube o (D '' K) (D ∘ τ) := by
  obtain ⟨hτ, hl⟩ := h
  have hc : coreCircle (D ∘ τ) = D '' K := by
    rw [← hτ.range_core, coreCircle, ← range_comp]
    rfl
  refine ⟨hc ▸ hτ.comp_of_subset (subset_univ _) D.injective.injOn
    (fun p _ => D.isLocalDiffeomorph p) (fun p _ => hD p), ?_⟩
  let g : C(↥Kᶜ, ↥(D '' K)ᶜ) :=
    ⟨fun x => ⟨D x, fun hx => x.2 (D.injective.mem_set_image.1 hx)⟩,
      (D.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact hl.comp g

/-- The change of coordinates `(z, r u) ↦ (z ^ e u ^ q, r z ^ f u ^ p)` of a punctured solid
torus. -/
def linearExchange (e f p q : ℤ) (x : Circle × ℂ) : Circle × ℂ :=
  (x.1 ^ e * Circle.exp x.2.arg ^ q,
    (‖x.2‖ : ℂ) * (x.1 ^ f * Circle.exp x.2.arg ^ p : Circle))

theorem linearExchange_mul_coe (e f p q : ℤ) (z u : Circle) {r : ℝ} (hr : 0 < r) :
    linearExchange e f p q (z, (r : ℂ) * u) =
      (z ^ e * u ^ q, (r : ℂ) * (z ^ f * u ^ p : Circle)) := by
  simp [linearExchange, Complex.arg_real_mul _ hr, Circle.exp_arg, abs_of_pos hr, Circle.norm_coe]

theorem norm_linearExchange_snd (e f p q : ℤ) (x : Circle × ℂ) :
    ‖(linearExchange e f p q x).2‖ = ‖x.2‖ := by
  simp [linearExchange, Circle.norm_coe]

theorem linearExchange_snd_ne_zero {e f p q : ℤ} {x : Circle × ℂ} (hx : x.2 ≠ 0) :
    (linearExchange e f p q x).2 ≠ 0 :=
  norm_ne_zero_iff.1 (by rwa [norm_linearExchange_snd, norm_ne_zero_iff])

/-- The inverse matrix gives the inverse change of coordinates. -/
theorem linearExchange_linearExchange {e f p q : ℤ} (h : e * p - q * f = 1) {x : Circle × ℂ}
    (hx : x.2 ≠ 0) : linearExchange p (-f) e (-q) (linearExchange e f p q x) = x := by
  obtain ⟨z, w⟩ := x
  obtain ⟨u, r, hr, rfl⟩ : ∃ (u : Circle) (r : ℝ), 0 < r ∧ w = (r : ℂ) * u :=
    ⟨Circle.exp w.arg, ‖w‖, norm_pos_iff.2 hx, by
      rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩
  rw [linearExchange_mul_coe _ _ _ _ _ _ hr, linearExchange_mul_coe _ _ _ _ _ _ hr]
  have key : ∀ i j k l : ℤ, (z ^ e * u ^ q) ^ i * (z ^ f * u ^ p) ^ j = z ^ k * u ^ l ↔
      z ^ (e * i + f * j) * u ^ (q * i + p * j) = z ^ k * u ^ l := fun i j k l => by
    rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
      ← zpow_add, ← zpow_add]
  refine Prod.ext ?_ (congrArg (fun c : Circle => (r : ℂ) * c) ?_)
  · refine ((key p (-q) 1 0).2 ?_).trans (by rw [zpow_one, zpow_zero, mul_one])
    rw [show e * p + f * -q = 1 by linear_combination h, show q * p + p * -q = 0 by ring]
  · refine ((key (-f) e 0 1).2 ?_).trans (by rw [zpow_one, zpow_zero, one_mul])
    rw [show e * -f + f * e = 0 by ring, show q * -f + p * e = 1 by linear_combination h]

/-- The change of coordinates is smooth off the core. -/
theorem contMDiffOn_linearExchange (e f p q : ℤ) :
    ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (linearExchange e f p q)
      offCore := by
  intro x hx
  have hpow : ∀ {g : Circle × ℂ → Circle}, ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 1) ∞ g x →
      ∀ k : ℤ, ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 1) ∞ (fun y => g y ^ k) x := fun hg k => by
    cases k with
    | ofNat m => simpa using hg.pow m
    | negSucc m => simpa only [zpow_negSucc] using (hg.pow (m + 1)).inv
  have hu : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 1) ∞
      (fun y : Circle × ℂ => Circle.exp y.2.arg) x :=
    contMDiffAt_fst.comp x (contMDiffOn_exchangeCircles.contMDiffAt (offCore.isOpen.mem_nhds hx))
  have hz : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 1) ∞ (fun y : Circle × ℂ => y.1) x :=
    contMDiffAt_fst
  have hn : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun y : Circle × ℂ => (‖y.2‖ : ℂ)) x :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x.2 (contDiffAt_norm ℝ hx))).contMDiffAt.comp x
      contMDiffAt_snd
  refine ContMDiffAt.contMDiffWithinAt (((hpow hz e).mul (hpow hu q)).prodMk ?_)
  exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.contMDiffAt.comp x (hn.prodMk_space
    (((contMDiff_coe_sphere (n := 1)).contMDiffAt).comp x ((hpow hz f).mul (hpow hu p))))

/-- The change of coordinates is a local diffeomorphism off the core. -/
theorem isLocalDiffeomorphAt_linearExchange {e f p q : ℤ} (h : e * p - q * f = 1)
    {x : Circle × ℂ} (hx : x.2 ≠ 0) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (linearExchange e f p q) x :=
  ⟨{ toFun := linearExchange e f p q
     invFun := linearExchange p (-f) e (-q)
     source := offCore
     target := offCore
     map_source' := fun _ hy => linearExchange_snd_ne_zero hy
     map_target' := fun _ hy => linearExchange_snd_ne_zero hy
     left_inv' := fun _ hy => linearExchange_linearExchange h hy
     right_inv' := fun y hy => by
       simpa using linearExchange_linearExchange (e := p) (f := -f) (p := e) (q := -q)
         (by linear_combination h) (x := y) hy
     open_source := offCore.isOpen
     open_target := offCore.isOpen
     contMDiffOn_toFun := contMDiffOn_linearExchange e f p q
     contMDiffOn_invFun := contMDiffOn_linearExchange p (-f) e (-q) }, hx, fun _ _ => rfl⟩

/-- The reversal commutes with a linear change of coordinates. -/
theorem tubeReversal_linearExchange (e f p q : ℤ) {x : Circle × ℂ} (hx : x.2 ≠ 0) :
    tubeReversal (linearExchange e f p q x) = linearExchange e f p q (tubeReversal x) := by
  obtain ⟨z, w⟩ := x
  obtain ⟨u, r, hr, rfl⟩ : ∃ (u : Circle) (r : ℝ), 0 < r ∧ w = (r : ℂ) * u :=
    ⟨Circle.exp w.arg, ‖w‖, norm_pos_iff.2 hx, by
      rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩
  have hc : ∀ c : Circle, conj ((r : ℂ) * c) = (r : ℂ) * (c⁻¹ : Circle) := fun c => by
    rw [map_mul, Complex.conj_ofReal, Circle.coe_inv_eq_conj]
  rw [linearExchange_mul_coe _ _ _ _ _ _ hr, tubeReversal_apply, tubeReversal_apply, hc, hc,
    linearExchange_mul_coe _ _ _ _ _ _ hr]
  simp only [mul_inv, inv_zpow]

namespace IsRationalSurgeryGluing

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) N} {K : Set SphereThree} {p q : ℤ}
  {τ τ' : Circle × ℂ → SphereThree} {σ : Circle × ℂ → N} {ψ : SphereThree → N}

theorem isClosed_knot (h : IsRationalSurgeryGluing o K p q τ σ ψ) : IsClosed K := by
  obtain ⟨hτ, -⟩ := h.tube
  rw [← hτ.range_core]
  exact (isCompact_range (hτ.isOpenEmbedding.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed

/-- Off the core the new solid torus is the old one after a change of coordinates. -/
theorem exists_forall_eq_linearExchange (h : IsRationalSurgeryGluing o K p q τ σ ψ) :
    ∃ e f : ℤ, e * p - q * f = 1 ∧
      ∀ x : Circle × ℂ, x.2 ≠ 0 → σ x = ψ (τ (linearExchange e f p q x)) := by
  obtain ⟨e, f, hef, hglue⟩ := h.gluing
  refine ⟨e, f, hef, fun x hx => ?_⟩
  have e1 : ((‖x.2‖ : ℝ) : ℂ) * Circle.exp x.2.arg = x.2 := by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have e2 := hglue x.1 (Circle.exp x.2.arg) _ (norm_pos_iff.2 hx)
  rwa [e1] at e2

/-- The gluing map is a local diffeomorphism off the knot. -/
theorem isLocalDiffeomorphAt (h : IsRationalSurgeryGluing o K p q τ σ ψ) {x : SphereThree}
    (hx : x ∉ K) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x :=
  have : Nonempty SphereThree := ⟨x⟩
  isLocalDiffeomorphAt_of_injOn h.isClosed_knot.isOpen_compl h.contMDiffOn h.injOn
    (fun _ hy => PreservesOrientation.bijective (E := EuclideanSpace ℝ (Fin 3))
      (F := EuclideanSpace ℝ (Fin 3)) (h.orientation _ hy)) hx

/-- Surgery is carried along an orientation-preserving diffeomorphism of the sphere. -/
theorem comp_diffeomorph (h : IsRationalSurgeryGluing o K p q τ σ ψ)
    (D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (hD : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      D) :
    IsRationalSurgeryGluing o (D '' K) p q (D ∘ τ) σ (ψ ∘ D.symm) := by
  have hU : (D '' K)ᶜ = D.symm ⁻¹' Kᶜ := by
    ext x
    simp only [mem_compl_iff, mem_preimage]
    refine not_congr ⟨?_, fun hx => ⟨_, hx, D.apply_symm_apply x⟩⟩
    rintro ⟨y, hy, rfl⟩
    rwa [D.symm_apply_apply]
  obtain ⟨e, f, hef, hglue⟩ := h.gluing
  exact
    { tube := h.tube.comp_diffeomorph D hD
      newTube_isOpenEmbedding := h.newTube_isOpenEmbedding
      newTube_isLocalDiffeomorph := h.newTube_isLocalDiffeomorph
      contMDiffOn := by
        rw [hU]; exact h.contMDiffOn.comp D.symm.contMDiff.contMDiffOn fun _ hx => hx
      injOn := by rw [hU]; exact fun x hx y hy e => D.symm.injective (h.injOn hx hy e)
      image_compl := by
        rw [hU, image_comp, image_preimage_eq (f := ⇑D.symm) _ D.symm.surjective, h.image_compl]
      orientation := fun x hx => by
        have hx' : D.symm x ∈ Kᶜ := (Set.ext_iff.1 hU x).1 hx
        have hs : PreservesOrientationAt (ManifoldOrientation.sphere 3)
            (ManifoldOrientation.sphere 3) D.symm x := by
          have hD' : PreservesOrientationAt (ManifoldOrientation.sphere 3)
              (ManifoldOrientation.sphere 3) D (D.symm x) := hD _
          refine hD'.of_comp_left ?_ (D.contMDiff.mdifferentiableAt (by simp))
            (D.symm.contMDiff.mdifferentiableAt (by simp))
          exact (preservesOrientationAt_id x).congr (.of_forall D.apply_symm_apply)
        exact PreservesOrientationAt.comp (g := ψ) (f := D.symm) (o' := ManifoldOrientation.sphere 3)
          (h.orientation _ hx') hs
          ((h.contMDiffOn.contMDiffAt (h.isClosed_knot.isOpen_compl.mem_nhds hx')).mdifferentiableAt
            (by simp))
          (D.symm.contMDiff.mdifferentiableAt (by simp))
      gluing := ⟨e, f, hef, fun z u r hr => by
        simp only [comp_apply, D.symm_apply_apply]
        exact hglue z u r hr⟩ }

/-- Surgery depends on the tube only near its core, up to reversing both factors. -/
theorem of_germ (h : IsRationalSurgeryGluing o K p q τ σ ψ)
    (hτ' : IsSeifertFramedTube (ManifoldOrientation.sphere 3) K τ')
    {R : (Circle × ℂ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ)}
    (hR : R = Diffeomorph.refl _ _ _ ∨ R = tubeReversal) {δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ x : Circle × ℂ, ‖x.2‖ < δ → τ' x = τ (R x)) :
    ∃ σ', IsRationalSurgeryGluing o K p q τ' σ' ψ := by
  classical
  obtain ⟨e, f, hef, hσ⟩ := h.exists_forall_eq_linearExchange
  obtain ⟨ht', -⟩ := id hτ'
  have hRA : ∀ x : Circle × ℂ, x.2 ≠ 0 →
      R (linearExchange e f p q x) = linearExchange e f p q (R x) := by
    rcases hR with rfl | rfl
    exacts [fun _ _ => rfl, fun _ hx => tubeReversal_linearExchange e f p q hx]
  have hR0 : ∀ x, (R x).2 = 0 ↔ x.2 = 0 := by
    rcases hR with rfl | rfl
    exacts [fun _ => Iff.rfl, fun x => by simp [tubeReversal_apply]]
  have hoff : ∀ {x : Circle × ℂ}, x.2 ≠ 0 → τ' (linearExchange e f p q x) ∉ K := fun hx =>
    ht'.notMem (linearExchange_snd_ne_zero hx)
  have hcore : ∀ {x}, x ∉ K → ∀ z, ψ x ≠ σ (z, 0) := fun hx z hz =>
    h.image_compl.subset (mem_image_of_mem ψ hx) ⟨z, hz.symm⟩
  have hR0' : ∀ {x : Circle × ℂ}, x.2 = 0 → R x = ((R x).1, 0) := fun hx =>
    Prod.ext rfl ((hR0 _).2 hx)
  let σ' : Circle × ℂ → N := fun x =>
    if x.2 = 0 then σ (R x) else ψ (τ' (linearExchange e f p q x))
  have hnear : ∀ x, ‖x.2‖ < δ → σ' x = σ (R x) := fun x hx => by
    by_cases h0 : x.2 = 0
    · exact if_pos h0
    · rw [show σ' x = _ from if_neg h0, heq _ (by rwa [norm_linearExchange_snd]), hRA x h0,
        hσ _ (mt (hR0 x).1 h0)]
  have hloc : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ' := fun x => by
    by_cases h0 : x.2 = 0
    · refine ((R.isLocalDiffeomorph x).comp _ _
        (h.newTube_isLocalDiffeomorph _)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
        (show ‖x.2‖ < δ by simpa [h0] using hδ)] with y hy using hnear y hy
    · refine (((isLocalDiffeomorphAt_linearExchange hef h0).comp _ _
        (ht'.isLocalDiffeomorph _)).comp _ _
        (h.isLocalDiffeomorphAt (hoff h0))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds h0] with y hy using if_neg hy
  have hinj : Injective σ' := fun x y exy => by
    by_cases hx : x.2 = 0 <;> by_cases hy : y.2 = 0
    · simp only [σ', if_pos hx, if_pos hy] at exy
      exact R.injective (h.newTube_isOpenEmbedding.injective exy)
    · simp only [σ', if_pos hx, if_neg hy] at exy
      rw [hR0' hx] at exy
      exact absurd exy.symm (hcore (hoff hy) _)
    · simp only [σ', if_neg hx, if_pos hy] at exy
      rw [hR0' hy] at exy
      exact absurd exy (hcore (hoff hx) _)
    · simp only [σ', if_neg hx, if_neg hy] at exy
      have := ht'.isOpenEmbedding.injective (h.injOn (hoff hx) (hoff hy) exy)
      rw [← linearExchange_linearExchange hef hx, this, linearExchange_linearExchange hef hy]
  have hrange : (range fun z : Circle => σ' (z, 0)) = range fun z : Circle => σ (z, 0) := by
    simp only [σ', if_true]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨(R (z, 0)).1, congrArg σ (hR0' rfl).symm⟩
    · rintro _ ⟨z, rfl⟩
      obtain ⟨y, (hy : R y = (z, 0))⟩ := R.surjective (z, 0)
      have hy0 : y = (y.1, 0) := Prod.ext rfl ((hR0 y).1 (by rw [hy]))
      exact ⟨y.1, by show σ (R (y.1, 0)) = σ (z, 0); rw [← hy0, hy]⟩
  refine ⟨σ',
    { tube := hτ'
      newTube_isOpenEmbedding :=
        IsLocalHomeomorph.isOpenEmbedding_of_injective hloc.isLocalHomeomorph hinj
      newTube_isLocalDiffeomorph := hloc
      contMDiffOn := h.contMDiffOn
      injOn := h.injOn
      image_compl := by rw [hrange]; exact h.image_compl
      orientation := h.orientation
      gluing := ⟨e, f, hef, fun z u r hr => ?_⟩ }⟩
  rw [show σ' (z, (r : ℂ) * u) = _ from
    if_neg (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero u)),
    linearExchange_mul_coe _ _ _ _ _ _ hr]

end IsRationalSurgeryGluing

end Canon

end
