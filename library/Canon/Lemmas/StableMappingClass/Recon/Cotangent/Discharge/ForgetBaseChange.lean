/-
Push-forward by forgetting a point commutes with forgetting another.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.BoundaryHyperplanes
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Connected
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Cover
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.FibreBaseChange
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetFibre
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Kappa
import Canon.Lemmas.StableMappingClass.Recon.Givental.StrataDischarge

/-!
# Base change of forgetting along forgetting

On smooth curves two points can be forgotten in either order, so everywhere.  Near every fibre of
forgetting a point the classes of degree above two vanish, and over a smooth curve those of degree
two are multiples of any class with non-zero push-forward, such a class being non-null near each
fibre.  So base change along forgetting another point holds for every class as soon as it holds
for one class of degree two with non-zero push-forward.

## Main results

* `StableMappingClass.Recon.forget_forgetPenultimate`: forgetting two points in either order.
* `StableMappingClass.Recon.not_isNullNear_preimage`: non-nullity near the fibres.
* `StableMappingClass.Recon.isPushforward_pullback_forget`: base change.
-/

open AlgebraicTopology Function Set Topology DirectSum ModuliIntersectionData
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

/-- A smooth curve with two further marks forgotten one after the other keeps the first marks. -/
theorem exists_forget_forget {g n : ℕ} (h : 2 < 2 * g + n) (h' : 2 < 2 * g + (n + 1))
    {C : StableNodalCurve g (n + 2)} (hC : C.nodes = 0) :
    ∃ D : StableNodalCurve g n,
      forgetClass h (forgetClass h' (.mk C)) = .mk D ∧
        IsPresented D ∅ fun j => C.mark j.castSucc.castSucc := by
  obtain ⟨C₁, e₁, hC₁, hm₁, hs₁⟩ := exists_forget_smooth h' hC
  obtain ⟨C₂, e₂, hC₂, hm₂, hs₂⟩ := exists_forget_smooth h hC₁
  refine ⟨C₂, by rw [forgetClass_eq h' hs₁, forgetClass_eq h hs₂], biholTrans e₁ e₂,
    by rw [image_empty, nodePairs_eq_empty hC₂], fun j => ?_⟩
  rw [hm₂, hm₁]
  rfl

variable {M : ModuliIntersectionData.{1}} {g n : ℕ}

/-- **Two points are forgotten in either order.** -/
theorem forget_forgetPenultimate (hM : M.IsDeligneMumford) (h : 2 < 2 * g + n)
    (h' : 2 < 2 * g + (n + 1)) (z : M.space g (n + 2)) :
    M.forget h (forgetPenultimate M h' z) = M.forget h (M.forget h' z) := by
  obtain ⟨e, hr, -, -, hf, -⟩ := exists_moduliHomeomorph hM
  have := StableMappingClass.Moduli.t2Space g n
  have := (e g n).symm.t2Space
  refine congrFun (Continuous.ext_on ((dense_smooth (g := g) (n := n + 2)
    exists_modelFamily).preimage (e g (n + 2)).isOpenMap) (ContinuousMap.continuous _)
    (ContinuousMap.continuous _) (f := ⇑((M.forget h).comp (forgetPenultimate M h')))
    (g := ⇑((M.forget h).comp (M.forget h'))) ?_) z
  rintro x ⟨C, hC, hx⟩
  set σ := Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))
  obtain ⟨A, hA, hAp⟩ := exists_forget_forget h h' hC
  obtain ⟨D, hD, e', he', hm'⟩ := exists_presented_relabelMap (isPresented_self C) σ
  have hD0 : D.nodes = 0 := by
    rw [← ncard_nodePairs D, ← he', nodePairs_eq_empty hC, image_empty, ncard_empty]
  obtain ⟨B, hB, hBp⟩ := exists_forget_forget h h' hD0
  refine (e g n).injective ?_
  show e g n (M.forget h (M.forget h' (M.relabel (g := g) σ x))) =
    e g n (M.forget h (M.forget h' x))
  rw [hf, hf, hf, hf, hr, ← hx, hD, hA, hB]
  refine hBp.mk_eq (m' := fun j => e'.toEquiv (C.mark j.castSucc.castSucc)) ?_ rfl fun j => ?_
  · have hAp' := hAp.map e'
    rwa [image_empty] at hAp'
  · rw [hm', Equiv.symm_swap]
    exact congrArg (fun k => e'.toEquiv (C.mark k)) (Equiv.swap_apply_of_ne_of_ne
      ((Fin.castSucc_injective _).ne (Fin.castSucc_lt_last j).ne) (Fin.castSucc_lt_last _).ne)

/-- **A class pushing forward to a non-zero number is non-null near every fibre.** -/
theorem not_isNullNear_preimage {X Y : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] {d : ℕ} {weight : Y → ℕ}
    {chart : Y → OrbifoldChart d Y} (hY : IsOrbifoldAtlas weight chart) (hd : d ≠ 0)
    {f : C(X, Y)} {I : ComplexCohomology X →ₗ[ℂ] ℂ} {e : singularCocyclesB ℂ X ℂ 2} {c : ℂ}
    (hc : c ≠ 0) (he : IsPushforward f I hY.integral
      (ComplexCohomology.of 2 (Submodule.Quotient.mk e)) (c • 1)) (y : Y) :
    ¬IsNullNear (f ⁻¹' {y}) e.1 := by
  rintro ⟨N, hN, hyN, hk⟩
  set V : Set Y := (f '' Nᶜ)ᶜ
  have hV : IsOpen V :=
    (hN.isClosed_compl.isCompact.image f.continuous).isClosed.isOpen_compl
  have hyV : y ∈ V := fun ⟨x, hx, hxy⟩ => hx (hyN hxy)
  have hVN : f ⁻¹' V ⊆ N := fun x (hx : f x ∈ (f '' Nᶜ)ᶜ) =>
    by_contra fun hxN => hx ⟨x, hxN, rfl⟩
  have hk' : KillsRelCycles univ (f ⁻¹' V) e.1 := fun z hz hdz =>
    hk z (singularChainsIn_mono hVN _ hz)
      (singularChainsIn_mono (sdiff_subset_sdiff_left hVN) _ hdz)
  have h0 := hY.pullback_restrict_isPushforward hd hV
    (α := ComplexCohomology.of 2 (Submodule.Quotient.mk e))
    ((singularCohomologyRingMap_of ℂ _ _ _).trans ((congrArg (ComplexCohomology.of 2)
      ((map_restrict_mk_eq_zero_iff e _).2 hk')).trans (map_zero _))) he
  rw [map_smul, map_one, smul_eq_zero] at h0
  obtain h0 | h0 := h0
  · exact hc h0
  · have h1 := congrArg (ComplexCohomology.valueAt (⟨y, hyV⟩ : V)) h0
    rw [valueAt_unit, map_zero] at h1
    exact one_ne_zero h1

/-- The case of the three-pointed sphere: the classes of the line are scalars and multiples of
the class with non-zero integral. -/
private theorem isPushforward_pullback_forget_zero_three (hM : M.IsDeligneMumford)
    (hd : 3 * g + n - 3 = 0) (h : 2 < 2 * g + n) (h' : 2 < 2 * g + (n + 1)) {c : ℂ} (hc : c ≠ 0)
    {e : singularCohomologyB ℂ (M.space g (n + 1)) ℂ 2}
    (he : IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (ComplexCohomology.of 2 e) (c • 1))
    (hbase : IsPushforward (M.forget h') (M.integral g (n + 2)) (M.integral g (n + 1))
      (ComplexCohomology.pullback (forgetPenultimate M h') (ComplexCohomology.of 2 e)) (c • 1))
    {α : ComplexCohomology (M.space g (n + 1))} {β : ComplexCohomology (M.space g n)}
    (hαβ : IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β) :
    IsPushforward (M.forget h') (M.integral g (n + 2)) (M.integral g (n + 1))
      (ComplexCohomology.pullback (forgetPenultimate M h') α)
      (ComplexCohomology.pullback (M.forget h) β) := by
  classical
  have H := integralFacts_of_isDeligneMumford hM
  obtain ⟨hg0, hn3⟩ : g = 0 ∧ n = 3 := by omega
  have : Subsingleton (M.space g n) := by
    rw [hg0, hn3]
    exact subsingleton_space_zero_three hM
  have hone : M.integral g n 1 = 1 := by
    subst hg0 hn3
    exact H.integral_one
  obtain ⟨hT, hK, weight, chart, hP, hint⟩ :=
    exists_isOrbifoldAtlas_space hM (g := g) (n := n + 1) (by omega) (by omega)
  have := connectedSpace_space hM h'
  have hvalue : ∀ {x : ComplexCohomology (M.space g (n + 1))} {y : ComplexCohomology (M.space g n)},
      IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) x y →
        M.integral g n y = M.integral g (n + 1) x := fun hxy => by
    have h1 := hxy 1
    rwa [map_one, mul_one, mul_one] at h1
  have hec : M.integral g (n + 1) (ComplexCohomology.of 2 e) = c := by
    rw [← hvalue he, map_smul, hone, smul_eq_mul, mul_one]
  obtain ⟨x⟩ := (inferInstance : Nonempty (M.space g (n + 1)))
  have hβ : β = M.integral g (n + 1) α • 1 := by
    have h1 := hvalue hαβ
    rw [eq_valueAt_smul_one (M.forget h x) β, map_smul, hone, smul_eq_mul,
      mul_one] at h1
    rw [← h1]
    exact eq_valueAt_smul_one _ β
  rw [hβ, map_smul, map_one]
  intro γ
  rw [smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
  -- both sides are bilinear, and only the degrees two and two are left
  clear hαβ hβ
  induction α using DirectSum.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, add_mul, add_mul, map_add, hu, hv]
  | of k a =>
    induction γ using DirectSum.induction_on with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, mul_add, mul_add, map_add, hu, hv]
    | of l b =>
      change M.integral g (n + 1) (ComplexCohomology.of k a) *
          M.integral g (n + 1) (ComplexCohomology.of l b) =
        M.integral g (n + 2) (ComplexCohomology.pullback (forgetPenultimate M h')
            (ComplexCohomology.of k a) *
          ComplexCohomology.pullback (M.forget h') (ComplexCohomology.of l b))
      rcases lt_or_ge 2 k with hk | hk
      · rw [hP.eq_zero_of_degree_lt (by omega) (by omega) a]
        simp
      rcases lt_or_ge 2 l with hl | hl
      · rw [hP.eq_zero_of_degree_lt (by omega) (by omega) b]
        simp
      by_cases hkl : k = 2 ∧ l = 2
      · obtain ⟨rfl, rfl⟩ := hkl
        set r := M.integral g (n + 1) (ComplexCohomology.of 2 a) / c with hr
        have htop : ∀ k, k = 2 * (3 * g + (n + 1) - 3) →
            ∀ b : singularCohomologyB ℂ (M.space g (n + 1)) ℂ k,
              M.integral g (n + 1) (ComplexCohomology.of k b) = 0 → b = 0 := by
          rintro k rfl b hb
          exact eq_zero_of_integral_of_top hP (by omega) (hint ▸ hb)
        have ha : a = r • e := sub_eq_zero.1 (htop 2 (by omega) _ (by
          rw [map_sub, map_smul, map_sub, map_smul, hec, smul_eq_mul, hr,
            div_mul_cancel₀ _ hc, sub_self]))
        rw [ha, map_smul, map_smul, map_smul, smul_mul_assoc, smul_mul_assoc, map_smul, hec,
          ← hbase, smul_mul_assoc, one_mul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      · have h0 : M.integral g (n + 1) (ComplexCohomology.of k a) *
            M.integral g (n + 1) (ComplexCohomology.of l b) = 0 := by
          rcases not_and_or.1 hkl with hne | hne
          · rw [H.integral_of g (n + 1) (by omega) k a (by omega), zero_mul]
          · rw [H.integral_of g (n + 1) (by omega) l b (by omega), mul_zero]
        rw [h0, show ComplexCohomology.pullback (forgetPenultimate M h')
            (ComplexCohomology.of k a) = ComplexCohomology.of k
              (singularCohomologyB.map ℂ ℂ k (forgetPenultimate M h') a) from
            singularCohomologyRingMap_of ℂ _ k a,
          show ComplexCohomology.pullback (M.forget h') (ComplexCohomology.of l b) =
            ComplexCohomology.of l (singularCohomologyB.map ℂ ℂ l (M.forget h') b) from
            singularCohomologyRingMap_of ℂ _ l b]
        exact ((congrArg (M.integral g (n + 2)) (of_mul_of_eq _ _)).trans
          (H.integral_of g (n + 2) (by omega) _ _ (by omega))).symm

/-- **Base change of forgetting along forgetting**, from one class of degree two with non-zero
push-forward for which it holds. -/
theorem isPushforward_pullback_forget (hM : M.IsDeligneMumford) (g n : ℕ)
    (h : 2 < 2 * g + n) (h' : 2 < 2 * g + (n + 1))
    (hval : ∃ (c : ℂ) (e : singularCohomologyB ℂ (M.space g (n + 1)) ℂ 2), c ≠ 0 ∧
      IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
        (ComplexCohomology.of 2 e) (c • 1) ∧
      IsPushforward (M.forget h') (M.integral g (n + 2)) (M.integral g (n + 1))
        (ComplexCohomology.pullback (forgetPenultimate M h') (ComplexCohomology.of 2 e))
        (c • 1))
    (α : ComplexCohomology (M.space g (n + 1))) (β : ComplexCohomology (M.space g n))
    (hαβ : IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β) :
    IsPushforward (M.forget h') (M.integral g (n + 2)) (M.integral g (n + 1))
      (ComplexCohomology.pullback (forgetPenultimate M h') α)
      (ComplexCohomology.pullback (M.forget h) β) := by
  obtain ⟨c, e, hc, he, hbase⟩ := hval
  by_cases hd : 3 * g + n - 3 = 0
  · exact isPushforward_pullback_forget_zero_three hM hd h h' hc he hbase hαβ
  obtain ⟨e, rfl⟩ := singularCohomologyB.exists_mk_eq e
  obtain ⟨hTY, hKY, wY, cY, hY, hiY⟩ := exists_isOrbifoldAtlas_space hM h hd
  have := connectedSpace_space hM h
  have := connectedSpace_space hM h'
  obtain ⟨d, hdP⟩ : ∃ d, 3 * g + (n + 1) - 3 = d + 1 := ⟨3 * g + n - 3, by omega⟩
  have hatlas := exists_isOrbifoldAtlas_space_hyperplanes hM h' (by omega)
  rw [hdP] at hatlas
  obtain ⟨hTX, hKX, wP, cP, hP, hiP, hcov⟩ := hatlas
  rw [hiP, hiY] at hαβ he
  rw [hiP] at hbase ⊢
  refine isPushforward_pullback_of_fibreSpan (ι := Unit) (e := fun _ => e) (b := fun _ => c • 1)
    hP hY hP hd (by omega) (hP.integral_ne_zero d.succ_ne_zero)
    (forget_forgetPenultimate hM h h') (fun k hk a => ?_) (isClosed_boundary hM g (n + 1)) hcov
    (fun q _ j hj w hw => ?_) (fun q hq w hw => ?_) (fun _ => he) (fun _ => ?_) hαβ
  · exact (integralFacts_of_isDeligneMumford hM).integral_of g (n + 2) (by omega) k a (by omega)
  · have hset : {x | (q, x) ∈ {z : M.space g (n + 1) × M.space g (n + 1) |
        M.forget h z.1 = M.forget h z.2}} = M.forget h ⁻¹' {M.forget h q} :=
      Set.ext fun x => eq_comm
    rw [hset] at hw ⊢
    exact isNullNear_forget_preimage hM h _ hj hw
  · have hset : {x | (q, x) ∈ {z : M.space g (n + 1) × M.space g (n + 1) |
        M.forget h z.1 = M.forget h z.2}} = M.forget h ⁻¹' {M.forget h q} :=
      Set.ext fun x => eq_comm
    rw [hset] at hw
    obtain ⟨r, hr⟩ := exists_isNullNear_sub_smul hM h (forget_notMem_boundary hM h hq) hw
      ⟨univ, isOpen_univ, subset_univ _, isRelCocycleOn_univ_iff.2 (by
        rw [mem_singularCocycles_iff.1 e.2]; exact isVanishingOn_zero _ _)⟩
      (not_isNullNear_preimage hY hd hc he _)
    exact ⟨fun _ => r, by rwa [hset, Fintype.sum_unique]⟩
  · rwa [map_smul, map_one]

end StableMappingClass.Recon
