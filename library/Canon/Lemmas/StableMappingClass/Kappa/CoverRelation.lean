/-
A vanishing kappa class on two genera forces a power of the Euler class to vanish.
-/
import Canon.Lemmas.StableMappingClass.Kappa.Additivity
import Canon.Lemmas.StableMappingClass.Kappa.ClosedClass
import Canon.Lemmas.StableMappingClass.Kappa.CoverEuler
import Canon.Lemmas.StableMappingClass.Kappa.ExtensionPullback
import Canon.Lemmas.StableMappingClass.Kappa.FiniteIndex
import Canon.Lemmas.StableMappingClass.Kappa.GradedCohomology
import Canon.Lemmas.StableMappingClass.Kappa.SignedEuler

/-!
# The relation of the threefold covers

On the bundle of the threefold covers the Euler classes upstairs and downstairs differ by a class
that dies on the surface with boundary and has the value `2` on the fibre.  So the integrals of
their powers differ by twice the restriction to the section of the cofactor in the factorisation
of the difference of the powers, a positive multiple of a power of the class of the loop.  The
integrals are pull-backs of the kappa classes of the two genera: if these vanish, so does the
power of the Euler class on a subgroup of finite index of the pointed group, hence on the group.

## Main results

* `StableMappingClass.exists_powDifference`: the cofactor and its restriction.
* `StableMappingClass.BoundaryChains.exists_transfer_powDifference`: the integrals.
* `StableMappingClass.Kappa.cupPow_eq_zero_of_closedKappa`: the relation.
-/

open CategoryTheory Finsupp Rep DirectSum groupCohomology
open StableMappingClass.Graded (cls mk_π_eq mk_commute)
open Surface.Johnson (wordStabilizer)

noncomputable section

namespace StableMappingClass

variable {k G E : Type} [CommRing k] [Group G] [Group E]

/-- **The cofactor of the difference of two powers** and its restriction along a homomorphism
under which one class is a multiple of the other. -/
theorem exists_powDifference (x y : groupCohomology (Rep.trivial k E k) 2) (s : G →* E)
    {u : groupCohomology (Rep.trivial k G k) 2}
    (hy : groupCohomology.map (A := Rep.trivial k E k) (B := Rep.trivial k G k) s (𝟙 _) 2 y = u)
    {c : k}
    (hx : groupCohomology.map (A := Rep.trivial k E k) (B := Rep.trivial k G k) s (𝟙 _) 2 x =
      c • u) :
    ∀ n, ∃ W : groupCohomology (Rep.trivial k E k) (2 * n + 2),
      groupCohomology.map (A := Rep.trivial k E k) (B := Rep.trivial k G k) s (𝟙 _)
          (2 * n + 2) W = (∑ i ∈ Finset.range (n + 2), c ^ i) • cupPow u n ∧
        of (Graded k E) 2 (cls (y - x)) * of (Graded k E) (2 * n + 2) (cls W) =
          of (Graded k E) (2 * (n + 1) + 2) (cls (cupPow y (n + 1) - cupPow x (n + 1)))
  | 0 => by
    refine ⟨y + x, ?_, ?_⟩
    · rw [map_add, hy, hx]
      simp [Finset.sum_range_succ, add_smul, one_smul, cupPow]
    · have e : ∀ a : groupCohomology (Rep.trivial k E k) 2, of (Graded k E) (2 * (0 + 1) + 2)
          (cls (cupPow a (0 + 1))) = of (Graded k E) 2 (cls a) * of (Graded k E) 2 (cls a) :=
        fun a => (of_mul_of (A := Graded k E) (i := 2) (j := 2) (cls a) (cls a)).symm
      have h : Commute (of (Graded k E) 2 (cls x)) (of (Graded k E) 2 (cls y)) := by
        rw [Commute, SemiconjBy, of_mul_of, of_mul_of]
        exact of_eq_of_gradedMonoid_eq (mk_commute (by decide) (cls x) (GradedMonoid.mk 2 (cls y)))
      simp only [map_sub, map_add, e]
      change (of (Graded k E) 2 (cls y) - of (Graded k E) 2 (cls x)) *
        (of (Graded k E) 2 (cls y) + of (Graded k E) 2 (cls x)) = _
      rw [sub_mul, mul_add, mul_add, h.eq]
      abel
  | n + 1 => by
    obtain ⟨W, hW, hrel⟩ := exists_powDifference x y s hy hx n
    refine ⟨cupPow x (n + 1) + trivialCup (2 * n + 2) 2 W y, ?_, ?_⟩
    · have h1 := map_cupPow s x (n + 1)
      rw [hx] at h1
      replace h1 := h1.trans (cupPow_smul c u (n + 1))
      rw [map_add, Finset.sum_range_succ (n := n + 2), add_comm _ (c ^ (n + 2)), add_smul, h1]
      refine congrArg₂ (· + ·) rfl ?_
      refine (map_trivialCup_of_hom (p := 2 * n + 2) (q := 2) s W y).trans ?_
      rw [hW, hy, map_smul, LinearMap.smul_apply]
      rfl
    · have e : ∀ (a : groupCohomology (Rep.trivial k E k) 2) (j : ℕ),
          of (Graded k E) (2 * (j + 1) + 2) (cls (cupPow a (j + 1))) =
            of (Graded k E) (2 * j + 2) (cls (cupPow a j)) * of (Graded k E) 2 (cls a) :=
        fun a j => (of_mul_of (A := Graded k E) (i := 2 * j + 2) (j := 2) (cls (cupPow a j))
          (cls a)).symm
      have e' : of (Graded k E) (2 * (n + 1) + 2) (cls (trivialCup (2 * n + 2) 2 W y)) =
          of (Graded k E) (2 * n + 2) (cls W) * of (Graded k E) 2 (cls y) :=
        (of_mul_of (A := Graded k E) (i := 2 * n + 2) (j := 2) (cls W) (cls y)).symm
      have hc : ∀ {j : ℕ} (a : Graded k E j) (b : groupCohomology (Rep.trivial k E k) 2),
          of (Graded k E) 2 (cls b) * of (Graded k E) j a =
            of (Graded k E) j a * of (Graded k E) 2 (cls b) := fun a b => by
        rw [of_mul_of, of_mul_of]
        exact of_eq_of_gradedMonoid_eq (mk_commute (by decide) (cls b) (GradedMonoid.mk _ a))
      simp only [map_sub, map_add] at hrel ⊢
      rw [e y (n + 1), e x (n + 1), e', mul_add, ← mul_assoc, hrel, sub_mul, sub_mul, hc, hc]
      abel

omit [Group G] [Group E] in
/-- Evaluation is subtractive in the cochain. -/
theorem chainEval_fun_sub {n : ℕ} (a b : (Fin n → E) → k) (v : FibreChain k G E n) :
    chainEval (a - b) v = chainEval a v - chainEval b v := by
  rw [eq_sub_iff_add_eq, ← chainEval_add, sub_add_cancel]

/-- A difference of classes integrates to the difference of the integrals. -/
theorem IsTransferIntegral.sub {p : E →* G} {T : ∀ n, (Fin n → G) → FibreChain k G E (n + 2)}
    {n : ℕ}
    {a a' : groupCohomology (Rep.trivial k E k) (n + 2)}
    {b b' : groupCohomology (Rep.trivial k G k) n}
    (h : IsTransferIntegral p T a b) (h' : IsTransferIntegral p T a' b') :
    IsTransferIntegral p T (a - a') (b - b') := by
  obtain ⟨hT, f, w, rfl, rfl, hw⟩ := h
  obtain ⟨-, f', w', rfl, rfl, hw'⟩ := h'
  refine ⟨hT, f - f', w - w', map_sub _ _ _, map_sub _ _ _, fun g => ?_⟩
  rw [map_sub, map_sub, chainEval_fun_sub, Pi.sub_apply, hw, hw']

namespace BoundaryChains

variable {k : Type} [CommRing k] {E U C G : Type} [Group E] [Group U] [Group C] [Group G]
  {pE : E →* G} {pU : U →* G} {pC : C →* G} {r : U →* E} {j : C →* U} {s : G →* E}

/-- **The integrals of two powers**: for two cocycles with difference a coboundary on the surface
with boundary, along the transfer of the opposite sign. -/
theorem exists_transfer_powDifference (B : BoundaryChains k pU pC j) (hr : pE.comp r = pU)
    (hs : pE.comp s = MonoidHom.id G) (hrj : r.comp j = s.comp pC)
    (y x : cocycles (Rep.trivial k E k) 2) (h : (Fin 1 → U) → k)
    (hh : inhomogeneousCochains.d (Rep.trivial k U k) 1 h =
      fun t => iCocycles (Rep.trivial k E k) 2 (y - x) (r ∘ t))
    {vy vx a : k}
    (hv : ∀ t, pullCochain (B.transfer r s 0) (iCocycles (Rep.trivial k E k) 2 y) t = vy ∧
      pullCochain (B.transfer r s 0) (iCocycles (Rep.trivial k E k) 2 x) t = vx ∧
      pullCochain (B.transfer r s 0) (iCocycles (Rep.trivial k E k) 2 (y - x)) t = a) :
    ∃ T : ∀ n, (Fin n → G) → FibreChain k G E (n + 2), IsTransfer pE T ∧
      IsFibreValue pE (π _ 2 y) (T 0 ![]) (-vy) ∧ IsFibreValue pE (π _ 2 x) (T 0 ![]) (-vx) ∧
      ∀ (n : ℕ) (W : groupCohomology (Rep.trivial k E k) (2 * n + 2))
        (b b' : groupCohomology (Rep.trivial k G k) (2 * (n + 1))),
        of (Graded k E) 2 (cls (π _ 2 y - π _ 2 x)) * of (Graded k E) (2 * n + 2) (cls W) =
          of (Graded k E) (2 * (n + 1) + 2)
            (cls (cupPow (π _ 2 y) (n + 1) - cupPow (π _ 2 x) (n + 1))) →
        IsTransferIntegral pE T (cupPow (π _ 2 y) (n + 1)) b →
        IsTransferIntegral pE T (cupPow (π _ 2 x) (n + 1)) b' →
        b - b' = -(a • groupCohomology.map (A := Rep.trivial k E k) (B := Rep.trivial k G k) s
          (𝟙 _) (2 * n + 2) W) := by
  let φ : ∀ n, Rep.free k G (Fin n → G) ⟶ Rep.free k G (Fin (n + 2) → E) :=
    fun n => (-1 : k) • B.transfer r s n
  have hφ₀ : φ 0 ≫ inducedBarD k pE 1 = 0 := by
    simp only [φ, Linear.smul_comp, B.transfer_zero hr hs hrj, smul_zero]
  have hφ : ∀ n, φ (n + 1) ≫ inducedBarD k pE (n + 2) = barComplex.d k G n ≫ φ n := fun n => by
    simp only [φ, Linear.smul_comp, Linear.comp_smul, B.transfer_comm hr hs hrj]
  have hT := isTransfer_homChains φ hφ₀ hφ
  have hval : ∀ {n} (f : (Fin (n + 2) → E) → k) t,
      chainEval f (homChains φ n t) = -pullCochain (B.transfer r s n) f t := fun f t => by
    rw [chainEval_homChains, pullCochain_smul]
    simp
  refine ⟨homChains φ, hT, ⟨hT.1 _, y, rfl, by rw [hval, (hv _).1]⟩,
    ⟨hT.1 _, x, rfl, by rw [hval, (hv _).2.1]⟩, fun n W b b' hrel hb hb' => ?_⟩
  induction W using groupCohomology_induction_on with
  | h w =>
  have hm : 2 + (2 * n + 2) = 2 * (n + 1) + 2 := by omega
  have hd : inhomogeneousCochains.d (Rep.trivial k E k) (2 * (n + 1) + 2)
      (TrivialCup.mulAt hm (iCocycles (Rep.trivial k E k) 2 (y - x))
        (iCocycles (Rep.trivial k E k) (2 * n + 2) w)) = 0 := by
    refine (TrivialCup.d_mulAt hm _ _).trans ?_
    rw [TrivialCup.d_iCocycles, TrivialCup.d_iCocycles]
    funext t
    change (0 : k) * _ + ((-1 : ℤ) ^ 2) • (_ * (0 : k)) = 0
    simp
  let Q : cocycles (Rep.trivial k E k) (2 * (n + 1) + 2) :=
    cocyclesMk (A := Rep.trivial k E k) _ hd
  have hQ : π (Rep.trivial k E k) _ Q =
      cupPow (π _ 2 y) (n + 1) - cupPow (π _ 2 x) (n + 1) := by
    have e : Graded.mkπ (cocycleMul (y - x) w) = Graded.mkπ Q :=
      mk_π_eq hm _ _ fun t => by
        rw [iCocycles_mk, Graded.cocycleMul_values]
        rfl
    rw [← map_sub, of_mul_of] at hrel
    refine DirectSum.of_injective (β := Graded k E) _ ((of_eq_of_gradedMonoid_eq e).symm.trans
      (Eq.trans ?_ hrel))
    exact congrArg (of (Graded k E) (2 + (2 * n + 2)))
      (EilenbergMacLane.trivialCup_π_cocycles (y - x) w).symm
  obtain ⟨u, hu⟩ := exists_cocycle_pullCochain pE (B.transfer_comm hr hs hrj (2 * (n + 1))) Q
  have hprod := B.π_mul_eq_smul hr hs hrj (y - x) a (fun t => (hv t).2.2) h hh hm rfl w
    (pullCocycle s w) (fun t => congrFun (iCocycles_pullCocycle s w) t) u
    (by rw [hu, iCocycles_mk])
  have hint : IsTransferIntegral pE (homChains φ) (π _ _ Q) (π _ _ (-u)) :=
    ⟨hT, Q, -u, rfl, rfl, fun t => by rw [map_neg, Pi.neg_apply, hu, hval]⟩
  rw [hQ] at hint
  rw [(hb.sub hb').unique hint, map_neg, hprod]
  obtain ⟨w', hw', hw'x⟩ := map_π s w
  have hp : pullCocycle s w = w' := by
    apply (ModuleCat.mono_iff_injective (iCocycles _ (2 * n + 2))).1 inferInstance
    rw [iCocycles_pullCocycle]
    exact (funext hw'x).symm
  rw [← hp] at hw'
  exact congrArg (fun t => -(a • t)) hw'.symm

end BoundaryChains

namespace Kappa

variable {m : ℕ}

/-- The restrictions of the two Euler classes to the base are the class of the loop and three
times it. -/
theorem exists_coverClass (hm : 1 ≤ m) (hg : Closing.TwistKernel (m + 1))
    {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup (m + 1)) ℚ) 2}
    (hψ : IsExtensionClass (pointedAct (m + 1)).rangeRestrict (wordTwist (m + 1)) ψ)
    {ψ' : groupCohomology (Rep.trivial ℚ (pointedGroup (coverGenus m)) ℚ) 2}
    (hψ' : IsExtensionClass (pointedAct (coverGenus m)).rangeRestrict (wordTwist (coverGenus m))
      ψ') :
    ∃ e : groupCohomology (Rep.trivial ℚ (coverBase m) ℚ) 2,
      groupCohomology.map (A := Rep.trivial ℚ (pointedGroup (coverGenus m)) ℚ)
        (B := Rep.trivial ℚ (coverBase m) ℚ) (coverAction hg) (𝟙 _) 2 ψ' = e ∧
      groupCohomology.map (A := Rep.trivial ℚ (pointedGroup (m + 1)) ℚ)
        (B := Rep.trivial ℚ (coverBase m) ℚ) (coverBase m).subtype (𝟙 _) 2 ψ = (3 : ℚ) • e := by
  obtain ⟨e, he⟩ := exists_isExtensionClass (k := ℚ) (q := coverProj m)
    (MonoidHom.rangeRestrict_surjective _)
    (coverTwist_mem_center m) (not_isOfFinOrder_coverTwist hm) (ker_coverProj hg)
  have hcomm : (pointedAct (m + 1)).rangeRestrict.comp (coverStabilizer m).subtype =
      (coverBase m).subtype.comp (coverProj m) := (MonoidHom.subtype_comp_rangeRestrict _).symm
  have htwist : (coverStabilizer m).subtype (coverTwist m) = wordTwist (m + 1) ^ (3 : ℤ) :=
    (zpow_ofNat (wordTwist (m + 1)) 3).symm
  refine ⟨e, ?_, ?_⟩
  · refine (hψ'.map_eq_smul he (coverRestrict m) (coverAction hg)
      (MonoidHom.ext fun θ => (coverAction_coverProj hg θ).symm) 1
      (coverRestrict_coverTwist.trans (zpow_one _).symm)).trans ?_
    rw [Int.cast_one, one_smul]
  · refine (hψ.map_eq_smul he (coverStabilizer m).subtype (coverBase m).subtype
      hcomm 3 htwist).trans ?_
    rw [Int.cast_ofNat]

/-- Composed pull-backs along homomorphisms with a given composite. -/
theorem map_map_of_comp {A B C : Type} [Group A] [Group B] [Group C] {f : A →* B} {f' : B →* C}
    {f'' : A →* C} (h : f'.comp f = f'') {n : ℕ}
    (a : groupCohomology (Rep.trivial ℚ C ℚ) n) :
    groupCohomology.map (A := Rep.trivial ℚ B ℚ) (B := Rep.trivial ℚ A ℚ) f (𝟙 _) n
        (groupCohomology.map (A := Rep.trivial ℚ C ℚ) (B := Rep.trivial ℚ B ℚ) f' (𝟙 _) n a) =
      groupCohomology.map (A := Rep.trivial ℚ C ℚ) (B := Rep.trivial ℚ A ℚ) f'' (𝟙 _) n a := by
  subst h
  exact map_map_apply f f' a

/-- A power of a class vanishes if it does for a multiple of a class on a subgroup of finite
index. -/
theorem cupPow_eq_zero_of_subgroup {P : Type} [Group P] (S : Subgroup P) [S.FiniteIndex]
    {a : groupCohomology (Rep.trivial ℚ P ℚ) 2} {e : groupCohomology (Rep.trivial ℚ S ℚ) 2} {c : ℚ}
    (ha : groupCohomology.map (A := Rep.trivial ℚ P ℚ) (B := Rep.trivial ℚ S ℚ) S.subtype (𝟙 _)
      2 a = c • e) {n : ℕ} (he : cupPow e n = 0) : cupPow a n = 0 := by
  have : S.subtype.range.FiniteIndex := by rw [Subgroup.range_subtype]; infer_instance
  refine map_injective_of_charZero S.subtype Subtype.val_injective (2 * n + 2)
    (Eq.trans ?_ (map_zero _).symm)
  rw [map_cupPow, ha, cupPow_smul, he, smul_zero]

/-- **The relation of the threefold covers**: if the kappa classes of degree `n + 1` of the genera
`m + 1` and `3 m + 2` vanish, so does the power `n + 1` of the Euler class of the pointed group. -/
theorem cupPow_eq_zero_of_closedKappa (m : ℕ) (hm : 1 ≤ m)
    (hT : ∀ h, m + 1 ≤ h → Closing.TwistKernel h)
    {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup (m + 1)) ℚ) 2}
    {ψ' : groupCohomology (Rep.trivial ℚ (pointedGroup (coverGenus m)) ℚ) 2}
    (hψ : IsExtensionClass (pointedAct (m + 1)).rangeRestrict (wordTwist (m + 1)) ψ)
    (hψ' : IsExtensionClass (pointedAct (coverGenus m)).rangeRestrict (wordTwist (coverGenus m))
      ψ') (n : ℕ)
    {K : groupCohomology (Rep.trivial ℚ (Closing.closedGroup (m + 1)) ℚ) (2 * (n + 1))}
    {K' : groupCohomology (Rep.trivial ℚ (Closing.closedGroup (coverGenus m)) ℚ) (2 * (n + 1))}
    (hK : IsKappaIntegral (pointedProj (m + 1)) ψ (m + 1) (n + 1) K)
    (hK' : IsKappaIntegral (pointedProj (coverGenus m)) ψ' (coverGenus m) (n + 1) K')
    (h : K = 0) (h' : K' = 0) : cupPow ψ n = 0 := by
  have hG : m + 1 ≤ coverGenus m := by unfold coverGenus; omega
  have hg := hT (m + 1) le_rfl
  obtain ⟨e, hey', hexψ⟩ := exists_coverClass hm hg hψ hψ'
  obtain ⟨B, hB⟩ := exists_coverChains hg hm
  obtain ⟨y, x, p, hy, hx, hp, hv⟩ := exists_coverEuler hm hg (hT _ (by omega)) (hT _ hG)
    (hT _ (by omega)) hψ hψ' hB
  obtain ⟨T, hTr, hvy, hvx, hrule⟩ := B.exists_transfer_powDifference
    (rightHom_comp_coverClosed hg) SemidirectProduct.rightHom_comp_inr
    (coverClosed_comp_coverLoop hg) y x p hp hv
  obtain ⟨b, hb⟩ := hTr.exists_isTransferIntegral (n := 2 * (n + 1)) (cupPow (π _ 2 y) (n + 1))
  obtain ⟨b', hb'⟩ := hTr.exists_isTransferIntegral (n := 2 * (n + 1)) (cupPow (π _ 2 x) (n + 1))
  have hey := ((congrArg _ hy).trans (map_map_of_comp (f := SemidirectProduct.inr)
    (SemidirectProduct.lift_comp_inr ..) ψ')).trans hey'
  have hex := ((congrArg _ hx).trans (map_map_of_comp (f := SemidirectProduct.inr)
    (SemidirectProduct.lift_comp_inr ..) ψ)).trans hexψ
  obtain ⟨W, hW, hrel⟩ := exists_powDifference (π _ 2 x) (π _ 2 y) SemidirectProduct.inr hey hex n
  have hκ : IsKappaIntegral SemidirectProduct.rightHom
      (bundleEuler (hT _ hG) ψ' (coverAction hg)) (coverGenus m) (n + 1) b :=
    ⟨T, by rw [← hy]; convert hvy using 1; ring, by rw [← hy]; exact hb⟩
  have hb0 : b = 0 := by
    rw [eq_map_closedKappa (by omega) (hT _ hG) hK' (coverAction hg) hκ, h', map_zero]
  have hb0' : b' = 0 := by
    refine (hK.eq_smul_map pointedProj_surjective (by omega)
      (pointedKerEquiv (by omega) hg) (pointedProj_comp_coverDown hg) (T' := T) (c := 3) ?_
      (b' := b') ?_).trans (by rw [h, map_zero, smul_zero])
    · rw [← hx]
      convert hvx using 1
      ring
    · rw [← hx]
      exact hb'
  have h0 := hrule n W b b' hrel hb hb'
  rw [hb0, hb0', sub_self, hW, smul_smul, eq_comm, neg_eq_zero] at h0
  have ha : (2 : ℚ) * ∑ i ∈ Finset.range (n + 2), (3 : ℚ) ^ i ≠ 0 :=
    (mul_pos two_pos (Finset.sum_pos (fun i _ => pow_pos three_pos i)
      ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩)).ne'
  have he : cupPow e n = 0 := (IsUnit.mk0 _ ha).smul_eq_zero.1 h0
  have := finiteIndex_coverBase m
  exact cupPow_eq_zero_of_subgroup (coverBase m) hexψ he

end Kappa

end StableMappingClass
