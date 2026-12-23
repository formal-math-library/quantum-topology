import Canon.Lemmas.ClassicalLanglands.Connection.PullbackDerivative
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Canon.Lemmas.MainEquivalence.OpenCell.LineOrders
import Canon.Lemmas.MainEquivalence.Zeros.CurveDivisors

/-!
# Degrees of line bundles that agree off finitely many points

Let two line bundles on a smooth projective curve over an algebraically closed field have one
restriction to an open part. Near each point a generator of one is one of the other times a power
of a local equation, and the difference of the degrees is the sum of the exponents.

## Main results

* `MainEquivalence.exists_localOrder`
* `MainEquivalence.exists_orderDifferences`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands ClassicalLanglands.CurveBridge
  TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules

namespace MainEquivalence

variable {Y U : Scheme.{u}} {j : U ⟶ Y} [IsOpenImmersion j] {L M : Y.Modules} {N : U.Modules}
  {φ : L ⟶ (Scheme.Modules.pushforward j).obj N} {ψ : M ⟶ (Scheme.Modules.pushforward j).obj N}

/-- Sections of the common restriction agree if they do so near the points of the open part. -/
theorem pushApp_eq_of_inf {W : Y.Opens} {l : Γ(L, W)} {s : Γ(M, W)}
    (h : pushApp j φ (W ⊓ j.opensRange) (L.res inf_le_left l) =
      pushApp j ψ (W ⊓ j.opensRange) (M.res inf_le_left s)) :
    pushApp j φ W l = pushApp j ψ W s := by
  rw [← res_app_pushforward j φ inf_le_left, ← res_app_pushforward j ψ inf_le_left] at h
  have hW : j ⁻¹ᵁ W ≤ j ⁻¹ᵁ (W ⊓ j.opensRange) := fun u hu => ⟨hu, u, rfl⟩
  have := congrArg (N.res hW) h
  rwa [res_res, res_res, res_self, res_self] at this

/-- On the open part generators of the two bundles differ by units. -/
theorem exists_smul_eq_of_le_opensRange {V : Y.Opens} (hV : V ≤ j.opensRange) {l : Γ(L, V)}
    {s : Γ(M, V)} (hl : IsGenerator N (pushApp j φ V l)) (hs : IsGenerator N (pushApp j ψ V s)) :
    ∃ a : Γ(Y, V), IsUnit a ∧ pushApp j φ V l = pushApp j ψ V (a • s) := by
  have : IsIso (j.app V) := j.isIso_app V hV
  have hj := ConcreteCategory.bijective_of_isIso (j.app V)
  obtain ⟨r, hr⟩ := (hs _ le_rfl).2 (pushApp j φ V l)
  obtain ⟨r', hr'⟩ := (hl _ le_rfl).2 (pushApp j ψ V s)
  obtain ⟨a, rfl⟩ := hj.2 r
  obtain ⟨a', rfl⟩ := hj.2 r'
  dsimp only at hr hr'
  rw [res_self] at hr hr'
  refine ⟨a, IsUnit.of_mul_eq_one a' (hj.1 ((hl _ le_rfl).1 ?_)), ?_⟩
  · dsimp only
    rw [res_self, map_mul, map_one, one_smul, mul_smul, hr', hr]
  · rw [app_smul_pushforward, hr]

variable {K : Type u} [Field K] [IsAlgClosed K] (f : Y ⟶ Spec (.of K)) [IsSmoothProjectiveCurve f]
  [IsIntegral Y] [Nonempty U]
  (hφ : ∀ {W : Y.Opens} {l : Γ(L, W)}, IsGenerator L l → IsGenerator N (pushApp j φ W l))
  (hψ : ∀ {W : Y.Opens} {s : Γ(M, W)}, IsGenerator M s → IsGenerator N (pushApp j ψ W s))

omit [IsIntegral Y] in
/-- Nonempty open sets of an integral scheme meet each open part. -/
theorem nonempty_inf_opensRange [IsIntegral Y] (V : Y.Opens) [Nonempty V] :
    Nonempty ↥(V ⊓ j.opensRange) := by
  obtain ⟨⟨v, hv⟩⟩ := ‹Nonempty V›
  obtain ⟨u⟩ := ‹Nonempty U›
  exact ⟨⟨genericPoint Y, ((genericPoint_spec Y).mem_open_set_iff V.2).2 ⟨v, trivial, hv⟩,
    ((genericPoint_spec Y).mem_open_set_iff j.opensRange.2).2 ⟨j u, trivial, ⟨u, rfl⟩⟩⟩⟩

include f hφ hψ in
/-- **Near a closed point generators of the two bundles differ by a power of a local equation.** -/
theorem exists_localOrder (hL : L.IsInvertible) (hM : M.IsInvertible) {x : Y}
    (hx : IsClosed {x}) : ∃ (W : Y.Opens) (hxW : x ∈ W) (l : Γ(L, W)) (s : Γ(M, W)) (ϖ : Γ(Y, W))
      (n c : ℕ), IsGenerator L l ∧ IsGenerator M s ∧
        Ideal.span {Y.presheaf.germ W x hxW ϖ} = IsLocalRing.maximalIdeal (Y.presheaf.stalk x) ∧
        pushApp j φ W (ϖ ^ n • l) = pushApp j ψ W (ϖ ^ c • s) := by
  obtain ⟨V₁, h₁, l, hl⟩ := hL.exists_isGenerator x
  obtain ⟨V₂, h₂, s, hs⟩ := hM.exists_isGenerator x
  have hx₀ : x ∈ V₁ ⊓ V₂ := ⟨h₁, h₂⟩
  have : Nonempty (V₁ ⊓ V₂ : Y.Opens) := ⟨⟨x, hx₀⟩⟩
  let V : Y.Opens := V₁ ⊓ V₂ ⊓ j.opensRange
  have : Nonempty V := nonempty_inf_opensRange (j := j) (V₁ ⊓ V₂)
  have hle₁ : V ≤ V₁ := inf_le_left.trans inf_le_left
  have hle₂ : V ≤ V₂ := inf_le_left.trans inf_le_right
  obtain ⟨a, ha, h⟩ := exists_smul_eq_of_le_opensRange (j := j) (V := V) inf_le_right
    (hφ (hl.res hle₁)) (hψ (hs.res hle₂))
  have := isDiscreteValuationRing_stalk f hx
  obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible (Y.presheaf.stalk x)
  obtain ⟨n, c, w₀, h₀⟩ : ∃ (n c : ℕ) (w₀ : (Y.presheaf.stalk x)ˣ),
      algebraMap (Y.presheaf.stalk x) Y.functionField (ϖ₀ ^ n) * Y.germToFunctionField V a =
        algebraMap (Y.presheaf.stalk x) Y.functionField (ϖ₀ ^ c * w₀) := by
    obtain ⟨p, q, hq, hpq⟩ := IsFractionRing.div_surjective (A := Y.presheaf.stalk x)
      (Y.germToFunctionField V a)
    have hq₀ := nonZeroDivisors.ne_zero hq
    have hq₁ : algebraMap (Y.presheaf.stalk x) Y.functionField q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hq₀
    have hp₀ : p ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_div] at hpq
      exact (ha.map (Y.germToFunctionField V).hom).ne_zero hpq.symm
    obtain ⟨c, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp₀ hϖ₀
    obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hq₀ hϖ₀
    refine ⟨n, c, u * v⁻¹, ?_⟩
    rw [← hpq, mul_div_assoc', div_eq_iff hq₁, ← map_mul, ← map_mul, hu, hv, Units.val_mul]
    congr 1
    linear_combination (-(ϖ₀ ^ c * ϖ₀ ^ n * (u : Y.presheaf.stalk x))) * v.inv_mul
  obtain ⟨W₁, hx₁, ϖ₁, rfl⟩ := Y.presheaf.exists_germ_eq ϖ₀
  obtain ⟨W₂, hx₂, w₁, hw₁⟩ := Y.presheaf.exists_germ_eq (w₀ : Y.presheaf.stalk x)
  let W₃ : Y.Opens := V₁ ⊓ V₂ ⊓ W₁ ⊓ Y.basicOpen w₁
  have hx₃ : x ∈ W₃ := ⟨⟨hx₀, hx₁⟩, (Y.mem_basicOpen w₁ x hx₂).2 (hw₁ ▸ w₀.isUnit)⟩
  have k₁ : W₃ ≤ V₁ := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have k₂ : W₃ ≤ V₂ := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have k₃ : W₃ ≤ W₁ := inf_le_left.trans inf_le_right
  have k₄ : W₃ ≤ Y.basicOpen w₁ := inf_le_right
  let ϖ : Γ(Y, W₃) := Y.presheaf.map (homOfLE k₃).op ϖ₁
  let w : Γ(Y, W₃) := Y.presheaf.map (homOfLE (k₄.trans (Y.basicOpen_le w₁))).op w₁
  have hw : IsUnit w := by
    have h := (Y.toRingedSpace.isUnit_res_basicOpen w₁).map (Y.presheaf.map (homOfLE k₄).op).hom
    refine (congrArg IsUnit ?_).mp h
    exact (ConcreteCategory.comp_apply _ _ _).symm.trans
      (ConcreteCategory.congr_hom (Y.presheaf.map_comp _ _).symm w₁)
  have hϖ : Y.presheaf.germ W₃ x hx₃ ϖ = Y.presheaf.germ W₁ x hx₁ ϖ₁ :=
    Y.presheaf.germ_res_apply (homOfLE k₃) x hx₃ ϖ₁
  have hw' : Y.presheaf.germ W₃ x hx₃ w = w₀ :=
    (Y.presheaf.germ_res_apply (homOfLE (k₄.trans (Y.basicOpen_le w₁))) x hx₃ w₁).trans hw₁
  refine ⟨W₃, hx₃, L.res k₁ l, w • M.res k₂ s, ϖ, n, c, hl.res k₁, (hs.res k₂).smul hw, ?_,
    pushApp_eq_of_inf ?_⟩
  · rw [hϖ, hϖ₀.maximalIdeal_eq]
  · have : Nonempty W₃ := ⟨⟨x, hx₃⟩⟩
    have : Nonempty (W₃ ⊓ j.opensRange : Y.Opens) := nonempty_inf_opensRange (j := j) W₃
    have k₅ : W₃ ⊓ j.opensRange ≤ V := inf_le_inf_right _ (le_inf k₁ k₂)
    have key : Y.presheaf.map (homOfLE (inf_le_left : W₃ ⊓ j.opensRange ≤ W₃)).op (ϖ ^ n) *
          Y.presheaf.map (homOfLE k₅).op a =
        Y.presheaf.map (homOfLE inf_le_left).op (ϖ ^ c * w) := by
      refine Scheme.germToFunctionField_injective Y (W₃ ⊓ j.opensRange) ?_
      rw [map_mul, germToFunctionField_map, germToFunctionField_map, germToFunctionField_map,
        ← Scheme.algebraMap_germ_eq_germToFunctionField Y hx₃,
        ← Scheme.algebraMap_germ_eq_germToFunctionField Y hx₃]
      simp only [map_mul, map_pow, hϖ, hw'] at h₀ ⊢
      exact h₀
    have h' := congrArg (N.res (j.preimage_mono k₅)) h
    rw [res_app_pushforward j φ k₅, res_app_pushforward j ψ k₅, res_smul, res_res, res_res] at h'
    rw [res_smul, res_smul, res_res, app_smul_pushforward, h', ← app_smul_pushforward, smul_smul,
      key, res_smul, res_res, smul_smul, map_mul]

include hψ in
/-- The orders of a common rational section differ by those of the functions that relate local
generators. -/
theorem orderAt_add_eq_of_smul_eq [IsLocallyNoetherian Y] {V W : Y.Opens} [Nonempty V] [Nonempty W]
    {l₀ : Γ(L, V)} {s₀ : Γ(M, V)} (hl₀ : IsGenerator L l₀) (hs₀ : IsGenerator M s₀)
    (h₀ : pushApp j φ V l₀ = pushApp j ψ V s₀) {x : Y} (hx : x ∈ W) {l : Γ(L, W)} {s : Γ(M, W)}
    (hl : IsGenerator L l) (hs : IsGenerator M s) {p q : Γ(Y, W)} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : pushApp j φ W (p • l) = pushApp j ψ W (q • s)) :
    M.orderAt s₀ x + Scheme.ord (Y.germToFunctionField W p) x =
      L.orderAt l₀ x + Scheme.ord (Y.germToFunctionField W q) x := by
  have hη : ∀ (V : Y.Opens) [Nonempty V], genericPoint Y ∈ V := fun V ⟨⟨v, hv⟩⟩ =>
    ((genericPoint_spec Y).mem_open_set_iff V.2).2 ⟨v, trivial, hv⟩
  have : Nonempty (V ⊓ W : Y.Opens) := ⟨⟨_, hη V, hη W⟩⟩
  let T : Y.Opens := V ⊓ W ⊓ j.opensRange
  have : Nonempty T := nonempty_inf_opensRange (j := j) (V ⊓ W)
  have hV : T ≤ V := inf_le_left.trans inf_le_left
  have hW : T ≤ W := inf_le_left.trans inf_le_right
  obtain ⟨a, ha⟩ := (hl T hW).2 (L.res hV l₀)
  obtain ⟨b, hb⟩ := (hs T hW).2 (M.res hV s₀)
  dsimp only at ha hb
  have hne {F : Y.Modules} {e : Γ(F, V)} (he : IsGenerator F e) : F.res hV e ≠ 0 := fun h =>
    one_ne_zero (α := Γ(Y, T)) ((he T hV).1 (by simp only [h, smul_zero]))
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact hne hl₀ (ha.symm.trans (zero_smul _ _))
  have hb₀ : b ≠ 0 := by
    rintro rfl
    exact hne hs₀ (hb.symm.trans (zero_smul _ _))
  have key : Y.presheaf.map (homOfLE hW).op p * b = a * Y.presheaf.map (homOfLE hW).op q := by
    have : IsIso (j.app T) := j.isIso_app T inf_le_right
    refine (ConcreteCategory.bijective_of_isIso (j.app T)).1 ((hψ (hs.res hW) _ le_rfl).1 ?_)
    have h₁ := congrArg (N.res (j.preimage_mono hV)) h₀
    have h₂ := congrArg (N.res (j.preimage_mono hW)) h
    rw [res_app_pushforward j φ hV, res_app_pushforward j ψ hV, ← ha, ← hb] at h₁
    rw [res_app_pushforward j φ hW, res_app_pushforward j ψ hW, res_smul, res_smul] at h₂
    dsimp only
    rw [res_self, ← app_smul_pushforward, ← app_smul_pushforward, mul_smul, mul_smul,
      app_smul_pushforward, ← h₁, ← app_smul_pushforward, app_smul_pushforward j ψ a, ← h₂,
      ← app_smul_pushforward, smul_comm]
  have key' := congrArg (Y.germToFunctionField T) key
  rw [map_mul, map_mul, germToFunctionField_map, germToFunctionField_map] at key'
  have hg : ∀ {V : Y.Opens} [Nonempty V] {r : Γ(Y, V)}, r ≠ 0 → Y.germToFunctionField V r ≠ 0 :=
    fun hr => (map_ne_zero_iff _ (Scheme.germToFunctionField_injective Y _)).2 hr
  rw [orderAt_eq L ⟨W, l, hx, hl, T, hV, hW, inferInstance, a, ha₀, ha.symm, rfl⟩,
    orderAt_eq M ⟨W, s, hx, hs, T, hV, hW, inferInstance, b, hb₀, hb.symm, rfl⟩, add_comm,
    ← Scheme.ord_mul (hg hp) (hg hb₀), key', Scheme.ord_mul (hg ha₀) (hg hq)]

omit [IsIntegral Y] in
include f hφ hψ in
/-- **The difference of the degrees** is the sum of the exponents of the local equations by which
generators of the two bundles differ. -/
theorem exists_orderDifferences {d d' : ℤ} (dL : L.HasLineDegree f d) (dM : M.HasLineDegree f d') :
    ∃ m : Y → ℤ, m.support.Finite ∧ (∀ x ∈ j.opensRange, m x = 0) ∧ d' = d + ∑ᶠ x, m x ∧
      ∀ x, IsClosed {x} → ∃ (W : Y.Opens) (hxW : x ∈ W) (l : Γ(L, W)) (s : Γ(M, W)) (ϖ : Γ(Y, W))
        (n c : ℕ), IsGenerator L l ∧ IsGenerator M s ∧ (c : ℤ) = m x + n ∧
          Ideal.span {Y.presheaf.germ W x hxW ϖ} = IsLocalRing.maximalIdeal (Y.presheaf.stalk x) ∧
          pushApp j φ W (ϖ ^ n • l) = pushApp j ψ W (ϖ ^ c • s) := by
  obtain ⟨_, _, hL, hd⟩ := dL
  obtain ⟨_, _, hM, hd'⟩ := dM
  have common {x : Y} (hx : x ∈ j.opensRange) : ∃ (V : Y.Opens) (_ : x ∈ V) (l : Γ(L, V))
      (s : Γ(M, V)), IsGenerator L l ∧ IsGenerator M s ∧ pushApp j φ V l = pushApp j ψ V s := by
    obtain ⟨V₁, h₁, l, hl⟩ := hL.exists_isGenerator x
    obtain ⟨V₂, h₂, s, hs⟩ := hM.exists_isGenerator x
    have k₁ : V₁ ⊓ V₂ ⊓ j.opensRange ≤ V₁ := inf_le_left.trans inf_le_left
    have k₂ : V₁ ⊓ V₂ ⊓ j.opensRange ≤ V₂ := inf_le_left.trans inf_le_right
    obtain ⟨a, ha, h⟩ := exists_smul_eq_of_le_opensRange (j := j) inf_le_right
      (hφ (hl.res k₁)) (hψ (hs.res k₂))
    exact ⟨V₁ ⊓ V₂ ⊓ j.opensRange, ⟨⟨h₁, h₂⟩, hx⟩, _, _, hl.res k₁, (hs.res k₂).smul ha, h⟩
  have hη : genericPoint Y ∈ j.opensRange := by
    obtain ⟨u⟩ := ‹Nonempty U›
    exact ((genericPoint_spec Y).mem_open_set_iff j.opensRange.2).2 ⟨j u, trivial, ⟨u, rfl⟩⟩
  obtain ⟨V, hV, l₀, s₀, hl₀, hs₀, h₀⟩ := common hη
  have : Nonempty V := ⟨⟨_, hV⟩⟩
  let m (x : Y) : ℤ := M.orderAt s₀ x - L.orderAt l₀ x
  have hm : ∀ x ∈ j.opensRange, m x = 0 := fun x hx => by
    obtain ⟨W, hW, l, s, hl, hs, h⟩ := common hx
    have : Nonempty W := ⟨⟨_, hW⟩⟩
    have := orderAt_add_eq_of_smul_eq hψ hl₀ hs₀ h₀ hW hl hs one_ne_zero one_ne_zero
      (by rwa [one_smul, one_smul])
    exact sub_eq_zero.2 (add_right_cancel this)
  have hne {F : Y.Modules} {e : Γ(F, V)} (he : IsGenerator F e) : e ≠ 0 := fun h =>
    one_ne_zero (α := Γ(Y, V)) ((he V le_rfl).1 (by simp only [h, map_zero, smul_zero]))
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨hfin, hsum⟩ := sectionDegree_eq_add f hL hM (hne hl₀) (hne hs₀) (m := m)
    fun x => (add_sub_cancel _ _).symm
  rw [hd _ _ (hne hl₀), hd' _ _ (hne hs₀)] at hsum
  refine ⟨m, hfin, hm, hsum.trans (congrArg (d + ·) (finsum_congr fun x => ?_)), fun x hx => ?_⟩
  · rcases eq_genericPoint_or_isClosed f x with rfl | h
    · rw [hm _ hη, zero_mul]
    · rw [residueDegree_eq_one f ⟨x, h⟩, Nat.cast_one, mul_one]
  · obtain ⟨W, hxW, l, s, ϖ, n, c, hl, hs, hϖ, h⟩ :=
      exists_localOrder f hφ hψ hL hM hx
    have : Nonempty W := ⟨⟨_, hxW⟩⟩
    have := isDiscreteValuationRing_stalk f hx
    have hord (n : ℕ) : ϖ ^ n ≠ 0 ∧ Scheme.ord (Y.germToFunctionField W (ϖ ^ n)) x = n := by
      have h₀ : Y.presheaf.germ W x hxW ϖ ≠ 0 := by
        rintro h
        rw [h, Ideal.span_singleton_zero] at hϖ
        exact IsDiscreteValuationRing.not_a_field _ hϖ.symm
      have h₁ : ϖ ^ n ≠ 0 := pow_ne_zero n fun h => h₀ (by rw [h, map_zero])
      obtain ⟨i, h₂, h₃⟩ := exists_span_germ_eq_pow f h₁ hxW
      refine ⟨h₁, h₃.trans (congrArg _ ?_)⟩
      rw [map_pow, ← Ideal.span_singleton_pow, hϖ] at h₂
      exact (Ideal.pow_right_strictAnti _ (IsDiscreteValuationRing.not_a_field _)
        (IsLocalRing.maximalIdeal.isMaximal _).ne_top).injective h₂.symm
    refine ⟨W, hxW, l, s, ϖ, n, c, hl, hs, ?_, hϖ, h⟩
    have key := orderAt_add_eq_of_smul_eq hψ hl₀ hs₀ h₀ hxW hl hs (hord n).1 (hord c).1 h
    rw [(hord n).2, (hord c).2] at key
    change (c : ℤ) = M.orderAt s₀ x - L.orderAt l₀ x + n
    omega

end MainEquivalence
