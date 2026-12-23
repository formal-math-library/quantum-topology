/-
Fillings along slopes have signs.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Independence

/-!
# Fillings along slopes have signs

An outward field of a manifold, completed along the core of a linear filling of one end, is an
outward field of the filled manifold, and every closing of the filled manifold has against it
minus the sign of the composed closing against the field.  The product of two signs does not see
the closing, so a filling along a slope has a sign.

## Main definitions

* `SeibergWitten.TorsionSide.TorusFilling.fillField`: the completed field.

## Main results

* `SeibergWitten.TorsionSide.TorusFilling.fieldSign_comp`: the signs against the two fields.
* `SeibergWitten.TorsionSide.TorusFilling.exists_hasSign`: **fillings along slopes have signs**.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Bundle

noncomputable section

namespace SeibergWitten.TorsionSide.TorusFilling

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace G' S]

/-- Fields pushed forward along two maps in turn. -/
private theorem pushFieldZero_comp {g : P → W} {h : S → P} (hg : Injective g) (hh : Injective h)
    (hgd : MDifferentiable J I g) (hhd : MDifferentiable J' J h)
    (V : ∀ p : S, TangentSpace J' p) (w : W) :
    pushFieldZero (I := I) (g ∘ h) V w =
      pushFieldZero g (pushFieldZero (I := J) h V) w := by
  by_cases hw : w ∈ range g
  · obtain ⟨p, rfl⟩ := hw
    rw [pushFieldZero_apply hg]
    by_cases hp : p ∈ range h
    · obtain ⟨s, rfl⟩ := hp
      rw [pushFieldZero_apply hh]
      refine (pushFieldZero_apply (hg.comp hh) V s).trans ?_
      rw [mfderiv_comp s (hgd _) (hhd s)]
      rfl
    · rw [pushFieldZero_of_notMem_range _ hp, map_zero]
      exact pushFieldZero_of_notMem_range _ fun ⟨s, hs⟩ => hp ⟨s, hg hs⟩
  · rw [pushFieldZero_of_notMem_range _ hw]
    exact pushFieldZero_of_notMem_range _ fun ⟨s, hs⟩ => hw ⟨h s, hs⟩

/-- Fields pushed forward add. -/
private theorem pushFieldZero_add {g : P → W} (hg : Injective g)
    (V V' : ∀ p : P, TangentSpace J p) (w : W) :
    pushFieldZero (I := I) g (fun p => V p + V' p) w =
      pushFieldZero g V w + pushFieldZero g V' w := by
  by_cases hw : w ∈ range g
  · obtain ⟨p, rfl⟩ := hw
    simp only [pushFieldZero_apply hg, map_add]
  · simp only [pushFieldZero_of_notMem_range _ hw, add_zero]

end Push

variable {E M : TorusManifold} (f : TorusFilling E M)

/-- The outward field completed along the core of the filling. -/
private def fillFun (Q : E.OutwardField) : M.Field := fun y =>
  pushFieldZero f.incl Q.toFun y +
    pushFieldZero f.solidTorus (coreField (TorusManifold.Closing.capBump Q)) y

/-- The field of a composed closing. -/
private theorem capField_comp_eq (hf : f.IsLinear) (κ : M.Closing) (Q : E.OutwardField)
    (x : κ.space.carrier) :
    (κ.comp f hf).capField Q x = pushFieldZero κ.incl (f.fillFun Q) x +
      ∑ j, pushFieldZero (I := 𝓡 3) (κ.tubes.tube j) (coreField (TorusManifold.Closing.capBump Q)) x := by
  have hκ := κ.isLocalDiffeomorph_incl.mdifferentiable (by simp)
  have hincl : pushFieldZero (I := 𝓡 3) (κ.incl ∘ f.incl) Q.toFun x =
      pushFieldZero κ.incl (pushFieldZero (I := 𝓡 3) f.incl Q.toFun) x :=
    pushFieldZero_comp κ.isOpenEmbedding_incl.injective f.isOpenEmbedding_incl.injective hκ
      (f.isLocalDiffeomorph_incl.mdifferentiable (by simp)) _ x
  have hslot : ⇑((κ.comp f hf).tubes.tube f.slot) = κ.incl ∘ f.solidTorus :=
    funext fun p => κ.comp_tube_slot f hf p
  have hne : ∀ i : {i // i ≠ f.slot},
      ⇑((κ.comp f hf).tubes.tube i.1) = κ.tubes.tube (f.endEquiv i) :=
    fun i => funext fun p => κ.comp_tube_of_ne f hf i.2 p
  have hcore : pushFieldZero (I := 𝓡 3) (κ.incl ∘ f.solidTorus)
      (coreField (TorusManifold.Closing.capBump Q)) x = pushFieldZero κ.incl
        (pushFieldZero (I := 𝓡 3) f.solidTorus (coreField (TorusManifold.Closing.capBump Q))) x :=
    pushFieldZero_comp κ.isOpenEmbedding_incl.injective f.isOpenEmbedding_solidTorus.injective hκ
      (f.isLocalDiffeomorph_solidTorus.mdifferentiable (by simp)) _ x
  have key : ∀ T : Fin E.numEnds → Circle × ℂ → κ.space.carrier,
      T f.slot = κ.incl ∘ f.solidTorus →
      (∀ i : {i // i ≠ f.slot}, T i.1 = κ.tubes.tube (f.endEquiv i)) →
      pushFieldZero (I := 𝓡 3) (κ.incl ∘ f.incl) Q.toFun x +
        ∑ i, pushFieldZero (I := 𝓡 3) (T i) (coreField (TorusManifold.Closing.capBump Q)) x =
      pushFieldZero κ.incl (f.fillFun Q) x +
        ∑ j, pushFieldZero (I := 𝓡 3) (κ.tubes.tube j)
          (coreField (TorusManifold.Closing.capBump Q)) x := fun T hT hT' => by
    rw [hincl, Fintype.sum_eq_add_sum_subtype_ne _ f.slot, hT, hcore]
    simp only [hT']
    rw [Equiv.sum_comp f.endEquiv fun j =>
        pushFieldZero (I := 𝓡 3) (κ.tubes.tube j) (coreField (TorusManifold.Closing.capBump Q)) x,
      ← add_assoc]
    exact congrArg (· + _)
      (pushFieldZero_add κ.isOpenEmbedding_incl.injective _ _ x).symm
  exact key (fun i => (κ.comp f hf).tubes.tube i) hslot hne

private theorem contMDiff_fillFun (hf : f.IsLinear) (Q : E.OutwardField) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun y => (⟨y, f.fillFun Q y⟩ : TangentBundle (𝓡 3) M.carrier) := by
  obtain ⟨κ⟩ := M.nonempty_closing
  have hsum : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ∑ j, pushFieldZero (I := 𝓡 3) (κ.tubes.tube j)
      (coreField (TorusManifold.Closing.capBump Q)) x⟩ : TangentBundle (𝓡 3) κ.space.carrier) :=
    ContMDiff.sum_section fun i _ =>
      contMDiff_pushFieldZero (κ.tubes.isLocalDiffeomorph_tube i)
        (κ.tubes.isOpenEmbedding_tube i).injective
        (contMDiff_coreField (TorusManifold.Closing.capBump Q).contDiff)
        (K := (univ : Set Circle) ×ˢ
          Metric.closedBall (0 : ℂ) (TorusManifold.Closing.capBump Q).rOut)
        (isCompact_univ.prod (isCompact_closedBall _ _)) fun p hp => by
          have hp' : (TorusManifold.Closing.capBump Q).rOut ≤ dist p.2 0 :=
            le_of_not_ge fun h => hp ⟨trivial, h⟩
          simp [coreField, (TorusManifold.Closing.capBump Q).zero_of_le_dist hp']
          rfl
  have hpush : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x =>
      (⟨x, pushFieldZero κ.incl (f.fillFun Q) x⟩ : TangentBundle (𝓡 3) κ.space.carrier) :=
    (((κ.comp f hf).contMDiff_capField Q).sub_section hsum).congr fun x => congrArg _
      (eq_sub_of_add_eq (f.capField_comp_eq hf κ Q x).symm)
  have hinv : ∀ y, (mfderiv (𝓡 3) (𝓡 3) κ.incl y).IsInvertible := fun y =>
    ⟨(κ.isLocalDiffeomorph_incl y).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  refine (hpush.mpullback_vectorField (m := ∞) κ.isLocalDiffeomorph_incl.contMDiff hinv
    (by simp)).congr fun y => congrArg _ ?_
  rw [VectorField.mpullback_apply, pushFieldZero_apply κ.isOpenEmbedding_incl.injective]
  exact ((hinv y).inverse_apply_eq.2 rfl).symm

/-- On the ends of the filled manifold the completed field is the field along them. -/
private theorem fillFun_torusEnd (Q : E.OutwardField) (j : Fin M.numEnds) (p : Torus × ℝ)
    (hp : Q.bound ≤ p.2) :
    f.fillFun Q (M.torusEnd j p) =
      mfderiv endModel (𝓡 3) (M.torusEnd j) p (endDirection p) := by
  obtain ⟨i, rfl⟩ := f.endEquiv.surjective j
  have hfun : ⇑(M.torusEnd (f.endEquiv i)) = f.incl ∘ E.torusEnd i.1 :=
    funext fun p => (f.incl_torusEnd i p).symm
  have hcore : pushFieldZero (I := 𝓡 3) f.solidTorus
      (coreField (TorusManifold.Closing.capBump Q)) (M.torusEnd (f.endEquiv i) p) = 0 :=
    pushFieldZero_of_notMem_range _
      (disjoint_right.1 (f.disjoint_solidTorus_torusEnd _) (mem_range_self p))
  rw [fillFun, hcore, add_zero, ← f.incl_torusEnd,
    pushFieldZero_apply f.isOpenEmbedding_incl.injective, Q.apply_torusEnd i.1 p hp, hfun,
    mfderiv_comp p ((f.isLocalDiffeomorph_incl _).mdifferentiableAt (by simp))
      ((E.isLocalDiffeomorph_torusEnd i.1 p).mdifferentiableAt (by simp))]
  rfl

private theorem fillFun_ne_zero (hf : f.IsLinear) (Q : E.OutwardField) (y : M.carrier) :
    f.fillFun Q y ≠ 0 := by
  by_cases hy : ∃ j p, Q.bound ≤ p.2 ∧ M.torusEnd j p = y
  · obtain ⟨j, p, hp, rfl⟩ := hy
    rw [f.fillFun_torusEnd Q j p hp]
    intro h
    have h' := ((M.isLocalDiffeomorph_torusEnd j p).mfderivToContinuousLinearEquiv
      (by simp : (∞ : ℕ∞ω) ≠ 0)).injective (h.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.snd h' : (1 : ℝ) = 0)
  obtain ⟨κ⟩ := M.nonempty_closing
  intro h
  refine (κ.comp f hf).capField_ne_zero Q (κ.incl y) ((f.capField_comp_eq hf κ Q _).trans ?_)
  have h0 : pushFieldZero (I := 𝓡 3) κ.incl (f.fillFun Q) (κ.incl y) = 0 := by
    rw [pushFieldZero_apply κ.isOpenEmbedding_incl.injective, h, map_zero]
  refine ((congrArg (· + _) h0).trans (zero_add _)).trans ?_
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : κ.incl y ∈ range (κ.tubes.tube i)
  · obtain ⟨q, hq⟩ := hi
    rw [← hq, pushFieldZero_apply (κ.tubes.isOpenEmbedding_tube i).injective]
    have hfar : (TorusManifold.Closing.capBump Q).rOut ≤ dist q.2 0 := by
      refine le_of_not_gt fun hlt => hy ?_
      rw [dist_zero_right] at hlt
      obtain ⟨p, hp, hpy⟩ := (κ.incl_mem_image_tube_iff i
        (· < (TorusManifold.Closing.capBump Q).rOut) y).1 ⟨q, hlt, hq⟩
      refine ⟨i, p, ?_, hpy⟩
      have h2 : Real.exp (-p.2) < Real.exp (-Q.bound) :=
        lt_trans hp (half_lt_self (Real.exp_pos _))
      rw [Real.exp_lt_exp] at h2
      linarith
    simp [coreField, (TorusManifold.Closing.capBump Q).zero_of_le_dist hfar]
    exact map_zero _
  · exact pushFieldZero_of_notMem_range _ hi

/-- **An outward field completed along the core of a linear filling.** -/
def fillField (hf : f.IsLinear) (Q : E.OutwardField) : M.OutwardField where
  toFun := f.fillFun Q
  contMDiff := f.contMDiff_fillFun hf Q
  ne_zero := f.fillFun_ne_zero hf Q
  bound := Q.bound
  apply_torusEnd := f.fillFun_torusEnd Q

include f in
/-- A filling fills one end. -/
theorem numEnds_eq_add_one : E.numEnds = M.numEnds + 1 := by
  have h := Fintype.card_congr f.endEquiv
  have := f.slot.pos
  simp only [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin] at h
  omega

/-- **The signs against a field and against its completion** differ by one sign for the core. -/
theorem fieldSign_comp (hf : f.IsLinear) (κ : M.Closing) (Q : E.OutwardField) :
    (κ.comp f hf).fieldSign Q = -κ.fieldSign (f.fillField hf Q) := by
  have h : (κ.comp f hf).capField Q = κ.capField (f.fillField hf Q) :=
    funext fun x => f.capField_comp_eq hf κ Q x
  rw [TorusManifold.Closing.fieldSign, TorusManifold.Closing.fieldSign, h, f.numEnds_eq_add_one,
    pow_succ, mul_neg_one, neg_mul]
  rfl

variable
  (hexc : ∀ {Y Y' : TorusManifold}, Y.numEnds = 0 → Y'.numEnds = 0 →
    ∀ (G : Y.carrier → Y'.carrier) (U K : Set Y.carrier), IsOpen U → InjOn G U →
    (∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x) →
    (∀ x ∈ U, Y.orientation.PreservesAt Y'.orientation G x) → IsCompact K → K ⊆ U →
    ∀ (X₁ X₂ : Y.Field) (X₁' X₂' : Y'.Field),
    (∀ X ∈ [X₁, X₂], ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier)) ∧ ∀ x, X x ≠ 0) →
    (∀ X ∈ [X₁', X₂'], ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y'.carrier)) ∧ ∀ x, X x ≠ 0) →
    (∀ x ∉ K, X₁ x = X₂ x) → (∀ y ∉ G '' K, X₁' y = X₂' y) →
    (∀ x ∈ U, mfderiv (𝓡 3) (𝓡 3) G x (X₁ x) = X₁' (G x) ∧
      mfderiv (𝓡 3) (𝓡 3) G x (X₂ x) = X₂' (G x)) →
    Y.closedParity X₁ * Y.closedParity X₂ = Y'.closedParity X₁' * Y'.closedParity X₂')
include hexc

/-- **A filling along a slope has a sign**, when both manifolds have outward fields. -/
theorem exists_hasSign (hf : f.IsSlopeStandard) (hE : ∃ Q : E.OutwardField, Q.bound ≤ -1)
    (hM : ∃ Q : M.OutwardField, Q.bound ≤ -1) : ∃ σ, f.HasSign σ := by
  obtain ⟨κ₀⟩ := M.nonempty_closing
  refine ⟨-(κ₀.fieldSign (f.fillField hf.isLinear hE.choose) * κ₀.fieldSign hM.choose), hf,
    fun κ => ?_⟩
  rw [TorusManifold.Closing.sign_eq_fieldSign _ hE, TorusManifold.Closing.sign_eq_fieldSign _ hM,
    f.fieldSign_comp, κ₀.fieldSign_mul_fieldSign_eq hexc κ, neg_mul, mul_assoc,
    Int.units_mul_self, mul_one]

end SeibergWitten.TorsionSide.TorusFilling

end
