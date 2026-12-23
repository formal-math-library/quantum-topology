import Canon.Geometry.Manifold.Bordism.Local.Cut
import Canon.Lemmas.Manifold.ClosedCriticalValues

/-!
# Height functions with open sets of fiberwise-regular values

A cut of an object `p : M → U` of `FEmb_d` is defined by a height function whose fiberwise-regular
values form a neighbourhood of `{0} × U`. It always has a height function for which they form an
open set (`StructuredManifoldSite.FEmb.IsHeightFunctionFor.exists_isOpen`), and likewise the maps
to `ℝ^s` of a cut grid can be chosen with open sets of fiberwise-regular values, jointly with
their coordinates (`StructuredManifoldSite.FEmb.IsJointHeightFunction.exists_isOpen`): divide by
the weight of `ClosedCriticalValues.exists_pos_isClosed_criticalValues`.
-/

open CategoryTheory Set Function Topology
open scoped Manifold ContDiff
open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity

noncomputable section

namespace StructuredManifoldSite

variable {S : StructuredManifoldSite} {d : ℕ}

namespace FEmb

variable {X : S.FEmb d}

/-- The reduced projection of an object of `FEmb_d` is a submersion of manifolds: its derivative is
onto at every point. -/
theorem surjective_mfderiv_redProj (X : S.FEmb d) (x : X.redTotal) :
    Surjective (mfderiv (𝓡 X.redTotal.dim) (𝓡 X.redBase.dim) X.redProj x) := by
  obtain ⟨V', D, U₀, a, b, e, c, ha, hb, hfac, hc⟩ :=
    submersion_data d (isSubmersion_reduction_map X.obj.property.1) x
  let j := (Limits.prodIsProd D U₀).conePointUniqueUpToIso (prodFanIsLimit D U₀)
  let Δ := prodDiffeo D U₀
  have hj := (Limits.prodIsProd D U₀).conePointUniqueUpToIso_hom_comp (prodFanIsLimit D U₀)
    ⟨Limits.WalkingPair.right⟩
  simp only [Limits.BinaryFan.π_app_right, Limits.BinaryFan.mk_snd] at hj
  let E : V' ≅ prodObj D U₀ := e ≪≫ j
  -- the section `u ↦ a (E⁻¹ (t₀, u))` of the submersion in its chart
  let t₀ := (Δ (E.hom c)).1
  let ψ₀ : U₀ ⟶ prodObj D U₀ := (⟨fun u => Δ.symm (t₀, u),
    Δ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)⟩ :
      C^∞⟮𝓡 U₀.dim, U₀; 𝓡 (prodObj D U₀).dim, prodObj D U₀⟯)
  have hsec : (ψ₀ ≫ E.inv ≫ a) ≫ X.redProj = b := by
    refine ContMDiffMap.ext fun u => ?_
    have h1 := congrArg (fun f => f (E.inv (ψ₀ u))) hfac
    have h2 := congrArg (fun f => f (e.hom (E.inv (ψ₀ u)))) hj
    have h3 : E.hom (E.inv (ψ₀ u)) = ψ₀ u := congrArg (fun f => f (ψ₀ u)) E.inv_hom_id
    change (Δ (E.hom (E.inv (ψ₀ u)))).2 =
      (Limits.prod.snd : D ⨯ U₀ ⟶ U₀) (e.hom (E.inv (ψ₀ u))) at h2
    change X.redProj (a (E.inv (ψ₀ u))) =
      b ((Limits.prod.snd : D ⨯ U₀ ⟶ U₀) (e.hom (E.inv (ψ₀ u)))) at h1
    change X.redProj (a (E.inv (ψ₀ u))) = b u
    rw [h1, ← h2, h3]
    exact congrArg (fun q : D × U₀ => b q.2) (Δ.apply_symm_apply (t₀, u))
  have hpt : (ψ₀ ≫ E.inv ≫ a) ((Δ (E.hom c)).2) = x := by
    change a (E.inv (Δ.symm ((Δ (E.hom c)).1, (Δ (E.hom c)).2))) = x
    rw [Prod.mk.eta, Δ.symm_apply_apply]
    exact (congrArg a (congrArg (fun f => f c) E.hom_inv_id)).trans hc
  intro y
  obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 U₀.dim) (𝓡 X.redBase.dim) b (Δ (E.hom c)).2 v = y :=
    ((hb.2 _).mfderivToContinuousLinearEquiv smoothness_ne_zero).surjective y
  refine ⟨mfderiv (𝓡 U₀.dim) (𝓡 X.redTotal.dim) (ψ₀ ≫ E.inv ≫ a) (Δ (E.hom c)).2 v, ?_⟩
  rw [← mfderiv_hom_comp_apply (ψ₀ ≫ E.inv ≫ a) X.redProj _ hpt v, hsec]
  exact hv

/-- At a point, vertical surjectivity of the derivative of `h` is surjectivity of the derivative
of `(p, h)`, since that of `p` is onto. -/
theorem forall_exists_vertical_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : X.redTotal → E) (x : X.redTotal) :
    (∀ w : E, ∃ v : TangentSpace (𝓡 X.redTotal.dim) x,
        mfderiv (𝓡 X.redTotal.dim) (𝓡 X.redBase.dim) X.redProj x v = 0 ∧
          mfderiv (𝓡 X.redTotal.dim) 𝓘(ℝ, E) h x v = w) ↔
      Surjective fun v => (ClosedCriticalValues.DP X.redTotal.dim X.redBase.dim X.redProj x v,
        ClosedCriticalValues.D X.redTotal.dim h x v) := by
  constructor
  · intro hx b
    obtain ⟨v₀, hv₀⟩ := surjective_mfderiv_redProj X x b.1
    obtain ⟨v, hv, hv'⟩ := hx (b.2 - ClosedCriticalValues.D X.redTotal.dim h x v₀)
    refine ⟨v₀ + v, Prod.ext ?_ ?_⟩
    · change ClosedCriticalValues.DP _ _ X.redProj x (v₀ + v) = b.1
      exact ((mfderiv (𝓡 X.redTotal.dim) (𝓡 X.redBase.dim) X.redProj x).map_add v₀ v).trans
        ((congrArg₂ (· + ·) hv₀ hv).trans (add_zero _))
    · change ClosedCriticalValues.D _ h x (v₀ + v) = b.2
      exact ((mfderiv (𝓡 X.redTotal.dim) 𝓘(ℝ, E) h x).map_add v₀ v).trans
        ((congrArg₂ (· + ·) rfl hv').trans (add_sub_cancel _ _))
  · intro hx w
    obtain ⟨v, hv⟩ := hx (0, w)
    exact ⟨v, (Prod.ext_iff.1 hv).1, (Prod.ext_iff.1 hv).2⟩

/-- The values that are not fiberwise regular are the values at the critical points of `(p, h)`. -/
theorem setOf_isFiberwiseRegularValueAt_eq_compl {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : X.redTotal → E) :
    {q : E × X.redBase | X.IsFiberwiseRegularValueAt h q.1 q.2} =
      ((fun x => (h x, X.redProj x)) '' {x | ¬ Surjective fun v =>
        (ClosedCriticalValues.DP X.redTotal.dim X.redBase.dim X.redProj x v,
          ClosedCriticalValues.D X.redTotal.dim h x v)})ᶜ := by
  ext ⟨t, u⟩
  constructor
  · rintro hreg ⟨x, hx, hxq⟩
    exact hx ((forall_exists_vertical_iff h x).1 (hreg x (Prod.ext_iff.1 hxq).2
      (Prod.ext_iff.1 hxq).1))
  · intro hq x hu ht
    exact (forall_exists_vertical_iff h x).2
      (by_contra fun hx => hq ⟨x, hx, Prod.ext ht hu⟩)

/-- A cut has a height function whose fiberwise-regular values form an open set. -/
theorem IsHeightFunctionFor.exists_isOpen {h : X.redTotal → ℝ} {lt eq gt : Set X.redTotal}
    (hh : X.IsHeightFunctionFor h lt eq gt) :
    ∃ h', X.IsHeightFunctionFor h' lt eq gt ∧
      IsOpen {q : ℝ × X.redBase | X.IsFiberwiseRegularValueAt h' q.1 q.2} := by
  obtain ⟨⟨hs, hr⟩, hlt, heq, hgt⟩ := hh
  have h0 : ∀ x, h x = 0 → Surjective fun v =>
      (ClosedCriticalValues.DP X.redTotal.dim X.redBase.dim X.redProj x v,
        ClosedCriticalValues.D X.redTotal.dim h x v) := fun x hx =>
    (forall_exists_vertical_iff h x).1
      (IsHeightFunction.isFiberwiseRegularValueAt_zero ⟨hs, hr⟩ _ x rfl hx)
  obtain ⟨w, hw, hwpos, ⟨hne, -, hclosed⟩, -⟩ :=
    ClosedCriticalValues.exists_pos_isClosed_criticalValues (p := X.redProj)
      (ContMDiffMap.contMDiff _) hs h0 (κ := Empty) (f := fun a => a.elim)
      (fun a => a.elim) (fun a => a.elim)
  have hopen : IsOpen {q : ℝ × X.redBase |
      X.IsFiberwiseRegularValueAt (fun x => (w x)⁻¹ • h x) q.1 q.2} := by
    rw [setOf_isFiberwiseRegularValueAt_eq_compl]
    exact hclosed.isOpen_compl
  refine ⟨fun x => (w x)⁻¹ • h x, ⟨⟨(hw.inv₀ fun y => (hwpos y).ne').smul hs,
    hopen.mem_nhdsSet.2 ?_⟩, ?_, ?_, ?_⟩, hopen⟩
  · rintro ⟨t, u⟩ ⟨ht, -⟩
    obtain rfl : t = 0 := ht
    rw [setOf_isFiberwiseRegularValueAt_eq_compl]
    rintro ⟨x, hx, hxq⟩
    exact hne x hx (Prod.ext_iff.1 hxq).1
  all_goals first | rw [← hlt] | rw [← heq] | rw [← hgt]
  all_goals ext x; simp [smul_eq_mul, inv_mul_lt_iff₀ (hwpos x), lt_inv_mul_iff₀ (hwpos x), (hwpos x).ne']

/-- The maps to `ℝ^s` of a cut grid can be chosen so that their fiberwise-regular values and those
of their coordinates form open sets. -/
theorem IsJointHeightFunction.exists_isOpen {ι : Type} [Fintype ι] {h : X.redTotal → (ι → ℝ)}
    (hh : X.IsJointHeightFunction h) {lt eq gt : ι → Set X.redTotal}
    (hi : ∀ i, X.IsHeightFunctionFor (fun x => h x i) (lt i) (eq i) (gt i)) :
    ∃ h' : X.redTotal → (ι → ℝ), X.IsJointHeightFunction h' ∧
      IsOpen {t | X.IsFiberwiseRegularValue h' t} ∧ X.IsFiberwiseRegularValue h' 0 ∧
      ∀ i, X.IsHeightFunctionFor (fun x => h' x i) (lt i) (eq i) (gt i) ∧
        IsOpen {q : ℝ × X.redBase | X.IsFiberwiseRegularValueAt (fun x => h' x i) q.1 q.2} := by
  obtain ⟨hs, hr⟩ := hh
  have h0 : ∀ x, h x = 0 → Surjective fun v =>
      (ClosedCriticalValues.DP X.redTotal.dim X.redBase.dim X.redProj x v,
        ClosedCriticalValues.D X.redTotal.dim h x v) := fun x hx =>
    (forall_exists_vertical_iff h x).1 (mem_of_mem_nhds hr _ x rfl hx)
  have hi0 : ∀ i x, h x i = 0 → Surjective fun v =>
      (ClosedCriticalValues.DP X.redTotal.dim X.redBase.dim X.redProj x v,
        ClosedCriticalValues.D X.redTotal.dim (fun y => h y i) x v) := fun i x hx =>
    (forall_exists_vertical_iff _ x).1
      ((hi i).1.isFiberwiseRegularValueAt_zero _ x rfl hx)
  obtain ⟨w, hw, hwpos, ⟨hne, hclosed, -⟩, hcoord⟩ :=
    ClosedCriticalValues.exists_pos_isClosed_criticalValues (p := X.redProj)
      (ContMDiffMap.contMDiff _) hs h0 (κ := ι) (f := fun i x => h x i)
      (fun i => (hi i).1.1) hi0
  have hinv : ContMDiff (𝓡 X.redTotal.dim) 𝓘(ℝ, ℝ) ∞ fun x => (w x)⁻¹ :=
    hw.inv₀ fun y => (hwpos y).ne'
  have hreg : {t | X.IsFiberwiseRegularValue (fun x => (w x)⁻¹ • h x) t} =
      ((fun x => (w x)⁻¹ • h x) '' {x | ¬ Surjective fun v =>
        (ClosedCriticalValues.DP X.redTotal.dim X.redBase.dim X.redProj x v,
          ClosedCriticalValues.D X.redTotal.dim (fun x => (w x)⁻¹ • h x) x v)})ᶜ := by
    ext t
    constructor
    · rintro ht ⟨x, hx, rfl⟩
      exact hx ((forall_exists_vertical_iff _ x).1 (ht _ x rfl rfl))
    · intro ht u x _ hxt
      exact (forall_exists_vertical_iff _ x).2 (by_contra fun hx => ht ⟨x, hx, hxt⟩)
  have hopen : IsOpen {t | X.IsFiberwiseRegularValue (fun x => (w x)⁻¹ • h x) t} :=
    hreg ▸ hclosed.isOpen_compl
  have hzero : X.IsFiberwiseRegularValue (fun x => (w x)⁻¹ • h x) 0 := by
    change (0 : ι → ℝ) ∈ {t | X.IsFiberwiseRegularValue (fun x => (w x)⁻¹ • h x) t}
    rw [hreg]
    rintro ⟨x, hx, hx0⟩
    exact hne x hx hx0
  refine ⟨fun x => (w x)⁻¹ • h x, ⟨hinv.smul hs, hopen.mem_nhds hzero⟩, hopen, hzero,
    fun i => ?_⟩
  obtain ⟨hne', hclosed'⟩ := hcoord i
  have hopen' : IsOpen {q : ℝ × X.redBase |
      X.IsFiberwiseRegularValueAt (fun x => (w x)⁻¹ • h x i) q.1 q.2} := by
    rw [setOf_isFiberwiseRegularValueAt_eq_compl]
    exact hclosed'.isOpen_compl
  obtain ⟨-, hlt, heq, hgt⟩ := hi i
  refine ⟨⟨⟨hinv.smul (hi i).1.1, hopen'.mem_nhdsSet.2 ?_⟩, ?_, ?_, ?_⟩, hopen'⟩
  · rintro ⟨t, u⟩ ⟨ht, -⟩
    obtain rfl : t = 0 := ht
    rw [setOf_isFiberwiseRegularValueAt_eq_compl]
    rintro ⟨x, hx, hxq⟩
    exact hne' x hx (Prod.ext_iff.1 hxq).1
  all_goals first | rw [← hlt] | rw [← heq] | rw [← hgt]
  all_goals ext x; simp [smul_eq_mul, inv_mul_lt_iff₀ (hwpos x), lt_inv_mul_iff₀ (hwpos x), (hwpos x).ne']

end FEmb

end StructuredManifoldSite
