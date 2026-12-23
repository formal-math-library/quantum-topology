/-
Invertible maps in low degrees for torsion classes.
-/
import Canon.Lemmas.MonopoleFloer.Levels.InvertibleMaps
import Canon.Lemmas.MonopoleFloer.Levels.LowClasses
import Canon.Lemmas.MonopoleFloer.Lines.HillMaps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.ActionCommutes

/-!
# Invertible maps in low degrees

Suppose that the complexes of two data are those of two other ones in low degrees, and that there
are maps there and back between the larger complexes which are inclusions up to homotopies.  Then
there are maps between the smaller complexes which are inverse to each other in low degrees.

## Main definition

* `FurtherProofs.MonopoleKnot.CountedDatum.LowMaps`: the larger complexes and the maps.

## Main results

* `FurtherProofs.MonopoleKnot.CountedDatum.LowMaps.exists_isInvertibleOn`: the inverse maps.
* `FurtherProofs.MonopoleKnot.CountedDatum.LowMaps.action_sub_mem_range`: the actions of two
  sections on homology agree.
-/

open Finsupp MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.CountedDatum

section Raises

variable {α β γ α' β' : Type*} {dα : α → ℤ} {vα : α → ℝ} {dβ : β → ℤ} {vβ : β → ℝ} {dγ : γ → ℤ}
  {vγ : γ → ℝ} {dα' : α' → ℤ} {vα' : α' → ℝ} {dβ' : β' → ℤ} {vβ' : β' → ℝ} {r s t : ℤ}
  {η θ ζ : ℝ}

/-- The entries of `F` raise the degree by `r` and the value by at most `η`. -/
private def Raises (dα : α → ℤ) (vα : α → ℝ) (dβ : β → ℤ) (vβ : β → ℝ) (r : ℤ) (η : ℝ)
    (F : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)) : Prop :=
  ∀ ⦃a b⦄, F (single a 1) b ≠ 0 → dβ b = dα a + r ∧ vβ b ≤ vα a + η

private theorem Raises.hasDegree {F : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)} (h : Raises dα vα dβ vβ r η F) :
    HasDegree dα dβ r F :=
  fun _ _ hb => (h (mem_support_iff.1 hb)).1

private theorem Raises.comp {F : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)} {G : (β →₀ ℤ) →ₗ[ℤ] (γ →₀ ℤ)}
    (hG : Raises dβ vβ dγ vγ s θ G) (hF : Raises dα vα dβ vβ r η F) (ht : r + s = t)
    (hζ : η + θ = ζ) : Raises dα vα dγ vγ t ζ (G ∘ₗ F) := fun a c h => by
  obtain ⟨b, h1, h2⟩ := exists_ne_zero_of_comp h
  have h3 := hF h1
  have h4 := hG h2
  exact ⟨by omega, by linarith⟩

private theorem Raises.sub {F G : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)} (hF : Raises dα vα dβ vβ r η F)
    (hG : Raises dα vα dβ vβ r η G) : Raises dα vα dβ vβ r η (F - G) := fun a b h => by
  by_cases h1 : F (single a 1) b = 0
  · exact hG fun h2 => h (by rw [LinearMap.sub_apply, Finsupp.sub_apply, h1, h2, sub_zero])
  · exact hF h1

private theorem Raises.mono {F : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)} (hF : Raises dα vα dβ vβ r η F)
    (h : η ≤ θ) : Raises dα vα dβ vβ r θ F :=
  fun _ _ h1 => ⟨(hF h1).1, (hF h1).2.trans (by linarith)⟩

private theorem Raises.lowMap {F : (α' →₀ ℤ) →ₗ[ℤ] (β' →₀ ℤ)} {i : α → α'} {j : β → β'}
    (hF : Raises dα' vα' dβ' vβ' r η F)
    (hi : ∀ a, dα' (i a) = dα a ∧ vα' (i a) ≤ vα a + θ ∧ vα a ≤ vα' (i a) + θ)
    (hj : ∀ b, dβ' (j b) = dβ b ∧ vβ' (j b) ≤ vβ b + θ ∧ vβ b ≤ vβ' (j b) + θ)
    (hj' : Function.Injective j) : Raises dα vα dβ vβ r (η + 2 * θ) (lowMap i hj' F) := by
  intro a b h
  rw [lowMap_single_apply] at h
  have h1 := hF h
  have h2 := hi a
  have h3 := hj b
  exact ⟨by omega, by linarith⟩

end Raises

/-- All sections have the same action on homology. -/
def HasUniqueAction (N : CountedDatum) : Prop :=
  ∀ {p p' : N.Slice} (σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ})
    (σ' : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p' σ}) {x},
    N.differential x = 0 → N.action σ x - N.action σ' x ∈ LinearMap.range N.differential

/-- Maps which commute with the actions of two sections commute with those of all sections. -/
private theorem map_action_sub_mem_range {N N' : CountedDatum} {deg : N.CriticalClass → ℤ}
    {val : N.CriticalClass → ℝ} {k : ℤ} (hv : N.HasValues deg val)
    (hf : HasFlatConnection N.isLocalFrameOn N.field)
    (ha : IsAdmissiblePerturbation N.isLocalFrameOn N.field N.perturbation)
    (hU : N.HasUniqueAction) (hU' : N'.HasUniqueAction)
    {f : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ)}
    (hfδ : ∀ {x}, x ∈ N.chainsUpTo k → f (N.differential x) = N'.differential (f x))
    {p₀ : N.Slice} {σ₀ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p₀ σ}}
    {p₀' : N'.Slice}
    {σ₀' : {σ // IsGenericSection N'.isLocalFrameOn N'.field N'.perturbation p₀' σ}}
    {x} (hx : x ∈ N.chainsUpTo k) (h0 : N.differential x = 0)
    (h : f (N.action σ₀ x) - N'.action σ₀' (f x) ∈ LinearMap.range N'.differential) {p : N.Slice}
    {p' : N'.Slice} (σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ})
    (σ' : {σ // IsGenericSection N'.isLocalFrameOn N'.field N'.perturbation p' σ}) :
    f (N.action σ x) - N'.action σ' (f x) ∈ LinearMap.range N'.differential := by
  rw [hv.chainsUpTo_eq] at hx hfδ
  have h1 {p} (σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ}) :
      N.action σ x ∈ supported ℤ ℤ {x | deg x ≤ k - 2} := (hasDegree_action hv hf ha σ).apply_mem
    (fun a (ha : deg a ≤ k) b hb => show deg b ≤ k - 2 by omega) hx
  obtain ⟨y, hy⟩ := hU σ σ₀ h0
  obtain ⟨z, hz, hzy⟩ := (hasDegree_differential hv hf ha).exists_apply_eq (s := .Iic (k - 2))
    (x := y) (hy ▸ Submodule.sub_mem _ (h1 σ) (h1 σ₀))
  have h2 : f (N.action σ x - N.action σ₀ x) ∈ LinearMap.range N'.differential := by
    refine ⟨f z, ?_⟩
    rw [← hfδ (supported_mono (fun a (ha : deg a + -1 ≤ k - 2) => show deg a ≤ k by omega) hz), hzy,
      hy]
  have h3 := hU' σ₀' σ' (x := f x) (by rw [← hfδ hx, h0, map_zero])
  have h4 := Submodule.add_mem _ (Submodule.add_mem _ h2 h) h3
  rwa [map_sub, sub_add_sub_cancel, sub_add_sub_cancel] at h4

/-- Data whose complexes contain those of `N` and `N'` as the parts in low degrees, and maps `F`
from the first one to the second one, `G` from there to an enlargement of the first one and `F'`
from there to an enlargement of the second one. -/
structure LowMaps (N N' : CountedDatum) (m m' : ℤ) (η : ℝ) where
  /-- The first large datum. -/
  left : CountedDatum
  /-- The second large datum. -/
  right : CountedDatum
  /-- The first enlargement. -/
  X : left.Enlargement
  /-- The second enlargement. -/
  X' : right.Enlargement
  hasFlatConnection_left : HasFlatConnection left.isLocalFrameOn left.field
  hasFlatConnection_right : HasFlatConnection right.isLocalFrameOn right.field
  isAdmissible_left : IsAdmissiblePerturbation left.isLocalFrameOn left.field left.perturbation
  isAdmissible_right : IsAdmissiblePerturbation right.isLocalFrameOn right.field right.perturbation
  /-- The critical classes of low degree of the first datum. -/
  i : N.CriticalClass → left.CriticalClass
  /-- The critical classes of low degree of the second datum. -/
  i' : N'.CriticalClass → right.CriticalClass
  isLowPart : N.IsLowPart left m η i
  isLowPart' : N'.IsLowPart right m' η i'
  isLowPart_X : N.IsLowPart X.datum m η fun a => X.toClass (i a)
  isLowPart_X' : N'.IsLowPart X'.datum m' η fun a => X'.toClass (i' a)
  /-- The map from the first complex to the second one. -/
  F : (left.CriticalClass →₀ ℤ) →ₗ[ℤ] (right.CriticalClass →₀ ℤ)
  /-- The map back. -/
  G : (right.CriticalClass →₀ ℤ) →ₗ[ℤ] (X.datum.CriticalClass →₀ ℤ)
  /-- The map from the first enlargement to the second one. -/
  F' : (X.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.datum.CriticalClass →₀ ℤ)
  /-- The homotopy for the first complex. -/
  H : (left.CriticalClass →₀ ℤ) →ₗ[ℤ] (X.datum.CriticalClass →₀ ℤ)
  /-- The homotopy for the second complex. -/
  H' : (right.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.datum.CriticalClass →₀ ℤ)
  isFactored : X.IsFactored right η F G H
  isFactored' : X'.IsFactored X.datum η G F' H'

namespace LowMaps

variable {N N' : CountedDatum} {m m' k : ℤ} {η : ℝ} (M : LowMaps N N' m m' η)

/-- A section for the first large datum has the same entries as `σ`. -/
def HasSection {p : N.Slice}
    (σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ}) : Prop :=
  ∃ (p' : M.left.Slice) (τ : {τ // IsGenericSection M.left.isLocalFrameOn M.left.field
      M.left.perturbation p' τ}), ∀ a b,
    integralCut M.left.orientation τ (M.i a).1 (M.i b).1 = integralCut N.orientation σ a.1 b.1

/-- A section for the second large datum has the same entries as `σ`. -/
def HasSection' {p : N'.Slice}
    (σ : {σ // IsGenericSection N'.isLocalFrameOn N'.field N'.perturbation p σ}) : Prop :=
  ∃ (p' : M.right.Slice) (τ : {τ // IsGenericSection M.right.isLocalFrameOn M.right.field
      M.right.perturbation p' τ}), ∀ a b,
    integralCut M.right.orientation τ (M.i' a).1 (M.i' b).1 = integralCut N'.orientation σ a.1 b.1

variable (hf : HasFlatConnection N.isLocalFrameOn N.field)
  (ha : IsAdmissiblePerturbation N.isLocalFrameOn N.field N.perturbation)

include hf ha

/-- **Two sections have the same action** on homology. -/
theorem action_sub_mem_range {p p' : N.Slice}
    {σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ}}
    {σ' : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p' σ}}
    (hσ : M.HasSection σ) (hσ' : M.HasSection σ') {x : N.CriticalClass →₀ ℤ}
    (hx : N.differential x = 0) :
    N.action σ x - N.action σ' x ∈ LinearMap.range N.differential := by
  have hf₀ := M.hasFlatConnection_left
  have ha₀ := M.isAdmissible_left
  obtain ⟨deg, val, hv⟩ := SliceDatum.exists_hasValues (D := N.toSliceDatum) hf
  obtain ⟨deg₀, val₀, hv₀⟩ := SliceDatum.exists_hasValues (D := M.left.toSliceDatum) hf₀
  obtain ⟨deg₂, val₂, hv₂⟩ := SliceDatum.exists_hasValues (D := M.X.datum.toSliceDatum) hf₀
  obtain ⟨τ₁, hτ₁⟩ := exists_isGenericSection M.right.contMDiff_field M.right.field_ne_zero
    M.right.isTame M.isAdmissible_right (Classical.arbitrary _)
  obtain ⟨q, τ, hτ⟩ := hσ
  obtain ⟨q', τ', hτ'⟩ := hσ'
  have hlow {p} (σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ}) :
      N.action σ x ∈ supported ℤ ℤ {x | deg x < m} := by
    refine (hasDegree_action hv hf ha σ).apply_mem (s := .univ) (fun a _ b hb => ?_) (by simp)
    have := M.isLowPart.degree_le hv hv₀ a
    change deg b < m
    omega
  exact (M.isLowPart.isLowInclusion hv hv₀ hf₀ ha₀).action_sub_mem_range
    (M.isLowPart_X.isLowInclusion hv hv₂ hf₀ ha₀)
    (hasDegree_differential (N := M.X.datum) hv₂ hf₀ ha₀) (fun _ => rfl)
    M.isFactored.map_differential_right M.isFactored.comp_sub (V₁ := M.right.action ⟨τ₁, hτ₁⟩)
    (M.isLowPart.lmapDomain_action hv hv₀ hf₀ ha₀ hτ)
    (M.isLowPart.lmapDomain_action hv hv₀ hf₀ ha₀ hτ') (M.left.commute_integralCut τ)
    (M.left.commute_integralCut τ') (fun x hx => M.isFactored.map_action τ _ hx)
    (fun x hx => M.isFactored.map_action τ' _ hx) hx (hlow σ) (hlow σ')

variable (hf' : HasFlatConnection N'.isLocalFrameOn N'.field)
  (ha' : IsAdmissiblePerturbation N'.isLocalFrameOn N'.field N'.perturbation)

include hf' ha'

/-- **Inverse maps in low degrees.** -/
theorem exists_isInvertibleOn (hη : 0 ≤ η) (hk : k < m) (hk' : k < m') (hU : N.HasUniqueAction)
    (hU' : N'.HasUniqueAction) {p : N.Slice}
    {σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ}}
    (hσ : M.HasSection σ) {p' : N'.Slice}
    {σ' : {σ // IsGenericSection N'.isLocalFrameOn N'.field N'.perturbation p' σ}}
    (hσ' : M.HasSection' σ') :
    ∃ f g h h', N.IsInvertibleOn N' SliceDatum.IsNext (7 * η) (N.chainsUpTo k) f g h ∧
      N'.IsInvertibleOn N SliceDatum.IsNext (7 * η) (N'.chainsUpTo k) g f h' := by
  have hf₀ := M.hasFlatConnection_left
  have ha₀ := M.isAdmissible_left
  have hf₁ := M.hasFlatConnection_right
  have ha₁ := M.isAdmissible_right
  obtain ⟨deg, val, hv⟩ := SliceDatum.exists_hasValues (D := N.toSliceDatum) hf
  obtain ⟨deg', val', hv'⟩ := SliceDatum.exists_hasValues (D := N'.toSliceDatum) hf'
  obtain ⟨deg₀, val₀, hv₀⟩ := SliceDatum.exists_hasValues (D := M.left.toSliceDatum) hf₀
  obtain ⟨deg₁, val₁, hv₁⟩ := SliceDatum.exists_hasValues (D := M.right.toSliceDatum) hf₁
  obtain ⟨deg₂, val₂, hv₂⟩ := SliceDatum.exists_hasValues (D := M.X.datum.toSliceDatum) hf₀
  obtain ⟨deg₃, val₃, hv₃⟩ := SliceDatum.exists_hasValues (D := M.X'.datum.toSliceDatum) hf₁
  have hδ := hasDegree_differential hv hf ha
  have hδ' := hasDegree_differential hv' hf' ha'
  have h₀ := M.isLowPart.isLowInclusion hv hv₀ hf₀ ha₀
  have h₁ := M.isLowPart'.isLowInclusion hv' hv₁ hf₁ ha₁
  have h₂ := M.isLowPart_X.isLowInclusion hv hv₂ hf₀ ha₀
  have h₃ := M.isLowPart_X'.isLowInclusion hv' hv₃ hf₁ ha₁
  -- the maps between the large complexes
  have hF : Raises deg₀ val₀ deg₁ val₁ 0 η M.F := fun _ _ h =>
    (hv₀.isNext_iff hv₁).1 (M.isFactored.isNext h)
  have hG : Raises deg₁ val₁ deg₂ val₂ 0 η M.G := fun _ _ h =>
    (hv₁.isNext_iff hv₂).1 (M.isFactored.isNext_right h)
  have hF' : Raises deg₂ val₂ deg₃ val₃ 0 η M.F' := fun _ _ h =>
    (hv₂.isNext_iff hv₃).1 (M.isFactored'.isNext_right h)
  have hH : Raises deg₀ val₀ deg₂ val₂ 1 η M.H := fun _ _ h =>
    (hv₀.isNext_iff hv₂).1 (M.isFactored.isNext_homotopy h)
  have hH' : Raises deg₁ val₁ deg₃ val₃ 1 η M.H' := fun _ _ h =>
    (hv₁.isNext_iff hv₃).1 (M.isFactored'.isNext_homotopy h)
  obtain ⟨h4, h5⟩ := h₀.comp_sub h₁ h₂ h₃ hδ hδ' hk hk' (fun _ => rfl) (fun _ => rfl) hF.hasDegree
    M.isFactored.map_differential hG.hasDegree M.isFactored.map_differential_right hF'.hasDegree
    M.isFactored'.map_differential_right hH.hasDegree M.isFactored.comp_sub hH'.hasDegree
    M.isFactored'.comp_sub
  -- the maps between the small complexes
  have l₀ := M.isLowPart.degree_eq_and_value_le hv hv₀
  have l₁ := M.isLowPart'.degree_eq_and_value_le hv' hv₁
  have l₂ := M.isLowPart_X.degree_eq_and_value_le hv hv₂
  have l₃ := M.isLowPart_X'.degree_eq_and_value_le hv' hv₃
  have hF₀ := hF.lowMap l₀ l₁ h₁.injective
  have hG₀ := hG.lowMap l₁ l₂ h₂.injective
  have hH₀ := hH.lowMap l₀ l₂ h₂.injective
  have hH₁ := ((hH'.lowMap l₁ l₃ h₃.injective).mono (θ := 7 * η) (by linarith)).sub
    ((((hH'.comp hF (t := 1) rfl rfl).sub (hF'.comp hH (t := 1) rfl rfl)).lowMap l₀ l₃
      h₃.injective).comp hG₀ (t := 1) rfl (by ring))
  have hfδ {x} (hx : x ∈ N.chainsUpTo k) := h₀.lowMap_differential h₁ hδ hk'.le hF.hasDegree
    M.isFactored.map_differential (hv.chainsUpTo_eq k ▸ hx)
  have hgδ {x} (hx : x ∈ N'.chainsUpTo k) := h₁.lowMap_differential h₂ hδ' hk.le hG.hasDegree
    M.isFactored.map_differential_right (hv'.chainsUpTo_eq k ▸ hx)
  obtain ⟨q, τ, hτ⟩ := hσ
  obtain ⟨q', τ', hτ'⟩ := hσ'
  refine ⟨_, _, _, _, ⟨hfδ, fun hx => h4 _ (hv.chainsUpTo_eq k ▸ hx),
    fun {p p'} σ₁ σ₁' {x} hx h0 => ?_, fun h => (hv.isNext_iff hv').2 (hF₀.mono (by linarith) h),
    fun h => (hv.isNext_iff hv).2 (hH₀.mono (by linarith) h)⟩,
    ⟨hgδ, fun hx => h5 _ (hv'.chainsUpTo_eq k ▸ hx), fun {p p'} σ₁' σ₁ {x} hx h0 => ?_,
    fun h => (hv'.isNext_iff hv).2 (hG₀.mono (by linarith) h),
    fun h => (hv'.isNext_iff hv').2 (hH₁ h)⟩⟩
  · exact map_action_sub_mem_range hv hf ha hU hU' hfδ hx h0 (h₀.lowMap_action h₁ hk'
      (hasDegree_differential hv₁ hf₁ ha₁) (hasDegree_action hv hf ha σ) (V₀ := M.left.action τ)
      (M.isLowPart.lmapDomain_action hv hv₀ hf₀ ha₀ hτ) (hasDegree_action hv' hf' ha' σ')
      (V₁ := M.right.action τ') (M.isLowPart'.lmapDomain_action hv' hv₁ hf₁ ha₁ hτ') hF.hasDegree
      (fun _ hx => M.isFactored.map_action τ τ' hx) (hv.chainsUpTo_eq k ▸ hx) h0) σ₁ σ₁'
  · exact map_action_sub_mem_range hv' hf' ha' hU' hU hgδ hx h0 (h₁.lowMap_action h₂ hk
      (hasDegree_differential (N := M.X.datum) hv₂ hf₀ ha₀) (hasDegree_action hv' hf' ha' σ')
      (V₀ := M.right.action τ') (M.isLowPart'.lmapDomain_action hv' hv₁ hf₁ ha₁ hτ')
      (hasDegree_action hv hf ha σ) (V₁ := M.X.datum.action τ)
      (M.isLowPart_X.lmapDomain_action hv hv₂ hf₀ ha₀ hτ) hG.hasDegree
      (fun _ hx => M.isFactored'.map_action τ' τ hx) (hv'.chainsUpTo_eq k ▸ hx) h0) σ₁' σ₁

end LowMaps

end FurtherProofs.MonopoleKnot.CountedDatum
