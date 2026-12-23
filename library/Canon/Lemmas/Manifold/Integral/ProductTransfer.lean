/-
Integrals over products under products of embeddings and under exchanges of factors.
-/
import Canon.Lemmas.Manifold.BoundaryKernel.Periods
import Canon.Lemmas.Manifold.Integral.Shell
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Changes of variables on products

The integral `∫ π₁*β ∧ (K ∧ π₂*α)` over a product does not change under a product of orientation
preserving embeddings of closed manifolds when the integrand vanishes off the image, and exchanging
the last two of three factors changes an integral by the sign of their dimensions.

## Main results

* `Manifold.integral_eq_pullback_of_injective`: embeddings of closed manifolds of any models.
* `Manifold.integral_wedge_prodMap`: products of embeddings.
* `Manifold.integral_exchangeLast`: exchange of the last two factors of three.
-/

open scoped Manifold ContDiff Topology
open Module Set Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

open LocalCohomology BoundaryKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [CompactSpace X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {X' : Type*} [TopologicalSpace X'] [ChartedSpace H' X'] [IsManifold I' ∞ X'] [T2Space X']
  [CompactSpace X'] {k : ℕ}

/-- A form which vanishes off the image of an orientation preserving embedding of a closed
manifold has the integral of its pull-back. -/
theorem integral_eq_pullback_of_injective {o : Orientation I X} {o' : Orientation I' X'}
    {f : X → X'} (hf : ContMDiff I I' ∞ f) (hinj : Injective f) (ho : o.Preserves o' f)
    {a : (y : X') → TangentSpace I' y [⋀^Fin k]→L[ℝ] ℝ} (ha : IsSmoothForm I' a)
    (h0 : ∀ y ∉ range f, a y = 0) :
    integral I' o' a = integral I o (pullback I I' f a) :=
  (integral_eq_integral_of_injOn o o' isOpen_univ isCompact_univ Subset.rfl
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hf.contMDiffOn hinj.injOn (fun x _ => ho x)
    ha (fun _ _ => rfl) (fun x hx => absurd (mem_univ x) hx)
    fun y hy => h0 y (by rwa [image_univ] at hy)).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space X]
  [CompactSpace X] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [T2Space X']
  [CompactSpace X'] in
/-- Where a map preserves orientations, a form with vanishing pull-back vanishes at the image. -/
theorem eq_zero_of_preservesAt_of_pullback {o : Orientation I X} {o' : Orientation I' X'}
    {f : X → X'} {x : X} (hf : o.PreservesAt o' f x)
    {a : (y : X') → TangentSpace I' y [⋀^Fin k]→L[ℝ] ℝ} (h : pullback I I' f a x = 0) :
    a (f x) = 0 := by
  obtain ⟨L, hL, -⟩ := hf
  ext v
  have hv : v = fun i => mfderiv I I' f x (L.symm (v i)) :=
    funext fun i => by rw [← hL, L.apply_symm_apply]
  rw [hv, ← pullback_apply (I := I) (I' := I') f a x (fun i => L.symm (v i)), h]
  rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [T2Space Y]
  [CompactSpace Y]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [MeasurableSpace F'] [BorelSpace F'] {G' : Type*} [TopologicalSpace G']
  {J' : ModelWithCorners ℝ F' G'}
  {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace G' Y'] [IsManifold J' ∞ Y'] [T2Space Y']
  [CompactSpace Y'] {p e q : ℕ}

/-- **Products of embeddings.**  If `π₁*β ∧ (K ∧ π₂*α)` vanishes off the image of `f × g`, its
integral is that of the same expression in the pull-backs. -/
theorem integral_wedge_prodMap {oX : Orientation I X} {oX' : Orientation I' X'}
    {oY : Orientation J Y} {oY' : Orientation J' Y'} {f : X → X'} {g : Y → Y'}
    (hf : ContMDiff I I' ∞ f) (hg : ContMDiff J J' ∞ g) (hfi : Injective f) (hgi : Injective g)
    (hfo : oX.Preserves oX' f) (hgo : oY.Preserves oY' g)
    {β : (x : X') → TangentSpace I' x [⋀^Fin p]→L[ℝ] ℝ} (hβ : IsSmoothForm I' β)
    {K : (z : X' × Y') → TangentSpace (I'.prod J') z [⋀^Fin e]→L[ℝ] ℝ}
    (hK : IsSmoothForm (I'.prod J') K)
    {α : (y : Y') → TangentSpace J' y [⋀^Fin q]→L[ℝ] ℝ} (hα : IsSmoothForm J' α)
    (h0 : ∀ z ∉ range (Prod.map f g), β z.1 = 0 ∨ K z = 0 ∨ α z.2 = 0) :
    integral (I'.prod J') (oX'.prod oY') (wedgeForms (pullback (I'.prod J') I' Prod.fst β)
        (wedgeForms K (pullback (I'.prod J') J' Prod.snd α))) =
      integral (I.prod J) (oX.prod oY) (wedgeForms
        (pullback (I.prod J) I Prod.fst (pullback I I' f β))
        (wedgeForms (pullback (I.prod J) (I'.prod J') (Prod.map f g) K)
          (pullback (I.prod J) J Prod.snd (pullback J J' g α)))) := by
  have hfg : ContMDiff (I.prod J) (I'.prod J') ∞ (Prod.map f g) := hf.prodMap hg
  rw [integral_eq_pullback_of_injective hfg (hfi.prodMap hgi)
      (Orientation.Preserves.prodMap hfo hgo (hf.mdifferentiable (by simp))
        (hg.mdifferentiable (by simp)))
      (WedgeAlgebra.isSmoothForm_wedgeForms (hβ.pullback contMDiff_fst)
        (WedgeAlgebra.isSmoothForm_wedgeForms hK (hα.pullback contMDiff_snd))) fun z hz => ?_,
    WedgeAlgebra.pullback_wedgeForms, WedgeAlgebra.pullback_wedgeForms,
    ← pullback_comp mdifferentiable_fst (hfg.mdifferentiable (by simp)),
    ← pullback_comp mdifferentiable_snd (hfg.mdifferentiable (by simp)),
    show (Prod.fst : X' × Y' → X') ∘ Prod.map f g = f ∘ Prod.fst from rfl,
    show (Prod.snd : X' × Y' → Y') ∘ Prod.map f g = g ∘ Prod.snd from rfl,
    pullback_comp (hf.mdifferentiable (by simp)) mdifferentiable_fst,
    pullback_comp (hg.mdifferentiable (by simp)) mdifferentiable_snd]
  rcases h0 z hz with h | h | h
  · exact wedgeForms_eq_zero_left (pullback_eq_zero_apply h)
  · exact wedgeForms_eq_zero_right (wedgeForms_eq_zero_left h)
  · exact wedgeForms_eq_zero_right (wedgeForms_eq_zero_right (pullback_eq_zero_apply h))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
  [IsManifold I ∞ X] [T2Space X] [CompactSpace X] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] [J.Boundaryless] [IsManifold J ∞ Y] [T2Space Y] [CompactSpace Y]
  [FiniteDimensional ℝ F'] [MeasurableSpace F'] [BorelSpace F'] [IsManifold J' ∞ Y']
  [T2Space Y'] [CompactSpace Y'] in
/-- The exchange of the last two of three factors is smooth. -/
theorem contMDiff_exchangeLast :
    ContMDiff ((I.prod J).prod J') ((I.prod J').prod J) ∞
      (fun w : (X × Y) × Y' => ((w.1.1, w.2), w.1.2)) :=
  ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk
    (contMDiff_snd.comp contMDiff_fst)

variable [J'.Boundaryless] (oX : Orientation I X) (oY : Orientation J Y) (oS : Orientation J' Y')

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space X] [CompactSpace X]
  [MeasurableSpace F] [BorelSpace F] [J.Boundaryless] [T2Space Y] [CompactSpace Y]
  [MeasurableSpace F'] [BorelSpace F'] [J'.Boundaryless] [T2Space Y'] [CompactSpace Y'] in
/-- Exchanging the last two of three factors preserves the orientations when exchanging those two
factors does. -/
theorem preserves_exchangeLast {oY₁ : Orientation J Y} {oS₁ : Orientation J' Y'}
    (h : (oY.prod oS).Preserves (oS₁.prod oY₁) Prod.swap) :
    ((oX.prod oY).prod oS).Preserves ((oX.prod oS₁).prod oY₁)
      (fun w : (X × Y) × Y' => ((w.1.1, w.2), w.1.2)) := by
  set A : (X × Y') × Y → X × (Y' × Y) := ⇑(Equiv.prodAssoc X Y' Y)
  set A' : X × (Y' × Y) → (X × Y') × Y := ⇑(Equiv.prodAssoc X Y' Y).symm
  have hA : ContMDiff ((I.prod J').prod J) (I.prod (J'.prod J)) ∞ A :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
  have hA' : ContMDiff (I.prod (J'.prod J)) ((I.prod J').prod J) ∞ A' :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hB : ContMDiff ((I.prod J).prod J') (I.prod (J.prod J')) ∞ (Equiv.prodAssoc X Y Y') :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
  have hswap : ContMDiff (J.prod J') (J'.prod J) ∞ (Prod.swap : Y × Y' → Y' × Y) :=
    contMDiff_snd.prodMk contMDiff_fst
  intro w
  have h1 := ((Orientation.Preserves.id oX).prodMap h mdifferentiable_id
    (hswap.mdifferentiable (by simp)) (Equiv.prodAssoc X Y Y' w)).comp
    (Orientation.preserves_prodAssoc oX oY oS w)
    ((contMDiff_id.prodMap hswap).mdifferentiable (by simp) _) (hB.mdifferentiable (by simp) _)
  set u : (X × Y') × Y := ((w.1.1, w.2), w.1.2)
  have h2 : (oX.prod (oS₁.prod oY₁)).PreservesAt ((oX.prod oS₁).prod oY₁) A' (A u) :=
    Orientation.PreservesAt.of_comp_right (Orientation.preserves_prodAssoc oX oS₁ oY₁ u)
      ((show A' ∘ A = id from funext fun z => rfl) ▸ Orientation.preservesAt_id _ _)
      (hA'.mdifferentiable (by simp) _) (hA.mdifferentiable (by simp) _)
  exact Orientation.PreservesAt.comp (f := Prod.map id Prod.swap ∘ Equiv.prodAssoc X Y Y') (x := w)
    h2 h1 (hA'.mdifferentiable (by simp) _)
    (((contMDiff_id.prodMap hswap).comp hB).mdifferentiable (by simp) _)

/-- **Exchanging the last two of three factors** changes the integral by the sign of their
dimensions. -/
theorem integral_exchangeLast
    {W : (w : (X × Y') × Y) → TangentSpace ((I.prod J').prod J) w [⋀^Fin k]→L[ℝ] ℝ}
    (hW : IsSmoothForm ((I.prod J').prod J) W) :
    integral ((I.prod J').prod J) ((oX.prod oS).prod oY) W =
      (-1 : ℝ) ^ (finrank ℝ F * finrank ℝ F') *
        integral ((I.prod J).prod J') ((oX.prod oY).prod oS)
          (pullback ((I.prod J).prod J') ((I.prod J').prod J)
            (fun w : (X × Y) × Y' => ((w.1.1, w.2), w.1.2)) W) := by
  have hinj : Injective (fun w : (X × Y) × Y' => ((w.1.1, w.2), w.1.2)) := by
    rintro ⟨⟨x, y⟩, s⟩ ⟨⟨x', y'⟩, s'⟩ h
    simp only [Prod.mk.injEq] at h
    simp [h]
  have h0 : ∀ u ∉ range (fun w : (X × Y) × Y' => ((w.1.1, w.2), w.1.2)), W u = 0 :=
    fun u hu => absurd ⟨((u.1.1, u.2), u.1.2), rfl⟩ hu
  rcases Nat.even_or_odd (finrank ℝ F * finrank ℝ F') with he | he
  · rw [he.neg_one_pow, one_mul]
    exact integral_eq_pullback_of_injective contMDiff_exchangeLast hinj
      (preserves_exchangeLast oX oY oS (Orientation.preserves_prod_swap_of_even oY oS he)) hW h0
  · have hswap : (oY.prod oS).Preserves ((-oS).prod oY) Prod.swap := by
      rw [Orientation.neg_prod]
      exact Orientation.reverses_prod_swap_of_odd oY oS he
    rw [← integral_eq_pullback_of_injective contMDiff_exchangeLast hinj
      (preserves_exchangeLast oX oY oS hswap) hW h0, he.neg_one_pow, Orientation.prod_neg,
      Orientation.neg_prod, integral_orientation_neg]
    ring

end Manifold
