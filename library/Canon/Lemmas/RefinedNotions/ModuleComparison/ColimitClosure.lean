import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.CoCartesianSameSource
import Canon.Lemmas.InfinityCat.RelativeColimitTransport

/-!
# Objects at which coCartesian edges are kept, under colimits

Let `F` be a map of coCartesian fibrations over one base whose transports preserve colimits of a
shape, as do the maps of `F` on the fibres.  If `F` keeps the coCartesian edges over `f` at the
objects of a diagram, then it keeps those at its colimit.

## Main results

* `RefinedNotions.isCoCartesianEdge_app_of_isColimitCocone`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  InfinityCat.relativeCones

namespace RefinedNotions

variable {D M N L : SSet.{u}} {q : D ⟶ N} {r : M ⟶ N}

/-- A cone of a fibre that is a colimit cocone there is one in its fibre. -/
theorem isColimitInFibre_of_isColimitCocone {s : N _⦋0⦌} {k : L ⊗ Δ[1] ⟶ (fibre r s : SSet.{u})}
    {y : (fibre r s : SSet.{u}) _⦋0⦌} (hk : IsColimitCocone k y) {z : (relativeCones r L) _⦋0⦌}
    (hz : coneAt z = k ≫ (fibre r s).ι) (hy : apexAt z = y.1) : IsColimitInFibre z := by
  intro s' h' x' hh' hx'
  obtain rfl : s = s' := by
    rw [← (vertex_mem_fibre_iff r s y.1).1 y.2, ← hy, ← hx']
    exact (vertex_mem_fibre_iff r s' x'.1).1 x'.2
  obtain rfl : h' = k := (cancel_mono (fibre r s).ι).1 (hh'.trans hz)
  obtain rfl : x' = y := Subtype.ext (hx'.trans hy)
  exact hk

/-- **CoCartesian edges are kept at colimits** of objects at which they are kept. -/
theorem isCoCartesianEdge_app_of_isColimitCocone [Quasicategory N] (hq : InnerFibration q)
    (hr : IsCoCartesianFibration r) {F : D ⟶ M} (hF : F ≫ r = q)
    (hr' : ∀ {s t : N _⦋0⦌} (f : Edge s t), ∃ T, IsAssociatedFunctor r f T ∧
      PreservesColimitsOfShape L T)
    {s t : N _⦋0⦌} {f : Edge s t} {T : (fibre q s : SSet.{u}) ⟶ fibre q t}
    (hT : IsAssociatedFunctor q f T) (hTL : PreservesColimitsOfShape L T)
    (hs : PreservesColimitsOfShape L (fibreMap F hF s))
    (ht : PreservesColimitsOfShape L (fibreMap F hF t))
    {h : L ⊗ Δ[1] ⟶ (fibre q s : SSet.{u})} {x : (fibre q s : SSet.{u}) _⦋0⦌}
    (hx : IsColimitCocone h x)
    (hl : ∀ (l : L _⦋0⦌) (e : D _⦋1⦌), D.δ 1 e = ((ι₀ ≫ h).app _ l).1 → q.app _ e = f.edge →
      IsCoCartesianEdge q e → IsCoCartesianEdge r (F.app _ e))
    {e : D _⦋1⦌} (he₁ : D.δ 1 e = x.1) (heq : q.app _ e = f.edge) (he : IsCoCartesianEdge q e) :
    IsCoCartesianEdge r (F.app _ e) := by
  obtain ⟨Φ, ⟨hΦq, hΦc⟩, hΦ₀, hΦ₁⟩ := hT
  have hι (v : N _⦋0⦌) : fibreMap F hF v ≫ (fibre r v).ι = (fibre q v).ι ≫ F :=
    Subcomplex.lift_ι _ _
  have hd (y : (fibre q s : SSet.{u}) _⦋0⦌) :
      D.δ 1 (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ Φ)) = y.1 :=
    (δ_one_component Φ y).trans (congrArg (fun φ => φ.app _ y) hΦ₀)
  have hdq (y : (fibre q s : SSet.{u}) _⦋0⦌) :
      q.app _ (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ Φ)) = f.edge := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hΦq, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply]
  let G : (L ⊗ Δ[1]) ⊗ Δ[1] ⟶ M := cylinderSwap L Δ[1] ≫ h ▷ Δ[1] ≫ Φ ≫ F
  let a : Δ[1] ⟶ M := lift (SSet.const x) (𝟙 Δ[1]) ≫ Φ ≫ F
  have hw₀ : (ι₀ : L ⊗ Δ[1] ⟶ (L ⊗ Δ[1]) ⊗ Δ[1]) ≫ cylinderSwap L Δ[1] =
      (ι₀ : L ⟶ L ⊗ Δ[1]) ▷ Δ[1] := by ext d ⟨l, t⟩ <;> rfl
  have hw₁ : (ι₁ : L ⊗ Δ[1] ⟶ (L ⊗ Δ[1]) ⊗ Δ[1]) ≫ cylinderSwap L Δ[1] =
      (ι₁ : L ⟶ L ⊗ Δ[1]) ▷ Δ[1] := by ext d ⟨l, t⟩ <;> rfl
  have hG₀ : ι₀ ≫ G = (ι₀ ≫ h) ▷ Δ[1] ≫ Φ ≫ F := by
    rw [reassoc_of% hw₀, comp_whiskerRight_assoc]
  have hG₁ : ι₁ ≫ G = snd L Δ[1] ≫ a := by
    rw [reassoc_of% hw₁, ← comp_whiskerRight_assoc, hx.1, ← Category.assoc (snd L Δ[1])]
    exact congrArg (· ≫ Φ ≫ F) (by ext d ⟨l, t⟩ <;> rfl)
  have hGr : G ≫ r = fst _ _ ≫ snd L Δ[1] ≫ a ≫ r := by
    simp only [G, a, Category.assoc, hF, hΦq, whiskerRight_snd_assoc, lift_snd_assoc,
      Category.id_comp]
  obtain ⟨c, hcG, hca⟩ := exists_hom (p := r) G a hG₁ hGr
  refine IsCoCartesianEdge.app_of_same_source hq hr.1 F he (hΦc x) (he₁.trans (hd x).symm)
    ((hdq x).trans heq.symm) ?_
  have key := isCoCartesianEdge_apex hr (fun z hz => hz)
    (isColimitInFibre_of_isCoCartesianPath hr hr') c ?_ ?_ fun l => ?_
  · rw [hca] at key
    rwa [← SSet.yonedaEquiv_comp, Category.assoc]
  · refine isColimitInFibre_of_isColimitCocone (hs h x hx) ?_ ?_
    · rw [coneAt_app, hcG, Category.assoc, hι, ← hΦ₀]
      have : lift (𝟙 L) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1] ≫ cylinderSwap L Δ[1] =
        ι₀ := by ext d ⟨l, t⟩ <;> rfl
      rw [reassoc_of% this, ι₀_comp_assoc, Category.assoc]
    · refine (congrArg (fun φ : Δ[1] ⟶ M => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hca).trans
        (Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋0⦌) x) (hι s)).symm)
      refine congrArg (F.app _) (Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋0⦌) x) hΦ₀))
      exact congrArg (fun z => Φ.app (op ⦋0⦌) (z, stdSimplex.obj₀Equiv.symm 0))
        (InfinityCat.const_app_vertex (X := (Δ[1] : SSet.{u})) x (stdSimplex.obj₀Equiv.symm 0))
  · refine isColimitInFibre_of_isColimitCocone (ht _ _ (hTL h x hx)) ?_ ?_
    · rw [coneAt_app, hcG, Category.assoc, Category.assoc, hι, ← Category.assoc T, ← hΦ₁]
      have : lift (𝟙 L) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ▷ Δ[1] ≫ cylinderSwap L Δ[1] =
        ι₁ := by ext d ⟨l, t⟩ <;> rfl
      rw [reassoc_of% this, ι₁_comp_assoc, Category.assoc]
    · refine (congrArg (fun φ : Δ[1] ⟶ M => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hca).trans
        (Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋0⦌) (T.app _ x)) (hι t)).symm)
      refine congrArg (F.app _) (Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋0⦌) x) hΦ₁))
      exact congrArg (fun z => Φ.app (op ⦋0⦌) (z, stdSimplex.obj₀Equiv.symm 1))
        (InfinityCat.const_app_vertex (X := (Δ[1] : SSet.{u})) x (stdSimplex.obj₀Equiv.symm 1))
  · rw [diagram_comp_toDiagrams, hcG, hG₀, lift_whiskerRight_assoc, const_comp]
    exact hl l _ (hd _) (hdq _) (hΦc _)

end RefinedNotions
