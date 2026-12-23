/-
Vertically framed knots off the wall of a cut.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.VerticalWebs
import Canon.Lemmas.Skein.Cut.WallCut
import Canon.Lemmas.Skein.SLnCut.LiftsDrawing
import Canon.Lemmas.Skein.SLnCut.ModelCurve
import Canon.Lemmas.Skein.SLnCut.Transverse
import Canon.QuantumTrace.SLn.Monodromy

/-!
# Generic loops under immersions and knots off the wall of a cut

An immersion which is injective on a loop keeps generic loops and their double points.  A
vertically framed knot off the wall of a cut map has exactly one lift, the vertically framed knot
with the same heights over the lifted loop.

## Main statements

* `Surface.isGenericLoop_comp_iff`: immersions injective on the loop keep generic loops.
* `Surface.ncard_doublePoints_comp`: they keep the number of double points.
* `Skein.IsCutMap.lifts_verticalKnot`: the one lift of a knot off the wall.
* `Skein.IsCutMap.exists_lift_loop`: the lifted loop.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Surface

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N] {φ : C(M, N)}
  {α : C(AddCircle (1 : ℝ), M)}

/-- **An immersion which is injective on a loop keeps generic loops.**  The loop and its image are
generic together. -/
theorem isGenericLoop_comp_iff (hφ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ φ)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x))
    (hα : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun s : ℝ => α (s : AddCircle (1 : ℝ)))
    (hinj : InjOn φ (range α)) :
    IsGenericLoop (𝓡∂ 2) (φ.comp α) ↔ IsGenericLoop (𝓡∂ 2) α := by
  let d (x : M) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x
  have hd' : ∀ x, Injective (d x) := hd
  have hvel : ∀ s : ℝ, loopVelocity (𝓡∂ 2) (φ.comp α) s =
      d (α (s : AddCircle (1 : ℝ))) (loopVelocity (𝓡∂ 2) α s) := fun s => by
    have h2 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) s (hφ.mdifferentiableAt (by simp))
      (hα.mdifferentiableAt (by simp) :
        MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s : ℝ => α (s : AddCircle (1 : ℝ))) s)
    exact congr($h2 (1 : ℝ))
  have heq : ∀ {a b}, φ.comp α a = φ.comp α b ↔ α a = α b := fun {a b} =>
    ⟨fun e => hinj (mem_range_self a) (mem_range_self b) e, fun e => congrArg φ e⟩
  have hind : ∀ s t : ℝ, α (s : AddCircle (1 : ℝ)) = α (t : AddCircle (1 : ℝ)) →
      (LinearIndependent ℝ ![loopVelocity (𝓡∂ 2) (φ.comp α) s,
        loopVelocity (𝓡∂ 2) (φ.comp α) t] ↔
      LinearIndependent ℝ ![loopVelocity (𝓡∂ 2) α s, loopVelocity (𝓡∂ 2) α t]) := by
    intro s t e
    rw [hvel, hvel, ← e,
      show ![d (α (s : AddCircle (1 : ℝ))) (loopVelocity (𝓡∂ 2) α s),
          d (α (s : AddCircle (1 : ℝ))) (loopVelocity (𝓡∂ 2) α t)] =
        (d (α (s : AddCircle (1 : ℝ)))).toLinearMap ∘
          ![loopVelocity (𝓡∂ 2) α s, loopVelocity (𝓡∂ 2) α t] from
        funext fun i => by fin_cases i <;> rfl]
    exact (d (α (s : AddCircle (1 : ℝ)))).toLinearMap.linearIndependent_iff
      (LinearMap.ker_eq_bot.2 (hd' _))
  constructor
  · rintro ⟨-, hreg, htriple, hli⟩
    exact ⟨hα, fun t h0 => hreg t (by rw [hvel, h0, map_zero]),
      fun a b c e e' => htriple a b c (heq.2 e) (heq.2 e'),
      fun s t hne e => (hind s t e).1 (hli s t hne (heq.2 e))⟩
  · rintro ⟨-, hreg, htriple, hli⟩
    exact ⟨hφ.comp hα, fun t h0 => hreg t (hd' _ (by rw [← hvel, map_zero]; exact h0)),
      fun a b c e e' => htriple a b c (heq.1 e) (heq.1 e'),
      fun s t hne e => (hind s t (heq.1 e)).2 (hli s t hne (heq.1 e))⟩

omit [ChartedSpace (EuclideanHalfSpace 2) M] [ChartedSpace (EuclideanHalfSpace 2) N] in
/-- A map which is injective on a loop keeps the number of its double points. -/
theorem ncard_doublePoints_comp (hinj : InjOn φ (range α)) :
    {p | ∃ a b, a ≠ b ∧ φ.comp α a = p ∧ φ.comp α b = p}.ncard =
      {p | ∃ a b, a ≠ b ∧ α a = p ∧ α b = p}.ncard := by
  have hsub : {p | ∃ a b, a ≠ b ∧ α a = p ∧ α b = p} ⊆ range α := by
    rintro p ⟨a, -, -, ha, -⟩
    exact ⟨a, ha⟩
  rw [← InjOn.ncard_image (hinj.mono hsub)]
  congr 1
  ext p
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    exact ⟨α a, ⟨a, b, hab, rfl,
      (hinj (mem_range_self b) (mem_range_self a) (hb.trans ha.symm))⟩, ha⟩
  · rintro ⟨q, ⟨a, b, hab, rfl, hb⟩, rfl⟩
    exact ⟨a, b, hab, rfl, congrArg φ hb⟩

end Surface

namespace Skein.IsCutMap

universe u

variable {S S₀ : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] {pr : S₀ → S} {A : Set S} {n : ℕ}

/-- A loop of the interior off the wall lifts to a loop of the interior. -/
theorem exists_lift_loop (hj : IsCutMap pr A) {α : C(AddCircle (1 : ℝ), S)}
    (hα : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun s : ℝ => α (s : AddCircle (1 : ℝ)))
    (hint : ∀ s, α s ∈ (𝓡∂ 2).interior S) (hA : ∀ s, α s ∉ A) :
    ∃ α' : C(AddCircle (1 : ℝ), S₀), (∀ s, pr (α' s) = α s) ∧
      (∀ s, α' s ∈ (𝓡∂ 2).interior S₀) ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun s : ℝ => α' (s : AddCircle (1 : ℝ)) := by
  obtain ⟨g, hg, -, hjg, hgb⟩ := hj.exists_section
  refine ⟨⟨g ∘ α, hg.continuousOn.comp_continuous α.continuous hA⟩, fun s => hjg _ (hA s),
    fun s => ?_, hg.comp_contMDiff hα fun s => hA _⟩
  have h := hint s
  rw [← (𝓡∂ 2).compl_boundary] at h ⊢
  exact fun hb => h ((hgb _ (hA s)).1 hb)

/-- **The lift of a vertically framed knot off the wall.**  The knot over the image of a loop
which stays off the wall is transverse to the wall and its only lift is the knot with the same
heights over the loop. -/
theorem lifts_verticalKnot (hj : IsCutMap pr A) {γ : ℝ → S₀}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (hint : ∀ s, γ s ∈ (𝓡∂ 2).interior S₀)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hp : IsWebParam n (fun _ : Fin 1 => verticalCurve (𝓡∂ 2) (pr ∘ γ) η)
      (Fin.elim0 : Fin 0 → _))
    {W : FramedWeb (𝓡∂ 2) S n}
    (hfr : W.frames =
      webFrames (fun _ : Fin 1 => verticalCurve (𝓡∂ 2) (pr ∘ γ) η) (Fin.elim0 : Fin 0 → _))
    (hv : W.vertices = ∅) (hst : ∀ k, W.states k = ∅)
    {U : FramedWeb (𝓡∂ 2) S₀ n}
    (hUfr : U.frames =
      webFrames (fun _ : Fin 1 => verticalCurve (𝓡∂ 2) γ η) (Fin.elim0 : Fin 0 → _))
    (hUv : U.vertices = ∅) (hUst : ∀ k, U.states k = ∅) :
    W.IsTransverse A ∧ W.lifts pr = {U} := by
  have hA : ∀ s, pr (γ s) ∉ A := fun s hs => by
    have hb := ((hj.mem_wall_iff _).1 hs).1
    have h := hint s
    rw [← (𝓡∂ 2).compl_boundary] at h
    exact h hb
  have hcar : ∀ p ∈ W.carrier, p.1 ∉ A := fun p hp' => by
    obtain ⟨⟨-, s, rfl⟩⟩ | ⟨⟨j, -⟩⟩ := (FramedWeb.mem_carrier_iff_of_frames_eq hfr).1 hp'
    · exact hA s
    · exact j.elim0
  refine ⟨⟨1, 0, _, _, Fin.elim0, hp, hfr, by rw [hv, webVertices_elim0],
    funext fun k => (hst k).trans (webStates_elim0 k).symm,
    ⟨fun x => x.1.elim0, fun _ s hs => absurd hs (hA s), fun j => j.elim0,
      fun p hp' q _ hpA _ _ _ => absurd hpA
        (hcar p (by rw [FramedWeb.carrier, hfr]; exact hp'))⟩⟩, ?_⟩
  -- the frames over the knot
  have hsm : ContMDiff 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ fun r =>
      (verticalCurve (𝓡∂ 2) γ η r).proj := hγ.prodMk hη.contMDiff
  have hpm : ∀ p, MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) p :=
    fun p => ((hj.contMDiff.prodMap (contMDiff_id (n := ∞))).mdifferentiableAt (by simp))
  have hcurve : (fun r => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map pr (id : ℝ → ℝ)) (verticalCurve (𝓡∂ 2) γ η r)) =
      verticalCurve (𝓡∂ 2) (pr ∘ γ) η := funext fun r =>
    tangentBundle_ext rfl (hj.mfderiv_prodMap_vertical (γ r, η r) 1)
  have hframes : tangentPairMap (Prod.map pr (id : ℝ → ℝ)) ⁻¹' W.frames = U.frames := by
    rw [hfr, hUfr]
    simp only [webFrames, iUnion_of_empty, union_empty, iUnion_const]
    rw [← hcurve, framedPoints_mapCurve (fun r _ => hpm _)
      (fun r _ => (hsm.mdifferentiable (by simp) r).mdifferentiableWithinAt)
      uniqueMDiffOn_univ]
    ext x
    refine ⟨fun ⟨z, hz, hzx⟩ => ?_, fun hx => mem_image_of_mem _ hx⟩
    obtain ⟨r, -, α, β, δ, -, -, hzr⟩ := id hz
    obtain ⟨p, v, w⟩ := x
    obtain ⟨q, v', w'⟩ := z
    obtain rfl : q = (γ r, η r) := congrArg Sigma.fst hzr
    have h1 : Prod.map pr (id : ℝ → ℝ) (γ r, η r) = Prod.map pr id p := congrArg Sigma.fst hzx
    obtain rfl : (γ r, η r) = p := Prod.ext (hj.eq_of_notMem_wall (congrArg Prod.fst h1) (hA r))
      (congrArg Prod.snd h1 :)
    rwa [← tangentPairMap_injective (hj.bijective_mfderiv_prodMap _).1 hzx]
  have hUb : ∀ (V : FramedWeb (𝓡∂ 2) S₀ n), V.frames = U.frames → ∀ k p, p ∉ V.states k := by
    intro V hV k p hpk
    have h := V.states_subset hpk
    obtain ⟨⟨-, s, rfl⟩⟩ | ⟨⟨j, -⟩⟩ :=
      (FramedWeb.mem_carrier_iff_of_frames_eq (hV.trans hUfr)).1 h.1
    · have h' := hint s
      rw [← (𝓡∂ 2).compl_boundary] at h'
      exact h' h.2
    · exact j.elim0
  ext V
  constructor
  · rintro ⟨hVf, hVv, -, -⟩
    refine mem_singleton_iff.2 (FramedWeb.ext (hVf.trans hframes) ?_ (funext fun k => ?_))
    · rw [hVv, hv, hUv, preimage_empty]
    · rw [hUst, eq_empty_iff_forall_notMem]
      exact hUb V (hVf.trans hframes) k
  · rintro rfl
    refine ⟨hframes.symm, by rw [hv, hUv, preimage_empty], fun k p _ => ?_, fun k x y h _ => ?_⟩
    · simp [hst, hUst]
    · simp [hUst]

end Skein.IsCutMap
