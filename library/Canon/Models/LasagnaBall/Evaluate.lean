/-
The value of a filling of the unit ball.
-/
import Canon.Lasagna.SkeinModule
import Canon.Lemmas.Lasagna.DiagramReindex
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Models.LasagnaBall.IsotopyExtension
import Canon.Models.LasagnaBall.Transfer
import Canon.Lemmas.Lasagna.UnitBall.BallCongr
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# The value of a filling of the unit ball

The inclusion of the unit ball carries a labelled filling to a lasagna diagram, and the lasagna
algebra evaluates this diagram on the labels.  The value does not depend on the diagram chosen
and respects linearity, isotopy and insertion, so it is a map on the skein lasagna module.

## Main results

* `Lasagna.IsUnitBall.exists_evaluationMap`: the map on the skein lasagna module.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

variable {ι ι' : Type} {L : ι → SphereLink} {L' : ι' → SphereLink} {T : SphereLink}

variable {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {j : W → EuclideanSpace ℝ (Fin 4)} {bd : OrientedFramedLink (𝓡∂ 4) W}
  {K : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4))} [Finite ι] [Finite ι']

namespace IsUnitBall

/-- An isotopy carrying one filling to another gives a diffeomorphism carrying one diagram to
the other. -/
theorem isCarriedTo_of_isotopy (hj : IsUnitBall o j) (ψ : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W)
    (f : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4))
    (hf : ∀ x, f (j x) = j (ψ x)) {F : Filling o bd L} {F' : Filling o bd L'}
    {D : Diagram L T} {D' : Diagram L' T}
    (hD : IsImageUnder j F.ball F.surface D.ball D.surface)
    (hD' : IsImageUnder j F'.ball F'.surface D'.ball D'.surface) {e : ι ≃ ι'}
    {g : ι → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hG : IsCarriedTo ψ e g F.ball L F.surface F'.ball L' F'.surface) :
    IsCarriedTo f e g D.ball L D.surface D'.ball L' D'.surface := by
  have ht : ∀ v : TangentBundle (𝓡∂ 4) W,
      tangentMap (𝓡 4) (𝓡 4) f (tangentMap (𝓡∂ 4) (𝓡 4) j v) =
        tangentMap (𝓡∂ 4) (𝓡 4) j (tangentMap (𝓡∂ 4) (𝓡∂ 4) ψ v) := fun v => by
    rw [← tangentMap_comp_at v (f.mdifferentiable (by simp) _)
      (hj.contMDiff.mdifferentiableAt (by simp)),
      ← tangentMap_comp_at v (hj.contMDiff.mdifferentiableAt (by simp))
        (ψ.mdifferentiable (by simp) _)]
    congr 1
    exact funext hf
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hG
  refine ⟨?_, ?_, ?_, fun i => ?_, fun i p => ?_, h6, h7⟩
  · rw [← hD.2.1, ← hD'.2.1, ← h1, image_image, image_image]
    exact image_congr fun x _ => hf x
  · rw [← hD.2.2.1, ← hD'.2.2.1, ← h2, image_image, image_image]
    exact image_congr fun x _ => Prod.ext (ht x.1) (ht x.2)
  · rw [← hD.2.2.2, ← hD'.2.2.2, ← h3, image_image, image_image]
    exact image_congr fun x _ => ht x
  · have hi : ∀ {κ : Type} {b : κ → Ball o} {b' : κ → Ball (Manifold.Orientation.euclidean 4)},
        (∀ k, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
          (b' k).toFun p = j ((b k).toFun p)) → ∀ k, (b' k).image = j '' (b k).image :=
      fun hb k => (image_congr (hb k)).trans (image_comp j _ _)
    rw [hi hD.1, hi hD'.1, ← h4, image_image, image_image]
    exact image_congr fun x _ => hf x
  · show f ((D.ball i).toFun p) = (D'.ball (e i)).toFun (g i p)
    rw [hD.1 i p (sphere_subset_closedBall p.2),
      hD'.1 (e i) (g i p) (sphere_subset_closedBall (g i p).2), hf]
    exact congrArg j (h5 i p)

/-- The inclusion carries an insertion to an insertion. -/
theorem isInsertion_of_isImageUnder (hj : IsUnitBall o j) {κ : Type} [Finite κ]
    {L₂ : κ → SphereLink} {K₁ : SphereLink} {D₁ : Diagram L K₁}
    {F₂ : Filling o bd fun i : Option κ => i.elim K₁ L₂} {F : Filling o bd (Sum.elim L L₂)}
    {D₂ : Diagram (fun i : Option κ => i.elim K₁ L₂) T} {D : Diagram (Sum.elim L L₂) T}
    (hD₂ : IsImageUnder j F₂.ball F₂.surface D₂.ball D₂.surface)
    (hD : IsImageUnder j F.ball F.surface D.ball D.surface)
    (h : IsInsertion D₁ F₂.ball F₂.surface F.ball F.surface) :
    IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hsub : ∀ {p}, p ∈ D₁.surface.carrier → p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun hp => D₁.carrier_subset' hp
  have ht : ∀ v : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)), v.proj ∈ D₁.surface.carrier →
      tangentMap (𝓡 4) (𝓡 4) (D₂.ball none).toFun v =
        tangentMap (𝓡∂ 4) (𝓡 4) j (tangentMap (𝓡 4) (𝓡∂ 4) (F₂.ball none).toFun v) :=
    fun v hv => (tangentMap_eq_of_eqOn_closedBall (hD₂.1 none) (hsub hv)
      ((D₂.ball none).mdifferentiableAt_toFun (hsub hv))
      ((hj.contMDiff.mdifferentiableAt (by simp)).comp _
        ((F₂.ball none).mdifferentiableAt_toFun (hsub hv)))).trans
      (tangentMap_comp_at v (hj.contMDiff.mdifferentiableAt (by simp))
        ((F₂.ball none).mdifferentiableAt_toFun (hsub hv)))
  refine ⟨fun i p hp => ?_, fun k p hp => ?_, ?_, ?_, ?_⟩
  · have hq : (D₁.ball i).toFun p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      ball_subset_closedBall (D₁.image_subset' i (mem_image_of_mem _ hp))
    rw [hD.1 _ p hp, h1 i p hp, hD₂.1 none _ hq]
  · rw [hD.1 _ p hp, h2 k p hp, hD₂.1 (some k) p hp]
  · rw [← hD.2.1, h3, image_union, hD₂.2.1, image_image]
    exact congrArg₂ (· ∪ ·) rfl (image_congr fun p hp => (hD₂.1 none p (hsub hp)).symm)
  · rw [← hD.2.2.1, h4, image_union, hD₂.2.2.1, image_image]
    exact congrArg₂ (· ∪ ·) rfl (image_congr fun p hp =>
      (Prod.ext (ht p.1 (D₁.surface.proj_mem_carrier_of_mem_frames hp).1)
        (ht p.2 (D₁.surface.proj_mem_carrier_of_mem_frames hp).2)).symm)
  · rw [← hD.2.2.2, h5, image_union, hD₂.2.2.2, image_image]
    exact congrArg₂ (· ∪ ·) rfl
      (image_congr fun p hp => (ht p (D₁.surface.proj_mem_carrier_of_mem_normal hp)).symm)

variable {R : Type w} [CommRing R] {N : ℕ}

/-- **The value of a filling.**  There is a linear map on the skein lasagna module of the unit
ball which sends the class of a labelled filling to the value of any diagram which is its image
under the inclusion. -/
theorem exists_evaluationMap (hj : IsUnitBall o j) (hbd : bd.IsMappedTo j K)
    (hT : T.IsMappedTo (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4))) K) (A : Theory.{v} R N) :
    ∃ Ψ : SkeinModule A o bd →ₗ[R] ⨁ p, A.space T p,
      ∀ {n : ℕ} {Ls : Fin n → SphereLink} (G : Filling o bd Ls) (D : Diagram Ls T),
        IsImageUnder j G.ball G.surface D.ball D.surface →
          ∀ (d : Fin n → ℤ × ℤ) (v : ∀ i, A.space (Ls i) (d i)),
            Ψ (SkeinModule.mk ⟨n, Ls, G, d, v⟩) =
              DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  choose DG hDG using fun F : LabelledFilling A o bd => hj.exists_diagram hbd hT F.filling
  let val : LabelledFilling A o bd → ⨁ p, A.space T p := fun F =>
    DirectSum.of (fun p => A.space T p) ((DG F).surface.degree N F.labelDegree)
      (A.evaluate (DG F) F.labelDegree F.label)
  have hval : ∀ (F : LabelledFilling A o bd) (D : Diagram F.link T),
      IsImageUnder j F.filling.ball F.filling.surface D.ball D.surface →
        val F = DirectSum.of (fun p => A.space T p) (D.surface.degree N F.labelDegree)
          (A.evaluate D F.labelDegree F.label) := fun F D h => by
    obtain ⟨hb, hc, hfr, hn⟩ := hDG F
    exact A.of_evaluate_eq_of_eqOn D (DG F) (fun i p hp => (hb i p hp).trans (h.1 i p hp).symm)
      (h.2.1.symm.trans hc) (h.2.2.1.symm.trans hfr) (h.2.2.2.symm.trans hn) _ _
  let V := Finsupp.linearCombination R val
  have hof : ∀ {κ : Type} [Fintype κ] [LinearOrder κ] {Lκ : κ → SphereLink} (F : Filling o bd Lκ)
      (D : Diagram Lκ T) (d : κ → ℤ × ℤ) (v : ∀ i, A.space (Lκ i) (d i)),
      IsImageUnder j F.ball F.surface D.ball D.surface →
        val (LabelledFilling.ofFilling F d v) =
          DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
    intro κ _ _ Lκ F D d v h
    rw [hval (LabelledFilling.ofFilling F d v) (D.reindex (monoEquivOfFin κ rfl).toEquiv)
      ⟨fun i => h.1 _, h.2.1, h.2.2.1, h.2.2.2⟩]
    exact A.of_evaluate_reindex D (monoEquivOfFin κ rfl).toEquiv (monoEquivOfFin κ rfl).strictMono d v
  have hker : Submodule.span R
      (linearityRelators A o bd ∪ isotopyRelators A o bd ∪ evaluationRelators A o bd) ≤
        LinearMap.ker V := by
    rw [Submodule.span_le]
    rintro r ((hr | hr) | hr)
    · obtain ⟨n, Ls, F, d, v, i, a, b, x, y, rfl⟩ := hr
      obtain ⟨D, hD⟩ := hj.exists_diagram hbd hT F
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, sub_eq_zero]
      simp only [V, Finsupp.linearCombination_single, one_smul]
      rw [hval _ D hD, hval _ D hD, hval _ D hD, MultilinearMap.map_update_add,
        MultilinearMap.map_update_smul, MultilinearMap.map_update_smul, ← DirectSum.lof_eq_of R,
        map_add, map_smul, map_smul]
      rfl
    · obtain ⟨F, F', ψ, e, g, hψ, h0, hfix, hG, hlab, rfl⟩ := hr
      obtain ⟨f, hf, hfs, hfb, hfo⟩ := hj.exists_diffeomorph_extending ψ hψ h0 hfix
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul, sub_eq_zero]
      simp only [V, Finsupp.linearCombination_single, one_smul]
      have key := A.of_evaluate_eq_of_isCarriedTo (DG F) (DG F')
        (hj.isCarriedTo_of_isotopy (ψ 1) f hf (hDG F) (hDG F') hG) hfo hfb hfs hlab
      rw [show val F' = _ from key, smul_smul, koszulSign_mul_self, one_smul]
    · obtain ⟨n₁, n₂, L₁, L₂, K₁, D₁, F₂, F, d₁, d₂, v₁, v₂, hins, rfl⟩ := hr
      obtain ⟨D, hD⟩ := hj.exists_diagram hbd hT F
      obtain ⟨D₂, hD₂⟩ := hj.exists_diagram hbd hT F₂
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
      simp only [V, Finsupp.linearCombination_single, one_smul]
      letI := sumOrder (Fin n₁) (Fin n₂)
      letI := optionOrder (Fin n₂)
      rw [hof F D _ _ hD, hof F₂ D₂ _ _ hD₂]
      convert A.evaluate_comp' D₁ D₂ D (hj.isInsertion_of_isImageUnder hD₂ hD hins) d₁ d₂ v₁ v₂
        using 4
      all_goals
        rename_i i
        cases i <;> rfl
  refine ⟨Submodule.liftQ _ V hker, fun {n Ls} G D h d v => ?_⟩
  refine Eq.trans ?_ (hval ⟨n, Ls, G, d, v⟩ D h)
  exact (Finsupp.linearCombination_single R _ _).trans (one_smul R _)

end IsUnitBall

end Lasagna

end
