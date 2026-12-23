/-
The product neighbourhood of a sheet in a sutured manifold.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Surface
import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSide
import Canon.KnotFloer.Proofs.Fibred.SlabFlows
import Canon.Lemmas.FactorizationHomology.IntervalSqueeze
import Canon.Lemmas.Manifold.ImmersionLift

/-!
# The tube of a sheet

Let the sutured manifold `M` be a copy of a piece.  Short orbits of a flow across a sheet of the
piece make up a product neighbourhood of the sheet in `M`.

## Main results

* `Links5.SuturedCut.exists_sheetTube`
-/

open scoped Manifold ContDiff
open Set Function Topology Sutured Canon Canon.Sutured

noncomputable section

namespace Links5.SuturedCut

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {oN : Manifold.Orientation (𝓡 3) N}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {P : Piece N} {φ : N → ℂ}

/-- **The tube of a sheet.**  A function that rises with the time on the orbits from a sheet, and
takes small values in the piece only there, makes these orbits a product neighbourhood. -/
theorem exists_sheetTube [ChartedSpace (EuclideanHalfSpace 2) (P.sheet φ)]
    (hS : P.IsSheetSurface φ) {e : M → N} (he : γ.IsSideCopy oN P.height P.sign e) {u : N → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) {Φ : ℝ → N → N} {X : N → EuclideanSpace ℝ (Fin 3)}
    (hΦ : IsFlowOf Φ X) {ρ : ℝ} (hρ : 0 < ρ) {O : Set N} (hO : IsOpen O)
    (hmove : ∀ x ∈ P.sheet φ, ∀ τ, |τ| < 2 * ρ → Φ τ x ∈ P.side ∩ O ∧ u (Φ τ x) = τ)
    (hback : ∀ z ∈ P.side ∩ O, |u z| < 2 * ρ ∧ Φ (-u z) z ∈ P.sheet φ)
    (hedge : ∀ x ∈ P.sheet φ, ∀ τ, |τ| < 2 * ρ → (P.height (Φ τ x) = 0 ↔ P.height x = 0)) :
    ∃ tube : P.sheet φ × ℝ → M, (∀ p, |p.2| ≤ 1 → e (tube p) = Φ (ρ * p.2) p.1) ∧
      ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ tube ∧ IsOpenEmbedding tube ∧
      (∀ p, Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) tube p)) ∧
      ∀ p, tube p ∈ (𝓡∂ 3).boundary M ↔ p.1 ∈ (𝓡∂ 2).boundary (P.sheet φ) := by
  have := hS.isManifold
  obtain ⟨θ, hθ, hθm, -, hθd, hθ2, hθ1⟩ := exists_shortenedLine
  have hθρ : ∀ t, |ρ * θ t| < 2 * ρ := fun t => by
    rw [abs_mul, abs_of_pos hρ, mul_comm]
    exact mul_lt_mul_of_pos_right (hθ2 t) hρ
  obtain ⟨c, hc, -, hcΦ⟩ := isOpenEmbedding_flowProduct hΦ hu.continuous hO (mul_pos two_pos hρ)
    hmove hback
  let η : M ≃ₜ P.side := he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr he.range_eq)
  have hη : ∀ x, (η x : N) = e x := fun _ => rfl
  let θ' : ℝ → Ioo (-1 : ℝ) 1 := fun t => ⟨θ t / 2, abs_lt.1 <| by
    rw [abs_div, abs_two]
    linarith [hθ2 t]⟩
  have hθ' : IsOpenEmbedding θ' := IsOpenEmbedding.of_comp θ' isOpen_Ioo.isOpenEmbedding_subtypeVal
    (IntervalSqueeze.isOpenEmbedding_of_strictMono (hθ.continuous.div_const 2) fun s t h =>
      div_lt_div_of_pos_right (hθm h) two_pos)
  let tube : P.sheet φ × ℝ → M := fun p => η.symm (c (p.1, θ' p.2))
  have htube : ∀ p, e (tube p) = Φ (ρ * θ p.2) p.1 := fun p => by
    rw [← hη, η.apply_symm_apply, hcΦ]
    exact congrArg (Φ · p.1) (by ring)
  have hopen : IsOpenEmbedding tube :=
    η.symm.isOpenEmbedding.comp (hc.comp (IsOpenEmbedding.id.prodMap hθ'))
  have hθs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t => ρ * θ t := (contDiff_const.mul hθ).contMDiff
  have hsmooth : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ tube :=
    Manifold.contMDiff_of_immersion_comp he.contMDiff he.injective_mfderiv
      (hΦ.contMDiff.comp ((hθs.comp contMDiff_snd).prodMk (hS.contMDiff_val.comp contMDiff_fst)))
      hopen.continuous htube
  refine ⟨tube, fun p hp => by rw [htube, hθ1 _ hp], hsmooth, hopen, fun p => ?_, fun p => ?_⟩
  · -- the orbits have a smooth left inverse
    let L : M → N × ℝ := fun x => (Φ (-u (e x)) (e x), u (e x))
    have hue := hu.comp he.contMDiff
    have hL : ContMDiff (𝓡∂ 3) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ L :=
      (hΦ.contMDiff.comp (hue.neg.prodMk he.contMDiff)).prodMk hue
    have hLt : L ∘ tube = Prod.map Subtype.val fun t => ρ * θ t := funext fun q => by
      have h := (hmove q.1 q.1.2 _ (hθρ q.2)).2
      simp only [L, comp_apply, htube, h, ← hΦ.map_add, neg_add_cancel, hΦ.map_zero]
      rfl
    have hinj : Injective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (L ∘ tube) p) := by
      rw [hLt, mfderiv_prodMap ((hS.contMDiff_val _).mdifferentiableAt (by simp))
        ((hθs _).mdifferentiableAt (by simp))]
      refine (hS.injective_mfderiv p.1).prodMap ?_
      have hd : HasDerivAt (fun t => ρ * θ t) (ρ * deriv θ p.2) p.2 :=
        ((hθ.differentiable (by simp) p.2).hasDerivAt).const_mul ρ
      rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
      exact fun a b hab => mul_right_cancel₀ (mul_ne_zero hρ.ne' (hθd p.2)) hab
    have hinj' : Injective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) tube p) := by
      rw [mfderiv_comp p ((hL _).mdifferentiableAt (by simp))
        ((hsmooth p).mdifferentiableAt (by simp))] at hinj
      exact fun a b hab =>
        hinj (congrArg (mfderiv (𝓡∂ 3) ((𝓡 3).prod 𝓘(ℝ, ℝ)) L (tube p)) hab)
    refine ⟨hinj', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (show EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) tube p).toLinearMap) (by simp)).1 hinj'⟩
  · have h : tube p ∈ (𝓡∂ 3).boundary M ↔ P.height (e (tube p)) = 0 :=
      ⟨fun h => he.image_boundary.subset (mem_image_of_mem e h), fun h => by
        obtain ⟨x, hx, hxe⟩ := he.image_boundary.superset h
        exact he.isEmbedding.injective hxe ▸ hx⟩
    rw [h, htube, hedge p.1 p.1.2 _ (hθρ p.2), hS.mem_boundary]

end Links5.SuturedCut

end
