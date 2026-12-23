import Canon.Other.Proofs.Knot.Framed.Basic

/-!
# Isotopy of framed links is an equivalence

Reflexivity, symmetry, transitivity, and the underlying isotopy of links.
-/

noncomputable section

open scoped ContDiff

namespace Canon

namespace SpatialFramedLink

lemma IsIsotopic.toLink {F G : SpatialFramedLink} (h : F.IsIsotopic G) :
    F.toLink.IsIsotopic G.toLink := by
  obtain ⟨e, ψ, g, H, -⟩ := h
  exact ⟨e, ψ, g, H⟩

lemma isIsotopic_refl (F : SpatialFramedLink) : F.IsIsotopic F :=
  ⟨Equiv.refl _, .refl, fun _ => .id, fun _ _ => rfl, fun i => by
    simpa [AmbientIsotopy.refl, CircleReparam.id] using (F.isFraming i).homotopic_refl⟩

/-- An isotopy with a given matching of the components is undone with the inverse matching. -/
lemma IsIsotopicVia.symm {F G : SpatialFramedLink}
    {e : Fin F.numComponents ≃ Fin G.numComponents} (hFG : F.IsIsotopicVia G e) :
    G.IsIsotopicVia F e.symm := by
  obtain ⟨ψ, h, H, K⟩ := hFG
  have hψ : ContDiff ℝ ∞ (ψ.toFun 1) := ψ.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hψ' : ContDiff ℝ ∞ (ψ.invFun 1) := ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨ψ.symm, fun j => (h (e.symm j)).symm, fun j t => ?_, fun j => ?_⟩
  · obtain ⟨i, rfl⟩ := e.surjective j
    rw [← (h i).toFun_symm t, ← H i]
    simp [AmbientIsotopy.symm, ψ.left_inv, CircleReparam.symm, CircleReparam.toFun_symm]
  · obtain ⟨i, rfl⟩ := e.surjective j
    simp only [Equiv.symm_apply_apply]
    have h1 := ((K i).symm.map hψ' hψ (ψ.right_inv 1) ((G.smooth (e i)).comp (h i).smooth)
      (fun t => by simp [(h i).map_add_one, G.periodic (e i) _])).comp (h := (h i).symm.toFun)
      (h i).symm.smooth
      (fun t => ⟨1, by simp [(h i).symm.map_add_one]⟩)
      (hψ'.comp ((G.smooth (e i)).comp (h i).smooth))
    have hid : ∀ x y, fderiv ℝ (ψ.invFun 1) (ψ.toFun 1 x) (fderiv ℝ (ψ.toFun 1) x y) = y :=
      fun x y => by
        have h2 := (hψ'.differentiable (by simp) _).hasFDerivAt.comp x
          (hψ.differentiable (by simp) x).hasFDerivAt
        rw [show ψ.invFun 1 ∘ ψ.toFun 1 = id from funext (ψ.left_inv 1)] at h2
        exact DFunLike.congr_fun (h2.unique (hasFDerivAt_id _)) y
    simp only [Function.comp_apply, ← H, ψ.left_inv, hid] at h1
    simp only [H, CircleReparam.symm, CircleReparam.toFun_symm] at h1
    exact h1

lemma IsIsotopic.symm {F G : SpatialFramedLink} (hFG : F.IsIsotopic G) : G.IsIsotopic F :=
  let ⟨_, h⟩ := hFG
  ⟨_, h.symm⟩

lemma IsIsotopicVia.trans {F G K : SpatialFramedLink}
    {e : Fin F.numComponents ≃ Fin G.numComponents}
    {e' : Fin G.numComponents ≃ Fin K.numComponents} (h₁ : F.IsIsotopicVia G e)
    (h₂ : G.IsIsotopicVia K e') : F.IsIsotopicVia K (e.trans e') := by
  obtain ⟨φ, g, P, Q⟩ := h₁
  obtain ⟨ψ, h, R, S⟩ := h₂
  have hφ : ContDiff ℝ ∞ (φ.toFun 1) := φ.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hψ : ContDiff ℝ ∞ (ψ.toFun 1) := ψ.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hψ' : ContDiff ℝ ∞ (ψ.invFun 1) := ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨φ.trans ψ, fun i => (g i).trans (h (e i)), fun i t => ?_, fun i => ?_⟩
  · show ψ.toFun 1 (φ.toFun 1 (F.curve i t)) = _
    rw [P, R]
    rfl
  · have h1 := (Q i).map hψ hψ' (ψ.left_inv 1) ((G.smooth (e i)).comp (g i).smooth)
      (fun t => by simp [(g i).map_add_one, G.periodic (e i) _])
    have h2 := (S (e i)).comp (g i).smooth
      (fun t => ⟨1, by simp [(g i).map_add_one]⟩) ((K.smooth _).comp (h (e i)).smooth)
    have hc : ∀ x y, fderiv ℝ ((φ.trans ψ).toFun 1) x y =
        fderiv ℝ (ψ.toFun 1) (φ.toFun 1 x) (fderiv ℝ (φ.toFun 1) x y) := fun x y =>
      DFunLike.congr_fun ((hψ.differentiable (by simp) _).hasFDerivAt.comp x
        (hφ.differentiable (by simp) x).hasFDerivAt).fderiv y
    simp only [Function.comp_apply, R] at h1 h2
    simp only [hc, P]
    exact h1.trans h2

lemma IsIsotopic.trans {F G K : SpatialFramedLink} (h₁ : F.IsIsotopic G) (h₂ : G.IsIsotopic K) :
    F.IsIsotopic K :=
  let ⟨_, h₁⟩ := h₁
  let ⟨_, h₂⟩ := h₂
  ⟨_, IsIsotopicVia.trans h₁ h₂⟩

/-- An isotopy of the underlying link carries a framed link to a framed link on the image. -/
lemma exists_isIsotopic_toLink_eq (F : SpatialFramedLink) {L : Link}
    (h : F.toLink.IsIsotopic L) : ∃ G : SpatialFramedLink, G.toLink = L ∧ F.IsIsotopic G := by
  obtain ⟨e, ψ, g, H⟩ := h
  have hψ : ContDiff ℝ ∞ (ψ.toFun 1) := ψ.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hψ' : ContDiff ℝ ∞ (ψ.invFun 1) := ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
  let v : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3) := fun j t =>
    fderiv ℝ (ψ.toFun 1) (F.curve (e.symm j) ((g (e.symm j)).symm.toFun t))
      (F.framing (e.symm j) ((g (e.symm j)).symm.toFun t))
  have hv : ∀ j, IsFraming (L.curve j) (v j) := fun j => by
    obtain ⟨i, rfl⟩ := e.surjective j
    have h1 := ((F.isFraming i).map hψ hψ' (ψ.left_inv 1) (F.smooth i) (F.periodic i)).comp
      (h := (g i).symm.toFun) (g i).symm.smooth
      (fun t => ⟨1, by simp [(g i).symm.map_add_one]⟩) (hψ.comp (F.smooth i))
    simpa [v, H, CircleReparam.symm, CircleReparam.toFun_symm] using h1
  refine ⟨⟨L, v, hv⟩, rfl, e, ψ, g, H, fun i => ?_⟩
  have hid : ∀ t, (g i).symm.toFun ((g i).toFun t) = t := fun t => by
    simp [CircleReparam.symm, CircleReparam.toOrderIso]
  have hi : (fun t => v (e i) ((g i).toFun t)) =
      fun t => fderiv ℝ (ψ.toFun 1) (F.curve i t) (F.framing i t) := funext fun t => by
    simp [v, hid]
  show AreFramingsHomotopic _ _ fun t => v (e i) ((g i).toFun t)
  rw [hi]
  have h1 := ((F.isFraming i).map hψ hψ' (ψ.left_inv 1) (F.smooth i) (F.periodic i)).homotopic_refl
  simpa [H] using h1

end SpatialFramedLink

end Canon
