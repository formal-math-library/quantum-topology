import Canon.Lemmas.ClassicalLanglands.Connection.FrameDerivative

/-!
# Transition maps of iterated pullbacks in a square

The canonical maps between the pullbacks of a module along factorisations compose compatibly: the
two ways round a commutative square over the base of the module agree on sections.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pushApp_transitionHom_comp`: composites.
* `AlgebraicGeometry.Scheme.Modules.pushApp_transitionHom_square`: the two ways round agree.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Y₁ Y₂ W Z : Scheme.{u}}

/-- Pulling a function back along the two descriptions of a composite. -/
theorem app_app_of_comp {u : Y₁ ⟶ W} {a : X ⟶ Y₁} {w : X ⟶ W} (hw : a ≫ u = w) (O : W.Opens)
    (hle : a ⁻¹ᵁ (u ⁻¹ᵁ O) ≤ w ⁻¹ᵁ O) (r : Γ(W, O)) :
    a.app _ (u.app O r) = X.presheaf.map (homOfLE hle).op (w.app O r) := by
  subst hw
  exact (ConcreteCategory.congr_hom (X.presheaf.map_id _) _).symm

/-- Semilinear maps over the two sides of a triangle agree if they agree on local generators. -/
theorem pushApp_pushApp_eq {N : W.Modules} {N₁ : Y₁.Modules} {N₂ : X.Modules} {u : Y₁ ⟶ W}
    {a : X ⟶ Y₁} {w : X ⟶ W} (hw : a ≫ u = w) (φ : N ⟶ (pushforward u).obj N₁)
    (ψ : N₁ ⟶ (pushforward a).obj N₂) (χ : N ⟶ (pushforward w).obj N₂) (O : W.Opens)
    (hle : a ⁻¹ᵁ (u ⁻¹ᵁ O) ≤ w ⁻¹ᵁ O)
    (h : ∀ y ∈ O, ∃ (V : W.Opens) (_ : y ∈ V) (_ : V ≤ O) (e : Γ(N, V)),
      (∀ t : Γ(N, V), ∃ r : Γ(W, V), r • e = t) ∧ ∀ hV : a ⁻¹ᵁ (u ⁻¹ᵁ V) ≤ w ⁻¹ᵁ V,
        pushApp a ψ _ (pushApp u φ V e) = N₂.res hV (pushApp w χ V e))
    (s : Γ(N, O)) : pushApp a ψ _ (pushApp u φ O s) = N₂.res hle (pushApp w χ O s) := by
  choose! V hyV hVO e he h using h
  refine eq_of_forall_res_eq (fun y : O => a ⁻¹ᵁ (u ⁻¹ᵁ V y)) (fun y => a.preimage_mono
    (u.preimage_mono (hVO y y.2))) (fun x hx => Opens.mem_iSup.2 ⟨⟨_, hx⟩, hyV _ hx⟩) fun y => ?_
  obtain ⟨r, hr⟩ := he y y.2 (N.res (hVO y y.2) s)
  have hV : a ⁻¹ᵁ (u ⁻¹ᵁ V y) ≤ w ⁻¹ᵁ V y := fun z hz => hw ▸ hz
  rw [res_app_pushforward a ψ (u.preimage_mono (hVO y y.2)), res_app_pushforward u φ (hVO y y.2),
    res_res, ← res_res (w.preimage_mono (hVO y y.2)) hV, res_app_pushforward w χ (hVO y y.2), ← hr,
    app_smul_pushforward, app_smul_pushforward, app_smul_pushforward, res_smul, h y y.2 hV,
    app_app_of_comp hw _ hV r]

/-- **Two transition maps compose to the transition map of the composite.** -/
theorem pushApp_transitionHom_comp (M : Z.Modules) (hM : M.IsInvertible) {m : W ⟶ Z}
    {u : Y₁ ⟶ W} {n : Y₁ ⟶ Z} (hu : u ≫ m = n) {a : X ⟶ Y₁} {e₀ : X ⟶ Z} (h₁ : a ≫ n = e₀)
    {w : X ⟶ W} (hw : a ≫ u = w) (h' : w ≫ m = e₀) (O : W.Opens)
    (hle : a ⁻¹ᵁ (u ⁻¹ᵁ O) ≤ w ⁻¹ᵁ O) (s : Γ((pullback m).obj M, O)) :
    pushApp a (transitionHom h₁ M) _ (pushApp u (transitionHom hu M) O s) =
      ((pullback e₀).obj M).res hle (pushApp w (transitionHom h' M) O s) := by
  have hφ := @pushApp_transitionHom_res _ _ _ _ _ _ hu M
  have hψ := @pushApp_transitionHom_res _ _ _ _ _ _ h₁ M
  have hχ := @pushApp_transitionHom_res _ _ _ _ _ _ h' M
  generalize transitionHom hu M = φ, transitionHom h₁ M = ψ, transitionHom h' M = χ at hφ hψ hχ ⊢
  as_aux_lemma =>
    refine pushApp_pushApp_eq hw φ ψ χ O hle (fun y hy => ?_) s
    obtain ⟨U, hU, e, he⟩ := hM.exists_isGenerator (m y)
    refine ⟨O ⊓ m ⁻¹ᵁ U, ⟨hy, hU⟩, inf_le_left, _,
      (he.pullbackSection m hM.isQuasicoherent _ inf_le_right).2, fun hV => ?_⟩
    have hn : u ⁻¹ᵁ (O ⊓ m ⁻¹ᵁ U) ≤ n ⁻¹ᵁ U := fun z hz => hu ▸ hz.2
    have he₁ : a ⁻¹ᵁ (u ⁻¹ᵁ (O ⊓ m ⁻¹ᵁ U)) ≤ e₀ ⁻¹ᵁ U := fun z hz => h₁ ▸ hn hz
    have he₂ : w ⁻¹ᵁ (O ⊓ m ⁻¹ᵁ U) ≤ e₀ ⁻¹ᵁ U := fun z hz => h' ▸ hz.2
    rw [hφ inf_le_right (hu ▸ le_rfl) hn, hψ hn (h₁ ▸ le_rfl) he₁,
      hχ inf_le_right (h' ▸ le_rfl) he₂, res_res]

/-- **The two ways round a square agree.** -/
theorem pushApp_transitionHom_square (M : Z.Modules) (hM : M.IsInvertible) {m : W ⟶ Z}
    {u : Y₁ ⟶ W} {n₁ : Y₁ ⟶ Z} (hu : u ≫ m = n₁) {v : Y₂ ⟶ W} {n₂ : Y₂ ⟶ Z} (hv : v ≫ m = n₂)
    {a₁ : X ⟶ Y₁} {a₂ : X ⟶ Y₂} {e₀ : X ⟶ Z} (h₁ : a₁ ≫ n₁ = e₀) (h₂ : a₂ ≫ n₂ = e₀)
    (hsq : a₁ ≫ u = a₂ ≫ v) (O : W.Opens) (hle : a₁ ⁻¹ᵁ (u ⁻¹ᵁ O) ≤ a₂ ⁻¹ᵁ (v ⁻¹ᵁ O))
    (s : Γ((pullback m).obj M, O)) :
    pushApp a₁ (transitionHom h₁ M) _ (pushApp u (transitionHom hu M) O s) =
      ((pullback e₀).obj M).res hle
        (pushApp a₂ (transitionHom h₂ M) _ (pushApp v (transitionHom hv M) O s)) := by
  have h' : (a₁ ≫ u) ≫ m = e₀ := by rw [Category.assoc, hu, h₁]
  rw [pushApp_transitionHom_comp M hM hu h₁ rfl h' O le_rfl s,
    pushApp_transitionHom_comp M hM hv h₂ hsq.symm h' O (fun z hz => by rw [hsq]; exact hz) s,
    res_res]

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

end
