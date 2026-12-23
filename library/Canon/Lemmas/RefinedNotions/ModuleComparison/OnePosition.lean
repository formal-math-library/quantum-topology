import Canon.Lemmas.InfinityCat.Segal.UnderlyingCriterion

/-!
# Equivalences on the fibres over all positions

## Main results

* `RefinedNotions.areNaturallyEquivalent_fibreMap_of_edge`: a map over the nerve of a category
  commutes with the functors associated to `f` if it keeps the coCartesian edges over `f`.
* `RefinedNotions.isEquivalence_fibreMap_of_rho`: a map of symmetric monoidal infinity-categories
  that keeps the coCartesian edges over the maps `ρ^i` is an equivalence on every fibre if it is
  one on the underlying infinity-categories.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat

namespace RefinedNotions

/-- A map over the nerve of a category that keeps the coCartesian edges over one edge commutes with
the functors associated to that edge, up to natural equivalence. -/
theorem areNaturallyEquivalent_fibreMap_of_edge {D : Type u} [Category.{v} D]
    {X Y : SSet.{max u v}} {p : X ⟶ nerve D} {q : Y ⟶ nerve D} (hq : IsCoCartesianFibration q)
    {F : X ⟶ Y} (hF : F ≫ q = p) {s t : (nerve D) _⦋0⦌} {f : Edge s t}
    (hf : ∀ e : X _⦋1⦌, p.app _ e = f.edge → IsCoCartesianEdge p e →
      IsCoCartesianEdge q (F.app _ e))
    {G : (fibre p s : SSet.{max u v}) ⟶ fibre p t} (hG : IsAssociatedFunctor p f G)
    {G' : (fibre q s : SSet.{max u v}) ⟶ fibre q t} (hG' : IsAssociatedFunctor q f G') :
    AreNaturallyEquivalent (fibreMap F hF s ≫ G') (G ≫ fibreMap F hF t) := by
  obtain ⟨h, ⟨hp', hc⟩, h₀, h₁⟩ := hG
  obtain ⟨h', ⟨hq', hc'⟩, h₀', h₁'⟩ := hG'
  have hFι : ∀ v, fibreMap F hF v ≫ (fibre q v).ι = (fibre p v).ι ≫ F := fun v =>
    Subcomplex.lift_ι _ _
  refine hq.areNaturallyEquivalent_transport f (h := fibreMap F hF s ▷ Δ[1] ≫ h') (h' := h ≫ F)
    ⟨by rw [Category.assoc, hq', whiskerRight_snd_assoc], fun k => ?_⟩
    ⟨by rw [Category.assoc, hF, hp'], fun k => ?_⟩ ?_ ?_ ?_
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hc' _
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    refine hf _ ?_ (hc k)
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hp', lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply]
  · rw [ι₀_comp_assoc, h₀', hFι, ← Category.assoc ι₀, h₀]
  · rw [ι₁_comp_assoc, h₁', Category.assoc]
  · rw [← Category.assoc, h₁, Category.assoc, Category.assoc, hFι]

/-- **One position is enough**: a map over `NFin` that keeps the coCartesian edges over the maps
`ρ^i` is an equivalence on the fibre over every `{*, 1, …, n}` if it is one over `{*, 1}`. -/
theorem isEquivalence_fibreMap_of_rho {X Y : SSet.{u}} {p : X ⟶ NFin.{u}} {r : Y ⟶ NFin.{u}}
    (hp : IsSymmetricMonoidal p) (hr : IsSymmetricMonoidal r) {F : X ⟶ Y} (hF : F ≫ r = p)
    (hi : ∀ (n : ℕ) (i : Fin n) (e : X _⦋1⦌), p.app _ e = (NFin.rho n i).edge →
      IsCoCartesianEdge p e → IsCoCartesianEdge r (F.app _ e))
    (h₁ : IsEquivalence (fibreMap F hF (NFin.pt 1))) (n : ℕ) :
    IsEquivalence (fibreMap F hF (NFin.pt n)) := by
  obtain ⟨G, hG, hGe⟩ := hp.segal n
  obtain ⟨G', hG', hGe'⟩ := hr.segal n
  refine IsEquivalence.of_comp_right hGe' ?_
  have e : fibreMap F hF (NFin.pt n) ≫ Pi.lift G' =
      Pi.lift fun i => fibreMap F hF (NFin.pt n) ≫ G' i :=
    Pi.hom_ext _ _ fun i => by simp
  have e' : Pi.lift G ≫ Limits.Pi.map (fun _ : Fin n => fibreMap F hF (NFin.pt 1)) =
      Pi.lift fun i => G i ≫ fibreMap F hF (NFin.pt 1) :=
    Pi.hom_ext _ _ fun i => by simp
  rw [e]
  refine IsEquivalence.of_areNaturallyEquivalent
    (e' ▸ hGe.comp (IsEquivalence.piMap (fun _ => h₁) hGe.2.1 hGe'.2.1)) ?_
  have : Quasicategory (fibre r (NFin.pt 1) : SSet.{u}) := h₁.2.1
  refine AreNaturallyEquivalent.pi_lift fun i => AreNaturallyEquivalent.symm ?_
  exact areNaturallyEquivalent_fibreMap_of_edge hr.isCoCartesianFibration hF (hi n i) (hG i) (hG' i)

end RefinedNotions
