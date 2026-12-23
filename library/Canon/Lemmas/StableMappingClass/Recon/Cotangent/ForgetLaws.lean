/-
Forgetting a point commutes with relabelling and undoes gluing a three-pointed sphere.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.DiagonalSection
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.KappaGluing

/-!
# Forgetting, relabelling and the sections

An isomorphism of curves moving the marks which stay carries a stabilisation to a stabilisation.
A three-pointed sphere glued at the last mark is contracted when one of its points is forgotten,
its other point taking the label of the mark.

## Main results

* `forgetClass_relabelMap_extendPerm`: forgetting commutes with relabelling.
-/

open Function Set Topology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {g n : ℕ}

/-- Carrying a stabilisation along isomorphisms which permute the marks that stay. -/
theorem isStabilisation_map {C' D' : StableNodalCurve g (n + 1)} {C D : StableNodalCurve g n}
    (h : C'.IsStabilisation C) (σ : Equiv.Perm (Fin n))
    (e' : RiemannSurface.Biholomorph C'.carrier D'.carrier)
    (hP' : Sym2.map e'.toEquiv '' C'.nodePairs = D'.nodePairs)
    (hm' : ∀ j, D'.mark j = e'.toEquiv (C'.mark ((extendPerm σ).symm j)))
    (e : RiemannSurface.Biholomorph C.carrier D.carrier)
    (hP : Sym2.map e.toEquiv '' C.nodePairs = D.nodePairs)
    (hm : ∀ j, D.mark j = e.toEquiv (C.mark (σ.symm j))) : D'.IsStabilisation D := by
  obtain ⟨i, hi, hie, h⟩ := h
  set f := e'.toEquiv with hf
  set k : D.carrier → D'.carrier := fun x => f (i (e.toEquiv.symm x)) with hk
  have hlast : D'.mark (Fin.last n) = f (C'.mark (Fin.last n)) := by
    rw [hm', ← extendPerm_symm, extendPerm_last]
  have hcs : ∀ j : Fin n, D'.mark j.castSucc = f (C'.mark (σ.symm j).castSucc) := fun j => by
    rw [hm', ← extendPerm_symm, extendPerm_castSucc]
  have hkm : ∀ j, k (D.mark j) = f (i (C.mark (σ.symm j))) := fun j => by
    rw [hk, hm]
    exact congrArg _ (congrArg _ (e.toEquiv.symm_apply_apply _))
  have hkP : Sym2.map k '' D.nodePairs = Sym2.map f '' (Sym2.map i '' C.nodePairs) := by
    rw [← hP, ← image_comp, ← image_comp]
    simp [hk, Sym2.map_map]
  refine ⟨k, e'.mdifferentiable_toFun.comp (hi.comp e.mdifferentiable_invFun),
    (biholHomeomorph e').isOpenEmbedding.comp
      (hie.comp (biholHomeomorph e).symm.isOpenEmbedding), ?_⟩
  rcases h with ⟨hsurj, hn, hmk⟩ | ⟨P, hPc, hg, hcard, hrange, hn, hmk⟩
  · refine Or.inl ⟨f.surjective.comp (hsurj.comp e.toEquiv.symm.surjective), ?_, fun j => ?_⟩
    · rw [hkP, ← hn, hP']
    · rw [hcs, hkm, hmk]
  have hmem : ∀ {x}, f x ∈ f '' P ↔ x ∈ P := f.injective.mem_set_image
  have hcc : f '' P = connectedComponent (D'.mark (Fin.last n)) := by
    rw [hlast, hPc]
    exact image_connectedComponent_eq (biholHomeomorph e').isOpenEmbedding
      (biholHomeomorph e').isClosedEmbedding.isClosed_range _
  refine Or.inr ⟨f '' P, hcc, ?_, ?_, ?_, ?_, fun j => ?_⟩
  · rw [← hg, ← hcc, ← hPc]
    exact (genus_eq_of_homeomorph ((biholHomeomorph e').image P)).symm
  · rw [← hcard, ← ncard_image_of_injective _ f.injective, image_inter f.injective, image_union,
      branchSet_eq_image hP'.symm]
    congr 3
    rw [← range_comp, show (f ∘ C'.mark : Fin (n + 1) → _) = D'.mark ∘ extendPerm σ from
        funext fun j => by rw [comp_apply, comp_apply, hm', Equiv.symm_apply_apply],
        (extendPerm σ).surjective.range_comp]
  · rw [show range k = f '' range i from by
      rw [hk, ← range_comp]
      exact e.toEquiv.symm.surjective.range_comp (f ∘ i), hrange, image_compl_eq f.bijective]
  · rw [hkP, hn, image_union]
    congr 1
    · ext z
      constructor
      · rintro ⟨w, ⟨hw, hwP⟩, rfl⟩
        refine ⟨hP' ▸ mem_image_of_mem _ hw, fun p hp hpP => ?_⟩
        obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hp
        exact hwP x hx (hmem.1 hpP)
      · rintro ⟨hz, hzP⟩
        rw [← hP'] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact ⟨w, ⟨hw, fun p hp hpP => hzP _ (Sym2.mem_map.2 ⟨p, hp, rfl⟩) (hmem.2 hpP)⟩, rfl⟩
    · ext z
      constructor
      · rintro ⟨w, ⟨a, b, p, q, hp, hq, hpq, ha, hb, hap, hbq, rfl⟩, rfl⟩
        refine ⟨f a, f b, f p, f q, hmem.2 hp, hmem.2 hq, f.injective.ne hpq,
          fun h => ha (hmem.1 h), fun h => hb (hmem.1 h), ?_, ?_, Sym2.map_mk _ _ _⟩
        · exact hP' ▸ ⟨_, hap, Sym2.map_mk _ _ _⟩
        · exact hP' ▸ ⟨_, hbq, Sym2.map_mk _ _ _⟩
      · rintro ⟨a, b, p, q, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, hpq, ha, hb, hap, hbq, rfl⟩
        obtain ⟨a, rfl⟩ := f.surjective a
        obtain ⟨b, rfl⟩ := f.surjective b
        rw [← hP', ← Sym2.map_mk, (Sym2.map.injective f.injective).mem_set_image] at hap hbq
        exact ⟨_, ⟨a, b, p, q, hp, hq, fun h => hpq (congrArg f h), fun h => ha (hmem.2 h),
          fun h => hb (hmem.2 h), hap, hbq, rfl⟩, Sym2.map_mk _ _ _⟩
  · rw [hcs, hkm]
    rcases hmk (σ.symm j) with ⟨h1, h2⟩ | ⟨h1, p, hp, h2⟩
    · exact Or.inl ⟨fun h => h1 (hmem.1 h), congrArg f h2⟩
    · exact Or.inr ⟨hmem.2 h1, f p, hmem.2 hp, hP' ▸ ⟨_, h2, Sym2.map_mk _ _ _⟩⟩

/-- **Forgetting commutes with relabelling the marks which stay.** -/
theorem forgetClass_relabelMap_extendPerm (h : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n))
    (x : StableNodalCurve.Moduli g (n + 1)) :
    forgetClass h (relabelMap g (extendPerm σ) x) = relabelMap g σ (forgetClass h x) := by
  obtain ⟨C', rfl⟩ := exists_mk_eq x
  obtain ⟨C, hC⟩ := exists_isStabilisation h C'
  obtain ⟨D', hD', e', he', hm'⟩ :=
    exists_presented_relabelMap (isPresented_self C') (extendPerm σ)
  obtain ⟨D, hD, e, he, hm⟩ := exists_presented_relabelMap (isPresented_self C) σ
  rw [forgetClass_eq h hC, hD', hD]
  exact forgetClass_eq h (isStabilisation_map hC σ e' he' hm' e he hm)

end StableMappingClass.Recon
