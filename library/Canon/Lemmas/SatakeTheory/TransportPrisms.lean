import Canon.Lemmas.InfinityCat.PrismTetrahedron
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Prisms between transports

A transport with coCartesian components differs, up to homotopy, in one way from any other
transport along the same edge: two prisms on the two transports have homotopic third sides.

## Main results

* `SatakeTheory.prism_face`: the faces of a constant family of simplices of the base.
* `SatakeTheory.exists_homotopy_of_prisms`: the third sides of two prisms are joined by a prism in
  the fibre whose third side is constant.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory

variable {X S K : SSet.{u}} {p : X ⟶ S} {s v : S _⦋0⦌}

/-- The prism on a simplex of the base has the prisms on its faces as faces. -/
theorem prism_face {n : ℕ} (x : S _⦋n + 1⦌) (i : Fin (n + 2)) :
    K ◁ stdSimplex.δ i ≫ snd K Δ[n + 1] ≫ yonedaEquiv.symm x =
      snd K Δ[n] ≫ yonedaEquiv.symm (S.δ i x) := by
  rw [whiskerLeft_snd_assoc]
  refine congrArg (_ ≫ ·) (yonedaEquiv.injective ?_)
  rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The third sides of two prisms, in a fibre, from a transport with coCartesian components to
another transport are homotopic: they are two sides of a prism in the fibre whose third side is
constant at the end of the second transport. -/
theorem exists_homotopy_of_prisms [Quasicategory S] (hp : InnerFibration p)
    {e : Edge s v} {c c' : K ⊗ Δ[1] ⟶ X} {θ θ' : K ⊗ Δ[1] ⟶ (fibre p v : SSet.{u})}
    (hc : ∀ k : K _⦋0⦌, IsCoCartesianEdge p (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c)))
    {ρ ρ' : K ⊗ Δ[2] ⟶ X} (hρp : ρ ≫ p = snd _ _ ≫ yonedaEquiv.symm (S.σ 1 e.edge))
    (h₂ : K ◁ stdSimplex.δ 2 ≫ ρ = c) (h₀ : K ◁ stdSimplex.δ 0 ≫ ρ = θ ≫ (fibre p v).ι)
    (h₁ : K ◁ stdSimplex.δ 1 ≫ ρ = c')
    (hρ'p : ρ' ≫ p = snd _ _ ≫ yonedaEquiv.symm (S.σ 1 e.edge))
    (h₂' : K ◁ stdSimplex.δ 2 ≫ ρ' = c) (h₀' : K ◁ stdSimplex.δ 0 ≫ ρ' = θ' ≫ (fibre p v).ι)
    (h₁' : K ◁ stdSimplex.δ 1 ≫ ρ' = c') :
    ∃ t : K ⊗ Δ[2] ⟶ (fibre p v : SSet.{u}), K ◁ stdSimplex.δ 2 ≫ t = θ ∧
      K ◁ stdSimplex.δ 1 ≫ t = θ' ∧
      (K ◁ stdSimplex.δ 0 ≫ t) ≫ (fibre p v).ι = fst K Δ[1] ≫ ι₁ ≫ c' := by
  have hc'p : c' ≫ p = snd K Δ[1] ≫ yonedaEquiv.symm e.edge := by
    rw [← h₁, Category.assoc, hρp, prism_face]
    exact congrArg (fun y => snd _ Δ[1] ≫ yonedaEquiv.symm y) (δ_comp_σ_self_apply 1 e.edge)
  let π : K ⊗ Δ[3] ⟶ S := snd _ _ ≫ yonedaEquiv.symm (S.σ 2 (S.σ 1 e.edge))
  let t₁ : K ⊗ Δ[2] ⟶ X := K ◁ stdSimplex.σ 1 ≫ c'
  have hσ : ∀ i : Fin 3, K ◁ stdSimplex.δ i ≫ t₁ =
      K ◁ (stdSimplex.δ i ≫ stdSimplex.σ 1) ≫ c' := fun i => by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have t₁₂ : K ◁ stdSimplex.δ 2 ≫ t₁ = c' := by
    rw [hσ, show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u}) from
      CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  have t₁₁ : K ◁ stdSimplex.δ 1 ≫ t₁ = c' := by
    rw [hσ, show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u}) from
      CosimplicialObject.δ_comp_σ_self' stdSimplex rfl, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  have t₁₀ : K ◁ stdSimplex.δ 0 ≫ t₁ = fst K Δ[1] ≫ ι₁ ≫ c' := by
    rw [hσ, show stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ 1 =
        (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) from
      CosimplicialObject.δ_comp_σ_of_le stdSimplex (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl,
      MonoidalCategory.whiskerLeft_comp, whiskerLeft_δ_eq_fst_ι 0 1 (by decide)]
    simp only [Category.assoc, whiskerLeft_fst_assoc]
    rfl
  have hface : ∀ (i : Fin 4) (x : S _⦋2⦌), S.δ i (S.σ 2 (S.σ 1 e.edge)) = x →
      K ◁ stdSimplex.δ i ≫ π = snd K Δ[2] ≫ yonedaEquiv.symm x := fun i x hx => by
    rw [prism_face, hx]
  have t₁p : t₁ ≫ p = snd K Δ[2] ≫ yonedaEquiv.symm (S.σ 1 e.edge) := by
    rw [Category.assoc, hc'p, whiskerLeft_snd_assoc]
    refine congrArg (_ ≫ ·) (yonedaEquiv.injective ?_)
    rw [stdSimplex.yonedaEquiv_σ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  obtain ⟨t, ht₀, ht₁, ht₂, htp⟩ := exists_face_zero_over t₁ ρ' ρ π hp
    (fun k => h₂.symm ▸ hc k) (h₂'.trans h₂.symm) (t₁₂.trans h₁.symm) (t₁₁.trans h₁'.symm)
    ((hface 1 _ ((δ_comp_σ_of_le_apply (i := 1) (j := 1) le_rfl _).trans
      (congrArg (S.σ 1) (δ_comp_σ_self_apply 1 e.edge)))).trans t₁p.symm)
    ((hface 2 _ (δ_comp_σ_self_apply 2 _)).trans hρ'p.symm)
    ((hface 3 _ (δ_comp_σ_succ_apply 2 _)).trans hρp.symm)
  have hv : t ≫ p = SSet.const v := by
    rw [htp, hface 0 (S.σ 1 (S.σ 0 v))
      ((δ_comp_σ_of_le_apply (i := 0) (j := 1) (Fin.zero_le _) _).trans
        (congrArg (S.σ 1) ((δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _).trans
          (congrArg (S.σ 0) e.tgt_eq))))]
    have hd : yonedaEquiv.symm (S.σ 1 (S.σ 0 v)) = (SSet.const v : Δ[2] ⟶ S) := by
      refine (Equiv.symm_apply_eq _).2 ?_
      change (S.map (SimplexCategory.σ (0 : Fin 1)).op ≫
        S.map (SimplexCategory.σ (1 : Fin 2)).op) v = S.map _ v
      rw [← S.map_comp]
      exact congrArg (fun φ : ⦋2⦌ ⟶ ⦋0⦌ => S.map φ.op v) (Subsingleton.elim _ _)
    rw [hd, comp_const]
  refine ⟨Subcomplex.lift t (range_le_fibre p v t hv), ?_, ?_, ?_⟩
  · rw [← cancel_mono (fibre p v).ι, Category.assoc, Subcomplex.lift_ι, ht₂, h₀]
  · rw [← cancel_mono (fibre p v).ι, Category.assoc, Subcomplex.lift_ι, ht₁, h₀']
  · rw [Category.assoc, Subcomplex.lift_ι, ht₀, t₁₀]

end SatakeTheory
