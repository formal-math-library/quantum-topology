import Canon.Models.ChaoticNerve.Header

universe u

noncomputable section

namespace SSet.ChaoticNerve

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

/-- Any two simplices of `Δ[0]` of the same dimension are equal. -/
theorem stdSimplex_zero_eq {n : ℕ} (s t : (Δ[0] : SSet.{u}) _⦋n⦌) : s = t :=
  yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- H_tensor: a product of chaotic simplicial sets is chaotic. -/
theorem h_tensor : H_tensor.{u} := fun A B hA hB Z => by
  constructor
  · intro f g h
    refine CartesianMonoidalCategory.hom_ext _ _ (hA.hom_ext fun z => ?_)
      (hB.hom_ext fun z => ?_)
    · exact congrArg Prod.fst (congrFun h z)
    · exact congrArg Prod.snd (congrFun h z)
  · intro ψ
    obtain ⟨a, ha⟩ := (hA Z).2 fun z => (ψ z).1
    obtain ⟨b, hb⟩ := (hB Z).2 fun z => (ψ z).2
    exact ⟨lift a b, funext fun z => Prod.ext (congrFun ha z) (congrFun hb z)⟩

/-- A vertex of a pullback is determined by its two projections. -/
theorem pullback_vertex_ext {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C}
    {v w : (pullback f g) _⦋0⦌}
    (h₁ : (pullback.fst f g).app _ v = (pullback.fst f g).app _ w)
    (h₂ : (pullback.snd f g).app _ v = (pullback.snd f g).app _ w) : v = w := by
  apply yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply yonedaEquiv.injective
    simpa only [yonedaEquiv_comp, Equiv.apply_symm_apply] using h₁
  · apply yonedaEquiv.injective
    simpa only [yonedaEquiv_comp, Equiv.apply_symm_apply] using h₂

/-- H3: a pullback of chaotic simplicial sets is chaotic. -/
theorem h_pullback : H_pullback.{u} := fun {A B C} f g hA hB hC Z => by
  constructor
  · intro a b h
    refine pullback.hom_ext (hA.hom_ext fun z => ?_) (hB.hom_ext fun z => ?_)
    · exact congrArg ((pullback.fst f g).app _) (congrFun h z)
    · exact congrArg ((pullback.snd f g).app _) (congrFun h z)
  · intro ψ
    obtain ⟨a, ha⟩ := (hA Z).2 fun z => (pullback.fst f g).app _ (ψ z)
    obtain ⟨b, hb⟩ := (hB Z).2 fun z => (pullback.snd f g).app _ (ψ z)
    have w : a ≫ f = b ≫ g := hC.hom_ext fun z => by
      change f.app _ (a.app _ z) = g.app _ (b.app _ z)
      have ha' : a.app _ z = (pullback.fst f g).app _ (ψ z) := congrFun ha z
      have hb' : b.app _ z = (pullback.snd f g).app _ (ψ z) := congrFun hb z
      rw [ha', hb']
      exact congrArg (fun m : pullback f g ⟶ C => m.app _ (ψ z)) pullback.condition
    refine ⟨pullback.lift a b w, funext fun z => pullback_vertex_ext ?_ ?_⟩
    · exact (congrArg (fun m : Z ⟶ A => m.app _ z) (pullback.lift_fst a b w)).trans
        (congrFun ha z)
    · exact (congrArg (fun m : Z ⟶ B => m.app _ z) (pullback.lift_snd a b w)).trans
        (congrFun hb z)

/-- A vertex of `Y^A`, `Y` chaotic, is determined by its values at the vertices of `A`. -/
theorem ihom_vertex_ext {A Y : SSet.{u}} (hY : IsChaotic Y) {v w : ((ihom A).obj Y) _⦋0⦌}
    (h : ∀ a : A _⦋0⦌,
      ((ihom.ev A).app Y).app _ (a, v) = ((ihom.ev A).app Y).app _ (a, w)) : v = w := by
  apply yonedaEquiv.symm.injective
  apply uncurry_injective
  refine hY.hom_ext fun x => ?_
  obtain ⟨a, t⟩ := x
  obtain rfl : t = yonedaEquiv (𝟙 _) := stdSimplex_zero_eq _ _
  rw [uncurry_eq, uncurry_eq]
  change ((ihom.ev A).app Y).app _ (a, (yonedaEquiv.symm v).app _ (yonedaEquiv (𝟙 _))) =
    ((ihom.ev A).app Y).app _ (a, (yonedaEquiv.symm w).app _ (yonedaEquiv (𝟙 _)))
  rw [yonedaEquiv_symm_app_id, yonedaEquiv_symm_app_id]
  exact h a

/-- H2: `Y^A` is chaotic when `Y` is. -/
theorem h_ihom : H_ihom.{u} := fun A Y hY Z => by
  constructor
  · intro f g h
    apply uncurry_injective
    refine hY.hom_ext fun x => ?_
    rw [uncurry_eq, uncurry_eq]
    change ((ihom.ev A).app Y).app _ (x.1, f.app _ x.2) =
      ((ihom.ev A).app Y).app _ (x.1, g.app _ x.2)
    rw [show f.app _ x.2 = g.app _ x.2 from congrFun h x.2]
  · intro ψ
    obtain ⟨k, hk⟩ := (hY (A ⊗ Z)).2 fun x => ((ihom.ev A).app Y).app _ (x.1, ψ x.2)
    refine ⟨curry k, funext fun z => ihom_vertex_ext hY fun a => ?_⟩
    have := congrArg (fun m : A ⊗ Z ⟶ Y => m.app _ (a, z)) (uncurry_curry k)
    rw [uncurry_eq] at this
    exact this.trans (congrFun hk (a, z))

/-- The vertex `0` of an edge is its face `δ 1`. -/
theorem vtx_zero_eq_δ_one {Z : SSet.{u}} (σ : Z _⦋1⦌) : vtx (n := op ⦋1⦌) 0 σ = Z.δ 1 σ :=
  congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => Z.map θ.op σ) (SimplexCategory.Hom.ext_zero_left _ _)

/-- The vertex `1` of an edge is its face `δ 0`. -/
theorem vtx_one_eq_δ_zero {Z : SSet.{u}} (σ : Z _⦋1⦌) : vtx (n := op ⦋1⦌) 1 σ = Z.δ 0 σ :=
  congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => Z.map θ.op σ) (SimplexCategory.Hom.ext_zero_left _ _)

/-- H11: in a chaotic simplicial set an edge is determined by its endpoints. -/
theorem h_edge : H_edge.{u} := fun _ hZ σ τ h₁ h₀ => hZ.simplex_ext fun i => by
  match i with
  | 0 => rw [vtx_zero_eq_δ_one, vtx_zero_eq_δ_one, h₁]
  | 1 => rw [vtx_one_eq_δ_zero, vtx_one_eq_δ_zero, h₀]

end SSet.ChaoticNerve
