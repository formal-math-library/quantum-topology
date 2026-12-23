import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreKan
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Vertices
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.EdgeComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial

/-!
# Invertible edges among the vertices of a Segal space

In a discretely fibrant Segal space an edge in the component of a degenerate one, and hence every
invertible edge, is an equivalence of the simplicial set of vertices: paths of pairs of faces lift
to paths of triangles. So lifting of edges to invertible ones up to paths gives lifting to
equivalences among the vertices.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace SSet

variable {S S' : SSet.{u}} {F : S ⟶ S'}

/-- If edges starting at the image of a vertex lift to equivalences starting at it, so do
pointwise invertible arrows over a point. -/
theorem hasLiftingProperty_invertibleArrowsOver_of_edge
    (h : ∀ (x : S _⦋0⦌) (e : S' _⦋1⦌), S'.δ 1 e = F.app _ x →
      ∃ s : S _⦋1⦌, S.δ 1 s = x ∧ F.app _ s = e ∧ IsEquivalenceEdge_o (Edge.mk' s)) :
    HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι (invertibleArrowsOver F) := by
  refine ⟨fun {_ v} _ ↦ ?_⟩
  let f₀ : (Δ[0] : SSet.{u}) ⟶ S := v ≫ pullback.snd _ _
  let H' : (Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}) ⟶ S' := uncurry (v ≫ pullback.fst _ _)
  let j : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}) :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have hj : fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ j = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [j])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h₀ : atTime 0 (Δ[0] : SSet.{u}) ≫ H' = f₀ ≫ F := by
    rw [← Canon.comp_evalVertex, Category.assoc, pullback.condition, ← Category.assoc]
  have hsrc : ∀ {T : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⟶ T),
      atTime 0 (Δ[0] : SSet.{u}) ≫ fst _ _ ≫ g = stdSimplex.δ (1 : Fin 2) ≫ g := fun g ↦ by
    rw [CartesianMonoidalCategory.lift_fst_assoc]
    congr 1
    exact yonedaEquiv.injective (by
      rw [yonedaEquiv_const]
      apply stdSimplex.objEquiv.injective
      ext k
      fin_cases k
      rfl)
  have hH : H' = fst _ _ ≫ yonedaEquiv.symm (yonedaEquiv (j ≫ H')) := by
    rw [Equiv.symm_apply_apply, reassoc_of% hj]
  obtain ⟨s, hs₀, hs₁, hs⟩ := h (yonedaEquiv f₀) (yonedaEquiv (j ≫ H')) (by
    rw [hH, hsrc, Equiv.symm_apply_apply] at h₀
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₀, yonedaEquiv_comp])
  let l : (Δ[0] : SSet.{u}) ⟶ invertibleArrows S :=
    Subcomplex.lift (curry (fst _ _ ≫ yonedaEquiv.symm s))
      ((range_le_invertibleArrows_iff _).2 fun c ↦ by
        rw [uncurry_curry]
        refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' s) ?_ hs
        exact (yonedaEquiv_symm_app_objEquiv_symm s (𝟙 _)).trans (by simp) |>.symm)
  refine CommSq.HasLift.mk' ⟨l, boundary.hom_ext₀, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, invertibleArrowsOver, pullback.lift_fst, Subcomplex.lift_ι_assoc]
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry]
    refine Eq.trans ?_ hH.symm
    rw [Category.assoc, yonedaEquiv_symm_comp, hs₁]
  · dsimp only [invertibleArrowsOver]
    rw [Category.assoc, pullback.lift_snd, Subcomplex.lift_ι_assoc, Canon.comp_evalVertex,
      uncurry_curry, hsrc, stdSimplex.δ_comp_yonedaEquiv_symm, hs₀, Equiv.symm_apply_apply]

end SSet

namespace Canon.SimplicialSpace

variable {Z : SimplicialSpace.{u}} (hF : Z.IsDiscretelyFibrant)

include hF

/-- A path of pairs of faces starting at the faces of a triangle ends at those of a triangle. -/
theorem IsDiscretelyFibrant.exists_triangle_of_path {u v : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌}
    [Mono u] [Mono v] {a : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌} [Mono a] (w : a ≫ u = a ≫ v)
    (hab : ∀ i j, u.toOrderHom i = v.toOrderHom j → ∃ k, a.toOrderHom k = i ∧ a.toOrderHom k = j)
    (e₁ e₂ : (Δ[1] : SSet.{u}) ⟶ Z.obj (op ⦋1⦌)) (he : e₁ ≫ Z.map a.op = e₂ ≫ Z.map a.op)
    (t : (Δ[0] : SSet.{u}) ⟶ Z.obj (op ⦋2⦌))
    (h₁ : SSet.stdSimplex.δ (1 : Fin 2) ≫ e₁ = t ≫ Z.map u.op)
    (h₂ : SSet.stdSimplex.δ (1 : Fin 2) ≫ e₂ = t ≫ Z.map v.op) :
    ∃ s : (Δ[0] : SSet.{u}) ⟶ Z.obj (op ⦋2⦌),
      s ≫ Z.map u.op = SSet.stdSimplex.δ (0 : Fin 2) ≫ e₁ ∧
        s ≫ Z.map v.op = SSet.stdSimplex.δ (0 : Fin 2) ≫ e₂ := by
  have := hF.fibration_pairMap w hab
  obtain ⟨y, -, hy⟩ := exists_lift_edgeHom (pairMap Z w) t 1 (pullback.lift e₁ e₂ he) (by
    refine pullback.hom_ext ?_ ?_ <;>
      simp only [pairMap, Category.assoc, pullback.lift_fst, pullback.lift_snd, h₁, h₂])
  refine ⟨SSet.stdSimplex.δ (0 : Fin 2) ≫ y, ?_, ?_⟩
  · have := hy =≫ pullback.fst _ _
    simp only [pairMap, Category.assoc, pullback.lift_fst] at this
    rw [Category.assoc, this]
  · have := hy =≫ pullback.snd _ _
    simp only [pairMap, Category.assoc, pullback.lift_snd] at this
    rw [Category.assoc, this]

variable (hS : Z.IsSegalSpace)

include hS

/-- An edge in the component of a degenerate one is an equivalence among the vertices. -/
theorem IsDiscretelyFibrant.isEquivalenceEdge_of_π₀_eq_σ {g : (Z _⦋1⦌) _⦋0⦌}
    {z : (Z _⦋0⦌) _⦋0⦌} (h : SSet.π₀.mk g = SSet.π₀.mk ((Z.σ 0).app _ z)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (X := Z.levelVertices) g) := by
  have := hS.isKan (op ⦋1⦌)
  have := hF.quasicategory_levelVertices hS
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq h.symm
  let e := SSet.yonedaEquiv.symm E.edge
  let σ := Z.map (SimplexCategory.σ (0 : Fin 1)).op
  let t := SSet.yonedaEquiv.symm z ≫ Z.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op
  have he₀ : SSet.stdSimplex.δ (1 : Fin 2) ≫ e = SSet.yonedaEquiv.symm z ≫ σ := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, E.src_eq, SSet.yonedaEquiv_symm_comp]
    rfl
  have he₁ : SSet.stdSimplex.δ (0 : Fin 2) ≫ e = SSet.yonedaEquiv.symm g := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, E.tgt_eq]
  have face : ∀ i : Fin 3, t ≫ Z.map (SimplexCategory.δ i).op = SSet.yonedaEquiv.symm z ≫ σ :=
    fun i ↦ by
      rw [Category.assoc, ← Functor.map_comp, ← op_comp]
      exact congrArg (fun f ↦ _ ≫ Z.map (Quiver.Hom.op f)) (Subsingleton.elim _ _)
  have deg : ∀ i : Fin 2, Z.map (SimplexCategory.δ i).op ≫ σ ≫ Z.map (SimplexCategory.δ i).op =
      Z.map (SimplexCategory.δ i).op := fun i ↦ by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
    refine congrArg (fun f ↦ Z.map (Quiver.Hom.op f)) ?_
    rw [Category.assoc, ← Category.assoc (SimplexCategory.δ i),
      Subsingleton.elim (SimplexCategory.δ i ≫ SimplexCategory.σ 0) (𝟙 _), Category.id_comp]
  have long : ∀ i : Fin 2, t ≫ Z.map (SimplexCategory.δ (1 : Fin 3)).op =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ (e ≫ Z.map (SimplexCategory.δ i).op ≫ σ) := fun i ↦ by
    rw [face, ← Category.assoc _ e, he₀, Category.assoc, ← Category.assoc σ, ← Functor.map_comp,
      ← op_comp, Subsingleton.elim (SimplexCategory.δ i ≫ SimplexCategory.σ 0) (𝟙 _), op_id,
      Z.map_id, Category.id_comp]
  have vert : ∀ (x : (Δ[0] : SSet.{u}) ⟶ Z.obj (op ⦋2⦌)) (i : Fin 3)
      (y : (Δ[0] : SSet.{u}) ⟶ Z.obj (op ⦋1⦌)), x ≫ Z.map (SimplexCategory.δ i).op = y →
      Z.levelVertices.δ i (SSet.yonedaEquiv (X := Z.obj (op ⦋2⦌)) x : Z.levelVertices _⦋2⦌) =
        SSet.yonedaEquiv (X := Z.obj (op ⦋1⦌)) y := fun x i y hxy ↦ by
    subst hxy
    exact (SSet.yonedaEquiv_comp _ _).symm
  have degen : ∀ (y : (Δ[0] : SSet.{u}) ⟶ Z.obj (op ⦋0⦌)),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (X := Z.levelVertices)
        (SSet.yonedaEquiv (X := Z.obj (op ⦋1⦌)) (y ≫ σ))) :=
    fun y ↦ by
      rw [SSet.yonedaEquiv_comp]
      exact SSet.isEquivalenceEdge_σ (S := Z.levelVertices) _
  obtain ⟨s, hs₂, hs₁⟩ := hF.exists_triangle_of_path
    (u := SimplexCategory.δ 2) (v := SimplexCategory.δ 1) (a := SimplexCategory.δ 1)
    (SimplexCategory.δ_comp_δ (le_refl (1 : Fin 2))) (by decide)
    e (e ≫ Z.map (SimplexCategory.δ 1).op ≫ σ) (by rw [Category.assoc, Category.assoc, deg])
    t (he₀.trans (face 2).symm) (long 1).symm
  obtain ⟨r, hr₁, hr₀⟩ := hF.exists_triangle_of_path
    (u := SimplexCategory.δ 1) (v := SimplexCategory.δ 0) (a := SimplexCategory.δ 0)
    (SimplexCategory.δ_comp_δ (le_refl (0 : Fin 2))) (by decide)
    (e ≫ Z.map (SimplexCategory.δ 0).op ≫ σ) e (by rw [Category.assoc, Category.assoc, deg])
    t (long 0).symm (he₀.trans (face 0).symm)
  rw [he₁] at hs₂ hr₀
  rw [← Category.assoc, ← Category.assoc] at hs₁ hr₁
  have h2 := vert s 2 _ hs₂
  have h0 := vert r 0 _ hr₀
  rw [Equiv.apply_symm_apply] at h2 h0
  rw [← h2]
  refine SSet.isEquivalenceEdge_of_triangles (S := Z.levelVertices)
    (SSet.yonedaEquiv (X := Z.obj (op ⦋2⦌)) s) (SSet.yonedaEquiv (X := Z.obj (op ⦋2⦌)) r)
    (h2.trans h0.symm) ?_ ?_
  · rw [vert s 1 _ hs₁]
    exact degen _
  · rw [vert r 1 _ hr₁]
    exact degen _

/-- An invertible edge is an equivalence among the vertices. -/
theorem IsDiscretelyFibrant.isEquivalenceEdge_of_isInvertibleEdge {f : (Z _⦋1⦌) _⦋0⦌}
    (h : Z.IsInvertibleEdge f) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (X := Z.levelVertices) f) := by
  have := hS.isKan (op ⦋1⦌)
  have := hS.isKan (op ⦋2⦌)
  have := hF.quasicategory_levelVertices hS
  obtain ⟨⟨s, z, hs, hz⟩, t, z', ht, hz'⟩ := h
  have adjust : ∀ (i : Fin 3) (s : (Z _⦋2⦌) _⦋0⦌) (z : (Z _⦋0⦌) _⦋0⦌),
      SSet.π₀.mk ((Z.δ i).app _ s) = SSet.π₀.mk f →
      SSet.π₀.mk ((Z.δ 1).app _ s) = SSet.π₀.mk ((Z.σ 0).app _ z) →
      ∃ s' : (Z _⦋2⦌) _⦋0⦌, (Z.δ i).app _ s' = f ∧
        SSet.π₀.mk ((Z.δ 1).app _ s') = SSet.π₀.mk ((Z.σ 0).app _ z) := fun i s z hs hz ↦ by
    have := hF.fibration_map (SimplexCategory.δ i)
    obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq hs
    obtain ⟨y, hy, hy'⟩ := exists_lift_edge (Z.map (SimplexCategory.δ i).op) s 1 E.edge E.src_eq
    refine ⟨(Z _⦋2⦌).δ 0 y, ?_, ?_⟩
    · rw [SimplicialObject.δ, SimplicialObject.δ, NatTrans.naturality_apply, hy']
      exact E.tgt_eq
    · refine Eq.trans ?_ hz
      have e : SSet.π₀.mk ((Z _⦋2⦌).δ 0 y) = SSet.π₀.mk s :=
        (SSet.π₀.sound (SSet.Edge.mk y hy rfl)).symm
      simpa only [SSet.mapπ₀_mk] using congrArg (SSet.mapπ₀ (Z.δ 1)) e
  obtain ⟨s', hs', hsz⟩ := adjust 2 s z hs hz
  obtain ⟨t', ht', htz⟩ := adjust 0 t z' ht hz'
  have key := SSet.isEquivalenceEdge_of_triangles (S := Z.levelVertices) s' t'
    (hs'.trans ht'.symm) (hF.isEquivalenceEdge_of_π₀_eq_σ hS hsz)
    (hF.isEquivalenceEdge_of_π₀_eq_σ hS htz)
  exact hs' ▸ key

end Canon.SimplicialSpace

namespace Canon

/-- If every component of the homotopy fibre product of edges below and objects above is met by
an invertible edge, edges below starting at the image of an object lift to equivalences. -/
theorem hasLiftingProperty_invertibleArrowsOver_of_π₀ {Z Z' : SimplicialSpace.{u}} {F : Z ⟶ Z'}
    (hF : SimplicialSpace.IsDiscreteFibration F) (hd : Z.IsDiscretelyFibrant)
    (hd' : Z'.IsDiscretelyFibrant) (hZ : Z.IsSegalSpace) [SSet.KanComplex (Z'.obj (op ⦋0⦌))]
    (hsurj : ∀ y : SSet.π₀ (homotopyFiberProduct (Z'.map (SimplexCategory.δ (1 : Fin 2)).op)
        (F.app (op ⦋0⦌))), ∃ f, Z.IsInvertibleEdge f ∧
      SSet.mapπ₀ (homotopyFiberProduct.lift (F.app (op ⦋1⦌))
        (Z.map (SimplexCategory.δ (1 : Fin 2)).op) (F.naturality _).symm) (SSet.π₀.mk f) = y) :
    HasLiftingProperty (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι
      (SSet.invertibleArrowsOver (SimplicialSpace.levelVerticesMap F)) := by
  refine SSet.hasLiftingProperty_invertibleArrowsOver_of_edge fun x e hxe ↦ ?_
  let d := Z'.map (SimplexCategory.δ (1 : Fin 2)).op
  let q := F.app (op ⦋0⦌)
  let Φ : Z.obj (op ⦋1⦌) ⟶ pullback d q :=
    pullback.lift (F.app (op ⦋1⦌)) (Z.map (SimplexCategory.δ 1).op) (F.naturality _).symm
  have : Fibration Φ := hF.fibration_lift_map _
  have : Fibration d := hd'.fibration_map _
  have := hZ.isKan (op ⦋0⦌)
  have := hZ.isKan (op ⦋1⦌)
  have : SSet.KanComplex (pullback d q) := by
    have := fibration_pullback_snd d q
    exact isFibrant_of_fibration (pullback.snd d q)
  obtain ⟨p, hp₁, hp₂⟩ : ∃ p : (pullback d q) _⦋0⦌,
      (pullback.fst d q).app _ p = e ∧ (pullback.snd d q).app _ p = x := by
    let p := pullback.lift (f := d) (g := q) (SSet.yonedaEquiv.symm e) (SSet.yonedaEquiv.symm x)
      (SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        exact hxe))
    refine ⟨SSet.yonedaEquiv p, ?_, ?_⟩ <;> rw [← SSet.yonedaEquiv_comp] <;>
      simp only [p, pullback.lift_fst, pullback.lift_snd, Equiv.apply_symm_apply]
  let κ := homotopyFiberProduct.lift (pullback.fst d q) (pullback.snd d q) pullback.condition
  have hκ : IsWeakEquivalence κ :=
    isWeakEquivalence_pullback_lift _ _ (IsPullback.of_hasPullback d q)
  obtain ⟨f, hf, hfy⟩ := hsurj (SSet.mapπ₀ κ (SSet.π₀.mk p))
  have eΦ : Φ ≫ κ = homotopyFiberProduct.lift (F.app (op ⦋1⦌))
      (Z.map (SimplexCategory.δ (1 : Fin 2)).op) (F.naturality _).symm :=
    (homotopyFiberProduct.comp_lift Φ pullback.condition).trans
      (homotopyFiberProduct.lift_congr (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))
  have hfp : SSet.π₀.mk (Φ.app _ f) = SSet.π₀.mk p := hκ.bijective_mapπ₀.1 (by
    rw [← hfy, ← eΦ, SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    rfl)
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq hfp
  obtain ⟨y, hy, hy'⟩ := exists_lift_edge Φ f 1 E.edge E.src_eq
  let s := (Z.obj (op ⦋1⦌)).δ 0 y
  have hsp : Φ.app _ s = p := by
    simp only [s, SimplicialObject.δ, NatTrans.naturality_apply, hy']
    exact E.tgt_eq
  have hfs : SSet.π₀.mk f = SSet.π₀.mk s := SSet.π₀.sound (SSet.Edge.mk y hy rfl)
  refine ⟨s, ?_, ?_, hd.isEquivalenceEdge_of_isInvertibleEdge hZ ?_⟩
  · rw [← hp₂, ← hsp]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_snd (f := d) (g := q) (F.app (op ⦋1⦌)) (Z.map (SimplexCategory.δ 1).op)
        (F.naturality _).symm) _) s).symm
  · rw [← hp₁, ← hsp]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_fst (f := d) (g := q) (F.app (op ⦋1⦌)) (Z.map (SimplexCategory.δ 1).op)
        (F.naturality _).symm) _) s).symm
  · obtain ⟨⟨a, z, ha, hz⟩, b, z', hb, hz'⟩ := hf
    exact ⟨⟨a, z, ha.trans hfs, hz⟩, b, z', hb.trans hfs, hz'⟩

end Canon
