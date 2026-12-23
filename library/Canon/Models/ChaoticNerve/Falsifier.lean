import Canon.Models.ChaoticNerve.Edge

universe u

noncomputable section

namespace SSet.ChaoticNerve

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SimplicialCategory

/-- Evaluation `K × Y^K ⟶ Y` on simplices. -/
def evv {K Y : SSet.{u}} {n : ℕ} (k : K _⦋n⦌) (F : ((ihom K).obj Y) _⦋n⦌) : Y _⦋n⦌ :=
  ((ihom.ev K).app Y).app _ (k, F)

/-- `uncurry` on simplices. -/
theorem uncurry_app {K Y W : SSet.{u}} (f : W ⟶ (ihom K).obj Y) {n : ℕ} (k : K _⦋n⦌)
    (w : W _⦋n⦌) : (uncurry f).app _ (k, w) = evv k (f.app _ w) := rfl

/-- `curry` on simplices. -/
theorem evv_curry {K Y W : SSet.{u}} (h : K ⊗ W ⟶ Y) {n : ℕ} (k : K _⦋n⦌) (w : W _⦋n⦌) :
    evv k ((curry h).app _ w) = h.app _ (k, w) := by
  rw [← uncurry_app, uncurry_curry]

/-- Evaluation is natural in the target. -/
theorem evv_map {K Y Y' : SSet.{u}} (g : Y ⟶ Y') {n : ℕ} (k : K _⦋n⦌)
    (F : ((ihom K).obj Y) _⦋n⦌) : evv k (((ihom K).map g).app _ F) = g.app _ (evv k F) :=
  congrArg (fun φ : K ⊗ (ihom K).obj Y ⟶ Y' => φ.app _ (k, F)) (ihom.ev_naturality K g)

/-- Evaluation at a vertex of `Δ¹`, read through `X^{Δ⁰}`. -/
theorem evv_evVertex {B : SSet.{u}} (i : Fin 2) {n : ℕ} (z : (Δ[0] : SSet.{u}) _⦋n⦌)
    (E : (sHom Δ[1] B) _⦋n⦌) :
    evv (K := Δ[0]) z ((B.evVertex i).app _ E) =
      evv (K := Δ[1]) ((const (stdSimplex.obj₀Equiv.symm i)).app _ z) E :=
  rfl

/-- `X ≅ X^{Δ⁰}` on simplices. -/
theorem evv_toEHom {B : SSet.{u}} {n : ℕ} (z : (Δ[0] : SSet.{u}) _⦋n⦌) (b : B _⦋n⦌) :
    evv (K := Δ[0]) z ((B.toEHomStdSimplexZero).app _ b) = b := by
  change B.map (𝟙 _) b = b
  simp

/-- The vertex of `Δ[0]`. -/
abbrev pt₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- Evaluation at a vertex of `Δ¹` of a family of edges, read through `X^{Δ⁰}`. -/
theorem evv_map_evVertex {K X : SSet.{u}} (i : Fin 2)
    (L : ((ihom K).obj (sHom Δ[1] X)) _⦋0⦌) (k : K _⦋0⦌) :
    evv pt₀ (evv k (((ihom K).map (X.evVertex i)).app _ L)) =
      evv (stdSimplex.obj₀Equiv.symm i) (evv k L) :=
  (congrArg (evv pt₀) (evv_map _ k _)).trans
    ((evv_evVertex i pt₀ _).trans (congrArg (fun v => evv v _) (const_app_zero _ _)))

/-- The diagram `p`, read through `X^{Δ⁰}`, evaluated. -/
theorem evv_diagramVertex_toEHom {K X : SSet.{u}} (p : K ⟶ X) (k : K _⦋0⦌) :
    evv pt₀ (evv k (diagramVertex (p ≫ X.toEHomStdSimplexZero))) = p.app _ k :=
  (congrArg (evv pt₀) (evv_curry (fst K Δ[0] ≫ p ≫ _) k _)).trans (evv_toEHom _ _)

/-- The constant diagram at `x`, read through `X^{Δ⁰}`, evaluated. -/
theorem evv_curry_snd_toEHom {K X : SSet.{u}} (x : X _⦋0⦌) (k : K _⦋0⦌) :
    evv pt₀ (evv k ((curry (snd K X ≫ X.toEHomStdSimplexZero)).app _ x)) = x :=
  (congrArg (evv pt₀) (evv_curry (snd K X ≫ X.toEHomStdSimplexZero) k x)).trans (evv_toEHom _ _)

/-- The legs of a cocone start at the diagram. -/
theorem coconeLegs_zero {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) (k : K _⦋0⦌) :
    evv (stdSimplex.obj₀Equiv.symm 0) (evv k (coconeLegs c)) = p.app _ k := by
  have h : ((ihom K).map (X.evVertex 0)).app _ (coconeLegs c) =
      (const (diagramVertex (p ≫ X.toEHomStdSimplexZero))).app _ (coconeApex c) :=
    congrArg ((fst _ _ : ((ihom K).obj (sHom Δ[0] X)) ⊗ ((ihom K).obj (sHom Δ[0] X)) ⟶ _).app _)
      (congrArg (fun φ => φ.app _ c) (pullback.condition (f :=
      lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)))))
  rw [const_app_zero] at h
  exact (evv_map_evVertex 0 _ k).symm.trans ((congrArg (fun L => evv pt₀ (evv k L)) h).trans
    (evv_diagramVertex_toEHom p k))

/-- The legs of a cocone end at the apex. -/
theorem coconeLegs_one {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) (k : K _⦋0⦌) :
    evv (stdSimplex.obj₀Equiv.symm 1) (evv k (coconeLegs c)) = coconeApex c := by
  have h : ((ihom K).map (X.evVertex 1)).app _ (coconeLegs c) =
      (curry (snd K X ≫ X.toEHomStdSimplexZero)).app _ (coconeApex c) :=
    congrArg ((snd _ _ : ((ihom K).obj (sHom Δ[0] X)) ⊗ ((ihom K).obj (sHom Δ[0] X)) ⟶ _).app _)
      (congrArg (fun φ => φ.app _ c) (pullback.condition (f :=
      lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)))))
  exact (evv_map_evVertex 1 _ k).symm.trans ((congrArg (fun L => evv pt₀ (evv k L)) h).trans
    (evv_curry_snd_toEHom _ k))

/-- The legs of a cone start at the apex. -/
theorem coneLegs_zero {K X : SSet.{u}} {p : K ⟶ X} (c : (coneSpace p) _⦋0⦌) (k : K _⦋0⦌) :
    evv (stdSimplex.obj₀Equiv.symm 0) (evv k (coneLegs c)) = coneApex c := by
  have h : ((ihom K).map (X.evVertex 0)).app _ (coneLegs c) =
      (curry (snd K X ≫ X.toEHomStdSimplexZero)).app _ (coneApex c) :=
    congrArg ((fst _ _ : ((ihom K).obj (sHom Δ[0] X)) ⊗ ((ihom K).obj (sHom Δ[0] X)) ⟶ _).app _)
      (congrArg (fun φ => φ.app _ c) (pullback.condition (f :=
      lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)))))
  exact (evv_map_evVertex 0 _ k).symm.trans ((congrArg (fun L => evv pt₀ (evv k L)) h).trans
    (evv_curry_snd_toEHom _ k))

/-- The legs of a cone end at the diagram. -/
theorem coneLegs_one {K X : SSet.{u}} {p : K ⟶ X} (c : (coneSpace p) _⦋0⦌) (k : K _⦋0⦌) :
    evv (stdSimplex.obj₀Equiv.symm 1) (evv k (coneLegs c)) = p.app _ k := by
  have h : ((ihom K).map (X.evVertex 1)).app _ (coneLegs c) =
      (const (diagramVertex (p ≫ X.toEHomStdSimplexZero))).app _ (coneApex c) :=
    congrArg ((snd _ _ : ((ihom K).obj (sHom Δ[0] X)) ⊗ ((ihom K).obj (sHom Δ[0] X)) ⟶ _).app _)
      (congrArg (fun φ => φ.app _ c) (pullback.condition (f :=
      lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)))))
  rw [const_app_zero] at h
  exact (evv_map_evVertex 1 _ k).symm.trans ((congrArg (fun L => evv pt₀ (evv k L)) h).trans
    (evv_diagramVertex_toEHom p k))

/-- The vertex `(a, b)` of the naturality square of a cocone along `e`. -/
theorem coconeSquare_app {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌)
    (e : Δ[1] ⟶ K) (a b : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (coconeSquare c e).app _ (a, b) = evv a (evv (e.app _ b) (coconeLegs c)) := by
  change evv a (evv (e.app _ b) ((yonedaEquiv.symm (coconeLegs c)).app _
    ((stdSimplex.isTerminalObj₀.from _ : (Δ[1] : SSet.{u}) ⟶ Δ[0]).app _ b))) = _
  have ht : (stdSimplex.isTerminalObj₀.from _ : (Δ[1] : SSet.{u}) ⟶ Δ[0]).app _ b =
      yonedaEquiv (𝟙 _) := stdSimplex_zero_eq _ _
  rw [ht, yonedaEquiv_symm_app_id]

/-- The vertex `(a, b)` of the naturality square of a cone along `e`. -/
theorem coneSquare_app {K X : SSet.{u}} {p : K ⟶ X} (c : (coneSpace p) _⦋0⦌)
    (e : Δ[1] ⟶ K) (a b : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (coneSquare c e).app _ (a, b) = evv a (evv (e.app _ b) (coneLegs c)) := by
  change evv a (evv (e.app _ b) ((yonedaEquiv.symm (coneLegs c)).app _
    ((stdSimplex.isTerminalObj₀.from _ : (Δ[1] : SSet.{u}) ⟶ Δ[0]).app _ b))) = _
  have ht : (stdSimplex.isTerminalObj₀.from _ : (Δ[1] : SSet.{u}) ⟶ Δ[0]).app _ b =
      yonedaEquiv (𝟙 _) := stdSimplex_zero_eq _ _
  rw [ht, yonedaEquiv_symm_app_id]

/-- The vertex `k` of the triangle `(a, b, c)` of `Δ[1]`. -/
theorem vtx_triangle (a b c : Fin 2) (hab : a ≤ b) (hbc : b ≤ c) (k : Fin 3) :
    vtx (n := op ⦋2⦌) k (stdSimplex.triangle.{u} a b c hab hbc) =
      stdSimplex.obj₀Equiv.symm (![a, b, c] k) :=
  stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; rfl)

/-- The vertex `k` of a triangle of a square `s`. -/
theorem vtx_squareTriangle {X : SSet.{u}} (s : Δ[1] ⊗ Δ[1] ⟶ X) (i : Fin 2) (k : Fin 3) :
    vtx (n := op ⦋2⦌) k (squareTriangle s i) =
      s.app _ (stdSimplex.obj₀Equiv.symm (![0, 1 - i, 1] k),
        stdSimplex.obj₀Equiv.symm (![0, i, 1] k)) := by
  have hv : ∀ (Y : SSet.{u}) (σ : Y _⦋2⦌),
      (yonedaEquiv.symm σ).app _ (vtx (n := op ⦋2⦌) k (yonedaEquiv (𝟙 Δ[2]))) =
        vtx (n := op ⦋2⦌) k σ := fun Y σ => by
    rw [yonedaEquiv_symm_app_vertex]
    rfl
  change vtx (n := op ⦋2⦌) k ((lift _ _ ≫ s).app _ (yonedaEquiv (𝟙 Δ[2]))) = _
  rw [vtx_app]
  change s.app _ ((yonedaEquiv.symm _).app _ (vtx (n := op ⦋2⦌) k (yonedaEquiv (𝟙 Δ[2]))),
    (yonedaEquiv.symm _).app _ (vtx (n := op ⦋2⦌) k (yonedaEquiv (𝟙 Δ[2])))) = _
  rw [hv, hv, vtx_triangle, vtx_triangle]

/-- FALSIFIER, cocones: the two triangles of the naturality square of a cocone have the vertex
triples `(p e₀, apex, apex)` and `(p e₀, p e₁, apex)`. -/
theorem h_coconeSquareVtx : H_coconeSquareVtx.{u} := fun {K X p} c e => by
  have hsq : ∀ (j k : Fin 2), (coconeSquare c e).app _
      (stdSimplex.obj₀Equiv.symm j, stdSimplex.obj₀Equiv.symm k) =
        if j = 0 then p.app _ (endpt e k) else coconeApex c := fun j k => by
    rw [coconeSquare_app]
    match j with
    | 0 => exact coconeLegs_zero c _
    | 1 => exact coconeLegs_one c _
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> rw [vtx_squareTriangle] <;>
    exact (hsq _ _).trans (by simp)

/-- FALSIFIER, cones: the two triangles of the naturality square of a cone have the vertex
triples `(apex, p e₀, p e₁)` and `(apex, apex, p e₁)`. -/
theorem h_coneSquareVtx : H_coneSquareVtx.{u} := fun {K X p} c e => by
  have hsq : ∀ (j k : Fin 2), (coneSquare c e).app _
      (stdSimplex.obj₀Equiv.symm j, stdSimplex.obj₀Equiv.symm k) =
        if j = 0 then coneApex c else p.app _ (endpt e k) := fun j k => by
    rw [coneSquare_app]
    match j with
    | 0 => exact coneLegs_zero c _
    | 1 => exact coneLegs_one c _
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> rw [vtx_squareTriangle] <;>
    exact (hsq _ _).trans (by simp)

end SSet.ChaoticNerve
