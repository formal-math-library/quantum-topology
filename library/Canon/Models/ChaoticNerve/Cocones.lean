import Canon.Models.ChaoticNerve.Squares

universe u

noncomputable section

namespace SSet.ChaoticNerve

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SimplicialCategory

/-- The vertex of a pullback named by two vertices with the same image in a chaotic base (data,
built directly from the two vertices). -/
def pullbackVertex {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} (hC : IsChaotic C) (a : A _⦋0⦌)
    (b : B _⦋0⦌) (h : f.app _ a = g.app _ b) : (pullback f g) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm a) (yonedaEquiv.symm b) (hC.hom_ext fun t => by
    obtain rfl : t = yonedaEquiv (𝟙 _) := stdSimplex_zero_eq _ _
    change f.app _ ((yonedaEquiv.symm a).app _ (yonedaEquiv (𝟙 _))) =
      g.app _ ((yonedaEquiv.symm b).app _ (yonedaEquiv (𝟙 _)))
    rw [yonedaEquiv_symm_app_id, yonedaEquiv_symm_app_id]
    exact h))

/-- The first projection of `pullbackVertex hC a b h` is `a`. -/
theorem pullbackVertex_fst {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} (hC : IsChaotic C)
    (a : A _⦋0⦌) (b : B _⦋0⦌) (h : f.app _ a = g.app _ b) :
    (pullback.fst f g).app _ (pullbackVertex hC a b h) = a :=
  (congrArg yonedaEquiv (pullback.lift_fst _ _ _)).trans (Equiv.apply_symm_apply _ _)

/-- The second projection of `pullbackVertex hC a b h` is `b`. -/
theorem pullbackVertex_snd {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C} (hC : IsChaotic C)
    (a : A _⦋0⦌) (b : B _⦋0⦌) (h : f.app _ a = g.app _ b) :
    (pullback.snd f g).app _ (pullbackVertex hC a b h) = b :=
  (congrArg yonedaEquiv (pullback.lift_snd _ _ _)).trans (Equiv.apply_symm_apply _ _)

/-- `(Y^{Δ¹})^K` is chaotic when `Y` is. -/
theorem isChaotic_legs {K Y : SSet.{u}} (hY : IsChaotic Y) :
    IsChaotic ((ihom K).obj (sHom Δ[1] Y)) :=
  h_ihom K (sHom Δ[1] Y) (h_ihom Δ[1] Y hY)

/-- `(Y^{Δ⁰})^K × (Y^{Δ⁰})^K` is chaotic when `Y` is. -/
theorem isChaotic_ends {K Y : SSet.{u}} (hY : IsChaotic Y) :
    IsChaotic (((ihom K).obj (sHom Δ[0] Y)) ⊗ ((ihom K).obj (sHom Δ[0] Y))) :=
  h_tensor _ _ (h_ihom K (sHom Δ[0] Y) (h_ihom Δ[0] Y hY))
    (h_ihom K (sHom Δ[0] Y) (h_ihom Δ[0] Y hY))

/-- The simplicial set of cocones under a diagram in a chaotic simplicial set is chaotic. -/
theorem isChaotic_coconeSpace {K Y : SSet.{u}} (p : K ⟶ Y) (hY : IsChaotic Y) :
    IsChaotic (coconeSpace p) :=
  h_pullback _ _ (isChaotic_legs hY) hY (isChaotic_ends hY)

/-- The simplicial set of cones over a diagram in a chaotic simplicial set is chaotic. -/
theorem isChaotic_coneSpace {K Y : SSet.{u}} (p : K ⟶ Y) (hY : IsChaotic Y) :
    IsChaotic (coneSpace p) :=
  h_pullback _ _ (isChaotic_legs hY) hY (isChaotic_ends hY)

/-- H5: every cocone in a chaotic simplicial set is a colimit cocone. -/
theorem h_coconeInitial : H_coconeInitial.{u} := fun p hY c =>
  (h_zero _ (isChaotic_coconeSpace p hY) c).1

/-- Every cone in a chaotic simplicial set is a limit cone (dual of H5). -/
theorem h_coneTerminal : H_coneTerminal.{u} := fun p hY c =>
  (h_zero _ (isChaotic_coneSpace p hY) c).2

/-- A vertex of `(Y^{Δ⁰})^K`, `Y` chaotic, is determined by its values at the vertices of `K`. -/
theorem ends_vertex_ext {K Y : SSet.{u}} (hY : IsChaotic Y)
    {v w : ((ihom K).obj (sHom Δ[0] Y)) _⦋0⦌}
    (h : ∀ k : K _⦋0⦌, evv pt₀ (evv k v) = evv pt₀ (evv k w)) : v = w :=
  ihom_vertex_ext (h_ihom Δ[0] Y hY) fun k => ihom_vertex_ext hY fun t => by
    obtain rfl : t = pt₀ := stdSimplex_zero_eq _ _
    exact h k

/-- In a chaotic `Y` there are legs `K ⟶ Y^{Δ¹}` with any values at the vertices. -/
theorem exists_legs {K Y : SSet.{u}} (hY : IsChaotic Y) (φ : K _⦋0⦌ → Fin 2 → Y _⦋0⦌) :
    ∃ L : ((ihom K).obj (sHom Δ[1] Y)) _⦋0⦌,
      ∀ k i, evv (stdSimplex.obj₀Equiv.symm i) (evv k L) = φ k i := by
  obtain ⟨h, hh⟩ := (hY (Δ[1] ⊗ (K ⊗ Δ[0]))).2 fun x => φ x.2.1 (stdSimplex.obj₀Equiv x.1)
  refine ⟨(curry (curry h)).app _ pt₀, fun k i => ?_⟩
  exact ((congrArg (evv _) (evv_curry (curry h) k pt₀)).trans (evv_curry h _ _)).trans
    ((congrFun hh (stdSimplex.obj₀Equiv.symm i, (k, pt₀))).trans
      (congrArg (φ k) (stdSimplex.obj₀Equiv.{u}.apply_symm_apply i)))

/-- The cocone under `p` in a chaotic `Y` with legs `L` from `p` to the apex `x` (data, built
directly from `L` and `x`). -/
def coconeMk {K Y : SSet.{u}} {p : K ⟶ Y} (hY : IsChaotic Y)
    (L : ((ihom K).obj (sHom Δ[1] Y)) _⦋0⦌) (x : Y _⦋0⦌)
    (h₀ : ∀ k, evv (stdSimplex.obj₀Equiv.symm 0) (evv k L) = p.app _ k)
    (h₁ : ∀ k, evv (stdSimplex.obj₀Equiv.symm 1) (evv k L) = x) : (coconeSpace p) _⦋0⦌ :=
  pullbackVertex (isChaotic_ends hY) L x (Prod.ext
    (show ((ihom K).map (Y.evVertex 0)).app _ L =
        (const (diagramVertex (p ≫ Y.toEHomStdSimplexZero))).app _ x by
      rw [const_app_zero]
      exact ends_vertex_ext hY fun k =>
        ((evv_map_evVertex 0 L k).trans (h₀ k)).trans (evv_diagramVertex_toEHom p k).symm)
    (show ((ihom K).map (Y.evVertex 1)).app _ L =
        (curry (snd K Y ≫ Y.toEHomStdSimplexZero)).app _ x from
      ends_vertex_ext hY fun k =>
        ((evv_map_evVertex 1 L k).trans (h₁ k)).trans (evv_curry_snd_toEHom x k).symm))

/-- The cone over `p` in a chaotic `Y` with legs `L` from the apex `x` to `p` (data, built
directly from `L` and `x`). -/
def coneMk {K Y : SSet.{u}} {p : K ⟶ Y} (hY : IsChaotic Y)
    (L : ((ihom K).obj (sHom Δ[1] Y)) _⦋0⦌) (x : Y _⦋0⦌)
    (h₀ : ∀ k, evv (stdSimplex.obj₀Equiv.symm 0) (evv k L) = x)
    (h₁ : ∀ k, evv (stdSimplex.obj₀Equiv.symm 1) (evv k L) = p.app _ k) : (coneSpace p) _⦋0⦌ :=
  pullbackVertex (isChaotic_ends hY) L x (Prod.ext
    (show ((ihom K).map (Y.evVertex 0)).app _ L =
        (curry (snd K Y ≫ Y.toEHomStdSimplexZero)).app _ x from
      ends_vertex_ext hY fun k =>
        ((evv_map_evVertex 0 L k).trans (h₀ k)).trans (evv_curry_snd_toEHom x k).symm)
    (show ((ihom K).map (Y.evVertex 1)).app _ L =
        (const (diagramVertex (p ≫ Y.toEHomStdSimplexZero))).app _ x by
      rw [const_app_zero]
      exact ends_vertex_ext hY fun k =>
        ((evv_map_evVertex 1 L k).trans (h₁ k)).trans (evv_diagramVertex_toEHom p k).symm))

/-- H6: in a chaotic simplicial set there is a cocone under every diagram, with any apex. -/
theorem h_coconeApex : H_coconeApex.{u} := fun {K _} p hY y => by
  obtain ⟨L, hL⟩ := exists_legs (K := K) hY fun k i => if i = 0 then p.app _ k else y
  exact ⟨coconeMk hY L y (fun k => (hL k 0).trans (if_pos rfl))
    (fun k => (hL k 1).trans (if_neg (by decide))), pullbackVertex_snd _ _ _ _⟩

/-- In a chaotic simplicial set there is a cone over every diagram, with any apex (dual of
H6). -/
theorem h_coneApex : H_coneApex.{u} := fun {K _} p hY y => by
  obtain ⟨L, hL⟩ := exists_legs (K := K) hY fun k i => if i = 0 then y else p.app _ k
  exact ⟨coneMk hY L y (fun k => (hL k 0).trans (if_pos rfl))
    (fun k => (hL k 1).trans (if_neg (by decide))), pullbackVertex_snd _ _ _ _⟩

/-- H7: every map into a chaotic simplicial set sends every cocone to a colimit. -/
theorem h_maps : H_maps.{u} := fun {K _ _} F _ c hY =>
  ⟨coconeMk hY (((ihom K).map ((ihom Δ[1]).map F)).app _ (coconeLegs c)) (F.app _ (coconeApex c))
    (fun k => ((congrArg (evv _) (evv_map ((ihom Δ[1]).map F) k (coconeLegs c))).trans
      (evv_map F _ _)).trans (congrArg (F.app _) (coconeLegs_zero c k)))
    (fun k => ((congrArg (evv _) (evv_map ((ihom Δ[1]).map F) k (coconeLegs c))).trans
      (evv_map F _ _)).trans (congrArg (F.app _) (coconeLegs_one c k))),
    pullbackVertex_snd _ _ _ _, pullbackVertex_fst _ _ _ _, h_coconeInitial _ hY _⟩

/-- H9: every square in a chaotic simplicial set is a pushout square. -/
theorem h_pushoutSq : H_pushoutSq.{u} := h_pushoutSq_of h_coconeInitial h_coconeApex

/-- H8: every square in a chaotic simplicial set is a pullback square. -/
theorem h_pullbackSq : H_pullbackSq.{u} := h_pullbackSq_of h_coneTerminal h_coneApex

/-- The chaotic nerve `N(Codiscrete S)` of an inhabited type is a stable ∞-category. -/
theorem isStableCategory_chaotic' {S : Type u} (s : S) : IsStableCategory (chaotic S) :=
  isStableCategory_chaotic h_chaotic h_zero h_pullbackSq h_pushoutSq s

end SSet.ChaoticNerve
