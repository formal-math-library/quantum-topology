/-
Thick surfaces have the homology of all surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.PartHomology
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.FlatStrips
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Joined

/-!
# The homology of thick surfaces

Surfaces become thick when long strips are glued to their boundaries. The thinnest strips are joined
to long ones by flat strips, and thick surfaces stay thick when flat strips are glued to them.  So
thick surfaces have the homology of all surfaces.

## Main definitions

* `StatementNotions.OpenModuli.flatStrips`: the oriented families of flat strips.

## Main results

* `StatementNotions.OpenModuli.isHomologyIso_thickSurfaces`
-/

open CategoryTheory Simplicial ChainFactorization Opposite Manifold
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open SurfaceFamily OrientedSimplicialSet

variable {L : Type u}

/-- Over an interval the thinnest strips become long ones, and all strips between them are flat. -/
theorem SurfaceFamily.exists_isFlatStrip {α : OpenClosedBoundary L} (hα : α.numClosed = 0) :
    ∃ P : SurfaceFamily α α 1, P.IsFlatStrip ∧ IsStrip (.refl α) (P.comap (Fin.succAbove 1)) ∧
      (P.comap (Fin.succAbove 0)).IsLongStrip := by
  have hq : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ fun b : ExtendedSimplex 1 =>
      2 * Real.smoothTransition (b.1 1) :=
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 1))).contMDiff.comp
      contMDiff_simplexVal
  have h7 : ∀ b : ExtendedSimplex 1, (2 * Real.smoothTransition (b.1 1)) ^ 2 < 7 := fun b => by
    nlinarith [Real.smoothTransition.nonneg (b.1 1), Real.smoothTransition.le_one (b.1 1)]
  obtain ⟨P, hP, hP'⟩ := exists_flatStrip (BoundaryIso.refl α) hα hq
  have h : P.IsFlatStrip := ⟨_, hq, h7, hP, fun b x =>
    (hP' b (h7 b) x).imp fun k ⟨z, hz⟩ => hz.imp (fun h => ⟨z, h⟩) fun h => ⟨z, h⟩⟩
  have h2 : ∀ b k z, P.outgoing k (ExtendedSimplex.map (Fin.succAbove (1 : Fin 2)) b) z =
      P.incoming k (ExtendedSimplex.map (Fin.succAbove (1 : Fin 2)) b) z := fun b k z =>
    ((hP k k _ z z).2 ⟨rfl, by simp [simplexMap_succAbove_one]⟩).symm
  refine ⟨P, h, ⟨fun k b z => h2 b k z, fun b x => ?_⟩, fun k k' b z w => ?_⟩
  · obtain ⟨k, z, h | h⟩ := hP' _ (h7 _) x
    exacts [⟨k, z, h⟩, ⟨k, z, (h2 b k z).symm.trans h⟩]
  · refine (hP k k' _ z w).trans ?_
    rw [(simplexMap_succAbove_zero b).2, Real.smoothTransition.one]
    norm_num

variable {T : OrientationTheory L} {α β : OpenBoundary L}

/-- A family that is isomorphic to a thick one is in the class of a thick one. -/
theorem exists_isThick_of_isIso {n : ℕ} (x : Σ X : SurfaceFamily α.1 β.1 n, T.Or X)
    (h : ∃ (Y : SurfaceFamily α.1 β.1 n) (φ : _), Y.IsThick ∧ IsIso x.1 Y φ) :
    ∃ y : Σ X : SurfaceFamily α.1 β.1 n, T.Or X, y.1.IsThick ∧
      (orientedSystem T).cls (α := α) (β := β) (n := n) y =
        (orientedSystem T).cls (α := α) (β := β) (n := n) x := by
  obtain ⟨Y, φ, hY, hφ⟩ := h
  obtain ⟨b, hb⟩ := T.exists_carries hφ x.2
  exact ⟨⟨Y, b⟩, hY, ((orientedSystem T).cls_eq_cls.2 ⟨φ, hφ, hb⟩).symm⟩

variable (hT : T.IsSmooth)

include hT in
/-- An oriented edge of flat strips from the thinnest strips to long strips. -/
theorem exists_edge_isFlatStrip (α : OpenBoundary L) :
    ∃ x : Σ X : SurfaceFamily α.1 α.1 1, T.Or X, x.1.IsFlatStrip ∧
      ((orientedSystem T).hom α α).simplices.δ 1 ((orientedSystem T).cls (n := 1) x) =
        (orientedSystem T).strip 0 (.refl _) ∧
      ((orientedSystem T).hom α α).degree
        (((orientedSystem T).hom α α).simplices.δ 0 ((orientedSystem T).cls (n := 1) x)) = 0 ∧
      (x.1.comap (Fin.succAbove 0)).IsLongStrip := by
  obtain ⟨X, h, hX, hX'⟩ := exists_isFlatStrip α.2
  obtain ⟨a, ha⟩ : ∃ a : T.Or X, T.comap (Fin.succAbove 1) a = T.one hX := by
    obtain ⟨a⟩ := hT.nonempty X
    rcases hT.eq_or_eq_neg (T.comap (Fin.succAbove 1) a) (T.one hX) with h | h
    · exact ⟨a, h⟩
    · exact ⟨T.neg a, by rw [T.comap_neg, h, T.neg_neg]⟩
  have h1 := ((orientedSystem T).map_cls (α := α) (β := α) (n := 1) (SimplexCategory.δ 1)
    ⟨X, a⟩).trans ((orientedSystem T).strip_eq (α := α) (β := α) (n := 0) (e := .refl _)
      (x := (orientedSystem T).pull (c := ⦋0⦌) (c' := ⦋1⦌) (SimplexCategory.δ 1) ⟨X, a⟩)
        ⟨hX, ha⟩).symm
  refine ⟨⟨X, a⟩, h, h1, (OrientedSimplicialSet.degree_map _ (SimplexCategory.δ 0) _).trans ?_, hX'⟩
  rw [← OrientedSimplicialSet.degree_map _ (SimplexCategory.δ 1), h1]
  exact (orientedSystem T).category.degree_strip 0 _

/-- Composites with long strips are thick. -/
theorem exists_isThick_between_longStrips {x : Σ X : SurfaceFamily α.1 α.1 1, T.Or X}
    {y : Σ X : SurfaceFamily β.1 β.1 1, T.Or X} (hx : (x.1.comap (Fin.succAbove 0)).IsLongStrip)
    (hy : (y.1.comap (Fin.succAbove 0)).IsLongStrip) (hp hq) (n : ℕ)
    (σ : ((orientedSystem T).hom α β).simplices _⦋n⦌) :
    ∃ z : Σ X : SurfaceFamily α.1 β.1 n, T.Or X, z.1.IsThick ∧
      (orientedSystem T).cls (α := α) (β := β) (n := n) z = ((orientedSystem T).category.between
        (p := ((orientedSystem T).hom α α).simplices.δ 0 ((orientedSystem T).cls (n := 1) x))
        (q := ((orientedSystem T).hom β β).simplices.δ 0 ((orientedSystem T).cls (n := 1) y))
        hp hq).toFun n σ := by
  obtain ⟨a, rfl⟩ := (orientedSystem T).cls_surjective σ
  let θ : ⦋n⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0
  obtain ⟨Y, Z, i, j, i', j', hY, hZ, hZ'⟩ := exists_isThick a.1 hx hy θ.toOrderHom
  let e : ∀ {γ : OpenBoundary L}, (Σ X : SurfaceFamily γ.1 γ.1 1, T.Or X) →
      Σ X : SurfaceFamily γ.1 γ.1 n, T.Or X := fun w => (orientedSystem T).pull (c' := ⦋0⦌) θ
    ((orientedSystem T).pull (c := ⦋0⦌) (c' := ⦋1⦌) (SimplexCategory.δ 0) w)
  obtain ⟨b, hb⟩ := T.exists_glues hY (e x).2 a.2
  obtain ⟨z, hz⟩ := T.exists_glues hZ b (e y).2
  have key : ∀ {γ : OpenBoundary L} (w : Σ X : SurfaceFamily γ.1 γ.1 1, T.Or X),
      (orientedSystem T).cls (α := γ) (β := γ) (n := n) (e w) =
        ((orientedSystem T).hom γ γ).simplices.map θ.op
          (((orientedSystem T).hom γ γ).simplices.δ 0 ((orientedSystem T).cls (n := 1) w)) :=
    fun w => ((congrArg _ ((orientedSystem T).map_cls (n := 1) (SimplexCategory.δ 0) w)).trans
      ((orientedSystem T).map_cls θ _)).symm
  refine ⟨⟨Z, z⟩, hZ', ?_⟩
  refine ((orientedSystem T).comp_cls (x := ⟨Y, b⟩) (y := e y) (z := ⟨Z, z⟩)
    ⟨i', j', hZ, hz⟩).symm.trans
    (congrArg₂ _ (key y) ?_)
  exact ((orientedSystem T).comp_cls (x := e x) (y := a) (z := ⟨Y, b⟩) ⟨i, j, hY, hb⟩).symm.trans
    (congrArg _ (key x))

variable (T) in
/-- The oriented families of flat strips. -/
abbrev flatStrips (α : OpenBoundary L) : ((orientedSystem T).hom α α).simplices.Subcomplex :=
  (orientedSystem T).part (P := fun _ x => x.1.IsFlatStrip) fun θ _ h => h.comap θ.toOrderHom

theorem reverse_mem_flatStrips (α : OpenBoundary L) ⦃n : ℕ⦄ :
    ∀ σ ∈ (flatStrips T α).obj (op ⦋n⦌),
      ((orientedSystem T).hom α α).reverse σ ∈ (flatStrips T α).obj (op ⦋n⦌) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(orientedSystem T).reverse x, hx, ((orientedSystem T).reverse_cls x).symm⟩

include hT in
/-- **Thick surfaces** have the homology of all surfaces. -/
theorem isHomologyIso_thickSurfaces (K : Type u) [Field K] (d : ℤ) :
    IsHomologyIso (boundary K d (thickSurfaces T α β)) (boundary K d ((orientedSystem T).hom α β))
      (inclusion.mapChains K d) := by
  obtain ⟨x, hx, hx₁, hx₀, hx'⟩ := exists_edge_isFlatStrip hT α
  obtain ⟨y, hy, hy₁, hy₀, hy'⟩ := exists_edge_isFlatStrip hT β
  refine (orientedSystem T).category.isHomologyIso_inclusion (reverse_mem_flatStrips α)
    (reverse_mem_flatStrips β) ?_ ?_ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hx₁ hy₁ hx₀ hy₀
    fun n σ => exists_isThick_between_longStrips hx' hy' hx₀ hy₀ n σ
  · rintro n _ _ ⟨s, hs, rfl⟩ ⟨a, ha, rfl⟩
    obtain ⟨z, hz⟩ := (orientedSystem T).exists_isComposite s a
    obtain ⟨i, j, h, -⟩ := id hz
    obtain ⟨z', h1, h2⟩ := exists_isThick_of_isIso z (ha.exists_isIso_of_incoming hs h)
    exact ⟨z', h1, h2.trans ((orientedSystem T).comp_cls hz).symm⟩
  · rintro n _ _ ⟨s, hs, rfl⟩ ⟨a, ha, rfl⟩
    obtain ⟨z, hz⟩ := (orientedSystem T).exists_isComposite a s
    obtain ⟨i, j, h, -⟩ := id hz
    obtain ⟨z', h1, h2⟩ := exists_isThick_of_isIso z (ha.exists_isIso_of_outgoing hs h)
    exact ⟨z', h1, h2.trans ((orientedSystem T).comp_cls hz).symm⟩

end StatementNotions.OpenModuli
