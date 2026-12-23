import Canon.Lemmas.Links3.Proofs.QuantumTrace.BalancedForm
import Canon.Lemmas.QuantumTrace.FareyHiatt.Transfer
import Canon.Published3.QuantumTrace.ReindexingChange

/-!
# The coordinate change of a re-indexing on a Farey set and on the surface

The proofs on Hiatt's coordinate changes read an ideal triangulation on its lift to the universal
cover, a Farey set, and use the coordinate change `FareySet.IdealTriangulation.hiattReindexHom` of a
re-indexing of its edges.  Through the identification of the square root fraction algebras of the
lift and of the surface it is the official coordinate change of the re-indexing.

## Main results

* `Published3.Links.ReindexingChange.reindexingChange_toBalancedFraction`
* `Published3.Links.ReindexingChange.exists_reindexingChange_eq`
-/

open FareySet FareySet.IdealTriangulation Skein

namespace Published3.Links.ReindexingChange

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] {F : Type*} [Fintype F]
  {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ)

omit [Fintype ι] [Fintype F] in
/-- The re-indexing of a lift of a triangulation lies over the re-indexed triangulation. -/
theorem liesOver_reindex {T : FareySet.IdealTriangulation G p cusp ι}
    {T₀ : Surface.IdealTriangulation S F ι} (h : LiesOver G T.label T₀.side) (α : Equiv.Perm ι) :
    LiesOver G (T.reindex α).label (T₀.relabel α.symm).side := by
  obtain ⟨π, h1, h2, h3, h4⟩ := h
  have hc : ∀ {v x y : C}, IsCorner (T.reindex α).label v x y ↔ IsCorner T.label v x y := by
    intro v x y
    simp [IsCorner, FareySet.IdealTriangulation.reindex]
  refine ⟨π, fun v x y h => ?_, fun v x y h => h2 v x y (hc.1 h), fun c => ?_,
    fun v x y v' x' y' h h' => h4 v x y v' x' y' (hc.1 h) (hc.1 h')⟩
  · change (T.label s(v, x)).map α.symm = _
    rw [h1 v x y (hc.1 h), Surface.IdealTriangulation.relabel_side]
    rfl
  · obtain ⟨v, x, y, h, e⟩ := h3 c
    exact ⟨v, x, y, hc.2 h, e⟩

/-- **The coordinate change of a re-indexing.**  Let `T` be a triangulation on a Farey set that lies
over the ideal triangulation `T₀` of the surface.  Through the identifications of the square root
fraction algebras, the coordinate change of the re-indexing of `T` by `α` is the official coordinate
change of the re-indexing of `T₀` by `α`. -/
theorem reindexingChange_toBalancedFraction {T : FareySet.IdealTriangulation G p cusp ι}
    {T₀ : Surface.IdealTriangulation S F ι} (h : LiesOver G T.label T₀.side) (α : Equiv.Perm ι)
    (y : QuantumTorus.FractionField R ω (T.reindex α).balancedForm) :
    reindexingChange ω T₀ α
        (toBalancedFraction ω (T.reindex α) (T₀.relabel α.symm).side
          (BalancedForm.edgeForm_eq_of_liesOver _ (liesOver_reindex h α))
          (balancedExponents_eq_of_liesOver _ (liesOver_reindex h α)) y) =
      toBalancedFraction ω T T₀.side (BalancedForm.edgeForm_eq_of_liesOver _ h)
        (balancedExponents_eq_of_liesOver _ h) (hiattReindexHom ω T (T.reindex α) α rfl y) :=
  toBalancedFraction_hiattReindexHom ω _ _ _ _ α rfl (fun k hk x hx =>
    ChekhovFock.coe_reindexEquiv T₀.side _ α.symm _ _ _ ω k hk x hx) y

/-- Every triangulation on a Farey set lies over an ideal triangulation of the surface, and through
the identifications its coordinate changes of re-indexings are the official ones. -/
theorem exists_reindexingChange_eq (T : FareySet.IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι) (h : LiesOver G T.label T₀.side),
      ∀ (α : Equiv.Perm ι) (y : QuantumTorus.FractionField R ω (T.reindex α).balancedForm),
        hiattReindexHom ω T (T.reindex α) α rfl y =
          (toBalancedFraction ω T T₀.side (BalancedForm.edgeForm_eq_of_liesOver _ h)
            (balancedExponents_eq_of_liesOver _ h)).symm
            (reindexingChange ω T₀ α
              (toBalancedFraction ω (T.reindex α) (T₀.relabel α.symm).side
                (BalancedForm.edgeForm_eq_of_liesOver _ (liesOver_reindex h α))
                (balancedExponents_eq_of_liesOver _ (liesOver_reindex h α)) y)) := by
  obtain ⟨n, T₀, h⟩ := T.exists_liesOver
  exact ⟨n, T₀, h, fun α y => ((AlgEquiv.symm_apply_eq _).2
    (reindexingChange_toBalancedFraction ω h α y)).symm⟩

end Published3.Links.ReindexingChange
