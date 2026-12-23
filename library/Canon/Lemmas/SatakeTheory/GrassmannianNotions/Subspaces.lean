import Canon.ClassicalLanglands.GrassmannianScheme
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Representable
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.SpanPoint

/-!
# The points of the Grassmannian over a field are the subspaces

Over a field `K` above `k` every point of the Grassmannian of `d`-dimensional subspaces of `k^ι` is
the point of a frame, and two frames have one point exactly when their rows have one span. So the
points over `K` are the `d`-dimensional subspaces of `K^ι`.

## Main results

* `SatakeTheory.exists_eq_chartPoint`: every point over a field comes from a frame.
* `SatakeTheory.chartPoint_eq_iff`: frames have the same point exactly when they span the same.
* `SatakeTheory.exists_equiv_subspaces`: the points over a field are the subspaces.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Grassmannian TopologicalSpace

universe u

namespace SatakeTheory

variable {k : Type u} [CommRing k] {ι : Type u} {d : ℕ} {K : Type u} [Field K] [Algebra k K]

variable (k K) in
/-- The spectrum of a field above `k`. -/
abbrev fieldPoint : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))

/-- Every point of the Grassmannian over a field is the point of a frame. -/
theorem exists_eq_chartPoint (φ : fieldPoint k K ⟶ grassmannianScheme k ι d) :
    ∃ (M : Matrix (Fin d) ι K) (J : Fin d → ι) (hJ : IsUnit (M.submatrix id J).det),
      φ.left = chartPoint M J hJ := by
  let f : Spec (CommRingCat.of K) ⟶ scheme k ι d := φ.left
  have hf : f ≫ toBase k ι d = Spec.map (CommRingCat.ofHom (algebraMap k K)) := Over.w φ
  let x : Spec (CommRingCat.of K) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)
  obtain ⟨J, hJ⟩ := Opens.mem_iSup.1 ((iSup_basicOpen_coordinate k ι d).ge (Opens.mem_top (f x)))
  let a := Proj.awayι (grading k ι d) _ (coordinate_mem_grading (k := k) J) one_pos
  have hr : Set.range f ⊆ Set.range a := by
    rintro _ ⟨y, rfl⟩
    obtain rfl : y = x := Subsingleton.elim (α := PrimeSpectrum K) _ _
    have : a.opensRange = Proj.basicOpen (grading k ι d) (coordinate J) :=
      Proj.opensRange_awayι _ _ _ _
    exact this.ge hJ
  obtain ⟨M, h, e⟩ := exists_chartPoint_eq J (IsOpenImmersion.lift a f hr)
    (by rw [← Category.assoc, IsOpenImmersion.lift_fac, hf])
  exact ⟨M, J, h, (IsOpenImmersion.lift_fac a f hr).symm.trans e⟩

/-- The rows of a frame span a subspace of dimension `d`. -/
theorem finrank_span_row {M : Matrix (Fin d) ι K} {J : Fin d → ι}
    (h : IsUnit (M.submatrix id J).det) :
    Module.finrank K (Submodule.span K (Set.range M.row)) = d := by
  have hli : LinearIndependent K (M.submatrix id J).row :=
    Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h)
  have hM : LinearIndependent K M.row :=
    LinearIndependent.of_comp (LinearMap.funLeft K K J) hli
  rw [finrank_span_eq_card hM, Fintype.card_fin]

variable [Fintype ι]

/-- Frames have the same point exactly when their rows have the same span. -/
theorem chartPoint_eq_iff {M M' : Matrix (Fin d) ι K} {J J' : Fin d → ι}
    (h : IsUnit (M.submatrix id J).det) (h' : IsUnit (M'.submatrix id J').det) :
    chartPoint (k := k) M J h = chartPoint M' J' h' ↔
      Submodule.span K (Set.range M.row) = Submodule.span K (Set.range M'.row) := by
  refine ⟨fun e => ?_, chartPoint_eq_of_span_eq h h'⟩
  have h'' := isUnit_minor_of_chartPoint_eq e
  have key := normalize_eq_of_chartPoint_eq (k := k) (h := h'') (h' := h')
    ((point_eq_point M _ _ _ _ _ _).trans e)
  have hspan : ∀ L : Matrix (Fin d) ι K, ∀ g : Matrix (Fin d) (Fin d) K,
      Submodule.span K (Set.range (g * L).row) ≤ Submodule.span K (Set.range L.row) := by
    intro L g
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have : (g * L).row i = ∑ j, g i j • L.row j := by
      ext c
      simp [Matrix.row, Matrix.mul_apply]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hle : ∀ {L L' : Matrix (Fin d) ι K}, IsUnit (L.submatrix id J').det →
      (L.submatrix id J')⁻¹ * L = (L'.submatrix id J')⁻¹ * L' →
      Submodule.span K (Set.range L.row) ≤ Submodule.span K (Set.range L'.row) := by
    intro L L' hL e
    have : L = (L.submatrix id J' * (L'.submatrix id J')⁻¹) * L' := by
      rw [Matrix.mul_assoc, ← e, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hL, Matrix.one_mul]
    conv_lhs => rw [this]
    exact hspan _ _
  exact le_antisymm (hle h'' key) (hle h' key.symm)

variable (k) in
/-- The point of a frame. -/
def framePoint (M : Matrix (Fin d) ι K) (J : Fin d → ι) (h : IsUnit (M.submatrix id J).det) :
    fieldPoint k K ⟶ grassmannianScheme k ι d :=
  Over.homMk (chartPoint M J h) (point_toBase M _ _ _)

variable (k ι d K) in
/-- **The points of the Grassmannian over a field are the subspaces of dimension `d`**, a frame
giving the span of its rows. -/
theorem exists_equiv_subspaces :
    ∃ e : (fieldPoint k K ⟶ grassmannianScheme k ι d) ≃
        {W : Submodule K (ι → K) // Module.finrank K W = d},
      ∀ (M : Matrix (Fin d) ι K) (J : Fin d → ι) (h : IsUnit (M.submatrix id J).det),
        (e (framePoint k M J h)).1 = Submodule.span K (Set.range M.row) := by
  choose M J hJ e using exists_eq_chartPoint (k := k) (ι := ι) (d := d) (K := K)
  let f : (fieldPoint k K ⟶ grassmannianScheme k ι d) →
      {W : Submodule K (ι → K) // Module.finrank K W = d} :=
    fun φ => ⟨Submodule.span K (Set.range (M φ).row), finrank_span_row (hJ φ)⟩
  have hf : ∀ (N : Matrix (Fin d) ι K) (L : Fin d → ι) (h : IsUnit (N.submatrix id L).det),
      (f (framePoint k N L h)).1 = Submodule.span K (Set.range N.row) := fun N L h =>
    (chartPoint_eq_iff (hJ _) h).1 (e (framePoint k N L h)).symm
  refine ⟨Equiv.ofBijective f ⟨fun φ ψ h => ?_, fun ⟨W, hW⟩ => ?_⟩, hf⟩
  · exact Over.OverMorphism.ext ((e φ).trans
      (((chartPoint_eq_iff (hJ φ) (hJ ψ)).2 (congrArg Subtype.val h)).trans (e ψ).symm))
  · subst hW
    obtain ⟨N, L, h, hN⟩ := exists_frame W
    exact ⟨framePoint k N L h, Subtype.ext ((hf N L h).trans hN)⟩

end SatakeTheory

end
