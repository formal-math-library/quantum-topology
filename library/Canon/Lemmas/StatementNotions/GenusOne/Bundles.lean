/-
Vector bundles on a projective scheme, inside their generic fibres.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ChartFamily
import Canon.Lemmas.StatementNotions.GenusOne.ChartSpan
import Canon.Lemmas.StatementNotions.GenusOne.GradedDepth
import Mathlib.Algebra.Module.Projective

/-!
# Vector bundles on a projective scheme

## Main definition

* `StatementNotions.GenusOne.IsBundle`: the sections of a vector bundle on the charts.

## Main result

* `StatementNotions.GenusOne.isBundle_of_forall_mem_iff`: the bundle of a graded lattice.
-/

universe u

namespace StatementNotions.GenusOne

variable {R K V : Type u} [CommRing R] [Field K] [Algebra R K] [AddCommGroup V] [Module R V]
  [Module K V] [IsScalarTower R K V] {ι : Type} {x : ι → K}

/-- The submodules `C i` are the sections, on the charts `x i ≠ 0`, of a vector bundle on the
projective scheme with the homogeneous coordinates `x`, inside its generic fibre. -/
structure IsBundle (x : ι → K) (C : ∀ i, Submodule (chartRing R x i) V) : Prop where
  isChartFamily : IsChartFamily x fun i => (C i).restrictScalars R
  fg (i : ι) : (C i).FG
  projective (i : ι) : Module.Projective (chartRing R x i) (C i)
  span_eq_top (i : ι) : Submodule.span K (C i : Set V) = ⊤

variable {C : ∀ i, Submodule (chartRing R x i) V}

/-- A lattice that generates a submodule on a chart after a twist generates it finitely. -/
theorem fg_of_eq_span {i : ι} {Q : Submodule R V} (hQ : Q.FG) {c : K}
    {C : Submodule (chartRing R x i) V}
    (hC : C = Submodule.span (chartRing R x i) ((fun v => c • v) '' (Q : Set V))) : C.FG := by
  obtain ⟨T, hT⟩ := hQ.map ((LinearMap.lsmul K V c).restrictScalars R)
  refine ⟨T, ?_⟩
  rw [hC, ← Submodule.span_span_of_tower R, hT]
  rfl

omit [IsScalarTower R K V] in
theorem span_eq_top_of_eq_span {i : ι} {Q : Submodule R V} (hQ : Submodule.span K (Q : Set V) = ⊤)
    {c : K} (hc : c ≠ 0) {C : Submodule (chartRing R x i) V}
    (hC : C = Submodule.span (chartRing R x i) ((fun v => c • v) '' (Q : Set V))) :
    Submodule.span K (C : Set V) = ⊤ := by
  rw [← top_le_iff, ← hQ, Submodule.span_le]
  intro v hv
  rw [← inv_smul_smul₀ hc v]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hC ▸ Submodule.subset_span ⟨v, hv, rfl⟩))

/-- A graded lattice that is finitely generated in a large degree is finitely generated on every
chart. -/
theorem fg_of_forall_mem_iff [Fintype ι] {i : ι} (hx : x i ≠ 0) {Z : ℕ → Submodule R V}
    (hZ : ∀ n, ∀ w ∈ Z n, x i • w ∈ Z (n + 1)) {m : ℕ} (hZm : (Z m).FG)
    (hgen : ∀ n ≥ m, ∀ w ∈ Z (n + 1), ∃ v : ι → V, (∀ j, v j ∈ Z n) ∧ w = ∑ j, x j • v j)
    {C : Submodule (chartRing R x i) V} (hC : ∀ w, w ∈ C ↔ ∃ l, x i ^ l • w ∈ Z l) : C.FG := by
  obtain ⟨T, hT⟩ := hZm
  classical
  refine ⟨T.image fun v => (x i ^ m)⁻¹ • v, le_antisymm (Submodule.span_le.2 ?_) fun w hw => ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨v, hv, rfl⟩
    refine (hC _).2 ⟨m, ?_⟩
    rw [smul_inv_smul₀ (pow_ne_zero m hx)]
    exact hT ▸ Submodule.subset_span hv
  · obtain ⟨l, hl⟩ := (hC w).1 hw
    obtain ⟨l, hl⟩ := mem_chartLattice hZ hl
    have h1 := div_pow_smul_mem_span (R := R) (N := fun n => (Z n : Set V)) (i := i) 1 hgen
      (le_max_left m l) (hl _ (le_max_right m l))
    simp only [one_div] at h1
    rw [inv_smul_smul₀ (pow_ne_zero _ hx)] at h1
    refine Submodule.span_le.2 ?_ h1
    rintro _ ⟨v, hv, rfl⟩
    have h2 : Z m ≤ (((Submodule.span (chartRing R x i)
        ((T.image fun v => (x i ^ m)⁻¹ • v : Finset V) : Set V)).restrictScalars R).comap
          ((LinearMap.lsmul K V (x i ^ m)⁻¹).restrictScalars R)) := by
      rw [← hT, Submodule.span_le]
      exact fun v hv => Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv))
    exact h2 hv

/-- **The bundle of a graded lattice.** -/
theorem isBundle_of_forall_mem_iff [Fintype ι] (hx : ∀ i, x i ≠ 0) {Z : ℕ → Submodule R V}
    (hZ : ∀ i n, ∀ w ∈ Z n, x i • w ∈ Z (n + 1)) {m : ℕ} (hZm : (Z m).FG)
    (hgen : ∀ n ≥ m, ∀ w ∈ Z (n + 1), ∃ v : ι → V, (∀ j, v j ∈ Z n) ∧ w = ∑ j, x j • v j)
    (hC : ∀ i w, w ∈ C i ↔ ∃ l, x i ^ l • w ∈ Z l)
    (hproj : ∀ i, Module.Projective (chartRing R x i) (C i))
    (htop : ∀ i, Submodule.span K (C i : Set V) = ⊤) : IsBundle x C where
  isChartFamily :=
    { ne_zero := hx
      smul_mem := fun i j w hw =>
        (C i).smul_mem (⟨x j / x i, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : chartRing R x i) hw
      exists_smul_mem := fun i j w hw => by
        obtain ⟨l, hl⟩ := (hC i w).1 hw
        refine ⟨l, (hC j _).2 ⟨l, ?_⟩⟩
        rwa [smul_smul, div_pow, mul_div_cancel₀ _ (pow_ne_zero l (hx j))] }
  fg i := fg_of_forall_mem_iff (hx i) (hZ i) hZm hgen (hC i)
  projective := hproj
  span_eq_top := htop

end StatementNotions.GenusOne
