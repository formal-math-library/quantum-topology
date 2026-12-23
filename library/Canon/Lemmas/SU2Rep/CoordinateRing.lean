import Canon.SU2Rep.CoordinateRing
import Canon.Lemmas.AlgebraicSet.Basic
import Canon.Lemmas.SU2Rep.Invariants
import Canon.Lemmas.SU2Rep.SU2

/-!
# The real algebraic set `Hom(Γ, SU(2))`: first properties

The non-vanishing loci of polynomial functions form a basis, closed sets are the common zero loci
of families of polynomial functions, points are closed, the locus where two values of `ρ` commute
is closed, and composition with a group homomorphism is continuous.

Further sections: generic values of `h¹ - h⁰`, with examples; upper semicontinuity of `h⁰` and of
`h¹ - h⁰` for finitely generated groups; rational families of representations, whose ranges are
irreducible; the generic value on free abelian groups.
-/

namespace SU2Rep

open Matrix Topology AlgebraicSet

variable {Γ Γ' : Type*} [Group Γ] [Group Γ']

/-- The real part of a matrix entry of `ρ(g)` is a polynomial function of `ρ`. -/
theorem re_mem_coordinateRing (g : Γ) (i j : Fin 2) :
    (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ((ρ g).1 i j).re) ∈ coordinateRing Γ :=
  Algebra.subset_adjoin ⟨g, i, j, Or.inl rfl⟩

/-- The imaginary part of a matrix entry of `ρ(g)` is a polynomial function of `ρ`. -/
theorem im_mem_coordinateRing (g : Γ) (i j : Fin 2) :
    (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ((ρ g).1 i j).im) ∈ coordinateRing Γ :=
  Algebra.subset_adjoin ⟨g, i, j, Or.inr rfl⟩

/-- The non-vanishing locus of a polynomial function is open. -/
theorem isOpen_ne_zero {f : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → ℝ}
    (hf : f ∈ coordinateRing Γ) : IsOpen[zariskiTopology (coordinateRing Γ)] {ρ | f ρ ≠ 0} := by
  rw [zariskiTopology_eq_generateFrom]
  exact TopologicalSpace.GenerateOpen.basic _ ⟨f, hf, rfl⟩

/-- The zero locus of a polynomial function is closed. -/
theorem isClosed_eq_zero {f : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → ℝ}
    (hf : f ∈ coordinateRing Γ) : IsClosed[zariskiTopology (coordinateRing Γ)] {ρ | f ρ = 0} := by
  let := zariskiTopology (coordinateRing Γ)
  have h : {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ | f ρ = 0} = {ρ | f ρ ≠ 0}ᶜ := by
    ext ρ
    simp
  rw [h]
  exact (isOpen_ne_zero hf).isClosed_compl

/-- The non-vanishing loci of polynomial functions form a basis of the Zariski topology. -/
theorem isTopologicalBasis_ne_zero :
    @TopologicalSpace.IsTopologicalBasis _ (zariskiTopology (coordinateRing Γ))
      {U | ∃ f ∈ coordinateRing Γ, U = {ρ | f ρ ≠ 0}} := by
  let := zariskiTopology (coordinateRing Γ)
  refine ⟨?_, ?_, zariskiTopology_eq_generateFrom _⟩
  · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ ρ ⟨hρf, hρg⟩
    refine ⟨{ρ | (f * g) ρ ≠ 0}, ⟨f * g, (coordinateRing Γ).mul_mem hf hg, rfl⟩,
      mul_ne_zero hρf hρg, ?_⟩
    intro σ hσ
    exact ⟨left_ne_zero_of_mul hσ, right_ne_zero_of_mul hσ⟩
  · rw [Set.eq_univ_iff_forall]
    intro ρ
    exact ⟨{ρ | (1 : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → ℝ) ρ ≠ 0},
      ⟨1, (coordinateRing Γ).one_mem, rfl⟩, one_ne_zero⟩

/-- A set is Zariski-closed exactly when it is the common zero locus of a family of polynomial
functions. -/
theorem isClosed_iff_exists_zeroLocus {Z : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)} :
    IsClosed[zariskiTopology (coordinateRing Γ)] Z ↔
      ∃ S : Set ((Γ →* specialUnitaryGroup (Fin 2) ℂ) → ℝ), S ⊆ coordinateRing Γ ∧
        Z = {ρ | ∀ f ∈ S, f ρ = 0} := by
  let := zariskiTopology (coordinateRing Γ)
  constructor
  · intro hZ
    refine ⟨{f | f ∈ coordinateRing Γ ∧ ∀ ρ ∈ Z, f ρ = 0}, fun f hf => hf.1, ?_⟩
    ext ρ
    constructor
    · intro hρ f hf
      exact hf.2 ρ hρ
    · intro hρ
      by_contra hρZ
      obtain ⟨_, ⟨f, hf, rfl⟩, hρf, hfZ⟩ :=
        (isTopologicalBasis_ne_zero (Γ := Γ)).exists_subset_of_mem_open
          (show ρ ∈ Zᶜ from hρZ) hZ.isOpen_compl
      refine hρf (hρ f ⟨hf, fun σ hσ => ?_⟩)
      by_contra hσf
      exact hfZ hσf hσ
  · rintro ⟨S, hS, rfl⟩
    have h : {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ | ∀ f ∈ S, f ρ = 0} =
        ⋂ f ∈ S, {ρ | f ρ = 0} := by
      ext ρ
      simp
    rw [h]
    exact isClosed_biInter fun f hf => isClosed_eq_zero (hS hf)

/-- The set of representations with a prescribed value at a group element is Zariski-closed. -/
theorem isClosed_setOf_apply_eq (g : Γ) (A : specialUnitaryGroup (Fin 2) ℂ) :
    IsClosed[zariskiTopology (coordinateRing Γ)]
      {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ | ρ g = A} := by
  let := zariskiTopology (coordinateRing Γ)
  have h : {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ | ρ g = A} =
      ⋂ (i : Fin 2) (j : Fin 2), ({ρ | ((ρ g).1 i j).re - (A.1 i j).re = 0} ∩
        {ρ | ((ρ g).1 i j).im - (A.1 i j).im = 0}) := by
    ext ρ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, sub_eq_zero]
    constructor
    · rintro rfl i j
      exact ⟨rfl, rfl⟩
    · intro h
      apply Subtype.ext
      ext i j
      exact Complex.ext (h i j).1 (h i j).2
  rw [h]
  refine isClosed_iInter fun i => isClosed_iInter fun j => IsClosed.inter ?_ ?_
  · exact isClosed_eq_zero ((coordinateRing Γ).sub_mem (re_mem_coordinateRing g i j)
      ((coordinateRing Γ).algebraMap_mem _))
  · exact isClosed_eq_zero ((coordinateRing Γ).sub_mem (im_mem_coordinateRing g i j)
      ((coordinateRing Γ).algebraMap_mem _))

/-- Points of `Hom(Γ, SU(2))` are Zariski-closed. -/
theorem isClosed_singleton_zariski (ρ₀ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    IsClosed[zariskiTopology (coordinateRing Γ)] {ρ₀} := by
  let := zariskiTopology (coordinateRing Γ)
  have h : ({ρ₀} : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) = ⋂ g : Γ, {ρ | ρ g = ρ₀ g} := by
    ext ρ
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h g => by rw [h], fun h => MonoidHom.ext h⟩
  rw [h]
  exact isClosed_iInter fun g => isClosed_setOf_apply_eq g (ρ₀ g)

/-- The Zariski topology is `T₁`. -/
theorem t1Space_zariski : @T1Space _ (zariskiTopology (coordinateRing Γ)) :=
  @T1Space.mk _ (zariskiTopology (coordinateRing Γ)) isClosed_singleton_zariski

/-- The set of representations for which two given group elements have commuting images is
Zariski-closed. -/
theorem isClosed_setOf_commute (g h : Γ) :
    IsClosed[zariskiTopology (coordinateRing Γ)]
      {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ | ρ g * ρ h = ρ h * ρ g} := by
  have e : {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ | ρ g * ρ h = ρ h * ρ g} =
      {ρ | ρ (g * h * g⁻¹ * h⁻¹) = 1} := by
    ext ρ
    simp only [Set.mem_ofPred_eq, map_mul, map_inv]
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  rw [e]
  exact isClosed_setOf_apply_eq _ 1

/-- The set of representations with non-abelian image is Zariski-open. -/
theorem isOpen_setOf_exists_not_commute :
    IsOpen[zariskiTopology (coordinateRing Γ)]
      {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ | ∃ g h : Γ, ρ g * ρ h ≠ ρ h * ρ g} := by
  let := zariskiTopology (coordinateRing Γ)
  have e : {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ | ∃ g h : Γ, ρ g * ρ h ≠ ρ h * ρ g} =
      ⋃ (g : Γ) (h : Γ), {ρ | ρ g * ρ h = ρ h * ρ g}ᶜ := by
    ext ρ
    simp
  rw [e]
  exact isOpen_iUnion fun g => isOpen_iUnion fun h => (isClosed_setOf_commute g h).isOpen_compl

/-- Composition with a group homomorphism maps polynomial functions to polynomial functions. -/
theorem comp_mem_coordinateRing (φ : Γ' →* Γ) {f : (Γ' →* specialUnitaryGroup (Fin 2) ℂ) → ℝ}
    (hf : f ∈ coordinateRing Γ') :
    (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => f (ρ.comp φ)) ∈ coordinateRing Γ := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨g, i, j, rfl | rfl⟩ := hf
    · exact re_mem_coordinateRing (φ g) i j
    · exact im_mem_coordinateRing (φ g) i j
  | algebraMap r => exact (coordinateRing Γ).algebraMap_mem r
  | add f g _ _ hf hg => exact (coordinateRing Γ).add_mem hf hg
  | mul f g _ _ hf hg => exact (coordinateRing Γ).mul_mem hf hg

/-- Restriction along a group homomorphism is continuous for the Zariski topologies. -/
theorem continuous_comp_zariski (φ : Γ' →* Γ) :
    Continuous[zariskiTopology (coordinateRing Γ), zariskiTopology (coordinateRing Γ')]
      (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ρ.comp φ) := by
  rw [zariskiTopology_eq_generateFrom (coordinateRing Γ')]
  let := zariskiTopology (coordinateRing Γ)
  rw [continuous_generateFrom_iff]
  rintro _ ⟨f, hf, rfl⟩
  exact isOpen_ne_zero (comp_mem_coordinateRing φ hf)

/-- Along a family of representations whose matrix entries depend continuously on a parameter,
every polynomial function is continuous. -/
theorem continuous_comp_of_mem_coordinateRing {X : Type*} [TopologicalSpace X]
    (τ : X → (Γ →* specialUnitaryGroup (Fin 2) ℂ))
    (hτ : ∀ (g : Γ) (i j : Fin 2), Continuous fun x => (τ x g).1 i j)
    {f : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → ℝ} (hf : f ∈ coordinateRing Γ) :
    Continuous fun x => f (τ x) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨g, i, j, rfl | rfl⟩ := hf
    · exact Complex.continuous_re.comp (hτ g i j)
    · exact Complex.continuous_im.comp (hτ g i j)
  | algebraMap r => exact continuous_const
  | add f g _ _ hf hg => exact hf.add hg
  | mul f g _ _ hf hg => exact hf.mul hg

/-- Along a family of representations whose matrix entries depend continuously on a parameter,
the preimage of a Zariski-open set is open. -/
theorem isOpen_preimage_of_isOpen_zariski {X : Type*} [TopologicalSpace X]
    (τ : X → (Γ →* specialUnitaryGroup (Fin 2) ℂ))
    (hτ : ∀ (g : Γ) (i j : Fin 2), Continuous fun x => (τ x g).1 i j)
    {U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hU : IsOpen[zariskiTopology (coordinateRing Γ)] U) :
    IsOpen (τ ⁻¹' U) := by
  have hc : @Continuous _ _ _ (zariskiTopology (coordinateRing Γ)) τ := by
    rw [zariskiTopology_eq_generateFrom (coordinateRing Γ)]
    rw [continuous_generateFrom_iff]
    rintro _ ⟨f, hf, rfl⟩
    exact (isOpen_compl_singleton (x := (0 : ℝ))).preimage
      (continuous_comp_of_mem_coordinateRing τ hτ hf)
  exact @IsOpen.preimage _ _ _ (zariskiTopology (coordinateRing Γ)) τ hc U hU

/-- The matrix entries of the values of the representations of `ℤ` generated by `torus t` depend
continuously on `t`. -/
theorem continuous_zpowersHom_torus_apply (g : Multiplicative ℤ) (i j : Fin 2) :
    Continuous fun t : ℝ => ((zpowersHom (specialUnitaryGroup (Fin 2) ℂ) (torus t)) g).1 i j := by
  have h : ∀ t : ℝ, (zpowersHom (specialUnitaryGroup (Fin 2) ℂ) (torus t)) g =
      torus ((Multiplicative.toAdd g : ℤ) * t) := fun t => by
    rw [zpowersHom_apply, torus_zpow]
  simp only [h]
  exact (continuous_torus_apply i j).comp (continuous_const.mul continuous_id)

/-- The representation of `ℤ` that sends the generator to `diag(i, -i)` is not an open point of
`Hom(ℤ, SU(2))` for the Zariski topology. -/
theorem not_isOpen_singleton_zpowersHom_diagI :
    ¬ IsOpen[zariskiTopology (coordinateRing (Multiplicative ℤ))]
      {zpowersHom (specialUnitaryGroup (Fin 2) ℂ) diagI} := by
  intro h
  have ho := isOpen_preimage_of_isOpen_zariski
    (fun t : ℝ => zpowersHom (specialUnitaryGroup (Fin 2) ℂ) (torus t))
    continuous_zpowersHom_torus_apply h
  have hmem : Real.pi / 2 ∈ (fun t : ℝ => zpowersHom (specialUnitaryGroup (Fin 2) ℂ) (torus t)) ⁻¹'
      {zpowersHom (specialUnitaryGroup (Fin 2) ℂ) diagI} := by
    simp [torus_pi_div_two]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho _ hmem
  set δ := min (ε / 2) 1 with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hε) one_pos
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hin : δ + Real.pi / 2 ∈ Metric.ball (Real.pi / 2) ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_right, abs_of_pos hδ0]
    exact hδε
  have h1 := hball hin
  have h2 : torus (δ + Real.pi / 2) = diagI := by
    have := congrArg (fun ρ : Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ =>
      ρ (Multiplicative.ofAdd 1)) (Set.mem_singleton_iff.mp h1)
    simpa using this
  have h3 := torus_apply_zero_zero_re (δ + Real.pi / 2)
  rw [h2, coe_diagI] at h3
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Complex.I_re] at h3
  rw [Real.cos_add_pi_div_two] at h3
  have h4 : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ0 (lt_of_le_of_lt hδ1 (by linarith [Real.pi_gt_three]))
  linarith

end SU2Rep

namespace SU2Rep

open Matrix Topology AlgebraicSet

variable {Γ Γ' : Type*} [Group Γ] [Group Γ']

/-- The trace of `ρ(g)` is a polynomial function of `ρ`. -/
theorem trace_mem_coordinateRing (g : Γ) :
    (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => (Matrix.trace (ρ g).1).re) ∈
      coordinateRing Γ := by
  have h : (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => (Matrix.trace (ρ g).1).re) =
      (fun ρ => ((ρ g).1 0 0).re) + (fun ρ => ((ρ g).1 1 1).re) := by
    funext ρ
    simp [Matrix.trace, Fin.sum_univ_two]
  rw [h]
  exact (coordinateRing Γ).add_mem (re_mem_coordinateRing g 0 0) (re_mem_coordinateRing g 1 1)

/-- The polynomial functions separate the points of `Hom(Γ, SU(2))`. -/
theorem exists_mem_coordinateRing_ne {ρ σ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (h : ρ ≠ σ) :
    ∃ f ∈ coordinateRing Γ, f ρ ≠ f σ := by
  by_contra hcon
  push Not at hcon
  apply h
  refine MonoidHom.ext fun g => Subtype.ext ?_
  ext i j
  exact Complex.ext (hcon _ (re_mem_coordinateRing g i j)) (hcon _ (im_mem_coordinateRing g i j))

/-- The coordinate ring is generated by the coordinates of the values of `ρ` on a generating
set of the group. -/
theorem coordinateRing_eq_adjoin_of_closure_eq_top {S : Set Γ} (hS : Subgroup.closure S = ⊤) :
    coordinateRing Γ = Algebra.adjoin ℝ {f | ∃ g ∈ S, ∃ (i j : Fin 2),
      f = (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ((ρ g).1 i j).re) ∨
        f = (fun ρ => ((ρ g).1 i j).im)} := by
  set A := Algebra.adjoin ℝ {f | ∃ g ∈ S, ∃ (i j : Fin 2),
      f = (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ((ρ g).1 i j).re) ∨
        f = (fun ρ => ((ρ g).1 i j).im)} with hA
  have key : ∀ g : Γ, ∀ i j : Fin 2,
      (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ((ρ g).1 i j).re) ∈ A ∧
        (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ((ρ g).1 i j).im) ∈ A := by
    intro g
    have hg : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      exact fun i j => ⟨Algebra.subset_adjoin ⟨x, hx, i, j, Or.inl rfl⟩,
        Algebra.subset_adjoin ⟨x, hx, i, j, Or.inr rfl⟩⟩
    | one =>
      intro i j
      have h1 : (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ((ρ 1).1 i j).re) =
          algebraMap ℝ _ (((1 : Matrix (Fin 2) (Fin 2) ℂ) i j).re) := by
        funext ρ
        simp
      have h2 : (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ((ρ 1).1 i j).im) =
          algebraMap ℝ _ (((1 : Matrix (Fin 2) (Fin 2) ℂ) i j).im) := by
        funext ρ
        simp
      rw [h1, h2]
      exact ⟨A.algebraMap_mem _, A.algebraMap_mem _⟩
    | mul x y _ _ hx hy =>
      intro i j
      have h1 : (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ((ρ (x * y)).1 i j).re) =
          ∑ k : Fin 2, ((fun ρ => ((ρ x).1 i k).re) * (fun ρ => ((ρ y).1 k j).re) -
            (fun ρ => ((ρ x).1 i k).im) * (fun ρ => ((ρ y).1 k j).im)) := by
        funext ρ
        simp [Matrix.mul_apply]
        ring
      have h2 : (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ((ρ (x * y)).1 i j).im) =
          ∑ k : Fin 2, ((fun ρ => ((ρ x).1 i k).re) * (fun ρ => ((ρ y).1 k j).im) +
            (fun ρ => ((ρ x).1 i k).im) * (fun ρ => ((ρ y).1 k j).re)) := by
        funext ρ
        simp [Matrix.mul_apply]
      rw [h1, h2]
      exact ⟨A.sum_mem fun k _ => A.sub_mem (A.mul_mem (hx i k).1 (hy k j).1)
          (A.mul_mem (hx i k).2 (hy k j).2),
        A.sum_mem fun k _ => A.add_mem (A.mul_mem (hx i k).1 (hy k j).2)
          (A.mul_mem (hx i k).2 (hy k j).1)⟩
    | inv x _ hx =>
      intro i j
      have h1 : (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ((ρ x⁻¹).1 i j).re) =
          fun ρ => ((ρ x).1 j i).re := by
        funext ρ
        rw [map_inv, coe_inv]
        simp [Matrix.star_apply]
      have h2 : (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ((ρ x⁻¹).1 i j).im) =
          -fun ρ => ((ρ x).1 j i).im := by
        funext ρ
        rw [map_inv, coe_inv]
        simp [Matrix.star_apply]
      rw [h1, h2]
      exact ⟨(hx j i).1, A.neg_mem (hx j i).2⟩
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro f ⟨g, i, j, rfl | rfl⟩
    · exact (key g i j).1
    · exact (key g i j).2
  · apply Algebra.adjoin_mono
    rintro f ⟨g, _, i, j, hf⟩
    exact ⟨g, i, j, hf⟩

end SU2Rep

namespace SU2Rep

open Matrix Topology AlgebraicSet

variable {Γ Γ' : Type*} [Group Γ] [Group Γ']

/-- The coordinate ring of `Hom(Γ, SU(2))` is a finitely generated algebra when `Γ` is a finitely
generated group. -/
theorem fg_coordinateRing [Group.FG Γ] : (coordinateRing Γ).FG := by
  classical
  obtain ⟨S, hS⟩ := Group.fg_def.mp (inferInstance : Group.FG Γ)
  rw [coordinateRing_eq_adjoin_of_closure_eq_top hS]
  refine Subalgebra.fg_def.mpr ⟨_, ?_, rfl⟩
  have hfin : Set.Finite (⋃ g ∈ S, ⋃ (i : Fin 2), ⋃ (j : Fin 2),
      ({(fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => ((ρ g).1 i j).re),
        (fun ρ => ((ρ g).1 i j).im)} : Set ((Γ →* specialUnitaryGroup (Fin 2) ℂ) → ℝ))) :=
    S.finite_toSet.biUnion fun g _ => Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
      (Set.finite_singleton _).insert _
  refine hfin.subset ?_
  rintro f ⟨g, hg, i, j, hf⟩
  simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨g, hg, i, j, hf⟩

/-- The matrix `-1` of `SU(2)`, as the square of `diagI`. -/
theorem coe_diagI_mul_diagI : (diagI * diagI).1 = -1 := coe_diagI_mul_self

/-- The set of representations for which a given group element has a central image is
Zariski-closed. -/
theorem isClosed_setOf_apply_central (g : Γ) :
    IsClosed[zariskiTopology (coordinateRing Γ)]
      {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ | (ρ g).1 = 1 ∨ (ρ g).1 = -1} := by
  let := zariskiTopology (coordinateRing Γ)
  have h : {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ | (ρ g).1 = 1 ∨ (ρ g).1 = -1} =
      {ρ | ρ g = 1} ∪ {ρ | ρ g = diagI * diagI} := by
    ext ρ
    simp only [Set.mem_ofPred_eq, Set.mem_union, Subtype.ext_iff, coe_diagI_mul_diagI]
    rfl
  rw [h]
  exact (isClosed_setOf_apply_eq g 1).union (isClosed_setOf_apply_eq g _)

/-- The number `h⁰` is upper semicontinuous for the Zariski topology: the set of representations
with `h⁰(ρ) ≤ m` is Zariski-open. -/
theorem isOpen_setOf_h0_le (m : ℕ) :
    IsOpen[zariskiTopology (coordinateRing Γ)]
      {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ | h0 ρ ≤ m} := by
  let := zariskiTopology (coordinateRing Γ)
  rcases Nat.lt_or_ge m 1 with hm | hm
  · have e : {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ | h0 ρ ≤ m} =
        {ρ | ∃ g h : Γ, ρ g * ρ h ≠ ρ h * ρ g} := by
      ext ρ
      simp only [Set.mem_ofPred_eq]
      rw [show h0 ρ ≤ m ↔ h0 ρ = 0 by omega, h0_eq_zero_iff]
      simp only [ne_eq, Subtype.ext_iff]
      rfl
    rw [e]
    exact isOpen_setOf_exists_not_commute
  rcases Nat.lt_or_ge m 3 with hm3 | hm3
  · have e : {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ | h0 ρ ≤ m} =
        ⋃ g : Γ, {ρ | (ρ g).1 = 1 ∨ (ρ g).1 = -1}ᶜ := by
      ext ρ
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_compl_iff]
      have h3 := h0_eq_three_iff ρ
      rcases h0_eq_zero_or_one_or_three ρ with h | h | h
      · rw [h]
        have : ¬ ∀ g : Γ, (ρ g).1 = 1 ∨ (ρ g).1 = -1 := fun hc => by
          rw [h3.mpr hc] at h
          omega
        push Not at this
        exact ⟨fun _ => by simpa using this, fun _ => by omega⟩
      · rw [h]
        have : ¬ ∀ g : Γ, (ρ g).1 = 1 ∨ (ρ g).1 = -1 := fun hc => by
          rw [h3.mpr hc] at h
          omega
        push Not at this
        exact ⟨fun _ => by simpa using this, fun _ => by omega⟩
      · rw [h]
        have hc := h3.mp h
        exact ⟨fun h' => by omega, fun ⟨g, hg⟩ => absurd (hc g) hg⟩
    rw [e]
    exact isOpen_iUnion fun g => (isClosed_setOf_apply_central g).isOpen_compl
  · have e : {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ | h0 ρ ≤ m} = Set.univ := by
      ext ρ
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rcases h0_eq_zero_or_one_or_three ρ with h | h | h <;> omega
    rw [e]
    exact isOpen_univ

end SU2Rep

namespace SU2Rep

open Matrix Topology AlgebraicSet

variable {Γ Γ' : Type*} [Group Γ] [Group Γ']

/-! ## Generic values of `h¹ - h⁰`

The lemmas of this section are stated for the set of generic values written out in full, so that
they apply to every definition that unfolds to it. -/

/-- A value of `h¹ - h⁰` taken on a whole non-empty Zariski-open set is a generic value: it is
taken on a non-empty relatively open subset of an irreducible component. -/
theorem mem_generic_of_isOpen {U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hU : IsOpen[zariskiTopology (coordinateRing Γ)] U) (hne : U.Nonempty) {c : ℤ}
    (hc : ∀ ρ ∈ U, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c) :
    c ∈ {c : ℤ | ∃ C ∈ AlgebraicSet.irreducibleComponents (coordinateRing Γ),
      ∃ U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
        IsOpen[zariskiTopology (coordinateRing Γ)] U ∧
          (U ∩ C).Nonempty ∧ ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c} := by
  obtain ⟨ρ₀, hρ₀⟩ := hne
  let := zariskiTopology (coordinateRing Γ)
  exact ⟨irreducibleComponent ρ₀, irreducibleComponent_mem_irreducibleComponents ρ₀, U, hU,
    ⟨ρ₀, hρ₀, mem_irreducibleComponent⟩, fun ρ hρ => hc ρ hρ.1⟩

/-- Every generic value of `h¹ - h⁰` is a value of `h¹ - h⁰`. -/
theorem exists_eq_of_mem_generic {c : ℤ}
    (hc : c ∈ {c : ℤ | ∃ C ∈ AlgebraicSet.irreducibleComponents (coordinateRing Γ),
      ∃ U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
        IsOpen[zariskiTopology (coordinateRing Γ)] U ∧
          (U ∩ C).Nonempty ∧ ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c}) :
    ∃ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c := by
  obtain ⟨C, -, U, -, ⟨ρ, hρ⟩, h⟩ := hc
  exact ⟨ρ, h ρ hρ⟩

/-- If `h¹ - h⁰` takes its largest value `c` on a whole non-empty Zariski-open set, then `c` is
the largest generic value. -/
theorem isGreatest_generic_of_isOpen {U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hU : IsOpen[zariskiTopology (coordinateRing Γ)] U) (hne : U.Nonempty) {c : ℤ}
    (hc : ∀ ρ ∈ U, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c)
    (hle : ∀ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ, (h1 ρ : ℤ) - (h0 ρ : ℤ) ≤ c) :
    IsGreatest {c : ℤ | ∃ C ∈ AlgebraicSet.irreducibleComponents (coordinateRing Γ),
      ∃ U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
        IsOpen[zariskiTopology (coordinateRing Γ)] U ∧
          (U ∩ C).Nonempty ∧ ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c} c := by
  refine ⟨mem_generic_of_isOpen hU hne hc, fun c' hc' => ?_⟩
  obtain ⟨ρ, rfl⟩ := exists_eq_of_mem_generic hc'
  exact hle ρ

/-- If `h¹ - h⁰` takes its smallest value `c` on a whole non-empty Zariski-open set, then `c` is
the smallest generic value. -/
theorem isLeast_generic_of_isOpen {U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hU : IsOpen[zariskiTopology (coordinateRing Γ)] U) (hne : U.Nonempty) {c : ℤ}
    (hc : ∀ ρ ∈ U, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c)
    (hle : ∀ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ, c ≤ (h1 ρ : ℤ) - (h0 ρ : ℤ)) :
    IsLeast {c : ℤ | ∃ C ∈ AlgebraicSet.irreducibleComponents (coordinateRing Γ),
      ∃ U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
        IsOpen[zariskiTopology (coordinateRing Γ)] U ∧
          (U ∩ C).Nonempty ∧ ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c} c := by
  refine ⟨mem_generic_of_isOpen hU hne hc, fun c' hc' => ?_⟩
  obtain ⟨ρ, rfl⟩ := exists_eq_of_mem_generic hc'
  exact hle ρ

/-- If `h¹ - h⁰` is constant, its value is the only generic value. -/
theorem generic_eq_singleton_of_forall {c : ℤ}
    (hc : ∀ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c) :
    {c : ℤ | ∃ C ∈ AlgebraicSet.irreducibleComponents (coordinateRing Γ),
      ∃ U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
        IsOpen[zariskiTopology (coordinateRing Γ)] U ∧
          (U ∩ C).Nonempty ∧ ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c} = {c} := by
  let := zariskiTopology (coordinateRing Γ)
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨mem_generic_of_isOpen isOpen_univ ⟨1, trivial⟩ fun ρ _ => hc ρ, fun c' hc' => ?_⟩
  obtain ⟨ρ, rfl⟩ := exists_eq_of_mem_generic hc'
  exact hc ρ

/-- The supremum of the integers of a set with a largest element `c`, each divided by a positive
number `k`, is `c / k`. -/
theorem sSup_image_div_of_isGreatest {s : Set ℤ} {c : ℤ} (h : IsGreatest s c) {k : ℝ}
    (hk : 0 < k) : sSup ((fun c : ℤ => (c : ℝ) / k) '' s) = (c : ℝ) / k := by
  have hmono : Monotone fun c : ℤ => (c : ℝ) / k := fun a b hab =>
    div_le_div_of_nonneg_right (Int.cast_le.mpr hab) hk.le
  exact (hmono.map_isGreatest h).csSup_eq

/-- The infimum of the integers of a set with a smallest element `c`, each divided by a positive
number `k`, is `c / k`. -/
theorem sInf_image_div_of_isLeast {s : Set ℤ} {c : ℤ} (h : IsLeast s c) {k : ℝ}
    (hk : 0 < k) : sInf ((fun c : ℤ => (c : ℝ) / k) '' s) = (c : ℝ) / k := by
  have hmono : Monotone fun c : ℤ => (c : ℝ) / k := fun a b hab =>
    div_le_div_of_nonneg_right (Int.cast_le.mpr hab) hk.le
  exact (hmono.map_isLeast h).csInf_eq

/-- On the trivial group, `h¹ - h⁰ = -3`. -/
theorem h1_sub_h0_of_subsingleton [Subsingleton Γ] (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    (h1 ρ : ℤ) - (h0 ρ : ℤ) = -3 := by
  have hρ : ρ = 1 := MonoidHom.ext fun g => by
    rw [Subsingleton.elim g 1, map_one, map_one]
  have : Finite Γ := Finite.of_subsingleton
  rw [h1_eq_zero_of_finite, hρ, h0_one]
  norm_num

/-- On a free group with `n` free generators, `h¹ - h⁰ = 3 n - 3`. -/
theorem h1_sub_h0_free {ι : Type*} [Fintype ι]
    (ρ : FreeGroup ι →* specialUnitaryGroup (Fin 2) ℂ) :
    (h1 ρ : ℤ) - (h0 ρ : ℤ) = 3 * (Fintype.card ι : ℤ) - 3 := by
  have h := h1_add_three_free ρ
  omega

/-- For a finite group the largest generic value of `h¹ - h⁰` is the negative of the smallest
value of `h⁰`. -/
theorem isGreatest_generic_of_finite [Finite Γ] (ρ₀ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (hmin : ∀ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ, h0 ρ₀ ≤ h0 ρ) :
    IsGreatest {c : ℤ | ∃ C ∈ AlgebraicSet.irreducibleComponents (coordinateRing Γ),
      ∃ U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
        IsOpen[zariskiTopology (coordinateRing Γ)] U ∧
          (U ∩ C).Nonempty ∧ ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c} (-(h0 ρ₀ : ℤ)) := by
  refine isGreatest_generic_of_isOpen (isOpen_setOf_h0_le (h0 ρ₀))
    ⟨ρ₀, show h0 ρ₀ ≤ h0 ρ₀ from le_refl _⟩
    (fun ρ hρ => ?_) (fun ρ => ?_)
  · have h1 := hmin ρ
    have h2 : h0 ρ ≤ h0 ρ₀ := hρ
    rw [h1_eq_zero_of_finite]
    omega
  · have h1 := hmin ρ
    rw [h1_eq_zero_of_finite]
    omega

end SU2Rep

namespace SU2Rep

open Matrix Topology AlgebraicSet

variable {Γ Γ' : Type*} [Group Γ] [Group Γ']

/-- An isomorphism of groups carries generic values of `h¹ - h⁰` to generic values. -/
theorem generic_subset_of_mulEquiv (e : Γ ≃* Γ') :
    {c : ℤ | ∃ C ∈ AlgebraicSet.irreducibleComponents (coordinateRing Γ),
      ∃ U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
        IsOpen[zariskiTopology (coordinateRing Γ)] U ∧
          (U ∩ C).Nonempty ∧ ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c} ⊆
    {c : ℤ | ∃ C ∈ AlgebraicSet.irreducibleComponents (coordinateRing Γ'),
      ∃ U : Set (Γ' →* specialUnitaryGroup (Fin 2) ℂ),
        IsOpen[zariskiTopology (coordinateRing Γ')] U ∧
          (U ∩ C).Nonempty ∧ ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c} := by
  rintro c ⟨C, hC, U, hU, ⟨ρ, hρ⟩, hc⟩
  let tΓ : TopologicalSpace (Γ →* specialUnitaryGroup (Fin 2) ℂ) :=
    zariskiTopology (coordinateRing Γ)
  let tΓ' : TopologicalSpace (Γ' →* specialUnitaryGroup (Fin 2) ℂ) :=
    zariskiTopology (coordinateRing Γ')
  let Φ : (Γ' →* specialUnitaryGroup (Fin 2) ℂ) ≃ₜ (Γ →* specialUnitaryGroup (Fin 2) ℂ) :=
    { toFun := fun σ => σ.comp e.toMonoidHom
      invFun := fun ρ => ρ.comp e.symm.toMonoidHom
      left_inv := fun σ => by ext g; simp
      right_inv := fun ρ => by ext g; simp
      continuous_toFun := continuous_comp_zariski e.toMonoidHom
      continuous_invFun := continuous_comp_zariski e.symm.toMonoidHom }
  refine ⟨Φ ⁻¹' C, preimage_mem_irreducibleComponents hC Φ.isOpenEmbedding
    ⟨ρ, hρ.2, Φ.surjective ρ⟩, Φ ⁻¹' U, hU.preimage Φ.continuous, ?_, fun σ hσ => ?_⟩
  · obtain ⟨σ, rfl⟩ := Φ.surjective ρ
    exact ⟨σ, hρ⟩
  · have h := hc (Φ σ) hσ
    have e1 : h1 (Φ σ) = h1 σ := h1_comp_equiv σ e
    have e0 : h0 (Φ σ) = h0 σ := h0_comp_of_surjective σ e.toMonoidHom e.surjective
    rw [e1, e0] at h
    exact h

/-- Isomorphic groups have the same generic values of `h¹ - h⁰`. -/
theorem generic_eq_of_mulEquiv (e : Γ ≃* Γ') :
    {c : ℤ | ∃ C ∈ AlgebraicSet.irreducibleComponents (coordinateRing Γ),
      ∃ U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
        IsOpen[zariskiTopology (coordinateRing Γ)] U ∧
          (U ∩ C).Nonempty ∧ ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c} =
    {c : ℤ | ∃ C ∈ AlgebraicSet.irreducibleComponents (coordinateRing Γ'),
      ∃ U : Set (Γ' →* specialUnitaryGroup (Fin 2) ℂ),
        IsOpen[zariskiTopology (coordinateRing Γ')] U ∧
          (U ∩ C).Nonempty ∧ ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c} :=
  Set.Subset.antisymm (generic_subset_of_mulEquiv e) (generic_subset_of_mulEquiv e.symm)

/-- On a commutative group `h⁰` does not vanish. -/
theorem h0_ne_zero_of_comm (hΓ : ∀ g h : Γ, g * h = h * g)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : h0 ρ ≠ 0 := by
  rw [ne_eq, h0_eq_zero_iff]
  rintro ⟨g, h, hgh⟩
  apply hgh
  have := congrArg (fun x => (ρ x).1) (hΓ g h)
  simpa using this

/-! ### The cyclic group generated by `diag(i, -i)` -/

/-- The cyclic subgroup of `SU(2)` generated by `diag(i, -i)` is finite. -/
theorem finite_zpowers_diagI : Finite (Subgroup.zpowers diagI) := by
  have h : IsOfFinOrder diagI := isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, diagI_pow_four⟩
  exact Set.finite_coe_iff.mpr (finite_zpowers.mpr h)

/-- A representation of the cyclic group generated by `diag(i, -i)` that is trivial on the
generator is trivial. -/
theorem eq_one_of_apply_diagI_eq_one
    (ρ : Subgroup.zpowers diagI →* specialUnitaryGroup (Fin 2) ℂ)
    (h : ρ ⟨diagI, Subgroup.mem_zpowers diagI⟩ = 1) : ρ = 1 := by
  ext1 x
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.2
  have hx : x = (⟨diagI, Subgroup.mem_zpowers diagI⟩ : Subgroup.zpowers diagI) ^ k :=
    Subtype.ext (by rw [Subgroup.coe_zpow, hk])
  rw [hx, map_zpow, h, _root_.one_zpow, MonoidHom.one_apply]

/-- A representation of the cyclic group generated by `diag(i, -i)` sends the generator to an
element whose fourth power is trivial. -/
theorem apply_diagI_pow_four (ρ : Subgroup.zpowers diagI →* specialUnitaryGroup (Fin 2) ℂ) :
    ρ ⟨diagI, Subgroup.mem_zpowers diagI⟩ ^ 4 = 1 := by
  rw [← map_pow]
  have : (⟨diagI, Subgroup.mem_zpowers diagI⟩ : Subgroup.zpowers diagI) ^ 4 = 1 :=
    Subtype.ext (by rw [Subgroup.coe_pow, diagI_pow_four]; rfl)
  rw [this, map_one]

/-- The inclusion of the cyclic group generated by `diag(i, -i)` has `h⁰ = 1`. -/
theorem h0_subtype_zpowers_diagI : h0 (Subgroup.zpowers diagI).subtype = 1 := by
  apply h0_eq_one_of_commute (Subgroup.zpowers diagI).subtype
    (g₀ := ⟨diagI, Subgroup.mem_zpowers diagI⟩)
  · intro g h
    have := congrArg (fun x : Subgroup.zpowers diagI => (x : specialUnitaryGroup (Fin 2) ℂ).1)
      (mul_comm' g h)
    simpa using this
  · rw [ne_eq, vecPart_eq_zero_iff]
    rintro (h | h)
    · exact diagI_ne_one (Subtype.ext h)
    · have h00 := congrFun (congrFun h 0) 0
      simp [coe_diagI] at h00
      have := congrArg Complex.re h00
      simp at this

/-- On the cyclic group generated by `diag(i, -i)`, the largest generic value of `h¹ - h⁰` is
`-1`. -/
theorem isGreatest_generic_zpowers_diagI :
    IsGreatest {c : ℤ | ∃ C ∈ AlgebraicSet.irreducibleComponents
        (coordinateRing (Subgroup.zpowers diagI)),
      ∃ U : Set (Subgroup.zpowers diagI →* specialUnitaryGroup (Fin 2) ℂ),
        IsOpen[zariskiTopology (coordinateRing (Subgroup.zpowers diagI))] U ∧
          (U ∩ C).Nonempty ∧ ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c} (-1) := by
  have := finite_zpowers_diagI
  have h := isGreatest_generic_of_finite (Subgroup.zpowers diagI).subtype fun ρ => by
    rw [h0_subtype_zpowers_diagI]
    have := h0_ne_zero_of_comm (fun g h => mul_comm' g h) ρ
    omega
  rw [h0_subtype_zpowers_diagI] at h
  exact h

/-- On the cyclic group generated by `diag(i, -i)`, the smallest generic value of `h¹ - h⁰` is
`-3`: the trivial representation is an isolated point of the representation variety. -/
theorem isLeast_generic_zpowers_diagI :
    IsLeast {c : ℤ | ∃ C ∈ AlgebraicSet.irreducibleComponents
        (coordinateRing (Subgroup.zpowers diagI)),
      ∃ U : Set (Subgroup.zpowers diagI →* specialUnitaryGroup (Fin 2) ℂ),
        IsOpen[zariskiTopology (coordinateRing (Subgroup.zpowers diagI))] U ∧
          (U ∩ C).Nonempty ∧ ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c} (-3) := by
  have := finite_zpowers_diagI
  let := zariskiTopology (coordinateRing (Subgroup.zpowers diagI))
  have hneg : (diagI * diagI : specialUnitaryGroup (Fin 2) ℂ) ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
    rw [coe_diagI_mul_diagI] at h00
    have := congrArg Complex.re h00
    simp at this
    norm_num at this
  refine isLeast_generic_of_isOpen
    (U := {ρ | ((ρ ⟨diagI, Subgroup.mem_zpowers diagI⟩).1 0 0).re ≠ 0} ∩
      {ρ | ρ ⟨diagI, Subgroup.mem_zpowers diagI⟩ = diagI * diagI}ᶜ)
    ((isOpen_ne_zero (re_mem_coordinateRing _ 0 0)).inter
      (isClosed_setOf_apply_eq _ _).isOpen_compl) ⟨1, ?_, ?_⟩ (fun ρ hρ => ?_) (fun ρ => ?_)
  · simp
  · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, MonoidHom.one_apply]
    exact fun h => hneg h.symm
  · obtain ⟨h1, h2⟩ := hρ
    have h3 := eq_one_or_eq_neg_one_of_pow_four_eq_one _ (apply_diagI_pow_four ρ) h1
    have h4 : ρ ⟨diagI, Subgroup.mem_zpowers diagI⟩ = 1 := by
      rcases h3 with h3 | h3
      · exact Subtype.ext h3
      · exact absurd (Subtype.ext (by rw [h3, coe_diagI_mul_diagI])) h2
    rw [eq_one_of_apply_diagI_eq_one ρ h4, h1_eq_zero_of_finite, h0_one]
    norm_num
  · rw [h1_eq_zero_of_finite]
    rcases h0_eq_zero_or_one_or_three ρ with h | h | h <;> rw [h] <;> norm_num

/-- On the cyclic group generated by `diag(i, -i)`, the generic values of `h¹ - h⁰` are `-3`
and `-1`. -/
theorem generic_zpowers_diagI :
    {c : ℤ | ∃ C ∈ AlgebraicSet.irreducibleComponents
        (coordinateRing (Subgroup.zpowers diagI)),
      ∃ U : Set (Subgroup.zpowers diagI →* specialUnitaryGroup (Fin 2) ℂ),
        IsOpen[zariskiTopology (coordinateRing (Subgroup.zpowers diagI))] U ∧
          (U ∩ C).Nonempty ∧ ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c} = {-3, -1} := by
  have := finite_zpowers_diagI
  apply Set.Subset.antisymm
  · intro c hc
    obtain ⟨ρ, rfl⟩ := exists_eq_of_mem_generic hc
    have h := h0_ne_zero_of_comm (fun g h => mul_comm' g h) ρ
    rw [h1_eq_zero_of_finite]
    rcases h0_eq_zero_or_one_or_three ρ with h' | h' | h'
    · exact absurd h' h
    · rw [h']; simp
    · rw [h']; simp
  · rintro c (rfl | rfl)
    · exact isLeast_generic_zpowers_diagI.1
    · exact isGreatest_generic_zpowers_diagI.1

end SU2Rep

namespace SU2Rep

open Matrix Topology AlgebraicSet

variable {Γ : Type*} [Group Γ]

/-! ## Semicontinuity of the dimension of the space of crossed homomorphisms -/

/-- A matrix-valued function on `Hom(Γ, SU(2))` is polynomial when the real and imaginary parts
of its entries are polynomial functions. -/
def IsPolyMat (M : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ i j : Fin 2, (fun ρ => (M ρ i j).re) ∈ coordinateRing Γ ∧
    (fun ρ => (M ρ i j).im) ∈ coordinateRing Γ

/-- Constant matrix-valued functions are polynomial. -/
theorem isPolyMat_const (X : Matrix (Fin 2) (Fin 2) ℂ) :
    IsPolyMat fun _ : Γ →* specialUnitaryGroup (Fin 2) ℂ => X :=
  fun i j => ⟨(coordinateRing Γ).algebraMap_mem (X i j).re,
    (coordinateRing Γ).algebraMap_mem (X i j).im⟩

/-- The value of `ρ` at a group element is a polynomial matrix-valued function of `ρ`. -/
theorem isPolyMat_apply (g : Γ) :
    IsPolyMat fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => (ρ g).1 :=
  fun i j => ⟨re_mem_coordinateRing g i j, im_mem_coordinateRing g i j⟩

/-- The sum of two polynomial matrix-valued functions is polynomial. -/
theorem IsPolyMat.add {M N : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsPolyMat M) (hN : IsPolyMat N) : IsPolyMat fun ρ => M ρ + N ρ := by
  intro i j
  have h1 : (fun ρ => ((M ρ + N ρ) i j).re) =
      (fun ρ => (M ρ i j).re) + fun ρ => (N ρ i j).re := by
    funext ρ
    simp
  have h2 : (fun ρ => ((M ρ + N ρ) i j).im) =
      (fun ρ => (M ρ i j).im) + fun ρ => (N ρ i j).im := by
    funext ρ
    simp
  rw [h1, h2]
  exact ⟨(coordinateRing Γ).add_mem (hM i j).1 (hN i j).1,
    (coordinateRing Γ).add_mem (hM i j).2 (hN i j).2⟩

/-- The negative of a polynomial matrix-valued function is polynomial. -/
theorem IsPolyMat.neg {M : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsPolyMat M) : IsPolyMat fun ρ => -M ρ := by
  intro i j
  have h1 : (fun ρ => ((-M ρ) i j).re) = -fun ρ => (M ρ i j).re := by
    funext ρ
    simp
  have h2 : (fun ρ => ((-M ρ) i j).im) = -fun ρ => (M ρ i j).im := by
    funext ρ
    simp
  rw [h1, h2]
  exact ⟨(coordinateRing Γ).neg_mem (hM i j).1, (coordinateRing Γ).neg_mem (hM i j).2⟩

/-- The product of two polynomial matrix-valued functions is polynomial. -/
theorem IsPolyMat.mul {M N : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsPolyMat M) (hN : IsPolyMat N) : IsPolyMat fun ρ => M ρ * N ρ := by
  intro i j
  have h1 : (fun ρ => ((M ρ * N ρ) i j).re) =
      ∑ k : Fin 2, ((fun ρ => (M ρ i k).re) * (fun ρ => (N ρ k j).re) -
        (fun ρ => (M ρ i k).im) * (fun ρ => (N ρ k j).im)) := by
    funext ρ
    simp [Matrix.mul_apply]
    ring
  have h2 : (fun ρ => ((M ρ * N ρ) i j).im) =
      ∑ k : Fin 2, ((fun ρ => (M ρ i k).re) * (fun ρ => (N ρ k j).im) +
        (fun ρ => (M ρ i k).im) * (fun ρ => (N ρ k j).re)) := by
    funext ρ
    simp [Matrix.mul_apply]
  rw [h1, h2]
  exact ⟨(coordinateRing Γ).sum_mem fun k _ => (coordinateRing Γ).sub_mem
      ((coordinateRing Γ).mul_mem (hM i k).1 (hN k j).1)
      ((coordinateRing Γ).mul_mem (hM i k).2 (hN k j).2),
    (coordinateRing Γ).sum_mem fun k _ => (coordinateRing Γ).add_mem
      ((coordinateRing Γ).mul_mem (hM i k).1 (hN k j).2)
      ((coordinateRing Γ).mul_mem (hM i k).2 (hN k j).1)⟩

/-- The coordinates of a polynomial matrix-valued function are polynomial functions. -/
theorem IsPolyMat.su2CoordLin_mem
    {M : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsPolyMat M) (c : Fin 3) : (fun ρ => su2CoordLin c (M ρ)) ∈ coordinateRing Γ := by
  fin_cases c
  · exact (hM 0 0).2
  · exact (hM 0 1).1
  · exact (hM 0 1).2

/-- The values of the crossed homomorphisms of a free group with prescribed values on the
generators, for the representations `ρ ∘ π`, depend polynomially on `ρ`. -/
theorem isPolyMat_freeCocycle {ι : Type*} (π : FreeGroup ι →* Γ)
    (X : ι → Matrix (Fin 2) (Fin 2) ℂ) (w : FreeGroup ι) :
    IsPolyMat fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => freeCocycle (ρ.comp π) X w := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    simp only [freeCocycle_one]
    exact isPolyMat_const 0
  | of i =>
    simp only [freeCocycle_of]
    exact isPolyMat_const (X i)
  | inv_of i ih =>
    have h : (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ =>
        freeCocycle (ρ.comp π) X (FreeGroup.of i)⁻¹) = fun ρ =>
          -((ρ (π (FreeGroup.of i)⁻¹)).1 * freeCocycle (ρ.comp π) X (FreeGroup.of i) *
            (ρ (π (FreeGroup.of i))).1) := by
      funext ρ
      rw [cocycle_inv (ρ.comp π) (freeCocycle_mul _ X)]
      simp
    rw [h]
    exact (((isPolyMat_apply _).mul ih).mul (isPolyMat_apply _)).neg
  | mul v w hv hw =>
    have h : (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ =>
        freeCocycle (ρ.comp π) X (v * w)) = fun ρ =>
          freeCocycle (ρ.comp π) X v +
            (ρ (π v)).1 * freeCocycle (ρ.comp π) X w * (ρ (π v⁻¹)).1 := by
      funext ρ
      rw [freeCocycle_mul]
      simp
    rw [h]
    exact hv.add (((isPolyMat_apply _).mul hw).mul (isPolyMat_apply _))

end SU2Rep

namespace SU2Rep

open Matrix Topology AlgebraicSet

variable {Γ : Type*} [Group Γ]

section Functionals

variable {ι : Type*} (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)

/-- The coordinate `b` of the value at `w` of the crossed homomorphism of a free group, for the
representation `ρ ∘ π`, whose values on the generators have coordinates `x`: a linear functional
of `x`. -/
noncomputable def cocycleCoord (π : FreeGroup ι →* Γ) (w : FreeGroup ι) (b : Fin 3) :
    (ι × Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  (su2CoordLin b).comp ((freeCocycleLin (ρ.comp π) w).comp (su2Family ι))

/-- The value of `cocycleCoord`. -/
theorem cocycleCoord_apply (π : FreeGroup ι →* Γ) (w : FreeGroup ι) (b : Fin 3)
    (x : ι × Fin 3 → ℝ) :
    cocycleCoord ρ π w b x = su2CoordLin b (freeCocycle (ρ.comp π) (su2Family ι x) w) := rfl

/-- The functionals `cocycleCoord ρ π w b` depend polynomially on `ρ`. -/
theorem cocycleCoord_mem_coordinateRing (π : FreeGroup ι →* Γ) (w : FreeGroup ι) (b : Fin 3)
    (x : ι × Fin 3 → ℝ) :
    (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => cocycleCoord ρ π w b x) ∈ coordinateRing Γ :=
  (isPolyMat_freeCocycle π (su2Family ι x) w).su2CoordLin_mem b

/-- The coordinates of the values of a crossed homomorphism on a family of group elements, as a
linear map. -/
noncomputable def cocyclesCoord (s : ι → Γ) : cocycles ρ →ₗ[ℝ] (ι × Fin 3 → ℝ) where
  toFun f k := su2CoordLin k.2 (f.1 (s k.1))
  map_add' f g := by
    funext k
    simp
  map_smul' t f := by
    funext k
    simp

/-- The value of `cocyclesCoord`. -/
theorem cocyclesCoord_apply (s : ι → Γ) (f : cocycles ρ) (k : ι × Fin 3) :
    cocyclesCoord ρ s f k = su2CoordLin k.2 (f.1 (s k.1)) := rfl

/-- The family of matrices with the coordinates `cocyclesCoord ρ s f` is the family of values of
`f` on `s`. -/
theorem su2Family_cocyclesCoord (s : ι → Γ) (f : cocycles ρ) :
    su2Family ι (cocyclesCoord ρ s f) = fun i => f.1 (s i) := by
  funext i
  rw [su2Family_apply]
  exact su2Mat_su2CoordLin (f.2.1 (s i))

/-- A crossed homomorphism is determined by the coordinates of its values on a generating
family. -/
theorem cocyclesCoord_injective {s : ι → Γ} (hs : Subgroup.closure (Set.range s) = ⊤) :
    Function.Injective (cocyclesCoord ρ s) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro f hf
  refine Subtype.ext (cocycle_eq_zero_of_closure_eq_top ρ hs f.2 ?_)
  rintro _ ⟨i, rfl⟩
  refine eq_zero_of_su2CoordLin_eq_zero (f.2.1 _) fun c => ?_
  exact congrFun (LinearMap.mem_ker.mp hf) (i, c)

/-- On the coordinates of a crossed homomorphism `f` of `Γ`, the functional `cocycleCoord` for
the homomorphism `FreeGroup.lift s` gives the coordinates of the values of `f`. -/
theorem cocycleCoord_cocyclesCoord (s : ι → Γ) (f : cocycles ρ) (w : FreeGroup ι) (b : Fin 3) :
    cocycleCoord ρ (FreeGroup.lift s) w b (cocyclesCoord ρ s f) =
      su2CoordLin b (f.1 (FreeGroup.lift s w)) := by
  rw [cocycleCoord_apply, su2Family_cocyclesCoord]
  have h := comp_eq_freeCocycle ρ (FreeGroup.lift s) f.2.2
  simp only [FreeGroup.lift_apply_of] at h
  rw [← h]
  rfl

/-- The coordinates of the crossed homomorphisms of `Γ` on a generating family `s` are the
common zeros of the functionals `cocycleCoord ρ (FreeGroup.lift s) w b`, for `w` in the kernel
of `FreeGroup.lift s`. -/
theorem mem_range_cocyclesCoord_iff {s : ι → Γ} (hs : Subgroup.closure (Set.range s) = ⊤)
    (x : ι × Fin 3 → ℝ) :
    x ∈ LinearMap.range (cocyclesCoord ρ s) ↔
      ∀ w : FreeGroup ι, FreeGroup.lift s w = 1 → ∀ b : Fin 3,
        cocycleCoord ρ (FreeGroup.lift s) w b x = 0 := by
  constructor
  · rintro ⟨f, rfl⟩ w hw b
    rw [cocycleCoord_cocyclesCoord, hw, cocycle_one ρ f.2, map_zero]
  · intro h
    have hπ : Function.Surjective (FreeGroup.lift s) := by
      rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, hs]
    have hF : freeCocycle (ρ.comp (FreeGroup.lift s)) (su2Family ι x) ∈
        cocycles (ρ.comp (FreeGroup.lift s)) :=
      freeCocycle_mem_cocycles _ fun i => su2Family_mem x i
    obtain ⟨f, hf, hfF⟩ := exists_mem_cocycles_comp_eq ρ (FreeGroup.lift s) hπ hF fun w hw =>
      eq_zero_of_su2CoordLin_eq_zero (hF.1 w) fun b => h w hw b
    refine ⟨⟨f, hf⟩, ?_⟩
    funext k
    have h1 : f (s k.1) = su2Family ι x k.1 := by
      have := congrFun hfF (FreeGroup.of k.1)
      rw [Function.comp_apply, FreeGroup.lift_apply_of, freeCocycle_of] at this
      exact this
    rw [cocyclesCoord_apply]
    change su2CoordLin k.2 (f (s k.1)) = x k
    rw [h1, su2CoordLin_su2Family]

end Functionals

end SU2Rep

namespace SU2Rep

open Matrix Topology AlgebraicSet

variable {Γ : Type*} [Group Γ]

section Gram

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- A linear combination of functionals on `K → ℝ` vanishes exactly when the corresponding
combination of the rows of their matrix vanishes. -/
theorem sum_smul_eq_zero_iff_vecMul {q : ℕ} (ψ : Fin q → (K → ℝ) →ₗ[ℝ] ℝ) (c : Fin q → ℝ) :
    ∑ a, c a • ψ a = 0 ↔ c ᵥ* (Matrix.of fun a k => ψ a (Pi.single k 1)) = 0 := by
  constructor
  · intro h
    funext k
    have := congrArg (fun φ : (K → ℝ) →ₗ[ℝ] ℝ => φ (Pi.single k 1)) h
    simpa [Matrix.vecMul, dotProduct] using this
  · intro h
    apply LinearMap.pi_ext
    intro k t
    have hk := congrFun h k
    have e : (Pi.single k t : K → ℝ) = t • Pi.single k 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [e, map_smul, LinearMap.zero_apply, smul_eq_mul]
    have : (∑ a, c a • ψ a) (Pi.single k 1) = 0 := by
      simpa [Matrix.vecMul, dotProduct] using hk
    rw [this, mul_zero]

/-- Finitely many linear functionals on `K → ℝ` are linearly independent exactly when the
determinant of their Gram matrix does not vanish. -/
theorem linearIndependent_iff_det_gram_ne_zero {q : ℕ} (ψ : Fin q → (K → ℝ) →ₗ[ℝ] ℝ) :
    LinearIndependent ℝ ψ ↔
      (Matrix.of fun a a' : Fin q =>
        ∑ k, ψ a (Pi.single k 1) * ψ a' (Pi.single k 1)).det ≠ 0 := by
  set A : Matrix (Fin q) K ℝ := Matrix.of fun a k => ψ a (Pi.single k 1) with hA
  have hG : (Matrix.of fun a a' : Fin q =>
      ∑ k, ψ a (Pi.single k 1) * ψ a' (Pi.single k 1)) = A * Aᵀ := by
    ext a a'
    simp [hA, Matrix.mul_apply]
  rw [hG, Fintype.linearIndependent_iff]
  constructor
  · intro hli hdet
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    apply hv
    have hu : v ᵥ* A = 0 := by
      rw [← dotProduct_self_eq_zero]
      have h1 : v ᵥ* A ⬝ᵥ v ᵥ* A = v ⬝ᵥ A *ᵥ (v ᵥ* A) := (Matrix.dotProduct_mulVec v A _).symm
      rw [h1, ← Matrix.mulVec_transpose A v, Matrix.mulVec_mulVec, hv0, dotProduct_zero]
    funext a
    exact hli v ((sum_smul_eq_zero_iff_vecMul ψ v).mpr hu) a
  · intro hdet c hc
    have hc' := (sum_smul_eq_zero_iff_vecMul ψ c).mp hc
    have h2 : c ᵥ* (A * Aᵀ) = 0 := by
      rw [← Matrix.vecMul_vecMul, hc', Matrix.zero_vecMul]
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet h2)

end Gram

/-- The determinant of a matrix of functions that belong to a subalgebra belongs to the
subalgebra. -/
theorem det_mem_of_forall_mem {α : Type*} (S : Subalgebra ℝ (α → ℝ)) {q : ℕ}
    (G : α → Matrix (Fin q) (Fin q) ℝ) (hG : ∀ a a', (fun x => G x a a') ∈ S) :
    (fun x => (G x).det) ∈ S := by
  have h : (fun x => (G x).det) = ∑ σ : Equiv.Perm (Fin q),
      algebraMap ℝ (α → ℝ) (((Equiv.Perm.sign σ : ℤ) : ℝ)) * ∏ a, fun x => G x (σ a) a := by
    funext x
    rw [Matrix.det_apply']
    simp [Finset.sum_apply, Finset.prod_apply]
  rw [h]
  exact S.sum_mem fun σ _ => S.mul_mem (S.algebraMap_mem _) (S.prod_mem fun a _ => hG _ _)

end SU2Rep

namespace SU2Rep

open Matrix Topology AlgebraicSet

variable {Γ : Type*} [Group Γ]

section Semicontinuity

variable {ι : Type*} [Fintype ι]

/-- For finitely many of the functionals `cocycleCoord ρ π w b`, linear independence is a
Zariski-open condition on `ρ`. -/
theorem isOpen_setOf_linearIndependent_cocycleCoord [DecidableEq ι] (π : FreeGroup ι →* Γ)
    {q : ℕ}
    (j : Fin q → FreeGroup ι × Fin 3) :
    IsOpen[zariskiTopology (coordinateRing Γ)]
      {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ |
        LinearIndependent ℝ fun a => cocycleCoord ρ π (j a).1 (j a).2} := by
  have e : {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ |
      LinearIndependent ℝ fun a => cocycleCoord ρ π (j a).1 (j a).2} =
      {ρ | (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ =>
        (Matrix.of fun a a' : Fin q => ∑ k : ι × Fin 3,
          cocycleCoord ρ π (j a).1 (j a).2 (Pi.single k 1) *
            cocycleCoord ρ π (j a').1 (j a').2 (Pi.single k 1)).det) ρ ≠ 0} := by
    ext ρ
    exact linearIndependent_iff_det_gram_ne_zero _
  rw [e]
  refine isOpen_ne_zero (det_mem_of_forall_mem (coordinateRing Γ) _ fun a a' => ?_)
  have h : (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ =>
      (Matrix.of fun a a' : Fin q => ∑ k : ι × Fin 3,
        cocycleCoord ρ π (j a).1 (j a).2 (Pi.single k 1) *
          cocycleCoord ρ π (j a').1 (j a').2 (Pi.single k 1)) a a') =
      ∑ k : ι × Fin 3, (fun ρ => cocycleCoord ρ π (j a).1 (j a).2 (Pi.single k 1)) *
        fun ρ => cocycleCoord ρ π (j a').1 (j a').2 (Pi.single k 1) := by
    funext ρ
    simp [Finset.sum_apply]
  rw [h]
  exact (coordinateRing Γ).sum_mem fun k _ => (coordinateRing Γ).mul_mem
    (cocycleCoord_mem_coordinateRing π _ _ _) (cocycleCoord_mem_coordinateRing π _ _ _)

variable (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)

omit [Fintype ι] in
/-- The coordinates of the crossed homomorphisms on a generating family `s` form the common
kernel of the functionals `cocycleCoord ρ (FreeGroup.lift s) w b` with `w` in the kernel of
`FreeGroup.lift s`. -/
theorem range_cocyclesCoord_eq_dualCoannihilator {s : ι → Γ}
    (hs : Subgroup.closure (Set.range s) = ⊤) :
    LinearMap.range (cocyclesCoord ρ s) = (Submodule.span ℝ (Set.range
      fun j : {w : FreeGroup ι // FreeGroup.lift s w = 1} × Fin 3 =>
        cocycleCoord ρ (FreeGroup.lift s) j.1.1 j.2)).dualCoannihilator := by
  apply SetLike.coe_injective
  rw [Submodule.coe_dualCoannihilator_span]
  ext x
  simp only [SetLike.mem_coe, mem_range_cocyclesCoord_iff ρ hs, Set.mem_ofPred_eq,
    Set.forall_mem_range, Prod.forall, Subtype.forall]

/-- The dimension of the space of crossed homomorphisms plus the dimension of the span of the
functionals that cut out their coordinates is three times the number of generators. -/
theorem finrank_span_add_finrank_cocycles {s : ι → Γ}
    (hs : Subgroup.closure (Set.range s) = ⊤) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range
      fun j : {w : FreeGroup ι // FreeGroup.lift s w = 1} × Fin 3 =>
        cocycleCoord ρ (FreeGroup.lift s) j.1.1 j.2)) + Module.finrank ℝ (cocycles ρ) =
      3 * Fintype.card ι := by
  have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span ℝ (Set.range
      fun j : {w : FreeGroup ι // FreeGroup.lift s w = 1} × Fin 3 =>
        cocycleCoord ρ (FreeGroup.lift s) j.1.1 j.2))
  rw [← range_cocyclesCoord_eq_dualCoannihilator ρ hs,
    LinearMap.finrank_range_of_inj (cocyclesCoord_injective ρ hs)] at h1
  rw [h1, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- If `q` of the functionals that cut out the coordinates of the crossed homomorphisms are
linearly independent, the space of crossed homomorphisms has dimension at most `3 n - q`. -/
theorem add_finrank_cocycles_le_of_linearIndependent {s : ι → Γ}
    (hs : Subgroup.closure (Set.range s) = ⊤) {q : ℕ}
    (j : Fin q → {w : FreeGroup ι // FreeGroup.lift s w = 1} × Fin 3)
    (hli : LinearIndependent ℝ fun a => cocycleCoord ρ (FreeGroup.lift s) (j a).1.1 (j a).2) :
    q + Module.finrank ℝ (cocycles ρ) ≤ 3 * Fintype.card ι := by
  have h1 := finrank_span_add_finrank_cocycles ρ hs
  have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range
      fun a => cocycleCoord ρ (FreeGroup.lift s) (j a).1.1 (j a).2)) = q := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have h3 : Submodule.span ℝ (Set.range
      fun a => cocycleCoord ρ (FreeGroup.lift s) (j a).1.1 (j a).2) ≤ Submodule.span ℝ (Set.range
      fun j : {w : FreeGroup ι // FreeGroup.lift s w = 1} × Fin 3 =>
        cocycleCoord ρ (FreeGroup.lift s) j.1.1 j.2) := by
    apply Submodule.span_mono
    rintro _ ⟨a, rfl⟩
    exact ⟨j a, rfl⟩
  have h4 := Submodule.finrank_mono h3
  omega

/-- Some `q` of the functionals that cut out the coordinates of the crossed homomorphisms are
linearly independent, where `q` plus the dimension of the space of crossed homomorphisms is three
times the number of generators. -/
theorem exists_linearIndependent_cocycleCoord {s : ι → Γ}
    (hs : Subgroup.closure (Set.range s) = ⊤) :
    ∃ (q : ℕ) (j : Fin q → {w : FreeGroup ι // FreeGroup.lift s w = 1} × Fin 3),
      LinearIndependent ℝ (fun a => cocycleCoord ρ (FreeGroup.lift s) (j a).1.1 (j a).2) ∧
        q + Module.finrank ℝ (cocycles ρ) = 3 * Fintype.card ι := by
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' ℝ
    (fun j : {w : FreeGroup ι // FreeGroup.lift s w = 1} × Fin 3 =>
      cocycleCoord ρ (FreeGroup.lift s) j.1.1 j.2)
  have hfin : Finite κ := hli.finite
  have := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  refine ⟨Fintype.card κ, fun i => a (e.symm i), hli.comp _ e.symm.injective, ?_⟩
  have h1 := finrank_span_add_finrank_cocycles ρ hs
  rw [← hsp, finrank_span_eq_card hli] at h1
  exact h1

end Semicontinuity

/-- For a finitely generated group, the dimension of the space of crossed homomorphisms is upper
semicontinuous for the Zariski topology: the set of representations for which it is at most `k`
is Zariski-open. -/
theorem isOpen_setOf_finrank_cocycles_le [Group.FG Γ] (k : ℕ) :
    IsOpen[zariskiTopology (coordinateRing Γ)]
      {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ | Module.finrank ℝ (cocycles ρ) ≤ k} := by
  obtain ⟨n, s, hs⟩ := exists_fin_closure_eq_top (Γ := Γ)
  let := zariskiTopology (coordinateRing Γ)
  rw [isOpen_iff_forall_mem_open]
  intro ρ₀ hρ₀
  obtain ⟨q, j, hli, hq⟩ := exists_linearIndependent_cocycleCoord ρ₀ hs
  refine ⟨{ρ | LinearIndependent ℝ fun a =>
      cocycleCoord ρ (FreeGroup.lift s) (j a).1.1 (j a).2}, fun ρ hρ => ?_,
    isOpen_setOf_linearIndependent_cocycleCoord (FreeGroup.lift s) fun a => ((j a).1.1, (j a).2),
    hli⟩
  have h := add_finrank_cocycles_le_of_linearIndependent ρ hs j hρ
  have hρ₀' : Module.finrank ℝ (cocycles ρ₀) ≤ k := hρ₀
  change Module.finrank ℝ (cocycles ρ) ≤ k
  omega

/-- For a finitely generated group, `h¹ - h⁰` is upper semicontinuous for the Zariski topology:
the set of representations with `h¹(ρ) - h⁰(ρ) ≤ c` is Zariski-open. -/
theorem isOpen_setOf_h1_sub_h0_le [Group.FG Γ] (c : ℤ) :
    IsOpen[zariskiTopology (coordinateRing Γ)]
      {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ | (h1 ρ : ℤ) - (h0 ρ : ℤ) ≤ c} := by
  let := zariskiTopology (coordinateRing Γ)
  rcases lt_or_ge (c + 3) 0 with hc | hc
  · have e : {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ | (h1 ρ : ℤ) - (h0 ρ : ℤ) ≤ c} = ∅ := by
      ext ρ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have := neg_three_le_h1_sub_h0 ρ
      omega
    rw [e]
    exact isOpen_empty
  · have e : {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ | (h1 ρ : ℤ) - (h0 ρ : ℤ) ≤ c} =
        {ρ | Module.finrank ℝ (cocycles ρ) ≤ (c + 3).toNat} := by
      ext ρ
      simp only [Set.mem_ofPred_eq]
      have := h1_add_three_of_fg ρ
      omega
    rw [e]
    exact isOpen_setOf_finrank_cocycles_le _

end SU2Rep

namespace SU2Rep

open Matrix Topology AlgebraicSet

variable {Γ : Type*} [Group Γ]

/-- On an irreducible component, two values of `h¹ - h⁰` that are each taken on a whole non-empty
relatively open subset are equal. -/
theorem generic_unique {C : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hC : C ∈ AlgebraicSet.irreducibleComponents (coordinateRing Γ))
    {U U' : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hU : IsOpen[zariskiTopology (coordinateRing Γ)] U)
    (hU' : IsOpen[zariskiTopology (coordinateRing Γ)] U')
    (hne : (U ∩ C).Nonempty) (hne' : (U' ∩ C).Nonempty) {c c' : ℤ}
    (hc : ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c)
    (hc' : ∀ ρ ∈ U' ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c') : c = c' := by
  let := zariskiTopology (coordinateRing Γ)
  have hirr : IsIrreducible C := hC.1
  obtain ⟨ρ, hρC, hρU, hρU'⟩ := hirr.2 U U' hU hU'
    (by rwa [Set.inter_comm] at hne) (by rwa [Set.inter_comm] at hne')
  rw [← hc ρ ⟨hρU, hρC⟩, ← hc' ρ ⟨hρU', hρC⟩]

/-- For a finitely generated group, every irreducible component of `Hom(Γ, SU(2))` has a
non-empty relatively Zariski-open subset on which `h¹ - h⁰` is constant, equal to its smallest
value on the component. -/
theorem exists_generic_of_mem_irreducibleComponents [Group.FG Γ]
    {C : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hC : C ∈ AlgebraicSet.irreducibleComponents (coordinateRing Γ)) :
    ∃ c : ℤ, (∃ U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
      IsOpen[zariskiTopology (coordinateRing Γ)] U ∧ (U ∩ C).Nonempty ∧
        ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c) ∧
      ∀ ρ ∈ C, c ≤ (h1 ρ : ℤ) - (h0 ρ : ℤ) := by
  let := zariskiTopology (coordinateRing Γ)
  have hirr : IsIrreducible C := hC.1
  obtain ⟨ρ₁, hρ₁⟩ := hirr.1
  obtain ⟨m, ⟨ρ₀, hρ₀, rfl⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun z => ∃ ρ ∈ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = z)
    ⟨-3, fun z ⟨ρ, _, hz⟩ => hz ▸ neg_three_le_h1_sub_h0 ρ⟩ ⟨_, ρ₁, hρ₁, rfl⟩
  refine ⟨(h1 ρ₀ : ℤ) - (h0 ρ₀ : ℤ), ⟨{ρ | (h1 ρ : ℤ) - (h0 ρ : ℤ) ≤ (h1 ρ₀ : ℤ) - (h0 ρ₀ : ℤ)},
    isOpen_setOf_h1_sub_h0_le _,
    ⟨ρ₀, show (h1 ρ₀ : ℤ) - (h0 ρ₀ : ℤ) ≤ (h1 ρ₀ : ℤ) - (h0 ρ₀ : ℤ) from le_refl _, hρ₀⟩,
    fun ρ hρ => ?_⟩, fun ρ hρ => ?_⟩
  · exact le_antisymm hρ.1 (hmin _ ⟨ρ, hρ.2, rfl⟩)
  · exact hmin _ ⟨ρ, hρ, rfl⟩

/-- For a finitely generated group there is a generic value of `h¹ - h⁰`. -/
theorem generic_nonempty [Group.FG Γ] :
    {c : ℤ | ∃ C ∈ AlgebraicSet.irreducibleComponents (coordinateRing Γ),
      ∃ U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
        IsOpen[zariskiTopology (coordinateRing Γ)] U ∧
          (U ∩ C).Nonempty ∧ ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c}.Nonempty := by
  let := zariskiTopology (coordinateRing Γ)
  have hC := irreducibleComponent_mem_irreducibleComponents
    (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ)
  obtain ⟨c, ⟨U, hU, hne, hc⟩, -⟩ := exists_generic_of_mem_irreducibleComponents hC
  exact ⟨c, _, hC, U, hU, hne, hc⟩

/-- For a finitely generated group there is a largest generic value of `h¹ - h⁰`. -/
theorem exists_isGreatest_generic [Group.FG Γ] :
    ∃ c : ℤ, IsGreatest {c : ℤ | ∃ C ∈ AlgebraicSet.irreducibleComponents (coordinateRing Γ),
      ∃ U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
        IsOpen[zariskiTopology (coordinateRing Γ)] U ∧
          (U ∩ C).Nonempty ∧ ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c} c := by
  obtain ⟨n, s, hs⟩ := exists_fin_closure_eq_top (Γ := Γ)
  obtain ⟨c, hc, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun c => c ∈ {c : ℤ | ∃ C ∈ AlgebraicSet.irreducibleComponents (coordinateRing Γ),
      ∃ U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
        IsOpen[zariskiTopology (coordinateRing Γ)] U ∧
          (U ∩ C).Nonempty ∧ ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c})
    ⟨3 * (n : ℤ) - 3, fun z hz => by
      obtain ⟨ρ, rfl⟩ := exists_eq_of_mem_generic hz
      exact h1_sub_h0_le_of_closure_eq_top ρ hs⟩ generic_nonempty
  exact ⟨c, hc, fun z hz => hmax z hz⟩

/-- For a finitely generated group, every representation `ρ₀` is accompanied by a generic value
of `h¹ - h⁰` that is at least `-h⁰(ρ₀)`: on the irreducible component through `ρ₀`, the
representations with `h⁰ ≤ h⁰(ρ₀)` form a non-empty relatively open subset, which meets the one
where `h¹ - h⁰` takes its generic value. -/
theorem exists_generic_neg_h0_le [Group.FG Γ] (ρ₀ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    ∃ c ∈ {c : ℤ | ∃ C ∈ AlgebraicSet.irreducibleComponents (coordinateRing Γ),
      ∃ U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ),
        IsOpen[zariskiTopology (coordinateRing Γ)] U ∧
          (U ∩ C).Nonempty ∧ ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c}, -(h0 ρ₀ : ℤ) ≤ c := by
  let := zariskiTopology (coordinateRing Γ)
  have hC := irreducibleComponent_mem_irreducibleComponents ρ₀
  obtain ⟨c, ⟨U, hU, hne, hc⟩, -⟩ := exists_generic_of_mem_irreducibleComponents hC
  refine ⟨c, ⟨_, hC, U, hU, hne, hc⟩, ?_⟩
  have hirr : IsIrreducible (irreducibleComponent ρ₀) := hC.1
  obtain ⟨ρ, hρC, hρU, hρV⟩ := hirr.2 U {ρ | h0 ρ ≤ h0 ρ₀} hU (isOpen_setOf_h0_le _)
    (by rwa [Set.inter_comm] at hne) ⟨ρ₀, mem_irreducibleComponent, le_refl (h0 ρ₀)⟩
  rw [← hc ρ ⟨hρU, hρC⟩]
  have h1 : h0 ρ ≤ h0 ρ₀ := hρV
  omega

end SU2Rep

/-!
## Rational families of representations

A family of points of an algebraic set, parametrised by `ℝ^σ`, along which every regular function
is a polynomial in the parameters divided by a power of a polynomial without real zeros, has an
irreducible range. For `Hom(Γ, SU(2))` it is enough to check the coordinates of the values on a
generating set of `Γ`.
-/

namespace AlgebraicSet

open MvPolynomial

variable {V σ : Type*}

/-- The functions that become polynomial along a family `φ` of points, up to a power of a
fixed polynomial denominator, are stable under the operations of an algebra: if the generators
of a subalgebra have this property, so has every element. -/
theorem exists_eval_of_mem_adjoin {S : Set (V → ℝ)} (φ : (σ → ℝ) → V) (Q : MvPolynomial σ ℝ)
    (hS : ∀ f ∈ S, ∃ (k : ℕ) (P : MvPolynomial σ ℝ),
      ∀ x, f (φ x) * eval x Q ^ k = eval x P)
    {f : V → ℝ} (hf : f ∈ Algebra.adjoin ℝ S) :
    ∃ (k : ℕ) (P : MvPolynomial σ ℝ), ∀ x, f (φ x) * eval x Q ^ k = eval x P := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf => exact hS f hf
  | algebraMap c => exact ⟨0, C c, fun x => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨k, P, hP⟩ := hf
    obtain ⟨l, R, hR⟩ := hg
    refine ⟨k + l, P * Q ^ l + R * Q ^ k, fun x => ?_⟩
    simp only [Pi.add_apply, map_add, map_mul, map_pow, ← hP x, ← hR x]
    ring
  | mul f g _ _ hf hg =>
    obtain ⟨k, P, hP⟩ := hf
    obtain ⟨l, R, hR⟩ := hg
    refine ⟨k + l, P * R, fun x => ?_⟩
    simp only [Pi.mul_apply, map_mul, ← hP x, ← hR x]
    ring

/-- The range of a family of points of an algebraic set along which every regular function is
polynomial, up to a power of a denominator without real zeros, is irreducible for the Zariski
topology. -/
theorem isIrreducible_range_of_forall_exists_eval (A : Subalgebra ℝ (V → ℝ))
    (φ : (σ → ℝ) → V) (Q : MvPolynomial σ ℝ) (hQ : ∀ x, eval x Q ≠ 0)
    (h : ∀ f : A, ∃ (k : ℕ) (P : MvPolynomial σ ℝ),
      ∀ x, (f : V → ℝ) (φ x) * eval x Q ^ k = eval x P) :
    @IsIrreducible V (zariskiTopology A) (Set.range φ) := by
  let _ := zariskiTopology A
  refine ⟨⟨φ 0, 0, rfl⟩, ?_⟩
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro C₁ C₂ h₁ h₂ hsub
  obtain ⟨S₁, rfl⟩ := (isClosed_iff A C₁).1 h₁
  obtain ⟨S₂, rfl⟩ := (isClosed_iff A C₂).1 h₂
  by_contra hcon
  push Not at hcon
  obtain ⟨hc₁, hc₂⟩ := hcon
  have key : ∀ S : Set A, ¬ Set.range φ ⊆ zeroLocus A S →
      ∃ f ∈ S, ∃ P : MvPolynomial σ ℝ, P ≠ 0 ∧ ∀ x, eval x P ≠ 0 → (f : V → ℝ) (φ x) ≠ 0 := by
    intro S hS
    have : ∃ f ∈ S, ∃ x, (f : V → ℝ) (φ x) ≠ 0 := by
      by_contra hne
      push Not at hne
      apply hS
      rintro _ ⟨x, rfl⟩ f hf
      exact hne f hf x
    obtain ⟨f, hf, x₀, hx₀⟩ := this
    obtain ⟨k, P, hP⟩ := h f
    refine ⟨f, hf, P, fun h0 => ?_, fun x hx hfx => ?_⟩
    · have := hP x₀
      rw [h0, map_zero] at this
      exact mul_ne_zero hx₀ (pow_ne_zero _ (hQ x₀)) this
    · apply hx
      rw [← hP x, hfx, zero_mul]
  obtain ⟨f₁, hf₁, P₁, hP₁, hx₁⟩ := key S₁ hc₁
  obtain ⟨f₂, hf₂, P₂, hP₂, hx₂⟩ := key S₂ hc₂
  obtain ⟨x, hx⟩ : ∃ x, eval x (P₁ * P₂) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact mul_ne_zero hP₁ hP₂ (MvPolynomial.funext fun x => by simpa using hall x)
  rw [map_mul] at hx
  rcases hsub ⟨x, rfl⟩ with h | h
  · exact hx₁ x (left_ne_zero_of_mul hx) (h f₁ hf₁)
  · exact hx₂ x (right_ne_zero_of_mul hx) (h f₂ hf₂)

end AlgebraicSet

namespace SU2Rep

open Matrix AlgebraicSet MvPolynomial

variable {Γ : Type*} [Group Γ] {σ : Type*}

/-- A family of representations whose values on a generating set have coordinates that are
polynomial in the parameters, up to powers of a denominator without real zeros, has an
irreducible range in `Hom(Γ, SU(2))`. -/
theorem isIrreducible_range_of_rational {S : Set Γ} (hS : Subgroup.closure S = ⊤)
    (φ : (σ → ℝ) → (Γ →* specialUnitaryGroup (Fin 2) ℂ)) (Q : MvPolynomial σ ℝ)
    (hQ : ∀ x, eval x Q ≠ 0)
    (h : ∀ g ∈ S, ∀ i j : Fin 2,
      (∃ (k : ℕ) (P : MvPolynomial σ ℝ), ∀ x, ((φ x g).1 i j).re * eval x Q ^ k = eval x P) ∧
        ∃ (k : ℕ) (P : MvPolynomial σ ℝ), ∀ x, ((φ x g).1 i j).im * eval x Q ^ k = eval x P) :
    @IsIrreducible _ (zariskiTopology (coordinateRing Γ)) (Set.range φ) := by
  apply isIrreducible_range_of_forall_exists_eval (coordinateRing Γ) φ Q hQ
  rintro ⟨f, hf⟩
  rw [coordinateRing_eq_adjoin_of_closure_eq_top hS] at hf
  refine exists_eval_of_mem_adjoin φ Q ?_ hf
  rintro _ ⟨g, hg, i, j, rfl | rfl⟩
  · exact (h g hg i j).1
  · exact (h g hg i j).2

end SU2Rep

/-!
## Free abelian groups

The group `SU(2)` is parametrised rationally by `ℝ³`. Twisting a central representation of `ℤⁿ` by
the elements of `SU(2)` gives an irreducible subset of `Hom(ℤⁿ, SU(2))` that contains
representations that are not central. So every irreducible component contains such a
representation, and the only generic value of `h¹ - h⁰` is `n - 1`.
-/

namespace SU2Rep

open Matrix AlgebraicSet MvPolynomial Topology

/-- The rational parametrisation of `SU(2)` by `ℝ³` (the inverse of the stereographic projection
of the 3-sphere from `-1`): the matrix with first row
`((1 - r + 2 i x) / (1 + r), 2 (y + i z) / (1 + r))`, `r = x² + y² + z²`. -/
noncomputable def cayley (x y z : ℝ) : specialUnitaryGroup (Fin 2) ℂ :=
  su2Mk ⟨(1 - (x ^ 2 + y ^ 2 + z ^ 2)) / (1 + (x ^ 2 + y ^ 2 + z ^ 2)),
      2 * x / (1 + (x ^ 2 + y ^ 2 + z ^ 2))⟩
    ⟨2 * y / (1 + (x ^ 2 + y ^ 2 + z ^ 2)), 2 * z / (1 + (x ^ 2 + y ^ 2 + z ^ 2))⟩ (by
      have h : (1 + (x ^ 2 + y ^ 2 + z ^ 2)) ≠ 0 := by positivity
      rw [← Complex.ofReal_add, ← Complex.ofReal_one, Complex.ofReal_inj]
      simp only [Complex.normSq_mk]
      field_simp
      ring)

/-- The entries of `cayley x y z`. -/
theorem coe_cayley (x y z : ℝ) :
    (cayley x y z).1 = !![⟨(1 - (x ^ 2 + y ^ 2 + z ^ 2)) / (1 + (x ^ 2 + y ^ 2 + z ^ 2)),
        2 * x / (1 + (x ^ 2 + y ^ 2 + z ^ 2))⟩,
      ⟨2 * y / (1 + (x ^ 2 + y ^ 2 + z ^ 2)), 2 * z / (1 + (x ^ 2 + y ^ 2 + z ^ 2))⟩;
      ⟨-(2 * y / (1 + (x ^ 2 + y ^ 2 + z ^ 2))), 2 * z / (1 + (x ^ 2 + y ^ 2 + z ^ 2))⟩,
      ⟨(1 - (x ^ 2 + y ^ 2 + z ^ 2)) / (1 + (x ^ 2 + y ^ 2 + z ^ 2)),
        -(2 * x / (1 + (x ^ 2 + y ^ 2 + z ^ 2)))⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cayley, su2Mk, Complex.ext_iff]

/-- `cayley 0 0 0` is the identity. -/
theorem cayley_zero : cayley 0 0 0 = 1 := by
  apply Subtype.ext
  rw [coe_cayley]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]

/-- `cayley 1 0 0` is `diag(i, -i)`. -/
theorem cayley_one : cayley 1 0 0 = diagI := by
  apply Subtype.ext
  rw [coe_cayley, coe_diagI]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> norm_num

/-- The coordinates of `cayley x y z`, multiplied by `1 + x² + y² + z²`, are polynomials in
`x`, `y`, `z`. -/
theorem exists_eval_cayley (a b : Fin 2) :
    (∃ P : MvPolynomial (Fin 3) ℝ, ∀ x : Fin 3 → ℝ,
      ((cayley (x 0) (x 1) (x 2)).1 a b).re *
        eval x (1 + (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) : MvPolynomial (Fin 3) ℝ) = eval x P) ∧
    ∃ P : MvPolynomial (Fin 3) ℝ, ∀ x : Fin 3 → ℝ,
      ((cayley (x 0) (x 1) (x 2)).1 a b).im *
        eval x (1 + (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) : MvPolynomial (Fin 3) ℝ) = eval x P := by
  have hpos : ∀ x : Fin 3 → ℝ, 1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≠ 0 := fun x => by positivity
  fin_cases a <;> fin_cases b
  · refine ⟨⟨1 - (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2), fun x => ?_⟩, ⟨2 * X 0, fun x => ?_⟩⟩ <;>
    · rw [coe_cayley]
      simp [div_mul_cancel₀ _ (hpos x)]
  · refine ⟨⟨2 * X 1, fun x => ?_⟩, ⟨2 * X 2, fun x => ?_⟩⟩ <;>
    · rw [coe_cayley]
      simp [div_mul_cancel₀ _ (hpos x)]
  · refine ⟨⟨-(2 * X 1), fun x => ?_⟩, ⟨2 * X 2, fun x => ?_⟩⟩ <;>
    · rw [coe_cayley]
      simp [div_mul_cancel₀ _ (hpos x)]
  · refine ⟨⟨1 - (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2), fun x => ?_⟩, ⟨-(2 * X 0), fun x => ?_⟩⟩ <;>
    · rw [coe_cayley]
      simp [div_mul_cancel₀ _ (hpos x)]

/-- A matrix of `SU(2)` equal to `1` or `-1` commutes with every element of `SU(2)`. -/
theorem mul_comm_of_central {A : specialUnitaryGroup (Fin 2) ℂ} (hA : A.1 = 1 ∨ A.1 = -1)
    (B : specialUnitaryGroup (Fin 2) ℂ) : A * B = B * A := by
  apply Subtype.ext
  change A.1 * B.1 = B.1 * A.1
  rcases hA with h | h <;> rw [h] <;> simp

section FreeAbelian

variable {n : ℕ}

/-- The twist of a central representation `p` of `ℤⁿ` by powers of an element `R` of `SU(2)`:
`g ↦ p(g) R ^ k`, where `k` is the coordinate of `g` of index `i₀`. -/
noncomputable def twistHom (p : Multiplicative (Fin n → ℤ) →* specialUnitaryGroup (Fin 2) ℂ)
    (hp : ∀ g, (p g).1 = 1 ∨ (p g).1 = -1) (i₀ : Fin n) (R : specialUnitaryGroup (Fin 2) ℂ) :
    Multiplicative (Fin n → ℤ) →* specialUnitaryGroup (Fin 2) ℂ where
  toFun g := p g * R ^ (Multiplicative.toAdd g i₀)
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, toAdd_mul, Pi.add_apply, _root_.zpow_add, mul_assoc, mul_assoc,
      ← mul_assoc (p h), mul_comm_of_central (hp h), mul_assoc]

/-- The value of `twistHom`. -/
theorem twistHom_apply (p : Multiplicative (Fin n → ℤ) →* specialUnitaryGroup (Fin 2) ℂ)
    (hp : ∀ g, (p g).1 = 1 ∨ (p g).1 = -1) (i₀ : Fin n) (R : specialUnitaryGroup (Fin 2) ℂ)
    (g : Multiplicative (Fin n → ℤ)) :
    twistHom p hp i₀ R g = p g * R ^ (Multiplicative.toAdd g i₀) := rfl

/-- The twist by the identity is the representation itself. -/
theorem twistHom_one (p : Multiplicative (Fin n → ℤ) →* specialUnitaryGroup (Fin 2) ℂ)
    (hp : ∀ g, (p g).1 = 1 ∨ (p g).1 = -1) (i₀ : Fin n) : twistHom p hp i₀ 1 = p :=
  MonoidHom.ext fun g => by simp [twistHom_apply]

/-- The twists of a central representation of `ℤⁿ` by the matrices `cayley x y z` form an
irreducible subset of `Hom(ℤⁿ, SU(2))`. -/
theorem isIrreducible_range_twistHom_cayley
    (p : Multiplicative (Fin n → ℤ) →* specialUnitaryGroup (Fin 2) ℂ)
    (hp : ∀ g, (p g).1 = 1 ∨ (p g).1 = -1) (i₀ : Fin n) :
    @IsIrreducible _ (zariskiTopology (coordinateRing (Multiplicative (Fin n → ℤ))))
      (Set.range fun x : Fin 3 → ℝ => twistHom p hp i₀ (cayley (x 0) (x 1) (x 2))) := by
  refine isIrreducible_range_of_rational closure_range_ofAdd_single _
    (1 + (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) : MvPolynomial (Fin 3) ℝ) (fun x => ?_) ?_
  · simp only [map_add, map_one, map_pow, eval_X]
    positivity
  · rintro _ ⟨i, rfl⟩ a b
    by_cases hi : i = i₀
    · subst hi
      have hval : ∀ x : Fin 3 → ℝ, (twistHom p hp i (cayley (x 0) (x 1) (x 2))
          (Multiplicative.ofAdd (Pi.single i 1))).1 =
            (p (Multiplicative.ofAdd (Pi.single i 1))).1 * (cayley (x 0) (x 1) (x 2)).1 := by
        intro x
        rw [twistHom_apply]
        simp
      obtain ⟨⟨P, hP⟩, ⟨R, hR⟩⟩ := exists_eval_cayley a b
      rcases hp (Multiplicative.ofAdd (Pi.single i 1)) with h | h
      · exact ⟨⟨1, P, fun x => by rw [hval, h, one_mul, pow_one, hP]⟩,
          ⟨1, R, fun x => by rw [hval, h, one_mul, pow_one, hR]⟩⟩
      · exact ⟨⟨1, -P, fun x => by
            rw [hval, h, neg_one_mul, neg_apply, Complex.neg_re, neg_mul, pow_one, hP, map_neg]⟩,
          ⟨1, -R, fun x => by
            rw [hval, h, neg_one_mul, neg_apply, Complex.neg_im, neg_mul, pow_one, hR, map_neg]⟩⟩
    · have hval : ∀ x : Fin 3 → ℝ, (twistHom p hp i₀ (cayley (x 0) (x 1) (x 2))
          (Multiplicative.ofAdd (Pi.single i 1))).1 =
            (p (Multiplicative.ofAdd (Pi.single i 1))).1 := by
        intro x
        rw [twistHom_apply]
        simp [Ne.symm hi]
      exact ⟨⟨0, C ((p (Multiplicative.ofAdd (Pi.single i 1))).1 a b).re, fun x => by
          rw [hval]; simp⟩,
        ⟨0, C ((p (Multiplicative.ofAdd (Pi.single i 1))).1 a b).im, fun x => by
          rw [hval]; simp⟩⟩

/-- An irreducible subset of `Hom(Γ, SU(2))` all of whose points are central representations is
a single point. -/
theorem eq_of_mem_of_isIrreducible_of_forall_central {Γ : Type*} [Group Γ]
    {C : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hC : @IsIrreducible _ (zariskiTopology (coordinateRing Γ)) C)
    (hcen : ∀ ρ ∈ C, ∀ g : Γ, (ρ g).1 = 1 ∨ (ρ g).1 = -1)
    {p q : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hp : p ∈ C) (hq : q ∈ C) : p = q := by
  let _ := zariskiTopology (coordinateRing Γ)
  refine MonoidHom.ext fun g => ?_
  have hsub : C ⊆ {ρ | ρ g = 1} ∪ {ρ | ρ g = diagI * diagI} := fun ρ hρ => by
    rcases hcen ρ hρ g with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext (h.trans coe_diagI_mul_diagI.symm))
  rcases (isPreirreducible_iff_isClosed_union_isClosed.1 hC.2) _ _
    (isClosed_setOf_apply_eq g 1) (isClosed_setOf_apply_eq g (diagI * diagI)) hsub with h | h
  · exact (h hp).trans (h hq).symm
  · exact (h hp).trans (h hq).symm

/-- Every irreducible component of `Hom(ℤⁿ, SU(2))`, `n ≥ 1`, contains a representation that is
not central: a component of central representations would be a point `p`, contained in the
larger irreducible set of the twists of `p`. -/
theorem exists_mem_h0_le_one_of_mem_irreducibleComponents (i₀ : Fin n)
    {C : Set (Multiplicative (Fin n → ℤ) →* specialUnitaryGroup (Fin 2) ℂ)}
    (hC : C ∈ AlgebraicSet.irreducibleComponents (coordinateRing (Multiplicative (Fin n → ℤ)))) :
    ∃ ρ ∈ C, h0 ρ ≤ 1 := by
  let _ := zariskiTopology (coordinateRing (Multiplicative (Fin n → ℤ)))
  by_contra hcon
  push Not at hcon
  have hcen : ∀ ρ ∈ C, ∀ g : Multiplicative (Fin n → ℤ), (ρ g).1 = 1 ∨ (ρ g).1 = -1 :=
    fun ρ hρ => (h0_eq_three_iff ρ).mp (by
      have := hcon ρ hρ
      rcases h0_eq_zero_or_one_or_three ρ with h | h | h <;> omega)
  have hirr : IsIrreducible C := hC.1
  obtain ⟨p, hp⟩ := hirr.1
  have hsub : C ⊆ Set.range fun x : Fin 3 → ℝ =>
      twistHom p (hcen p hp) i₀ (cayley (x 0) (x 1) (x 2)) := by
    intro q hq
    refine ⟨0, ?_⟩
    rw [← eq_of_mem_of_isIrreducible_of_forall_central hirr hcen hp hq]
    simp [cayley_zero, twistHom_one]
  have hle := hC.2 (isIrreducible_range_twistHom_cayley p (hcen p hp) i₀) hsub
  have hmem : twistHom p (hcen p hp) i₀ diagI ∈ C :=
    hle ⟨![1, 0, 0], by simp [cayley_one]⟩
  have h1 := hcen _ hmem (Multiplicative.ofAdd (Pi.single i₀ 1))
  rw [twistHom_apply] at h1
  simp only [toAdd_ofAdd, Pi.single_eq_same, zpow_one] at h1
  have hI : (diagI : specialUnitaryGroup (Fin 2) ℂ).1 0 0 = Complex.I := by
    rw [coe_diagI]
    rfl
  have h2 : ((p (Multiplicative.ofAdd (Pi.single i₀ 1)) * diagI :
      specialUnitaryGroup (Fin 2) ℂ).1 0 0).im ≠ 0 := by
    change (((p (Multiplicative.ofAdd (Pi.single i₀ 1))).1 * diagI.1) 0 0).im ≠ 0
    rcases hcen p hp (Multiplicative.ofAdd (Pi.single i₀ 1)) with h | h <;> rw [h] <;>
      simp [hI]
  rcases h1 with h | h <;> rw [h] at h2 <;> simp at h2

/-- The only generic value of `h¹ - h⁰` on `ℤⁿ`, `n ≥ 1`, is `n - 1`, its value at the
representations that are not central. -/
theorem generic_freeAbelian (hn : 1 ≤ n) :
    {c : ℤ | ∃ C ∈ AlgebraicSet.irreducibleComponents
        (coordinateRing (Multiplicative (Fin n → ℤ))),
      ∃ U : Set (Multiplicative (Fin n → ℤ) →* specialUnitaryGroup (Fin 2) ℂ),
        IsOpen[zariskiTopology (coordinateRing (Multiplicative (Fin n → ℤ)))] U ∧
          (U ∩ C).Nonempty ∧ ∀ ρ ∈ U ∩ C, (h1 ρ : ℤ) - (h0 ρ : ℤ) = c} = {(n : ℤ) - 1} := by
  let _ := zariskiTopology (coordinateRing (Multiplicative (Fin n → ℤ)))
  have hval : ∀ ρ : Multiplicative (Fin n → ℤ) →* specialUnitaryGroup (Fin 2) ℂ,
      h0 ρ ≤ 1 → (h1 ρ : ℤ) - (h0 ρ : ℤ) = (n : ℤ) - 1 := by
    intro ρ hρ
    have h0' : h0 ρ = 1 := by
      have := h0_ne_zero_of_comm (fun g h => mul_comm g h) ρ
      omega
    obtain ⟨-, g₀, hg₀⟩ := (h0_eq_one_iff ρ).mp h0'
    have hv : vecPart (ρ g₀).1 ≠ 0 := fun h => by
      rcases (vecPart_eq_zero_iff (ρ g₀)).mp h with h | h
      · exact hg₀.1 h
      · exact hg₀.2 h
    rw [h1_freeAbelian_of_vecPart_ne_zero ρ hv, h0']
    norm_num
  have hopen : IsOpen {ρ : Multiplicative (Fin n → ℤ) →* specialUnitaryGroup (Fin 2) ℂ |
      h0 ρ ≤ 1} := isOpen_setOf_h0_le 1
  apply Set.eq_singleton_iff_unique_mem.mpr
  constructor
  · obtain ⟨ρ, -, hρ⟩ := exists_mem_h0_le_one_of_mem_irreducibleComponents ⟨0, hn⟩
      (irreducibleComponent_mem_irreducibleComponents
        (1 : Multiplicative (Fin n → ℤ) →* specialUnitaryGroup (Fin 2) ℂ))
    exact mem_generic_of_isOpen hopen ⟨ρ, hρ⟩ fun ρ hρ => hval ρ hρ
  · rintro c ⟨C, hC, U, hU, hne, hc⟩
    obtain ⟨ρ₁, hρ₁C, hρ₁⟩ := exists_mem_h0_le_one_of_mem_irreducibleComponents ⟨0, hn⟩ hC
    have hirr : IsIrreducible C := hC.1
    obtain ⟨ρ, hρC, hρU, hρV⟩ := hirr.2 U _ hU hopen
      (by rwa [Set.inter_comm] at hne) ⟨ρ₁, hρ₁C, hρ₁⟩
    rw [← hc ρ ⟨hρU, hρC⟩, hval ρ hρV]

end FreeAbelian

end SU2Rep
