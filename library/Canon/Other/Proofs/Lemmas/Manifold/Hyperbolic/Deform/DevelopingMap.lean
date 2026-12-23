import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoreCoverExists
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.SmoothPoints
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Developing maps of deformed holonomies

A holonomy family near the inclusion comes with a matrix for every cell of the core and a normal
form at every cusp. The mean of the points which the cells and the model of the cusp propose,
weighted by a partition of unity and a cutoff in the horoballs, is a developing map for it.

## Main results

* `Canon.DeformedEnd.IsHolonomyFamily`
* `Canon.DeformedEnd.developing_smul`
* `Canon.DeformedEnd.contDiffOn_developing`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups ContDiff ComplexOrder Matrix

namespace Canon.DeformedEnd

open UpperHalfSpace3 LatticeCusp CoreCover EquivariantForm

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- A differentiable family of representations `ρ` of `Γ` through the inclusion, given by
matrices `b` on the indices of the cells, which are conjugate at the cusp `i` to the holonomy of
the model of parameters `T u i` and `u i` by `k u i`. -/
structure IsHolonomyFamily [Fintype ι] (g : ι → SL(2, ℂ)) (m l : ι → Γ) (τ : ι → ℂ)
    (U : Set (ι → ℂ))
    (ρ : (ι → ℂ) → Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3))
    (b : (ι → ℂ) → Γ × V → SL(2, ℂ)) (k : (ι → ℂ) → ι → SL(2, ℂ)) (T : (ι → ℂ) → ι → ℂ) :
    Prop where
  isOpen : IsOpen U
  zero_mem : (0 : ι → ℂ) ∈ U
  map_cell : ∀ u ∈ U, ∀ (γ : Γ) (x : Γ × V) (q : UpperHalfSpace3),
    ρ u γ ((b u x)⁻¹ • q) = (b u (γ * x.1, x.2))⁻¹ • γ • q
  exists_matrix : ∀ γ : Γ, ∃ K : (ι → ℂ) → SL(2, ℂ),
    (∀ r s, ContDiffOn ℝ 1 (fun u => K u r s) U) ∧ ∀ u ∈ U, ∀ q, ρ u γ q = K u • γ • q
  meridian : ∀ u ∈ U, ∀ i q, ρ u (m i) (k u i • q) = k u i • bendIso (u i) 1 q
  longitude : ∀ u ∈ U, ∀ i q, ρ u (l i) (k u i • q) = k u i • bendIso (u i) (T u i) q
  holonomy_zero : ∀ (γ : Γ) q, ρ 0 γ q = γ • q
  cell_zero : ∀ x (q : UpperHalfSpace3), b 0 x • q = q
  conjugator_zero : ∀ i (q : UpperHalfSpace3), k 0 i • q = g i • q
  modulus_zero : T 0 = τ
  contDiffOn_cell : ∀ x r s, ContDiffOn ℝ 1 (fun u => b u x r s) U
  contDiffOn_conjugator : ∀ i r s, ContDiffOn ℝ 1 (fun u => k u i r s) U
  contDiffOn_modulus : ∀ i, ContDiffOn ℝ 1 (fun u => T u i) U

variable (g : ι → SL(2, ℂ)) (h : ι → ℝ) (τ : ι → ℂ) (χ : Γ × V → Space → ℝ)
  (ρ : (ι → ℂ) → Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3))
  (b : (ι → ℂ) → Γ × V → SL(2, ℂ)) (k : (ι → ℂ) → ι → SL(2, ℂ)) (T : (ι → ℂ) → ι → ℂ)

/-- The weight of the translate by `γ⁻¹` of the horoball `i`: positive inside it, one from twice
its height on. -/
def endWeight (i : ι) (γ : Γ) (p : UpperHalfSpace3) : ℝ :=
  Real.smoothTransition (((g i)⁻¹ • γ • p).height / h i - 1)

/-- The point which the model proposes in the translate by `γ⁻¹` of the horoball `i`. -/
def endPoint (u : ι → ℂ) (i : ι) (γ : Γ) (p : UpperHalfSpace3) : UpperHalfSpace3 :=
  (ρ u γ)⁻¹ (k u i • endModel (τ i) (T u i) (u i) ((g i)⁻¹ • γ • p))

/-- The weighted sum of the forms of the points which the cells propose. -/
def cellForm (u : ι → ℂ) (p : UpperHalfSpace3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ᶠ x, χ x p.toEuclidean • ((b u x)⁻¹ • p).toHermitian

/-- The sum over the cells, mixed with the model in the translate of the horoball `i`. -/
def blendForm (u : ι → ℂ) (i : ι) (γ : Γ) (p : UpperHalfSpace3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 - endWeight g h i γ p) • cellForm χ b u p +
    endWeight g h i γ p • (endPoint g τ ρ k T u i γ p).toHermitian

open Classical in
/-- The form of the developed point. -/
def developingForm (u : ι → ℂ) (p : UpperHalfSpace3) : Matrix (Fin 2) (Fin 2) ℂ :=
  if hp : ∃ x : ι × Γ, h x.1 < ((g x.1)⁻¹ • x.2 • p).height then
    blendForm g h τ χ ρ b k T u hp.choose.1 hp.choose.2 p
  else cellForm χ b u p

/-- The developing map of the holonomy with parameter `u`. -/
def developing (u : ι → ℂ) (p : UpperHalfSpace3) : UpperHalfSpace3 :=
  ofHermitian (developingForm g h τ χ ρ b k T u p)

variable {g h τ χ ρ b k T} {m l : ι → Γ} {U : Set (ι → ℂ)} {c : V → UpperHalfSpace3} {r : ℝ}
  {u : ι → ℂ}

/-- At a point only finitely many members of a partition are not zero. -/
theorem finite_support (hχ : IsPartition g h c r χ) (p : UpperHalfSpace3) :
    {x | χ x p.toEuclidean ≠ 0}.Finite :=
  (hχ.finite_meeting {p.toEuclidean} isCompact_singleton
    (singleton_subset_iff.2 p.height_pos)).subset fun _ hx =>
      ⟨p.toEuclidean, subset_tsupport _ hx, rfl⟩

/-- The sum over the cells is positive semidefinite, and definite on the closed core. -/
theorem posSemidef_cellForm (hχ : IsPartition g h c r χ) (p : UpperHalfSpace3) :
    (cellForm χ b u p).PosSemidef ∧
      (p ∈ closedCoreRegion Γ g h → (cellForm χ b u p).PosDef) := by
  have hsup := finite_support hχ p
  have heq : cellForm χ b u p = ∑ x ∈ hsup.toFinset,
      χ x p.toEuclidean • ((b u x)⁻¹ • p).toHermitian :=
    finsum_eq_sum_of_support_subset _ fun x hx => by
      simp only [Finite.coe_toFinset, mem_ofPred_eq]
      exact left_ne_zero_of_smul hx
  refine ⟨heq ▸ Matrix.posSemidef_sum _ fun x _ =>
    (posDef_toHermitian _).posSemidef.smul (hχ.nonneg _ _), fun hp => ?_⟩
  rw [heq]
  refine Matrix.posDef_sum ?_ fun x hx => (posDef_toHermitian _).smul
    ((hχ.nonneg _ _).lt_of_ne' (by simpa using hx))
  refine Finset.nonempty_iff_ne_empty.2 fun he => ?_
  have h1 := hχ.finsum_eq_one p hp
  rw [finsum_eq_zero_of_forall_eq_zero fun x => by
    simpa using (Finset.eq_empty_iff_forall_notMem.1 he x)] at h1
  exact zero_ne_one h1

variable [Fintype ι]

/-- The holonomy of the lattice of a cusp in the frame of its conjugator. -/
theorem IsHolonomyFamily.map_lattice (hS : IsHolonomyFamily g m l τ U ρ b k T) (hu : u ∈ U)
    (i : ι) (a c : ℤ) (q : UpperHalfSpace3) :
    ρ u (m i ^ a * l i ^ c) (k u i • q) = k u i • bendIso (u i) (a + c * T u i) q := by
  let F : Multiplicative ℂ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :=
    (MulAut.conj (IsometryEquiv.constSMul (k u i))).toMonoidHom.comp
      (MonoidHom.mk' (fun z => bendIso (u i) z.toAdd) fun x y => bendIso_add _ _ _)
  have hF : ∀ z q, F (.ofAdd z) (k u i • q) = k u i • bendIso (u i) z q := fun z q => by
    show k u i • bendIso (u i) z ((IsometryEquiv.constSMul (k u i)).symm (k u i • q)) = _
    simp
  have key : ∀ γ z, (∀ q, ρ u γ (k u i • q) = k u i • bendIso (u i) z q) →
      ρ u γ = F (.ofAdd z) := fun γ z hγ => IsometryEquiv.ext fun p => by
    rw [← smul_inv_smul (k u i) p, hγ, hF]
  rw [map_mul, map_zpow, map_zpow, key _ _ (hS.meridian u hu i), key _ _ (hS.longitude u hu i),
    ← map_zpow F, ← map_zpow F, ← map_mul F, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, hF]
  simp

section Translates

variable (hD : IsCuspData Γ g h m l τ) (hS : IsHolonomyFamily g m l τ U ρ b k T)

include hD hS

/-- Equal translates of a horoball give equal proposals. -/
theorem endPoint_eq (hu : u ∈ U) {i : ι} {γ δ : Γ}
    (heq : ∀ w : UpperHalfSpace3, ((g i)⁻¹ • γ • w).height = ((g i)⁻¹ • δ • w).height)
    (p : UpperHalfSpace3) :
    endPoint g τ ρ k T u i δ p = endPoint g τ ρ k T u i γ p := by
  have htop : h i ≤ ((g i)⁻¹ • g i • (⟨0, h i, hD.height_pos i⟩ : UpperHalfSpace3)).height :=
    le_of_eq (by rw [inv_smul_smul])
  obtain ⟨-, a, e, hae⟩ := hD.eq_of_height_le i i (δ * γ⁻¹) _ htop (by
    rw [mul_smul, ← heq, smul_inv_smul]
    exact htop)
  obtain rfl : δ = m i ^ a * l i ^ e * γ := by rw [← hae, inv_mul_cancel_right]
  have hmod : ((e : ℂ) * τ i + (a : ℂ) * 1) = a + e * τ i := by ring
  unfold endPoint
  rw [map_mul, mul_smul (m i ^ a * l i ^ e) γ, hD.lattice_smul, hmod,
    endModel_translationMatrix (hD.tau_im_ne_zero i), ← hS.map_lattice hu i a e]
  simp [mul_inv_rev, IsometryEquiv.mul_apply]

/-- Near a translate of a horoball the form is the mixture with the model of that translate. -/
theorem developingForm_eq {ε : ℝ} (hsep : ∀ (i j : ι) (γ δ : Γ) (p q : UpperHalfSpace3),
      h i ≤ ((g i)⁻¹ • γ • p).height → h j ≤ ((g j)⁻¹ • δ • q).height → dist p q ≤ ε →
      i = j ∧ ∀ w : UpperHalfSpace3, ((g i)⁻¹ • γ • w).height = ((g i)⁻¹ • δ • w).height)
    (hu : u ∈ U) {i : ι} {γ : Γ} {p q : UpperHalfSpace3} (hq : h i ≤ ((g i)⁻¹ • γ • q).height)
    (hpq : dist p q ≤ ε) :
    developingForm g h τ χ ρ b k T u p = blendForm g h τ χ ρ b k T u i γ p := by
  by_cases hp : ∃ x : ι × Γ, h x.1 < ((g x.1)⁻¹ • x.2 • p).height
  · obtain ⟨heq, hw⟩ := hsep i hp.choose.1 γ hp.choose.2 q p hq hp.choose_spec.le
      (by rwa [dist_comm])
    rw [developingForm, dif_pos hp, ← heq]
    unfold blendForm endWeight
    rw [endPoint_eq hD hS hu hw p, hw p]
  · rw [developingForm, dif_neg hp, blendForm, endWeight, Real.smoothTransition.zero_of_nonpos]
    · simp
    · simp only [not_exists, not_lt] at hp
      rw [sub_nonpos, div_le_one (hD.height_pos i)]
      exact hp (i, γ)

omit hS [Fintype ι] in
/-- The form of the developed point is positive definite. -/
theorem posDef_developingForm (hχ : IsPartition g h c r χ) (p : UpperHalfSpace3) :
    (developingForm g h τ χ ρ b k T u p).PosDef := by
  by_cases hp : ∃ x : ι × Γ, h x.1 < ((g x.1)⁻¹ • x.2 • p).height
  · rw [developingForm, dif_pos hp, blendForm]
    refine Matrix.PosDef.posSemidef_add
      ((posSemidef_cellForm hχ p).1.smul (sub_nonneg.2 (Real.smoothTransition.le_one _)))
      ((posDef_toHermitian _).smul (Real.smoothTransition.pos_of_pos ?_))
    rw [sub_pos, one_lt_div (hD.height_pos _)]
    exact hp.choose_spec
  · rw [developingForm, dif_neg hp]
    exact (posSemidef_cellForm hχ p).2 fun i γ => not_lt.1 fun hlt => hp ⟨(i, γ), hlt⟩

/-- The developing map is equivariant for the holonomy. -/
theorem developing_smul (hχ : IsPartition g h c r χ) (hu : u ∈ U) (γ : Γ) (p : UpperHalfSpace3) :
    developing g h τ χ ρ b k T u (γ • p) = ρ u γ (developing g h τ χ ρ b k T u p) := by
  obtain ⟨Φ, hΦ⟩ := exists_hermitianAction (ρ u γ)
  have hcell : cellForm χ b u (γ • p) = Φ (cellForm χ b u p) := by
    have hfin : (Function.support fun x => χ x p.toEuclidean •
        ((b u x)⁻¹ • p).toHermitian).Finite :=
      (finite_support hχ p).subset fun x hx => left_ne_zero_of_smul hx
    rw [cellForm, cellForm, ← finsum_comp_equiv ((Equiv.mulLeft γ).prodCongr (Equiv.refl V)),
      map_finsum Φ hfin]
    refine finsum_congr fun x => ?_
    show χ (γ * x.1, x.2) _ • _ = _
    rw [hχ.translate, map_smul, ← hΦ, hS.map_cell u hu]
    rfl
  have hsep : ∀ (i j : ι) (γ δ : Γ) (p q : UpperHalfSpace3),
      h i ≤ ((g i)⁻¹ • γ • p).height → h j ≤ ((g j)⁻¹ • δ • q).height → dist p q ≤ 0 →
      i = j ∧ ∀ w : UpperHalfSpace3, ((g i)⁻¹ • γ • w).height = ((g i)⁻¹ • δ • w).height :=
    fun i j γ δ p q h1 h2 h3 =>
      hD.eq_of_height_le_height h1 (dist_le_zero.1 h3 ▸ h2)
  suffices hform : developingForm g h τ χ ρ b k T u (γ • p) =
      Φ (developingForm g h τ χ ρ b k T u p) by
    rw [developing, hform, map_ofHermitian hΦ (posDef_developingForm hD hχ p)]
    rfl
  by_cases hp : ∃ x : ι × Γ, h x.1 < ((g x.1)⁻¹ • x.2 • γ • p).height
  · obtain ⟨⟨i, δ⟩, hx⟩ := hp
    rw [developingForm_eq hD hS hsep hu hx.le (dist_self _).le,
      developingForm_eq hD hS hsep hu (γ := δ * γ) (by rw [mul_smul]; exact hx.le)
        (dist_self p).le]
    have he : endPoint g τ ρ k T u i δ (γ • p) =
        ρ u γ (endPoint g τ ρ k T u i (δ * γ) p) := by
      unfold endPoint
      rw [mul_smul, map_mul, mul_inv_rev, IsometryEquiv.mul_apply, ← IsometryEquiv.mul_apply,
        mul_inv_cancel, IsometryEquiv.coe_one, id_eq]
    rw [blendForm, blendForm, he, hcell, hΦ, map_add, map_smul, map_smul]
    unfold endWeight
    rw [mul_smul]
  · rw [developingForm, dif_neg hp, developingForm, dif_neg, hcell]
    rintro ⟨⟨i, δ⟩, hx⟩
    exact hp ⟨(i, δ * γ⁻¹), by rwa [mul_smul, inv_smul_smul]⟩

/-- At parameter zero the developing map is the identity. -/
theorem developing_zero (hχ : IsPartition g h c r χ) :
    developing g h τ χ ρ b k T 0 = id := by
  funext p
  have hcell : cellForm χ b 0 p = (∑ᶠ x, χ x p.toEuclidean) • p.toHermitian := by
    rw [finsum_smul' (finite_support hχ p)]
    refine finsum_congr fun x => ?_
    rw [show (b 0 x)⁻¹ • p = p by rw [inv_smul_eq_iff, hS.cell_zero]]
  have hend : ∀ i γ, endPoint g τ ρ k T 0 i γ p = p := fun i γ => by
    rw [endPoint, hS.modulus_zero, Pi.zero_apply,
      endModel_self_zero (hD.tau_im_ne_zero i), hS.conjugator_zero, smul_inv_smul,
      ← hS.holonomy_zero γ p, ← IsometryEquiv.mul_apply, inv_mul_cancel, IsometryEquiv.coe_one,
      id_eq]
  have hpos := posDef_developingForm (ρ := ρ) (b := b) (k := k) (T := T) (u := 0) hD hχ p
  unfold developing developingForm blendForm at *
  simp only [hcell, hend, smul_smul, ← add_smul] at *
  split_ifs at hpos ⊢ with hp <;>
  · refine ofHermitian_smul_toHermitian ?_ p
    by_contra hle
    have h1 := (re_pos_of_posDef hpos).1
    rw [Matrix.smul_apply, Complex.smul_re, p.toHermitian_apply_one_one.1, ← Complex.ofReal_inv,
      Complex.ofReal_re, smul_eq_mul] at h1
    nlinarith [inv_pos.2 p.height_pos]

/-- High in a cusp the developing map is the model. -/
theorem developing_eq (hu : u ∈ U) {i : ι} {p : UpperHalfSpace3} (hp : 2 * h i < p.height) :
    developing g h τ χ ρ b k T u (g i • p) = k u i • endModel (τ i) (T u i) (u i) p := by
  have hi := hD.height_pos i
  have htop : h i ≤ ((g i)⁻¹ • (1 : Γ) • g i • p).height := by
    rw [one_smul, inv_smul_smul]
    linarith
  rw [developing, developingForm_eq hD hS
    (fun i j γ δ p q h1 h2 h3 => hD.eq_of_height_le_height h1 (dist_le_zero.1 h3 ▸ h2)) hu htop
    (dist_self _).le, blendForm, endWeight, Real.smoothTransition.one_of_one_le]
  · rw [sub_self, zero_smul, zero_add, ofHermitian_smul_toHermitian one_pos, endPoint, map_one,
      inv_one, one_smul, inv_smul_smul, IsometryEquiv.coe_one, id_eq]
  · rw [one_smul, inv_smul_smul, le_sub_iff_add_le, le_div_iff₀ hi]
    linarith

/-- The developing map is differentiable in parameter and point together. -/
theorem contDiffOn_developing (hχ : IsPartition g h c r χ) :
    ContDiffOn ℝ 1 (fun z : (ι → ℂ) × Space =>
      (developing g h τ χ ρ b k T z.1 (euclideanChart.symm z.2)).toEuclidean)
      (U ×ˢ upperHalf) := by
  obtain ⟨ε, hε, hsep⟩ := hD.exists_separation
  refine contDiffOn_of_locally_contDiffOn fun z hz => ?_
  obtain ⟨v₀, hv₀⟩ : ∃ p : UpperHalfSpace3, p.toEuclidean = z.2 := by
    rw [← mem_range, range_toEuclidean]
    exact hz.2
  set O : Set Space := toEuclidean '' ball v₀ (ε / 2) with hO
  have hOo : IsOpen O := isOpenEmbedding_toEuclidean.isOpenMap _ isOpen_ball
  refine ⟨univ ×ˢ O, isOpen_univ.prod hOo, ⟨trivial, v₀, mem_ball_self (half_pos hε), hv₀⟩, ?_⟩
  set S := U ×ˢ upperHalf ∩ univ ×ˢ O
  have hp : ContDiffOn ℝ 1 (fun z : (ι → ℂ) × Space => (euclideanChart.symm z.2).toEuclidean) S :=
    contDiffOn_chart_symm.comp contDiffOn_snd fun z hz => hz.1.2
  have hfst : MapsTo Prod.fst S U := fun z hz => hz.1.1
  have hball : ∀ z ∈ S, euclideanChart.symm z.2 ∈ ball v₀ (ε / 2) := fun z hz => by
    obtain ⟨p, hp, hpz⟩ := hz.2.2
    rwa [← hpz, euclideanChart_symm_toEuclidean]
  -- finitely many members of the partition matter near the point
  obtain ⟨R, hR⟩ : ∃ R, R = toEuclidean '' closedBall v₀ (ε / 2) := ⟨_, rfl⟩
  have hRc : IsCompact R := hR ▸ (isCompact_closedBall v₀ _).image continuous_toEuclidean
  have hRu : R ⊆ upperHalf := by
    rw [hR]
    exact image_subset_iff.2 fun p _ => p.height_pos
  have hfin := hχ.finite_meeting R hRc hRu
  have hcell : ∀ i j, ContDiffOn ℝ 1
      (fun z => cellForm χ b z.1 (euclideanChart.symm z.2) i j) S := fun i j => by
    have hterm : ∀ x ∈ hfin.toFinset, ContDiffOn ℝ 1 (fun z : (ι → ℂ) × Space =>
        χ x (euclideanChart.symm z.2).toEuclidean •
          ((b z.1 x)⁻¹ • euclideanChart.symm z.2).toHermitian i j) S := fun x _ => by
      refine (((hχ.contDiff x).of_le (by norm_num)).comp_contDiffOn hp).smul
        (contDiffOn_iff_toHermitian.1 (contDiffOn_smul_of_entries (fun a c => ?_) hp) i j)
      have hb : ∀ a c, ContDiffOn ℝ 1 (fun z : (ι → ℂ) × Space => b z.1 x a c) S := fun a c =>
        (hS.contDiffOn_cell x a c).comp contDiffOn_fst hfst
      simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      fin_cases a <;> fin_cases c <;> simp
      exacts [hb 1 1, (hb 0 1).neg, (hb 1 0).neg, hb 0 0]
    refine (ContDiffOn.sum hterm).congr fun z hz => ?_
    rw [cellForm, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun x hx => ?_,
      Matrix.sum_apply]
    · rfl
    · rw [Finite.coe_toFinset]
      exact ⟨_, subset_tsupport _ (left_ne_zero_of_smul hx), hR ▸ mem_image_of_mem _
        (ball_subset_closedBall (hball z hz))⟩
  refine (contDiffOn_ofHermitian (M := fun z : (ι → ℂ) × Space =>
    developingForm g h τ χ ρ b k T z.1 (euclideanChart.symm z.2)) (fun i j => ?_)
    fun z _ => posDef_developingForm hD hχ _).congr fun _ _ => rfl
  by_cases hnear : ∃ x : ι × Γ, ∃ q ∈ ball v₀ (ε / 2), h x.1 ≤ ((g x.1)⁻¹ • x.2 • q).height
  · obtain ⟨⟨e, γ⟩, q, hq, hqh⟩ := hnear
    obtain ⟨K, hK, hKρ⟩ := hS.exists_matrix γ⁻¹
    have hframe : ContDiffOn ℝ 1 (fun z : (ι → ℂ) × Space =>
        ((g e)⁻¹ • γ • euclideanChart.symm z.2).toEuclidean) S :=
      contDiffOn_smul_of_entries (fun a c => contDiffOn_const) (contDiffOn_isometry γ.1 hp)
    have hend : ContDiffOn ℝ 1 (fun z : (ι → ℂ) × Space =>
        (endPoint g τ ρ k T z.1 e γ (euclideanChart.symm z.2)).toEuclidean) S := by
      have hinner : ContDiffOn ℝ 1 (fun z : (ι → ℂ) × Space => (k z.1 e •
          endModel (τ e) (T z.1 e) (z.1 e) ((g e)⁻¹ • γ • euclideanChart.symm z.2)).toEuclidean)
          S :=
        contDiffOn_smul_of_entries
          (fun a c => (hS.contDiffOn_conjugator e a c).comp contDiffOn_fst hfst)
          (contDiffOn_endModel _ ((hS.contDiffOn_modulus e).comp contDiffOn_fst hfst)
            (((contDiff_apply ℝ ℂ e).comp_contDiffOn contDiffOn_fst)) hframe)
      refine (contDiffOn_smul_of_entries (fun a c => (hK a c).comp contDiffOn_fst hfst)
        (contDiffOn_isometry (γ⁻¹).1 hinner)).congr fun z hz => ?_
      rw [endPoint, ← map_inv, hKρ _ (hfst hz)]
      rfl
    have hw : ContDiffOn ℝ 1 (fun z : (ι → ℂ) × Space =>
        endWeight g h e γ (euclideanChart.symm z.2)) S :=
      ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).comp_contDiffOn
        (((contDiffOn_iff_base_height.1 hframe).2.div_const _).sub contDiffOn_const))
    refine ((((contDiffOn_const (c := (1 : ℝ))).sub hw).smul (hcell i j)).add
      (hw.smul (contDiffOn_iff_toHermitian.1 hend i j))).congr fun z hz => ?_
    rw [developingForm_eq hD hS hsep (hfst hz) hqh]
    · rfl
    · have h1 := hball z hz
      rw [mem_ball] at h1 hq
      linarith [dist_triangle (euclideanChart.symm z.2) v₀ q, dist_comm v₀ q]
  · refine (hcell i j).congr fun z hz => ?_
    rw [developingForm, dif_neg]
    rintro ⟨x, hx⟩
    exact hnear ⟨x, _, hball z hz, hx.le⟩

end Translates

end Canon.DeformedEnd

end
