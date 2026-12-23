import Canon.Other.Proofs.Lemmas.Manifold.CompactCutoff
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.CuspWeights
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.SmoothPoint
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A smooth equivariant map

Averaging points by their forms with smooth weights gives, for an isomorphism of two groups that
carries the cusps of one cusp cover onto those of another, a smooth map of hyperbolic space that
turns one group into the other and is linear in the coordinates deep in the cusps.

## Main results

* `Canon.CuspCover.exists_equivariantMap`
-/

noncomputable section

open Matrix Set Topology Filter
open scoped MatrixGroups ContDiff Manifold

namespace Canon

open UpperHalfSpace3

variable {Γ Γ' : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {ι : Type*}

namespace CuspCover

variable (C : CuspCover Γ ι) (C' : CuspCover Γ' ι)

/-- The linear map that turns the translations of a cusp into those of its partner. -/
def linearPart (i : ι) : ℂ ≃ₗ[ℝ] ℂ := (C.basis i).equiv (C'.basis i) (Equiv.refl _)

/-- The linear map undoes the opposite one. -/
theorem linearPart_symm (i : ι) : (C.linearPart C' i).symm = C'.linearPart C i := by
  simp [linearPart, Module.Basis.equiv_symm]

/-- The linear map on lattice vectors. -/
theorem linearPart_lattice (i : ι) (m n : ℤ) :
    C.linearPart C' i (m * C.first i + n * C.second i) = m * C'.first i + n * C'.second i := by
  have h : ∀ (D : CuspCover Γ ι), (m : ℂ) * D.first i + n * D.second i =
      (m : ℝ) • D.basis i 0 + (n : ℝ) • D.basis i 1 := fun D => by
    simp [coe_basis, Complex.real_smul]
  rw [h C, map_add, map_smul, map_smul, linearPart, Module.Basis.equiv_apply,
    Module.Basis.equiv_apply]
  simp [coe_basis, Complex.real_smul]

/-- The map of one cusp onto its partner, linear in the coordinates. -/
def cuspModel (i : ι) (p : UpperHalfSpace3) : UpperHalfSpace3 :=
  C'.frame i • ⟨C.linearPart C' i ((C.frame i)⁻¹ • p).base, ((C.frame i)⁻¹ • p).height,
    ((C.frame i)⁻¹ • p).height_pos⟩

/-- The height of the image in the partner cusp is the height. -/
theorem height_cuspModel (i : ι) (p : UpperHalfSpace3) :
    ((C'.frame i)⁻¹ • C.cuspModel C' i p).height = ((C.frame i)⁻¹ • p).height := by
  rw [cuspModel, inv_smul_smul]

/-- The opposite map undoes the map of a cusp. -/
theorem cuspModel_cuspModel (i : ι) (p : UpperHalfSpace3) :
    C'.cuspModel C i (C.cuspModel C' i p) = p := by
  rw [cuspModel, eq_comm, ← inv_smul_eq_iff]
  ext1
  · simp only [cuspModel, inv_smul_smul, ← C.linearPart_symm C' i, LinearEquiv.symm_apply_apply]
  · simp [cuspModel]

/-- The map of a cusp turns its translations into those of the partner. -/
theorem cuspModel_translation (i : ι) (m n : ℤ) (p : UpperHalfSpace3) :
    C.cuspModel C' i (C.translation i m n • p) = C'.translation i m n • C.cuspModel C' i p := by
  have e : (C.frame i)⁻¹ • C.translation i m n • p =
      translationMatrix (m * C.first i + n * C.second i) • (C.frame i)⁻¹ • p :=
    inv_smul_frameTranslation _ _ p
  change _ = frameTranslation (C'.frame i) _ (C.cuspModel C' i p)
  rw [← inv_inv (C'.frame i), frameTranslation, toIsometryEquiv_apply, mul_smul, mul_smul, inv_inv,
    cuspModel, cuspModel, inv_smul_smul]
  congr 1
  ext1
  · simp only [e, translationMatrix_smul_base]
    rw [map_add, linearPart_lattice]
  · simp [e]

/-- The coordinates of the image of a cusp map are smooth. -/
theorem contDiffOn_cuspModel (i : ι) :
    ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => lorentzPoint (C.cuspModel C' i (rayPoint x))) timelike :=
        by
  refine contDiffOn_smul_comp (f := fun p => ⟨C.linearPart C' i ((C.frame i)⁻¹ • p).base,
    ((C.frame i)⁻¹ • p).height, ((C.frame i)⁻¹ • p).height_pos⟩) ?_ (C'.frame i)
  have hb : ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => ((C.frame i)⁻¹ • rayPoint x).base) timelike :=
    contDiffOn_comp_smul (φ := UpperHalfSpace3.base) contDiffOn_base _
  have hh : ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => ((C.frame i)⁻¹ • rayPoint x).height) timelike :=
    contDiffOn_comp_smul (φ := UpperHalfSpace3.height) contDiffOn_height _
  have hL : ContDiff ℝ ∞ (⇑(C.linearPart C' i).toLinearMap.toContinuousLinearMap) :=
    (C.linearPart C' i).toLinearMap.toContinuousLinearMap.contDiff
  refine contDiffOn_lorentzPoint_of_coordinates
    (f := fun p => ⟨C.linearPart C' i ((C.frame i)⁻¹ • p).base, ((C.frame i)⁻¹ • p).height,
      ((C.frame i)⁻¹ • p).height_pos⟩) ?_ hh
  have h2 := hL.comp_contDiffOn hb
  simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap',
    LinearEquiv.coe_coe] using h2

/-- The weight of a cusp is smooth. -/
theorem contDiffOn_cuspWeight (i : ι) (h₁ h₂ : ℝ) :
    ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => C.cuspWeight i h₁ h₂ (rayPoint x)) timelike := by
  have hb : ∀ k, ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) =>
      (C.basis i).repr ((C.frame i)⁻¹ • rayPoint x).base k) timelike := fun
          k =>
    ((C.basis i).coord k).toContinuousLinearMap.contDiff.comp_contDiffOn
      (contDiffOn_comp_smul (φ := UpperHalfSpace3.base) contDiffOn_base _)
  have hbump : ContDiff ℝ ∞ unitBump :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
      Real.smoothTransition.contDiff
  refine ((Real.smoothTransition.contDiff (n := ⊤)).comp_contDiffOn
    ((contDiffOn_comp_smul (φ := UpperHalfSpace3.height) contDiffOn_height _).sub
      (contDiffOn_const (c := h₁)) |>.div_const (h₂ - h₁))).mul
    ((hbump.comp_contDiffOn (hb 0)).mul (hbump.comp_contDiffOn (hb 1)))

variable [Finite ι]

/-- There is a smooth map turning one group into the other that is the model of the cusps above
some height. -/
theorem exists_equivariantMap {X : Type*} [TopologicalSpace X] (hΓ : IsUniformizingGroup Γ X)
    (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1)
    (hlift' : ∀ γ : Γ', ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) (θ : Γ ≃* Γ')
    (hθ : ∀ i m n, θ (C.translation i m n) = C'.translation i m n) :
    ∃ (f : UpperHalfSpace3 → UpperHalfSpace3) (T : ℝ),
      ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => lorentzPoint (f (rayPoint x))) timelike ∧
      (∀ (γ : Γ) p, f (γ • p) = θ γ • f p) ∧ (∀ i, C.height i ≤ T) ∧
      ∀ i p, T < ((C.frame i)⁻¹ • p).height → f p = C.cuspModel C' i p := by
  classical
  have := hΓ.properlyDiscontinuous
  have := Fintype.ofFinite ι
  set h₁ : ι → ℝ := fun i => C.height i + 1
  have h1pos : ∀ i, 0 < h₁ i := fun i => add_pos (C.height_pos i) one_pos
  -- a smooth weight that is positive where no cusp is high
  set Kc : Set UpperHalfSpace3 := C.core ∪ ⋃ i, (fun p => C.frame i • p) ''
    ((fun x : (ℝ × ℝ) × Icc (C.height i) (h₁ i) =>
      (⟨x.1.1 * C.first i + x.1.2 * C.second i, x.2, (C.height_pos i).trans_le x.2.2.1⟩ :
        UpperHalfSpace3)) '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ univ))
  have hKc : IsCompact Kc := C.isCompact_core.union (isCompact_iUnion fun i =>
    (((isCompact_Icc.prod isCompact_Icc).prod isCompact_univ).image
      (continuous_mk (by fun_prop) (by fun_prop) _)).image (continuous_const_smul _))
  set V : Set (EuclideanSpace ℝ (Fin 3)) := {v | 0 < v 2}
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between (hKc.image continuous_toEuclidean)
    (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous : IsOpen V)
    (by rintro _ ⟨p, -, rfl⟩; exact p.height_pos)
  obtain ⟨ψ, N', hψ, -, hKN', hψ1, hψL, hψr⟩ := exists_cutoff_of_isCompact
    (E := EuclideanSpace ℝ (Fin 3)) (hKc.image continuous_toEuclidean) isOpen_interior hKL
  set Ks : Set UpperHalfSpace3 := UpperHalfSpace3.toEuclidean ⁻¹' L
  have hKs : IsCompact Ks := isInducing_toEuclidean.isCompact_preimage' hL
    (by rw [range_toEuclidean]; exact hLV)
  obtain ⟨T₀, hT₀⟩ := C.exists_forall_height_le hKs
  set T : ℝ := max T₀ (∑ i, (h₁ i + 1))
  have hT : ∀ i, h₁ i + 1 ≤ T := fun i =>
    (Finset.single_le_sum (f := fun i => h₁ i + 1) (fun j _ => by linarith [h1pos j])
      (Finset.mem_univ i)).trans (le_max_right _ _)
  -- weights and values
  set w : Option ι → UpperHalfSpace3 → ℝ := fun k =>
    k.elim (fun p => ψ p.toEuclidean) fun i => C.cuspWeight i (h₁ i) T
  set M : Option ι → UpperHalfSpace3 → UpperHalfSpace3 := fun k =>
    k.elim (fun _ => default) fun i => C.cuspModel C' i
  have hw0 : ∀ k p, 0 ≤ w k p := by
    rintro (_ | i) p
    exacts [(hψr _).1, C.cuspWeight_nonneg _ _ _ _]
  have hwd : ∀ k, ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => w k (rayPoint x)) timelike := by
    rintro (_ | i)
    · have hψd : ContDiff ℝ ∞ ψ := contMDiff_iff_contDiff.1 hψ
      have he : ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => UpperHalfSpace3.toEuclidean (rayPoint x))
          timelike := by
        refine (contDiffOn_euclidean (𝕜 := ℝ)).2 fun l => ?_
        fin_cases l
        · exact Complex.reCLM.contDiff.comp_contDiffOn contDiffOn_base
        · exact Complex.imCLM.contDiff.comp_contDiffOn contDiffOn_base
        · exact contDiffOn_height
      exact hψd.comp_contDiffOn he
    · exact C.contDiffOn_cuspWeight i _ _
  have hMd : ∀ k, ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => lorentzPoint (M k (rayPoint x)))
      timelike := by
    rintro (_ | i)
    · exact (contDiffOn_const (c := lorentzPoint (default : UpperHalfSpace3)) :
        ContDiffOn ℝ ∞ (fun _ : (Fin 4 → ℝ) => lorentzPoint (default : UpperHalfSpace3)) timelike)
    · exact C.contDiffOn_cuspModel C' i
  have hfin : ∀ (k : Option ι) (K : Set UpperHalfSpace3), IsCompact K →
      {γ : Γ | ∃ p ∈ K, w k (γ • p) ≠ 0}.Finite := by
    rintro (_ | i) K hK
    · refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hK hKs).subset ?_
      rintro γ ⟨p, hp, hne⟩
      exact ⟨γ • p, ⟨p, hp, rfl⟩, mem_preimage.2 (interior_subset (hψL (subset_tsupport _ hne)))⟩
    · refine (C.finite_box_meets i (h1pos i) hK).subset ?_
      rintro γ ⟨p, hp, hne⟩
      obtain ⟨ha, hb⟩ := C.of_cuspWeight_ne_zero (by linarith [hT i]) hne
      exact ⟨p, hp, ha.le, hb⟩
  set term : Option ι → Γ → UpperHalfSpace3 → Fin 4 → ℝ := fun k γ p =>
    w k (γ • p) • lorentzPoint ((θ γ)⁻¹ • M k (γ • p))
  set S : UpperHalfSpace3 → Fin 4 → ℝ := fun p => ∑ k, ∑ᶠ γ, term k γ p
  have hsum : ∀ K : Set UpperHalfSpace3, IsCompact K → ∀ k, ∃ s : Finset Γ, ∀ p ∈ K,
      ∑ᶠ γ, term k γ p = ∑ γ ∈ s, term k γ p := fun K hK k =>
    ⟨(hfin k K hK).toFinset, fun p hp => finsum_eq_sum_of_support_subset _ fun γ hγ => by
      simpa using ⟨p, hp, fun h0 => hγ (by simp [term, h0])⟩⟩
  have hpos : ∀ p : UpperHalfSpace3, ∃ (k : Option ι) (γ : Γ), 0 < w k (γ • p) := by
    intro p
    have hone : ∀ q ∈ Kc, 0 < w none q := fun q hq => by
      show 0 < ψ q.toEuclidean
      rw [hψ1 _ (hKN' ⟨q, hq, rfl⟩)]
      exact one_pos
    obtain ⟨γ, hγ | ⟨i, hi⟩⟩ := C.exists_smul_mem p
    · exact ⟨none, γ, hone _ (Or.inl hγ)⟩
    rcases lt_or_ge (h₁ i) ((C.frame i)⁻¹ • γ • p).height with h | h
    · obtain ⟨δ, hδ⟩ := C.exists_translation_cuspWeight_pos i (h₂ := T) (by linarith [hT i]) h
      exact ⟨some i, δ * γ, by rw [mul_smul]; exact hδ⟩
    · set z := ((C.frame i)⁻¹ • γ • p).base
      refine ⟨none, C.translation i (-⌊(C.basis i).repr z 0⌋) (-⌊(C.basis i).repr z 1⌋) * γ,
        hone _ (Or.inr (mem_iUnion.2 ⟨i, _, ⟨((Int.fract ((C.basis i).repr z 0),
          Int.fract ((C.basis i).repr z 1)), ⟨_, hi.le, h⟩), ⟨⟨⟨Int.fract_nonneg _,
            (Int.fract_lt_one _).le⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, trivial⟩,
              rfl⟩, ?_⟩))⟩
      rw [mul_smul]
      change _ = frameTranslation (C.frame i) _ (γ • p)
      rw [frameTranslation, toIsometryEquiv_apply, mul_smul, mul_smul]
      refine congrArg (C.frame i • ·) (UpperHalfSpace3.ext ?_ ?_)
      · have hz := (C.basis i).sum_repr z
        simp only [Fin.sum_univ_two, coe_basis, Complex.real_smul, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hz
        simp only [translationMatrix_smul_base, Int.fract, z]
        push_cast
        linear_combination hz
      · simp
  have hSmem : ∀ p, S p ∈ timelike := by
    intro p
    set s : Option ι → Finset Γ := fun k => (hfin k {p} isCompact_singleton).toFinset
    have hmem : ∀ k γ, w k (γ • p) ≠ 0 → γ ∈ s k := fun k γ hγ =>
      (Set.Finite.mem_toFinset _).2 ⟨p, rfl, hγ⟩
    have hS : S p = ∑ x ∈ (Finset.univ.sigma s).filter (fun x => w x.1 (x.2 • p) ≠ 0),
        term x.1 x.2 p := by
      rw [Finset.sum_filter_of_ne (p := fun x : (_ : Option ι) × Γ => w x.1 (x.2 • p) ≠ 0)
        (fun x _ hx h0 => hx (by simp [term, h0])), Finset.sum_sigma]
      exact Finset.sum_congr rfl fun k _ => finsum_eq_sum_of_support_subset _ fun γ hγ =>
        Finset.mem_coe.2 (hmem k γ fun h0 => hγ (by simp [term, h0]))
    rw [hS]
    refine Finset.sum_induction_nonempty _ (· ∈ timelike)
      (fun a b ha hb => isOpenCone_timelike.add_mem a ha b hb) ?_ fun x hx => ?_
    · obtain ⟨k, γ, hγ⟩ := hpos p
      exact ⟨⟨k, γ⟩, Finset.mem_filter.2
        ⟨Finset.mem_sigma.2 ⟨Finset.mem_univ _, hmem k γ hγ.ne'⟩, hγ.ne'⟩⟩
    · exact smul_mem_timelike (lorentzPoint_timelike _)
        ((hw0 _ _).lt_of_ne' (Finset.mem_filter.1 hx).2)
  refine ⟨fun p => rayPoint (S p), T, ?_, fun δ p => ?_, fun i => by linarith [hT i],
    fun i p hp => ?_⟩
  · -- near a point the sums are finite
    have hSd : ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => S (rayPoint x)) timelike := by
      intro x hx
      choose s hs using hsum (Metric.closedBall (rayPoint x) 1) (isCompact_closedBall _ _)
      have hev : ∀ᶠ y in 𝓝[timelike] x, S (rayPoint y) = ∑ k, ∑ γ ∈ s k, term k γ (rayPoint y) := by
        filter_upwards [(continuousOn_rayPoint x hx).preimage_mem_nhdsWithin
          (Metric.closedBall_mem_nhds (rayPoint x) one_pos)] with y hy
        exact Finset.sum_congr rfl fun k _ => hs k _ hy
      refine ContDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hev hx
      refine ContDiffWithinAt.sum fun k _ => ContDiffWithinAt.sum fun γ _ => ?_
      obtain ⟨a, ha⟩ := hlift γ
      obtain ⟨a', ha'⟩ := hlift' (θ γ)⁻¹
      have e : ∀ q, γ • q = a • q := fun q => by rw [← toIsometryEquiv_apply, ha]; rfl
      have e' : ∀ q, (θ γ)⁻¹ • q = a' • q := fun q => by rw [← toIsometryEquiv_apply, ha']; rfl
      simp only [term, e, e']
      exact ((contDiffOn_comp_smul (hwd k) a).smul (contDiffOn_smul_comp
        (f := fun q => M k (a • q)) (contDiffOn_comp_smul (φ := fun q => lorentzPoint (M k q))
          (hMd k) a) a')) x hx
    have he : ∀ x : (Fin 4 → ℝ), lorentzPoint (rayPoint (S (rayPoint x))) =
        (√(formInner (S (rayPoint x)) (S (rayPoint x))))⁻¹ • S (rayPoint x) := fun x => by
      have hm := hSmem (rayPoint x)
      conv_rhs => arg 2; rw [eq_smul_lorentzPoint hm]
      rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 (formInner_self_pos hm)).ne', one_smul]
    simp only [he]
    exact ((contDiffOn_sqrt_formInner.comp hSd fun x _ => hSmem _).inv fun x _ =>
      (Real.sqrt_pos.2 (formInner_self_pos (hSmem _))).ne').smul hSd
  · obtain ⟨a', ha'⟩ := hlift' (θ δ)
    have e' : ∀ q, θ δ • q = a' • q := fun q => by rw [← toIsometryEquiv_apply, ha']; rfl
    have hS : S (δ • p) = congrMatrix a' *ᵥ S p := by
      simp only [S, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsupp : (Function.support fun γ => term k γ p).Finite :=
        (hfin k {p} isCompact_singleton).subset fun γ hγ => ⟨p, rfl, fun h0 => hγ (by
          simp [term, h0])⟩
      have := (Matrix.mulVecLin
          (congrMatrix (a' : Matrix (Fin 2) (Fin 2) ℂ))).toAddMonoidHom.map_finsum
        hsupp
      change _ = (Matrix.mulVecLin (congrMatrix (a' : Matrix (Fin 2) (Fin 2) ℂ))).toAddMonoidHom _
      rw [this, ← finsum_comp_equiv (Equiv.mulRight δ⁻¹) (f := fun γ => term k γ (δ • p))]
      · refine finsum_congr fun γ => ?_
        simp only [Equiv.coe_mulRight, term, mul_smul, inv_smul_smul, map_mul, map_inv,
            _root_.mul_inv_rev,
          inv_inv, e', lorentzPoint_smul]
        simp
    show rayPoint (S (δ • p)) = θ δ • rayPoint (S p)
    rw [hS, congrMatrix_mulVec_timelike _ (hSmem p),
      rayPoint_smul_lorentzPoint (Real.sqrt_pos.2 (formInner_self_pos (hSmem p))), e']
  · show rayPoint (S p) = _
    have hval : ∀ k γ, w k (γ • p) ≠ 0 → (θ γ)⁻¹ • M k (γ • p) = C.cuspModel C' i p := by
      rintro (_ | k) γ hne
      · have hmem : γ • p ∈ Ks := mem_preimage.2 (interior_subset (hψL (subset_tsupport _ hne)))
        have h := hT₀ i γ⁻¹ _ hmem
        rw [inv_smul_smul] at h
        linarith [le_max_left T₀ (∑ i, (h₁ i + 1))]
      · obtain ⟨ha, -⟩ := C.of_cuspWeight_ne_zero (by linarith [hT k]) hne
        obtain ⟨rfl, m, n, hmn⟩ := C.eq_of_mem i k γ p (by linarith [hT i])
          (lt_trans (lt_add_one _) ha)
        obtain rfl : γ = C.translation i m n := Subtype.ext hmn
        show (θ _)⁻¹ • C.cuspModel C' i _ = _
        rw [cuspModel_translation, hθ, inv_smul_smul]
    have hS : S p = (∑ k, ∑ᶠ γ : Γ, w k (γ • p)) • lorentzPoint (C.cuspModel C' i p) := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [finsum_smul' ((hfin k {p} isCompact_singleton).subset fun γ hγ => ⟨p, rfl, hγ⟩)]
      refine finsum_congr fun γ => ?_
      by_cases h0 : w k (γ • p) = 0
      · simp [term, h0]
      · simp [term, hval k γ h0]
    have hc : 0 < ∑ k, ∑ᶠ γ : Γ, w k (γ • p) := by
      obtain ⟨k, γ, hγ⟩ := hpos p
      refine (hγ.trans_le (single_le_finsum γ ((hfin k {p} isCompact_singleton).subset
        fun δ hδ => ⟨p, rfl, hδ⟩) fun δ => hw0 _ _)).trans_le
        (Finset.single_le_sum (f := fun k => ∑ᶠ γ : Γ, w k (γ • p))
          (fun k _ => finsum_nonneg fun δ => hw0 _ _) (Finset.mem_univ k))
    rw [hS, rayPoint_smul_lorentzPoint hc]

end CuspCover

end Canon

end
