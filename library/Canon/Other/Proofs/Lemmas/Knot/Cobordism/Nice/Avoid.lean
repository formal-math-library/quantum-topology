import Canon.Other.Proofs.Lemmas.Analysis.JetAvoidance
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Chart
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Degenerations of surfaces and their avoidance

A degeneration is a system of linear equations on the jets of bent parametrisations at a few
distinct points of a surface. If it asks more equations than the points, the further unknowns and
the parameters of a family of surfaces have freedom, then few polynomial displacements leave it in
the family.

## Main definitions

* `SurfaceDegeneration`: the equations, with their further unknowns;
* `SurfaceDegeneration.OccursIn`: a solution on parametrised surfaces.

## Main results

* `SurfaceDegeneration.dimH_setOf_occursIn_lt`: the avoidance.
-/

noncomputable section

open Set Filter Topology Module Function
open scoped ContDiff

namespace Canon

/-- The plane bent along a curve through `u`: `(τ, σ)` goes to `u + σ v + τ w + σ²/2 a + σ³/6 b`,
where `d` lists `v`, `w`, `a` and `b`. -/
def bendPlane (u : ℝ × ℝ) (d : Fin 4 → ℝ × ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  u + y.2 • d 0 + y.1 • d 1 + ((1 / 2 : ℝ) * y.2 ^ 2) • d 2 + ((1 / 6 : ℝ) * y.2 ^ 3) • d 3

/-- The bent plane passes through its point. -/
@[simp] lemma bendPlane_zero (u : ℝ × ℝ) (d : Fin 4 → ℝ × ℝ) : bendPlane u d 0 = u := by
  simp [bendPlane]

/-- Bending depends smoothly on its data. -/
lemma contDiff_bendPlane : ContDiff ℝ ∞ fun q : ((ℝ × ℝ) × (Fin 4 → ℝ × ℝ)) × (ℝ × ℝ) =>
    bendPlane q.1.1 q.1.2 q.2 := by
  unfold bendPlane
  fun_prop

/-- A bent plane is smooth. -/
lemma contDiff_bendPlane_apply (u : ℝ × ℝ) (d : Fin 4 → ℝ × ℝ) :
    ContDiff ℝ ∞ (bendPlane u d) := by
  unfold bendPlane
  fun_prop

/-- The middle line of a bent plane is smooth. -/
lemma contDiff_bendPlane_line (u : ℝ × ℝ) (d : Fin 4 → ℝ × ℝ) :
    ContDiff ℝ ∞ fun s : ℝ => bendPlane u d (0, s) :=
  (contDiff_bendPlane_apply u d).comp (contDiff_const.prodMk contDiff_id)

/-- The derivative of bending at the base point. -/
lemma hasFDerivAt_bendPlane (u : ℝ × ℝ) (d : Fin 4 → ℝ × ℝ) :
    HasFDerivAt (bendPlane u d) ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (d 0) +
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (d 1)) 0 := by
  have h₀ := ((hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).smul_const (d 0)).const_add u
  have h₁ := h₀.add ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).smul_const (d 1))
  have h₂ := h₁.add
    ((((hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).pow 2).const_mul (1 / 2 : ℝ)).smul_const (d 2))
  have h₃ := h₂.add
    ((((hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).pow 3).const_mul (1 / 6 : ℝ)).smul_const (d 3))
  refine h₃.congr_fderiv ?_
  ext <;> simp

/-- The area spanned by the two velocities of a bent plane. -/
def bendArea (d : Fin 4 → ℝ × ℝ) : ℝ := (d 1).1 * (d 0).2 - (d 1).2 * (d 0).1

/-- A bent plane with independent velocities is immersed at its point. -/
lemma injective_fderiv_bendPlane {u : ℝ × ℝ} {d : Fin 4 → ℝ × ℝ} (h : bendArea d ≠ 0) :
    Injective (fderiv ℝ (bendPlane u d) 0) := by
  rw [(hasFDerivAt_bendPlane u d).fderiv, injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ hz
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hz
  simp at h₁ h₂
  have ha : a * bendArea d = 0 := by rw [bendArea]; linear_combination (d 0).2 * h₁ - (d 0).1 * h₂
  have hb : b * bendArea d = 0 := by rw [bendArea]; linear_combination (d 1).1 * h₂ - (d 1).2 * h₁
  exact Prod.ext ((mul_eq_zero.1 ha).resolve_right h) ((mul_eq_zero.1 hb).resolve_right h)

/-- Equations on the jets at `k` points of a surface. -/
structure SurfaceDegeneration (k : ℕ) where
  /-- The number of unknowns besides the points. -/
  numUnknowns : ℕ
  /-- The number of equations. -/
  numEquations : ℕ
  /-- How the parametrisations are bent. -/
  shape : (Fin numUnknowns → ℝ) → Fin k → Fin 4 → ℝ × ℝ
  /-- The equations. -/
  eqs : (Fin numUnknowns → ℝ) → Fin numEquations → (Fin k → Fin 7 → SpaceTime) →L[ℝ] ℝ
  contDiff_shape : ContDiff ℝ ∞ shape
  contDiff_eqs : ∀ r J, ContDiff ℝ 1 fun z => eqs z r J
  bendArea_ne : ∀ z l, bendArea (shape z l) ≠ 0
  surjective : ∀ z (y : Fin numEquations → ℝ), ∃ J, ∀ r, eqs z r J = y r

namespace SurfaceDegeneration

variable {k : ℕ} (E : SurfaceDegeneration k)

/-- The equations have a solution on the parametrised surfaces `θ`, at distinct points with inner
times. -/
def OccursIn {ι : Type*} {A : Set SpaceTime} (θ : ι → SurfaceChart A) : Prop :=
  ∃ (i : Fin k → ι) (u : Fin k → ℝ × ℝ) (z : Fin E.numUnknowns → ℝ),
    (∀ l, u l ∈ (θ (i l)).dom) ∧ Injective (fun l => (θ (i l)).toFun (u l)) ∧
      ∀ r, E.eqs z r
        (fun l => surfaceJet fun y => (θ (i l)).toFun (bendPlane (u l) (E.shape z l) y)) = 0

open SurfaceJet in
/-- If a degeneration asks more equations than its points, its unknowns and the parameters of a
family of surfaces have freedom, then for few coefficients it occurs on a member of the displaced
family. -/
theorem dimH_setOf_occursIn_lt {n : ℕ} (hk : k ≤ n) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {D : Set P} (hD : IsOpen D) {ι : Type*} [Fintype ι]
    {A : Set SpaceTime} (θ : ι → SurfaceChart A) {Φ : P × SpaceTime → SpaceTime}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦinj : ∀ s ∈ D, Injective fun p => Φ (s, p))
    (hΦimm : ∀ s ∈ D, ∀ p, Injective (fderiv ℝ (fun p => Φ (s, p)) p))
    {w : P × SpaceTime → ℝ} (hw : ContDiff ℝ ∞ w)
    (hw0 : ∀ s ∈ D, ∀ p ∈ A, p.2 ∈ Ioo (0 : ℝ) 1 → w (s, Φ (s, p)) ≠ 0)
    (hdim : finrank ℝ P + 2 * k + E.numUnknowns < E.numEquations) :
    dimH {a : JetCoefficients SpaceTime n | ∃ s ∈ D, ∃ (i : Fin k → ι) (u : Fin k → ℝ × ℝ)
        (z : Fin E.numUnknowns → ℝ), (∀ l, u l ∈ (θ (i l)).dom) ∧
        Injective (fun l => (θ (i l)).toFun (u l)) ∧
        ∀ r, E.eqs z r (fun l => surfaceJet fun y =>
          Φ (s, (θ (i l)).toFun (bendPlane (u l) (E.shape z l) y)) +
            w (s, Φ (s, (θ (i l)).toFun (bendPlane (u l) (E.shape z l) y))) •
              polyField a (Φ (s, (θ (i l)).toFun (bendPlane (u l) (E.shape z l) y)))) = 0} <
      finrank ℝ (JetCoefficients SpaceTime n) := by
  let X := P × (Fin k → ℝ × ℝ) × (Fin E.numUnknowns → ℝ)
  let G : Fin k → X × ℝ × ℝ → ℝ × ℝ := fun l q => bendPlane (q.1.2.1 l) (E.shape q.1.2.2 l) q.2
  have hG : ∀ l, ContDiff ℝ ∞ (G l) := fun l => by
    have h1 : ContDiff ℝ ∞ fun q : X × ℝ × ℝ => E.shape q.1.2.2 l :=
      ((contDiff_apply ℝ (Fin 4 → ℝ × ℝ) l).comp E.contDiff_shape).comp
        ((contDiff_snd.comp contDiff_snd).comp contDiff_fst)
    have h2 : ContDiff ℝ ∞ fun q : X × ℝ × ℝ => q.1.2.1 l :=
      (contDiff_apply ℝ (ℝ × ℝ) l).comp ((contDiff_fst.comp contDiff_snd).comp contDiff_fst)
    exact contDiff_bendPlane.comp ((h2.prodMk h1).prodMk contDiff_snd)
  let U : (Fin k → ι) → Set X := fun i =>
    {x | x.1 ∈ D} ∩ ⋂ l, ⋂ l', {x | x.2.1 l ∈ (θ (i l)).dom ∧
      (x.2.1 l' ∈ (θ (i l')).dom ∧ (l ≠ l' → (θ (i l)).toFun (x.2.1 l) ≠
        (θ (i l')).toFun (x.2.1 l')))}
  have hU : ∀ i, IsOpen (U i) := fun i => by
    refine (hD.preimage continuous_fst).inter
      (isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun l' => ?_)
    have c : ∀ j : Fin k, Continuous fun x : X => x.2.1 j := fun j =>
      (continuous_apply j).comp (continuous_fst.comp continuous_snd)
    have o := ((θ (i l)).isOpen_dom.preimage (c l)).inter ((θ (i l')).isOpen_dom.preimage (c l'))
    by_cases hl : l = l'
    · subst hl
      convert (θ (i l)).isOpen_dom.preimage (c l) using 1
      ext x
      simp
    · have := (((θ (i l)).contDiffOn_toFun.continuousOn.comp (c l).continuousOn
        fun x hx => hx.1).sub
        ((θ (i l')).contDiffOn_toFun.continuousOn.comp (c l').continuousOn fun x hx => hx.2)
          ).isOpen_inter_preimage o isOpen_compl_singleton (t := ({0}ᶜ : Set SpaceTime))
      convert this using 1
      ext x
      simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, comp_apply, Pi.sub_apply,
        mem_compl_iff, mem_singleton_iff, sub_eq_zero]
      tauto
  have hU₁ : ∀ i x, x ∈ U i → ∀ l, x.2.1 l ∈ (θ (i l)).dom := fun i x hx l =>
    (mem_iInter.1 (mem_iInter.1 hx.2 l) l).1
  let O : (Fin k → ι) → Fin k → Set (X × ℝ × ℝ) := fun i l => G l ⁻¹' (θ (i l)).dom
  let f : (Fin k → ι) → Fin k → X × ℝ × ℝ → SpaceTime := fun i l q =>
    Φ (q.1.1, (θ (i l)).toFun (G l q))
  let w' : X × SpaceTime → ℝ := fun q => w (q.1.1, q.2)
  let L : X → (Fin k → Fin 7 → SpaceTime) →L[ℝ] Fin E.numEquations → ℝ := fun x =>
    ContinuousLinearMap.pi (E.eqs x.2.2)
  have hL : ContDiff ℝ 1 L := contDiff_clm_apply_iff.2 fun J => contDiff_pi.2 fun r =>
    (E.contDiff_eqs r J).comp (contDiff_snd.comp contDiff_snd)
  have hlt : ∀ i, dimH {a : JetCoefficients SpaceTime n | ∃ x ∈ U i,
      L x (fun l => surfaceJet fun y =>
        f i l (x, y) + w' (x, f i l (x, y)) • polyField a (f i l (x, y))) + 0 = 0} <
      finrank ℝ (JetCoefficients SpaceTime n) := fun i => by
    refine dimH_setOf_exists_surfaceJet_lt hk (hU i)
      (fun l => (θ (i l)).isOpen_dom.preimage (hG l).continuous)
      (fun x hx l => by simpa [G] using hU₁ i x hx l) (f := f i) (fun l => ?_)
      (fun x hx l => ?_) (fun x hx l l' h => ?_) (w := w') ?_ (fun x hx l => ?_)
      hL.contDiffOn (fun x _ y => ?_) contDiffOn_const ?_
    · exact hΦ.comp_contDiffOn ((contDiff_fst.comp contDiff_fst).contDiffOn.prodMk
        ((θ (i l)).contDiffOn_toFun.comp (hG l).contDiffOn fun q hq => hq))
    · have h₁ := (hasFDerivAt_bendPlane (x.2.1 l) (E.shape x.2.2 l)).differentiableAt
      have h₂ : DifferentiableAt ℝ (θ (i l)).toFun (bendPlane (x.2.1 l) (E.shape x.2.2 l) 0) := by
        rw [bendPlane_zero]
        exact ((θ (i l)).contDiffAt_toFun (hU₁ i x hx l)).differentiableAt (by simp)
      have h₃ : DifferentiableAt ℝ (fun p => Φ (x.1, p))
          ((θ (i l)).toFun (bendPlane (x.2.1 l) (E.shape x.2.2 l) 0)) :=
        (hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
      show Injective (fderiv ℝ ((fun p => Φ (x.1, p)) ∘
        ((θ (i l)).toFun ∘ bendPlane (x.2.1 l) (E.shape x.2.2 l))) 0)
      rw [fderiv_comp (0 : ℝ × ℝ) h₃ (h₂.comp 0 h₁), fderiv_comp (0 : ℝ × ℝ) h₂ h₁]
      simp only [ContinuousLinearMap.coe_comp]
      refine (hΦimm x.1 hx.1 _).comp (Injective.comp ?_
        (injective_fderiv_bendPlane (E.bendArea_ne _ _)))
      rw [bendPlane_zero]
      exact (θ (i l)).injective_fderiv (hU₁ i x hx l)
    · by_contra hne
      exact (mem_iInter.1 (mem_iInter.1 hx.2 l) l').2.2 hne
        (hΦinj x.1 hx.1 (by simpa [f, G] using h))
    · exact hw.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    · obtain ⟨-, hA, hint⟩ := (θ (i l)).mapsTo _ (hU₁ i x hx l)
      simpa [w', f, G] using hw0 x.1 hx.1 _ hA hint
    · obtain ⟨J, hJ⟩ := E.surjective x.2.2 y
      exact ⟨J, funext hJ⟩
    · simp only [X, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
  rcases isEmpty_or_nonempty (Fin k → ι) with hi | hi
  · refine lt_of_le_of_lt (dimH_mono (t := ∅) ?_) ?_
    · rintro a ⟨-, -, i, -⟩
      exact hi.elim i
    · rw [dimH_empty]
      exact lt_of_le_of_lt (by simp) (show (0 : ENNReal) < _ from Nat.cast_pos.2 (by
        have : Nontrivial (polyFunctions SpaceTime (jetDegree n)) :=
          nontrivial_of_ne ⟨fun _ => 1, polyFunctions.const_mem 1 _⟩ 0 fun h =>
            one_ne_zero (congrFun (congrArg Subtype.val h) (0 : SpaceTime))
        have : Nonempty (Fin (finrank ℝ (polyFunctions SpaceTime (jetDegree n)))) :=
          Fin.pos_iff_nonempty.1 finrank_pos
        exact finrank_pos))
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => dimH {a : JetCoefficients SpaceTime n |
    ∃ x ∈ U i, L x (fun l => surfaceJet fun y =>
      f i l (x, y) + w' (x, f i l (x, y)) • polyField a (f i l (x, y))) + 0 = 0}
  refine lt_of_le_of_lt ?_ (hlt i₀)
  refine le_trans (dimH_mono ?_) ((dimH_iUnion _).trans_le (iSup_le hi₀))
  rintro a ⟨s, hs, i, u, z, hu, hne, hz⟩
  exact mem_iUnion.2 ⟨i, (s, u, z), ⟨hs, mem_iInter.2 fun l => mem_iInter.2 fun l' =>
    ⟨hu l, hu l', fun hll h => hll (hne h)⟩⟩, by
      rw [add_zero]
      exact funext hz⟩

end SurfaceDegeneration

end Canon
