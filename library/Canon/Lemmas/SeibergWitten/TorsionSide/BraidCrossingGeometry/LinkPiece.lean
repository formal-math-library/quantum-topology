/-
The complement of a link with a tube as a manifold with torus ends.
-/
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Link complements as manifolds with torus ends

The punctured solid torus of a component is the torus times the line: the first circle is the
component, the second the meridian circle, and the line grows towards the component.  So the
complement of a link with a tube in a compact oriented three-manifold has a torus end for each
component.

## Main definitions

* `SeibergWitten.TorsionSide.punctMap`: the coordinates of a punctured solid torus.
* `SeibergWitten.TorsionSide.linkPiece`: the complement of a link as a manifold with torus ends.

## Main results

* `SeibergWitten.TorsionSide.punctMap_exp`: the coordinates.
* `SeibergWitten.TorsionSide.image_punctMap`: where the sets `{p | S p.2}` go.
-/

open scoped Manifold ContDiff Topology
open Set Knot

noncomputable section

namespace SeibergWitten.TorsionSide

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Link (𝓡 3) M n}

/-- The punctured solid torus of a component in the coordinates of the torus times the line. -/
def punctMap (T : Tube L) (i : Fin n) (p : Torus × ℝ) : M :=
  T i (Complex.arg (p.1.1 : ℂ), Real.exp (-p.2) • (p.1.2 : ℂ))

variable (T : Tube L)

/-- The coordinates of a punctured solid torus, through the angles. -/
theorem punctMap_exp (i : Fin n) (t θ s : ℝ) :
    punctMap T i ((Circle.exp t, Circle.exp θ), s) =
      T i (t, Complex.exp (-(s : ℂ) + Complex.I * θ)) := by
  refine T.apply_eq_iff.2 ⟨rfl, ?_, ?_⟩
  · simp only [Circle.coe_exp, Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_neg,
      ← Complex.exp_add, mul_comm Complex.I]
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    exact ⟨m, by linarith⟩

/-- The radius over a value of the coordinate of the line. -/
theorem norm_exp_smul (s : ℝ) (z : Circle) : ‖Real.exp (-s) • (z : ℂ)‖ = Real.exp (-s) := by
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, Real.abs_exp]

theorem punctMap_injective {i j : Fin n} {p q : Torus × ℝ}
    (h : punctMap T i p = punctMap T j q) : i = j ∧ p = q := by
  obtain ⟨⟨z, z'⟩, s⟩ := p
  obtain ⟨⟨w, w'⟩, u⟩ := q
  obtain ⟨hij, hd, m, hm⟩ := T.injective h
  have hs : s = u := by
    have h1 := congrArg norm hd
    simp only [norm_exp_smul, Real.exp_eq_exp, neg_inj] at h1
    exact h1
  subst hs
  refine ⟨hij, Prod.ext (Prod.ext ?_ ?_) rfl⟩
  · rw [← Circle.exp_arg z, ← Circle.exp_arg w]
    exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  · exact Subtype.ext ((smul_right_injective ℂ (Real.exp_ne_zero (-s))) hd)

/-- Where the sets cut out by the coordinate of the line go. -/
theorem image_punctMap (i : Fin n) (S : ℝ → Prop) :
    punctMap T i '' {p | S p.2} =
      T i '' {p | p.2 ≠ 0 ∧ S (-Real.log ‖p.2‖)} := by
  ext x
  constructor
  · rintro ⟨⟨⟨z, z'⟩, s⟩, hs, rfl⟩
    refine ⟨_, ⟨smul_ne_zero (Real.exp_ne_zero _) (Circle.coe_ne_zero z'), ?_⟩, rfl⟩
    rwa [norm_exp_smul, Real.log_exp, neg_neg]
  · rintro ⟨⟨t, w⟩, ⟨hw, hS⟩, rfl⟩
    refine ⟨((Circle.exp t, Circle.exp (Complex.arg w)), -Real.log ‖w‖), hS, ?_⟩
    rw [punctMap_exp]
    congr 2
    rw [Complex.ofReal_neg, neg_neg, mul_comm Complex.I, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (norm_pos_iff.2 hw)]
    exact Complex.norm_mul_exp_arg_mul_I w

variable [IsManifold (𝓡 3) ∞ M]

/-- The coordinates of a punctured solid torus are smooth, as are their inverses. -/
theorem isLocalDiffeomorph_punctMap (i : Fin n) :
    IsLocalDiffeomorph endModel (𝓡 3) ∞ (punctMap T i) := by
  rintro ⟨⟨z, z'⟩, s⟩
  obtain ⟨t, rfl⟩ := (⟨Complex.arg z, Circle.exp_arg z⟩ : ∃ t, Circle.exp t = z)
  obtain ⟨θ, rfl⟩ := (⟨Complex.arg z', Circle.exp_arg z'⟩ : ∃ θ, Circle.exp θ = z')
  refine Manifold.isLocalDiffeomorphAt_of_comp_right
    (I := (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
    (j := Prod.map (Prod.map Circle.exp Circle.exp) (id : ℝ → ℝ)) (w := ((t, θ), s))
    (((Manifold.isLocalDiffeomorph_circleExp.prodMap
      Manifold.isLocalDiffeomorph_circleExp).prodMap
        (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph) _) ?_
  simp only [← modelWithCornersSelf_prod]
  erw [chartedSpaceSelf_prod, chartedSpaceSelf_prod]
  let A : (ℝ × ℝ) × ℝ →L[ℝ] ℂ :=
    -(Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)) +
      Complex.I • Complex.ofRealCLM.comp
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))
  let g : (ℝ × ℝ) × ℝ → ℝ × ℂ := fun p => (p.1.1, Complex.exp (A p))
  have hfd : ∀ p, HasFDerivAt g
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
        (Complex.exp (A p) • A)) p := fun p =>
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt).prodMk A.hasFDerivAt.cexp
  have hg : ContDiff ℝ ∞ g :=
    ((contDiff_fst (𝕜 := ℝ)).comp contDiff_fst).prodMk A.contDiff.cexp
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℂ) g ((t, θ), s)) := by
    rw [mfderiv_eq_fderiv, (hfd _).fderiv]
    set D := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
      (Complex.exp (A ((t, θ), s)) • A) with hD
    have hinj : Function.Injective D := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨⟨a, b⟩, c⟩ h
      obtain ⟨ha, hb'⟩ := Prod.mk.injEq _ _ _ _ ▸ h
      have hb : -(c : ℂ) + Complex.I * b = 0 :=
        (smul_eq_zero.1 hb').resolve_left (Complex.exp_ne_zero _)
      exact Prod.ext (Prod.ext ha (by simpa using congrArg Complex.im hb))
        (by simpa using congrArg Complex.re hb)
    have hfin : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ (ℝ × ℂ) := by
      simp [Complex.finrank_real_complex]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D : (ℝ × ℝ) × ℝ →ₗ[ℝ] ℝ × ℂ)) hfin).1 hinj⟩
  have heq : punctMap T i ∘ Prod.map (Prod.map Circle.exp Circle.exp) (id : ℝ → ℝ) = T i ∘ g := by
    funext ⟨⟨a, b⟩, c⟩
    show punctMap T i ((Circle.exp a, Circle.exp b), c) = T i (g ((a, b), c))
    rw [punctMap_exp]
    rfl
  rw [heq]
  exact IsLocalDiffeomorphAt.comp (𝓡 3) M (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
    (by simp) BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun _ => hg.contMDiff.contMDiffAt) hbij)
    (T.isLocalDiffeomorphAt_self i _)

variable [T2Space M]

omit [IsManifold (𝓡 3) ∞ M] in
theorem punctMap_mem_complement (i : Fin n) (p : Torus × ℝ) :
    punctMap T i p ∈ L.complement := by
  rw [Link.mem_complement]
  intro j t h
  rw [← T.core j t] at h
  exact smul_ne_zero (Real.exp_ne_zero _) (Circle.coe_ne_zero p.1.2) (T.injective h).2.1.symm

/-- The coordinates of a punctured solid torus in the complement of the link. -/
theorem isLocalDiffeomorph_punctMap_mk (i : Fin n) :
    IsLocalDiffeomorph endModel (𝓡 3) ∞
      fun p => (⟨punctMap T i p, punctMap_mem_complement T i p⟩ : L.complement) := fun p =>
  Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
    (Manifold.isLocalDiffeomorph_subtype_val _ _) (isLocalDiffeomorph_punctMap T i p)

/-- The end of the complement at a component. -/
def punctEnd (i : Fin n) : C(Torus × ℝ, L.complement) :=
  ⟨fun p => ⟨punctMap T i p, punctMap_mem_complement T i p⟩,
    (isLocalDiffeomorph_punctMap_mk T i).contMDiff.continuous⟩

theorem coe_punctEnd (i : Fin n) (p : Torus × ℝ) : (punctEnd T i p : M) = punctMap T i p :=
  rfl

theorem isClosed_image_punctEnd (i : Fin n) : IsClosed (punctEnd T i '' {p | 0 ≤ p.2}) := by
  have hK : IsClosed (T i '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1)) := by
    have h : T i '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1) =
        T i '' (Icc 0 (0 + 2 * Real.pi) ×ˢ Metric.closedBall (0 : ℂ) 1) := by
      refine (Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl)))
      rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t 0
      refine ⟨(t + k • (2 * Real.pi), w), ⟨Ico_subset_Icc_self hk, hw⟩, ?_⟩
      rw [zsmul_eq_mul]
      exact T.apply_add_int_mul i t k w
    rw [h]
    exact ((isCompact_Icc.prod (isCompact_closedBall _ _)).image (T.continuous i)).isClosed
  convert hK.preimage (continuous_subtype_val (p := (· ∈ L.complement))) using 1
  ext x
  rw [mem_preimage]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩
    rw [mem_closedBall_zero_iff, norm_exp_smul]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 hp)
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, hx⟩
    rw [mem_closedBall_zero_iff] at hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact (Link.mem_complement L _).1 x.2 i t ((T.core i t).symm.trans hx)
    obtain ⟨p, hp, hp'⟩ : (x : M) ∈ punctMap T i '' {p | 0 ≤ p.2} := by
      rw [image_punctMap T i fun s => 0 ≤ s]
      refine ⟨(t, w), ⟨hw0, ?_⟩, hx⟩
      exact neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) hw)
    exact ⟨p, hp, Subtype.ext hp'⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem exterior_subset_compl_carrier : T.exterior ⊆ L.carrierᶜ := by
  intro x hx hxL
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hxL
  rw [← T.core, T.apply_mem_exterior_iff] at hx
  norm_num at hx

variable [CompactSpace M]

theorem isCompact_compl_punctEnd : IsCompact (⋃ i, punctEnd T i '' {p | 0 < p.2})ᶜ := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  convert T.isClosed_exterior.isCompact using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ hmem
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, hxe⟩ := mem_iUnion.1 hmem
    rw [mem_ball_zero_iff] at hw
    refine hy (mem_iUnion.2 ⟨i, ?_⟩)
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact (Link.mem_complement L _).1 y.2 i t ((T.core i t).symm.trans hxe)
    obtain ⟨p, hp, hp'⟩ : (y : M) ∈ punctMap T i '' {p | 0 < p.2} := by
      rw [image_punctMap T i fun s => 0 < s]
      refine ⟨(t, w), ⟨hw0, ?_⟩, hxe⟩
      exact neg_pos.2 (Real.log_neg (norm_pos_iff.2 hw0) hw)
    exact ⟨p, hp, Subtype.ext hp'⟩
  · intro hx
    refine ⟨⟨x, exterior_subset_compl_carrier T hx⟩, ?_, rfl⟩
    intro hmem
    obtain ⟨i, p, hp, hp'⟩ := mem_iUnion.1 hmem
    have hx' : x = punctMap T i p := (congrArg Subtype.val hp').symm
    rw [hx', punctMap, T.apply_mem_exterior_iff, norm_exp_smul] at hx
    exact absurd hx (not_le.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos hp)))

variable [SecondCountableTopology M]

/-- **The complement of a link with a tube**, as a manifold with torus ends. -/
def linkPiece (o : Manifold.Orientation (𝓡 3) M) : TorusManifold where
  carrier := L.complement
  secondCountable := inferInstanceAs (SecondCountableTopology ↥(L.complement : Set M))
  orientation := o.restrictOpens L.complement
  numEnds := n
  torusEnd := punctEnd T
  isOpenEmbedding_torusEnd i :=
    .of_continuous_injective_isOpenMap (punctEnd T i).continuous
      (fun _ _ h => (punctMap_injective T (congrArg Subtype.val h)).2)
      (isLocalDiffeomorph_punctMap_mk T i).isOpenMap
  isLocalDiffeomorph_torusEnd := isLocalDiffeomorph_punctMap_mk T
  disjoint_torusEnd _ _ hij := Set.disjoint_left.2 fun _ ⟨_, hp⟩ ⟨_, hq⟩ =>
    hij (punctMap_injective T (congrArg Subtype.val (hp.trans hq.symm))).1
  isClosed_image_torusEnd := isClosed_image_punctEnd T
  isCompact_compl := isCompact_compl_punctEnd T

end SeibergWitten.TorsionSide

end
