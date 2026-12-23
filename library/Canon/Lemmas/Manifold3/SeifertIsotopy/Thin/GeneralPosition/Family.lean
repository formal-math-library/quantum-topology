/-
Families of isotopies with enough first jets of the height.
-/
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Manifold.NormalisedField
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Families of isotopies with enough jets

On a closed three-manifold finitely many vector fields span every tangent space and, at each
regular point of a smooth height, their derivatives of the height have every differential: multiply
spanning fields by the coordinates of an embedding.  The composites of their flows are a smooth
family of diffeomorphisms, each joined to the identity by the family.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.modelDeriv`: the differential of a map of a normed space.
* `Manifold3.SeifertIsotopy.Thin.IsGenericFamily`: enough first variations of points and jets.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_jet_fields`: the fields.
* `Manifold3.SeifertIsotopy.Thin.exists_flow_family`: the family of their flows.
* `Manifold3.SeifertIsotopy.Thin.exists_isGenericFamily`
* `Manifold3.SeifertIsotopy.Thin.exists_supported_family`: the jets by motions in an open set.
-/

open Set Function Filter Topology Bundle Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The differential of a map of a normed space, as a map into the model of space. -/
def modelDeriv (f : E → M) (z : E) : E →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mfderiv 𝓘(ℝ, E) (𝓡 3) f z

/-- A family through the identity which moves every point in every direction and, at regular
points of the height, varies the height with every differential. -/
structure IsGenericFamily (h : M → ℝ) (Φ : E → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : Prop where
  smooth : ContMDiff (𝓘(ℝ, E).prod (𝓡 3)) (𝓡 3) ∞ (fun p : E × M => Φ p.1 p.2)
  map_zero : Φ 0 = Diffeomorph.refl (𝓡 3) M ∞
  moves : ∀ x, Surjective (modelDeriv (fun v => Φ v x) 0)
  jets : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0 → ∀ φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
    ∃ w : E, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => fderiv ℝ (fun v => h (Φ v y)) 0 w) x = φ

end Definitions

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- Finitely many smooth fields span every tangent space. -/
theorem exists_spanning_fields :
    ∃ (ι : Type) (_ : Fintype ι) (X : ι → Π x : M, TangentSpace (𝓡 3) x),
      (∀ i, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 3) M)) ∧
      ∀ (x : M) (v : TangentSpace (𝓡 3) x), ∃ w : ι → ℝ, ∑ i, w i • X i x = v := by
  classical
  let e := fun x₀ : M =>
    trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) x₀
  have hmem : ∀ x₀, x₀ ∈ (e x₀).baseSet := fun x₀ => FiberBundle.mem_baseSet_trivializationAt' x₀
  choose f hf using fun x₀ : M => (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) x₀).mem_iff.1
    ((e x₀).open_baseSet.mem_nhds (hmem x₀))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x₀ => (e x₀).baseSet ∩ {x | f x₀ x ≠ 0})
    (fun x₀ => (e x₀).open_baseSet.inter (isOpen_ne_fun (f x₀).continuous continuous_const))
    fun x _ => mem_iUnion.2 ⟨x, hmem x, by simp⟩
  let m := Fin (Fintype.card (t : Set M)) × Fin 3
  let pt : Fin (Fintype.card (t : Set M)) → M := fun k => ((Fintype.equivFin _).symm k : (t : Set M))
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  refine ⟨m, inferInstance, fun i x => f (pt i.1) x • (e (pt i.1)).localFrame b i.2 x,
    fun i => ?_, fun x v => ?_⟩
  · exact ContMDiffOn.smul_section_of_tsupport (f (pt i.1)).contMDiff.contMDiffOn
      (e (pt i.1)).open_baseSet (hf (pt i.1)).2
      ((e (pt i.1)).contMDiffOn_localFrame_baseSet (I := 𝓡 3) ∞ b i.2)
  · obtain ⟨x₀, hx₀t, hx, hne⟩ : ∃ x₀ ∈ t, x ∈ (e x₀).baseSet ∧ f x₀ x ≠ 0 := by
      obtain ⟨x₀, hx₀, h⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      exact ⟨x₀, hx₀, h⟩
    obtain ⟨k, rfl⟩ : ∃ k, pt k = x₀ :=
      ⟨Fintype.equivFin _ ⟨x₀, hx₀t⟩, by simp [pt]⟩
    set B := (e (pt k)).basisAt b hx
    refine ⟨fun i => if i.1 = k then B.repr v i.2 / f (pt k) x else 0, ?_⟩
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
    · conv_rhs => rw [← B.sum_repr v]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [if_pos, smul_smul, div_mul_cancel₀ _ hne]
      rw [(e (pt k)).localFrame_apply_of_mem_baseSet b hx]
    · exact fun j _ hj => Finset.sum_eq_zero fun l _ => by simp [hj]
    · exact fun h => absurd (Finset.mem_univ _) h

variable {h : M → ℝ}

/-- **Fields with jets.**  They span the tangent spaces, and at a regular point of the height
every functional is the differential of a combination of their derivatives of the height. -/
theorem exists_jet_fields (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) :
    ∃ (n : ℕ) (X : Fin n → Π x : M, TangentSpace (𝓡 3) x),
      (∀ i, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ (x : M) (v : TangentSpace (𝓡 3) x), ∃ w : Fin n → ℝ, ∑ i, w i • X i x = v) ∧
      ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0 → ∀ φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        ∃ w : Fin n → ℝ, mfderiv (𝓡 3) 𝓘(ℝ, ℝ)
          (fun y => ∑ i, w i • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y (X i y)) x = φ := by
  classical
  obtain ⟨ι, hι, X₀, hX₀, hspan⟩ := exists_spanning_fields (M := M)
  obtain ⟨m, e, he, -, hde⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  let u : Fin m → M → ℝ := fun j y => e y j
  have hu : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (u j) := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contMDiff.comp he
  let X₁ : ι ⊕ Fin m × ι → Π x : M, TangentSpace (𝓡 3) x :=
    Sum.elim X₀ fun p y => u p.1 y • X₀ p.2 y
  have hX₁ : ∀ i, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X₁ i x⟩ : TangentBundle (𝓡 3) M) := by
    rintro (i | p)
    · exact hX₀ i
    · exact (hu p.1).smul_section (hX₀ p.2)
  let σ := (Fintype.equivFin (ι ⊕ Fin m × ι)).symm
  refine ⟨_, fun i => X₁ (σ i), fun i => hX₁ _, fun x v => ?_, fun x hx φ => ?_⟩
  · obtain ⟨w, hw⟩ := hspan x v
    refine ⟨fun i => Sum.elim w 0 (σ i), ?_⟩
    rw [Equiv.sum_comp σ fun i => Sum.elim w 0 i • X₁ i x, Fintype.sum_sum_type]
    simpa [X₁] using hw
  obtain ⟨v₁, hv₁⟩ : ∃ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x v ≠ 0 := by
    by_contra! h0
    exact hx (ContinuousLinearMap.ext h0)
  obtain ⟨w₁, rfl⟩ := hspan x v₁
  obtain ⟨k, hk⟩ : ∃ k, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (X₀ k x) ≠ 0 := by
    by_contra! h0
    exact hv₁ (by simp [h0])
  set g : M → ℝ := fun y => mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y (X₀ k y)
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := contMDiffOn_univ.1
    (Manifold.contMDiffOn_mfderiv_apply_field hh (contMDiffOn_univ.2 (hX₀ k)))
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) e x
  obtain ⟨Dinv, hD⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (hde x))
  set ψ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := φ.comp Dinv.toContinuousLinearMap
  set c : Fin m → ℝ := fun j => ψ (EuclideanSpace.single j 1) / g x
  have hψ : ∀ p, ψ p = ∑ j, p j * ψ (EuclideanSpace.single j 1) := fun p => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr p]
    simp
  refine ⟨fun i => Sum.elim (fun l => if l = k then -(ψ (e x) / g x) else 0)
    (fun p => if p.2 = k then c p.1 else 0) (σ i), ?_⟩
  have hsum : (fun y => ∑ i, (Sum.elim (fun l => if l = k then -(ψ (e x) / g x) else 0)
      (fun p => if p.2 = k then c p.1 else 0) (σ i)) •
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y (X₁ (σ i) y)) =
      fun y => (ψ (e y - e x) / g x) * g y := by
    funext y
    erw [Equiv.sum_comp σ fun i => (Sum.elim (fun l => if l = k then -(ψ (e x) / g x) else 0)
      (fun p => if p.2 = k then c p.1 else 0) i) • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y (X₁ i y)]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [X₁, Sum.elim_inl, Sum.elim_inr, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, map_smul, map_sub]
    have : ∑ j, c j * (u j y * g y) = ψ (e y) / g x * g y := by
      rw [hψ (e y), Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp [c, u]; ring
    change -(ψ (e x) / g x) * g y + ∑ j, c j * (u j y * g y) = _
    rw [this]
    ring
  have hd : HasFDerivAt (fun p => ψ (p - e x) / g x) ((g x)⁻¹ • ψ) (e x) := by
    simpa [div_eq_inv_mul, map_sub] using
      ((ψ.hasFDerivAt (x := e x)).sub_const (ψ (e x))).const_mul (g x)⁻¹
  have hU : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ψ (e y - e x) / g x) x
      (((g x)⁻¹ • ψ).comp D) :=
    hd.hasMFDerivAt.comp x (he.mdifferentiableAt (by simp)).hasMFDerivAt
  have hprod := hU.mul (hg.mdifferentiableAt (by simp) : MDifferentiableAt _ _ g x).hasMFDerivAt
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall (congrFun hsum))).mfderiv.trans ?_
  ext v
  have hDv : Dinv (D v) = v := DFunLike.congr_fun hD v
  show (ψ (e x - e x) / g x) • _ + g x • ((g x)⁻¹ * ψ (D v)) = φ v
  rw [sub_self, map_zero, zero_div]
  simp only [ψ, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', hDv,
    smul_eq_mul]
  field_simp [show g x ≠ 0 from hk]
  exact (congrArg (· + φ v) (zero_mul _)).trans (zero_add _)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The velocity of an integral curve at time zero. -/
theorem mfderiv_one_of_isMIntegralCurve {X : Π x : M, TangentSpace (𝓡 3) x} {c : ℝ → M}
    (hc : IsMIntegralCurve c X) : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ) = X (c 0) := by
  rw [(hc 0).mfderiv]
  exact one_smul ℝ (X (c 0))

/-- **The family of the flows.**  It keeps the common zeros of the fields in place. -/
theorem exists_flow_family {n : ℕ} (X : Fin n → Π x : M, TangentSpace (𝓡 3) x)
    (hX : ∀ i, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 3) M)) :
    ∃ Φ : (Fin n → ℝ) → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun p : (Fin n → ℝ) × M => Φ p.1 p.2) ∧
      Φ 0 = Diffeomorph.refl (𝓡 3) M ∞ ∧
      (∀ x, (∀ i, X i x = 0) → ∀ v, Φ v x = x) ∧
      ∀ i x, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => Φ (Pi.single i s) x) 0 (1 : ℝ) = X i x := by
  induction n with
  | zero =>
    exact ⟨fun _ => Diffeomorph.refl (𝓡 3) M ∞, contMDiff_snd, rfl, fun _ _ _ => rfl,
      fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨Φ', hΦ', hΦ'0, hΦ'fix, hΦ'X⟩ := ih (fun i => X i.succ) fun i => hX i.succ
    obtain ⟨Θ, hΘ, hΘ0, hΘc, hΘadd, -, -, hΘuniq⟩ := Manifold.exists_contMDiff_flow (hX 0)
      isCompact_univ (fun x _ => BoundarylessManifold.isInteriorPoint)
      fun x hx => absurd (mem_univ x) hx
    let T : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := fun s =>
      { toFun := Θ s
        invFun := Θ (-s)
        left_inv := fun x => by rw [← hΘadd, neg_add_cancel, hΘ0]
        right_inv := fun x => by rw [← hΘadd, add_neg_cancel, hΘ0]
        contMDiff_toFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id)
        contMDiff_invFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id) }
    have hT0 : T 0 = Diffeomorph.refl (𝓡 3) M ∞ := Diffeomorph.ext fun x => hΘ0 x
    refine ⟨fun v => (Φ' fun i => v i.succ).trans (T (v 0)), ?_, ?_, fun x hx v => ?_,
      fun i x => ?_⟩
    · have h1 : ContMDiff (𝓘(ℝ, Fin (n + 1) → ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin n → ℝ) ∞
          fun p : (Fin (n + 1) → ℝ) × M => fun i : Fin n => p.1 i.succ :=
        (contDiff_pi.2 fun i : Fin n =>
          (contDiff_apply ℝ ℝ i.succ : ContDiff ℝ ∞ fun v : Fin (n + 1) → ℝ => v i.succ)).contMDiff.comp
          contMDiff_fst
      have h0 : ContMDiff (𝓘(ℝ, Fin (n + 1) → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
          fun p : (Fin (n + 1) → ℝ) × M => p.1 0 :=
        (contDiff_apply ℝ ℝ (0 : Fin (n + 1))).contMDiff.comp contMDiff_fst
      exact hΘ.comp (h0.prodMk (hΦ'.comp (h1.prodMk contMDiff_snd)))
    · show (Φ' 0).trans (T 0) = _
      rw [hΦ'0, hT0]
      rfl
    · show Θ (v 0) (Φ' _ x) = x
      rw [hΦ'fix x (fun i => hx i.succ) _]
      have h := hΘuniq (fun _ => x) (-(|v 0| + 1)) (|v 0| + 1)
        ⟨by linarith [abs_nonneg (v 0)], by linarith [abs_nonneg (v 0)]⟩
        ((isMIntegralCurve_const (hx 0)).isMIntegralCurveOn _) (v 0)
        ⟨by linarith [neg_abs_le (v 0)], by linarith [le_abs_self (v 0)]⟩
      exact h.symm
    · refine Fin.cases ?_ (fun j => ?_) i
      · have h : ∀ s, ((Φ' fun i => (Pi.single (M := fun _ : Fin (n + 1) => ℝ) 0 s) i.succ).trans
            (T ((Pi.single (M := fun _ : Fin (n + 1) => ℝ) 0 s) 0))) x = Θ s x := fun s => by
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succ_ne_zero _), Diffeomorph.trans]
          show Θ s (Φ' 0 x) = Θ s x
          rw [hΦ'0]
          rfl
        rw [funext h]
        conv_rhs => rw [← hΘ0 x]
        exact mfderiv_one_of_isMIntegralCurve (hΘc x)
      · have h : ∀ s, ((Φ' fun i => (Pi.single (M := fun _ : Fin (n + 1) => ℝ) j.succ s) i.succ).trans
            (T ((Pi.single (M := fun _ : Fin (n + 1) => ℝ) j.succ s) 0))) x =
            Φ' (Pi.single j s) x := fun s => by
          rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm, hT0]
          show Φ' _ x = _
          congr 2
          funext i
          simp [Pi.single_apply]
        rw [funext h]
        exact hΦ'X j x

/-- **The first variations of the family of the flows.** -/
theorem exists_variation_family (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {n : ℕ}
    (X : Fin n → Π x : M, TangentSpace (𝓡 3) x)
    (hX : ∀ i, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 3) M)) :
    ∃ Φ : (Fin n → ℝ) → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun p : (Fin n → ℝ) × M => Φ p.1 p.2) ∧
      Φ 0 = Diffeomorph.refl (𝓡 3) M ∞ ∧ (∀ x, (∀ i, X i x = 0) → ∀ v, Φ v x = x) ∧
      (∀ x (w : Fin n → ℝ),
        modelDeriv (fun v => Φ v x) 0 w = ∑ i, w i • (X i x : EuclideanSpace ℝ (Fin 3))) ∧
      ∀ x (w : Fin n → ℝ),
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => fderiv ℝ (fun v => h (Φ v y)) 0 w) x =
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ∑ i, w i • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y (X i y)) x := by
  obtain ⟨Φ, hΦ, hΦ0, hfix, hΦX⟩ := exists_flow_family X hX
  have hd : ∀ x, MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓡 3) (fun v => Φ v x) 0 := fun x =>
    ((hΦ.comp (contMDiff_id.prodMk contMDiff_const)) 0).mdifferentiableAt (by simp)
  have hval : ∀ x (w : Fin n → ℝ),
      modelDeriv (fun v => Φ v x) 0 w = ∑ i, w i • (X i x : EuclideanSpace ℝ (Fin 3)) := by
    intro x w
    conv_lhs => rw [pi_eq_sum_univ' w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    refine congrArg (fun u : EuclideanSpace ℝ (Fin 3) => w i • u) ?_
    have hc : HasFDerivAt (fun s : ℝ => Pi.single (M := fun _ : Fin n => ℝ) i s)
        (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ) i) 0 :=
      (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ) i).hasFDerivAt
    have hd' : HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) (𝓡 3) (fun v => Φ v x)
        (Pi.single (M := fun _ : Fin n => ℝ) i 0) (modelDeriv (fun v => Φ v x) 0) := by
      rw [Pi.single_zero]
      exact (hd x).hasMFDerivAt
    have h := (hd'.comp 0 hc.hasMFDerivAt).mfderiv
    exact (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1) h).symm.trans (hΦX i x)
  refine ⟨Φ, hΦ, hΦ0, hfix, hval, fun x w => ?_⟩
  congr 1
  funext y
  have h0 : Φ 0 y = y := by rw [hΦ0]; rfl
  rw [← mfderiv_eq_fderiv]
  refine (congrArg (fun A : (Fin n → ℝ) →L[ℝ] ℝ => A w)
    (mfderiv_comp (0 : Fin n → ℝ) (hh.mdifferentiableAt (by simp)) (hd y))).trans ?_
  show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (Φ 0 y) (modelDeriv (fun v => Φ v y) 0 w) = _
  rw [hval, h0]
  exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)

/-- **A generic family exists.** -/
theorem exists_isGenericFamily (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) :
    ∃ (n : ℕ) (Φ : (Fin n → ℝ) → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M), IsGenericFamily h Φ := by
  obtain ⟨n, X, hX, hspan, hjet⟩ := exists_jet_fields hh
  obtain ⟨Φ, hΦ, hΦ0, -, hval, hvar⟩ := exists_variation_family hh X hX
  refine ⟨n, Φ, hΦ, hΦ0, fun x v => ?_, fun x hx φ => ?_⟩
  · obtain ⟨w, hw⟩ := hspan x v
    exact ⟨w, (hval x w).trans hw⟩
  · obtain ⟨w, hw⟩ := hjet x hx φ
    exact ⟨w, (hvar x w).trans hw⟩

/-- **Jets by motions in an open set.**  A family supported in an open set varies the height with
every differential at the regular points of a closed subset. -/
theorem exists_supported_family (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {C W : Set M}
    (hC : IsClosed C) (hW : IsOpen W) (hCW : C ⊆ W) :
    ∃ (n : ℕ) (Φ : (Fin n → ℝ) → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M),
      ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun p : (Fin n → ℝ) × M => Φ p.1 p.2) ∧
      Φ 0 = Diffeomorph.refl (𝓡 3) M ∞ ∧ (∀ x ∉ W, ∀ v, Φ v x = x) ∧
      ∀ x ∈ C, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0 → ∀ φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        ∃ w : Fin n → ℝ,
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => fderiv ℝ (fun v => h (Φ v y)) 0 w) x = φ := by
  obtain ⟨n, X, hX, -, hjet⟩ := exists_jet_fields hh
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    (I := 𝓡 3) hC (hCW.trans hW.interior_eq.ge)
  obtain ⟨Φ, hΦ, hΦ0, hfix, -, hvar⟩ := exists_variation_family hh (fun i x => χ x • X i x)
    fun i => χ.contMDiff.smul_section (hX i)
  refine ⟨n, Φ, hΦ, hΦ0, fun x hx => hfix x fun i => by rw [hχ0 x hx, zero_smul],
    fun x hxC hx φ => ?_⟩
  obtain ⟨w, hw⟩ := hjet x hx φ
  have heq : (fun y => ∑ i, w i • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y (χ y • X i y)) =ᶠ[𝓝 x]
      fun y => ∑ i, w i • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y (X i y) := by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 x hxC] with y hy
    simp only [hy, one_smul]
  exact ⟨w, (hvar x w).trans (heq.mfderiv_eq.trans hw)⟩

end Manifold3.SeifertIsotopy.Thin
