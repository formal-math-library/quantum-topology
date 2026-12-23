/-
Graphs over the first complex line of coordinates with an almost complex structure.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceChart

/-!
# Graphs in coordinates

In coordinates with an almost complex structure a graph over the first complex line, with a frame of
a complement of its tangent planes, is the first complex line of other coordinates.

## Main results

* `SeibergWitten.VortexSurface.exists_graphStructure`: the almost complex structure.
* `SeibergWitten.VortexSurface.IsComplexChart.exists_graph`: **graphs in coordinates**.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {N : Set (ℂ × ℂ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {O : Set ℂ} {ξ : ℂ → ℂ}
  {E : ℂ → ℂ →L[ℝ] ℂ}

/-- **Almost complex structures along graphs**: the structure `J` in the coordinates `S` in which
the graph of `ξ` is the first complex line, and the coefficients of the linearised equation. -/
theorem exists_graphStructure (hNo : IsOpen N) (hJ : ContDiffOn ℝ ∞ J N) (hO : IsOpen O)
    (hξ : ContDiffOn ℝ ∞ ξ O) (hE : ContDiffOn ℝ ∞ E O)
    (hEi : ∀ z ∈ O, Function.Injective (E z)) :
    let S (x : ℂ × ℂ) : ℂ × ℂ := (x.1, ξ x.1 + E x.1 x.2)
    let N' : Set (ℂ × ℂ) := {x | x.1 ∈ O ∧ S x ∈ N}
    IsOpen N' ∧ ContDiffOn ℝ ∞ S {x | x.1 ∈ O} ∧
      (∀ x, x.1 ∈ O → Function.Injective (fderiv ℝ S x) ∧ ∀ b, fderiv ℝ S x (0, b) = (0, E x.1 b)) ∧
      ∃ J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ, ContDiffOn ℝ ∞ J' N' ∧
        (∀ x ∈ N', ∀ a, fderiv ℝ S x (J' x a) = J (S x) (fderiv ℝ S x a)) ∧
        ∀ z ∈ O, (z, ξ z) ∈ N →
          let T : ℂ × ℂ := (1, fderiv ℝ ξ z 1)
          let π (x : ℂ × ℂ) : ℂ := x.2 - fderiv ℝ ξ z x.1
          let j := J (z, ξ z)
          ∀ b : ℂ, E z (curveLead J' z b) = π (j (0, E z b)) - (j T).1.re • E z b ∧
            curveTurn J' z b = -(j T).1.im • b ∧
            E z (curveTerm J' z b) = π (fderiv ℝ J (z, ξ z) (0, E z b) T +
              j (0, fderiv ℝ E z 1 b)) - fderiv ℝ E z (j T).1 b := by
  intro S N'
  let M (x : ℂ × ℂ) : ℂ →L[ℝ] ℂ := fderiv ℝ ξ x.1 + (fderiv ℝ E x.1).flip x.2
  let D (x : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ := .comp (.inl ℝ ℂ ℂ) (.fst ℝ ℂ ℂ) +
    .comp (.inr ℝ ℂ ℂ) (.comp (M x) (.fst ℝ ℂ ℂ) + .comp (E x.1) (.snd ℝ ℂ ℂ))
  let D' (x : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ := .comp (.inl ℝ ℂ ℂ) (.fst ℝ ℂ ℂ) +
    .comp (.inr ℝ ℂ ℂ) (.comp (E x.1).inverse (.snd ℝ ℂ ℂ - .comp (M x) (.fst ℝ ℂ ℂ)))
  let J' (x : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ := .comp (D' x) (.comp (J (S x)) (D x))
  have hD (x a) : D x a = (a.1, M x a.1 + E x.1 a.2) := by simp [D]
  have hD' (x a) : D' x a = (a.1, (E x.1).inverse (a.2 - M x a.1)) := by simp [D']
  have hM (x a) : M x a = fderiv ℝ ξ x.1 a + fderiv ℝ E x.1 a x.2 := by simp [M]
  -- the frame is invertible
  have hEe (z) (hz : z ∈ O) : ∃ f : ℂ ≃L[ℝ] ℂ, (f : ℂ →L[ℝ] ℂ) = E z :=
    ⟨(LinearEquiv.ofInjectiveEndo (E z : ℂ →ₗ[ℝ] ℂ) (hEi z hz)).toContinuousLinearEquiv, by
      ext a; rfl⟩
  have hEE (z) (hz : z ∈ O) (a : ℂ) : E z ((E z).inverse a) = a := by
    obtain ⟨f, hf⟩ := hEe z hz
    rw [← hf, ContinuousLinearMap.inverse_equiv]
    exact f.apply_symm_apply a
  -- smoothness
  have hO' : IsOpen {x : ℂ × ℂ | x.1 ∈ O} := hO.preimage continuous_fst
  have h1 : MapsTo Prod.fst {x : ℂ × ℂ | x.1 ∈ O} O := fun x hx => hx
  have hE1 : ContDiffOn ℝ ∞ (fun x : ℂ × ℂ => E x.1) {x | x.1 ∈ O} :=
    hE.comp contDiff_fst.contDiffOn h1
  have hS : ContDiffOn ℝ ∞ S {x | x.1 ∈ O} := contDiff_fst.contDiffOn.prodMk
    ((hξ.comp contDiff_fst.contDiffOn h1).add (hE1.clm_apply contDiff_snd.contDiffOn))
  have hM1 : ContDiffOn ℝ ∞ M {x | x.1 ∈ O} :=
    ((hξ.fderiv_of_isOpen hO le_rfl).comp contDiff_fst.contDiffOn h1).add
      (((ContinuousLinearMap.flipₗᵢ ℝ ℂ ℂ ℂ).contDiff.comp_contDiffOn
        ((hE.fderiv_of_isOpen hO le_rfl).comp contDiff_fst.contDiffOn h1)).clm_apply
          contDiff_snd.contDiffOn)
  have hD1 : ContDiffOn ℝ ∞ D {x | x.1 ∈ O} := contDiffOn_const.add (contDiffOn_const.clm_comp
    ((hM1.clm_comp contDiffOn_const).add (hE1.clm_comp contDiffOn_const)))
  have hD2 : ContDiffOn ℝ ∞ D' {x | x.1 ∈ O} := contDiffOn_const.add (contDiffOn_const.clm_comp
    (ContDiffOn.clm_comp (fun x hx => by
      obtain ⟨f, hf⟩ := hEe x.1 hx
      exact (ContDiffAt.comp_contDiffWithinAt x (hf ▸ contDiffAt_map_inverse f) (hE1 x hx) :))
      (contDiffOn_const.sub (hM1.clm_comp contDiffOn_const))))
  have hN : IsOpen N' := hS.continuousOn.isOpen_inter_preimage hO' hNo
  have hJ' : ContDiffOn ℝ ∞ J' N' := (hD2.mono fun x hx => hx.1).clm_comp
    ((hJ.comp (hS.mono fun x hx => hx.1) fun x hx => hx.2).clm_comp (hD1.mono fun x hx => hx.1))
  have hSD (x) (hx : x.1 ∈ O) : HasFDerivAt S (D x) x := by
    have h2 := ((hξ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hx)).hasFDerivAt
    have h3 := ((hE.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hx)).hasFDerivAt
    refine (hasFDerivAt_fst.prodMk ((h2.comp x hasFDerivAt_fst).add
      ((h3.comp x hasFDerivAt_fst).clm_apply hasFDerivAt_snd))).congr_fderiv ?_
    ext a <;> simp [D, M, add_comm]
  have hJe (x w) : J' x w = ((J (S x) (D x w)).1,
      (E x.1).inverse ((J (S x) (D x w)).2 - M x (J (S x) (D x w)).1)) := hD' _ _
  refine ⟨hN, hS, fun x hx => ?_, J', hJ', fun x hx a => ?_, fun z hz hzN => ?_⟩
  · rw [(hSD x hx).fderiv]
    refine ⟨fun a b hab => ?_, fun b => by simp [hD]⟩
    rw [hD, hD, Prod.mk.injEq] at hab
    exact Prod.ext hab.1 (hEi _ hx (add_left_cancel (hab.2.trans (by rw [hab.1]))))
  · rw [(hSD x hx.1).fderiv, hD, hJe, hEE _ hx.1, add_sub_cancel]
  intro T π j b
  have hS0 : S (z, 0) = (z, ξ z) := by simp [S]
  have hM0 (a) : M (z, 0) a = fderiv ℝ ξ z a := by simp [hM]
  have h2 (w) : (J' (z, 0) w).1 = (j (D (z, 0) w)).1 ∧
      E z (J' (z, 0) w).2 = π (j (D (z, 0) w)) := by
    rw [hJe, hS0]
    exact ⟨rfl, (hEE z hz _).trans (by rw [hM0])⟩
  have h3 : D (z, 0) (1, 0) = T := by simp [hD, hM0, T]
  have h4 : D (z, 0) (0, b) = (0, E z b) := by simp [hD]
  refine ⟨?_, ?_, ?_⟩
  · rw [← h3, ← (h2 _).1, ← h4, ← (h2 _).2, ← (E z).map_smul, ← (E z).map_sub]
    rfl
  · rw [← h3, ← (h2 _).1]
    rfl
  -- the derivatives along a line across the graph
  have hl (w : ℂ) : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
  have h5 : HasDerivAt (fun t : ℝ => J' (z, t • b)) (fderiv ℝ J' (z, 0) (0, b)) 0 :=
    ((hJ'.differentiableOn (by simp)).differentiableAt
      (hN.mem_nhds ⟨hz, by rwa [hS0]⟩)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const 0 z).prodMk (hl b)) (by simp)
  have h6 := ((E z).comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
    (.apply ℝ (ℂ × ℂ) ((1 : ℂ), (0 : ℂ))))).hasFDerivAt.comp_hasDerivAt 0 h5
  have h7 : HasDerivAt (fun t : ℝ => J (z, ξ z + t • E z b)) (fderiv ℝ J (z, ξ z) (0, E z b)) 0 :=
    ((hJ.differentiableOn (by simp)).differentiableAt
      (hNo.mem_nhds hzN)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const 0 z).prodMk ((hl _).const_add _)) (by simp)
  have h8 := h7.clm_apply (((hasDerivAt_const 0 (1 : ℂ)).prodMk
    ((hl (fderiv ℝ E z 1 b)).const_add (fderiv ℝ ξ z 1))))
  have h9 := ((ContinuousLinearMap.snd ℝ ℂ ℂ -
    (fderiv ℝ ξ z).comp (.fst ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt 0 h8).sub
      ((hasDerivAt_id (0 : ℝ)).smul ((((fderiv ℝ E z).flip b).comp
        (.fst ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt 0 h8))
  refine (h6.unique (h9.congr_of_eventuallyEq (.of_forall fun t => ?_))).trans ?_
  · have h10 : D (z, t • b) (1, 0) = (1, fderiv ℝ ξ z 1 + t • fderiv ℝ E z 1 b) := by
      simp [hD, hM, -Complex.real_smul]
    have h11 : S (z, t • b) = (z, ξ z + t • E z b) := by simp [S, -Complex.real_smul]
    refine (congrArg (E z) (congrArg Prod.snd (hJe (z, t • b) (1, 0)))).trans
      ((hEE z hz _).trans ?_)
    rw [h10, h11, hM]
    simp [sub_sub, -Complex.real_smul]
  · simp [T, π, j, sub_sub]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → Y → Fin 3 → ℝ}

/-- **Graphs in coordinates** as the first complex line of other coordinates, and the coefficients
of the linearised equation. -/
theorem IsComplexChart.exists_graph {G : ℂ × ℂ → ℝ × Y} (h : IsComplexChart he v N G J)
    (hO : IsOpen O) (hξ : ContDiffOn ℝ ∞ ξ O) (hE : ContDiffOn ℝ ∞ E O)
    (hEi : ∀ z ∈ O, Function.Injective (E z)) : ∃ J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ,
      IsComplexChart he v {x | x.1 ∈ O ∧ (x.1, ξ x.1 + E x.1 x.2) ∈ N}
        (fun x => G (x.1, ξ x.1 + E x.1 x.2)) J' ∧
      ∀ z ∈ O, (z, ξ z) ∈ N →
        let T : ℂ × ℂ := (1, fderiv ℝ ξ z 1)
        let π (x : ℂ × ℂ) : ℂ := x.2 - fderiv ℝ ξ z x.1
        let j := J (z, ξ z)
        ∀ b : ℂ, E z (curveLead J' z b) = π (j (0, E z b)) - (j T).1.re • E z b ∧
          curveTurn J' z b = -(j T).1.im • b ∧
          E z (curveTerm J' z b) = π (fderiv ℝ J (z, ξ z) (0, E z b) T +
            j (0, fderiv ℝ E z 1 b)) - fderiv ℝ E z (j T).1 b := by
  obtain ⟨hN, hS, -, J', hJ', hJS, hJ⟩ := exists_graphStructure h.isOpen h.contDiffOn hO hξ hE hEi
  refine ⟨J', ⟨hN, h.contMDiffOn.comp (hS.mono fun x hx => hx.1).contMDiffOn fun x hx => hx.2, hJ',
    fun x hx a => ?_⟩, hJ⟩
  have h3 (a : ℂ × ℂ) : mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun x => G (x.1, ξ x.1 + E x.1 x.2)) x a =
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (x.1, ξ x.1 + E x.1 x.2)
          (fderiv ℝ (fun x : ℂ × ℂ => (x.1, ξ x.1 + E x.1 x.2)) x a) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply x ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds
      hx.2)).mdifferentiableAt (by simp)) ((hS.differentiableOn (by simp)).differentiableAt
        ((hO.preimage continuous_fst).mem_nhds hx.1)).mdifferentiableAt a
  refine (congrArg _ (h3 a)).trans ((h.leftMul_apply _ hx.2 _).trans
    ((h3 _).trans (congrArg _ (hJS x hx a))).symm)

end SeibergWitten.VortexSurface
