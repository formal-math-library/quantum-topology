/-
The values of loop systems on decorated Teichmüller space: independent, with leading exponents.
-/
import Canon.Lemmas.Skein.RogerYang.Independence.LoopBasis
import Canon.Lemmas.Skein.RogerYang.Independence.Model
import Canon.Lemmas.Skein.RogerYang.Independence.SliceFamily

/-!
# Loop systems on decorated Teichmüller space

For a surface with punctures and negative Euler characteristic, the values of the crossingless
systems of loops without trivial and peripheral loops are, up to sign, members of one family of
independent functions of the point of Teichmüller space, indexed by exponents in an ordered
group.  The exponent of a system is the sum of those of its loops, these are positive, and it
determines the system up to isotopy; products have exponents at most the sum and squares exactly
the double.

Route: the punctured surface is read in a model over the half-plane with a smooth ideal
triangulation, where `Skein.RogerYang.exists_loopBasis` applies to the map of the skein algebra
at `-1` given by `Skein.RogerYang.exists_sliceMap` and `Skein.RogerYang.exists_sliceFamily`.

## Main results

* `Skein.RogerYang.exists_loopFunctions`: the functions and the exponents.
-/

open scoped Manifold ContDiff
open Set Topology TopologicalSpace Surface Teichmuller FundamentalGroup

universe u

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type u} [TopologicalSpace Sbar]

/-- The value of an essential loop is twice the hyperbolic cosine of half the length of any of
its parametrisations by the circle. -/
theorem loopValue_eq_cosh {U : Type*} [TopologicalSpace U] {ι : U → Sbar}
    (hι : Function.Injective ι) {k : ℝ → Sbar} {γ : C(Circle, U)}
    (hγ : ∀ s, ι (γ (Circle.exp (2 * Real.pi * s))) = k s)
    (hk : ¬ ∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = range k ∧
      (d '' {z | ‖(z : ℂ)‖ < 1} \ range ι).Subsingleton) (x : DecoratedSpace ι) :
    loopValue x k =
      ((2 * Real.cosh (FiniteAreaSpace.lengthFunction γ x.forget / 2) : ℝ) : ℂ) := by
  have h1 : ¬ ∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = range k ∧ d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range ι := by
    rintro ⟨d, hd, hb, hi⟩
    refine hk ⟨d, hd, hb, ?_⟩
    rw [sdiff_eq_empty.2 hi]
    exact subsingleton_empty
  have h2 : ∃ γ : C(Circle, U), ∀ s, ι (γ (Circle.exp (2 * Real.pi * s))) = k s := ⟨γ, hγ⟩
  have he : h2.choose = γ := by
    ext z
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
    have e1 := h2.choose_spec (θ / (2 * Real.pi))
    have e2 := hγ (θ / (2 * Real.pi))
    rw [mul_div_cancel₀ _ (by positivity)] at e1 e2
    exact hι (e1.trans e2.symm)
  rw [loopValue, if_neg h1, dif_pos h2, he]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
  {U : Opens Sbar} {g n : ℕ}

/-- **The functions of loop systems.** -/
theorem exists_loopFunctions (o : Manifold.Orientation (𝓡 2) Sbar)
    (hU : IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n) (hgn : 2 < 2 * g + n) :
    ∃ (S₀ : Type) (_ : TopologicalSpace S₀) (_ : T2Space S₀)
      (_ : ChartedSpace (EuclideanHalfSpace 2) S₀) (_ : IsManifold (𝓡∂ 2) ∞ S₀)
      (_ : BoundarylessManifold (𝓡∂ 2) S₀) (_ : Manifold.Orientation (𝓡∂ 2) S₀)
      (Φ : U ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ S₀) (N : ℕ)
      (S : Set (Lex (Fin N → ℤ))) (f : S → DecoratedSpace (Subtype.val : U → Sbar) → ℂ)
      (κ : Set Sbar → Lex (Fin N → ℤ)),
      LinearIndependent ℂ f ∧
      (∀ e e' : S, f e * f e' ∈ Submodule.span ℂ
        (f '' {d | (d : Lex (Fin N → ℤ)) ≤ (e : Lex (Fin N → ℤ)) + (e' : Lex (Fin N → ℤ))})) ∧
      (∀ e : S, ∃ d : S, (d : Lex (Fin N → ℤ)) = (e : Lex (Fin N → ℤ)) + (e : Lex (Fin N → ℤ)) ∧
        ∃ b : ℂ, b ≠ 0 ∧ f e * f e - b • f d ∈ Submodule.span ℂ
          (f '' {t | (t : Lex (Fin N → ℤ)) < (d : Lex (Fin N → ℤ))})) ∧
      (∀ e (x y : DecoratedSpace (Subtype.val : U → Sbar)), x.forget = y.forget → f e x = f e y) ∧
      (∀ (L : Link (range (Subtype.val : U → Sbar))ᶜ) (p : ℕ)
        (c : Fin p → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c Fin.elim0 →
        IsEssentialParam L c Fin.elim0 →
        (∀ i, 0 < κ (coreSet (c i))) ∧
          ∃ e : S, (e : Lex (Fin N → ℤ)) = ∑ i, κ (coreSet (c i)) ∧ ∃ b : ℂ, b ≠ 0 ∧
            (fun x : DecoratedSpace (Subtype.val : U → Sbar) => classicalValue x c Fin.elim0) =
              b • f e) ∧
      ∀ (L L' : Link (range (Subtype.val : U → Sbar))ᶜ) (p p' : ℕ)
        (c : Fin p → ℝ × ℝ → Sbar × ℝ) (c' : Fin p' → ℝ × ℝ → Sbar × ℝ),
        L.IsCrossingless c Fin.elim0 → IsEssentialParam L c Fin.elim0 →
        L'.IsCrossingless c' Fin.elim0 → IsEssentialParam L' c' Fin.elim0 →
        ∑ i, κ (coreSet (c i)) = ∑ i, κ (coreSet (c' i)) →
        SmoothIsotopic (⋃ i, modelMap Φ ⁻¹' coreSet (c i))
          (⋃ i, modelMap Φ ⁻¹' coreSet (c' i)) := by
  obtain ⟨S₀, _, _, _, _, _, _, o₀, Φ, Δ, E, _, _, lam, -, hlam, hS⟩ := exists_model o U hU hn hgn
  have : ConnectedSpace S₀ := hS.isOfType.connectedSpace
  obtain ⟨y₀⟩ : Nonempty S₀ := inferInstance
  -- one smooth loop around every puncture
  have hloops : ∀ v : ↥(range (modelMap Φ))ᶜ, ∃ γ : C(Circle, S₀), Function.Injective γ ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
      IsSmoothSimpleClosedCurve (range γ) ∧
      IsPeripheralLoopAround (range (modelMap Φ))ᶜ (v : Sbar) (modelMap Φ '' range γ) := by
    intro v
    obtain ⟨C, hC, hCv, -⟩ :=
      KCF.exists_isSmoothSimpleClosedCurve_isPeripheralLoopAround o₀ hS v.2 Filter.univ_mem
    obtain ⟨γ, hinj, hsm, himm, -, rfl⟩ := isSmoothSimpleClosedCurve_iff_exists_circle.1 hC
    exact ⟨γ, hinj, hsm, himm, hC, hCv⟩
  choose γV hinj hsm himm hsimple haround using hloops
  -- the decorated points on the model
  let ψ : C(S₀, U) := (Φ.toHomeomorph.symm : C(S₀, U))
  have hψ : ∀ y, (ψ y : Sbar) = modelMap Φ y := fun _ => rfl
  let lamU : IdealTriangulation U Δ E :=
    { lam with toHomeomorph := lam.toHomeomorph.trans Φ.toHomeomorph.symm }
  have hmem : ∀ v : Puncture (Subtype.val : U → Sbar), v.1 ∈ (range (modelMap Φ))ᶜ := fun v => by
    rw [range_modelMap]
    exact v.2
  obtain ⟨ρ, hlen, hpar, hdense⟩ := exists_sliceFamily o hU hn hgn lamU (ψ y₀)
    (fun v => ψ.comp (γV ⟨v.1, hmem v⟩))
    (fun v => Φ.toHomeomorph.symm.injective.comp (hinj _)) fun v => by
      have h1 := haround ⟨v.1, hmem v⟩
      have h2 : Subtype.val '' range (ψ.comp (γV ⟨v.1, hmem v⟩)) =
          modelMap Φ '' range (γV ⟨v.1, hmem v⟩) := by
        rw [← range_comp, ← range_comp]
        rfl
      rw [h2]
      exact (congrArg (fun s => IsPeripheralLoopAround sᶜ v.1
        (modelMap Φ '' range (γV ⟨v.1, hmem v⟩))) (range_modelMap Φ)).mp h1
  let e₁ : FundamentalGroup S₀ y₀ ≃* FundamentalGroup U (ψ y₀) :=
    MulEquiv.ofBijective (FundamentalGroup.map ψ y₀)
      (map_homeomorph_bijective Φ.toHomeomorph.symm y₀)
  let len : C(Circle, S₀) → DecoratedSpace (Subtype.val : U → Sbar) → ℂ := fun γ x =>
    ((2 * Real.cosh (FiniteAreaSpace.lengthFunction (ψ.comp γ) x.forget / 2) : ℝ) : ℂ)
  have hpuncture : ∀ v : ↥(range (modelMap Φ))ᶜ, (v : Sbar) ∉ range (Subtype.val : U → Sbar) :=
    fun v => range_modelMap Φ ▸ v.2
  have hΦ := exists_sliceMap o₀ hS.isOfType y₀
    (fun v => curveClass o₀ ℂ (-1) (range (γV v))) γV hinj hsm himm (fun _ => rfl)
    (fun x => (ρ x).comp e₁.toMonoidHom) len
    (fun c w hw => hlen (ψ.comp c) (e₁ w) (hw.map ψ))
    (fun x v w hw => hpar x ⟨v.1, hpuncture v⟩ (e₁ w) (hw.map ψ))
    fun F₀ h0 r hr => by
      have h1 := hdense ⟨_, comp_mem_invariantRing e₁.toMonoidHom F₀.2⟩ h0
        (r.comp e₁.symm.toMonoidHom) fun v w hw => by
          have : PathConnectedSpace S₀ :=
            ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 2) S₀
          obtain ⟨w₀, hw₀⟩ := exists_representsLoop y₀ (γV ⟨v.1, hmem v⟩)
          rw [RelativeVariety.trace_map_eq_of_isConj _ (hw.isConj (hw₀.map ψ))]
          show (r (e₁.symm (e₁ w₀))).1.trace = -2
          rw [e₁.symm_apply_apply]
          exact hr _ w₀ hw₀
      have h2 : (r.comp e₁.symm.toMonoidHom).comp e₁.toMonoidHom = r :=
        MonoidHom.ext fun a => congrArg r (e₁.symm_apply_apply a)
      change F₀.1 ((r.comp e₁.symm.toMonoidHom).comp e₁.toMonoidHom) = 0 at h1
      rwa [h2] at h1
  obtain ⟨N, S, φ, kc, hind, hmul, hsq, hreal, hsys, hiso, -, hpos⟩ :=
    exists_loopBasis o₀ lam hlam hS (by omega) γV (fun v => ⟨hsimple v, haround v⟩) len hΦ
  -- the curves of an essential system in the model
  have hcurves : ∀ (L : Link (range (Subtype.val : U → Sbar))ᶜ) (p : ℕ)
      (c : Fin p → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c Fin.elim0 →
      IsEssentialParam L c Fin.elim0 →
      (∀ i, IsSmoothSimpleClosedCurve (modelMap Φ ⁻¹' coreSet (c i)) ∧
        ¬ BoundsSmoothDisk (modelMap Φ ⁻¹' coreSet (c i)) ∧
        ∀ v, ¬ IsPeripheralLoopAround (range (modelMap Φ))ᶜ v
          (modelMap Φ '' (modelMap Φ ⁻¹' coreSet (c i)))) ∧
        Pairwise (Function.onFun Disjoint fun i => modelMap Φ ⁻¹' coreSet (c i)) := by
    intro L p c hL he
    refine ⟨fun i => ?_, hL.pairwise_disjoint_model Φ⟩
    obtain ⟨hd, hp⟩ := hL.not_boundsSmoothDisk_and_not_isPeripheralLoop Φ hU he i
    refine ⟨hL.isSmoothSimpleClosedCurve_model Φ i, hd, fun v hv => hp ?_⟩
    refine (isPeripheralLoop_iff_modelMap Φ hU).2 ⟨v, ?_⟩
    rwa [range_modelMap] at hv
  refine ⟨S₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o₀, Φ, N,
    S, φ, fun B => kc (modelMap Φ ⁻¹' B), hind, hmul, hsq, fun e x y hxy => ?_,
    fun L p c hL he => ⟨fun i => ?_, ?_⟩, fun L L' p p' c c' hL he hL' he' hsum => ?_⟩
  · obtain ⟨m, γ, σ, -, hγ⟩ := hreal e
    simp only [hγ, len, hxy]
  · exact hpos _ ((hcurves L p c hL he).1 i).1 ((hcurves L p c hL he).1 i).2.1
  · obtain ⟨hC, hd⟩ := hcurves L p c hL he
    obtain ⟨e, hsum, hval⟩ := hsys p _ hC hd
    choose δ hδ hδp hδd hδi hδk hδr using fun i => hL.exists_modelCurve Φ i
    choose γ h₁ h₂ h₃ h₄ h₅ using fun i =>
      exists_circle_apply_eq_of_periodic (hδ i) (hδp i) (hδd i) (hδi i)
    obtain ⟨σ, hσ, hσv⟩ := hval γ h₁ h₂ h₃ fun i => (h₄ i).trans (hδr i)
    refine ⟨e, hsum, σ, by rcases hσ with rfl | rfl <;> norm_num, funext fun x => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hσv, ← mul_assoc,
      show σ * σ = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul, classicalValue,
      Fin.prod_univ_zero, mul_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact loopValue_eq_cosh (γ := ψ.comp (γ i)) Subtype.val_injective
      (fun s => by rw [ContinuousMap.comp_apply, hψ, h₅, hδk]) (he.2.2 i) x
  · exact hiso p p' _ _ (fun i => ⟨((hcurves L p c hL he).1 i).1, ((hcurves L p c hL he).1 i).2.1⟩)
      (hcurves L p c hL he).2
      (fun i => ⟨((hcurves L' p' c' hL' he').1 i).1, ((hcurves L' p' c' hL' he').1 i).2.1⟩)
      (hcurves L' p' c' hL' he').2 hsum

end Skein.RogerYang
