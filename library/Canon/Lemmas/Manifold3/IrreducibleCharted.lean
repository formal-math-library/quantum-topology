/-
Irreducibility of a 3-manifold with an atlas, in terms of parametrised spheres and balls.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Topology.RadialExtension
import Canon.Manifold3.Irreducible
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Irreducibility with parametrised spheres

`Manifold3.IsIrreducible M` asks every 2-sphere that has an open bicollar `S² × ℝ → M` to be the
boundary sphere of an embedded closed ball whose interior is open.  In a 3-manifold, with or
without boundary, the same condition can be put on parametrised spheres with a closed bicollar,
and the ball can be asked to extend the parametrisation of the sphere.

* `Topology.IsEmbedding.exists_extension_of_image_sphere_eq`: an embedded ball bounded by an
  embedded sphere can be reparametrised so as to extend a given parametrisation of the sphere
  (Alexander's trick).
* `Manifold3.isIrreducible_iff_forall_sphere_extends`: a 3-manifold is irreducible if and only if
  every embedding `e` of `S²` that extends to an embedding of `S² × [-1, 1]` extends to an
  embedding of the closed ball.
-/

open Set Topology Metric
open scoped Manifold

/-- **Alexander's trick.** Let `f` be an embedding of the closed unit ball and `e` an embedding of
the unit sphere with the same image as the boundary sphere of `f`.  Then `e` extends to an
embedding of the closed unit ball with the same image as `f`. -/
theorem Topology.IsEmbedding.exists_extension_of_image_sphere_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
    {f : closedBall (0 : E) 1 → M} (hf : IsEmbedding f) {e : sphere (0 : E) 1 → M}
    (he : IsEmbedding e) (h : f '' {x | ‖(x : E)‖ = 1} = range e) :
    ∃ B : closedBall (0 : E) 1 → M, IsEmbedding B ∧ range B = range f ∧
      ∀ x, B (inclusion sphere_subset_closedBall x) = e x := by
  have hg : IsEmbedding fun x : sphere (0 : E) 1 => f (inclusion sphere_subset_closedBall x) :=
    hf.comp (IsEmbedding.inclusion sphere_subset_closedBall)
  have hr : range e = range fun x : sphere (0 : E) 1 => f (inclusion sphere_subset_closedBall x) := by
    rw [← h]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, mem_sphere_zero_iff_norm.1 x.2, rfl⟩
  let φ : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
    (he.toHomeomorph.trans (Homeomorph.setCongr hr)).trans hg.toHomeomorph.symm
  have hφ : ∀ x, f (inclusion sphere_subset_closedBall (φ x)) = e x := fun x => by
    have h1 : hg.toHomeomorph (φ x) = Homeomorph.setCongr hr (he.toHomeomorph x) := by
      simp [φ]
    exact congrArg Subtype.val h1
  refine ⟨f ∘ Homeomorph.radialExtensionClosedBall φ,
    hf.comp (Homeomorph.radialExtensionClosedBall φ).isEmbedding,
    (Homeomorph.radialExtensionClosedBall φ).surjective.range_comp f, fun x => ?_⟩
  have h2 : Homeomorph.radialExtensionClosedBall φ (inclusion sphere_subset_closedBall x) =
      inclusion sphere_subset_closedBall (φ x) :=
    Subtype.ext (Homeomorph.radialExtension_of_mem_sphere φ x)
  rw [Function.comp_apply, h2, hφ]

namespace Manifold3

/-- A 3-manifold `M`, with or without boundary, is irreducible if and only if every embedding `e`
of the unit sphere of `ℝ³` in `M` that extends to an embedding of `S² × [-1, 1]`, with `e` on the
middle level, extends to an embedding of the closed unit ball. -/
theorem isIrreducible_iff_forall_sphere_extends {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] :
    IsIrreducible M ↔
      ∀ e : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, M), IsEmbedding e →
        (∃ C : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (-1 : ℝ) 1, M),
          IsEmbedding C ∧ ∀ x, C (x, ⟨0, by norm_num, by norm_num⟩) = e x) →
        ∃ B : C(closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, M), IsEmbedding B ∧
          ∀ x, B (inclusion sphere_subset_closedBall x) = e x := by
  have hM : ∀ q : M, ∃ ψ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), q ∈ ψ.source :=
    fun q => ⟨chartAt _ q, mem_chart_source _ q⟩
  constructor
  · intro h e he ⟨C, hC, hCe⟩
    -- the closed bicollar, reparametrised over `ℝ`, is an open embedding: invariance of domain
    have hφm : ∀ t : ℝ, 2 / Real.pi * Real.arctan t ∈ Icc (-1 : ℝ) 1 := fun t => by
      have h1 := Real.neg_pi_div_two_lt_arctan t
      have h2 := Real.arctan_lt_pi_div_two t
      have hπ := Real.pi_pos
      constructor
      · rw [div_mul_eq_mul_div, le_div_iff₀ hπ]; linarith
      · rw [div_mul_eq_mul_div, div_le_iff₀ hπ]; linarith
    let φ : ℝ → Icc (-1 : ℝ) 1 := fun t => ⟨2 / Real.pi * Real.arctan t, hφm t⟩
    have hφc : Continuous φ :=
      Continuous.subtype_mk (continuous_const.mul Real.continuous_arctan) _
    have hφi : Function.Injective φ := fun s t hst => by
      have h1 : 2 / Real.pi * Real.arctan s = 2 / Real.pi * Real.arctan t :=
        congrArg Subtype.val hst
      exact Real.arctan_injective (mul_left_cancel₀ (by positivity) h1)
    let c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M := fun p => C (p.1, φ p.2)
    have hc : Continuous c := C.continuous.comp (continuous_fst.prodMk (hφc.comp continuous_snd))
    have hinj : Function.Injective c := fun p q hpq => by
      have h1 : (p.1, φ p.2) = (q.1, φ q.2) := hC.injective hpq
      exact Prod.ext (Prod.mk.inj h1).1 (hφi (Prod.mk.inj h1).2)
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    have hN : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ,
        ∃ ψ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)
          (EuclideanSpace ℝ (Fin 2) × ℝ), p ∈ ψ.source := fun p =>
      ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) p.1).prod (OpenPartialHomeomorph.refl ℝ),
        ⟨mem_chart_source _ _, mem_univ _⟩⟩
    have hopen : IsOpenMap c :=
      Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 2) × ℝ)
        (F := EuclideanSpace ℝ (Fin 3)) (by simp) (𝓡∂ 3).continuous (𝓡∂ 3).injective hN hM hc hinj
    obtain ⟨f, hf, -, hfS⟩ := h c (.of_continuous_injective_isOpenMap hc hinj hopen)
    have hr : (range fun x => c (x, 0)) = range e := by
      have h0 : φ 0 = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext (by simp [φ])
      congr 1
      ext x
      change C (x, φ 0) = e x
      rw [h0, hCe]
    obtain ⟨B, hB, -, hBe⟩ := hf.exists_extension_of_image_sphere_eq he (hfS.trans hr)
    exact ⟨⟨B, hB.continuous⟩, hB, hBe⟩
  · intro h c hc
    have he : IsEmbedding fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => c (x, 0) :=
      hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
    obtain ⟨B, hB, hBe⟩ := h ⟨fun x => c (x, 0), he.continuous⟩ he
      ⟨⟨fun p => c (p.1, p.2), hc.continuous.comp (by fun_prop)⟩,
        hc.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal), fun x => rfl⟩
    refine ⟨B, hB, Brouwer.isOpen_image_ball_of_continuous_of_injective rfl (𝓡∂ 3).continuous
      (𝓡∂ 3).injective hM hB.continuous hB.injective, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, (hBe _).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨inclusion sphere_subset_closedBall x, norm_eq_of_mem_sphere x, hBe x⟩

end Manifold3
