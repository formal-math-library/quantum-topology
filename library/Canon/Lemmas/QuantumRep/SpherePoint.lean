/-
The operator space of the sphere with one marked point is spanned by the empty link.
-/
import Canon.Lemmas.QuantumRep.Plane
import Canon.Lemmas.QuantumRep.Induced
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.DiscType

/-!
# The operator space of the sphere with one marked point

The sphere without the pole `(0, 0, -1)` is a plane by stereographic projection, so its
thickening is `ℝ³`, whose skein module is spanned by the class of the empty link.  So that class
spans the operator space of the sphere with one marked point, at every parameter and every
colour: the spaces of the theory are lines or zero.

## Main results

* `QuantumRep.exists_diffeomorph_thickened_sphere_point`: the diffeomorphism with `ℝ³`.
* `QuantumRep.OperatorSpace.exists_smul_mk_empty_sphere_point`: the empty link spans.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

variable {x₀ : ↥(Surface.standard 0)}

/-- The sphere without the pole `(0, 0, -1)`, thickened, is diffeomorphic to `ℝ³` by an
orientation-preserving diffeomorphism, for every orientation of the sphere. -/
theorem exists_diffeomorph_thickened_sphere_point (o : Manifold.Orientation (𝓡 2) (Surface.standard 0))
    (hx : (x₀ : EuclideanSpace ℝ (Fin 3)) = Surface.point₃ 0 0 (-1)) :
    ∃ Φ : (punctured ({x₀} : Set (Surface.standard 0)) × ℝ) ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯
        EuclideanSpace ℝ (Fin 3),
      (Skein.thickenedOrientation (o.restrictOpens (punctured ({x₀} : Set (Surface.standard 0))))
        ).Preserves (Manifold.Orientation.euclidean 3) Φ := by
  set U := punctured ({x₀} : Set (Surface.standard 0)) with hU
  let q : U → EuclideanSpace ℝ (Fin 3) := fun u => (u : Surface.standard 0)
  have hq : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ q :=
    (Surface.contMDiff_standard_val 0).comp contMDiff_subtype_val
  have hsq : ∀ u : U, q u 0 ^ 2 + q u 1 ^ 2 + q u 2 ^ 2 = 1 := fun u =>
    Surface.mem_standard_zero.1 (u : Surface.standard 0).2
  have hne : ∀ u : U, 1 + q u 2 ≠ 0 := by
    intro u h
    have h2 : q u 2 = -1 := by linarith
    have h0 : q u 0 = 0 := by nlinarith [hsq u]
    have h1 : q u 1 = 0 := by nlinarith [hsq u]
    have hu := mem_punctured.1 u.2
    refine hu (subset_closure (mem_singleton_iff.2 (Subtype.ext ?_)))
    rw [hx]
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  let F : U × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    Surface.point₃ (q p.1 0 / (1 + q p.1 2)) (q p.1 1 / (1 + q p.1 2)) p.2
  have hqi : ∀ i, ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : U × ℝ => q p.1 i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contMDiff.comp
      (hq.comp contMDiff_fst)
  have hF : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ F := by
    have h : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : U × ℝ =>
        ![q p.1 0 / (1 + q p.1 2), q p.1 1 / (1 + q p.1 2), p.2] := by
      refine contMDiff_pi_space.2 fun i => ?_
      fin_cases i
      · exact (hqi 0).div₀ (contMDiff_const.add (hqi 2)) fun p => hne p.1
      · exact (hqi 1).div₀ (contMDiff_const.add (hqi 2)) fun p => hne p.1
      · exact contMDiff_snd
    exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm :
      (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).contMDiff.comp h
  let g₀ : EuclideanSpace ℝ (Fin 3) → Surface.standard 0 := fun y =>
    ⟨Surface.point₃ (2 * y 0 / (1 + (y 0 ^ 2 + y 1 ^ 2))) (2 * y 1 / (1 + (y 0 ^ 2 + y 1 ^ 2)))
        ((1 - (y 0 ^ 2 + y 1 ^ 2)) / (1 + (y 0 ^ 2 + y 1 ^ 2))),
      Surface.point₃_mem_standard_zero (by
        have : (1 + (y 0 ^ 2 + y 1 ^ 2)) ≠ 0 := by positivity
        field_simp
        ring)⟩
  have hg₀ : ContMDiff (𝓡 3) (𝓡 2) ∞ g₀ := by
    refine Surface.contMDiff_standard_of_comp_val 0 (contMDiff_iff_contDiff.2 ?_)
    rw [contDiff_piLp]
    have hy : ∀ i, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => y i := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
    have hs := ((hy 0).pow 2).add ((hy 1).pow 2)
    have hd : ∀ y : EuclideanSpace ℝ (Fin 3), (1 + (y 0 ^ 2 + y 1 ^ 2)) ≠ 0 := fun y => by
      positivity
    intro i
    fin_cases i
    · exact (contDiff_const.mul (hy 0)).div (contDiff_const.add hs) hd
    · exact (contDiff_const.mul (hy 1)).div (contDiff_const.add hs) hd
    · exact (contDiff_const.sub hs).div (contDiff_const.add hs) hd
  have hg₀mem : ∀ y, g₀ y ∈ U := by
    intro y
    rw [hU, mem_punctured, closure_singleton, mem_singleton_iff]
    intro h
    have h2 := congrArg (fun p : Surface.standard 0 => (p : EuclideanSpace ℝ (Fin 3)) 2) h
    simp only [g₀, hx, Surface.point₃_two] at h2
    rw [div_eq_iff (by positivity)] at h2
    linarith
  let G : EuclideanSpace ℝ (Fin 3) → U × ℝ := fun y => (⟨g₀ y, hg₀mem y⟩, y 2)
  have hG : ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ G :=
    ((ContMDiff.subtypeVal_comp_iff U _).1 hg₀).prodMk
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contMDiff
  have hGF : ∀ p, G (F p) = p := by
    rintro ⟨u, t⟩
    have h := hne u
    have hs := hsq u
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) rfl
    change _ = q u
    rw [← Surface.point₃_eta (q u)]
    have key : (q u 0 / (1 + q u 2)) ^ 2 + (q u 1 / (1 + q u 2)) ^ 2 =
        (1 - q u 2) / (1 + q u 2) := by
      field_simp
      linear_combination hs
    simp only [G, g₀, F, Surface.point₃_zero, Surface.point₃_one, key]
    congr 1 <;>
    · field_simp
      ring_nf
  have hFG : ∀ y, F (G y) = y := by
    intro y
    rw [← Surface.point₃_eta y]
    simp only [G, g₀, F, q, Surface.point₃_zero, Surface.point₃_one, Surface.point₃_two]
    have : (1 + (y 0 ^ 2 + y 1 ^ 2)) ≠ 0 := by positivity
    congr 1 <;>
    · field_simp
      ring
  have : PreconnectedSpace (U × ℝ) :=
    DenseRange.preconnectedSpace (Surjective.denseRange fun p => ⟨F p, hGF p⟩) hG.continuous
  have hbij : ∀ p, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) F p) := fun p =>
    bijective_mfderiv_of_leftInverse (g := G) hGF
      (by simp [Module.finrank_prod])
      (hF.mdifferentiableAt (by simp)) (hG.mdifferentiableAt (by simp))
  rcases preserves_or_preserves_neg
    (Skein.thickenedOrientation (o.restrictOpens U)) hF hbij with h | h
  · exact ⟨{ toFun := F, invFun := G, left_inv := hGF, right_inv := hFG,
             contMDiff_toFun := hF, contMDiff_invFun := hG }, h⟩
  · have hneg : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun v : EuclideanSpace ℝ (Fin 3) => -v) :=
      contDiff_neg.contMDiff
    refine ⟨{ toFun := fun p => -F p, invFun := fun y => G (-y),
              left_inv := fun p => by simp [hGF], right_inv := fun y => by simp [hFG],
              contMDiff_toFun := hneg.comp hF, contMDiff_invFun := hG.comp hneg }, fun x => ?_⟩
    change (Skein.thickenedOrientation (o.restrictOpens U)).PreservesAt
      (Manifold.Orientation.euclidean 3) ((fun v : EuclideanSpace ℝ (Fin 3) => -v) ∘ F) x
    exact Manifold.Orientation.PreservesAt.comp (preserves_neg_euclidean_three (F x)) (h x)
      (hneg.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))

/-- **The empty link spans the operator space of the sphere with one marked point**, at every
parameter and for every colour of the point, as the thickened punctured sphere is `ℝ³`. -/
theorem OperatorSpace.exists_smul_mk_empty_sphere_point
    (o : Manifold.Orientation (𝓡 2) (Surface.standard 0))
    (hx : (x₀ : EuclideanSpace ℝ (Fin 3)) = Surface.point₃ 0 0 (-1)) (A : ℂˣ)
    (c : ConnectedComponents ((𝓡 2).boundary (Surface.standard 0)) → ℕ)
    (d : Surface.standard 0 → ℕ)
    (w : OperatorSpace o ({x₀} : Set (Surface.standard 0)) A c d) :
    ∃ a : ℂ, a • OperatorSpace.mk o ({x₀} : Set (Surface.standard 0)) A c d ∅ = w := by
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_thickened_sphere_point o hx
  set o₃ := Skein.thickenedOrientation
    (o.restrictOpens (punctured ({x₀} : Set (Surface.standard 0))))
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (relations o₃ A c d) w
  let e := (Skein.SkeinModule.mapEquiv (R := ℂ) (A := A) Φ hΦ).trans
    (Skein.SkeinModule.bracketEquiv A)
  have he : e (Skein.SkeinModule.mk o₃ ℂ A ∅) = 1 := by
    rw [LinearEquiv.trans_apply]
    change Skein.SkeinModule.bracketEquiv A
      (Skein.SkeinModule.map o₃ _ ℂ A Φ (Skein.SkeinModule.mk o₃ ℂ A ∅)) = 1
    rw [Skein.SkeinModule.map_mk Φ.contMDiff Φ.injective hΦ, Skein.FramedLink.map_empty,
      Skein.SkeinModule.bracketEquiv_mk, Skein.FramedLink.bracket_empty]
  refine ⟨e y, ?_⟩
  have h : e y • Skein.SkeinModule.mk o₃ ℂ A ∅ = y :=
    e.injective (by rw [map_smul, he, smul_eq_mul, mul_one])
  exact congrArg (Submodule.Quotient.mk (p := relations o₃ A c d)) h

end QuantumRep
