import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.HandleExistence
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.HandleLinking
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LinkExteriorClasses
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SignatureReduction

/-!
# The signature of a filling from its middle handles

Let the lower level of the middle band be surgery on a framed link and let the attaching tubes of
the middle handles come from tubes in space that extend the link to `G`. A relative class of the
filling is matched with the numbers `d` on the components of `G` whose entries on the further
components are minus its values on the triangles across the cocores; the cup form is then
`d ⬝ G d'`, so the signature is that of `G` less that of the link.

## Main results

* `Canon.Bordism.MiddleHandles.hasSignature_sub`
-/

noncomputable section

open Set Filter Function Topology Matrix
open scoped Manifold ContDiff Real ComplexConjugate

namespace Canon

open BoxCochain

/-- The coboundary of a cochain which is zero on the edges in `A` is a cocycle relative to
`A`. -/
theorem coboundaryOne_mem_relativeTwoCocycles {X : Type} [TopologicalSpace X] {A : Set X}
    {β : SingularSimplex X 1 → ℝ} (hβ : ∀ e : SingularSimplex X 1, range e ⊆ A → β e = 0) :
    coboundaryOne β ∈ relativeTwoCocycles A := by
  refine ⟨fun τ => ?_, fun σ hσ => ?_⟩
  · have h := congrArg (evalChain β) (singularBoundary_boundary τ.toChain)
    simp only [singularBoundary_toChain, map_sum, map_zsmul, map_zero] at h
    simp only [coboundaryOne_eq_evalChain, singularBoundary_toChain, map_sum, map_zsmul]
    simpa [zsmul_eq_mul, Finset.mul_sum] using h
  · rw [coboundaryOne_eq_evalChain]
    exact evalChain_eq_zero_of_mem_chainsWithin hβ
      (singularBoundary_mem_chainsWithin (toChain_mem_chainsOf hσ))

namespace SpatialFramedLink

variable {F G : SpatialFramedLink} {N : ClosedOrientedManifold 3}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → N.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → N.carrier} {k : ℕ}
  {T : Fin k → Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {e : Fin F.numComponents ↪ Fin G.numComponents} {π' : Fin k → Fin G.numComponents}

/-- Vectors that the linking matrix carries to zero on the first link pair by the values on the
further components of one and of the matrix applied to the other. -/
theorem IsTubedExtension.dotProduct_eq_sum (h : IsTubedExtension F G e π' T)
    {d d' d'' : Fin G.numComponents → ℝ}
    (hd : ∀ i, ((G.linkingMatrix.map (Int.cast : ℤ → ℝ)).mulVec d) (e i) = 0)
    (hd'' : ∀ i, ((G.linkingMatrix.map (Int.cast : ℤ → ℝ)).mulVec d'') (e i) = 0)
    (heq : ∀ j, d'' (π' j) = d' (π' j)) :
    ∑ j, d (π' j) * ((G.linkingMatrix.map (Int.cast : ℤ → ℝ)).mulVec d'') (π' j) =
      d ⬝ᵥ (G.linkingMatrix.map (Int.cast : ℤ → ℝ)).mulVec d' := by
  set A := G.linkingMatrix.map (Int.cast : ℤ → ℝ) with hA
  have hsum : ∀ v : Fin G.numComponents → ℝ, (∀ i, v (e i) = 0) →
      ∑ j, v (π' j) = ∑ l, v l := fun v hv =>
    Fintype.sum_of_injective π' h.injective _ v (fun l hl => by
      obtain ⟨i, rfl⟩ := (h.cover l).2 fun ⟨j, hj⟩ => hl ⟨j, hj⟩
      exact hv i) fun j => rfl
  have hsymm : ∀ x y, x ⬝ᵥ A *ᵥ y = (A *ᵥ x) ⬝ᵥ y := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, ← transpose_map, G.isSymm_linkingMatrix.eq]
  rw [hsum (fun l => d l * (A *ᵥ d'') l) fun i => by simp [hd'' i]]
  show d ⬝ᵥ A *ᵥ d'' = _
  rw [hsymm, hsymm, dotProduct, dotProduct, ← hsum (fun l => (A *ᵥ d) l * d'' l) fun i => by
    simp [hd i], ← hsum (fun l => (A *ᵥ d) l * d' l) fun i => by simp [hd i]]
  simp only [heq]

/-- The values of a closed cochain off the cores, for tubes given in the manifold. -/
theorem IsTubedExtension.exists_values_of_eq (h : IsTubedExtension F G e π' T)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing N.orientation τ ψ σ) {θ : Fin k → Circle × ℂ → N.carrier}
    (hθ : θ = fun j p => ψ (toSphereThree (T j p))) (hl : IsFramedLinkTubes N.orientation θ)
    (μ lam : Fin k → C(Circle, ↥(⋃ j, coreCircle (θ j))ᶜ))
    (hμ : ∀ j z, (μ j z : N.carrier) = θ j (1, (z : ℂ)))
    (hlam : ∀ j z, (lam j z : N.carrier) = θ j (z, 1)) :
    (∀ u : SingularSimplex ↥(⋃ j, coreCircle (θ j))ᶜ 1 → ℝ, IsClosedOn u univ →
      ∃ d : Fin G.numComponents → ℝ,
        (∀ i, ((G.linkingMatrix.map (Int.cast : ℤ → ℝ)).mulVec d) (e i) = 0) ∧
          ∀ j, u (circleEdge (μ j)) = d (π' j) ∧
            u (circleEdge (lam j)) =
              ((G.linkingMatrix.map (Int.cast : ℤ → ℝ)).mulVec d) (π' j)) ∧
    ∀ d : Fin G.numComponents → ℝ,
      (∀ i, ((G.linkingMatrix.map (Int.cast : ℤ → ℝ)).mulVec d) (e i) = 0) →
      ∃ u : SingularSimplex ↥(⋃ j, coreCircle (θ j))ᶜ 1 → ℝ,
        IsClosedOn u univ ∧ ∀ j, u (circleEdge (μ j)) = d (π' j) := by
  subst hθ
  exact ⟨fun u hu => h.exists_values hτ g hl μ lam hμ hlam hu,
    fun d hd => h.exists_closed hτ g hl μ hμ hd⟩

end SpatialFramedLink

namespace Bordism.MiddleHandles

variable {M : ClosedOrientedManifold 3} {W : Bordism M (ClosedOrientedManifold.empty 3)}
  {N N' : ClosedOrientedManifold 3} {f : W.carrier → ℝ} {a b : ℝ} {ι : N.carrier → W.carrier}
  {ι' : N'.carrier → W.carrier}

/-- The signature of a filling is that of the extension by the attaching circles of the middle
handles less that of a link presenting the lower level. -/
theorem hasSignature_sub (H : W.MiddleHandles f a b ι ι') (hf : W.IsOrderedMorse f a b)
    (hι : W.IsRegularLevel f a ι) {F G : SpatialFramedLink}
    {e : Fin F.numComponents ↪ Fin G.numComponents} {π' : Fin H.count → Fin G.numComponents}
    {T : Fin H.count → Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
    {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → N.carrier}
    {σ : Fin F.numComponents → ℝ × ℂ → N.carrier}
    (hG : SpatialFramedLink.IsTubedExtension F G e π' T)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing N.orientation τ ψ σ)
    (hT : ∀ j p, H.tube j p = ψ (toSphereThree (T j p))) :
    HasSignature W.orientation
      (IntegralForm.signature G.linkingMatrix - IntegralForm.signature F.linkingMatrix) := by
  obtain ⟨l, h, hl, hcl, hch⟩ := H.exists_window hf
  choose τc w₀ hw₀ hτc hτn hτe using fun j => exists_coreTriangle hl j
  choose τ' hτ' hτb using fun j => exists_cocoreTriangle hl j
  have hτa : ∀ j i t, f (handleBox hl j ((τc j).face i t)) = a := fun j i t => by
    obtain ⟨z, r, -, -, e'⟩ := hτe j i t
    rw [e']
    exact hι.range_eq.subset (mem_range_self _)
  let μ : Fin H.count → C(Circle, ↥(⋃ i, coreCircle (H.tube i))ᶜ) := fun j =>
    ⟨fun z => ⟨H.tube j (1, (z : ℂ)),
      H.tube_notMem_circles j (p := (1, (z : ℂ))) z.coe_ne_zero⟩,
      ((H.continuous_tube j).comp (by fun_prop)).subtype_mk _⟩
  let lam : Fin H.count → C(Circle, ↥(⋃ i, coreCircle (H.tube i))ᶜ) := fun j =>
    ⟨fun z => ⟨H.tube j (z, 1), H.tube_notMem_circles j (p := (z, 1)) one_ne_zero⟩,
      ((H.continuous_tube j).comp (by fun_prop)).subtype_mk _⟩
  obtain ⟨hvalues, hclosed⟩ := hG.exists_values_of_eq hτ g
    (funext fun j => funext fun p => hT j p) H.gluing.link μ lam (fun j z => rfl) fun j z => rfl
  obtain ⟨c, hc⟩ := W.exists_isFundamentalCycle_filling
  set A := G.linkingMatrix.map (Int.cast : ℤ → ℝ)
  set Z := relativeTwoCocycles ((collarModel 3).boundary W.carrier)
  let Q := relativeCupForm ((collarModel 3).boundary W.carrier) c
  refine hasSignature_sub_of_values hG.isExtension hc
    (fun α d => (∀ i, (A *ᵥ d) (e i) = 0) ∧ ∃ y : Z,
      (∀ s : SingularSimplex W.carrier 2, range s ⊆ {x | f x ≤ a} → y.1 s = 0) ∧
      (∀ s : SingularSimplex W.carrier 2, range s ⊆ {x | b ≤ f x} → y.1 s = 0) ∧
      (∀ β, Q (α - y) β = 0 ∧ Q β (α - y) = 0) ∧
      ∀ j, y.1 ((handleBox hl j).comp (τ' j)) = -d (π' j))
    (fun α => ?_) (fun d hd => ?_) ?_
  · obtain ⟨β, hβA, hβ⟩ := hf.exists_sub_coboundary_eq_zero W α.2
    let y : Z := α - ⟨coboundaryOne β, coboundaryOne_mem_relativeTwoCocycles hβA⟩
    have hy : ∀ s : SingularSimplex W.carrier 2,
        range s ⊆ {x | f x ≤ a} ∨ range s ⊆ {x | b ≤ f x} → y.1 s = 0 := fun s hs => by
      simp [y, hβ s hs, coboundaryOne_eq_evalChain]
    obtain ⟨u, hu, huv⟩ := exists_exteriorCochain hl hf hι hcl hw₀ hτn hτe hτ' hτb μ lam
      (fun j z => rfl) (fun j z => rfl) y.2 (fun s hs => hy s (.inl hs)) fun s hs => hy s (.inr hs)
    obtain ⟨d, hd, hval⟩ := hvalues u hu
    refine ⟨d, hd, hd, y, fun s hs => hy s (.inl hs), fun s hs => hy s (.inr hs), fun b' => ?_,
      fun j => by rw [← (hval j).1, (huv j).1, neg_neg]⟩
    rw [show α - y = ⟨coboundaryOne β, coboundaryOne_mem_relativeTwoCocycles hβA⟩ from
      sub_sub_cancel _ _]
    exact cupEvaluation_eq_zero_of_coboundary (fun s => coboundaryOne_eq_evalChain β s) b'.2 hc.1
  · obtain ⟨u, hu, huv⟩ := hclosed d hd
    obtain ⟨y, hy, hya, hyb, hyv⟩ := exists_cocycle_of_exteriorCochain hl hf hτ' hτb μ
      (fun j z => rfl) hu
    exact ⟨⟨y, hy⟩, hd, ⟨y, hy⟩, hya, hyb, fun β => by simp, fun j =>
      (hyv j).trans (congrArg Neg.neg (huv j))⟩
  · rintro α β d d' ⟨hd, x, hxa, hxb, hαx, hxv⟩ ⟨-, y, hya, hyb, hβy, hyv⟩
    obtain ⟨u, hu, huv⟩ := exists_exteriorCochain hl hf hι hcl hw₀ hτn hτe hτ' hτb μ lam
      (fun j z => rfl) (fun j z => rfl) y.2 hya hyb
    obtain ⟨d'', hd'', hval⟩ := hvalues u hu
    have hred : Q α β = Q x y := by
      have h1 := (hαx β).1
      have h2 := (hβy x).2
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
      rw [map_sub, sub_eq_zero] at h2
      exact h1.trans h2
    show Q α β = _
    rw [hred, ← hG.dotProduct_eq_sum hd hd'' fun j => by
      rw [← (hval j).1, (huv j).1, hyv, neg_neg]]
    refine (cupEvaluation_eq_sum hl hf hcl hch hτc hτa hτ' hτb hc x.2 y.2 hxb hya).trans
      (Finset.sum_congr rfl fun j _ => ?_)
    rw [← (hval j).2, (huv j).2, hxv]
    ring

end Bordism.MiddleHandles

end Canon
