import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureDual
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureSplitting
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Defs
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Residue
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.FundamentalChain
import Canon.Other.Proofs.Manifold.BordismSignature

/-!
# The signature from values of the cup form on an extension

Let an extension `G` of a framed link have linking matrix `A` and suppose that the relative
classes of a four-manifold correspond to the vectors `d` with `A d` zero on the first link, the
cup form being `d ⬝ A d'`. Then the signature of the manifold is that of `G` less that of the
first link.

## Main results

* `Canon.hasSignature_sub_of_values`
* `Canon.Bordism.exists_isFundamentalCycle_filling`
-/

noncomputable section

open Module Set Matrix
open scoped Manifold

namespace Canon

open IntegralForm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]
  {o : ManifoldOrientation I W}

/-- If the relative classes are matched with the vectors that the linking matrix of an extension
carries to zero on the first link, and the cup form is the linking form, the signature is the
difference of the two signatures. -/
theorem hasSignature_sub_of_values {F G : SpatialFramedLink}
    {e : Fin F.numComponents ↪ Fin G.numComponents} (h : F.IsExtension G e)
    {c : singularChains W 4} (hc : IsFundamentalCycle o c)
    (Rel : relativeTwoCocycles (I.boundary W) → (Fin G.numComponents → ℝ) → Prop)
    (hex : ∀ α, ∃ d, (∀ i, ((G.linkingMatrix.map (Int.cast : ℤ → ℝ)).mulVec d) (e i) = 0) ∧
      Rel α d)
    (hex' : ∀ d, (∀ i, ((G.linkingMatrix.map (Int.cast : ℤ → ℝ)).mulVec d) (e i) = 0) →
      ∃ α, Rel α d)
    (hval : ∀ α β d d', Rel α d → Rel β d' → relativeCupForm (I.boundary W) c α β =
      d ⬝ᵥ (G.linkingMatrix.map (Int.cast : ℤ → ℝ)).mulVec d') :
    HasSignature o (signature G.linkingMatrix - signature F.linkingMatrix) := by
  classical
  set A := G.linkingMatrix.map (Int.cast : ℤ → ℝ)
  let s : Finset (Fin G.numComponents) := Finset.univ.map e
  let K := polarSubspace G.linkingMatrix s
  have hK : ∀ d, d ∈ K ↔ ∀ i, (A *ᵥ d) (e i) = 0 := fun d =>
    ⟨fun hd i => hd (e i) (Finset.mem_map_of_mem _ (Finset.mem_univ i)), fun hd l hl => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hl
      exact hd i⟩
  let Q := relativeCupForm (I.boundary W) c
  let b := Module.finBasis ℝ K
  choose f hf using fun k => hex' (b k).1 ((hK _).1 (b k).2)
  let Φ : K →ₗ[ℝ] relativeTwoCocycles (I.boundary W) := b.constr ℝ f
  let Aform : LinearMap.BilinForm ℝ (Fin G.numComponents → ℝ) := Matrix.toLinearMap₂' ℝ A
  have hA : ∀ x y, Aform x y = x ⬝ᵥ A *ᵥ y := fun x y => Matrix.toLinearMap₂'_apply' A x y
  have hleft : ∀ (x : K) β d', Rel β d' → Q (Φ x) β = x.1 ⬝ᵥ A *ᵥ d' := by
    intro x β d' hβ
    rw [← hA]
    refine LinearMap.congr_fun (b.ext (f₁ := (Q.flip β).comp Φ)
      (f₂ := (Aform.flip d').comp K.subtype) fun k => ?_) x
    show Q (Φ (b k)) β = Aform (b k).1 d'
    rw [b.constr_basis, hA]
    exact hval _ _ _ _ (hf k) hβ
  have hright : ∀ (x : K) β d', Rel β d' → Q β (Φ x) = d' ⬝ᵥ A *ᵥ x.1 := by
    intro x β d' hβ
    rw [← hA]
    refine LinearMap.congr_fun (b.ext (f₁ := (Q β).comp Φ)
      (f₂ := (Aform d').comp K.subtype) fun k => ?_) x
    show Q β (Φ (b k)) = Aform d' (b k).1
    rw [b.constr_basis, hA]
    exact hval _ _ _ _ hβ (hf k)
  have hboth : ∀ x : K, Q (Φ x) (Φ x) = x.1 ⬝ᵥ A *ᵥ x.1 := fun x => by
    conv_rhs => rw [← hA]
    refine LinearMap.congr_fun (b.ext (f₁ := (Q (Φ x)).comp Φ)
      (f₂ := (Aform x.1).comp K.subtype) fun k => ?_) x
    show Q (Φ x) (Φ (b k)) = Aform x.1 (b k).1
    rw [b.constr_basis, hA]
    exact hleft x _ _ (hf k)
  refine ⟨c, hc, LinearMap.range Φ, inferInstance, fun α => ?_, ?_⟩
  · obtain ⟨d, hd, hα⟩ := hex α
    refine ⟨Φ ⟨d, (hK d).2 hd⟩, LinearMap.mem_range_self _ _, fun β => ?_⟩
    obtain ⟨d', -, hβ⟩ := hex β
    constructor
    · show Q _ β = 0
      rw [map_sub, LinearMap.sub_apply, hleft _ _ _ hβ, sub_eq_zero]
      exact hval _ _ _ _ hα hβ
    · show Q β _ = 0
      rw [map_sub, hright _ _ _ hβ, sub_eq_zero]
      exact hval _ _ _ _ hβ hα
  · have hcomp : ((LinearMap.BilinMap.toQuadraticMap Q).restrict (LinearMap.range Φ)).comp
        Φ.rangeRestrict = (realForm G.linkingMatrix).restrict K := by
      ext x
      show Q (Φ x) (Φ x) = realForm G.linkingMatrix x.1
      rw [hboth, realForm_eq_dotProduct]
    have : FiniteDimensional ℝ (LinearMap.range Φ) := inferInstance
    have hs : Function.Surjective Φ.rangeRestrict := Φ.surjective_rangeRestrict
    have hp := QuadraticForm.sigPos_comp_of_surjective (V := K) (W := LinearMap.range Φ)
      ((LinearMap.BilinMap.toQuadraticMap Q).restrict (LinearMap.range Φ)) Φ.rangeRestrict hs
    have hn := QuadraticForm.sigNeg_comp_of_surjective (V := K) (W := LinearMap.range Φ)
      ((LinearMap.BilinMap.toQuadraticMap Q).restrict (LinearMap.range Φ)) Φ.rangeRestrict hs
    rw [hcomp] at hp hn
    have hsub : signature (G.linkingMatrix.submatrix (fun i : s => i.1) fun i => i.1) =
        signature F.linkingMatrix := by
      let π : Fin F.numComponents ≃ s := Equiv.ofBijective
        (fun i => ⟨e i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩)
        ⟨fun i j hij => e.injective (congrArg Subtype.val hij), fun ⟨l, hl⟩ => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hl
          exact ⟨i, rfl⟩⟩
      rw [← signature_submatrix_equiv π, submatrix_submatrix]
      exact congrArg signature (Matrix.ext fun i j => h.linkingMatrix_eq i j)
    rw [signature_eq_add_polar G.isSymm_linkingMatrix s, hsub, add_sub_cancel_left, formSignature,
      ← hp, ← hn]

/-- A filling has a fundamental cycle. -/
theorem Bordism.exists_isFundamentalCycle_filling {M : ClosedOrientedManifold 3}
    (W : Bordism M (ClosedOrientedManifold.empty 3)) :
    ∃ c : singularChains W.carrier 4, IsFundamentalCycle W.orientation c := by
  obtain ⟨zX, hX⟩ := Canon.exists_isFundamentalCycle (m := 2) (o := M.orientation)
  obtain ⟨zY, hY⟩ :=
    Canon.exists_isFundamentalCycle (m := 2) (o := (ClosedOrientedManifold.empty 3).orientation)
  obtain ⟨c, hc, -⟩ := W.exists_isFundamentalCycle_boundary_eq_zsmul hX hY
  exact ⟨c, hc⟩

end Canon
