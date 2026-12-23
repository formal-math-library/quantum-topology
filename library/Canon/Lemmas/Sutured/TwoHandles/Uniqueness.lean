/-
Sutured manifolds defined by one diagram are homeomorphic.
-/
import Canon.Lemmas.HandleAttachment.Homeomorph
import Canon.Lemmas.Surface.AttachingAnnuli
import Canon.Lemmas.Sutured.TwoHandles.Basic
import Canon.Lemmas.TopManifold.Boundary

/-!
# Uniqueness of the manifold of a diagram

Two sutured manifolds that are products of the same surface with two-handles along the same circles
are homeomorphic.  The attaching regions may differ: annuli with the same cores are isotopic in the
surface, and the isotopies are laid in the outer thirds of the product.

## Main results

* `Sutured.HandleDecomposition.exists_homeomorph`
-/

open Metric Set Topology Published2
open scoped ContDiff Manifold unitInterval

noncomputable section

namespace Sutured

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- Two isotopies of the surface, laid in the outer thirds of the product. -/
private theorem exists_isotopy_product [CompactSpace S] [T2Space S] {h₀ h₁ : I → S ≃ₜ S}
    (hc₀ : Continuous fun p : I × S => h₀ p.1 p.2) (hc₁ : Continuous fun p : I × S => h₁ p.1 p.2)
    (h₀0 : h₀ 0 = .refl S) (h₁0 : h₁ 0 = .refl S) :
    ∃ Θ : S × I ≃ₜ S × I, (∀ x, Θ (x, 0) = (h₀ 1 x, 0)) ∧ (∀ x, Θ (x, 1) = (h₁ 1 x, 1)) ∧
      (∀ p, (Θ p).2 = p.2) ∧ (∀ p, (Θ p).1 ∈ (𝓡∂ 2).boundary S ↔ p.1 ∈ (𝓡∂ 2).boundary S) ∧
      ∀ p : S × I, (p.2 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3) → Θ p = p := by
  let u : I → I := fun t => projIcc 0 1 zero_le_one (1 - 3 * t)
  let v : I → I := fun t => projIcc 0 1 zero_le_one (3 * t - 2)
  let e : S × I ≃ S × I :=
    { toFun := fun p => (h₁ (v p.2) (h₀ (u p.2) p.1), p.2)
      invFun := fun p => ((h₀ (u p.2)).symm ((h₁ (v p.2)).symm p.1), p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hu : Continuous u := continuous_projIcc.comp (by fun_prop)
  have hv : Continuous v := continuous_projIcc.comp (by fun_prop)
  have he : Continuous e := by
    have h1 : Continuous fun p : S × I => h₀ (u p.2) p.1 :=
      hc₀.comp ((hu.comp continuous_snd).prodMk continuous_fst)
    exact (hc₁.comp ((hv.comp continuous_snd).prodMk h1)).prodMk continuous_snd
  have hu0 : ∀ t : I, (1 / 3 : ℝ) ≤ t → u t = 0 := fun t ht =>
    projIcc_of_le_left _ (by linarith)
  have hv0 : ∀ t : I, (t : ℝ) ≤ 2 / 3 → v t = 0 := fun t ht => projIcc_of_le_left _ (by linarith)
  have hb : ∀ (g : S ≃ₜ S) (x : S), g x ∈ (𝓡∂ 2).boundary S ↔ x ∈ (𝓡∂ 2).boundary S := fun g x => by
    rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.image_boundary (n := 2) g,
      g.injective.mem_set_image, TopManifold.image_boundary]
  have hmid : ∀ p : S × I, (p.2 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3) → e p = p := fun p hp => by
    simp [e, hu0 _ hp.1, hv0 _ hp.2, h₀0, h₁0]
  refine ⟨he.homeoOfEquivCompactToT2, fun x => ?_, fun x => ?_, fun p => rfl, fun p => ?_, hmid⟩
  · have h1 : u 0 = 1 := projIcc_of_right_le _ (by simp)
    have h2 : v 0 = 0 := hv0 0 (by norm_num)
    show e (x, 0) = _
    simp [e, h1, h2, h₁0]
  · have h1 : u 1 = 0 := hu0 1 (by norm_num)
    have h2 : v 1 = 1 := projIcc_of_right_le _ (by norm_num)
    show e (x, 1) = _
    simp [e, h1, h2, h₀0]
  · exact (hb _ _).trans (hb _ _)

variable [IsManifold (𝓡∂ 2) ∞ S] {m n : ℕ} {oS : Manifold.Orientation (𝓡∂ 2) S}
  {α : Fin m → Circle → S} {β : Fin n → Circle → S}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace HandleDecomposition

/-- The attaching regions at one end are disjoint. -/
private theorem disjoint_range (P : HandleDecomposition γ oS α β) {l : ℕ} {k : Fin l → Fin (m + n)}
    (hk : Function.Injective k) {φ : Fin l → AttachingRegion → S} {s : I}
    (h : ∀ i p, Fin.append (fun i p => (P.lowerTube i p, (0 : I))) (fun j p => (P.upperTube j p, 1))
      (k i) p = (φ i p, s)) :
    Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)) := by
  intro i j hij
  refine disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  refine disjoint_iff_forall_ne.1 (P.isAttachment.disjoint (hk.ne hij)) ⟨_, rfl⟩ ⟨_, rfl⟩
    ((P.isAttachment.glue _ p.1 p.2).trans (Eq.trans ?_ (P.isAttachment.glue _ q.1 q.2).symm))
  rw [h, h, Prod.mk.eta, Prod.mk.eta, hq]

variable [T2Space S] [CompactSpace S]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ' : SuturedManifold o'}

/-- **Two sutured manifolds defined by one diagram are homeomorphic.**  The homeomorphism carries
the parts of the boundary onto each other and is the identity of the products near the middle. -/
theorem exists_homeomorph (P : HandleDecomposition γ oS α β)
    (P' : HandleDecomposition γ' oS α β) :
    ∃ F : M ≃ₜ M', F '' γ.annuli = γ'.annuli ∧ F '' γ.rPlus = γ'.rPlus ∧
      F '' γ.rMinus = γ'.rMinus ∧ ∀ x ∈ (𝓡∂ 2).interior S, ∃ t ∈ Ioo (0 : I) 1,
        ∀ᶠ p in 𝓝 (x, t), F (P.product p) = P'.product p := by
  have hk₀ := Fin.castAdd_injective m n
  have hk₁ := Fin.natAdd_injective n m
  obtain ⟨h₀, e₀, f₀, hc₀, h₀0, hf₀, hn₀⟩ := Surface.exists_isotopy_annuli oS
    (fun i => (P.isTube_lower i).isEmbedding) (fun i => (P.isTube_lower i).mem_interior)
    (P.disjoint_range hk₀ (s := 0) fun i p => by simp)
    (fun i => (P'.isTube_lower i).isEmbedding) (fun i => (P'.isTube_lower i).mem_interior)
    (P'.disjoint_range hk₀ (s := 0) fun i p => by simp)
    (by simp_rw [(P.isTube_lower _).core, (P'.isTube_lower _).core])
  obtain ⟨h₁, e₁, f₁, hc₁, h₁0, hf₁, hn₁⟩ := Surface.exists_isotopy_annuli oS
    (fun i => (P.isTube_upper i).isEmbedding) (fun i => (P.isTube_upper i).mem_interior)
    (P.disjoint_range hk₁ (s := 1) fun i p => by simp)
    (fun i => (P'.isTube_upper i).isEmbedding) (fun i => (P'.isTube_upper i).mem_interior)
    (P'.disjoint_range hk₁ (s := 1) fun i p => by simp)
    (by simp_rw [(P.isTube_upper _).core, (P'.isTube_upper _).core])
  obtain ⟨Θ, hΘ0, hΘ1, hΘs, hΘb, hΘm⟩ := exists_isotopy_product hc₀ hc₁ h₀0 h₁0
  have hl : ∀ i p, Θ (P.lowerTube i p, 0) = (P'.lowerTube (e₀ i) (f₀ i p), 0) := fun i p => by
    rw [hΘ0, hf₀]
  have hu : ∀ j p, Θ (P.upperTube j p, 1) = (P'.upperTube (e₁ j) (f₁ j p), 1) := fun j p => by
    rw [hΘ1, hf₁]
  let e : Fin (m + n) ≃ Fin (m + n) :=
    finSumFinEquiv.symm.trans ((e₀.sumCongr e₁).trans finSumFinEquiv)
  have he₀ : ∀ i, e (Fin.castAdd n i) = Fin.castAdd n (e₀ i) := fun i => by simp [e]
  have he₁ : ∀ j, e (Fin.natAdd m j) = Fin.natAdd m (e₁ j) := fun j => by simp [e]
  obtain ⟨Ψ, hΨ, hη⟩ := P.isAttachment.exists_homeomorph (by simp [← Module.finrank_eq_rank])
    P'.isAttachment Θ e (Fin.append f₀ f₁)
    (Fin.addCases (fun i => by simpa using hn₀ i) fun j => by simpa using hn₁ j)
    (Fin.addCases (fun i p => by rw [he₀]; simpa using hl i p)
      fun j p => by rw [he₁]; simpa using hu j p)
  have hset : ∀ A : Set (S × I), (∀ p, Θ p ∈ A ↔ p ∈ A) → Θ '' A = A := fun A hA => by
    conv_lhs => rw [← (ext hA : Θ ⁻¹' A = A)]
    exact image_preimage_eq A Θ.surjective
  refine ⟨Ψ, ?_, ?_, ?_, fun x _ => ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_, ?_⟩⟩
  · rw [P.annuli_eq, P'.annuli_eq, image_image]
    simp_rw [hΨ]
    rw [← image_image P'.product Θ, hset _ hΘb]
  · rw [P.rPlus_eq, P'.rPlus_eq]
    exact HandleAttachment.image_newBoundary Θ.injective hΨ
      (hset _ fun p => by rw [mem_ofPred_eq, hΘs, mem_ofPred_eq]) e₁ (fun j => (f₁ j).toEquiv) hn₁
      hu fun j => by simpa [he₁] using hη (Fin.natAdd m j)
  · rw [P.rMinus_eq, P'.rMinus_eq]
    exact HandleAttachment.image_newBoundary Θ.injective hΨ
      (hset _ fun p => by rw [mem_ofPred_eq, hΘs, mem_ofPred_eq]) e₀ (fun i => (f₀ i).toEquiv) hn₀
      hl fun i => by simpa [he₀] using hη (Fin.castAdd n i)
  · constructor <;> rw [← Subtype.coe_lt_coe] <;> norm_num
  · have h1 : Continuous fun p : S × I => (p.2 : ℝ) := by fun_prop
    filter_upwards [(isOpen_Ioo.preimage h1).mem_nhds
      (show ((1 / 2 : ℝ)) ∈ Ioo (1 / 3 : ℝ) (2 / 3) by norm_num)] with p hp
    rw [hΨ, hΘm p (Ioo_subset_Icc_self hp)]

end HandleDecomposition

end Sutured
