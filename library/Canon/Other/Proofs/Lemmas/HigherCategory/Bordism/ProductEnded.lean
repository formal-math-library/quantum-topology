import Canon.Other.Proofs.HigherCategory.Bordism.PBord
import Canon.Other.Proofs.TQFT.UnorientedBordism
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Embeddings of bordisms with product ends

A compact bordism in `ℝ^∞ × ℝ` between two times whose image is a product near both times can be
continued by the two products. A smooth map is made injective and immersive by writing a weight,
and the weight times an embedding, into fresh coordinates: where the weight vanishes nothing
changes, so families of such maps may be interpolated freely away from the ends.

## Main definitions

* `Canon.Bordism.IsImmersedIn`: smooth with injective differential in `ℝ^R × ℝ`.
* `Canon.Bordism.IsProductEnded`, `Canon.Bordism.IsStraight`: product ends, and product ends
  along the collars.
* `Canon.Bordism.IsSmoothFamily`: families smooth in the parameter and the point.
* `Canon.Bordism.extendedImage`: the image continued by products.
* `Canon.Bordism.freshPerturb`: a map with further data in fresh coordinates.

## Main results

* `Canon.Bordism.injective_freshPerturb`, `Canon.Bordism.isImmersedIn_freshPerturb`.
* `Canon.Bordism.IsImmersedIn.mono`: more coordinates may be allowed.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

open Canon.Manifold (halfLineCoord)

variable {d : ℕ} {M N : ClosedManifold d} (W : UnorientedBordism M N)

/-- The first `R` coordinates of a point of `ℝ^∞ × ℝ`. -/
def truncate (R : ℕ) (q : (ℕ → ℝ) × ℝ) : (Fin R → ℝ) × ℝ := (fun j ↦ q.1 j, q.2)

/-- The map lies in `ℝ^R × ℝ` and is there smooth with injective differential. -/
structure IsImmersedIn (R : ℕ) (ι : W.carrier → (ℕ → ℝ) × ℝ) : Prop where
  eq_zero : ∀ w j, R ≤ j → (ι w).1 j = 0
  contMDiff : ContMDiff (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞ (truncate R ∘ ι)
  injective_mfderiv : ∀ w,
    Injective (mfderiv (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) (truncate R ∘ ι) w)

/-- `ι` embeds `W` between the times `c₀` and `c₁`, its boundary parametrised by `e₀` and `e₁`,
and its image is, up to the width `η`, the product with time at both ends. -/
structure IsProductEnded (e₀ : M.carrier → ℕ → ℝ) (e₁ : N.carrier → ℕ → ℝ) (c₀ c₁ η : ℝ)
    (ι : W.carrier → (ℕ → ℝ) × ℝ) : Prop where
  exists_immersed : ∃ R, IsImmersedIn W R ι
  injective : Injective ι
  pos : 0 < η
  separated : c₀ + η ≤ c₁ - η
  apply_in : ∀ x, ι (W.inCollar (x, 0)) = (e₀ x, c₀)
  apply_out : ∀ y, ι (W.outCollar (y, 0)) = (e₁ y, c₁)
  time_mem : ∀ w, (ι w).2 ∈ Icc c₀ c₁
  product_in : ∀ x, ∀ t ∈ Ico c₀ (c₀ + η), (e₀ x, t) ∈ range ι
  product_out : ∀ y, ∀ t ∈ Ioc (c₁ - η) c₁, (e₁ y, t) ∈ range ι
  slice_in : ∀ w, (ι w).2 < c₀ + η → (ι w).1 ∈ range e₀
  slice_out : ∀ w, c₁ - η < (ι w).2 → (ι w).1 ∈ range e₁

/-- A product-ended embedding along whose collars time moves with unit speed and the position
stays. -/
structure IsStraight (e₀ : M.carrier → ℕ → ℝ) (e₁ : N.carrier → ℕ → ℝ) (c₀ c₁ η : ℝ)
    (ι : W.carrier → (ℕ → ℝ) × ℝ) : Prop extends IsProductEnded W e₀ e₁ c₀ c₁ η ι where
  straight_in : ∀ p : M.Collar, halfLineCoord p.2 < η →
    ι (W.inCollar p) = (e₀ p.1, c₀ + halfLineCoord p.2)
  straight_out : ∀ p : N.Collar, halfLineCoord p.2 < η →
    ι (W.outCollar p) = (e₁ p.1, c₁ - halfLineCoord p.2)

/-- A family over `ℝ^l` of maps of `W` into one `ℝ^R × ℝ`, smooth in the parameter and the point
together. -/
def IsSmoothFamily {l : ℕ} (F : (Fin l → ℝ) → W.carrier → (ℕ → ℝ) × ℝ) : Prop :=
  ∃ R, (∀ s w j, R ≤ j → (F s w).1 j = 0) ∧
    ContMDiff (𝓘(ℝ, Fin l → ℝ).prod (collarModel d)) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞
      fun q : (Fin l → ℝ) × W.carrier ↦ truncate R (F q.1 q.2)

/-- The image of `ι` continued by the products of the ends with the earlier and the later
times. -/
def extendedImage (e₀ : M.carrier → ℕ → ℝ) (e₁ : N.carrier → ℕ → ℝ) (c₀ c₁ : ℝ)
    (ι : W.carrier → (ℕ → ℝ) × ℝ) : Set ((ℕ → ℝ) × ℝ) :=
  range ι ∪ range e₀ ×ˢ Iic c₀ ∪ range e₁ ×ˢ Ici c₁

variable {W}

/-- Further coordinates written after the first `R`. -/
def freshPerturb {α : Type*} (R : ℕ) (f : α → (ℕ → ℝ) × ℝ) (g : α → ℕ → ℝ) (a : α) :
    (ℕ → ℝ) × ℝ :=
  (fun j ↦ if j < R then (f a).1 j else g a (j - R), (f a).2)

/-- A weight, followed by the weight times `J`. -/
def weighted {α : Type*} (ρ : α → ℝ) (J : α → ℕ → ℝ) (a : α) : ℕ → ℝ
  | 0 => ρ a
  | j + 1 => ρ a * J a j

section

variable {R K : ℕ} {f : W.carrier → (ℕ → ℝ) × ℝ} {ρ : W.carrier → ℝ} {J : W.carrier → ℕ → ℝ}

/-- Where the weight vanishes nothing changes. -/
theorem freshPerturb_weighted_of_eq_zero (hf : ∀ w j, R ≤ j → (f w).1 j = 0) {w : W.carrier}
    (h : ρ w = 0) : freshPerturb R f (weighted ρ J) w = f w := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  by_cases hj : j < R
  · simp [freshPerturb, hj]
  · rw [hf w j (not_lt.1 hj)]
    simp only [freshPerturb, hj, if_false]
    rcases j - R with _ | i <;> simp [weighted, h]

theorem freshPerturb_weighted_eq_zero (hJ : ∀ w j, K ≤ j → J w j = 0) (w : W.carrier) {j : ℕ}
    (hj : R + (K + 1) ≤ j) : (freshPerturb R f (weighted ρ J) w).1 j = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, j - R = i + 1 := ⟨j - R - 1, by omega⟩
  simp [freshPerturb, show ¬ j < R by omega, hi, weighted, hJ w i (by omega)]

/-- The perturbed map is injective if `J` is and `f` is so where the weight vanishes. -/
theorem injective_freshPerturb (hJ : Injective J) (hf : ∀ w j, R ≤ j → (f w).1 j = 0)
    (hi : InjOn f {w | ρ w = 0}) : Injective (freshPerturb R f (weighted ρ J)) := by
  intro a b h
  have hc : ∀ i, weighted ρ J a i = weighted ρ J b i := fun i ↦ by
    simpa [freshPerturb] using congrFun (congrArg Prod.fst h) (R + i)
  have h0 : ρ a = ρ b := hc 0
  by_cases ha : ρ a = 0
  · rw [freshPerturb_weighted_of_eq_zero hf ha,
      freshPerturb_weighted_of_eq_zero hf (h0.symm.trans ha)] at h
    exact hi ha (h0.symm.trans ha) h
  · refine hJ (funext fun i ↦ mul_left_cancel₀ ha ?_)
    have := hc (i + 1)
    simp only [weighted, ← h0] at this
    exact this

/-- A map whose composite with a map differentiable at its value has injective differential has
injective differential. -/
theorem injective_mfderiv_of_comp {E F E' H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [TopologicalSpace X] [ChartedSpace H X]
    {h : X → E} {g : X → F} {φ : E → F} {w : X} (hh : MDifferentiableAt I 𝓘(ℝ, E) h w)
    (hφ : DifferentiableAt ℝ φ (h w)) (he : φ ∘ h =ᶠ[𝓝 w] g)
    (hg : Injective (mfderiv I 𝓘(ℝ, F) g w)) : Injective (mfderiv I 𝓘(ℝ, E) h w) := by
  have hc : mfderiv I 𝓘(ℝ, F) g w =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ (h w)).comp (mfderiv I 𝓘(ℝ, E) h w) :=
    he.mfderiv_eq.symm.trans (mfderiv_comp w hφ.mdifferentiableAt hh)
  rw [hc] at hg
  exact Injective.of_comp hg

/-- Composition with a local diffeomorphism does not change whether a differential is injective. -/
theorem injective_mfderiv_comp_iff {E E' F H H' A B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace A]
    [ChartedSpace H A] [TopologicalSpace B] [ChartedSpace H' B] {f : A → B} {g : B → F} {x : A}
    (hf : IsLocalDiffeomorphAt I I' ∞ f x) (hg : MDifferentiableAt I' 𝓘(ℝ, F) g (f x)) :
    Injective (mfderiv I 𝓘(ℝ, F) (g ∘ f) x) ↔ Injective (mfderiv I' 𝓘(ℝ, F) g (f x)) := by
  rw [mfderiv_comp x hg (hf.mdifferentiableAt (by simp))]
  exact Injective.of_comp_iff' _ (hf.mfderivToContinuousLinearEquiv (by simp)).bijective

/-- The perturbed map is an immersion if `J` is and `f` is one where the weight vanishes. -/
theorem isImmersedIn_freshPerturb
    (hfs : ContMDiff (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞ (truncate R ∘ f))
    (hJ : ∀ w j, K ≤ j → J w j = 0)
    (hJs : ContMDiff (collarModel d) 𝓘(ℝ, Fin K → ℝ) ∞ fun w (j : Fin K) ↦ J w j)
    (hρ : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ ρ)
    (hJd : ∀ w, Injective (mfderiv (collarModel d) 𝓘(ℝ, Fin K → ℝ) (fun w (j : Fin K) ↦ J w j) w))
    (hfd : ∀ w, ρ w = 0 →
      Injective (mfderiv (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) (truncate R ∘ f) w)) :
    IsImmersedIn W (R + (K + 1)) (freshPerturb R f (weighted ρ J)) := by
  set h := truncate (R + (K + 1)) ∘ freshPerturb R f (weighted ρ J)
  have h1 : ∀ w (i : Fin R), (h w).1 (Fin.castAdd (K + 1) i) = (f w).1 i := fun w i ↦ by
    simp [h, truncate, freshPerturb]
  have h2 : ∀ w, (h w).1 (Fin.natAdd R 0) = ρ w := fun w ↦ by
    simp [h, truncate, freshPerturb, weighted]
  have h3 : ∀ w (i : Fin K), (h w).1 (Fin.natAdd R i.succ) = ρ w * J w i := fun w i ↦ by
    simp [h, truncate, freshPerturb, weighted]
  have hs : ContMDiff (collarModel d) 𝓘(ℝ, (Fin (R + (K + 1)) → ℝ) × ℝ) ∞ h := by
    rw [contMDiff_prod_module_iff]
    refine ⟨contMDiff_pi_space.2 fun j ↦ ?_, (contMDiff_prod_module_iff _).1 hfs |>.2⟩
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa only [h1, comp_def, truncate] using
        contMDiff_pi_space.1 ((contMDiff_prod_module_iff _).1 hfs).1 i
    · refine Fin.cases ?_ (fun i ↦ ?_) i
      · simpa only [h2, comp_def] using hρ
      · exact (hρ.smul (contMDiff_pi_space.1 hJs i)).congr fun w ↦ h3 w i
  refine ⟨fun w j ↦ freshPerturb_weighted_eq_zero hJ w, hs, fun w ↦ ?_⟩
  have hh := (hs w).mdifferentiableAt (by simp)
  by_cases hw : ρ w = 0
  · exact injective_mfderiv_of_comp hh (g := truncate R ∘ f)
      (φ := fun x : (Fin (R + (K + 1)) → ℝ) × ℝ ↦ (fun i ↦ x.1 (Fin.castAdd (K + 1) i), x.2))
      (by fun_prop) (Eventually.of_forall fun v ↦ Prod.ext (funext (h1 v)) rfl) (hfd w hw)
  · refine injective_mfderiv_of_comp hh (g := fun w (j : Fin K) ↦ J w j)
      (φ := fun (x : (Fin (R + (K + 1)) → ℝ) × ℝ) (i : Fin K) ↦
        x.1 (Fin.natAdd R (Fin.succ i)) / x.1 (Fin.natAdd R 0)) ?_ ?_ (hJd w)
    · refine differentiableAt_pi.2 fun i ↦ ?_
      have hne : (h w).1 (Fin.natAdd R 0) ≠ 0 := by rw [h2]; exact hw
      simp only [div_eq_mul_inv]
      fun_prop (disch := assumption)
    · filter_upwards [hρ.continuous.continuousAt.eventually_ne hw] with v hv
      funext i
      show (h v).1 (Fin.natAdd R i.succ) / (h v).1 (Fin.natAdd R 0) = J v i
      rw [h2, h3, mul_div_cancel_left₀ _ hv]

/-- An immersion into `ℝ^R × ℝ` is one into any larger number of coordinates. -/
theorem IsImmersedIn.mono {ι : W.carrier → (ℕ → ℝ) × ℝ} {R' : ℕ} (h : IsImmersedIn W R ι)
    (hR : R ≤ R') : IsImmersedIn W R' ι := by
  have hs : ContMDiff (collarModel d) 𝓘(ℝ, (Fin R' → ℝ) × ℝ) ∞ (truncate R' ∘ ι) := by
    have h' := (contMDiff_prod_module_iff _).1 h.contMDiff
    refine (contMDiff_prod_module_iff _).2 ⟨contMDiff_pi_space.2 fun j ↦ ?_, h'.2⟩
    by_cases hj : (j : ℕ) < R
    · exact contMDiff_pi_space.1 h'.1 ⟨j, hj⟩
    · exact contMDiff_const.congr fun w ↦ h.eq_zero w j (not_lt.1 hj)
  exact ⟨fun w j hj ↦ h.eq_zero w j (hR.trans hj), hs, fun w ↦
    injective_mfderiv_of_comp ((hs w).mdifferentiableAt (by simp))
      (φ := fun x : (Fin R' → ℝ) × ℝ ↦ (fun i ↦ x.1 (Fin.castLE hR i), x.2))
      (by fun_prop) (Eventually.of_forall fun v ↦ rfl) (h.injective_mfderiv w)⟩

end

end Canon.Bordism
