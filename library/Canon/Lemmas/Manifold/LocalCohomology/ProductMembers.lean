/-
Closed forms on a product with zero periods if one factor is orthogonal to a family.
-/
import Canon.Lemmas.Manifold.LocalCohomology.ProductAnnihilator

/-!
# Products of members of two families

A closed form on a product of closed manifolds is a combination of products of members of two finite
families, up to an exact form, if its periods vanish as soon as one test form is orthogonal to its
family.

## Main definitions

* `Manifold.LocalCohomology.memberProduct`: the product of two members.

## Main results

* `Manifold.LocalCohomology.exists_sum_memberProduct_sub_mem_coboundariesOn`
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

open Classical in
/-- A bilinear form which vanishes if either argument is in the kernel of a map to finitely many
numbers is a combination of products of these numbers. -/
theorem exists_matrix_of_annihilators {Z W κ ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    [AddCommGroup W] [Module ℝ W] [Fintype κ] [Fintype ι] (α : Z →ₗ[ℝ] κ → ℝ)
    (β : W →ₗ[ℝ] ι → ℝ) (B : Z →ₗ[ℝ] W →ₗ[ℝ] ℝ) (h₁ : ∀ θ φ, α θ = 0 → B θ φ = 0)
    (h₂ : ∀ θ φ, β φ = 0 → B θ φ = 0) :
    ∃ c : κ → ι → ℝ, ∀ θ φ, B θ φ = ∑ k, ∑ l, c k l * (α θ k * β φ l) := by
  obtain ⟨S, hS⟩ := exists_pseudoInverse α
  obtain ⟨T, hT⟩ := exists_pseudoInverse β
  refine ⟨fun k l => B (S fun j => if k = j then 1 else 0) (T fun j => if l = j then 1 else 0),
    fun θ φ => ?_⟩
  have e₁ : B θ φ = B (S (α θ)) φ := by
    have h := h₁ (θ - S (α θ)) φ (by rw [map_sub, hS, sub_self])
    rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at h
  have e₂ : ∀ x, B x φ = B x (T (β φ)) := fun x => by
    have h := h₂ x (φ - T (β φ)) (by rw [map_sub, hT, sub_self])
    rwa [map_sub, sub_eq_zero] at h
  rw [e₁, show B (S (α θ)) φ = (B.flip φ ∘ₗ S) (α θ) from rfl, LinearMap.pi_apply_eq_sum_univ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (B.flip φ ∘ₗ S) (fun j => if k = j then 1 else 0) =
    B (S fun j => if k = j then 1 else 0) φ from rfl, e₂,
    show B (S fun j => if k = j then 1 else 0) (T (β φ)) =
      (B (S fun j => if k = j then 1 else 0) ∘ₗ T) (β φ) from rfl,
    LinearMap.pi_apply_eq_sum_univ, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [smul_eq_mul, LinearMap.comp_apply]
  ring

variable {a b : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin a)) X] [IsManifold (𝓡 a) ∞ X]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin b)) Y] [IsManifold (𝓡 b) ∞ Y]
  (oX : Orientation (𝓡 a) X) (oY : Orientation (𝓡 b) Y) {s : Set X} {t : Set Y}
  {κ ι : Type*} {da : κ → ℕ} {db : ι → ℕ}
  {α : ∀ k, (x : X) → TangentSpace (𝓡 a) x [⋀^Fin (da k)]→L[ℝ] ℝ}
  {β : ∀ l, (y : Y) → TangentSpace (𝓡 b) y [⋀^Fin (db l)]→L[ℝ] ℝ}

/-- The external product of a member of each family, zero unless it has degree `r`. -/
def memberProduct (α : ∀ k, (x : X) → TangentSpace (𝓡 a) x [⋀^Fin (da k)]→L[ℝ] ℝ)
    (β : ∀ l, (y : Y) → TangentSpace (𝓡 b) y [⋀^Fin (db l)]→L[ℝ] ℝ) (r : ℕ) (k : κ) (l : ι) :
    (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin r]→L[ℝ] ℝ :=
  if h : da k + db l = r then castForm h (externalWedge (α k) (β l)) else 0

/-- The periods of such a product. -/
theorem pairing_memberProduct (hα : ∀ k, α k ∈ supportedCocycles (a := a) s (da k))
    (hβ : ∀ l, β l ∈ supportedCocycles (a := b) t (db l)) {r i j : ℕ} (hd : r + (i + j) = a + b)
    {θ : (x : X) → TangentSpace (𝓡 a) x [⋀^Fin i]→L[ℝ] ℝ} (hθ : θ ∈ supportedCocycles (a := a) s i)
    {φ : (y : Y) → TangentSpace (𝓡 b) y [⋀^Fin j]→L[ℝ] ℝ}
    (hφ : φ ∈ supportedCocycles (a := b) t j) (k : κ) (l : ι) :
    pairing (oX.prod oY) (memberProduct α β r k l) (externalWedge θ φ) =
      (-1 : ℝ) ^ (db l * i) * (pairing oX (α k) θ * pairing oY (β l) φ) := by
  have hd' := hd.trans (finrank_prod_euclideanSpace (a := a) (b := b)).symm
  have hX : ∀ {m : ℕ} {θ : (x : X) → TangentSpace (𝓡 a) x [⋀^Fin m]→L[ℝ] ℝ},
      θ ∈ supportedCocycles (a := a) s m → IsSmoothForm (𝓡 a) θ := fun h =>
    isSmoothForm_of_forall_contDiffWithinAt fun x => (h.1.1 x (mem_univ x)).1
  have hY : ∀ {m : ℕ} {φ : (y : Y) → TangentSpace (𝓡 b) y [⋀^Fin m]→L[ℝ] ℝ},
      φ ∈ supportedCocycles (a := b) t m → IsSmoothForm (𝓡 b) φ := fun h =>
    isSmoothForm_of_forall_contDiffWithinAt fun y => (h.1.1 y (mem_univ y)).1
  by_cases h : da k + db l = r
  · rw [memberProduct, dif_pos h, pairing, wedgeForms_castForm_left, integral_castForm]
    change pairing (oX.prod oY) (externalWedge (α k) (β l)) (externalWedge θ φ) = _
    by_cases hk : da k + i = a
    · exact pairing_externalWedge oX oY (by simp; omega) (by simp; omega)
        (WedgeAlgebra.isSmoothForm_wedgeForms (hX (hα k)) (hX hθ)).continuousInCharts
        (WedgeAlgebra.isSmoothForm_wedgeForms (hY (hβ l)) (hY hφ)).continuousInCharts
    · rw [pairing_externalWedge_eq_zero oX oY (by simp; omega) (by simp; omega),
        show pairing oX (α k) θ = 0 by rw [pairing, integral, dif_neg (by simp; omega)],
        zero_mul, mul_zero]
  · rw [memberProduct, dif_neg h,
      ← zero_smul ℝ (0 : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin r]→L[ℝ] ℝ),
      pairing_smul_left _ hd', zero_smul]
    by_cases hk : da k + i = a
    · rw [show pairing oY (β l) φ = 0 by rw [pairing, integral, dif_neg (by simp; omega)],
        mul_zero, mul_zero]
    · rw [show pairing oX (α k) θ = 0 by rw [pairing, integral, dif_neg (by simp; omega)],
        zero_mul, mul_zero]

open Classical in
/-- **Closed forms with zero periods if one factor is orthogonal to a family** are combinations of
products of the members, up to an exact form. -/
theorem exists_sum_memberProduct_sub_mem_coboundariesOn [Fintype κ] [Fintype ι] (hs : IsClopen s)
    (ht : IsClopen t) (hα : ∀ k, α k ∈ supportedCocycles (a := a) s (da k))
    (hβ : ∀ l, β l ∈ supportedCocycles (a := b) t (db l)) {r : ℕ}
    {η : (z : X × Y) → TangentSpace ((𝓡 a).prod (𝓡 b)) z [⋀^Fin r]→L[ℝ] ℝ}
    (hη : η ∈ cocyclesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted univ r)
    (hηst : ∀ z ∉ s ×ˢ t, η z = 0)
    (h₁ : ∀ i j, r + (i + j) = a + b →
      ∀ θ ∈ supportedCocycles (a := a) s i, (∀ k, pairing oX (α k) θ = 0) →
      ∀ φ ∈ supportedCocycles (a := b) t j, pairing (oX.prod oY) η (externalWedge θ φ) = 0)
    (h₂ : ∀ i j, r + (i + j) = a + b → ∀ θ ∈ supportedCocycles (a := a) s i,
      ∀ φ ∈ supportedCocycles (a := b) t j, (∀ l, pairing oY (β l) φ = 0) →
        pairing (oX.prod oY) η (externalWedge θ φ) = 0) :
    ∃ c : κ → ι → ℝ, η - ∑ x : κ × ι, c x.1 x.2 • memberProduct α β r x.1 x.2 ∈
      coboundariesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted univ r := by
  have hU : IsOpen (univ : Set (X × Y)) := isOpen_univ
  have hc : ∀ {i j : ℕ} {θ : (x : X) → TangentSpace (𝓡 a) x [⋀^Fin i]→L[ℝ] ℝ}
      {φ : (y : Y) → TangentSpace (𝓡 b) y [⋀^Fin j]→L[ℝ] ℝ},
      θ ∈ supportedCocycles (a := a) s i → φ ∈ supportedCocycles (a := b) t j →
      externalWedge θ φ ∈ compactFormsIn (I := (𝓡 a).prod (𝓡 b)) unrestricted univ (i + j) :=
    fun hθ hφ => externalWedge_mem_compactFormsIn_univ hθ hφ
  have hex : ∀ i j, ∃ c : κ → ι → ℝ, r + (i + j) = a + b →
      ∀ θ ∈ supportedCocycles (a := a) s i, ∀ φ ∈ supportedCocycles (a := b) t j,
        pairing (oX.prod oY) η (externalWedge θ φ) =
          ∑ k, ∑ l, c k l * (pairing oX (α k) θ * pairing oY (β l) φ) := fun i j => by
    by_cases hd : r + (i + j) = a + b
    swap
    · exact ⟨0, fun h => absurd h hd⟩
    have hd' := hd.trans (finrank_prod_euclideanSpace (a := a) (b := b)).symm
    let Bv : supportedCocycles (a := a) s i →ₗ[ℝ] supportedCocycles (a := b) t j →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun θ φ => pairing (oX.prod oY) η (externalWedge θ.1 φ.1))
      (fun θ θ' φ => by
        show pairing _ η (externalWedge (θ.1 + θ'.1) φ.1) = _
        rw [externalWedge_add_left]
        exact pairing_add_right _ hd' hU hη.1 (hc θ.2 φ.2) (hc θ'.2 φ.2))
      (fun c θ φ => by
        show pairing _ η (externalWedge (c • θ.1) φ.1) = _
        rw [externalWedge_smul_left]
        exact pairing_smul_right _ hd' c η _)
      (fun θ φ φ' => by
        show pairing _ η (externalWedge θ.1 (φ.1 + φ'.1)) = _
        rw [externalWedge_add_right]
        exact pairing_add_right _ hd' hU hη.1 (hc θ.2 φ.2) (hc θ.2 φ'.2))
      (fun c θ φ => by
        show pairing _ η (externalWedge θ.1 (c • φ.1)) = _
        rw [externalWedge_smul_right]
        exact pairing_smul_right _ hd' c η _)
    obtain ⟨c, hcB⟩ := exists_matrix_of_annihilators (pairingFamily oX hα i) (pairingFamily oY hβ j)
      Bv (fun θ φ hθ => h₁ i j hd θ.1 θ.2 (congrFun hθ) φ.1 φ.2)
      fun θ φ hφ => h₂ i j hd θ.1 θ.2 φ.1 φ.2 (congrFun hφ)
    exact ⟨c, fun _ θ hθ φ hφ => hcB ⟨θ, hθ⟩ ⟨φ, hφ⟩⟩
  choose C hC using hex
  set c : κ → ι → ℝ := fun k l => (-1 : ℝ) ^ (db l * (a - da k)) * C (a - da k) (b - db l) k l
  have hmem : ∀ x : κ × ι, c x.1 x.2 • memberProduct α β r x.1 x.2 ∈
      cocyclesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted univ r ∧
        ∀ z ∉ s ×ˢ t, (c x.1 x.2 • memberProduct α β r x.1 x.2) z = 0 := fun x => by
    by_cases h : da x.1 + db x.2 = r
    · obtain ⟨h1, h2⟩ := externalWedge_supported h (hα x.1) (hβ x.2)
      rw [memberProduct, dif_pos h]
      exact ⟨Submodule.smul_mem _ _ h1, fun z hz => by rw [Pi.smul_apply, h2 z hz, smul_zero]⟩
    · rw [memberProduct, dif_neg h, smul_zero]
      exact ⟨Submodule.zero_mem _, fun _ _ => rfl⟩
  set R := ∑ x : κ × ι, c x.1 x.2 • memberProduct α β r x.1 x.2 with hR
  have hRc : R ∈ cocyclesOn (I := (𝓡 a).prod (𝓡 b)) unrestricted univ r :=
    Submodule.sum_mem _ fun x _ => (hmem x).1
  have hRst : ∀ z ∉ s ×ˢ t, R z = 0 := fun z hz => by
    rw [hR, Finset.sum_apply]
    exact Finset.sum_eq_zero fun x _ => (hmem x).2 z hz
  refine ⟨c, ?_⟩
  have h := indicator_mem_coboundariesOn_of_periods_eq_zero oX oY hs ht
    (Submodule.sub_mem _ hη hRc) fun i j hd θ hθ hθs φ hφ hφt => by
    have hd' := hd.trans (finrank_prod_euclideanSpace (a := a) (b := b)).symm
    have hθφ := hc (i := i) (j := j) ⟨hθ, hθs⟩ ⟨hφ, hφt⟩
    rw [pairing_sub_left _ hd' hU hη.1 hRc.1 hθφ, hR, pairing_finsetSum_left oX oY hd isOpen_univ _
      (fun x _ => by rw [univ_prod_univ]; exact (hmem x).1) (by rw [univ_prod_univ]; exact hθφ),
      hC i j hd θ ⟨hθ, hθs⟩ φ ⟨hφ, hφt⟩, sub_eq_zero, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [pairing_smul_left _ hd', pairing_memberProduct oX oY hα hβ hd ⟨hθ, hθs⟩ ⟨hφ, hφt⟩,
      smul_eq_mul]
    by_cases hk : da k + i = a
    swap
    · rw [show pairing oX (α k) θ = 0 by rw [pairing, integral, dif_neg (by simp; omega)]]
      simp
    by_cases hl : db l + j = b
    swap
    · rw [show pairing oY (β l) φ = 0 by rw [pairing, integral, dif_neg (by simp; omega)]]
      simp
    have hi : a - da k = i := by omega
    have hj : b - db l = j := by omega
    have h1 : ((-1 : ℝ) ^ (db l * i)) * (-1) ^ (db l * i) = 1 := by rw [← mul_pow]; simp
    simp only [c, hi, hj]
    linear_combination (-(C i j k l * (pairing oX (α k) θ * pairing oY (β l) φ))) * h1
  have he : (fun z => if z ∈ s ×ˢ t then (η - R) z else 0) = η - R := funext fun z => by
    by_cases hz : z ∈ s ×ˢ t
    · exact if_pos hz
    · rw [if_neg hz, Pi.sub_apply, hηst z hz, hRst z hz, sub_zero]
  rwa [he] at h

end Manifold.LocalCohomology
