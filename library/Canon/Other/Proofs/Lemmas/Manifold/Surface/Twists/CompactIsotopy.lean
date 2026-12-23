import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Basic

/-!
# Isotopies to the identity supported inside a set

A map is isotopic to the identity inside a set `U` when it ends a smooth family of diffeomorphisms
that starts at the identity and moves no point outside one compact subset of `U`. Such maps
contain the identity and are closed under composition and inversion.

## Main definitions

* `IsIsotopicToIdIn I U h`: `h` is isotopic to the identity inside `U`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The last member of a smooth family of diffeomorphisms which starts at the identity and moves
no point outside a compact subset of `U`. -/
def IsIsotopicToIdIn (U : Set F) (h : F → F) : Prop :=
  ∃ Φ : ℝ → (F ≃ₘ⟮I, I⟯ F),
    ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × F => Φ p.1 p.2) ∧
    ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × F => (Φ p.1).symm p.2) ∧
    (∀ x, Φ 0 x = x) ∧ ⇑(Φ 1) = h ∧ ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ t, ∀ x ∉ K, Φ t x = x

variable {I}

/-- A map isotopic to the identity inside a set is isotopic to it with compact support. -/
theorem IsIsotopicToIdIn.isCompactlyIsotopicToId {U : Set F} {h : F → F}
    (hh : IsIsotopicToIdIn I U h) : IsCompactlyIsotopicToId I h := by
  obtain ⟨Φ, h₁, h₂, h₃, h₄, K, hK, -, h₅⟩ := hh
  exact ⟨Φ, h₁, h₂, h₃, h₄, K, hK, h₅⟩

/-- A map isotopic to the identity with compact support is so inside the whole space. -/
theorem IsCompactlyIsotopicToId.isIsotopicToIdIn_univ {h : F → F}
    (hh : IsCompactlyIsotopicToId I h) : IsIsotopicToIdIn I univ h := by
  obtain ⟨Φ, h₁, h₂, h₃, h₄, K, hK, h₅⟩ := hh
  exact ⟨Φ, h₁, h₂, h₃, h₄, K, hK, subset_univ K, h₅⟩

namespace IsIsotopicToIdIn

variable {U V : Set F} {g h : F → F}

/-- A larger set still contains the support. -/
theorem mono (hh : IsIsotopicToIdIn I U h) (hUV : U ⊆ V) : IsIsotopicToIdIn I V h := by
  obtain ⟨Φ, h₁, h₂, h₃, h₄, K, hK, hKU, h₅⟩ := hh
  exact ⟨Φ, h₁, h₂, h₃, h₄, K, hK, hKU.trans hUV, h₅⟩

/-- The identity is isotopic to the identity inside every set. -/
protected theorem id : IsIsotopicToIdIn I U (id : F → F) :=
  ⟨fun _ => Diffeomorph.refl I F ∞, contMDiff_snd, contMDiff_snd, fun _ => rfl, rfl, ∅,
    isCompact_empty, empty_subset U, fun _ _ _ => rfl⟩

/-- Composites of maps isotopic to the identity inside a set are so inside the set. -/
theorem comp (hg : IsIsotopicToIdIn I U g) (hh : IsIsotopicToIdIn I U h) :
    IsIsotopicToIdIn I U (g ∘ h) := by
  obtain ⟨Φ, hΦ, hΦ', hΦ0, rfl, K, hK, hKU, hΦK⟩ := hg
  obtain ⟨Ψ, hΨ, hΨ', hΨ0, rfl, L, hL, hLU, hΨL⟩ := hh
  refine ⟨fun t => (Ψ t).trans (Φ t), hΦ.comp (contMDiff_fst.prodMk hΨ),
    hΨ'.comp (contMDiff_fst.prodMk hΦ'), fun x => ?_, rfl, K ∪ L, hK.union hL,
    union_subset hKU hLU, fun t x hx => ?_⟩
  · change Φ 0 (Ψ 0 x) = x
    rw [hΨ0, hΦ0]
  · change Φ t (Ψ t x) = x
    rw [mem_union, not_or] at hx
    rw [hΨL t x hx.2, hΦK t x hx.1]

/-- The end of an isotopy inside a set has an inverse isotopic to the identity inside the set. -/
theorem exists_inverse (hh : IsIsotopicToIdIn I U h) :
    ∃ g, IsIsotopicToIdIn I U g ∧ LeftInverse g h ∧ RightInverse g h := by
  obtain ⟨Φ, hΦ, hΦ', hΦ0, rfl, K, hK, hKU, hΦK⟩ := hh
  refine ⟨(Φ 1).symm, ⟨fun t => (Φ t).symm, hΦ', hΦ, fun x => ?_, rfl, K, hK, hKU,
    fun t x hx => ?_⟩, (Φ 1).symm_apply_apply, (Φ 1).apply_symm_apply⟩
  · conv_lhs => rw [← hΦ0 x]
    exact (Φ 0).symm_apply_apply x
  · conv_lhs => rw [← hΦK t x hx]
    exact (Φ t).symm_apply_apply x

/-- The end of an isotopy is a diffeomorphism. -/
theorem exists_diffeomorph (hh : IsIsotopicToIdIn I U h) :
    ∃ φ : F ≃ₘ⟮I, I⟯ F, ⇑φ = h := by
  obtain ⟨Φ, -, -, -, h₄, -⟩ := hh
  exact ⟨Φ 1, h₄⟩

/-- The end of an isotopy is bijective. -/
theorem bijective (hh : IsIsotopicToIdIn I U h) : Bijective h := by
  obtain ⟨φ, rfl⟩ := hh.exists_diffeomorph
  exact φ.bijective

/-- The end of an isotopy is smooth. -/
theorem contMDiff (hh : IsIsotopicToIdIn I U h) : ContMDiff I I ∞ h := by
  obtain ⟨φ, rfl⟩ := hh.exists_diffeomorph
  exact φ.contMDiff

/-- Points outside the set are not moved. -/
theorem apply_of_notMem (hh : IsIsotopicToIdIn I U h) {x : F} (hx : x ∉ U) : h x = x := by
  obtain ⟨Φ, -, -, -, rfl, K, -, hKU, hΦK⟩ := hh
  exact hΦK 1 x fun hxK => hx (hKU hxK)

/-- The map is the identity near each point outside the set, when the space is Hausdorff. -/
theorem eventually_eq_self [T2Space F] (hh : IsIsotopicToIdIn I U h) {x : F} (hx : x ∉ U) :
    ∀ᶠ y in nhds x, h y = y := by
  obtain ⟨Φ, -, -, -, rfl, K, hK, hKU, hΦK⟩ := hh
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun hxK => hx (hKU hxK)] with y hy
  exact hΦK 1 y hy

/-- The end of an isotopy maps the set to itself. -/
theorem mapsTo (hh : IsIsotopicToIdIn I U h) : MapsTo h U U := by
  intro x hx
  by_contra hn
  have h1 : h x = x := hh.bijective.1 (hh.apply_of_notMem hn)
  exact hn (by rwa [h1])

end IsIsotopicToIdIn

end Canon
