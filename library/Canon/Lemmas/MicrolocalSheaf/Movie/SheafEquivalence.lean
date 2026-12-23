import Canon.Lemmas.MicrolocalSheaf.Movie.FarStalk
import Canon.Lemmas.MicrolocalSheaf.Movie.FullSubcategories
import Canon.Lemmas.MicrolocalSheaf.Movie.Slice

/-!
# The equivalence of sheaf categories of a homogeneous Hamiltonian isotopy

Inverse images along the slices at two times are equivalences from the sheaves over the movie of a
set of covectors to the sheaves over the moved sets. For an isotopy that moves nothing outside a
compact set this gives an equivalence that keeps the stalks outside the compact set.

## Main statements

* `MicrolocalSheaf.exists_sheafEquivalence`.
-/

universe w w' u

open CategoryTheory TopologicalSpace Set TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SecondCountableTopology M]
  (k : Type u) [Field k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} k)]

variable {Φ : ℝ → Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M}

/-- A homogeneous Hamiltonian isotopy that moves nothing outside a compact set gives an equivalence
between the sheaves with micro-support in a set of covectors and those with micro-support in the
moved set. It commutes with shifts and keeps the stalk at a point outside the compact set. -/
theorem exists_sheafEquivalence (hΦ : IsHomogeneousHamiltonianIsotopy 𝓘(ℝ, E) univ Φ) {C : Set M}
    (hC : IsCompact C)
    (hid : ∀ t, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), q.proj ∉ C → Φ t q = q)
    {B : Set (Manifold.CotangentBundle 𝓘(ℝ, E) M)} (hB : B ⊆ puncturedCotangent 𝓘(ℝ, E))
    (hBC : ∀ q ∈ B, q.proj ∈ C) {m : M} (hm : m ∉ C) :
    ∃ (e : (microClass (k := k) 𝓘(ℝ, E) B).FullSubcategory ≌
        (microClass (k := k) 𝓘(ℝ, E) (Φ 1 '' B)).FullSubcategory)
      (_ : e.functor.CommShift ℤ),
      Nonempty (e.functor ⋙ (microClass (k := k) 𝓘(ℝ, E) (Φ 1 '' B)).ι ⋙ derivedStalk k m ≅
        (microClass (k := k) 𝓘(ℝ, E) B).ι ⋙ derivedStalk k m) := by
  let T : Opens ℝ := ⟨Ioo (-1) 2, isOpen_Ioo⟩
  let t₀ : T := ⟨0, by constructor <;> norm_num⟩
  let t₁ : T := ⟨1, by constructor <;> norm_num⟩
  have h₀ := isEquivalenceOn_movieSlice k isOpen_univ hΦ (T := T) rfl (subset_univ _) t₀ hC hB hBC
  have h₁ := isEquivalenceOn_movieSlice k isOpen_univ hΦ (T := T) rfl (subset_univ _) t₁ hC hB hBC
  have hB₀ : Φ (t₀ : ℝ) '' B = B :=
    (image_congr fun q hq ↦ hΦ.apply_zero q (hB hq)).trans (image_id' B)
  rw [hB₀] at h₀
  -- a covector over the complement of the compact set is not moved
  have hW : ∀ Q ∈ movie (fun z ↦ Φ z.1 z.2) T B, Q.proj.1 ∉ (⟨Cᶜ, hC.isClosed.isOpen_compl⟩ :
      Opens M) := by
    rintro Q ⟨q, hq, t, hQ, -⟩ hQC
    have hp : (Φ t q).proj ∉ C := by
      rw [hQ] at hQC
      exact hQC
    have hq' := hΦ.mapsTo t (mem_univ _) (hB hq)
    obtain ⟨Ψ, -, hΨ, -⟩ := hΦ.exists_inverse t (mem_univ _)
    have h := congrArg Ψ (hid t _ hq' hp)
    rw [hΨ.1 hq', hΨ.1 (hB hq)] at h
    rw [h] at hp
    exact hp (hBC q hq)
  obtain ⟨α⟩ := nonempty_movieStalkIso k (T := T) rfl t₁ t₀ (m := m)
    (W := ⟨Cᶜ, hC.isClosed.isOpen_compl⟩) hm hW
  let F₀ := ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ derivedPullback k (movieSlice M t₀))
    fun X ↦ h₀.mapsTo X.1 X.2
  let F₁ := ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ derivedPullback k (movieSlice M t₁))
    fun X ↦ h₁.mapsTo X.1 X.2
  have : F₀.IsEquivalence := h₀.isEquivalence
  have : F₁.IsEquivalence := h₁.isEquivalence
  let e₀ := F₀.asEquivalence
  have h : F₀.CommShift ℤ := inferInstance
  have : e₀.functor.CommShift ℤ := h
  have : e₀.inverse.CommShift ℤ := e₀.commShiftInverse ℤ
  have h' : (e₀.inverse ⋙ F₁).CommShift ℤ := inferInstance
  refine ⟨e₀.symm.trans F₁.asEquivalence, h', ⟨?_⟩⟩
  exact Functor.isoWhiskerLeft e₀.inverse α ≪≫
    Functor.isoWhiskerRight e₀.counitIso (ObjectProperty.ι _ ⋙ derivedStalk k m)

end MicrolocalSheaf
