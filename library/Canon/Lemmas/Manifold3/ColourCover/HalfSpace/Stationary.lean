/-
Limits of open embeddings that become stationary on compact sets.
-/
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Stationary limits of open embeddings

Open embeddings of a locally compact, σ-compact space that are changed only outside larger and
larger compact sets, while their images cover more and more of the target, converge to a
homeomorphism.  So an open set that can be moved over any compact set, keeping a given compact
part of it fixed, is homeomorphic to the whole space.

## Main results

* `Manifold3.exists_homeomorph_of_steps`: the limit;
* `Manifold3.exists_homeomorph_of_engulfing`: the open set that engulfs every compact set.
-/

open Set Topology Function

namespace Manifold3

/-- Open embeddings that can be changed outside any compact set so as to cover the next of the
sets `R k` with a compact set give a homeomorphism, equal to the first of them on a given compact
set. -/
theorem exists_homeomorph_of_steps {Y X : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [SigmaCompactSpace Y] [TopologicalSpace X] (P : ℕ → (Y → X) → Prop)
    (hP : ∀ k h, P k h → IsOpenEmbedding h) {h₀ : Y → X} (h0 : P 0 h₀) (R : ℕ → Set X)
    (hR : ∀ y, ∃ k, y ∈ R k)
    (step : ∀ k h C, P k h → IsCompact C → ∃ h' C', P (k + 1) h' ∧ EqOn h' h C ∧
      IsCompact C' ∧ R k ⊆ h' '' C')
    {K : Set Y} (hK : IsCompact K) : ∃ e : Y ≃ₜ X, EqOn e h₀ K := by
  classical
  have E := CompactExhaustion.choice Y
  have next' : ∀ k h C, P k h → IsCompact C → ∃ h' C', P (k + 1) h' ∧ IsCompact C' ∧
      EqOn h' h C ∧ C ⊆ interior C' ∧ E k ⊆ interior C' ∧ R k ⊆ h' '' C' := by
    intro k h C hh hC
    obtain ⟨h', C₁, hh', he, hC₁, hcov⟩ := step k h C hh hC
    obtain ⟨C₂, hC₂, hsub⟩ := exists_compact_superset ((hC.union (E.isCompact k)).union hC₁)
    exact ⟨h', C₂, hh', hC₂, he, fun x hx => hsub (Or.inl (Or.inl hx)),
      fun x hx => hsub (Or.inl (Or.inr hx)),
      hcov.trans (image_mono fun x hx => interior_subset (hsub (Or.inr hx)))⟩
  let next : (k : ℕ) → {s : (Y → X) × Set Y // P k s.1 ∧ IsCompact s.2} →
      {s : (Y → X) × Set Y // P (k + 1) s.1 ∧ IsCompact s.2} := fun k s =>
    ⟨⟨(next' k _ _ s.2.1 s.2.2).choose, (next' k _ _ s.2.1 s.2.2).choose_spec.choose⟩,
      (next' k _ _ s.2.1 s.2.2).choose_spec.choose_spec.1,
      (next' k _ _ s.2.1 s.2.2).choose_spec.choose_spec.2.1⟩
  let seq : (k : ℕ) → {s : (Y → X) × Set Y // P k s.1 ∧ IsCompact s.2} := fun k =>
    k.rec ⟨(h₀, K), h0, hK⟩ next
  set h : ℕ → Y → X := fun k => (seq k).1.1
  set C : ℕ → Set Y := fun k => (seq k).1.2
  have key : ∀ k, EqOn (h (k + 1)) (h k) (C k) ∧ C k ⊆ interior (C (k + 1)) ∧
      E k ⊆ interior (C (k + 1)) ∧ R k ⊆ h (k + 1) '' C (k + 1) := fun k =>
    (next' k _ _ (seq k).2.1 (seq k).2.2).choose_spec.choose_spec.2.2
  have hemb : ∀ k, IsOpenEmbedding (h k) := fun k => hP k _ (seq k).2.1
  have hmono : Monotone C := monotone_nat_of_le_succ fun k => (key k).2.1.trans interior_subset
  have hstab : ∀ k m, k ≤ m → EqOn (h m) (h k) (C k) := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact fun x _ => rfl
    | succ m hm ih => exact fun x hx => ((key m).1 (hmono hm hx)).trans (ih hx)
  have hcov : ∀ x, ∃ k, x ∈ interior (C (k + 1)) := fun x =>
    ⟨E.find x, (key _).2.2.1 (E.mem_find x)⟩
  set g : Y → X := fun x => h ((hcov x).choose + 1) x with hgdef
  have hg : ∀ k, EqOn g (h k) (C k) := fun k x hx => by
    rcases le_total k ((hcov x).choose + 1) with hk | hk
    · exact hstab _ _ hk hx
    · exact (hstab _ _ hk (interior_subset (hcov x).choose_spec)).symm
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨k, hk⟩ := hcov x
    exact (hemb (k + 1)).continuous.continuousAt.congr
      (Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hk)
        fun z hz => (hg _ (interior_subset hz)).symm)
  have hginj : Injective g := fun x y hxy => by
    obtain ⟨k, hk⟩ := hcov x
    obtain ⟨l, hl⟩ := hcov y
    have hx : x ∈ C (max k l + 1) := hmono (by omega) (interior_subset hk)
    have hy : y ∈ C (max k l + 1) := hmono (by omega) (interior_subset hl)
    exact (hemb _).injective ((hg _ hx).symm.trans (hxy.trans (hg _ hy)))
  have hgopen : IsOpenMap g := fun O hO => by
    have : g '' O = ⋃ k, h (k + 1) '' (O ∩ interior (C (k + 1))) := by
      ext y
      simp only [mem_image, mem_iUnion]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨k, hk⟩ := hcov x
        exact ⟨k, x, ⟨hx, hk⟩, (hg _ (interior_subset hk)).symm⟩
      · rintro ⟨k, x, ⟨hx, hk⟩, rfl⟩
        exact ⟨x, hx, hg _ (interior_subset hk)⟩
    rw [this]
    exact isOpen_iUnion fun k => (hemb _).isOpenMap _ (hO.inter isOpen_interior)
  have hgsurj : Surjective g := fun y => by
    obtain ⟨k, hk⟩ := hR y
    obtain ⟨x, hx, rfl⟩ := (key k).2.2.2 hk
    exact ⟨x, hg _ hx⟩
  exact ⟨(Equiv.ofBijective g ⟨hginj, hgsurj⟩).toHomeomorphOfContinuousOpen hgc hgopen,
    fun x hx => hg 0 hx⟩

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]

/-- An open set that can be moved over any compact set by a homeomorphism fixed on any given
compact part of it is homeomorphic to the whole space, by a map fixed on a given compact set. -/
theorem exists_homeomorph_of_engulfing {U : Set X} (hU : IsOpen U)
    (h : ∀ K ⊆ U, IsCompact K → ∀ L, IsCompact L →
      ∃ G : X ≃ₜ X, (∀ x ∈ K, G x = x) ∧ L ⊆ G '' U)
    {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ e : U ≃ₜ X, ∀ x : U, (x : X) ∈ K → e x = x := by
  have := hU.locallyCompactSpace
  have E := CompactExhaustion.choice X
  obtain ⟨e, he⟩ := exists_homeomorph_of_steps
    (fun _ f => ∃ Φ : X ≃ₜ X, f = Φ ∘ (Subtype.val : U → X))
    (fun _ f ⟨Φ, hf⟩ => hf ▸ Φ.isOpenEmbedding.comp hU.isOpenEmbedding_subtypeVal)
    (h₀ := Subtype.val) ⟨Homeomorph.refl X, rfl⟩ (fun k => E k) E.exists_mem
    (fun k f C ⟨Φ, hf⟩ hC => by
      subst hf
      obtain ⟨G, hG, hL⟩ := h _ (Subtype.coe_image_subset U C) (hC.image continuous_subtype_val)
        _ (Φ.isCompact_preimage.2 (E.isCompact k))
      refine ⟨(G.trans Φ) ∘ Subtype.val, Subtype.val ⁻¹' (G ⁻¹' (Φ ⁻¹' E k)), ⟨_, rfl⟩,
        fun x hx => congrArg Φ (hG _ (mem_image_of_mem _ hx)),
        IsInducing.subtypeVal.isCompact_preimage'
          (G.isCompact_preimage.2 (Φ.isCompact_preimage.2 (E.isCompact k))) ?_, fun y hy => ?_⟩
      · intro x hx
        obtain ⟨u, hu, hux⟩ := hL (show G x ∈ Φ ⁻¹' E k from hx)
        rw [Subtype.range_coe]
        exact G.injective hux ▸ hu
      · obtain ⟨u, hu, hux⟩ := hL (show Φ.symm y ∈ Φ ⁻¹' E k by simpa using hy)
        exact ⟨⟨u, hu⟩, by simpa [hux] using hy, by simp [hux]⟩)
    (IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_coe]))
  exact ⟨e, fun x hx => he hx⟩

end Manifold3
