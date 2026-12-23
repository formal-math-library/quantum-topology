/-
The fields of a plug with smaller tubes about the short orbit.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Classes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Thinning
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Variant
import Canon.Lemmas.SeibergWitten.VortexLine.Shrink

/-!
# Smaller tubes about the short orbit

The tube about the short orbit belongs to the data of a field of a plug. It can be replaced by a
smaller one.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.shrink`: the same field with a smaller tube.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.HasClasses.shrink`: the classes of the generators.
* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.shrink`: variants of the field.
* `SeibergWitten.HeegaardPlug.IsThinning.shrink`: sequences of fields.
-/

open Manifold Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L r : ℝ}

/-- The field with the part of radius `r` of the tube about the short orbit. -/
def PlugField.shrink {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L) (h0 : 0 < r)
    (hr : r ≤ F.short.radius) : PlugField o ι a b c thin T L :=
  { F with
    short := F.short.shrink h0 hr
    field_short := fun p hp => F.field_short p (hp.trans_le hr) }

theorem PlugField.IsVariant.shrink {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
    {A : Set M} {G : ExactField o} {E μ : ℝ} (h : F.IsVariant A G E μ) (h0 : 0 < r)
    (hr : r ≤ F.short.radius) : (F.shrink h0 hr).IsVariant A G E μ :=
  { h with
    disjoint := h.disjoint.mono_right (union_subset_union_right _ (image_mono fun _ hp =>
      hp.trans (div_le_div_of_nonneg_right hr zero_le_two))) }

theorem IsThinning.shrink {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L}
    (hF : IsThinning F) (h0 : 0 < r) (hr : ∀ n, r ≤ (F n).short.radius) :
    IsThinning fun n => (F n).shrink h0 (hr n) := by
  have h : ((F 0).shrink h0 (hr 0)).short.image r ⊆ (F 0).short.image (F 0).short.radius :=
    image_mono fun p (hp : ‖p.2‖ < r) => hp.trans_le (hr 0)
  exact { hF with
    short_eq := fun n => ⟨rfl, (hF.short_eq n).2⟩
    exists_frame_eq := fun x hx => hF.exists_frame_eq x (hx.imp_right fun hx => h hx)
    eventually_notMem_handles := fun x hx =>
      hF.eventually_notMem_handles x (hx.imp_right fun hx => h hx) }

end

theorem PlugField.HasClasses.shrink {M S : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L r : ℝ}
    {F : PlugField o ι a b c thin T L} {H₁ H₂ : Set M} (h : F.HasClasses H₁ H₂) (h0 : 0 < r)
    (hr : r ≤ F.short.radius) : (F.shrink h0 hr).HasClasses H₁ H₂ where
  __ := h

end SeibergWitten.HeegaardPlug
