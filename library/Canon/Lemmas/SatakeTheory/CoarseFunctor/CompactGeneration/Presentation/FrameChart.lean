/-
One smooth affine chart over the bundles without first cohomology at a twist.
-/
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Action
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Universal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.PairingAlgebra

/-!
# An affine chart over the framed families

A scheme of framed families is the union of the open parts of an affine scheme where one of
finitely many functions `f i` is invertible.  The pairs of a framed family and a vector `y` with
`∑ i, f i * y i` a unit form an affine scheme, open in the product with an affine space.  It is
smooth, and every framed family over an affine base is a base change of the one on it.

* `SatakeTheory.CoarseFunctor.Presentation.ChartRing`: the functions on this scheme.
* `SatakeTheory.CoarseFunctor.Presentation.smooth_chartRing`: smoothness.
* `SatakeTheory.CoarseFunctor.Presentation.exists_hom_chartFamily_iff`: its points.
* `SatakeTheory.CoarseFunctor.Presentation.exists_extend_chartFamily`: points extend along
  thickenings with all choices of the frame and the coordinates.
-/

noncomputable section

open CategoryTheory
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open LanglandsSpectral

universe u

namespace SatakeTheory.CoarseFunctor.Presentation

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ} (Q : FrameScheme C c m a)

/-- The functions of the parts of a scheme of framed families, numbered. -/
def partFunctions : Fin (Nat.card Q.ι) → Q.A := Q.f ∘ (Finite.equivFin Q.ι).symm

/-- The range of the numbered functions. -/
theorem range_comp_partFunctions {S : Type*} (x : Q.A → S) :
    Set.range (x ∘ partFunctions Q) = Set.range (x ∘ Q.f) := by
  rw [partFunctions, ← Function.comp_assoc]
  exact (Finite.equivFin Q.ι).symm.surjective.range_comp _

/-- **The functions on the chart**: framed families with a vector pairing with the functions of
the parts to a unit. -/
abbrev ChartRing : Type u := PairingAlgebra (partFunctions Q)

/-- **The chart is smooth** under a smooth linearly reductive group. -/
theorem smooth_chartRing (hc : FDComod.IsComatrix (k := k) c) [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) : Algebra.Smooth k (ChartRing Q) :=
  PairingAlgebra.smooth_of_away fun _ ↦ Q.smooth_away hc hμ _

/-- The point of the scheme of framed families on the chart. -/
def chartPoint : Q.Point (CommAlgCat.of k (ChartRing Q)) :=
  ⟨CommAlgCat.ofHom (IsScalarTower.toAlgHom k Q.A (ChartRing Q)), by
    exact (congrArg Ideal.span
      (range_comp_partFunctions Q (algebraMap Q.A (ChartRing Q)))).symm.trans
      (PairingAlgebra.span_eq_top (f := partFunctions Q))⟩

/-- The family on the chart. -/
def chartFamily : TwoChartTorsor H C (ChartRing Q) := Q.family (chartPoint Q)

/-- The frame of the family on the chart. -/
def chartFrame : Fin a → (chartFamily Q).P₀.rows c × (chartFamily Q).P₁.rows c :=
  Q.frame (chartPoint Q)

/-- The family on the chart has no first cohomology one twist below. -/
theorem surjective_cech_chartFamily : Function.Surjective ((chartFamily Q).cech c (m - 1)) :=
  Q.surjective_cech_family (chartPoint Q)

/-- The frame on the chart is a frame. -/
theorem isFrame_chartFrame : (chartFamily Q).IsFrame c m (chartFrame Q) :=
  Q.isFrame_frame (chartPoint Q)

/-- The inclusion of the functions is the point of the family on the chart. -/
theorem isPoint_chartFrame :
    Q.IsPoint (IsScalarTower.toAlgHom k Q.A (ChartRing Q)) (chartFamily Q) (chartFrame Q) :=
  Q.isPoint_frame (chartPoint Q)

variable {Q} {S : Type u} [CommRing S] [Algebra k S] {T : TwoChartTorsor H C S}
  {w : Fin a → T.P₀.rows c × T.P₁.rows c}

/-- **The points of the chart**: the framed families with a vector that pairs with the functions
of the parts to a unit. -/
theorem exists_hom_chartFamily_iff (hT : Function.Surjective (T.cech c (m - 1)))
    (hw : T.IsFrame c m w) {x : Q.A →ₐ[k] S} (hx : Q.IsPoint x T w)
    (y : Fin (Nat.card Q.ι) → S) :
    (∃ (ψ : ChartRing Q →ₐ[k] S) (h : Hom ψ (chartFamily Q) T),
      (∀ j, h.mapPair (chartFrame Q j) = w j) ∧ ∀ i, ψ (PairingAlgebra.coord _ i) = y i) ↔
      IsUnit (∑ i, x (partFunctions Q i) * y i) := by
  constructor
  · rintro ⟨ψ, h, hv, hy⟩
    have h₁ := Q.map h (isPoint_chartFrame Q)
    rw [show h.mapPair ∘ chartFrame Q = w from funext hv] at h₁
    rw [(Q.existsUnique_point hT hw).unique hx h₁]
    simpa [hy] using (PairingAlgebra.isUnit_sum (partFunctions Q)).map ψ
  · intro hu
    have h₁ := PairingAlgebra.existsUnique_algHom x y hu
    obtain ⟨ψ, ⟨hψ, hy⟩, -⟩ := h₁
    have h₂ := Q.exists_hom ψ (surjective_cech_chartFamily Q) (isFrame_chartFrame Q)
      (isPoint_chartFrame Q) hT hw (hψ ▸ hx)
    obtain ⟨h, hh⟩ := h₂
    exact ⟨ψ, h, hh, hy⟩

/-- Maps out of the family on the chart are determined by the images of the frame and the
coordinates. -/
theorem maps_chartFamily_eq (hc : FDComod.IsComatrix (k := k) c) {ψ ψ' : ChartRing Q →ₐ[k] S}
    (h : Hom ψ (chartFamily Q) T) (h' : Hom ψ' (chartFamily Q) T)
    (hv : ∀ j, h.mapPair (chartFrame Q j) = h'.mapPair (chartFrame Q j))
    (hy : ∀ i, ψ (PairingAlgebra.coord _ i) = ψ' (PairingAlgebra.coord _ i)) :
    ψ = ψ' ∧ h.maps = h'.maps := by
  have hT := h.surjective_cech hc (surjective_cech_chartFamily Q)
  have hw := h.isFrame hc (surjective_cech_mono (surjective_cech_chartFamily Q) (by omega))
    (isFrame_chartFrame Q)
  have h₁ := Q.map h' (isPoint_chartFrame Q)
  rw [show h'.mapPair ∘ chartFrame Q = h.mapPair ∘ chartFrame Q from
    funext fun j ↦ (hv j).symm] at h₁
  have e : ψ = ψ' := PairingAlgebra.algHom_ext
    ((Q.existsUnique_point hT hw).unique (Q.map h (isPoint_chartFrame Q)) h₁) hy
  subst e
  obtain rfl := Q.hom_eq (surjective_cech_chartFamily Q) (isFrame_chartFrame Q) h h' hv
  exact ⟨rfl, rfl⟩

/-- **Points of the chart extend along thickenings**, with every choice of a frame and coordinates
lifting those of the point. -/
theorem exists_extend_chartFamily (hc : FDComod.IsComatrix (k := k) c) {S₀ : Type u} [CommRing S₀]
    [Algebra k S₀] {f : S →ₐ[k] S₀} (hf : Function.Surjective f)
    (hI : RingHom.ker f ≤ nilradical S) (hT : Function.Surjective (T.cech c (m - 1)))
    (hw : T.IsFrame c m w) {T₀ : TwoChartTorsor H C S₀} {χ : ChartRing Q →ₐ[k] S₀}
    (h : Hom f T T₀) (h₀ : Hom χ (chartFamily Q) T₀)
    (he : h.mapPair ∘ w = h₀.mapPair ∘ chartFrame Q) {y : Fin (Nat.card Q.ι) → S}
    (hy : ∀ i, f (y i) = χ (PairingAlgebra.coord _ i)) :
    ∃ (ψ : ChartRing Q →ₐ[k] S) (h' : Hom ψ (chartFamily Q) T),
      h'.mapPair ∘ chartFrame Q = w ∧ (∀ i, ψ (PairingAlgebra.coord _ i) = y i) ∧
        f.comp ψ = χ ∧ (h.comp h').maps = h₀.maps := by
  have hx := Q.existsUnique_point hT hw
  obtain ⟨x, hx, -⟩ := hx
  have hT₀ := h.surjective_cech hc hT
  have hw₀ := h.isFrame hc (surjective_cech_mono hT (by omega)) hw
  have hu₀ := (exists_hom_chartFamily_iff hT₀ hw₀ (Q.map h hx) (f ∘ y)).1
    ⟨χ, h₀, fun j ↦ (congrFun he j).symm, fun i ↦ (hy i).symm⟩
  have hu : IsUnit (∑ i, x (partFunctions Q i) * y i) := by
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1 hu₀
    obtain ⟨z, rfl⟩ := hf v
    have hn : IsNilpotent (1 - (∑ i, x (partFunctions Q i) * y i) * z) :=
      mem_nilradical.1 (hI (by
        rw [RingHom.mem_ker, map_sub, map_one, map_mul, map_sum, sub_eq_zero, ← hv]
        simp))
    have h₁ := hn.isUnit_one_sub
    rw [sub_sub_cancel] at h₁
    exact isUnit_of_mul_isUnit_left h₁
  have h₁ := (exists_hom_chartFamily_iff hT hw hx y).2 hu
  obtain ⟨ψ, h', hv, hy'⟩ := h₁
  have h₂ : ∀ j, (h.comp h').mapPair (chartFrame Q j) = h₀.mapPair (chartFrame Q j) := fun j ↦
    (Hom.mapPair_comp h' h _).trans ((congrArg h.mapPair (hv j)).trans (congrFun he j))
  have h₃ := maps_chartFamily_eq hc (h.comp h') h₀ h₂ fun i ↦ (congrArg f (hy' i)).trans (hy i)
  exact ⟨ψ, h', funext hv, hy', h₃.1, h₃.2⟩

end SatakeTheory.CoarseFunctor.Presentation
