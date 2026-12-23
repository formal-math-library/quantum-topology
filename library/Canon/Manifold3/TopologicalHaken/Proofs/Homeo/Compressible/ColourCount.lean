/-
Matching blueprints have matching numbers of bands.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.ColourEuler

/-!
# The bands of matching blueprints

When labels outside balls correspond by a homeomorphism of the rest of the cores and colours have
equal Euler characteristics, the pairs of each colour less its labels are as many on both sides.

## Main results

* `LowDimensionalTopology.Blueprint.countP_add_card_eq`.
-/

open AlgebraicTopology Set Topology Function
open Canon (manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology.Blueprint

variable {X Y K L V W ι κ : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]
  [TopologicalSpace L] [Finite V] [Finite W] [Finite ι] [Finite κ]

omit [Finite V] [Finite ι] in
/-- A label outside the balls misses their parts. -/
theorem IsProper.vert_subset_compl {P : Blueprint K V ι} (hP : P.IsProper) {S : Set V}
    {B : V → Set K} (hball : ∀ b ∈ S, P.IsBallPart b (B b)) {v : V} (hv : v ∉ S) :
    P.vert v ⊆ (⋃ b ∈ S, B b)ᶜ := fun x hx hm => by
  obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hm
  exact disjoint_left.1 (hP.isColouring.disjoint fun e : v = b => hv (e ▸ hb)) hx
    ((hball b hb).vert_eq.le ⟨hxb, hP.isColouring.iUnion_eq.le (mem_iUnion.2 ⟨v, hx⟩)⟩)

/-- **The pairs less the labels of each colour are as many on both sides.** -/
theorem countP_add_card_eq [DecidableEq ι] [DecidableEq κ]
    {hX : IsTopologicalManifoldWithBoundary 3 X}
    {O : singularChain (manifoldInterior 3 X) 3 → manifoldInterior 3 X → Prop} {col : ι → Set X}
    {hY : IsTopologicalManifoldWithBoundary 3 Y}
    {O' : singularChain (manifoldInterior 3 Y) 3 → manifoldInterior 3 Y → Prop} {col' : κ → Set Y}
    (hc : IsBoundaryColouring col) (hc' : IsBoundaryColouring col')
    {P : Blueprint K V ι} (hP : P.IsProper) (hbP : P.IsBuilt hX O col)
    {Q : Blueprint L W κ} (hQ : Q.IsProper) (hbQ : Q.IsBuilt hY O' col')
    {S : Set V} {B : V → Set K} (hball : ∀ b ∈ S, P.IsBallPart b (B b))
    {T : Set W} {B' : W → Set L} (hball' : ∀ b ∈ T, Q.IsBallPart b (B' b))
    (h : ↥(⋃ b ∈ S, B b)ᶜ ≃ₜ ↥(⋃ b ∈ T, B' b)ᶜ) (f : V → W) (hf : BijOn f Sᶜ Tᶜ)
    (hvert : ∀ v ∉ S, ∀ x, (h x : L) ∈ Q.vert (f v) ↔ (x : K) ∈ P.vert v)
    (τ : ι ≃ κ) (hcol : ∀ v ∉ S, Q.colour (f v) = τ (P.colour v))
    (hχ : ∀ i, eulerCharacteristic (col i) = eulerCharacteristic (col' (τ i))) (i : ι) :
    P.edges.countP (fun e => P.colour e.1 = i) + Nat.card {w // Q.colour w = τ i} =
      Q.edges.countP (fun e => Q.colour e.1 = τ i) + Nat.card {v // P.colour v = i} := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  have hhomeo : ∀ v ∉ S, eulerCharacteristic (P.vert v) = eulerCharacteristic (Q.vert (f v)) := by
    intro v hv
    have hs := hP.vert_subset_compl hball hv
    have hs' := hQ.vert_subset_compl hball' (hf.mapsTo hv)
    exact eulerCharacteristic_eq_of_homeomorph
      { toFun := fun x => ⟨(h ⟨x.1, hs x.2⟩ : L), (hvert v hv _).2 x.2⟩
        invFun := fun y => ⟨(h.symm ⟨y.1, hs' y.2⟩ : K),
          (hvert v hv _).1 (by rw [h.apply_symm_apply]; exact y.2)⟩
        left_inv := fun x => by ext; simp
        right_inv := fun y => by ext; simp
        continuous_toFun := (continuous_subtype_val.comp
          (h.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp
          (h.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  let A : Finset V := Finset.univ.filter fun v => P.colour v = i
  let A' : Finset W := Finset.univ.filter fun w => Q.colour w = τ i
  -- the labels outside the balls correspond
  have himg : (A.filter fun v => v ∉ S).image f = A'.filter fun w => w ∉ T := by
    ext w
    simp only [A, A', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun ⟨hw, hwT⟩ => ?_⟩
    · rintro ⟨v, ⟨hv, hvS⟩, rfl⟩
      exact ⟨by rw [hcol v hvS, hv], hf.mapsTo hvS⟩
    · obtain ⟨v, hv, rfl⟩ := hf.surjOn hwT
      exact ⟨v, ⟨τ.injective ((hcol v hv).symm.trans hw), hv⟩, rfl⟩
  have hinj : InjOn f (A.filter fun v => v ∉ S) :=
    hf.injOn.mono fun v hv => (Finset.mem_filter.1 hv).2
  have hrest := congrArg (fun s : Finset W => ∑ w ∈ s, eulerCharacteristic (Q.vert w)) himg
  simp only [Finset.sum_image hinj] at hrest
  rw [← Finset.sum_congr rfl fun v hv => hhomeo v (Finset.mem_filter.1 hv).2] at hrest
  have hcard := congrArg Finset.card himg
  rw [Finset.card_image_of_injOn hinj] at hcard
  have h1 := hbP.eulerCharacteristic_colour hP hc i
  have h2 := hbQ.eulerCharacteristic_colour hQ hc' (τ i)
  rw [← Finset.sum_filter_add_sum_filter_not A (fun v => v ∈ S),
    Finset.sum_congr rfl fun v hv =>
      (hball v (Finset.mem_filter.1 hv).2).eulerCharacteristic_eq_two] at h1
  rw [← Finset.sum_filter_add_sum_filter_not A' (fun w => w ∈ T),
    Finset.sum_congr rfl fun w hw =>
      (hball' w (Finset.mem_filter.1 hw).2).eulerCharacteristic_eq_two] at h2
  simp only [Finset.sum_const, nsmul_eq_mul] at h1 h2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  have h3 : (A.filter (Membership.mem S)).card + (A.filter fun v => v ∉ S).card = A.card :=
    Finset.card_filter_add_card_filter_not _
  have h4 : (A'.filter (Membership.mem T)).card + (A'.filter fun w => w ∉ T).card = A'.card :=
    Finset.card_filter_add_card_filter_not _
  have h5 := hχ i
  show _ + A'.card = _ + A.card
  omega

end LowDimensionalTopology.Blueprint
