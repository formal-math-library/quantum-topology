/-
The Thom class and the Euler class of a sum with a line.
-/
import Canon.Lemmas.OpenCochains.Thom.OrbiAtlas
import Canon.Lemmas.RelativeCohomology.BundlePullback

/-!
# The Euler class of a sum

Let an orbibundle map to two others so that on the fibres the two maps are the first coordinates
and the last one.  Then its Thom class is the product of the pull-backs of the two Thom classes,
and its Euler class is the cup product of the two Euler classes.

## Main definitions

* `OpenCochains.OrbiAtlas.euler`: the pull-back of the Thom class along a section.
* `OpenCochains.OrbiAtlas.IsSplit`: two maps that split an orbibundle.

## Main results

* `OpenCochains.OrbiAtlas.map_euler`: naturality.
* `OpenCochains.OrbiAtlas.IsSplit.euler_eq_cup`: the Euler class of a sum.
-/

open AlgebraicTopology Set

namespace OpenCochains.OrbiAtlas

variable {F : Type} [Field F] [CharZero F] {B W B₀ W₀ B₁ W₁ : Type} [TopologicalSpace B]
  [TopologicalSpace W] [TopologicalSpace B₀] [TopologicalSpace W₀] [TopologicalSpace B₁]
  [TopologicalSpace W₁] {q : C(W, B)} {D : Set W} {q₀ : C(W₀, B₀)} {D₀ : Set W₀} {q₁ : C(W₁, B₁)}
  {D₁ : Set W₁} {m : ℕ}

variable (F) in
/-- The pull-back of the Thom class along a section. -/
noncomputable def euler (A : OrbiAtlas q D m) (z : C(B, W)) :
    singularCohomologyB F B F (2 * (m + 1)) :=
  singularCohomologyB.map F F _ z (relativeCohomology.forget F W F D _ (A.thomClass F))

/-- The vectors other than zero are open. -/
theorem isOpen_nonzero (A : OrbiAtlas q D m) : IsOpen D := by
  have h : D = ⋃ i, (A.chart i).toTotal '' ((A.chart i).source ×ˢ {0}ᶜ) := by
    ext w
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · obtain ⟨i, x, hx, hxw⟩ := A.cover (q w)
      obtain ⟨v, rfl⟩ := (A.chart i).exists_toTotal x hx w hxw.symm
      exact mem_iUnion.2 ⟨i, (x, v), ⟨hx, ((A.chart i).mem_iff x hx v).1 hw⟩, rfl⟩
    · obtain ⟨i, ⟨x, v⟩, ⟨hx, hv⟩, rfl⟩ := mem_iUnion.1 hw
      exact ((A.chart i).mem_iff x hx v).2 hv
  rw [h]
  exact isOpen_iUnion fun i => (A.chart i).isOpen_image_toTotal _ (prod_mono_right (subset_univ _))
    ((A.chart i).isOpen_source.prod isOpen_compl_singleton)

/-- **Naturality of the Euler class.** -/
theorem map_euler (A : OrbiAtlas q D m) (A₀ : OrbiAtlas q₀ D₀ m) (f : C(W₀, W))
    (hf : MapsTo f D₀ D)
    (h : ∀ i, ∀ x ∈ (A₀.chart i).source, ∃ j, ∃ y ∈ (A.chart j).source,
      ∃ L : (Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ), Function.Injective L ∧
        ∀ v, f ((A₀.chart i).toTotal (x, v)) = (A.chart j).toTotal (y, L v))
    {z : C(B, W)} {z₀ : C(B₀, W₀)} {g : C(B₀, B)} (hz : f.comp z₀ = z.comp g) :
    singularCohomologyB.map F F _ g (A.euler F z) = A₀.euler F z₀ := by
  rw [euler, euler, singularCohomologyB.map_map, ← hz, ← singularCohomologyB.map_map,
    ← A.map_thomClass A₀ f hf h, relativeCohomology.forget_map]

/-- The pull-back of the Thom class along a map to a fibre. -/
theorem map_thomClass_of_fibre (A : OrbiAtlas q D m) {i : ℕ} {x : ↥(A.chart i).source} {V : Type}
    [TopologicalSpace V] {S : Set V} {f : C(V, W)} {π : C(V, Fin (m + 1) → ℂ)}
    {L : (Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ)} (hL : Function.Injective L)
    (h : ∀ v, f v = (A.chart i).fibre x (L (π v))) (hf : MapsTo f S D)
    (hπ : MapsTo π S ({0}ᶜ : Set (Fin (m + 1) → ℂ))) :
    relativeCohomology.map F F (2 * (m + 1)) f hf (A.thomClass F) =
      relativeCohomology.map F F (2 * (m + 1)) π hπ (originClass F m) := by
  have hm := mapsTo_linear_compl_zero hL
  have hm' : MapsTo ((L : C(Fin (m + 1) → ℂ, Fin (m + 1) → ℂ)).comp π) S
    ({0}ᶜ : Set (Fin (m + 1) → ℂ)) := fun _ hv => hm (hπ hv)
  obtain rfl : f = ((A.chart i).fibre x).comp
      ((L : C(Fin (m + 1) → ℂ, Fin (m + 1) → ℂ)).comp π) := ContinuousMap.ext h
  rw [← map_linear_eq F hL hm (originClass F m), ← A.map_fibre_thomClass F i x,
    relativeCohomology.map_map F F (2 * (m + 1)) _ _ hm hπ _ hm',
    relativeCohomology.map_map F F (2 * (m + 1)) _ _ _ hm' _ hf]

/-- Two maps that on the fibres are the first coordinates and the last one. -/
structure IsSplit (A : OrbiAtlas q D (m + 1)) (A₀ : OrbiAtlas q₀ D₀ m) (A₁ : OrbiAtlas q₁ D₁ 0)
    (P₀ : C(W, W₀)) (P₁ : C(W, W₁)) : Prop where
  exists_init : ∀ i (x : ↥(A.chart i).source), ∃ j, ∃ y : ↥(A₀.chart j).source, ∀ v,
    P₀ ((A.chart i).fibre x v) = (A₀.chart j).fibre y (complexSplitLast (m + 1) v).1
  exists_last : ∀ i (x : ↥(A.chart i).source), ∃ j, ∃ y : ↥(A₁.chart j).source, ∀ v,
    P₁ ((A.chart i).fibre x v) = (A₁.chart j).fibre y fun _ => (complexSplitLast (m + 1) v).2

namespace IsSplit

variable {A : OrbiAtlas q D (m + 1)} {A₀ : OrbiAtlas q₀ D₀ m} {A₁ : OrbiAtlas q₁ D₁ 0}
  {P₀ : C(W, W₀)} {P₁ : C(W, W₁)} (h : IsSplit A A₀ A₁ P₀ P₁)

include h

/-- A vector other than zero has a non-zero part. -/
theorem mapsTo : MapsTo (ContinuousMap.id W) D (P₀ ⁻¹' D₀ ∪ P₁ ⁻¹' D₁) := by
  intro w hw
  obtain ⟨i, x, hx, hxw⟩ := A.cover (q w)
  obtain ⟨v, rfl⟩ := (A.chart i).exists_toTotal x hx w hxw.symm
  have hv := ((A.chart i).mem_iff x hx v).1 hw
  rcases mapsTo_complexSplitLast (m + 1) hv with h0 | h1
  · obtain ⟨j, y, hy⟩ := h.exists_init i ⟨x, hx⟩
    exact Or.inl ((hy v).symm ▸ (A₀.chart j).mapsTo_fibre y h0 : P₀ _ ∈ D₀)
  · obtain ⟨j, y, hy⟩ := h.exists_last i ⟨x, hx⟩
    exact Or.inr ((hy v).symm ▸ (A₁.chart j).mapsTo_fibre y fun h' => h1 (congrFun h' (0 : Fin 1)) :
      P₁ _ ∈ D₁)

omit h in
/-- The part where the first map is not zero is open. -/
theorem isOpen_fst (A₀ : OrbiAtlas q₀ D₀ m) (P₀ : C(W, W₀)) (S : Set W) :
    IsOpen (Subtype.val ⁻¹' (P₀ ⁻¹' D₀) : Set ↥(P₀ ⁻¹' D₀ ∪ S)) :=
  (A₀.isOpen_nonzero.preimage P₀.continuous).preimage continuous_subtype_val

omit h in
/-- The part where the second map is not zero is open. -/
theorem isOpen_snd (A₁ : OrbiAtlas q₁ D₁ 0) (P₁ : C(W, W₁)) (S : Set W) :
    IsOpen (Subtype.val ⁻¹' (P₁ ⁻¹' D₁) : Set ↥(S ∪ P₁ ⁻¹' D₁)) :=
  (A₁.isOpen_nonzero.preimage P₁.continuous).preimage continuous_subtype_val

/-- **The Thom class of a sum is the product of the Thom classes.** -/
theorem triadCupProduct_eq_thomClass :
    relativeCohomology.map F F (2 * (m + 1) + 2 * (0 + 1)) (ContinuousMap.id W) h.mapsTo
        (triadCupProduct (LinearMap.mul F F) (isOpen_fst A₀ P₀ _) (isOpen_snd A₁ P₁ _)
          (relativeCohomology.map F F (2 * (m + 1)) P₀ (mapsTo_preimage P₀ D₀) (A₀.thomClass F))
          (relativeCohomology.map F F (2 * (0 + 1)) P₁ (mapsTo_preimage P₁ D₁)
            (A₁.thomClass F))) = A.thomClass F := by
  refine A.eq_thomClass fun i x => ?_
  obtain ⟨j₀, y₀, e₀⟩ := h.exists_init i x
  obtain ⟨j₁, y₁, e₁⟩ := h.exists_last i x
  let s := complexSplitLast (m + 1)
  let f := (ContinuousMap.id W).comp ((A.chart i).fibre x)
  let p₀ : C(Fin (m + 1 + 1) → ℂ, Fin (m + 1) → ℂ) := ⟨fun v => (s v).1, by fun_prop⟩
  let p₁ : C(Fin (m + 1 + 1) → ℂ, Fin (0 + 1) → ℂ) := ⟨fun v _ => (s v).2, by fun_prop⟩
  let S₀ : Set (Fin (m + 1 + 1) → ℂ) := s ⁻¹' (Prod.fst ⁻¹' {0}ᶜ)
  let S₁ : Set (Fin (m + 1 + 1) → ℂ) := s ⁻¹' (Prod.snd ⁻¹' {0}ᶜ)
  have hS₀ : IsOpen (Subtype.val ⁻¹' S₀ : Set ↥(S₀ ∪ S₁)) :=
    ((isOpen_compl_singleton.preimage continuous_fst).preimage s.continuous).preimage
      continuous_subtype_val
  have hS₁ : IsOpen (Subtype.val ⁻¹' S₁ : Set ↥(S₀ ∪ S₁)) :=
    ((isOpen_compl_singleton.preimage continuous_snd).preimage s.continuous).preimage
      continuous_subtype_val
  have hp₀ : MapsTo p₀ S₀ ({0}ᶜ : Set (Fin (m + 1) → ℂ)) := fun _ hv => hv
  have hp₁ : MapsTo p₁ S₁ ({0}ᶜ : Set (Fin (0 + 1) → ℂ)) := fun _ hv h' => hv (congrFun h' 0)
  have hf₀ : MapsTo f S₀ (P₀ ⁻¹' D₀) := fun v hv =>
    ((e₀ v).symm ▸ (A₀.chart j₀).mapsTo_fibre y₀ hv : P₀ _ ∈ D₀)
  have hf₁ : MapsTo f S₁ (P₁ ⁻¹' D₁) := fun v hv =>
    ((e₁ v).symm ▸ (A₁.chart j₁).mapsTo_fibre y₁ (hp₁ hv) : P₁ _ ∈ D₁)
  have hid : MapsTo (ContinuousMap.id _) ({0}ᶜ : Set (Fin (m + 1 + 1) → ℂ)) (S₀ ∪ S₁) :=
    mapsTo_complexSplitLast (m + 1)
  have hl := map_triadCupProduct (LinearMap.mul F F) (isOpen_fst A₀ P₀ (P₁ ⁻¹' D₁))
    (isOpen_snd A₁ P₁ (P₀ ⁻¹' D₀)) hS₀ hS₁ f hf₀ hf₁
    (relativeCohomology.map F F (2 * (m + 1)) P₀ (mapsTo_preimage P₀ D₀) (A₀.thomClass F))
    (relativeCohomology.map F F (2 * (0 + 1)) P₁ (mapsTo_preimage P₁ D₁) (A₁.thomClass F))
  have hr := map_triadCupProduct (LinearMap.mul F F)
    (isOpen_preimage_over (Y := Fin (m + 1) → ℂ) (isOpen_compl_singleton (x := 0)))
    (isOpen_preimage_off ({0}ᶜ : Set (Fin (m + 1) → ℂ))) hS₀ hS₁ s
    (mapsTo_preimage _ _) (mapsTo_preimage _ _)
    (relativeCohomology.map F F (2 * (m + 1)) ⟨Prod.fst, continuous_fst⟩
      (mapsTo_preimage Prod.fst ({0}ᶜ : Set (Fin (m + 1) → ℂ))) (originClass F m))
    (relativeCohomology.map F F 2 ⟨Prod.snd, continuous_snd⟩
      (mapsTo_preimage Prod.snd ({0}ᶜ : Set ℂ)) (complexClass F))
  have c₀ : relativeCohomology.map F F (2 * (m + 1)) f hf₀
      (relativeCohomology.map F F (2 * (m + 1)) P₀ (mapsTo_preimage P₀ D₀) (A₀.thomClass F)) =
      relativeCohomology.map F F (2 * (m + 1)) s (mapsTo_preimage _ _)
        (relativeCohomology.map F F (2 * (m + 1)) ⟨Prod.fst, continuous_fst⟩
          (mapsTo_preimage Prod.fst ({0}ᶜ : Set (Fin (m + 1) → ℂ))) (originClass F m)) :=
    (relativeCohomology.map_map F F (2 * (m + 1)) P₀ f (mapsTo_preimage P₀ D₀) hf₀ _ hf₀).trans
      ((A₀.map_thomClass_of_fibre (π := p₀) (L := .id ℂ _) Function.injective_id e₀ hf₀ hp₀).trans
        (relativeCohomology.map_map F F (2 * (m + 1)) ⟨Prod.fst, continuous_fst⟩ s
          (mapsTo_preimage _ _) (mapsTo_preimage _ _) _ hp₀).symm)
  have hp₁' : MapsTo (oneCoord.comp p₁) S₁ ({0}ᶜ : Set ℂ) := fun _ hv => hv
  have c₁ : relativeCohomology.map F F 2 f hf₁
      (relativeCohomology.map F F 2 P₁ (mapsTo_preimage P₁ D₁) (A₁.thomClass F)) =
      relativeCohomology.map F F 2 s (mapsTo_preimage _ _)
        (relativeCohomology.map F F 2 ⟨Prod.snd, continuous_snd⟩
          (mapsTo_preimage Prod.snd ({0}ᶜ : Set ℂ)) (complexClass F)) :=
    (relativeCohomology.map_map F F 2 P₁ f (mapsTo_preimage P₁ D₁) hf₁ _ hf₁).trans
      ((A₁.map_thomClass_of_fibre (π := p₁) (L := .id ℂ _) Function.injective_id e₁ hf₁ hp₁).trans
        ((relativeCohomology.map_map F F 2 oneCoord p₁ mapsTo_oneCoord hp₁ (complexClass F)
          hp₁').trans (relativeCohomology.map_map F F 2 ⟨Prod.snd, continuous_snd⟩ s
            (mapsTo_preimage _ _) (mapsTo_preimage _ _) (complexClass F) hp₁').symm))
  have hf : MapsTo f ({0}ᶜ : Set (Fin (m + 1 + 1) → ℂ)) (P₀ ⁻¹' D₀ ∪ P₁ ⁻¹' D₁) :=
    fun v hv => hf₀.union_union hf₁ (hid hv)
  refine (relativeCohomology.map_map F F (2 * (m + 1) + 2) (ContinuousMap.id W)
    ((A.chart i).fibre x) h.mapsTo ((A.chart i).mapsTo_fibre x) _ hf).trans ?_
  refine (relativeCohomology.map_map F F (2 * (m + 1) + 2) f (ContinuousMap.id _)
    (hf₀.union_union hf₁) hid _ hf).symm.trans ?_
  refine (congrArg _ (hl.trans ((congrArg₂ (fun a b => triadCupProduct (LinearMap.mul F F) hS₀ hS₁
    a b) c₀ c₁).trans hr.symm))).trans ?_
  exact relativeCohomology.map_map F F (2 * (m + 1) + 2) s (ContinuousMap.id _) _ hid _
    (mapsTo_complexSplitLast (m + 1))

/-- **The Euler class of a sum is the product of the Euler classes.** -/
theorem euler_eq_cup {z : C(B, W)} {z₀ : C(B₀, W₀)} {z₁ : C(B₁, W₁)} {f₀ : C(B, B₀)} {f₁ : C(B, B₁)}
    (h₀ : P₀.comp z = z₀.comp f₀) (h₁ : P₁.comp z = z₁.comp f₁) :
    A.euler F z = cupProductB (LinearMap.mul F F)
      (singularCohomologyB.map F F (2 * (m + 1)) f₀ (A₀.euler F z₀))
      (singularCohomologyB.map F F 2 f₁ (A₁.euler F z₁)) := by
  have e := congrArg (relativeCohomology.forget F W F D (2 * (m + 1) + 2))
    h.triadCupProduct_eq_thomClass
  rw [relativeCohomology.forget_map, singularCohomologyB.map_id, LinearMap.id_apply,
    forget_triadCupProduct, relativeCohomology.forget_map, relativeCohomology.forget_map] at e
  refine (congrArg (singularCohomologyB.map F F (2 * (m + 1) + 2) z) e.symm).trans ?_
  rw [singularCohomologyB.map_cupProductB, singularCohomologyB.map_map,
    singularCohomologyB.map_map, h₀, h₁, ← singularCohomologyB.map_map,
    ← singularCohomologyB.map_map]
  rfl

end IsSplit

end OpenCochains.OrbiAtlas
