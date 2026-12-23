/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Section

/-!
# Homomorphisms of an injective set, cut along the faces

On a set whose null loops in the space are null in it, a homomorphism of the fundamental group to
a commutative group is carried by a cocycle between the points of the tetrahedra with one image.
A cocycle above it in another group gives a lift of the homomorphism.

* `NormalSurfaces.Haken.loopChar`: the homomorphism read on the classes in the space.
* `NormalSurfaces.Haken.exists_sheetCocycle_of_hom`: the cocycle and its property.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set Topology TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {g : TetrahedralGluing τ} {Z : Set g.space} [PathConnectedSpace g.space]
  (x₀ : g.space)

/-- The class of a composite path of the set. -/
theorem classIn_trans {u v w : Z} (γ : Path u v) (δ : Path v w) :
    classIn x₀ (γ.trans δ) = classIn x₀ γ * classIn x₀ δ := by
  rw [classIn, Path.map_trans, pathClass_trans]
  rfl

/-- The class of a reversed path of the set. -/
theorem classIn_symm {u v : Z} (γ : Path u v) : classIn x₀ γ.symm = (classIn x₀ γ)⁻¹ := by
  rw [classIn, ← Path.map_symm, pathClass_symm]
  rfl

/-- The class of a constant path of the set. -/
theorem classIn_refl (u : Z) : classIn x₀ (Path.refl u) = 1 :=
  pathClass_refl x₀ u.1

/-- The class of a path of the set with renamed ends. -/
theorem classIn_cast {u v u' v' : Z} (hu : u' = u) (hv : v' = v) (γ : Path u v) :
    classIn x₀ (γ.cast hu hv) = classIn x₀ γ := by
  subst hu hv
  rfl

/-- The classes of the paths from a point to the image, read at the place of a point over it. -/
noncomputable def reached (x : Z) (a : OverPoint g Z) : Set (FundamentalGroup g.space x₀) :=
  {k | ∃ γ : Path x a.image, classIn x₀ γ * (place x₀ a.1)⁻¹ = k}

/-- The classes are constant near each point. -/
theorem eventually_reached_eq (hs : SemilocallySimplyConnected g.space)
    [LocallyPathConnectedSpace Z] (x : Z) (a : OverPoint g Z) :
    ∀ᶠ b in 𝓝 a, reached x₀ x b = reached x₀ x a := by
  obtain ⟨U, hU, hUs⟩ := hs a.image.1
  obtain ⟨P, ⟨hP, hPc⟩, hPU⟩ := (path_connected_basis a.image).mem_iff.1
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
  filter_upwards [OverPoint.continuous_image.continuousAt.preimage_mem_nhds hP,
    (continuous_subtype_val.tendsto a).eventually (eventually_short_path x₀ a.1 hU)] with b hb hd
  obtain ⟨δ, hδ, hδ'⟩ := hd
  obtain ⟨γ, hγ⟩ := hPc.joinedIn a.image (mem_of_mem_nhds hP) b.image hb
  have e : classIn x₀ γ = pathClass x₀ δ :=
    pathClass_homotopic x₀ (hUs _ _ (fun r => hPU (hγ r)) hδ)
  refine Set.ext fun k => ⟨fun ⟨β, hβ⟩ => ⟨β.trans γ.symm, ?_⟩, fun ⟨β, hβ⟩ => ⟨β.trans γ, ?_⟩⟩
  · rw [← hβ, classIn_trans, classIn_symm, e, ← hδ']
    group
  · rw [← hβ, classIn_trans, e, ← hδ']
    group

section Loops

variable {x : Z} {B : Type} [CommGroup B] (χ : FundamentalGroup Z x →* B)

open Classical in
/-- A homomorphism of the loops of the set, read on their classes in the space. -/
noncomputable def loopChar (k : FundamentalGroup g.space x₀) : B :=
  if e : ∃ ℓ : Path x x, classIn x₀ ℓ = k then
    χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk e.choose.symm))
  else 1

variable (hinj : ∀ (y : Z) (γ : Path y y),
  (γ.map continuous_subtype_val).Homotopic (Path.refl y.1) → γ.Homotopic (Path.refl y))
include hinj

/-- The value on the class of a loop. -/
theorem loopChar_classIn (ℓ : Path x x) : loopChar x₀ χ (classIn x₀ ℓ) =
    χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ.symm)) := by
  have e : ∃ ℓ' : Path x x, classIn x₀ ℓ' = classIn x₀ ℓ := ⟨ℓ, rfl⟩
  rw [loopChar, dif_pos e]
  have hL := e.choose_spec
  generalize e.choose = ℓ' at hL ⊢
  have hnull : (ℓ'.trans ℓ.symm).Homotopic (Path.refl x) := hinj x _
    (homotopic_refl_of_pathClass_eq_one x₀
      ((classIn_trans x₀ ℓ' ℓ.symm).trans (by rw [classIn_symm, hL, mul_inv_cancel])))
  have h := Path.Homotopic.Quotient.eq.mpr hnull
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at h
  have h' : Path.Homotopic.Quotient.mk ℓ' = Path.Homotopic.Quotient.mk ℓ := by
    calc Path.Homotopic.Quotient.mk ℓ'
        = ((Path.Homotopic.Quotient.mk ℓ').trans (Path.Homotopic.Quotient.mk ℓ).symm).trans
            (Path.Homotopic.Quotient.mk ℓ) := by
          rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.trans_refl]
      _ = _ := by rw [h, Path.Homotopic.Quotient.refl_trans]
  rw [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_symm, h']

/-- The value on a product of classes of loops is the product. -/
theorem loopChar_mul {k l : FundamentalGroup g.space x₀} (hk : ∃ ℓ : Path x x, classIn x₀ ℓ = k)
    (hl : ∃ ℓ : Path x x, classIn x₀ ℓ = l) :
    loopChar x₀ χ (k * l) = loopChar x₀ χ k * loopChar x₀ χ l := by
  obtain ⟨ℓ, rfl⟩ := hk
  obtain ⟨ℓ', rfl⟩ := hl
  rw [← classIn_trans, loopChar_classIn x₀ χ hinj, loopChar_classIn x₀ χ hinj,
    loopChar_classIn x₀ χ hinj, ← map_mul, FundamentalGroup.mul_def, Path.trans_symm]
  rfl

end Loops

open Classical in
/-- A class of the paths from the point to the image, chosen for each point over it. -/
private noncomputable def chosenClass (x : Z) (a : OverPoint g Z) :
    FundamentalGroup g.space x₀ :=
  Classical.epsilon fun k => k ∈ reached x₀ x a

/-- The chosen class, moved to the place of the point. -/
private noncomputable def placedClass (x : Z) (a : OverPoint g Z) :
    FundamentalGroup g.space x₀ :=
  chosenClass x₀ x a * place x₀ a.1

/-- Two joined points close up to a loop. -/
private theorem exists_loop_between (x : Z) (a b : OverPoint g Z) {u v : Z} (ha : a.image = u)
    (hb : b.image = v) (δ : Path u v) (hne : (reached x₀ x a).Nonempty) :
    (reached x₀ x b).Nonempty ∧ ∃ ℓ : Path x x,
      classIn x₀ ℓ = placedClass x₀ x a * classIn x₀ δ * (placedClass x₀ x b)⁻¹ := by
  obtain ⟨α, hα⟩ : chosenClass x₀ x a ∈ reached x₀ x a := Classical.epsilon_spec hne
  have hne' : (reached x₀ x b).Nonempty := ⟨_, α.trans (δ.cast ha hb), rfl⟩
  obtain ⟨β, hβ⟩ : chosenClass x₀ x b ∈ reached x₀ x b := Classical.epsilon_spec hne'
  refine ⟨hne', (α.trans (δ.cast ha hb)).trans β.symm, ?_⟩
  simp only [placedClass, ← hα, ← hβ, inv_mul_cancel_right, classIn_trans, classIn_symm,
    classIn_cast]

variable {B : Type} [CommGroup B] {x : Z} (χ : FundamentalGroup Z x →* B)
  (hs : SemilocallySimplyConnected g.space)
  (hinj : ∀ (y : Z) (γ : Path y y),
    (γ.map continuous_subtype_val).Homotopic (Path.refl y.1) → γ.Homotopic (Path.refl y))

open Classical in
/-- The homomorphism read between two points over one image. -/
private noncomputable def sheetChar (a b : OverPoint g Z) : B :=
  if (reached x₀ x a).Nonempty then loopChar x₀ χ (placedClass x₀ x a * (placedClass x₀ x b)⁻¹)
  else 1

include hs hinj in
/-- The values between points over one image form a cocycle. -/
private theorem isSheetCocycle_sheetChar [LocallyPathConnectedSpace Z] :
    IsSheetCocycle OverPoint.image (sheetChar x₀ χ) := by
  have hstep : ∀ a b : OverPoint g Z, a.image = b.image → (reached x₀ x a).Nonempty →
      (reached x₀ x b).Nonempty ∧
        ∃ ℓ : Path x x, classIn x₀ ℓ = placedClass x₀ x a * (placedClass x₀ x b)⁻¹ :=
    fun a b e h => by
      have h' := exists_loop_between x₀ x a b rfl e.symm (Path.refl a.image) h
      rwa [classIn_refl, mul_one] at h'
  refine ⟨fun a b d e e' => ?_, fun a b e => ?_⟩
  · by_cases ha : (reached x₀ x a).Nonempty
    · obtain ⟨hb, hl⟩ := hstep a b e ha
      obtain ⟨-, hl'⟩ := hstep b d e' hb
      simp only [sheetChar, if_pos ha, if_pos hb, ← loopChar_mul x₀ χ hinj hl hl']
      exact congrArg _ (by group)
    · have hb : ¬ (reached x₀ x b).Nonempty := fun h => ha (hstep b a e.symm h).1
      simp only [sheetChar, if_neg ha, if_neg hb, mul_one]
  · have hev := eventually_shift_eq x₀ hs (congrArg Subtype.val e)
    filter_upwards [tendsto_fst.eventually (eventually_reached_eq x₀ hs x a),
      tendsto_snd.eventually (eventually_reached_eq x₀ hs x b),
      ((continuous_subtype_val.tendsto a).prodMap
        (continuous_subtype_val.tendsto b)).eventually hev] with p ha hb hp hpe
    have hσ : shift x₀ p.1.1 p.2.1 = shift x₀ a.1 b.1 := hp (congrArg Subtype.val hpe)
    have hκ : placedClass x₀ x p.1 * (placedClass x₀ x p.2)⁻¹ =
        placedClass x₀ x a * (placedClass x₀ x b)⁻¹ := by
      calc placedClass x₀ x p.1 * (placedClass x₀ x p.2)⁻¹
          = chosenClass x₀ x p.1 * shift x₀ p.1.1 p.2.1 * (chosenClass x₀ x p.2)⁻¹ := by
            simp only [placedClass, shift]; group
        _ = chosenClass x₀ x a * shift x₀ a.1 b.1 * (chosenClass x₀ x b)⁻¹ := by
            simp only [chosenClass, ha, hb, hσ]
        _ = _ := by simp only [placedClass, shift]; group
    simp only [sheetChar, hκ]
    by_cases h : (reached x₀ x a).Nonempty <;> simp [ha, h]

include hs hinj in
/-- Above the cocycle the transport is the homomorphism. -/
private theorem map_transportValue_eq [Finite τ] (hZ : IsClosed Z) [LocallyPathConnectedSpace Z]
    {W : Type} [Group W] (π : W →* B) {c : OverPoint g Z → OverPoint g Z → W}
    (hc : IsSheetCocycle OverPoint.image c)
    (hπ : ∀ a b, a.image = b.image → π (c a b) = sheetChar x₀ χ a b) {u v : Z} (γ : Path u v) :
    let hφ := hc.isLocalCocycle OverPoint.finite_fibre OverPoint.surjective_image
      (OverPoint.isClosedMap_image (g := g) hZ)
    let s := Function.surjInv (OverPoint.surjective_image (g := g) (Z := Z))
    (reached x₀ x (s u)).Nonempty → π (transportValue hφ γ) =
      loopChar x₀ χ (placedClass x₀ x (s u) * classIn x₀ γ * (placedClass x₀ x (s v))⁻¹) := by
  have hfin := OverPoint.finite_fibre (g := g) (Z := Z)
  have hsurj : Function.Surjective (OverPoint.image (g := g) (Z := Z)) :=
    OverPoint.surjective_image
  have hclosed := OverPoint.isClosedMap_image (g := g) hZ
  intro _ _
  have hφ := hc.isLocalCocycle hfin hsurj hclosed
  set φ := hc.cocycle hfin hsurj
  set s := Function.surjInv hsurj
  have hs' : ∀ y, (s y).image = y := Function.surjInv_eq hsurj
  refine path_induction (P := fun u v γ => (reached x₀ x (s u)).Nonempty →
    π (transportValue hφ γ) = loopChar x₀ χ (placedClass x₀ x (s u) * classIn x₀ γ *
      (placedClass x₀ x (s v))⁻¹)) ?_ ?_ ?_ γ
  · intro u v γ γ' h hγ hu
    rw [← transportValue_homotopic hφ h, hγ hu, classIn, classIn,
      pathClass_homotopic x₀ (h.map ⟨_, continuous_subtype_val⟩)]
  · intro u v w γ γ' h h' hu
    obtain ⟨hv, hl⟩ := exists_loop_between x₀ x (s u) (s v) (hs' u) (hs' v) γ hu
    obtain ⟨-, hl'⟩ := exists_loop_between x₀ x (s v) (s w) (hs' v) (hs' w) γ' hv
    rw [transportValue_trans, map_mul, h hu, h' hv, ← loopChar_mul x₀ χ hinj hl hl',
      classIn_trans]
    exact congrArg _ (by group)
  · intro z
    obtain ⟨U, hU, hUs⟩ := hs z.1
    obtain ⟨O, hO, hOt⟩ := exists_transportValue_eq hφ z
    let M : OverPoint g Z → Set (OverPoint g Z) := fun a =>
      {b | a.image = z → reached x₀ x b = reached x₀ x a ∧ ∃ δ : Path z.1 b.image.1,
        (∀ r, δ r ∈ U) ∧ place x₀ a.1 * pathClass x₀ δ = place x₀ b.1}
    have hM : ∀ a, a.image = z → M a ∈ 𝓝 a := fun a ha => by
      have hU' : U ∈ 𝓝 (Quot.mk g.Glued a.1) := by
        rw [← show _ = z.1 from congrArg Subtype.val ha] at hU
        exact hU
      filter_upwards [eventually_reached_eq x₀ hs x a,
        (continuous_subtype_val.tendsto a).eventually
          (eventually_short_path x₀ a.1 hU')] with b hr hb e
      obtain ⟨δ, hδ, hδ'⟩ := hb
      exact ⟨hr, δ.cast (congrArg Subtype.val e).symm rfl, hδ,
        (congrArg (place x₀ a.1 * ·) (pathClass_cast x₀ _ _ δ)).trans hδ'⟩
    refine ⟨O ∩ Subtype.val ⁻¹' U ∩
      {y | ∃ a : OverPoint g Z, a.image = z ∧ s y ∈ M a ∧ φ z y = c (s z) a},
      inter_mem (inter_mem hO (continuous_subtype_val.continuousAt.preimage_mem_nhds hU))
        (hc.eventually_cocycle_eq hfin hsurj hclosed hM), fun u v γ hγ hu => ?_⟩
    obtain ⟨a, ha, hma, hzu⟩ : u ∈ _ := γ.source ▸ (hγ 0).2
    obtain ⟨b, hb, hmb, hzv⟩ : v ∈ _ := γ.target ▸ (hγ 1).2
    obtain ⟨hra, δ, hδ, hδ'⟩ := hma ha
    obtain ⟨hrb, δ', hδ₂, hδ₂'⟩ := hmb hb
    have hL : pathClass x₀ δ * classIn x₀ γ = pathClass x₀ δ' := by
      rw [← pathClass_cast x₀ rfl (congrArg Subtype.val (hs' u)).symm δ,
        ← pathClass_cast x₀ rfl (congrArg Subtype.val (hs' v)).symm δ', classIn,
        ← pathClass_trans]
      refine pathClass_homotopic x₀ (hUs _ _ (fun r => ?_) fun r => hδ₂ r)
      rw [Path.trans_apply]
      split_ifs
      · exact hδ _
      · exact (hγ _).1.2
    have hval : placedClass x₀ x (s u) * classIn x₀ γ * (placedClass x₀ x (s v))⁻¹ =
        placedClass x₀ x a * (placedClass x₀ x b)⁻¹ := by
      simp only [placedClass, chosenClass, hra, hrb, ← hδ', ← hδ₂', ← hL]
      group
    rw [hOt γ fun r => (hγ r).1.1, hzu, hzv, map_mul, map_inv, hπ _ _ ((hs' z).trans ha.symm),
      hπ _ _ ((hs' z).trans hb.symm), hval,
      ← (isSheetCocycle_sheetChar x₀ χ hs hinj).mul _ a b ((hs' z).trans ha.symm)
        (ha.trans hb.symm), inv_mul_cancel_left]
    exact if_pos (hra ▸ hu)

include hs hinj in
/-- **A homomorphism of an injective set gives a cocycle on the sheets, above which only the
lifts of the homomorphism have cocycles.** -/
theorem exists_sheetCocycle_of_hom [Finite τ] (hZ : IsClosed Z) [LocallyPathConnectedSpace Z] :
    ∃ θ : OverPoint g Z → OverPoint g Z → B, IsSheetCocycle OverPoint.image θ ∧
      ∀ {W : Type} [Group W] (π : W →* B) (c : OverPoint g Z → OverPoint g Z → W),
        IsSheetCocycle OverPoint.image c →
        (∀ a b, a.image = b.image → π (c a b) = θ a b) →
        ∃ ψ : FundamentalGroup Z x →* W, π.comp ψ = χ := by
  classical
  have x₀ : g.space := x.1
  refine ⟨sheetChar x₀ χ, isSheetCocycle_sheetChar x₀ χ hs hinj, fun {W} _ π c hc hπ => ?_⟩
  have hfin := OverPoint.finite_fibre (g := g) (Z := Z)
  have hsurj : Function.Surjective (OverPoint.image (g := g) (Z := Z)) :=
    OverPoint.surjective_image
  have hclosed := OverPoint.isClosedMap_image (g := g) hZ
  have hφ := hc.isLocalCocycle hfin hsurj hclosed
  set φ := hc.cocycle hfin hsurj
  set s := Function.surjInv hsurj
  have hs' : ∀ y, (s y).image = y := Function.surjInv_eq hsurj
  refine ⟨MonoidHom.mk' (fun p : FundamentalGroup Z x =>
    (hφ.isCoveringMap.monodromy (FundamentalGroup.toPath p).symm ⟨⟨x, 1⟩, rfl⟩).1.value)
    fun p q => ?_, MonoidHom.ext fun p => ?_⟩
  · induction p using Path.Homotopic.Quotient.ind with | mk γ =>
    induction q using Path.Homotopic.Quotient.ind with | mk γ' =>
    show transportValue hφ (γ'.trans γ).symm = transportValue hφ γ.symm * transportValue hφ γ'.symm
    rw [Path.trans_symm, transportValue_trans]
  · induction p using Path.Homotopic.Quotient.ind with | mk γ =>
    show π (transportValue hφ γ.symm) = _
    have hx : (reached x₀ x (s x)).Nonempty :=
      ⟨_, (Path.refl x).cast rfl (hs' x), rfl⟩
    obtain ⟨α, hα⟩ : chosenClass x₀ x (s x) ∈ reached x₀ x (s x) := Classical.epsilon_spec hx
    have hκ : placedClass x₀ x (s x) = classIn x₀ (α.cast rfl (hs' x).symm) := by
      simp only [placedClass, ← hα, inv_mul_cancel_right, classIn_cast]
    rw [map_transportValue_eq x₀ χ hs hinj hZ π hc hπ γ.symm hx, hκ, ← classIn_symm,
      loopChar_mul x₀ χ hinj ⟨_, classIn_trans x₀ _ _⟩ ⟨_, rfl⟩,
      loopChar_mul x₀ χ hinj ⟨_, rfl⟩ ⟨_, rfl⟩, mul_right_comm,
      ← loopChar_mul x₀ χ hinj ⟨_, rfl⟩ ⟨_, rfl⟩, classIn_symm, mul_inv_cancel,
      ← classIn_refl x₀ x, ← loopChar_mul x₀ χ hinj ⟨_, rfl⟩ ⟨_, rfl⟩, classIn_refl, one_mul,
      loopChar_classIn x₀ χ hinj, Path.symm_symm]

end NormalSurfaces.Haken
