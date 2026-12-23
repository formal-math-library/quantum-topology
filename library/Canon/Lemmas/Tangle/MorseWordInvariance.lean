/-
Shears, rescalings and changes of parametrisation keep the word of a tangle diagram.
-/
import Canon.Lemmas.Tangle.MorseWordWindow
import Canon.Lemmas.Tangle.XShear
import Canon.Lemmas.Tangle.Rescale

/-!
# Moves of the box that keep the word of a diagram

The word `TangleB.IsMorseWord` of a tangle diagram records the nodes of the diagram level by
level. It does not change when the points of every level are moved along the level by an
increasing map, when the levels are relabelled by an increasing map, or when the tangle is
parametrised in another way: in each case the levels of one diagram are carried to those of
the other by a `TangleB.IsLevelMap`.

* `TangleB.IsMorseWord.xShear`: a horizontal shear keeps the word.
* `TangleB.IsMorseWord.rescale`: a rescaling of the box keeps the word.
* `TangleB.IsMorseWord.of_orientedCarrier_eq`: tangles in one box with the same oriented image
  have the same word.
-/

open Set Autonomous.WordCat
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Horizontal shears -/

section Shear

variable {T : TangleB a c} {χ : ℝ × ℝ → ℝ}

/-- The components of a sheared tangle. -/
theorem xShear_comp (T : TangleB a c) (hχ : IsXShear χ T.width) (κ : Fin a ⊕ Fin c) :
    (T.xShear χ hχ).comp κ = fun t => xShearMap χ (T.comp κ t) := by
  rcases κ with i | j <;> rfl

/-- The velocity of a component of a sheared tangle. -/
theorem deriv_xShear_comp (T : TangleB a c) (hχ : IsXShear χ T.width) (κ : Fin a ⊕ Fin c)
    (t : ℝ) : deriv ((T.xShear χ hχ).comp κ) t =
      xShearVec χ (T.comp κ t) (deriv (T.comp κ) t) := by
  rw [xShear_comp]
  exact (hasDerivAt_xShearMap hχ.contDiff
    (((T.comp_contDiff κ).differentiable (by simp)) t).hasDerivAt).deriv

/-- The points of a sheared tangle with their velocities are the images of those of the tangle
under the shear and its differential. -/
theorem mem_jets_xShear (T : TangleB a c) (hχ : IsXShear χ T.width)
    {j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j' ∈ (T.xShear χ hχ).jets ↔ ∃ j ∈ T.jets, (xShearMap χ j.1, xShearVec χ j.1 j.2) = j' := by
  rw [mem_jets_iff_comp]
  constructor
  · rintro ⟨κ, t, ht, rfl⟩
    refine ⟨(T.comp κ t, deriv (T.comp κ) t), T.mem_jets_iff_comp.2 ⟨κ, t, ht, rfl⟩, ?_⟩
    rw [deriv_xShear_comp, xShear_comp]
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨κ, t, ht, rfl⟩ := T.mem_jets_iff_comp.1 hj
    exact ⟨κ, t, ht, by rw [deriv_xShear_comp, xShear_comp]⟩

/-- The horizontal component of the image of a vector under the differential of a horizontal
shear. -/
theorem fst_xShearVec (hχ : ContDiff ℝ ∞ χ) (p v : ℝ × ℝ × ℝ) :
    (xShearVec χ p v).1 = v.1 * deriv (fun x => χ (x, p.2.2)) p.1 +
      v.2.2 * fderiv ℝ χ (p.1, p.2.2) (0, 1) := by
  have e : ((v.1, v.2.2) : ℝ × ℝ) = (v.1, 0) + v.2.2 • ((0 : ℝ), (1 : ℝ)) := by simp
  show fderiv ℝ χ (p.1, p.2.2) (v.1, v.2.2) = _
  rw [e, map_add, map_smul, fderiv_apply_fst_zero hχ, smul_eq_mul]

/-- A horizontal shear carries every level of the diagram of a tangle to the same level of the
diagram of the sheared tangle. -/
theorem isLevelMap_xShear (T : TangleB a c) (hχ : IsXShear χ T.width) (z : ℝ) :
    T.IsLevelMap (T.xShear χ hχ) (fun j => (xShearMap χ j.1, xShearVec χ j.1 j.2))
      (fun x => χ (x, z)) z z where
  strictMono := (hχ.isIncrDiffeo z).strictMono
  mem_jets_iff j' := by
    rw [mem_jets_xShear]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hz⟩
      exact ⟨j, hj, hz, rfl⟩
    · rintro ⟨j, hj, hz, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, hz⟩
  fst_eq j _ hz := by
    subst hz
    rfl
  vert j _ _ := ⟨1, one_pos, (one_mul _).symm⟩
  slope x := by
    refine ⟨deriv (fun x => χ (x, z)) x, fderiv ℝ χ (x, z) (0, 1),
      (hχ.isIncrDiffeo _).deriv_pos _, fun j _ hq hv => ?_⟩
    have h1 : j.1.1 = x := congrArg Prod.fst hq
    have h2 : j.1.2.2 = z := congrArg Prod.snd hq
    show (xShearVec χ j.1 j.2).1 / j.2.2.2 = _
    rw [fst_xShearVec hχ.contDiff, h1, h2]
    field_simp

/-- A horizontal shear carries turning points to turning points of the same kind. -/
theorem IsTurn.xShear {x z : ℝ} {top s : Bool} (h : T.IsTurn (x, z) top s)
    (hχ : IsXShear χ T.width) : (T.xShear χ hχ).IsTurn (χ (x, z), z) top s := by
  obtain ⟨κ, t, ht, hq, hv, hsec, hne, hs, huniq⟩ := h
  have hx : (T.comp κ t).1 = x := congrArg Prod.fst hq
  have hz : (T.comp κ t).2.2 = z := congrArg Prod.snd hq
  have hd := T.deriv_xShear_comp hχ κ t
  have hd1 : (deriv ((T.xShear χ hχ).comp κ) t).1 =
      (deriv (T.comp κ) t).1 * deriv (fun x => χ (x, z)) x := by
    rw [hd, fst_xShearVec hχ.contDiff, hv, hx, hz]
    ring
  have hpos := (hχ.isIncrDiffeo z).deriv_pos x
  refine ⟨κ, t, ht, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [xShear_comp]
    show (χ ((T.comp κ t).1, (T.comp κ t).2.2), (T.comp κ t).2.2) = _
    rw [hx, hz]
  · rw [hd]
    exact hv
  · have e : (fun τ => ((T.xShear χ hχ).comp κ τ).2.2) = fun τ => (T.comp κ τ).2.2 := by
      rw [xShear_comp]
      rfl
    rw [e]
    exact hsec
  · rw [hd1]
    exact mul_ne_zero hne hpos.ne'
  · rw [hd1, hs]
    exact (mul_pos_iff_of_pos_right hpos).symm
  · intro j' hj' hq'
    obtain ⟨j, hj, hqj, rfl⟩ := (T.isLevelMap_xShear hχ z).exists_of_proj_eq hj' hq'
    rw [xShear_comp]
    show xShearMap χ j.1 = xShearMap χ (T.comp κ t)
    rw [huniq j hj hqj]

end Shear

/-- A horizontal shear keeps the word. -/
theorem IsMorseWord.xShear {T : TangleB a c} {w : List (Slab RibbonCat.sig)}
    (h : T.IsMorseWord w) {χ : ℝ × ℝ → ℝ} (hχ : IsXShear χ T.width) :
    (T.xShear χ hχ).IsMorseWord w :=
  IsWordIn.of_isLevelMap (X := fun z x => χ (x, z)) (g := fun z => z) h strictMono_id
    Function.surjective_id (fun z _ => T.isLevelMap_xShear hχ z) (fun z _ => hχ.apply_zero z)
    (fun z _ => hχ.apply_width z) (fun _ _ _ _ _ _ ht => ht.xShear hχ)

/-! ### Rescalings of the box -/

section Rescale

variable {T : TangleB a c} {f g : ℝ → ℝ}

/-- The components of a rescaled tangle. -/
theorem rescale_comp (T : TangleB a c) (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (κ : Fin a ⊕ Fin c) :
    (T.rescale f g hf hg hf0 hg0).comp κ =
      fun t => (f (T.comp κ t).1, (T.comp κ t).2.1, g (T.comp κ t).2.2) := by
  rcases κ with i | j <;> rfl

/-- The velocity of a component of a rescaled tangle. -/
theorem deriv_rescale_comp (T : TangleB a c) (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (κ : Fin a ⊕ Fin c) (t : ℝ) :
    deriv ((T.rescale f g hf hg hf0 hg0).comp κ) t =
      (deriv f (T.comp κ t).1 * (deriv (T.comp κ) t).1, (deriv (T.comp κ) t).2.1,
        deriv g (T.comp κ t).2.2 * (deriv (T.comp κ) t).2.2) := by
  rw [rescale_comp]
  exact (hasDerivAt_scale (hf.hasDerivAt _) (hg.hasDerivAt _)
    (((T.comp_contDiff κ).differentiable (by simp)) t).hasDerivAt).deriv

/-- The points of a rescaled tangle with their velocities are the images of those of the tangle
under the rescaling and its differential. -/
theorem mem_jets_rescale (T : TangleB a c) (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) {j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j' ∈ (T.rescale f g hf hg hf0 hg0).jets ↔ ∃ j ∈ T.jets, ((f j.1.1, j.1.2.1, g j.1.2.2),
      (deriv f j.1.1 * j.2.1, j.2.2.1, deriv g j.1.2.2 * j.2.2.2)) = j' := by
  rw [mem_jets_iff_comp]
  constructor
  · rintro ⟨κ, t, ht, rfl⟩
    refine ⟨(T.comp κ t, deriv (T.comp κ) t), T.mem_jets_iff_comp.2 ⟨κ, t, ht, rfl⟩, ?_⟩
    rw [deriv_rescale_comp, rescale_comp]
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨κ, t, ht, rfl⟩ := T.mem_jets_iff_comp.1 hj
    exact ⟨κ, t, ht, by rw [deriv_rescale_comp, rescale_comp]⟩

/-- A rescaling `(x, y, z) ↦ (f x, y, g z)` of the box carries the level `z` of the diagram of a
tangle to the level `g z` of the diagram of the rescaled tangle. -/
theorem isLevelMap_rescale (T : TangleB a c) (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (z : ℝ) :
    T.IsLevelMap (T.rescale f g hf hg hf0 hg0) (fun j => ((f j.1.1, j.1.2.1, g j.1.2.2),
      (deriv f j.1.1 * j.2.1, j.2.2.1, deriv g j.1.2.2 * j.2.2.2))) f z (g z) where
  strictMono := hf.strictMono
  mem_jets_iff j' := by
    rw [mem_jets_rescale]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hz⟩
      exact ⟨j, hj, hg.strictMono.injective hz, rfl⟩
    · rintro ⟨j, hj, hz, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, congrArg g hz⟩
  fst_eq j _ hz := by
    subst hz
    rfl
  vert j _ _ := ⟨deriv g j.1.2.2, hg.deriv_pos _, rfl⟩
  slope x := by
    refine ⟨deriv f x / deriv g z, 0, div_pos (hf.deriv_pos _) (hg.deriv_pos _),
      fun j _ hq hv => ?_⟩
    have h1 : j.1.1 = x := congrArg Prod.fst hq
    have h2 : j.1.2.2 = z := congrArg Prod.snd hq
    have hg' := (hg.deriv_pos z).ne'
    show deriv f j.1.1 * j.2.1 / (deriv g j.1.2.2 * j.2.2.2) = _
    rw [h1, h2]
    field_simp
    ring

/-- A rescaling of the box carries turning points to turning points of the same kind. -/
theorem IsTurn.rescale {x z : ℝ} {top s : Bool} (h : T.IsTurn (x, z) top s)
    (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    (T.rescale f g hf hg hf0 hg0).IsTurn (f x, g z) top s := by
  obtain ⟨κ, t, ht, hq, hv, hsec, hne, hs, huniq⟩ := h
  have hx : (T.comp κ t).1 = x := congrArg Prod.fst hq
  have hz : (T.comp κ t).2.2 = z := congrArg Prod.snd hq
  have hd := T.deriv_rescale_comp hf hg hf0 hg0 κ t
  have hf' := hf.deriv_pos x
  have hg' := hg.deriv_pos z
  have hd1 : (deriv ((T.rescale f g hf hg hf0 hg0).comp κ) t).1 =
      deriv f x * (deriv (T.comp κ) t).1 := by
    rw [hd, hx]
  have hsec' : iteratedDeriv 2 (fun τ => ((T.rescale f g hf hg hf0 hg0).comp κ τ).2.2) t =
      deriv g z * iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2) t := by
    rw [rescale_comp]
    show iteratedDeriv 2 (fun τ => g ((fun τ => (T.comp κ τ).2.2) τ)) t = _
    rw [iteratedDeriv_two_comp hg.contDiff
      ((T.contDiff_comp_height κ).contDiffAt.of_le ENat.LEInfty.out), T.deriv_comp_height,
      hv, hz]
    ring
  refine ⟨κ, t, ht, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rescale_comp]
    show (f (T.comp κ t).1, g (T.comp κ t).2.2) = _
    rw [hx, hz]
  · rw [hd]
    show deriv g (T.comp κ t).2.2 * (deriv (T.comp κ) t).2.2 = 0
    rw [hv, mul_zero]
  · rw [hsec']
    cases top
    · exact mul_pos hg' hsec
    · exact mul_neg_of_pos_of_neg hg' hsec
  · rw [hd1]
    exact mul_ne_zero hf'.ne' hne
  · rw [hd1, hs]
    exact (mul_pos_iff_of_pos_left hf').symm
  · intro j' hj' hq'
    obtain ⟨j, hj, hqj, rfl⟩ :=
      (T.isLevelMap_rescale hf hg hf0 hg0 z).exists_of_proj_eq hj' hq'
    rw [rescale_comp]
    show (f j.1.1, j.1.2.1, g j.1.2.2) = _
    rw [huniq j hj hqj]

end Rescale

/-- A rescaling of the box keeps the word. -/
theorem IsMorseWord.rescale {T : TangleB a c} {w : List (Slab RibbonCat.sig)}
    (h : T.IsMorseWord w) {f g : ℝ → ℝ} (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) : (T.rescale f g hf hg hf0 hg0).IsMorseWord w := by
  have key := IsWordIn.of_isLevelMap (X := fun _ => f) (g := g) h hg.strictMono hg.surjective
    (fun z _ => T.isLevelMap_rescale hf hg hf0 hg0 z) (fun _ _ => hf0) (fun _ _ => rfl)
    (fun _ _ _ _ _ _ ht => ht.rescale hf hg hf0 hg0)
  rw [hg0] at key
  exact key

/-! ### Tangles with the same oriented image -/

/-- Tangles in one box with the same oriented image have the same word. -/
theorem IsMorseWord.of_orientedCarrier_eq {a' c' : ℕ} {T : TangleB a c} {T' : TangleB a' c'}
    {w : List (Slab RibbonCat.sig)} (h : T.IsMorseWord w) (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hc : T.orientedCarrier = T'.orientedCarrier) :
    T'.IsMorseWord w := by
  have key := IsWordIn.of_orientedCarrier (S := T') (d := 0) h le_rfl le_rfl fun p v _ _ => by
    have e : p + ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = p := add_zero p
    rw [e, hc]
  rw [zero_add, add_zero, hw, hh] at key
  exact key

end TangleB
