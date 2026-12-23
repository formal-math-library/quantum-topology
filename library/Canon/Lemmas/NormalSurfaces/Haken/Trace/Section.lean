/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Deck
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Sheets

/-!
# Sections over the lifts of an injective set

On a closed set of the glued space, a cocycle in a group that is given between the lifts of
points with one image has a section, constant near each point, as soon as the loops of the set
that are null in the space are null in the set: the lifted components carry no monodromy.

* `NormalSurfaces.Haken.OverPoint`: the points of the tetrahedra over a set.
* `NormalSurfaces.Haken.exists_section`: the section.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set Topology TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {g : TetrahedralGluing τ}

/-- The points of the tetrahedra over a set of the glued space. -/
abbrev OverPoint (g : TetrahedralGluing τ) (Z : Set g.space) : Type :=
  {a : Σ _ : τ, stdSimplex ℝ (Fin 4) // Quot.mk g.Glued a ∈ Z}

/-- The image of a point over a set. -/
def OverPoint.image {Z : Set g.space} (a : OverPoint g Z) : Z :=
  ⟨Quot.mk g.Glued a.1, a.2⟩

variable {Z : Set g.space}

/-- The image is continuous. -/
theorem OverPoint.continuous_image : Continuous (OverPoint.image (g := g) (Z := Z)) :=
  (continuous_quot_mk.comp continuous_subtype_val).subtype_mk _

/-- Every point of the set has a point over it. -/
theorem OverPoint.surjective_image : Function.Surjective (OverPoint.image (g := g) (Z := Z)) :=
  fun x => by
    obtain ⟨a, ha⟩ := Quot.exists_rep (r := g.Glued) x.1
    exact ⟨⟨a, ha.symm ▸ x.2⟩, Subtype.ext ha⟩

/-- The image is a closed map. -/
theorem OverPoint.isClosedMap_image [Finite τ] (hZ : IsClosed Z) :
    IsClosedMap (OverPoint.image (g := g) (Z := Z)) := by
  have := g.t2Space_space
  have : CompactSpace (OverPoint g Z) :=
    isCompact_iff_compactSpace.1 (hZ.preimage continuous_quot_mk).isCompact
  exact OverPoint.continuous_image.isClosedMap

/-- Finitely many points lie over a point. -/
theorem OverPoint.finite_fibre [Finite τ] (x : Z) :
    (OverPoint.image (g := g) ⁻¹' {x}).Finite :=
  ((Haken.finite_fibre g x.1).preimage Subtype.val_injective.injOn).subset
    fun _ ha => congrArg Subtype.val ha

variable [PathConnectedSpace g.space] (x₀ : g.space)

/-- The class of a path with renamed ends. -/
theorem pathClass_cast {u v u' v' : g.space} (hu : u' = u) (hv : v' = v) (δ : Path u v) :
    pathClass x₀ (δ.cast hu hv) = pathClass x₀ δ := by
  subst hu hv
  rw [Path.cast_rfl_rfl]

/-- The class of a constant path is trivial. -/
theorem pathClass_refl (x : g.space) : pathClass x₀ (Path.refl x) = 1 := by
  have h := pathClass_trans x₀ (Path.refl x) (Path.refl x)
  rw [Path.refl_trans_refl] at h
  exact left_eq_mul.1 h

/-- The class of a reversed path is the inverse. -/
theorem pathClass_symm {x y : g.space} (γ : Path x y) :
    pathClass x₀ γ.symm = (pathClass x₀ γ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← pathClass_trans, ← pathClass_refl x₀ x]
  exact pathClass_homotopic x₀ ⟨(Path.Homotopy.reflTransSymm γ).symm⟩

/-- The class of a path of the set, seen in the space. -/
noncomputable def classIn {x y : Z} (γ : Path x y) : FundamentalGroup g.space x₀ :=
  pathClass x₀ (γ.map continuous_subtype_val)

variable {H : Type*} [Group H]

/-- Changing from one point over an image to another moves a lift with a value by the
translation and by the cocycle. -/
noncomputable def moveMap (T : OverPoint g Z → OverPoint g Z → FundamentalGroup g.space x₀ → H)
    (a b : OverPoint g Z) (p : FundamentalGroup g.space x₀ × H) :
    FundamentalGroup g.space x₀ × H :=
  (p.1 * shift x₀ a.1 b.1, p.2 * T a b p.1)

variable (hs : SemilocallySimplyConnected g.space)
  (hinj : ∀ (x : Z) (γ : Path x x),
    (γ.map continuous_subtype_val).Homotopic (Path.refl x.1) → γ.Homotopic (Path.refl x))
  (T : OverPoint g Z → OverPoint g Z → FundamentalGroup g.space x₀ → H)
  (hmul : ∀ a b d : OverPoint g Z, a.image = b.image → b.image = d.image → ∀ h,
    T a b h * T b d (h * shift x₀ a.1 b.1) = T a d h)
  (hev : ∀ a b : OverPoint g Z, a.image = b.image →
    ∀ᶠ p in 𝓝 a ×ˢ 𝓝 b, p.1.image = p.2.image → T p.1 p.2 = T a b)

include hmul in
/-- Two moves between points over one image compose to one. -/
private theorem moveMap_comp {a b d : OverPoint g Z} (e : a.image = b.image)
    (e' : b.image = d.image) (p : FundamentalGroup g.space x₀ × H) :
    moveMap x₀ T b d (moveMap x₀ T a b p) = moveMap x₀ T a d p := by
  simp only [moveMap, mul_assoc, show shift x₀ a.1 b.1 * shift x₀ b.1 d.1 = shift x₀ a.1 d.1 by
    unfold shift; group, hmul a b d e e']

include hs hmul hev in
/-- The moves between the points over one image form a cocycle of permutations. -/
private theorem exists_movePerm :
    ∃ c : OverPoint g Z → OverPoint g Z → Equiv.Perm (FundamentalGroup g.space x₀ × H),
      (∀ {a b : OverPoint g Z}, a.image = b.image → ∀ p : FundamentalGroup g.space x₀ × H,
        c a b p = moveMap x₀ T b a p) ∧
      (∀ {a b : OverPoint g Z}, a.image = b.image → ∀ p : FundamentalGroup g.space x₀ × H,
        (c a b).symm p = moveMap x₀ T a b p) ∧
      IsSheetCocycle OverPoint.image c := by
  classical
  have hσ : ∀ a b d : OverPoint g Z, shift x₀ a.1 b.1 * shift x₀ b.1 d.1 = shift x₀ a.1 d.1 :=
    fun a b d => by unfold shift; group
  have hcomp : ∀ a b d : OverPoint g Z, a.image = b.image → b.image = d.image → ∀ p,
      moveMap x₀ T b d (moveMap x₀ T a b p) = moveMap x₀ T a d p :=
    fun a b d e e' => moveMap_comp x₀ T hmul e e'
  have hself : ∀ a : OverPoint g Z, ∀ p, moveMap x₀ T a a p = p := fun a p => by
    have h1 : shift x₀ a.1 a.1 = 1 := mul_inv_cancel _
    have h2 := hmul a a a rfl rfl p.1
    rw [h1, mul_one, mul_eq_left] at h2
    simp [moveMap, h1, h2]
  let c : OverPoint g Z → OverPoint g Z → Equiv.Perm (FundamentalGroup g.space x₀ × H) :=
    fun a b => if e : a.image = b.image then
      { toFun := moveMap x₀ T b a
        invFun := moveMap x₀ T a b
        left_inv := fun p => by rw [hcomp b a b e.symm e, hself]
        right_inv := fun p => by rw [hcomp a b a e e.symm, hself] }
    else 1
  have hc : ∀ {a b : OverPoint g Z}, a.image = b.image → ∀ p,
      c a b p = moveMap x₀ T b a p := fun e p => by
    simp only [c, dif_pos e]
    rfl
  have hc' : ∀ {a b : OverPoint g Z}, a.image = b.image → ∀ p,
      (c a b).symm p = moveMap x₀ T a b p := fun e p => by
    simp only [c, dif_pos e]
    rfl
  have hsheet : IsSheetCocycle OverPoint.image c := by
    refine ⟨fun a b d e e' => Equiv.ext fun p => ?_, fun a b e => ?_⟩
    · rw [Equiv.Perm.mul_apply, hc e', hc e, hc (e.trans e'), hcomp d b a e'.symm e.symm]
    · have hval : Tendsto (fun p : OverPoint g Z × OverPoint g Z => (p.1.1, p.2.1))
          (𝓝 a ×ˢ 𝓝 b) (𝓝 a.1 ×ˢ 𝓝 b.1) :=
        (continuous_subtype_val.tendsto a).prodMap (continuous_subtype_val.tendsto b)
      have hsw : Tendsto (fun p : OverPoint g Z × OverPoint g Z => (p.2, p.1))
          (𝓝 a ×ˢ 𝓝 b) (𝓝 b ×ˢ 𝓝 a) := tendsto_snd.prodMk tendsto_fst
      filter_upwards [hval.eventually (eventually_shift_eq x₀ hs (congrArg Subtype.val e)),
        hsw.eventually (hev b a e.symm)] with p hp hp' hpe
      refine Equiv.ext fun w => ?_
      have h1 := hp (congrArg Subtype.val hpe)
      have h2 : shift x₀ p.2.1 p.1.1 = shift x₀ b.1 a.1 := by
        rw [show shift x₀ p.2.1 p.1.1 = (shift x₀ p.1.1 p.2.1)⁻¹ by unfold shift; group, h1]
        unfold shift; group
      simp only [hc hpe, hc e, moveMap, h2, hp' hpe.symm]
  exact ⟨c, hc, hc', hsheet⟩

variable {c : OverPoint g Z → OverPoint g Z → Equiv.Perm (FundamentalGroup g.space x₀ × H)}
  (hsheet : IsSheetCocycle OverPoint.image c) [Finite τ] (hZ : IsClosed Z)

/-- The transport of a lift with a value along a path of the set. -/
private noncomputable def moveAlong {x y : Z} (γ : Path x y)
    (p : FundamentalGroup g.space x₀ × H) : FundamentalGroup g.space x₀ × H :=
  (transportValue (hsheet.isLocalCocycle OverPoint.finite_fibre OverPoint.surjective_image
    (OverPoint.isClosedMap_image (g := g) hZ)) γ).symm p

omit [PathConnectedSpace g.space] [Group H] in
/-- The transport along a composite path. -/
private theorem moveAlong_trans {x y z : Z} (γ : Path x y) (γ' : Path y z)
    (p : FundamentalGroup g.space x₀ × H) : moveAlong x₀ hsheet hZ (γ.trans γ') p =
      moveAlong x₀ hsheet hZ γ' (moveAlong x₀ hsheet hZ γ p) := by
  simp only [moveAlong, transportValue_trans]
  rfl

include hs in
/-- The lift of a path moves by the class of the path. -/
private theorem fst_moveAlong
    (hc : ∀ {a b : OverPoint g Z}, a.image = b.image →
      ∀ p : FundamentalGroup g.space x₀ × H, c a b p = moveMap x₀ T b a p)
    (hc' : ∀ {a b : OverPoint g Z}, a.image = b.image →
      ∀ p : FundamentalGroup g.space x₀ × H, (c a b).symm p = moveMap x₀ T a b p)
    {x y : Z} (γ : Path x y) :
    let s := Function.surjInv (OverPoint.surjective_image (g := g) (Z := Z))
    ∀ p, (moveAlong x₀ hsheet hZ γ p).1 =
      p.1 * place x₀ (s x).1 * classIn x₀ γ * (place x₀ (s y).1)⁻¹ := by
  intro _
  have hsurj : Function.Surjective (OverPoint.image (g := g) (Z := Z)) :=
    OverPoint.surjective_image
  have hclosed := OverPoint.isClosedMap_image (g := g) hZ
  have hfin := OverPoint.finite_fibre (g := g) (Z := Z)
  set φ := hsheet.cocycle hfin hsurj
  have hφ : IsLocalCocycle φ := hsheet.isLocalCocycle hfin hsurj hclosed
  set s := Function.surjInv hsurj
  have hs' : ∀ x, (s x).image = x := Function.surjInv_eq hsurj
  refine path_induction (P := fun x y γ => ∀ p, (moveAlong x₀ hsheet hZ γ p).1 =
    p.1 * place x₀ (s x).1 * classIn x₀ γ * (place x₀ (s y).1)⁻¹) ?_ ?_ ?_ γ
  · intro u v γ γ' h hγ p
    have : classIn x₀ γ = classIn x₀ γ' :=
      pathClass_homotopic x₀ (h.map ⟨_, continuous_subtype_val⟩)
    simp only [moveAlong, ← transportValue_homotopic hφ h, ← this]
    exact hγ p
  · intro u v w γ γ' h h' p
    rw [moveAlong_trans, h', h, classIn, classIn, classIn, Path.map_trans, pathClass_trans]
    group
  · intro x
    obtain ⟨U, hU, hUs⟩ := hs x.1
    obtain ⟨O, hO, hOt⟩ := exists_transportValue_eq hφ x
    let M : OverPoint g Z → Set (OverPoint g Z) := fun a =>
      {b | ∀ e : a.image = x, ∃ δ : Path x.1 b.image.1, (∀ r, δ r ∈ U) ∧
        place x₀ a.1 * pathClass x₀ δ = place x₀ b.1}
    have hM : ∀ a, a.image = x → M a ∈ 𝓝 a := fun a ha => by
      have hU' : U ∈ 𝓝 (Quot.mk g.Glued a.1) := by
        rw [← show _ = x.1 from congrArg Subtype.val ha] at hU
        exact hU
      filter_upwards [(continuous_subtype_val.tendsto a).eventually
        (eventually_short_path x₀ a.1 hU')] with b hb e
      obtain ⟨δ, hδ, hδ'⟩ := hb
      refine ⟨δ.cast (congrArg Subtype.val e).symm rfl, hδ, ?_⟩
      exact (congrArg (place x₀ a.1 * ·) (pathClass_cast x₀ _ _ δ)).trans hδ'
    refine ⟨O ∩ Subtype.val ⁻¹' U ∩
      {y | ∃ a : OverPoint g Z, a.image = x ∧ s y ∈ M a ∧ φ x y = c (s x) a},
      inter_mem (inter_mem hO (continuous_subtype_val.continuousAt.preimage_mem_nhds hU))
        (hsheet.eventually_cocycle_eq hfin hsurj hclosed hM), fun u v γ hγ p => ?_⟩
    have hu := (hγ 0).2
    have hv := (hγ 1).2
    rw [γ.source] at hu
    rw [γ.target] at hv
    obtain ⟨a, ha, hma, hxu⟩ := hu
    obtain ⟨b, hb, hmb, hxv⟩ := hv
    obtain ⟨δ, hδ, hδ'⟩ := hma ha
    obtain ⟨δ', hδ₂, hδ₂'⟩ := hmb hb
    have hL : pathClass x₀ δ * classIn x₀ γ = pathClass x₀ δ' := by
      rw [← pathClass_cast x₀ rfl (congrArg Subtype.val (hs' u)).symm δ,
        ← pathClass_cast x₀ rfl (congrArg Subtype.val (hs' v)).symm δ', classIn,
        ← pathClass_trans]
      refine pathClass_homotopic x₀ (hUs _ _ (fun r => ?_) fun r => hδ₂ r)
      rw [Path.trans_apply]
      split_ifs
      · exact hδ _
      · exact (hγ _).1.2
    show ((transportValue hφ γ).symm p).1 = _
    rw [hOt γ fun r => (hγ r).1.1, hxu, hxv]
    show ((c (s x) b).symm ((c (s x) a) p)).1 = _
    rw [hc ((hs' x).trans ha.symm), hc' ((hs' x).trans hb.symm)]
    simp only [moveMap, shift]
    rw [← hδ', ← hδ₂', ← hL]
    group

include hs hinj in
/-- The transports have a common section of values. -/
private theorem exists_transportSection
    (hc : ∀ {a b : OverPoint g Z}, a.image = b.image →
      ∀ p : FundamentalGroup g.space x₀ × H, c a b p = moveMap x₀ T b a p)
    (hc' : ∀ {a b : OverPoint g Z}, a.image = b.image →
      ∀ p : FundamentalGroup g.space x₀ × H, (c a b).symm p = moveMap x₀ T a b p) :
    ∃ A₀ : Z → FundamentalGroup g.space x₀ → H, ∀ {x y : Z} (γ : Path x y) k,
      moveAlong x₀ hsheet hZ γ (k, A₀ x k) =
        ((moveAlong x₀ hsheet hZ γ (k, 1)).1, A₀ y (moveAlong x₀ hsheet hZ γ (k, 1)).1) := by
  classical
  have hsurj : Function.Surjective (OverPoint.image (g := g) (Z := Z)) :=
    OverPoint.surjective_image
  have hclosed := OverPoint.isClosedMap_image (g := g) hZ
  have hfin := OverPoint.finite_fibre (g := g) (Z := Z)
  set φ := hsheet.cocycle hfin hsurj
  have hφ : IsLocalCocycle φ := hsheet.isLocalCocycle hfin hsurj hclosed
  set s := Function.surjInv hsurj
  have hs' : ∀ x, (s x).image = x := Function.surjInv_eq hsurj
  let act : ∀ {x y : Z}, Path x y → FundamentalGroup g.space x₀ × H →
      FundamentalGroup g.space x₀ × H := fun γ p => moveAlong x₀ hsheet hZ γ p
  have hact : ∀ {x y z : Z} (γ : Path x y) (γ' : Path y z) p,
      act (γ.trans γ') p = act γ' (act γ p) := moveAlong_trans x₀ hsheet hZ
  have hfst : ∀ {x y : Z} (γ : Path x y) p, (act γ p).1 =
      p.1 * place x₀ (s x).1 * classIn x₀ γ * (place x₀ (s y).1)⁻¹ :=
    fun γ p => fst_moveAlong x₀ hs T hsheet hZ hc hc' γ p
  -- two paths that move a lift alike have one transport
  have huniq : ∀ {x y : Z} (γ γ' : Path x y) p p', p.1 = p'.1 → (act γ p).1 = (act γ' p').1 →
      ∀ w, act γ w = act γ' w := by
    intro x y γ γ' p p' hp h w
    rw [hfst, hfst, hp] at h
    have hL : classIn x₀ γ = classIn x₀ γ' := mul_left_cancel (mul_right_cancel h)
    have hloop : (γ.trans γ'.symm).Homotopic (Path.refl x) := hinj x _
      (homotopic_refl_of_pathClass_eq_one x₀ (by
        rw [Path.map_trans, ← Path.map_symm, pathClass_trans, pathClass_symm]
        exact mul_inv_eq_one.2 hL))
    have hT := transportValue_homotopic hφ hloop
    rw [transportValue_trans, transportValue_refl] at hT
    have hT' := transportValue_homotopic hφ (show (γ'.trans γ'.symm).Homotopic (Path.refl x) from
      ⟨(Path.Homotopy.reflTransSymm γ').symm⟩)
    rw [transportValue_trans, transportValue_refl, ← hT] at hT'
    simp only [act, moveAlong, mul_right_cancel hT']
  let S : Setoid (Z × FundamentalGroup g.space x₀) :=
    { r := fun w w' => ∃ γ : Path w.1 w'.1,
        w'.2 = w.2 * place x₀ (s w.1).1 * classIn x₀ γ * (place x₀ (s w'.1).1)⁻¹
      iseqv := ⟨fun w => ⟨Path.refl _, by
          rw [classIn, show (Path.refl w.1).map continuous_subtype_val = Path.refl w.1.1 from rfl,
            pathClass_refl]
          group⟩,
        fun {w w'} ⟨γ, e⟩ => ⟨γ.symm, by
          rw [classIn, ← Path.map_symm, pathClass_symm, e, ← classIn]
          group⟩,
        fun {w w' w''} ⟨γ, e⟩ ⟨γ', e'⟩ => ⟨γ.trans γ', by
          rw [classIn, Path.map_trans, pathClass_trans, e', e, ← classIn, ← classIn]
          group⟩⟩ }
  have hout : ∀ w, S (Quotient.mk S w).out w := fun w => Quotient.mk_out (s := S) w
  let A₀ : Z → FundamentalGroup g.space x₀ → H := fun x k =>
    (act (hout (x, k)).choose ((Quotient.mk S (x, k)).out.2, 1)).2
  have hA₀ : ∀ {x y : Z} (γ : Path x y) k,
      act γ (k, A₀ x k) = ((act γ (k, 1)).1, A₀ y (act γ (k, 1)).1) := by
    intro x y γ k
    set k' := (act γ (k, 1)).1 with hk'
    have h1 : (act γ (k, A₀ x k)).1 = k' := by rw [hk', hfst, hfst]
    refine Prod.ext h1 ?_
    have hrel : S (x, k) (y, k') := ⟨γ, (hfst γ (k, 1))⟩
    have hq : (Quotient.mk S (x, k)).out = (Quotient.mk S (y, k')).out :=
      congrArg Quotient.out (Quotient.sound hrel)
    have key : ∀ w : Z × FundamentalGroup g.space x₀, S w (y, k') →
        w = (Quotient.mk S (x, k)).out → ∀ γ₁ : Path w.1 y,
        k' = w.2 * place x₀ (s w.1).1 * classIn x₀ γ₁ * (place x₀ (s y).1)⁻¹ →
        (act γ (k, A₀ x k)).2 = (act γ₁ (w.2, 1)).2 := by
      rintro w - rfl γ₁ hγ₁
      have h0 := (hout (x, k)).choose_spec
      have e : act (hout (x, k)).choose ((Quotient.mk S (x, k)).out.2, 1) = (k, A₀ x k) :=
        Prod.ext (by rw [hfst]; exact h0.symm) rfl
      rw [← e, ← hact]
      refine congrArg Prod.snd (huniq _ _ ((Quotient.mk S (x, k)).out.2, 1)
        ((Quotient.mk S (x, k)).out.2, 1) rfl ?_ _)
      rw [hact, e, h1, hfst]
      exact hγ₁
    exact key _ (hout (y, k')) hq.symm _ (hout (y, k')).choose_spec
  exact ⟨A₀, hA₀⟩

variable [LocallyPathConnectedSpace Z]

include hs hinj hmul hev hZ in
/-- **Lifted components of an injective set have sections of every cocycle.** -/
theorem exists_section :
    ∃ A : OverPoint g Z → FundamentalGroup g.space x₀ → H,
      (∀ a b : OverPoint g Z, a.image = b.image → ∀ h,
        A b (h * shift x₀ a.1 b.1) = A a h * T a b h) ∧
      ∀ a, ∀ᶠ b in 𝓝 a, A b = A a := by
  classical
  have hσ : ∀ a b d : OverPoint g Z, shift x₀ a.1 b.1 * shift x₀ b.1 d.1 = shift x₀ a.1 d.1 :=
    fun a b d => by unfold shift; group
  obtain ⟨c, hc, hc', hsheet⟩ := exists_movePerm x₀ hs T hmul hev
  have hsurj : Function.Surjective (OverPoint.image (g := g) (Z := Z)) :=
    OverPoint.surjective_image
  have hclosed := OverPoint.isClosedMap_image (g := g) hZ
  have hfin := OverPoint.finite_fibre (g := g) (Z := Z)
  set φ := hsheet.cocycle hfin hsurj
  have hφ : IsLocalCocycle φ := hsheet.isLocalCocycle hfin hsurj hclosed
  set s := Function.surjInv hsurj
  have hs' : ∀ x, (s x).image = x := Function.surjInv_eq hsurj
  obtain ⟨A₀, hA₀⟩ := exists_transportSection x₀ hs hinj T hsheet hZ hc hc'
  refine ⟨fun a k => (moveMap x₀ T (s a.image) a
    (k * shift x₀ a.1 (s a.image).1, A₀ a.image (k * shift x₀ a.1 (s a.image).1))).2,
    fun a b e k => ?_, fun a => ?_⟩
  · have e' : k * shift x₀ a.1 b.1 * shift x₀ b.1 (s b.image).1 =
        k * shift x₀ a.1 (s a.image).1 := by rw [e, mul_assoc, hσ]
    simp only [e']
    rw [← e, ← moveMap_comp x₀ T hmul (hs' a.image) e]
    show _ = _ * T a b k
    simp only [moveMap, mul_assoc, hσ]
    simp [shift]
  · obtain ⟨O, hO, hOt⟩ := exists_transportValue_eq hφ a.image
    set x := a.image with hx
    have hN : ∀ d : OverPoint g Z, d.image = x → hsheet.sheet hfin x d ∈ 𝓝 d := fun d hd =>
      ((hsheet.exists_sheets hfin x).choose_spec d hd).1
    obtain ⟨P, hP, hPsub, hPc⟩ : ∃ P ∈ 𝓝 x, P ⊆ O ∩
        {y | ∃ d : OverPoint g Z, d.image = x ∧ s y ∈ hsheet.sheet hfin x d ∧ φ x y = c (s x) d} ∧
          IsPathConnected P := by
      obtain ⟨P, ⟨hP, hPc⟩, hsub⟩ := (path_connected_basis x).mem_iff.1
        (inter_mem hO (hsheet.eventually_cocycle_eq hfin hsurj hclosed hN))
      exact ⟨P, hP, hsub, hPc⟩
    filter_upwards [hN a rfl, OverPoint.continuous_image.continuousAt.preimage_mem_nhds hP]
      with b hb hbP
    obtain ⟨γ, hγ⟩ := hPc.joinedIn x (mem_of_mem_nhds hP) b.image hbP
    obtain ⟨d, hd, hsd, hxy⟩ := (hPsub hbP).2
    have hbs : shift x₀ b.1 (s b.image).1 = shift x₀ a.1 d.1 ∧
        ∀ p, moveMap x₀ T (s b.image) b p = moveMap x₀ T d a p := by
      have h := ((hsheet.exists_sheets hfin x).choose_spec a rfl).2 d hd b hb _ hsd
        (hs' b.image).symm
      have hp : ∀ p, moveMap x₀ T (s b.image) b p = moveMap x₀ T d a p := fun p => by
        rw [← hc (hs' b.image).symm, ← hc hd.symm, h]
      refine ⟨?_, hp⟩
      have := congrArg Prod.fst (hp (1, 1))
      simp only [moveMap, one_mul] at this
      rw [show shift x₀ b.1 (s b.image).1 = (shift x₀ (s b.image).1 b.1)⁻¹ by unfold shift; group,
        this]
      unfold shift
      group
    funext k
    rw [hbs.2, hbs.1]
    have hγa : ∀ p, moveAlong x₀ hsheet hZ γ p = moveMap x₀ T (s x) d p := fun p => by
      show (transportValue hφ γ).symm p = _
      rw [hOt γ fun r => (hPsub (hγ r)).1, hxy, hφ.self, inv_one, one_mul,
        hc' ((hs' x).trans hd.symm)]
    have hk : k * shift x₀ a.1 (s x).1 * shift x₀ (s x).1 d.1 = k * shift x₀ a.1 d.1 := by
      rw [mul_assoc, hσ]
    have key := hA₀ γ (k * shift x₀ a.1 (s x).1)
    rw [hγa, hγa] at key
    simp only [moveMap, hk] at key
    rw [show moveMap x₀ T (s x) a (k * shift x₀ a.1 (s x).1, A₀ x (k * shift x₀ a.1 (s x).1)) =
      moveMap x₀ T d a (moveMap x₀ T (s x) d (k * shift x₀ a.1 (s x).1,
        A₀ x (k * shift x₀ a.1 (s x).1))) from
          (moveMap_comp x₀ T hmul ((hs' x).trans hd.symm) hd _).symm]
    simp only [moveMap, hk, (Prod.ext_iff.1 key).2]

end NormalSurfaces.Haken
