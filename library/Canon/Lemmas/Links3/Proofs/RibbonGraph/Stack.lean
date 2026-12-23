/-
Stacks of ribbon diagrams given by bands and by normals.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.ShownPicture
import Canon.Other.Proofs.Skein.SkeinCategory
import Canon.RibbonGraph.Stack

/-!
# Stacks of ribbon diagrams

A ribbon of a `Canon.SkeinDiagram` carries vectors along its band, a ribbon of a
`RibbonGraphB.Diagram` carries normals of its band.  A diagram of the first kind over the plane
shows one of the second kind when the cores, directions, colours and coupons are the same and
direction, band and normal form right-handed frames, as for the vertical ribbons over framed
points.  Diagrams stacked in the one way then show the diagrams stacked in the other.

## Main results

* `Published3.Links.RibbonStack.shows_of_isStack`
* `Published3.Links.RibbonStack.shows_cylinder`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff
open Canon (CouponColour CouponLabel SkeinDiagram SkeinObject)
open Canon.Skein (RibbonPicture RibbonPoint)
open RibbonGraphB (Boundary Diagram Figure det3 squeeze unitSquare)
open RibbonSkein.OtherBridge (labelArrow squarePoint)

universe u v

namespace Published3.Links.RibbonStack

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- A point or a vector of the thickened plane, as one of space. -/
def toSpace (p : (ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ := (p.1.1, p.1.2, p.2)

/-- A decorated point of a band and one of a ribbon with normals: the same place, direction and
colour, and the normal completes the direction and the band to a right-handed frame. -/
def SamePoint (d : RibbonPoint V (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((ℝ × ℝ) × ℝ))
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V) : Prop :=
  z.1 = toSpace d.framed.proj ∧ z.2.1 = toSpace d.direction.2 ∧ z.2.2.2 = d.colour ∧
    0 < det3 (toSpace d.direction.2) (toSpace d.framed.2) z.2.2.1

/-- A coupon of the two kinds: the same square up to its parameters, and the same morphism. -/
def SameCoupon (c : (Icc (0 : ℝ × ℝ) 1 → (ℝ × ℝ) × ℝ) × CouponLabel V (CouponColour V))
    (w : (unitSquare → ℝ × ℝ × ℝ) × Arrow V) : Prop :=
  RibbonGraphB.IsSameCoupon w.1 (fun q => toSpace (c.1 (squarePoint q))) ∧ w.2 = labelArrow c.2

/-- The relation holds between the elements of two sets. -/
def Covers {α β : Type*} (R : α → β → Prop) (s : Set α) (t : Set β) : Prop :=
  (∀ a ∈ s, ∃ b ∈ t, R a b) ∧ ∀ b ∈ t, ∃ a ∈ s, R a b

theorem Covers.union {α β : Type*} {R : α → β → Prop} {s s' : Set α} {t t' : Set β}
    (h : Covers R s t) (h' : Covers R s' t') : Covers R (s ∪ s') (t ∪ t') := by
  constructor
  · rintro a (ha | ha)
    · exact (h.1 a ha).imp fun b hb => ⟨.inl hb.1, hb.2⟩
    · exact (h'.1 a ha).imp fun b hb => ⟨.inr hb.1, hb.2⟩
  · rintro b (hb | hb)
    · exact (h.2 b hb).imp fun a ha => ⟨.inl ha.1, ha.2⟩
    · exact (h'.2 b hb).imp fun a ha => ⟨.inr ha.1, ha.2⟩

theorem Covers.image {α β α' β' : Type*} {R : α → β → Prop} {R' : α' → β' → Prop} {s : Set α}
    {t : Set β} (h : Covers R s t) {f : α → α'} {g : β → β'} (hfg : ∀ a b, R a b → R' (f a) (g b)) :
    Covers R' (f '' s) (g '' t) := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := h.1 a ha
    exact ⟨g b, mem_image_of_mem g hb, hfg a b hab⟩
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, hab⟩ := h.2 b hb
    exact ⟨f a, mem_image_of_mem f ha, hfg a b hab⟩

/-- The picture of a diagram of bands shows the figure of a diagram with normals. -/
def Shows (P : RibbonPicture V (CouponColour V) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((ℝ × ℝ) × ℝ))
    (F : Figure V) : Prop :=
  Covers SamePoint P.ribbons F.1 ∧ Covers SameCoupon P.coupons F.2

/-- The retraction of the thickened plane to a half halves the heights of vectors. -/
theorem toSpace_tangentMap (c : ℝ)
    (d : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((ℝ × ℝ) × ℝ)) :
    toSpace (tangentMap (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      (fun z : (ℝ × ℝ) × ℝ => (z.1, (c + z.2) / 2)) d).2 =
      ((toSpace d.2).1, (toSpace d.2).2.1, (toSpace d.2).2.2 / 2) := by
  have h : HasFDerivAt (fun t : ℝ => (c + t) / 2) ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      d.proj.2 := by
    simpa [div_eq_inv_mul] using ((hasFDerivAt_id d.proj.2).const_add c).const_mul (2 : ℝ)⁻¹
  have h' := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ)) d.proj).prodMk
    (h.hasMFDerivAt.comp d.proj (hasMFDerivAt_snd d.proj))
  refine (congrArg (fun L => toSpace (L d.2)) h'.mfderiv).trans ?_
  exact Prod.ext rfl (Prod.ext rfl (div_eq_inv_mul _ _).symm)

theorem fderiv_squeeze (top : Bool) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (squeeze top) p v = (v.1, v.2.1, v.2.2 / 2) := by
  have h : HasFDerivAt (squeeze top) ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((2 : ℝ)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
      p := by
    refine hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.fst).prodMk ?_)
    simpa [div_eq_inv_mul] using
      ((hasFDerivAt_snd.snd).const_add (RibbonGraphB.level top)).const_mul (2 : ℝ)⁻¹
  rw [h.fderiv]
  simp [div_eq_inv_mul]

/-- Retracted to a half, a picture shows the retracted figure. -/
theorem Shows.halve {P : RibbonPicture V (CouponColour V) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((ℝ × ℝ) × ℝ)}
    {F : Figure V} (h : Shows P F) (top : Bool) :
    Shows (P.map fun z : (ℝ × ℝ) × ℝ => (z.1, (RibbonGraphB.level top + z.2) / 2))
      (F.map (squeeze top)) := by
  refine ⟨h.1.image fun d z hz => ?_, h.2.image fun c w hw => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hz
    refine ⟨congrArg (squeeze top) h1, ?_, h3, ?_⟩
    · exact (fderiv_squeeze _ _ _).trans (by rw [h2]; exact (toSpace_tangentMap _ _).symm)
    · have key : ∀ a b c : ℝ × ℝ × ℝ, det3 (a.1, a.2.1, a.2.2 / 2) (b.1, b.2.1, b.2.2 / 2)
          (c.1, c.2.1, c.2.2 / 2) = det3 a b c / 2 := fun a b c => by
        simp only [det3]
        ring
      change 0 < det3 (toSpace (tangentMap _ _ _ d.direction).2)
        (toSpace (tangentMap _ _ _ d.framed).2) (fderiv ℝ (squeeze top) z.1 z.2.2.1)
      rw [toSpace_tangentMap, toSpace_tangentMap, fderiv_squeeze, key]
      exact half_pos h4
  · obtain ⟨⟨ρ, hρ, hρ'⟩, hl⟩ := hw
    exact ⟨⟨ρ, fun q => congrArg (squeeze top) (hρ q), hρ'⟩, hl⟩

variable {X Y Z : SkeinObject V 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)} {A B D : Boundary V}

/-- **Stacks agree**: diagrams stacked in the one way show the diagrams stacked in the other. -/
theorem shows_of_isStack {T : SkeinDiagram X Y} {T' : SkeinDiagram Y Z} {U : SkeinDiagram X Z}
    {F : Diagram A B} {G : Diagram B D} {H : Diagram A D} (hF : Shows T.picture F.figure)
    (hG : Shows T'.picture G.figure) (h : T.IsStack T' U) (h' : F.IsStack G H) :
    Shows U.picture H.figure := by
  have h1 := hF.halve false
  have h2 := hG.halve true
  simp only [RibbonGraphB.level, Bool.false_eq_true, if_false, if_true, zero_add,
    add_comm (1 : ℝ)] at h1 h2
  rw [SkeinDiagram.IsStack] at h
  rw [h]
  constructor
  · rw [h'.1]
    exact h1.1.union h2.1
  · rw [h'.2]
    exact h1.2.union h2.2

/-- The points of an object in the open square, with normals instead of vectors along the bands. -/
def boundary (X : SkeinObject V 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    (hX : ∀ i, (X.point i).proj ∈ RibbonGraphB.openSquare) : Boundary V where
  pts := range fun i => ((X.point i).proj, RibbonGraphB.outward (X.upward i) •
    (-(X.point i).2.2, (X.point i).2.1), X.colour i, X.upward i)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨i, rfl⟩
    exact hX i
  framing_ne_zero := by
    rintro _ ⟨i, rfl⟩ h
    have ho : RibbonGraphB.outward (X.upward i) ≠ 0 := by
      cases X.upward i <;> simp [RibbonGraphB.outward]
    have h' := (smul_eq_zero.1 h).resolve_left ho
    exact X.framing_ne_zero i
      (Prod.ext (congrArg Prod.snd h') (neg_eq_zero.1 (congrArg Prod.fst h')))
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [X.injective_proj h]

/-- Vertical bands show vertical ribbons. -/
theorem shows_cylinder (X : SkeinObject V 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    (hX : ∀ i, (X.point i).proj ∈ RibbonGraphB.openSquare) :
    Shows (X.column (CouponColour V) (Icc 0 1)) (boundary X hX).cylinder := by
  have hd : ∀ i (r y w : ℝ), 0 < r → 0 < y → 0 < det3 (0, 0, r * RibbonGraphB.outward (X.upward i))
      ((X.point i).2.1, (X.point i).2.2, 0)
      (y * (RibbonGraphB.outward (X.upward i) * -(X.point i).2.2),
        y * (RibbonGraphB.outward (X.upward i) * (X.point i).2.1), w) := fun i r y w hr hy => by
    have h : 0 < (X.point i).2.1 * (X.point i).2.1 + (X.point i).2.2 * (X.point i).2.2 := by
      refine lt_of_le_of_ne (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) fun h => ?_
      exact X.framing_ne_zero i (Prod.ext (mul_self_add_mul_self_eq_zero.1 h.symm).1
        (mul_self_add_mul_self_eq_zero.1 h.symm).2)
    refine (mul_pos (mul_pos hr hy) h).trans_eq ?_
    cases X.upward i <;> simp only [det3, RibbonGraphB.outward] <;> norm_num <;> ring
  have ho : ∀ i (r : ℝ), (if X.upward i then r else -r) =
      r * RibbonGraphB.outward (X.upward i) := fun i r => by
    cases X.upward i <;> simp [RibbonGraphB.outward]
  refine ⟨⟨?_, ?_⟩, fun _ h => h.elim, fun _ h => h.elim⟩
  · rintro _ ⟨i, t, ht, r, hr, rfl⟩
    refine ⟨_, ⟨_, mem_range_self i, t, ht, r, hr, 1, one_pos, 0, rfl⟩, rfl, ?_, rfl, ?_⟩
    · exact congrArg (fun x => ((0 : ℝ), (0 : ℝ), x)) (ho i r).symm
    · have h := hd i r 1 0 hr one_pos
      rwa [← ho] at h
  · rintro _ ⟨_, ⟨i, rfl⟩, t, ht, x, hx, y, hy, w, rfl⟩
    refine ⟨_, ⟨i, t, ht, x, hx, rfl⟩, rfl, ?_, rfl, ?_⟩
    · exact congrArg (fun x => ((0 : ℝ), (0 : ℝ), x)) (ho i x).symm
    · have h := hd i x y w hx hy
      rwa [← ho] at h

end Published3.Links.RibbonStack
