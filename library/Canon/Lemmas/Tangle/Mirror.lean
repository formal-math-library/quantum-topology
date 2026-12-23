/-
The mirror image of a tangle in the plane of the drawing: the reflection `y ↦ -y` exchanges the
two crossings and keeps the strands, the cap and the cup; it is compatible with products, tensor
products and isotopies. The first Reidemeister move for the negative crossing (Turaev's move
`T1` of Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, §1.7.7).
-/
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.FramedRound

/-!
# The mirror image of a tangle

## Main definitions

* `TangleB.mirrorPoint`: the reflection `(x, y, z) ↦ (x, -y, z)` of space in the plane `y = 0`.
* `TangleB.mirror T`: the image of the tangle `T` under this reflection.

## Main results

* `TangleB.orientedCarrier_mirror`: the oriented image of the mirror image.
* `TangleB.IsTensor.mirror`, `TangleB.IsProduct.mirror`, `TangleB.FixedEndIsotopic.mirror`,
  `TangleB.IsotopicB.mirror`, `TangleB.FreeEndIsotopic.mirror`: tensor products, products and the
  three relations of isotopy are kept by the reflection.
* `TangleB.mirror_strands`, `TangleB.mirror_cap`, `TangleB.mirror_cup`, `TangleB.mirror_crossing`:
  the mirror images of the elementary tangles.
* `TangleB.freeEndIsotopic_strands_of_isProduct_curl_neg`: the first Reidemeister move for the
  negative crossing.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### The reflection -/

/-- The reflection of space in the plane `y = 0`, the plane of the drawing. -/
def mirrorPoint (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, -p.2.1, p.2.2)

/-- The reflection is an involution. -/
theorem mirrorPoint_mirrorPoint (p : ℝ × ℝ × ℝ) : mirrorPoint (mirrorPoint p) = p := by
  simp [mirrorPoint]

/-- The reflection fixes the origin. -/
theorem mirrorPoint_zero : mirrorPoint 0 = 0 :=
  Prod.ext rfl (Prod.ext neg_zero rfl)

/-- The reflection is injective. -/
theorem mirrorPoint_injective : Function.Injective mirrorPoint := fun p q h => by
  have h2 := congrArg mirrorPoint h
  rwa [mirrorPoint_mirrorPoint, mirrorPoint_mirrorPoint] at h2

/-- The reflection commutes with multiplication by a number. -/
theorem mirrorPoint_smul (k : ℝ) (v : ℝ × ℝ × ℝ) : mirrorPoint (k • v) = k • mirrorPoint v := by
  simp [mirrorPoint]

/-- The reflection commutes with a translation along the plane `y = 0`. -/
theorem mirrorPoint_add (p : ℝ × ℝ × ℝ) (x z : ℝ) :
    mirrorPoint (p + (x, 0, z)) = mirrorPoint p + (x, 0, z) := by
  simp [mirrorPoint]

/-- The reflection keeps the open box. -/
theorem mirrorPoint_mem_openBox {w h : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ openBox w h) :
    mirrorPoint p ∈ openBox w h :=
  ⟨hp.1, hp.2.1, neg_lt_neg hp.2.2.2.1, neg_lt.1 hp.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩

/-- The reflection keeps the lines of the end points. -/
theorem mirrorPoint_mem_endLines {w h : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ endLines w h) :
    mirrorPoint p ∈ endLines w h :=
  ⟨hp.1, hp.2.1, neg_eq_zero.2 hp.2.2.1, hp.2.2.2⟩

/-- The reflection of a smooth map is smooth. -/
theorem contDiff_mirrorPoint_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : E → ℝ × ℝ × ℝ} (h : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ fun t => mirrorPoint (γ t) :=
  h.fst.prodMk (h.snd.fst.neg.prodMk h.snd.snd)

/-- The velocity of a reflected curve is the reflected velocity. -/
theorem deriv_mirrorPoint_comp {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (h : DifferentiableAt ℝ γ t) :
    deriv (fun s => mirrorPoint (γ s)) t = mirrorPoint (deriv γ t) := by
  have h1 : HasDerivAt (fun s => (γ s).1) (deriv γ t).1 t := h.hasDerivAt.fst
  have h2 : HasDerivAt (fun s => (γ s).2.1) (deriv γ t).2.1 t := h.hasDerivAt.snd.fst
  have h3 : HasDerivAt (fun s => (γ s).2.2) (deriv γ t).2.2 t := h.hasDerivAt.snd.snd
  have h4 : HasDerivAt (fun s => ((γ s).1, -(γ s).2.1, (γ s).2.2))
      ((deriv γ t).1, -(deriv γ t).2.1, (deriv γ t).2.2) t := h1.prodMk (h2.neg.prodMk h3)
  exact h4.deriv

/-! ### The mirror image -/

/-- The mirror image of a tangle in the plane `y = 0` of the drawing: every point `(x, y, z)` of
the tangle is moved to `(x, -y, z)`, so that what was in front is behind. -/
def mirror (T : TangleB a c) : TangleB a c where
  width := T.width
  height := T.height
  width_pos := T.width_pos
  height_pos := T.height_pos
  arc i t := mirrorPoint (T.arc i t)
  circle j t := mirrorPoint (T.circle j t)
  arc_contDiff i := contDiff_mirrorPoint_comp (T.arc_contDiff i)
  circle_contDiff j := contDiff_mirrorPoint_comp (T.circle_contDiff j)
  circle_periodic j t := by
    show mirrorPoint (T.circle j (t + 1)) = mirrorPoint (T.circle j t)
    rw [T.circle_periodic j t]
  arc_deriv_ne_zero i t ht h := by
    rw [deriv_mirrorPoint_comp ((T.arc_contDiff i).differentiable (by simp)).differentiableAt]
      at h
    exact T.arc_deriv_ne_zero i t ht (mirrorPoint_injective (h.trans mirrorPoint_zero.symm))
  circle_deriv_ne_zero j t h := by
    rw [deriv_mirrorPoint_comp ((T.circle_contDiff j).differentiable (by simp)).differentiableAt]
      at h
    exact T.circle_deriv_ne_zero j t (mirrorPoint_injective (h.trans mirrorPoint_zero.symm))
  arc_injective i i' t ht t' ht' h := T.arc_injective i i' t ht t' ht' (mirrorPoint_injective h)
  circle_injective j j' t ht t' ht' h :=
    T.circle_injective j j' t ht t' ht' (mirrorPoint_injective h)
  arc_ne_circle i j t ht t' h := T.arc_ne_circle i j t ht t' (mirrorPoint_injective h)
  arc_mem_openBox i t ht := mirrorPoint_mem_openBox (T.arc_mem_openBox i t ht)
  circle_mem_openBox j t := mirrorPoint_mem_openBox (T.circle_mem_openBox j t)
  arc_zero_mem i := mirrorPoint_mem_endLines (T.arc_zero_mem i)
  arc_one_mem i := mirrorPoint_mem_endLines (T.arc_one_mem i)

/-- The mirror image of the mirror image is the tangle. -/
theorem mirror_mirror (T : TangleB a c) : T.mirror.mirror = T :=
  ext_of rfl rfl (fun _ _ => mirrorPoint_mirrorPoint _) (fun _ _ => mirrorPoint_mirrorPoint _)

/-- A point with a direction lies in the oriented image of the mirror image exactly when the
reflected point with the reflected direction lies in the oriented image of the tangle. -/
theorem mem_orientedCarrier_mirror (T : TangleB a c) {p v : ℝ × ℝ × ℝ} :
    (p, v) ∈ T.mirror.orientedCarrier ↔ (mirrorPoint p, mirrorPoint v) ∈ T.orientedCarrier := by
  have ha : ∀ i t, deriv (T.mirror.arc i) t = mirrorPoint (deriv (T.arc i) t) := fun i t =>
    deriv_mirrorPoint_comp ((T.arc_contDiff i).differentiable (by simp)).differentiableAt
  have hc : ∀ j t, deriv (T.mirror.circle j) t = mirrorPoint (deriv (T.circle j) t) := fun j t =>
    deriv_mirrorPoint_comp ((T.circle_contDiff j).differentiable (by simp)).differentiableAt
  constructor
  · rintro (⟨i, t, ht, k, hk, e⟩ | ⟨j, t, k, hk, e⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [ha, ← mirrorPoint_smul, mirrorPoint_mirrorPoint,
        show mirrorPoint (T.mirror.arc i t) = T.arc i t from mirrorPoint_mirrorPoint _]
      exact T.mem_orientedCarrier_arc i ht hk
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [hc, ← mirrorPoint_smul, mirrorPoint_mirrorPoint,
        show mirrorPoint (T.mirror.circle j t) = T.circle j t from mirrorPoint_mirrorPoint _]
      exact T.mem_orientedCarrier_circle j t hk
  · rintro (⟨i, t, ht, k, hk, e⟩ | ⟨j, t, k, hk, e⟩)
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine Or.inl ⟨i, t, ht, k, hk, Prod.ext ?_ ?_⟩
      · show p = mirrorPoint (T.arc i t)
        rw [← e1, mirrorPoint_mirrorPoint]
      · show v = k • deriv (T.mirror.arc i) t
        rw [ha, ← mirrorPoint_smul, ← e2, mirrorPoint_mirrorPoint]
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine Or.inr ⟨j, t, k, hk, Prod.ext ?_ ?_⟩
      · show p = mirrorPoint (T.circle j t)
        rw [← e1, mirrorPoint_mirrorPoint]
      · show v = k • deriv (T.mirror.circle j) t
        rw [hc, ← mirrorPoint_smul, ← e2, mirrorPoint_mirrorPoint]

/-- The oriented image of the mirror image of a tangle is the reflected oriented image. -/
theorem orientedCarrier_mirror (T : TangleB a c) :
    T.mirror.orientedCarrier =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (mirrorPoint q.1, mirrorPoint q.2)) ''
        T.orientedCarrier := by
  ext ⟨p, v⟩
  rw [mem_orientedCarrier_mirror]
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    show (mirrorPoint (mirrorPoint p), mirrorPoint (mirrorPoint v)) = (p, v)
    rw [mirrorPoint_mirrorPoint, mirrorPoint_mirrorPoint]
  · rintro ⟨q, hq, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rwa [mirrorPoint_mirrorPoint, mirrorPoint_mirrorPoint]

/-! ### Tensor products and products -/

section Operations

variable {a₁ c₁ a₂ c₂ : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {T : TangleB a c}

/-- Reflecting a translate, along the plane `y = 0`, of an oriented image. -/
theorem image_mirror_image_add (S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) (x z : ℝ) :
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (mirrorPoint q.1, mirrorPoint q.2)) ''
        ((fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (x, 0, z), q.2)) '' S) =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (x, 0, z), q.2)) ''
        ((fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (mirrorPoint q.1, mirrorPoint q.2)) '' S) := by
  rw [image_image, image_image]
  refine image_congr fun q _ => ?_
  show (mirrorPoint (q.1 + (x, 0, z)), mirrorPoint q.2) = (mirrorPoint q.1 + (x, 0, z), _)
  rw [mirrorPoint_add]

/-- The mirror image of a tensor product is a tensor product of the mirror images. -/
theorem IsTensor.mirror (h : IsTensor T₁ T₂ T) : IsTensor T₁.mirror T₂.mirror T.mirror := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [orientedCarrier_mirror, orientedCarrier_mirror, orientedCarrier_mirror,
    h.orientedCarrier_eq_union, image_union, image_mirror_image_add]
  rfl

/-- The mirror image of a product is a product of the mirror images. -/
theorem IsProduct.mirror (h : IsProduct T₁ T₂ T) : IsProduct T₁.mirror T₂.mirror T.mirror := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun x v => ?_, ?_⟩
  · have e : ∀ z : ℝ, mirrorPoint (x, 0, z) = (x, 0, z) := fun z =>
      Prod.ext rfl (Prod.ext neg_zero rfl)
    rw [mem_orientedCarrier_mirror, mem_orientedCarrier_mirror, e, e]
    exact h.ends_iff x (mirrorPoint v)
  · rw [orientedCarrier_mirror, orientedCarrier_mirror, orientedCarrier_mirror,
      h.orientedCarrier_eq_union, image_union, image_mirror_image_add]
    rfl

end Operations

/-! ### Isotopies -/

section Isotopy

variable {T T' : TangleB a c}

/-- The mirror images of two tangles that differ by a change of parametrisation differ by a
change of parametrisation. -/
theorem IsReparam.mirror (h : T.IsReparam T') : T.mirror.IsReparam T'.mirror := by
  obtain ⟨hw, hh, ho⟩ := isReparam_iff_orientedCarrier_eq.1 h
  exact isReparam_iff_orientedCarrier_eq.2
    ⟨hw, hh, by rw [orientedCarrier_mirror, orientedCarrier_mirror, ho]⟩

/-- The mirror image of a rescaled tangle is the mirror image rescaled in the same way. -/
theorem IsRescaling.mirror (h : T.IsRescaling T') : T.mirror.IsRescaling T'.mirror := by
  obtain ⟨f, g, h⟩ := h
  refine ⟨f, g, IsRescalingVia.of_forall h.diffeo_fst h.diffeo_snd h.fst_zero h.fst_width
    h.snd_zero h.snd_height (fun i t => ?_) (fun j t => ?_)⟩
  · show mirrorPoint (T'.arc i t) = _
    rw [h.arc_eq i t]
    rfl
  · show mirrorPoint (T'.circle j t) = _
    rw [h.circle_eq j t]
    rfl

/-- The mirror images of the tangles of a smooth family form a smooth family. -/
theorem IsSmoothFamily.mirror {F : ℝ → TangleB a c} (hF : IsSmoothFamily F) :
    IsSmoothFamily fun s => (F s).mirror :=
  ⟨hF.1, hF.2.1, fun i => contDiff_mirrorPoint_comp (hF.2.2.1 i),
    fun j => contDiff_mirrorPoint_comp (hF.2.2.2 j)⟩

/-- The mirror images of the tangles of a family with fixed end points have fixed end points. -/
theorem HasFixedEnds.mirror {F : ℝ → TangleB a c} (hF : HasFixedEnds F) :
    HasFixedEnds fun s => (F s).mirror := fun s i =>
  ⟨congrArg mirrorPoint (hF s i).1, congrArg mirrorPoint (hF s i).2⟩

/-- The mirror images of two fixed-end isotopic tangles are fixed-end isotopic. -/
theorem FixedEndIsotopic.mirror (h : T.FixedEndIsotopic T') :
    T.mirror.FixedEndIsotopic T'.mirror := by
  obtain ⟨F, hF, hE, h0, h1⟩ := h
  exact ⟨fun s => (F s).mirror, hF.mirror, hE.mirror, h0.mirror, h1.mirror⟩

/-- The mirror images of two isotopic tangles are isotopic. -/
theorem IsotopicB.mirror (h : T.IsotopicB T') : T.mirror.IsotopicB T'.mirror := by
  obtain ⟨T₁, hr, hi⟩ := h.exists_rescaling
  exact IsotopicB.of_rescaling hr.mirror hi.mirror

/-- The mirror images of two tangles that are isotopic with free ends are isotopic with free
ends. -/
theorem FreeEndIsotopic.mirror (h : T.FreeEndIsotopic T') :
    T.mirror.FreeEndIsotopic T'.mirror := by
  obtain ⟨T₁, hr, F, hF, h0, h1⟩ := h
  exact ⟨T₁.mirror, hr.mirror, fun s => (F s).mirror, hF.mirror, h0.mirror, h1.mirror⟩

end Isotopy

/-! ### The elementary tangles -/

/-- Parallel strands lie in the plane `y = 0`: they are their own mirror image. -/
theorem mirror_strands (w : List Bool) : (strands w).mirror = strands w :=
  ext_of rfl rfl (fun i t => by
    show mirrorPoint (Curve.strand _ _ _ t) = Curve.strand _ _ _ t
    simp [mirrorPoint, Curve.strand]) fun j => j.elim0

/-- The cap lies in the plane `y = 0`: it is its own mirror image. -/
theorem mirror_cap (rightward : Bool) : (cap rightward).mirror = cap rightward :=
  ext_of rfl rfl (fun i t => by
    show mirrorPoint (Curve.bendArc _ _ _ _) = Curve.bendArc _ _ _ _
    simp [mirrorPoint, Curve.bendArc]) fun j => j.elim0

/-- The cup lies in the plane `y = 0`: it is its own mirror image. -/
theorem mirror_cup (rightward : Bool) : (cup rightward).mirror = cup rightward :=
  ext_of rfl rfl (fun i t => by
    show mirrorPoint (Curve.bendArc _ _ _ _) = Curve.bendArc _ _ _ _
    simp [mirrorPoint, Curve.bendArc]) fun j => j.elim0

/-- The mirror image of a crossing is the opposite crossing, with the same directions. -/
theorem mirror_crossing (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).mirror = crossing (!pos) up₀ up₁ :=
  ext_of rfl rfl (Fin.forall_fin_two.2
    ⟨fun t => by
      show mirrorPoint (Curve.crossArc _ _ _ _) = Curve.crossArc _ _ (crossSign (!pos)) _
      rw [crossSign_not]
      simp [mirrorPoint, Curve.crossArc],
    fun t => by
      show mirrorPoint (Curve.crossArc _ _ _ _) = Curve.crossArc _ _ (-crossSign (!pos)) _
      rw [crossSign_not]
      simp [mirrorPoint, Curve.crossArc]⟩) fun j => j.elim0

/-! ### The first Reidemeister move for the negative crossing -/

/-- The two lower levels of the curl with a negative crossing are a product: the mirror image
of the two lower levels of the curl with a positive crossing. -/
theorem isProduct_mirror_posCurlBase {a₁ c₁ a₂ c₂ : ℕ} {B : TangleB a₁ c₁} {C : TangleB a₂ c₂}
    (hB : (crossing false false false).IsTensor (strands [false]) B)
    (hC : (strands [true]).IsTensor (cup true) C) : B.IsProduct C posCurlBase.mirror := by
  have hB' := hB.mirror
  have hC' := hC.mirror
  rw [mirror_crossing, mirror_strands] at hB'
  rw [mirror_strands, mirror_cup] at hC'
  have h := (isProduct_posCurlBase hB' hC').mirror
  rwa [mirror_mirror, mirror_mirror] at h

/-- The curl with a negative crossing is a product: the mirror image of the curl with a positive
crossing. -/
theorem isProduct_mirror_posCurl {A : TangleB a c}
    (hA : (strands [true]).IsTensor (cap false) A) :
    A.IsProduct posCurlBase.mirror posCurl.mirror := by
  have hA' := hA.mirror
  rw [mirror_strands, mirror_cap] at hA'
  have h := (isProduct_posCurl hA').mirror
  rwa [mirror_mirror] at h

/-- The first Reidemeister move for products with a negative crossing: a strand with a cap
beside it, on top of a negative crossing with a strand beside it, on top of a strand with a cup
beside it, with the directions that make these three levels one arc, is isotopic with free ends
to one vertical strand, whatever tangles are taken for the tensor products and the products. -/
theorem freeEndIsotopic_strands_of_isProduct_curl_neg {a₁ c₁ a₂ c₂ a₃ c₃ : ℕ}
    {A : TangleB a₁ c₁} {B : TangleB a₂ c₂} {C : TangleB a₃ c₃} {P : TangleB a c} {Q : TangleB 1 0}
    (hA : (strands [true]).IsTensor (cap false) A)
    (hB : (crossing false false false).IsTensor (strands [false]) B)
    (hC : (strands [true]).IsTensor (cup true) C) (hP : B.IsProduct C P)
    (hQ : A.IsProduct P Q) : Q.FreeEndIsotopic (strands [true]) := by
  have hA' := hA.mirror
  have hB' := hB.mirror
  have hC' := hC.mirror
  rw [mirror_strands, mirror_cap] at hA'
  rw [mirror_crossing, mirror_strands] at hB'
  rw [mirror_strands, mirror_cup] at hC'
  have h := (freeEndIsotopic_strands_of_isProduct_curl hA' hB' hC' hP.mirror hQ.mirror).mirror
  rwa [mirror_mirror, mirror_strands] at h

end TangleB
