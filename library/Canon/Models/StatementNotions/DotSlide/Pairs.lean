/-
Two dots on one surface.
-/
import Canon.Lemmas.Bordism.EulerCharExamples
import Canon.Lemmas.Lasagna.ShiftedTheory
import Canon.Lemmas.Lasagna.UnlinkValues
import Canon.Models.StatementNotions.DotSlide.Composite
import Canon.Models.StatementNotions.DotSlide.DiscFill

/-!
# Two dots

Labels of even homological degree on two dots may be exchanged with the dots, and the value
depends on the dots through their centres only: one dot slides while the other is held small.
Two dots on one sheet are thus two dots on the flat disc, whose value would be a class of the
unknot in bidegree `(0, 3)`, so it vanishes in `gl₂` homology.

## Main results

* `Lasagna.Theory.of_evaluate_eq_zero_of_dots`: two dots on one sheet give zero.
* `Lasagna.Theory.of_evaluate_eq_of_exchange`: dots on two sheets are exchanged with their labels.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function Metric

noncomputable section

namespace Lasagna

namespace DotSlide

variable {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink} {E₀ : Diagram L T}
  {D D' : Diagram (fun b : Option ι => b.elim roundUnknot L) T}

/-- The free region below a dotted diagram, the dot taken away, is that of the dotted one. -/
theorem freeRegion_eq (h : E₀.IsDottedOn D) :
    freeRegion D = freeRegion E₀ \ (D.ball none).image := by
  have e : ∀ i, (D.ball (some i)).image = (E₀.ball i).image := fun i => (h.ball_eq i).image_eq
  simp only [freeRegion, iUnion_option, e]
  rw [sdiff_sdiff, union_comm]

/-- The dot ball is in the free region below. -/
theorem dot_subset (h : E₀.IsDottedOn D) : (D.ball none).image ⊆ freeRegion E₀ :=
  dot_image_subset_freeRegion h.ball_eq

/-- The centre of a dot is an interior point of the surface below. -/
theorem centre_mem (h : E₀.IsDottedOn D) :
    (D.ball none).toFun 0 ∈ E₀.surface.carrier \ E₀.surface.boundary := by
  have h0 : (0 : Space) ∈ closedBall (0 : Space) 1 := mem_closedBall_self zero_le_one
  exact ⟨(h.inter.superset (mem_image_of_mem _ (mem_flatDisc_iff.2 ⟨h0, flatPlane.zero_mem⟩))).2,
    notMem_boundary (dot_subset h (mem_image_of_mem _ h0))⟩

/-- An interior point below off the dot ball is one of the dotted surface. -/
theorem mem_interior_of_notMem (h : E₀.IsDottedOn D) {y : Space}
    (hy : y ∈ E₀.surface.carrier \ E₀.surface.boundary) (hd : y ∉ (D.ball none).image) :
    y ∈ D.surface.carrier \ D.surface.boundary :=
  ⟨h.carrier.superset ⟨hy.1, fun hb => hd (image_mono ball_subset_closedBall hb)⟩,
    notMem_boundary ((freeRegion_eq h).superset ⟨mem_freeRegion hy.1 hy.2, hd⟩)⟩

/-- Of two disjoint dots each dots the diagram dotted at the other. -/
theorem exists_second (h : E₀.IsDottedOn D) (h' : E₀.IsDottedOn D')
    (hd : Disjoint (D.ball none).image (D'.ball none).image) :
    ∃ G, D.IsDottedOn G ∧ G.ball none = D'.ball none := by
  have hoff : ∀ y ∈ (D'.ball none).image, y ∉ (D.ball none).toFun '' ball 0 1 :=
    fun y hy hy' => disjoint_right.1 hd hy (image_mono ball_subset_closedBall hy')
  obtain ⟨G, hG, hGb, -⟩ := Diagram.exists_isDottedOn_of_crosses (E₀ := D) (D'.ball none)
    (fun y hy => (freeRegion_eq h).superset ⟨dot_subset h' hy, disjoint_right.1 hd hy⟩)
    (by
      rw [← h'.inter]
      ext y
      exact ⟨fun hy => ⟨hy.1, (h.carrier.subset hy.2).1⟩,
        fun hy => ⟨hy.1, h.carrier.superset ⟨hy.2, hoff y hy.1⟩⟩⟩)
    (crosses_of_cut h.carrier h.frames h.normal (fun _ _ => rfl)
      (fun p => hoff _ (mem_image_of_mem _ (sphere_subset_closedBall p.2)))
      (crosses_of_isDottedOn h'))
  exact ⟨G, hG, hGb⟩

variable {D₁ G₁ : Diagram (fun b : Option ι => b.elim roundUnknot L) T}
  {D₂ G₂ : Diagram (fun b : Option (Option ι) =>
    b.elim roundUnknot fun c : Option ι => c.elim roundUnknot L) T}

/-- The two balls of a pair are disjoint. -/
theorem disjoint_pair (h₁ : E₀.IsDottedOn D₁) (h₂ : D₁.IsDottedOn D₂) :
    Disjoint (D₁.ball none).image (D₂.ball none).image :=
  disjoint_right.2 fun _ hy => ((freeRegion_eq h₁).subset (dot_subset h₂ hy)).2

/-- The second dot of a pair alone dots the diagram below. -/
theorem exists_first (h₁ : E₀.IsDottedOn D₁) (h₂ : D₁.IsDottedOn D₂) :
    ∃ G, E₀.IsDottedOn G ∧ G.ball none = D₂.ball none := by
  have hin : ∀ y ∈ (D₂.ball none).image, y ∈ E₀.surface.carrier ↔ y ∈ D₁.surface.carrier :=
    fun y hy => ⟨fun h => h₁.carrier.superset ⟨h, fun h' => disjoint_right.1
      (disjoint_pair h₁ h₂) hy (image_mono ball_subset_closedBall h')⟩,
      fun h => (h₁.carrier.subset h).1⟩
  have hs : ∀ p, (D₂.ball none).sphereMap p ∈ (D₂.ball none).image := fun p =>
    mem_image_of_mem _ (sphere_subset_closedBall p.2)
  obtain ⟨hc, hf, hn⟩ := crosses_of_isDottedOn h₂
  suffices (D₂.ball none).image ∩ E₀.surface.carrier = (D₂.ball none).toFun '' flatDisc ∧
      E₀.surface.Crosses (D₂.ball none) roundUnknot by
    obtain ⟨G, hG, hGb, -⟩ := Diagram.exists_isDottedOn_of_crosses (D₂.ball none)
      (fun y hy => ((freeRegion_eq h₁).subset (dot_subset h₂ hy)).1) this.1 this.2
    exact ⟨G, hG, hGb⟩
  refine ⟨?_, ?_, fun v hv => ?_, fun v hv => (h₁.normal.subset (hn hv)).1⟩
  · rw [← h₂.inter]
    ext y
    exact ⟨fun hy => ⟨hy.1, (hin y hy.1).1 hy.2⟩, fun hy => ⟨hy.1, (hin y hy.1).2 hy.2⟩⟩
  · rw [← hc]
    ext y
    constructor <;> rintro ⟨hy, p, rfl⟩
    exacts [⟨(hin _ (hs p)).1 hy, p, rfl⟩, ⟨(hin _ (hs p)).2 hy, p, rfl⟩]
  · obtain ⟨a, ha, hq⟩ := hf v hv
    exact ⟨a, ha, (h₁.frames.subset hq).1⟩

/-- Every pair may be taken in the other order. -/
theorem exists_swap (h₁ : E₀.IsDottedOn D₁) (h₂ : D₁.IsDottedOn D₂) :
    ∃ (X : Diagram (fun b : Option ι => b.elim roundUnknot L) T)
      (Y : Diagram (fun b : Option (Option ι) =>
        b.elim roundUnknot fun c : Option ι => c.elim roundUnknot L) T),
      E₀.IsDottedOn X ∧ X.IsDottedOn Y ∧ X.ball none = D₂.ball none ∧
        Y.ball none = D₁.ball none := by
  obtain ⟨X, hX, hXb⟩ := exists_first h₁ h₂
  obtain ⟨Y, hY, hYb⟩ := exists_second hX h₁ (hXb ▸ (disjoint_pair h₁ h₂).symm)
  exact ⟨X, Y, hX, hY, hXb, hYb⟩

variable [LinearOrder ι] {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N) {d : ι → ℤ × ℤ}
  (lab : ∀ i, A.space (L i) (d i)) {p q : ℤ × ℤ}

/-- The value of a pair, `x` on its second dot and `y` on its first. -/
def pairValue (D₂ : Diagram (fun b : Option (Option ι) =>
      b.elim roundUnknot fun c : Option ι => c.elim roundUnknot L) T)
    (x : A.space roundUnknot p) (y : A.space roundUnknot q) : ⨁ r, A.space T r :=
  letI := optionOrder ι
  letI := optionOrder (Option ι)
  DirectSum.of (fun r => A.space T r)
    (D₂.surface.degree N fun b : Option (Option ι) => b.elim p fun c : Option ι => c.elim q d)
    (A.evaluate D₂ (fun b : Option (Option ι) => b.elim p fun c : Option ι => c.elim q d) fun b =>
      match b with
      | none => x
      | some none => y
      | some (some i) => lab i)

/-- **The exchange.**  Pairs with exchanged balls have equal values on exchanged labels. -/
theorem pairValue_swap (h₁ : E₀.IsDottedOn D₁) (h₂ : D₁.IsDottedOn D₂) (g₁ : E₀.IsDottedOn G₁)
    (g₂ : G₁.IsDottedOn G₂) (hb₁ : EqOn (G₁.ball none).toFun (D₂.ball none).toFun (closedBall 0 1))
    (hb₂ : EqOn (G₂.ball none).toFun (D₁.ball none).toFun (closedBall 0 1))
    (x : A.space roundUnknot p) (y : A.space roundUnknot q) (hq : Even q.1) :
    pairValue A lab G₂ y x = pairValue A lab D₂ x y := by
  let := optionOrder ι
  let := optionOrder (Option ι)
  have hB₁ : (G₁.ball none).toFun '' ball 0 1 = (D₂.ball none).toFun '' ball 0 1 :=
    image_congr fun z hz => hb₁ (ball_subset_closedBall hz)
  have hB₂ : (G₂.ball none).toFun '' ball 0 1 = (D₁.ball none).toFun '' ball 0 1 :=
    image_congr fun z hz => hb₂ (ball_subset_closedBall hz)
  refine (A.of_evaluate_eq_of_renamed D₂ G₂ (swapDots ι) ?_ ⟨?_, ?_, ?_⟩ ?_ ?_ ?_).trans
    (by rw [koszulSign_swapDots (fun b : Option (Option ι) => b.elim p fun c : Option ι =>
      c.elim q d) hq, Units.val_one, one_smul]; rfl)
  · rintro (_ | _ | i) z hz
    · exact (g₂.ball_eq none hz).trans (hb₁ hz)
    · exact (hb₂ hz).trans (h₂.ball_eq none hz).symm
    · exact ((g₂.ball_eq (some i) hz).trans (g₁.ball_eq i hz)).trans
        ((h₂.ball_eq (some i) hz).trans (h₁.ball_eq i hz)).symm
  · rw [g₂.carrier, g₁.carrier, h₂.carrier, h₁.carrier, hB₁, hB₂, sdiff_sdiff_comm]
  · rw [g₂.frames, g₁.frames, h₂.frames, h₁.frames, hB₁, hB₂]
    ext u
    exact ⟨fun hu => ⟨⟨hu.1.1, hu.2⟩, hu.1.2⟩, fun hu => ⟨⟨hu.1.1, hu.2⟩, hu.1.2⟩⟩
  · rw [g₂.normal, g₁.normal, h₂.normal, h₁.normal, hB₁, hB₂]
    ext u
    exact ⟨fun hu => ⟨⟨hu.1.1, hu.2⟩, hu.1.2⟩, fun hu => ⟨⟨hu.1.1, hu.2⟩, hu.1.2⟩⟩
  · rintro (_ | _ | i) <;> rfl
  · rintro (_ | _ | i) <;> rfl
  · rintro (_ | _ | i) <;> exact HEq.rfl

/-- Second dots slide. -/
theorem pairValue_slide (h₂ : D₁.IsDottedOn D₂) (g₂ : D₁.IsDottedOn G₂) {Z : Set Space}
    (hZ : IsPreconnected Z) (hZS : Z ⊆ D₁.surface.carrier \ D₁.surface.boundary)
    (hD : (D₂.ball none).toFun 0 ∈ Z) (hG : (G₂.ball none).toFun 0 ∈ Z)
    (x : A.space roundUnknot p) (y : A.space roundUnknot q) :
    pairValue A lab G₂ x y = pairValue A lab D₂ x y := by
  let := optionOrder ι
  let := optionOrder (Option ι)
  exact A.of_evaluate_eq_of_slide h₂ g₂ hZ hZS hD hG _ _

/-- **The first dot may be small**, the second staying as it is. -/
theorem exists_shrunk (h₁ : E₀.IsDottedOn D₁) (h₂ : D₁.IsDottedOn D₂)
    (x : A.space roundUnknot p) (y : A.space roundUnknot q) (hp : Even p.1) (hq : Even q.1)
    {O : Set Space} (hO : IsOpen O) (hO1 : (D₁.ball none).toFun 0 ∈ O) :
    ∃ (G₁ : Diagram (fun b : Option ι => b.elim roundUnknot L) T)
      (G₂ : Diagram (fun b : Option (Option ι) =>
        b.elim roundUnknot fun c : Option ι => c.elim roundUnknot L) T),
      E₀.IsDottedOn G₁ ∧ G₁.IsDottedOn G₂ ∧ (G₁.ball none).image ⊆ O ∧
      (G₁.ball none).toFun 0 = (D₁.ball none).toFun 0 ∧ G₂.ball none = D₂.ball none ∧
      pairValue A lab G₂ x y = pairValue A lab D₂ x y := by
  obtain ⟨X, Y, hX, hY, hXb, hYb⟩ := exists_swap h₁ h₂
  have h1 := centre_mem hY
  rw [hYb] at h1
  obtain ⟨H, hH, hHO, hHc, -⟩ := X.exists_isDottedOn h1.1 h1.2 hO hO1
  obtain ⟨G₁, G₂, g₁, g₂, hb₁, hb₂⟩ := exists_swap hX hH
  refine ⟨G₁, G₂, g₁, g₂, hb₁ ▸ hHO, hb₁ ▸ hHc, hb₂.trans hXb, ?_⟩
  rw [pairValue_swap A lab hX hH g₁ g₂ (by rw [hb₁]; exact eqOn_refl _ _)
      (by rw [hb₂]; exact eqOn_refl _ _) y x hp,
    pairValue_slide A lab hY hH isPreconnected_singleton (singleton_subset_iff.2 h1)
      (by rw [hYb]; rfl) hHc y x,
    pairValue_swap A lab h₁ h₂ hX hY (by rw [hXb]; exact eqOn_refl _ _)
      (by rw [hYb]; exact eqOn_refl _ _) x y hq]

/-- Both dots may be small. -/
theorem exists_shrunk_both (h₁ : E₀.IsDottedOn D₁) (h₂ : D₁.IsDottedOn D₂)
    (x : A.space roundUnknot p) (y : A.space roundUnknot q) (hp : Even p.1) (hq : Even q.1)
    {O₁ O₂ : Set Space} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (h1 : (D₁.ball none).toFun 0 ∈ O₁)
    (h2 : (D₂.ball none).toFun 0 ∈ O₂) :
    ∃ (G₁ : Diagram (fun b : Option ι => b.elim roundUnknot L) T)
      (G₂ : Diagram (fun b : Option (Option ι) =>
        b.elim roundUnknot fun c : Option ι => c.elim roundUnknot L) T),
      E₀.IsDottedOn G₁ ∧ G₁.IsDottedOn G₂ ∧ (G₁.ball none).image ⊆ O₁ ∧
      (G₂.ball none).image ⊆ O₂ ∧ (G₁.ball none).toFun 0 = (D₁.ball none).toFun 0 ∧
      (G₂.ball none).toFun 0 = (D₂.ball none).toFun 0 ∧
      pairValue A lab G₂ x y = pairValue A lab D₂ x y := by
  obtain ⟨A₁, A₂, a₁, a₂, ha, hac, hab, hav⟩ := exists_shrunk A lab h₁ h₂ x y hp hq hO₁ h1
  obtain ⟨X, Y, hX, hY, hXb, hYb⟩ := exists_swap a₁ a₂
  obtain ⟨B₁, B₂, b₁, b₂, hb, hbc, hbb, hbv⟩ := exists_shrunk A lab hX hY y x hq hp hO₂
    (by rwa [hXb, hab])
  obtain ⟨G₁, G₂, g₁, g₂, hg₁, hg₂⟩ := exists_swap b₁ b₂
  refine ⟨G₁, G₂, g₁, g₂, by rwa [hg₁, hbb, hYb], by rwa [hg₂],
    by rw [hg₁, hbb, hYb, hac], by rw [hg₂, hbc, hXb, hab], ?_⟩
  rw [pairValue_swap A lab b₁ b₂ g₁ g₂ (by rw [hg₁]; exact eqOn_refl _ _)
      (by rw [hg₂]; exact eqOn_refl _ _) y x hp, hbv,
    pairValue_swap A lab a₁ a₂ hX hY (by rw [hXb]; exact eqOn_refl _ _)
      (by rw [hYb]; exact eqOn_refl _ _) x y hq, hav]

/-- **Pairs with the same centres have equal values.** -/
theorem pairValue_eq_of_centres (h₁ : E₀.IsDottedOn D₁) (h₂ : D₁.IsDottedOn D₂)
    (g₁ : E₀.IsDottedOn G₁) (g₂ : G₁.IsDottedOn G₂)
    (e₁ : (D₁.ball none).toFun 0 = (G₁.ball none).toFun 0)
    (e₂ : (D₂.ball none).toFun 0 = (G₂.ball none).toFun 0)
    (x : A.space roundUnknot p) (y : A.space roundUnknot q) (hp : Even p.1) (hq : Even q.1) :
    pairValue A lab D₂ x y = pairValue A lab G₂ x y := by
  have h0 : (0 : Space) ∈ closedBall (0 : Space) 1 := mem_closedBall_self zero_le_one
  have hne : (D₁.ball none).toFun 0 ≠ (D₂.ball none).toFun 0 :=
    (disjoint_pair h₁ h₂).ne_of_mem (mem_image_of_mem _ h0) (mem_image_of_mem _ h0)
  obtain ⟨O₁, O₂, hO₁, hO₂, h1, h2, hdis⟩ := t2_separation hne
  obtain ⟨A₁, A₂, a₁, a₂, haO₁, haO₂, hac₁, hac₂, hav⟩ :=
    exists_shrunk_both A lab h₁ h₂ x y hp hq hO₁ hO₂ h1 h2
  obtain ⟨B₁, B₂, b₁, b₂, hbO₁, hbO₂, hbc₁, hbc₂, hbv⟩ :=
    exists_shrunk_both A lab g₁ g₂ x y hp hq hO₁ hO₂ (e₁ ▸ h1) (e₂ ▸ h2)
  obtain ⟨B₂', b₂', hB₂'⟩ := exists_first b₁ b₂
  obtain ⟨X, hX, hXb⟩ := exists_second a₁ b₂' (by rw [hB₂']; exact hdis.mono haO₁ hbO₂)
  obtain ⟨Y₁, Y₂, y₁, y₂, hy₁, hy₂⟩ := exists_swap a₁ hX
  have hd : Disjoint (Y₁.ball none).image (B₁.ball none).image := by
    rw [hy₁, hXb, hB₂']
    exact hdis.symm.mono hbO₂ hbO₁
  obtain ⟨W, hW, hWb⟩ := exists_second y₁ b₁ hd
  have hc := centre_mem a₂
  have hc' := centre_mem y₂
  rw [← hav, ← hbv,
    ← pairValue_slide A lab a₂ hX isPreconnected_singleton (singleton_subset_iff.2 hc) rfl
      (by rw [hXb, hB₂', hbc₂, hac₂, e₂]; rfl) x y,
    ← pairValue_swap A lab a₁ hX y₁ y₂ (by rw [hy₁]; exact eqOn_refl _ _)
      (by rw [hy₂]; exact eqOn_refl _ _) x y hq,
    ← pairValue_slide A lab y₂ hW isPreconnected_singleton (singleton_subset_iff.2 hc') rfl
      (by rw [hWb, hy₂, hbc₁, hac₁, e₁]; rfl) y x,
    pairValue_swap A lab b₁ b₂ y₁ hW (by rw [hy₁, hXb, hB₂']; exact eqOn_refl _ _)
      (by rw [hWb]; exact eqOn_refl _ _) x y hq]

/-- **One dot moves** along a connected part of the surface to whose closure the other does not
belong. -/
theorem exists_moved (h₁ : E₀.IsDottedOn D₁) (h₂ : D₁.IsDottedOn D₂)
    (x : A.space roundUnknot p) (y : A.space roundUnknot q) (hp : Even p.1) (hq : Even q.1)
    {Z : Set Space} (hZ : IsPreconnected Z) (hZS : Z ⊆ E₀.surface.carrier \ E₀.surface.boundary)
    (hsep : (D₁.ball none).toFun 0 ∉ closure Z) (hD : (D₂.ball none).toFun 0 ∈ Z) {c : Space}
    (hc : c ∈ Z) :
    ∃ (G₁ : Diagram (fun b : Option ι => b.elim roundUnknot L) T)
      (G₂ : Diagram (fun b : Option (Option ι) =>
        b.elim roundUnknot fun c : Option ι => c.elim roundUnknot L) T),
      E₀.IsDottedOn G₁ ∧ G₁.IsDottedOn G₂ ∧
      (G₁.ball none).toFun 0 = (D₁.ball none).toFun 0 ∧ (G₂.ball none).toFun 0 = c ∧
      pairValue A lab G₂ x y = pairValue A lab D₂ x y := by
  obtain ⟨G₁, X, g₁, hX, hO, hc₁, hXb, hv⟩ :=
    exists_shrunk A lab h₁ h₂ x y hp hq isClosed_closure.isOpen_compl hsep
  have hZG : Z ⊆ G₁.surface.carrier \ G₁.surface.boundary := fun z hz =>
    mem_interior_of_notMem g₁ (hZS hz) fun h => hO h (subset_closure hz)
  obtain ⟨G₂, g₂, -, hc₂, -⟩ := G₁.exists_isDottedOn (hZG hc).1 (hZG hc).2 isOpen_univ (mem_univ c)
  refine ⟨G₁, G₂, g₁, g₂, hc₁, hc₂, ?_⟩
  rw [← hv, pairValue_slide A lab hX g₂ hZ hZG (by rwa [hXb]) (by rwa [hc₂]) x y]

/-- A flat disc has Euler characteristic one. -/
theorem eulerCharacteristic_flatDisc : AlgebraicTopology.eulerCharacteristic flatDisc = 1 := by
  have e : flatDisc = closedBall (0 : Space) 1 ∩ (flatPlane : Set Space) :=
    ext fun _ => mem_flatDisc_iff
  have : ContractibleSpace flatDisc :=
    ((e.symm ▸ (convex_closedBall (0 : Space) 1).inter flatPlane.convex) :
      Convex ℝ flatDisc).contractibleSpace
      ⟨0, mem_flatDisc_iff.2 ⟨mem_closedBall_self zero_le_one, flatPlane.zero_mem⟩⟩
  exact BordismB.eulerCharacteristic_eq_one_of_contractibleSpace _

omit [LinearOrder ι] in
/-- A dot takes one from the Euler characteristic. -/
theorem eulerCharacteristic_dotted (h : E₀.IsDottedOn D)
    (hn : ∀ z ∈ flatDisc, (⟨(D.ball none).toFun z,
      fderiv ℝ (D.ball none).toFun z (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))⟩ :
        TangentBundle (𝓡 4) Space) ∈ E₀.surface.normal)
    {U : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot}
    (hUc : U.surface.carrier = flatDisc) (hUf : U.surface.frames = FlatDisc.discFrames)
    (hUn : U.surface.normal = Set.range FlatDisc.discField) :
    AlgebraicTopology.eulerCharacteristic D.surface.carrier =
      AlgebraicTopology.eulerCharacteristic E₀.surface.carrier - 1 := by
  have e := ShiftedTheory.eulerCharacteristic_insertion U D (withEmpty E₀)
    (isInsertion_disc h hn hUc hUf hUn)
  rw [hUc, eulerCharacteristic_flatDisc] at e
  exact eq_sub_of_add_eq e.symm

end DotSlide

namespace Theory

variable {k : Type} [Field k]

/-- The unknot has no class of quantum degree above `1`. -/
theorem eq_zero_of_one_lt {A : Theory.{0} k 2} (hA : A.HasUnlinkValues) {P : ℤ × ℤ}
    (hP : 1 < P.2) (y : A.space roundUnknot P) : y = 0 :=
  hA.eq_zero_of_unknot P y (fun h => by simp [h] at hP) fun h => by simp [h] at hP

variable {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}
  {E₀ : Diagram L T} {D₁ : Diagram (fun b : Option ι => b.elim roundUnknot L) T}
  {D₂ : Diagram (fun b : Option (Option ι) =>
    b.elim roundUnknot fun c : Option ι => c.elim roundUnknot L) T}

/-- **Two dots on one sheet give zero**: the sheet is open in the surface, off its
boundary, and stays path connected when any point is taken out. -/
theorem of_evaluate_eq_zero_of_dots (A : Theory.{0} k 2) (hA : A.HasUnlinkValues)
    (h₁ : E₀.IsDottedOn D₁) (h₂ : D₁.IsDottedOn D₂)
    {O Z : Set (EuclideanSpace ℝ (Fin 4))} (hO : IsOpen O) (hZ : Z = O ∩ E₀.surface.carrier)
    (hZS : Z ⊆ E₀.surface.carrier \ E₀.surface.boundary)
    (hZp : ∀ z ∈ Z, IsPathConnected (Z \ {z}))
    (hD₁ : (D₁.ball none).toFun 0 ∈ Z) (hD₂ : (D₂.ball none).toFun 0 ∈ Z)
    (x y : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)) {d : ι → ℤ × ℤ}
    (lab : ∀ i, A.space (L i) (d i)) :
    letI := optionOrder ι
    letI := optionOrder (Option ι)
    DirectSum.of (fun r => A.space T r)
        (D₂.surface.degree 2 fun b : Option (Option ι) =>
          b.elim (0, ((2 : ℕ) : ℤ) - 1) fun c : Option ι => c.elim (0, ((2 : ℕ) : ℤ) - 1) d)
        (A.evaluate D₂ (fun b : Option (Option ι) =>
            b.elim (0, ((2 : ℕ) : ℤ) - 1) fun c : Option ι => c.elim (0, ((2 : ℕ) : ℤ) - 1) d)
          fun b => match b with
          | none => x
          | some none => y
          | some (some i) => lab i) = 0 := by
  change DotSlide.pairValue A lab D₂ x y = 0
  have hev : Even ((0 : ℤ), ((2 : ℕ) : ℤ) - 1).1 := Even.zero
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    mem_closedBall_self zero_le_one
  set p₁ := (D₁.ball none).toFun 0
  obtain ⟨E, hE, hEO, hEc, hEn⟩ :=
    E₀.exists_isDottedOn (hZS hD₁).1 (hZS hD₁).2 hO (hZ.subset hD₁).1
  set φ := E.ball none
  obtain ⟨V, -, hV, -, hinjV, -⟩ := φ.exists_open'
  have hinjφ := hinjV.mono hV
  obtain ⟨U, hUc, hUf, hUn⟩ := exists_flatDiscDiagram
  -- two dots on the disc
  have hflat : ∀ z ∈ flatDisc, z ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      z ∈ U.surface.carrier \ U.surface.boundary := fun z hz hzb => by
    refine ⟨hUc.superset hz, ?_⟩
    rw [U.boundary_eq', iUnion_of_empty, union_empty]
    rintro ⟨r, -, rfl⟩
    rw [mem_ball_zero_iff, show ‖Ball.standard.sphereMap r‖ = 1 from
      mem_sphere_zero_iff_norm.1 r.2] at hzb
    exact lt_irrefl _ hzb
  set c : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single (0 : Fin 4) (1 / 2 : ℝ)
  have hcn : ‖c‖ = 1 / 2 := by simp [c]
  have hcd : c ∈ flatDisc := DotSlide.mem_flatDisc_iff.2
    ⟨mem_closedBall_zero_iff.2 (by rw [hcn]; norm_num), by simp [c, DotSlide.mem_flatPlane]⟩
  obtain ⟨U₁, hU₁, hU₁O, hU₁c, hU₁n⟩ := U.exists_isDottedOn
    (hflat 0 (DotSlide.mem_flatDisc_iff.2 ⟨h0, DotSlide.flatPlane.zero_mem⟩)
      (mem_ball_self one_pos)).1
    (hflat 0 (DotSlide.mem_flatDisc_iff.2 ⟨h0, DotSlide.flatPlane.zero_mem⟩)
      (mem_ball_self one_pos)).2
    isOpen_ball (mem_ball_self (show (0 : ℝ) < 1 / 4 by norm_num))
  have hc₁ : c ∈ U₁.surface.carrier \ U₁.surface.boundary :=
    DotSlide.mem_interior_of_notMem hU₁
      (hflat c hcd (mem_ball_zero_iff.2 (by rw [hcn]; norm_num))) fun h => by
      have := mem_ball_zero_iff.1 (hU₁O h)
      rw [hcn] at this
      norm_num at this
  obtain ⟨U₂, hU₂, -, hU₂c, hU₂n⟩ := U₁.exists_isDottedOn hc₁.1 hc₁.2 isOpen_univ (mem_univ c)
  -- the same dots seen through the dot ball
  have hS₂ : ∀ z ∈ E.surface.carrier, z ∉ φ.toFun '' ball 0 1 := fun z hz =>
    DotSlide.notMem_image_ball hz none
  have hu : Surface.IsUnionAlong φ E.surface U.surface E₀.surface :=
    (DotSlide.isInsertion_disc hE hEn hUc hUf hUn).2.2
  have hfree : φ.toFun '' DotSlide.freeRegion U ⊆ DotSlide.freeRegion E₀ :=
    (image_mono (sdiff_subset.trans ball_subset_closedBall)).trans (DotSlide.dot_subset hE)
  obtain ⟨G₁, hG₁, hG₁b, -⟩ := DotSlide.exists_dot_of_isUnionAlong hu hS₂ hfree hU₁
  have hu₁ := DotSlide.isUnionAlong_dot hu hS₂ hU₁ hG₁ hG₁b
  have hfree₁ : φ.toFun '' DotSlide.freeRegion U₁ ⊆ DotSlide.freeRegion G₁ := by
    rintro _ ⟨z, hz, rfl⟩
    rw [DotSlide.freeRegion_eq hU₁] at hz
    rw [DotSlide.freeRegion_eq hG₁]
    refine ⟨hfree (mem_image_of_mem _ hz.1), ?_⟩
    rintro ⟨w, hw, e⟩
    rw [hG₁b hw] at e
    exact hz.2 ⟨w, hw, hinjφ
      (ball_subset_closedBall (U₁.image_subset' none (mem_image_of_mem _ hw)))
      (ball_subset_closedBall hz.1.1) e⟩
  obtain ⟨G₂, hG₂, hG₂b, -⟩ := DotSlide.exists_dot_of_isUnionAlong hu₁ hS₂ hfree₁ hU₂
  have hu₂ := DotSlide.isUnionAlong_dot hu₁ hS₂ hU₂ hG₂ hG₂b
  -- slide the two dots to them
  have hφc : φ.toFun c ∈ Z \ {p₁} := by
    have hcb : c ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      (DotSlide.mem_flatDisc_iff.1 hcd).1
    refine ⟨hZ.superset ⟨hEO (mem_image_of_mem _ hcb),
      (hE.inter.superset (mem_image_of_mem _ hcd)).2⟩, fun e => ?_⟩
    have := hinjφ hcb h0 (e.trans hEc.symm)
    rw [this, norm_zero] at hcn
    norm_num at hcn
  have hne : (D₂.ball none).toFun 0 ≠ p₁ :=
    ((DotSlide.disjoint_pair h₁ h₂).ne_of_mem (mem_image_of_mem _ h0) (mem_image_of_mem _ h0)).symm
  obtain ⟨γ, hγ⟩ := (hZp p₁ hD₁).joinedIn _ ⟨hD₂, hne⟩ _ hφc
  obtain ⟨M₁, M₂, m₁, m₂, hm₁, hm₂, hmv⟩ := DotSlide.exists_moved A lab h₁ h₂ x y hev hev
    (isPreconnected_range γ.continuous) (range_subset_iff.2 fun t => hZS (hγ t).1)
    (fun h => by
      rw [(isCompact_range γ.continuous).isClosed.closure_eq] at h
      obtain ⟨t, ht⟩ := h
      exact (hγ t).2 ht)
    ⟨0, γ.source⟩ ⟨1, γ.target⟩
  rw [← hmv, DotSlide.pairValue_eq_of_centres A lab m₁ m₂ hG₁ hG₂
    (by rw [hm₁, hG₁b h0, comp_apply, hU₁c]; exact hEc.symm)
    (by rw [hm₂, hG₂b h0, comp_apply, hU₂c]) x y hev hev]
  -- the value
  let := optionOrder ι
  let := optionOrder (Option ι)
  let : LinearOrder (Option Empty) := optionOrder Empty
  let : LinearOrder (Option (Option Empty)) := optionOrder (Option Empty)
  let := sumOrder (Option (Option Empty)) ι
  let e : Option (Option Empty) ⊕ ι ≃ Option (Option ι) :=
    (DotSlide.dotFirst (Option Empty) ι).trans (Equiv.optionCongr
      ((DotSlide.dotFirst Empty ι).trans (Equiv.optionCongr (Equiv.emptySum Empty ι))))
  obtain ⟨G, hGb, hGS⟩ := G₂.exists_rename
    (L' := Sum.elim (fun b : Option (Option Empty) =>
      b.elim roundUnknot fun c : Option Empty => c.elim roundUnknot fun e => e.elim) L) e
    (by rintro ((_ | _ | i) | i) <;> first | rfl | exact i.elim)
  have hi : IsInsertion U₂ E.ball E.surface G.ball G.surface := by
    refine ⟨?_, fun i z hz => ?_, by rw [hGS]; exact hu₂⟩
    · rintro (_ | _ | i) z hz
      · rw [hGb]
        exact hG₂b hz
      · rw [hGb]
        refine (hG₂.ball_eq none hz).trans ((hG₁b hz).trans ?_)
        exact congrArg φ.toFun (hU₂.ball_eq none hz).symm
      · exact i.elim
    · rw [hGb]
      exact ((hG₂.ball_eq (some i) hz).trans (hG₁.ball_eq i hz)).trans (hE.ball_eq i hz).symm
  let d₁ : Option (Option Empty) → ℤ × ℤ := fun b =>
    b.elim (0, ((2 : ℕ) : ℤ) - 1) fun c => c.elim (0, ((2 : ℕ) : ℤ) - 1) fun e => e.elim
  let v₁ : ∀ b, A.space (b.elim roundUnknot fun c : Option Empty =>
      c.elim roundUnknot fun e => e.elim) (d₁ b) := fun b => match b with
    | none => x
    | some none => y
  have hdeg : 1 < (U₂.surface.degree 2 d₁).2 := by
    have e₁ := DotSlide.eulerCharacteristic_dotted hU₁ hU₁n hUc hUf hUn
    have e₂ := DotSlide.eulerCharacteristic_dotted hU₂ hU₂n hUc hUf hUn
    rw [hUc, DotSlide.eulerCharacteristic_flatDisc] at e₁
    simp [Surface.degree, d₁, Fintype.sum_option, e₂, e₁,
      Subsingleton.elim (default : Option Empty) none]
  have hzero := A.evaluate_comp' U₂ E G hi d₁ d v₁ lab
  rw [MultilinearMap.map_coord_zero (i := none) (h := eq_zero_of_one_lt hA hdeg _), map_zero]
    at hzero
  let v : ∀ i, A.space (Sum.elim (fun b : Option (Option Empty) => b.elim roundUnknot
      fun c : Option Empty => c.elim roundUnknot fun e => e.elim) L i) (Sum.elim d₁ d i) :=
    fun i => match i with
      | .inl b => v₁ b
      | .inr i => lab i
  refine (A.of_evaluate_eq_of_renamed G G₂ e (fun i z _ => by rw [hGb])
    ⟨by rw [hGS], by rw [hGS], by rw [hGS]⟩ ?_ ?_ ?_ (d := Sum.elim d₁ d) (v := v)).trans ?_
  · rintro ((_ | _ | i) | i) <;> first | rfl | exact i.elim
  · rintro ((_ | _ | i) | i) <;> first | rfl | exact i.elim
  · rintro ((_ | _ | i) | i) <;> first | exact HEq.rfl | exact i.elim
  · convert (congrArg (fun z => (koszulSign e (Sum.elim d₁ d) : ℤ) • z) hzero).trans
      (smul_zero _) using 5
    rename_i i
    rcases i with i | i <;> rfl

variable {R : Type} [CommRing R] {N : ℕ}
  {G₁ : Diagram (fun b : Option ι => b.elim roundUnknot L) T}
  {G₂ : Diagram (fun b : Option (Option ι) =>
    b.elim roundUnknot fun c : Option ι => c.elim roundUnknot L) T}

/-- **Dots on two sheets are exchanged with their labels**, of even homological degree: the second
dot of `D₂` and the first of `G₂` are on the sheet `Za`, the other two on `Zb`. -/
theorem of_evaluate_eq_of_exchange (A : Theory.{0} R N)
    (h₁ : E₀.IsDottedOn D₁) (h₂ : D₁.IsDottedOn D₂) (g₁ : E₀.IsDottedOn G₁)
    (g₂ : G₁.IsDottedOn G₂) {Za Zb : Set (EuclideanSpace ℝ (Fin 4))}
    (hZa : IsPreconnected Za) (hZb : IsPreconnected Zb)
    (hSa : Za ⊆ E₀.surface.carrier \ E₀.surface.boundary)
    (hSb : Zb ⊆ E₀.surface.carrier \ E₀.surface.boundary)
    (hab : Disjoint (closure Za) Zb) (hba : Disjoint Za (closure Zb))
    (hD₂ : (D₂.ball none).toFun 0 ∈ Za) (hG₁ : (G₁.ball none).toFun 0 ∈ Za)
    (hD₁ : (D₁.ball none).toFun 0 ∈ Zb) (hG₂ : (G₂.ball none).toFun 0 ∈ Zb)
    {p q : ℤ × ℤ} (hp : Even p.1) (hq : Even q.1)
    (x : A.space roundUnknot p) (y : A.space roundUnknot q) {d : ι → ℤ × ℤ}
    (lab : ∀ i, A.space (L i) (d i)) :
    letI := optionOrder ι
    letI := optionOrder (Option ι)
    DirectSum.of (fun r => A.space T r)
        (G₂.surface.degree N fun b : Option (Option ι) => b.elim q fun c : Option ι => c.elim p d)
        (A.evaluate G₂ (fun b : Option (Option ι) => b.elim q fun c : Option ι => c.elim p d)
          fun b => match b with
          | none => y
          | some none => x
          | some (some i) => lab i) =
      DirectSum.of (fun r => A.space T r)
        (D₂.surface.degree N fun b : Option (Option ι) => b.elim p fun c : Option ι => c.elim q d)
        (A.evaluate D₂ (fun b : Option (Option ι) => b.elim p fun c : Option ι => c.elim q d)
          fun b => match b with
          | none => x
          | some none => y
          | some (some i) => lab i) := by
  show DotSlide.pairValue A lab G₂ y x = DotSlide.pairValue A lab D₂ x y
  obtain ⟨M₁, M₂, m₁, m₂, hc₁, hc₂, hv⟩ := DotSlide.exists_moved A lab h₁ h₂ x y hp hq hZa hSa
    (disjoint_right.1 hab hD₁) hD₂ hG₁
  obtain ⟨X, Y, hX, hY, hXb, hYb⟩ := DotSlide.exists_swap m₁ m₂
  obtain ⟨K₁, K₂, k₁, k₂, hk₁, hk₂, hkv⟩ := DotSlide.exists_moved A lab hX hY y x hq hp hZb hSb
    (by rw [hXb, hc₂]; exact disjoint_left.1 hba hG₁) (by rw [hYb, hc₁]; exact hD₁) hG₂
  rw [DotSlide.pairValue_eq_of_centres A lab g₁ g₂ k₁ k₂ (by rw [hk₁, hXb, hc₂]) hk₂.symm y x hq hp,
    hkv, DotSlide.pairValue_swap A lab m₁ m₂ hX hY (by rw [hXb]; exact eqOn_refl _ _)
      (by rw [hYb]; exact eqOn_refl _ _) x y hq, hv]

end Theory

end Lasagna

end
