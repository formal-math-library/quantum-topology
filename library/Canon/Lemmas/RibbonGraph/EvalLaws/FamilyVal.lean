/-
The value of a ribbon diagram is constant along smooth families of diagrams without annuli.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutFollow
import Canon.Lemmas.RibbonGraph.EvalLaws.CuttingExists
import Canon.Lemmas.RibbonGraph.EvalLaws.CuttingVal
import Canon.Lemmas.RibbonGraph.EvalLaws.FamilyLegX
import Canon.Lemmas.RibbonGraph.EvalLaws.SubBand
import Canon.Lemmas.RibbonGraph.Tail.FollowCont
import Canon.Lemmas.RibbonGraph.Tail.FollowFan
import Canon.Lemmas.RibbonGraph.Tail.FollowSmooth

/-!
# The value along a smooth family of ribbon diagrams

Let `V` be a ribbon category and `F` a smooth family of `V`-coloured ribbon diagrams without
annuli over an open set of times; the ribbons may slide along the bases of the coupons. The
tails of a cutting of the diagram at a time `t₀` follow the squares of the coupons at the times
near `t₀`, and cut the diagrams at these times with one splicing width; the cut diagrams form a
smooth family of diagrams without coupons, along which the value does not change. The following
tails keep their columns, while the columns of a cutting move with the legs: a cutting along
sub-bands of the following tails has the value of their cut. So the value of the diagrams of
the family is locally constant, hence constant over a preconnected set of times.

* `RibbonGraphB.Diagram.Family.isCut_followCut`: the diagram at a time cut along tails that
  follow the tails of a cutting at another time.
* `RibbonGraphB.Diagram.Family.exists_cutting_subBand`: a cutting along sub-bands of these
  tails, with the value of that cut.
* `RibbonGraphB.Diagram.Family.eventually_isFine_of_follows`: one window and all small splicing
  widths are fine for the tails that follow a system of tails along a family.
* `RibbonGraphB.Diagram.Family.exists_contDiffOn_cut_of_follows`: the ribbons cut along such
  tails are smooth in the time.
* `RibbonGraphB.Diagram.Family.eventually_val_eq`: the value is locally constant.
* `RibbonGraphB.Diagram.Family.val_eq`: the value is constant over a preconnected set of times.
-/

open CategoryTheory MonoidalCategory Set Filter Autonomous
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V}

namespace Family

variable {I : Set ℝ} (F : Family A B I)

section Follows

variable {t₀ t : ℝ} {ht₀ : t₀ ∈ I} {ht : t ∈ I}

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
set_option smartUnfolding false in
/-- The words of the feet of the coupons of the diagrams of a family do not depend on the
time. -/
theorem footWords_diagram (t₀ t : ℝ) (ht₀ : t₀ ∈ I) (ht : t ∈ I)
    (σ : List (Fin F.graph.coupons)) :
    (F.diagram t ht).footWords σ = (F.diagram t₀ ht₀).footWords σ := rfl

omit [Preadditive V] [MonoidalPreadditive V] in
set_option smartUnfolding false in
/-- The morphism that puts in the plugs of the coupons of the diagrams of a family does not
depend on the time. -/
theorem plugInsert_diagram (t₀ t : ℝ) (ht₀ : t₀ ∈ I) (ht : t ∈ I) (θ : 𝟭 V ≅ 𝟭 V)
    (σ : List (Fin F.graph.coupons)) {A' : Boundary V}
    (hw : A'.colWord = A.colWord ++ (F.diagram t ht).footWords σ)
    (hw' : A'.colWord = A.colWord ++ (F.diagram t₀ ht₀).footWords σ) :
    (F.diagram t ht).plugInsert ((F.diagram t ht).plug θ) σ hw =
      (F.diagram t₀ ht₀).plugInsert ((F.diagram t₀ ht₀).plug θ) σ hw' := rfl

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The bottom of a cutting at the time `t₀` is that of the diagram at another time cut along
tails that follow those of the cutting. -/
theorem bottom_pts_follows (X₀ : (F.diagram t₀ ht₀).Cutting) {β : ∀ c, (X₀.tails c).Blend}
    {τ' : (F.diagram t ht).TailSystem} (h : τ'.Follows X₀.tails β rfl) :
    X₀.bottom.pts = A.pts ∪ τ'.feet :=
  X₀.isCut.pts_eq.trans (congrArg (A.pts ∪ ·) (h.feet_eq fun _ => rfl).symm)

/-- The diagram of a family at a time, cut along a clear system of tails that follows the tails
of a cutting `X₀` at another time, over the bottom of `X₀`. -/
def followCut (X₀ : (F.diagram t₀ ht₀).Cutting) {β : ∀ c, (X₀.tails c).Blend}
    {τ' : (F.diagram t ht).TailSystem} (h : τ'.Follows X₀.tails β rfl) (hc : τ'.IsFanClear)
    {δ δ₁ η : ℝ} (hfine : ∀ δ' ∈ Ioo 0 δ₁, τ'.IsFine δ' η) (hδ : δ ∈ Ioo 0 δ₁) :
    Diagram X₀.bottom B :=
  τ'.cutDiagram hc.isClear.isSeparated (hfine δ hδ) X₀.bottom (F.bottom_pts_follows X₀ h)

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- It is a cut along the following tails, if all widths below a bound are fine. -/
theorem isCut_followCut (X₀ : (F.diagram t₀ ht₀).Cutting) {β : ∀ c, (X₀.tails c).Blend}
    {τ' : (F.diagram t ht).TailSystem} (h : τ'.Follows X₀.tails β rfl) (hc : τ'.IsFanClear)
    {δ δ₁ η : ℝ} (hfine : ∀ δ' ∈ Ioo 0 δ₁, τ'.IsFine δ' η) (hδ : δ ∈ Ioo 0 δ₁) :
    τ'.IsCut (F.followCut X₀ h hc hfine hδ) :=
  ⟨F.bottom_pts_follows X₀ h, δ₁,
    fun δ' hδ' => ⟨τ'.cutDiagram hc.isClear.isSeparated (hfine δ' hδ') X₀.bottom
      (F.bottom_pts_follows X₀ h), TailSystem.hasStrands_cutDiagram _ _ _ _⟩,
    δ, hδ, TailSystem.hasStrands_cutDiagram _ _ _ _⟩

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **A cutting along sub-bands of following tails.** If the sub-bands that move the columns of
the following tails to the columns that the diagram prescribes are clear, the last of them make
a cutting with the order of `X₀` whose cut has the tangles of the cut along the following
tails. -/
theorem exists_cutting_subBand (hA : A.IsCentred) (hB : B.IsCentred)
    (X₀ : (F.diagram t₀ ht₀).Cutting) {β : ∀ c, (X₀.tails c).Blend}
    {τ' : (F.diagram t ht).TailSystem} (h : τ'.Follows X₀.tails β rfl) (hc : τ'.IsFanClear)
    (hm : ∀ c, (τ' c).IsMonotone)
    (hd : ∀ c, |(F.diagram t ht).tailColumn c - (τ' c).column| ≤ (τ' c).halfWidth / 2)
    (hfan : ∀ s, (τ'.subBand (fun c => (F.diagram t ht).tailColumn c - (τ' c).column)
      hd s).IsFanClear) :
    ∃ X : (F.diagram t ht).Cutting, X.order = X₀.order ∧
      TailSystem.CutsIsotopic τ' X.tails X₀.bottom X.bottom := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = τ'.subBand
      (fun c => (F.diagram t ht).tailColumn c - (τ' c).column) hd 1 := ⟨_, rfl⟩
  have hcol : ∀ c, (σ c).column = (F.diagram t ht).tailColumn c := fun c => by
    rw [hσ]
    change (τ' c).column +
      Real.smoothTransition 1 * ((F.diagram t ht).tailColumn c - (τ' c).column) = _
    rw [Real.smoothTransition.one, one_mul, add_sub_cancel]
  have hleft : ∀ c, τ'.footLeft c ≤ σ.footLeft c := fun c => by
    have hb := ((τ' c).subBand_bounds (hd c) 1).2.1
    rw [hσ]
    unfold TailSystem.footLeft TailSystem.subBand Tail.subBand
    simp only
    linarith
  have hright : ∀ c, σ.footRight c ≤ τ'.footRight c := fun c => by
    have hb := ((τ' c).subBand_bounds (hd c) 1).2.2
    rw [hσ]
    unfold TailSystem.footRight TailSystem.subBand Tail.subBand
    simp only
    linarith
  have hord : σ.IsFootOrder X₀.order :=
    ⟨X₀.isFootOrder.1, X₀.isFootOrder.2.imp fun {c c'} hcc => (hright c).trans_lt
      ((lt_of_eq_of_lt (h.footRight c) (lt_of_lt_of_eq hcc (h.footLeft c').symm)).trans_le
        (hleft c'))⟩
  have hrf : σ.IsRightFooted := fun a ha c =>
    lt_of_lt_of_le (lt_of_lt_of_eq (X₀.isRightFooted a ha c) (h.footLeft c).symm) (hleft c)
  refine ⟨σ.cutting X₀.order (hσ ▸ hfan 1) (fun c => hσ ▸ (hm c).subBand (hd c) 1) hcol hrf
    hord, rfl, ?_⟩
  subst hσ
  exact (τ'.cutsIsotopic_subBand hd hc.isClear.isSeparated
    (fun s => (hfan s).isClear.isSeparated) hA hB).congr (fun _ => ⟨rfl, rfl⟩)
      (fun _ => ⟨rfl, rfl⟩) (Boundary.eq_of_pts_eq (F.bottom_pts_follows X₀ h).symm) rfl

end Follows

section Smooth

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V]

/-- The ribbons of a family over an open set of times are smooth at every time of the set,
jointly with the parameter. -/
theorem contDiffAt_strand (hI : IsOpen I) (r : Fin F.graph.ribbons) {t : ℝ} (ht : t ∈ I) (s : ℝ) :
    ContDiffAt ℝ ∞ (F.strand r) (t, s) :=
  (F.strand_contDiffOn r).contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, mem_univ s⟩)

/-- The framings of a family over an open set of times are smooth at every time of the set,
jointly with the parameter. -/
theorem contDiffAt_framing (hI : IsOpen I) (r : Fin F.graph.ribbons) {t : ℝ} (ht : t ∈ I)
    (s : ℝ) : ContDiffAt ℝ ∞ (F.framing r) (t, s) :=
  (F.framing_contDiffOn r).contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, mem_univ s⟩)

/-- The squares of the coupons of a family over an open set of times are smooth at every time of
the set, jointly with the point of the plane. -/
theorem contDiffAt_plaque (hI : IsOpen I) (c : Fin F.graph.coupons) {t : ℝ} (ht : t ∈ I)
    (q : ℝ × ℝ) : ContDiffAt ℝ ∞ (F.plaque c) (t, q) :=
  (F.plaque_contDiffOn c).contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, mem_univ q⟩)

/-- **One window and all small splicing widths are fine along a family.** For a separated
system of tails `τ` of the diagram of a family at a time `t₀`, there is a window such that, at
all times near `t₀`, all small splicing widths are fine with this window for every system of
tails that follows `τ`. -/
theorem eventually_isFine_of_follows (hI : IsOpen I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) (τ : (F.diagram t₀ ht₀).TailSystem) (β : ∀ c, (τ c).Blend)
    (hsep : τ.IsSeparated) :
    ∃ η > 0, ∀ᶠ z in 𝓝 t₀ ×ˢ 𝓝[>] (0 : ℝ), ∀ ht : z.1 ∈ I,
      ∀ τ' : (F.diagram z.1 ht).TailSystem, τ'.Follows τ β rfl → τ'.IsFine z.2 η := by
  obtain ⟨x, hxs, hxeq⟩ := F.exists_contDiffOn_legX hI
  obtain ⟨η, hη, h⟩ := τ.eventually_isFine_of_follows β hsep
    (γ := fun r p s => F.strand r (p, s)) (ν := fun r p s => F.framing r (p, s))
    (κ := fun c p q => F.plaque c (p, q)) (x := x) (p₀ := t₀)
    (fun r s => (F.contDiffAt_strand hI r ht₀ s).of_le (by simp))
    (fun r s => (F.contDiffAt_framing hI r ht₀ s).continuousAt)
    (fun c q => (F.contDiffAt_plaque hI c ht₀ q).of_le (by simp))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun ℓ => (hxs ℓ).continuousOn.continuousAt (hI.mem_nhds ht₀))
    (fun ℓ => (hxeq t₀ ht₀ ℓ).symm)
  refine ⟨η, hη, h.mono fun z hz ht τ' hτ' => ?_⟩
  exact hz (F.diagram z.1 ht) rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun ℓ => hxeq z.1 ht ℓ) τ' hτ'

/-- **The ribbons cut along following tails are smooth in the time.** Let `τ` be a system of
tails of the diagram of a family at a time `t₀`, and `J` an open set of times
of the family at each of which a system of tails follows `τ`. Then for every splicing width the
ribbons of the diagrams cut along the systems that follow `τ`, and their framings, are the
values of functions that are smooth on `J`, jointly with the parameter. -/
theorem exists_contDiffOn_cut_of_follows (hI : IsOpen I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (τ : (F.diagram t₀ ht₀).TailSystem) (β : ∀ c, (τ c).Blend) {J : Set ℝ} (hJ : IsOpen J)
    (hJI : J ⊆ I)
    (hex : ∀ t (ht : t ∈ J), ∃ τ' : (F.diagram t (hJI ht)).TailSystem, τ'.Follows τ β rfl)
    (δ : ℝ) :
    ∃ γc νc : Fin F.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ,
      (∀ r, ContDiffOn ℝ ∞ (γc r) (J ×ˢ univ)) ∧ (∀ r, ContDiffOn ℝ ∞ (νc r) (J ×ˢ univ)) ∧
      ∀ t (ht : t ∈ J) (τ' : (F.diagram t (hJI ht)).TailSystem), τ'.Follows τ β rfl →
        ∀ r, τ'.cutStrand δ r = (fun s => γc r (t, s)) ∧
          τ'.cutFraming δ r = fun s => νc r (t, s) := by
  have hsub : J ×ˢ (univ : Set ℝ) ⊆ I ×ˢ univ := prod_mono hJI Subset.rfl
  have hsub' : J ×ˢ (univ : Set (ℝ × ℝ)) ⊆ I ×ˢ univ := prod_mono hJI Subset.rfl
  obtain ⟨x, hxs, hxeq⟩ := F.exists_contDiffOn_legX hI
  obtain ⟨γc, νc, hγc, hνc, h⟩ := τ.exists_contDiffOn_cut_of_follows β hJ (x := x)
    (γ := fun r p s => F.strand r (p, s)) (ν := fun r p s => F.framing r (p, s))
    (κ := fun c p q => F.plaque c (p, q))
    (fun r => (F.strand_contDiffOn r).mono hsub) (fun r => (F.framing_contDiffOn r).mono hsub)
    (fun c => (F.plaque_contDiffOn c).mono hsub') (fun ℓ => (hxs ℓ).mono hJI)
    (fun t ht => (hex t ht).elim fun τ' hτ' =>
      ⟨A, B, F.diagram t (hJI ht), rfl, τ', fun _ => rfl, fun _ => rfl,
        fun ℓ => hxeq t (hJI ht) ℓ, hτ'⟩) δ
  exact ⟨γc, νc, hγc, hνc, fun t ht τ' hτ' =>
    h t (F.diagram t (hJI ht)) rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun ℓ => hxeq t (hJI ht) ℓ) τ' hτ'⟩

end Smooth

section Value

variable {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)

/-- **The value is locally constant along a smooth family without annuli.** Let `F` be a smooth
family of diagrams without annuli between centred boundaries, over an open set of times. At all
times near a time `t₀` the diagram of the family has the value of the diagram at `t₀`. -/
theorem eventually_val_eq (hI : IsOpen I) (hann : ∀ r, F.graph.annular r = false)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    ∀ᶠ t in 𝓝 t₀, ∀ ht : t ∈ I,
      (F.diagram t ht).val hθ hA hB = (F.diagram t₀ ht₀).val hθ hA hB := by
  obtain ⟨X₀⟩ := (F.diagram t₀ ht₀).nonempty_cutting
  obtain ⟨β, hβ⟩ : ∃ β : ∀ c, (X₀.tails c).Blend, β = fun c => (X₀.tails c).halfBlend := ⟨_, rfl⟩
  have hγ₁ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      ContinuousAt (Function.uncurry fun p s => F.strand r (p, s)) (t₀, s) :=
    fun r s _ => (F.contDiffAt_strand hI r ht₀ s).continuousAt
  have hκ₁ : ∀ c q, ContDiffAt ℝ 1 (Function.uncurry fun p q => F.plaque c (p, q)) (t₀, q) :=
    fun c q => (F.contDiffAt_plaque hI c ht₀ q).of_le (by simp)
  -- the tails follow the family near `t₀`, and their sub-bands stay clear
  have h6 := X₀.tails.eventually_exists_follows_isFanClear β
    (γ := fun r p s => F.strand r (p, s)) (κ := fun c p q => F.plaque c (p, q)) (p₀ := t₀)
    hγ₁ hκ₁ (fun r s _ => rfl) (fun c => rfl) X₀.isFanClear X₀.isMonotone
  obtain ⟨ρ, hρ, h7⟩ := X₀.tails.eventually_isFanClear_subBand β
    (γ := fun r p s => F.strand r (p, s)) (κ := fun c p q => F.plaque c (p, q)) (p₀ := t₀)
    hγ₁ hκ₁ (fun r s _ => rfl) (fun c => rfl) X₀.isFanClear
  have h8 := eventually_all.2 fun c => F.tendsto_tailColumn hI ht₀ c
    (lt_min hρ (half_pos (X₀.tails c).halfWidth_pos))
  -- the following tails are fine, uniformly near `t₀`
  obtain ⟨η, -, h3⟩ := F.eventually_isFine_of_follows hI ht₀ X₀.tails β X₀.isClear.isSeparated
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h3
  obtain ⟨δ₁, hδ₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hpb
  have hδ₁' : (0 : ℝ) < δ₁ := hδ₁
  have hδ : δ₁ / 2 ∈ Ioo (0 : ℝ) δ₁ := ⟨half_pos hδ₁', half_lt_self hδ₁'⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hI.eventually_mem ht₀).and (hpa.and (h6.and (h7.and h8))))
  have hJ : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), t ∈ Metric.ball t₀ ε := fun t ht => by
    rw [Real.ball_eq_Ioo]
    exact ht
  have hJI : Ioo (t₀ - ε) (t₀ + ε) ⊆ I := fun t ht => (hball t (hJ t ht)).1
  have hfol : ∀ t (ht : t ∈ Ioo (t₀ - ε) (t₀ + ε)),
      ∃ τ' : (F.diagram t (hJI ht)).TailSystem, τ'.Follows X₀.tails β rfl ∧ τ'.IsFanClear ∧
        ∀ c, (τ' c).IsMonotone := fun t ht =>
    (hball t (hJ t ht)).2.2.1 (F.diagram t (hJI ht)) rfl (fun r s _ => rfl) (fun c => rfl)
  -- the cut ribbons are jointly smooth
  obtain ⟨γc, νc, hγc, hνc, hcut⟩ := F.exists_contDiffOn_cut_of_follows hI ht₀ X₀.tails β
    isOpen_Ioo hJI (fun t ht => (hfol t ht).imp fun τ' h => h.1) (δ₁ / 2)
  -- the value at a time of the interval, through the cut along the following tails
  have key : ∀ t (htJ : t ∈ Ioo (t₀ - ε) (t₀ + ε)), ∃ E : Diagram X₀.bottom B,
      ∃ h0 : E.graph.coupons = 0,
        E.HasStrands F.graph.cut (fun r s => γc r (t, s)) (fun r s => νc r (t, s)) ∧
        (F.diagram t (hJI htJ)).val hθ hA hB =
          (F.diagram t₀ ht₀).plugInsert ((F.diagram t₀ ht₀).plug θ) X₀.order
              X₀.colWord_bottom ≫ E.freeVal hθ h0 (X₀.isCut.isCentred hA) hB := by
    intro t htJ
    obtain ⟨τ', hfol, hclear, hmono⟩ := hfol t htJ
    obtain ⟨-, hpt, -, hfan', hcol'⟩ := hball t (hJ t htJ)
    have hfine : ∀ δ' ∈ Ioo 0 δ₁, τ'.IsFine δ' η := fun δ' hδ' =>
      hab hpt (hsub hδ') (hJI htJ) τ' hfol
    have hclose : ∀ c, |(F.diagram t (hJI htJ)).tailColumn c - (τ' c).column| <
        min ρ ((τ' c).halfWidth / 2) := fun c => by
      have h1 : (τ' c).column = (F.diagram t₀ ht₀).tailColumn c :=
        (hfol.column c).trans (X₀.column_eq c)
      have h2 : (τ' c).halfWidth = (X₀.tails c).halfWidth := hfol.halfWidth c
      rw [h1, h2]
      exact hcol' c (hJI htJ)
    obtain ⟨X, hXo, hX⟩ := F.exists_cutting_subBand hA hB X₀ hfol hclear hmono
      (fun c => ((hclose c).trans_le (min_le_right _ _)).le)
      (fun s => hfan' (F.diagram t (hJI htJ)) rfl (fun r s _ => rfl) (fun c => rfl) τ' hfol _ _
        (fun c => (hclose c).trans_le (min_le_left _ _)) s)
    have hE := F.isCut_followCut X₀ hfol hclear hfine hδ
    refine ⟨_, hE.coupons_eq_zero,
      ⟨rfl, fun r s => ⟨congrFun (hcut t htJ τ' hfol r).1 s,
        congrFun (hcut t htJ τ' hfol r).2 s⟩⟩, ?_⟩
    rw [val_eq_cutting_val hθ hann hA hB X]
    have hw : X₀.bottom.colWord =
        A.colWord ++ (F.diagram t (hJI htJ)).footWords X.order := by
      rw [hXo]
      exact X₀.colWord_bottom.trans
        (congrArg (A.colWord ++ ·) (F.footWords_diagram t₀ t ht₀ (hJI htJ) X₀.order).symm)
    rw [X.val_eq_plugVal_of_cutsIsotopic hθ hE hX hw _ hA hB]
    clear hX
    revert hw
    rw [hXo]
    intro hw
    exact congrArg (· ≫ _) (F.plugInsert_diagram t₀ t ht₀ (hJI htJ) θ X₀.order hw _)
  have hmem : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with t htJ ht
  obtain ⟨E, h0, hE, hval⟩ := key t htJ
  obtain ⟨E₀, h0', hE₀, hval₀⟩ := key t₀ hmem
  rw [hval, hval₀]
  exact congrArg (_ ≫ ·) (freeVal_eq_of_hasStrands hθ h0 (X₀.isCut.isCentred hA) hB h0'
    (Γ := F.graph.cut) hγc hνc (fun s hs => (key s hs).imp fun E h => h.2.1) htJ hmem hE hE₀)

/-- **The value is constant along a smooth family of diagrams without annuli.** Let `F` be a
smooth family of diagrams without annuli between centred boundaries, over an open preconnected
set of times. Then the diagrams of the family at any two times have the same value. -/
theorem val_eq (hI : IsOpen I) (hc : _root_.IsPreconnected I)
    (hann : ∀ r, F.graph.annular r = false) {t t' : ℝ} (ht : t ∈ I)
    (ht' : t' ∈ I) : (F.diagram t ht).val hθ hA hB = (F.diagram t' ht').val hθ hA hB := by
  have key : ∀ x ∈ I, ∀ᶠ y in 𝓝[I] x,
      (∀ (hx : x ∈ I) (hy : y ∈ I),
        (F.diagram x hx).val hθ hA hB = (F.diagram y hy).val hθ hA hB) ∧
      ∀ (hy : y ∈ I) (hx : x ∈ I),
        (F.diagram y hy).val hθ hA hB = (F.diagram x hx).val hθ hA hB := by
    intro x hx
    filter_upwards [nhdsWithin_le_nhds (F.eventually_val_eq hθ hA hB hI hann hx)] with y hy
    exact ⟨fun _ hy' => (hy hy').symm, fun hy' _ => hy hy'⟩
  exact hc.induction₂' (fun x y => ∀ (hx : x ∈ I) (hy : y ∈ I),
    (F.diagram x hx).val hθ hA hB = (F.diagram y hy).val hθ hA hB) key
    (fun x y z _ hy _ hxy hyz hx hz => (hxy hx hy).trans (hyz hy hz)) ht ht' ht ht'

end Value

end Family

end Diagram

end RibbonGraphB

end
