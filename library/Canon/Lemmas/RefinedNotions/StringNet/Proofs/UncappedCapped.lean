import Canon.Lemmas.RefinedNotions.StringNet.MapCongr
import Canon.Lemmas.RefinedNotions.StringNet.Proofs.UncappedLine
import Canon.Lemmas.RefinedNotions.StringNet.Proofs.UncappedStrand
import Canon.Lemmas.RefinedNotions.StringNet.PulledLine
import Canon.Lemmas.RefinedNotions.StringNet.SeveralDiscs
import Canon.Lemmas.RefinedNotions.StringNet.StraightStrand
import Canon.Lemmas.Published5.StringNet.InsertionUnit

/-!
# The class of a graph whose legs are continued and cut off again

A graph on a surface with one leg at every boundary circle is continued to the centres of the discs
that are glued to the circles, pushed out of these discs and made a graph with legs again. Its legs
have then two turns, which a string net does not see. So the new graph has the class of the old one.

## Main results

* `RefinedNotions.StringNet.mk_eq_of_forall_hasValue`: graphs with the same values in several discs.
* `RefinedNotions.StringNet.IsFilling.pushed_agreeOutside`: the two graphs far from the circles.
* `RefinedNotions.StringNet.IsFilling.mk_uncapped_capped`: the class.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open FurtherNotions.StringNetUnion Published5.StringNet
open scoped Manifold

universe w n s t v u

/-! ### A change of the height that lengthens the legs -/

/-- A change of the height that lengthens the legs: the surface is moved by `f` and squeezed
upwards, and the loose ends of the legs stay. -/
noncomputable def lengthen (f : ℝ ≃o ℝ) : ℝ ≃o ℝ :=
  maxIso (OrderIso.refl ℝ) (minIso (affineIso four_pos 3) (f.trans squeezeUp))

theorem lengthen_apply (f : ℝ ≃o ℝ) (y : ℝ) :
    lengthen f y = max y (min (4 * y + 3) (squeezeUp (f y))) :=
  rfl

theorem lengthen_neg_one (f : ℝ ≃o ℝ) : lengthen f (-1) = -1 := by
  rw [lengthen_apply, max_eq_left ((min_le_left _ _).trans (by norm_num))]

section Height

variable {f : ℝ ≃o ℝ}

theorem le_squeezeUp (h2 : 0 < f (-2)) : 3 / 4 ≤ squeezeUp (f (-(1 / 2))) := by
  have h3 : squeezeUp 0 = 3 / 4 := by norm_num [squeezeUp_apply]
  exact h3.symm.trans_le (squeezeUp.monotone (h2.le.trans (f.monotone (by norm_num))))

variable (hf : IsCollarChange f)
include hf

theorem isCollarChange_trans_squeezeUp : IsCollarChange (f.trans squeezeUp) where
  hasPieces := isCollarChange_squeezeUp.hasPieces.comp hf.hasPieces fun _ _ => mul_pos
  apply_of_le y hy := by
    rw [OrderIso.trans_apply, hf.apply_of_le y hy, isCollarChange_squeezeUp.apply_of_le y hy]

theorem isCollarChange_lengthen : IsCollarChange (lengthen f) where
  hasPieces := .max hasPieces_refl (.min (hasPieces_affineIso _ _)
    (isCollarChange_trans_squeezeUp hf).hasPieces)
  apply_of_le y hy := max_eq_left ((min_le_right _ _).trans
    ((isCollarChange_trans_squeezeUp hf).apply_of_le y hy).le)

theorem lengthen_of_le (hle : ∀ y, y ≤ f y) {y : ℝ} (hy : -(1 / 2) ≤ y) :
    lengthen f y = squeezeUp (f y) := by
  have hF := isCollarChange_trans_squeezeUp hf
  rw [lengthen_apply, min_eq_right,
    max_eq_right (show y ≤ squeezeUp (f y) from (hle y).trans (le_max_left _ _))]
  rcases le_total y 1 with h | h
  · exact (((f.trans squeezeUp).monotone h).trans_eq (hF.apply_of_le 1 le_rfl)).trans (by linarith)
  · exact (hF.apply_of_le y h).trans_le (by linarith)

end Height

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type} {c : Collars σ A}
  {k : Type w} [Field k] [Linear k C]

variable (k) in
/-- **Graphs with the same values in several discs** have the same class, if they have the same legs
and agree outside these discs. -/
theorem mk_eq_of_forall_hasValue {B : Type n} [Finite B] {E : B → ℂ → S}
    {L : LegFamily C c.interior} (hE : ∀ b, IsEmbeddedDisc σ c.interior (E b))
    (hdis : Pairwise fun a b => Disjoint (E a '' unitSquare) (E b '' unitSquare))
    {G G' : GraphWithLegs σ c.interior L}
    (ha : G.AgreeOutside G'.toGraphData (⋃ b, E b '' unitSquare))
    (hv : ∀ b, ∃ (M : List (Leg C)) (y : 𝟙_ C ⟶ legsObj M),
      HasValue G.toGraphData (E b) unitSquare M y ∧ HasValue G'.toGraphData (E b) unitSquare M y) :
    SpaceWithLegs.mk k G = SpaceWithLegs.mk k G' := by
  let P : ColouredGraph C σ (univ : Set S) → Prop := fun G =>
    ∃ K ⊆ c.interior, IsCompact K ∧ G.AgreeOutside (strands L.1) K
  have hP : ∀ {G G' : ColouredGraph C σ univ} {D : Set S}, IsCompact D → D ⊆ c.interior →
      G.AgreeOutside G'.toGraphData D → P G → P G' := fun hD hDc ha ⟨K, hK, hKc, h⟩ =>
    ⟨_ ∪ K, union_subset hDc hK, hD.union hKc, AgreeOutside.trans (agreeOutside_mono
      subset_union_left ⟨ha.2, ha.1⟩) (agreeOutside_mono subset_union_right h)⟩
  refine (rel_of_forall_hasValue (R := fun G G' : ColouredGraph C σ univ => (P G ↔ P G') ∧
    ∀ (h : P G) (h' : P G'), SpaceWithLegs.mk k (⟨G, h⟩ : GraphWithLegs σ c.interior L) =
      SpaceWithLegs.mk k ⟨G', h'⟩) (fun b => (hE b).mono (subset_univ _)) hdis
    ⟨fun G => ⟨.rfl, fun _ _ => rfl⟩, fun h => ⟨h.1.symm, fun h₁ h₂ => (h.2 h₂ h₁).symm⟩,
      fun h h' => ⟨h.1.trans h'.1, fun h₁ h₂ => (h.2 h₁ (h.1.1 h₁)).trans (h'.2 _ h₂)⟩⟩
    (fun G G' ha => ⟨⟨hP isCompact_empty (empty_subset _) ha,
      hP isCompact_empty (empty_subset _) ⟨ha.2, ha.1⟩⟩, fun h h' => c.mk_eq_of_agreeOutside k ha⟩)
    (fun b G G' M y hy hy' ha => ?_) ha hv).2 G.agree G'.agree
  have hD : IsCompact (E b '' unitSquare) :=
    isCompact_unitSquare.image_of_continuousOn (continuousOn_disc (hE b))
  have hD' : E b '' unitSquare ⊆ c.interior := (hE b).mapsTo.image_subset
  exact ⟨⟨hP hD hD' ha, hP hD hD' ⟨ha.2, ha.1⟩⟩, fun h h' =>
    SpaceWithLegs.mk_eq_of_hasValue (hE b) hy hy' ha⟩

namespace IsFilling

variable {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
  [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {τ : SurfaceOrientation T} {ι : S → T} {h : A → ℂ → T}
  [Fintype A] (H : IsFilling c τ ι h) {Y : A → C} {W : A → CircleValue C}
  (hW : ∀ a, (W a).points = [(1 / 2, Y a)]) {f : ℝ ≃o ℝ}
  {Γ : GraphWithLegs σ c.interior (c.value W)}
  {G : MarkedGraph τ (range fun a => h a squareCentre) (ray h) fun a => (Y a)ᘁ}
  (hf : IsCollarChange f) (hle : ∀ y, y ≤ f y) (h2 : 0 < f (-2))
  (e : G.1.toGraphData = mapData (fill ι (c.shift f)) (H.capped hW Γ).1.toGraphData)
  (hG : IsClean h G.1.toGraphData)

include hf hle h2 e in
/-- **Far from the boundary circles** the graph that is cut off again is the old one, moved along
the collars. -/
theorem pushed_agreeOutside : (pushed c (H.trim (G := G.1) hG)).AgreeOutside
    (mapData (c.shift (lengthen f)) Γ.toGraphData)
      (⋃ a, c.map a '' {x | x.2 ≤ squeezeUp (f (-(1 / 2)))}) := by
  have := σ.t2Space
  have hι := H.isSurfaceEmbedding
  have hm := le_squeezeUp h2
  set m := squeezeUp (f (-(1 / 2)))
  have hlow : ∀ a (y : Cylinder), y.2 ≤ 0 →
      c.shift squeezeUp (c.map a y) ∈ ⋃ a, c.map a '' {x | x.2 ≤ m} := fun a y hy => by
    rw [c.shift_map]
    refine mem_iUnion.2 ⟨a, _, (squeezeUp.monotone hy).trans (hm.trans' ?_), rfl⟩
    norm_num [squeezeUp_apply]
  let Ψ := c.shift squeezeUp ∘ H.back ∘ H.pull ∘ fill ι (c.shift f)
  have e₀ : (pushed c (H.trim (G := G.1) hG)).toGraphData =
      mapData Ψ (H.capped hW Γ).1.toGraphData :=
    congrArg (mapData (c.shift squeezeUp)) ((H.toGraphData_trim hG).trans
      (congrArg (mapData (H.back ∘ H.pull)) e))
  -- the points that are moved above the circles
  have hΨ : ∀ x, (∀ a y, c.map a y = x → 0 < f y.2) → Ψ (ι x) = c.shift (f.trans squeezeUp) x := by
    intro x hx
    have hn := H.notMem_disc (x := c.shift f x) fun a y hy =>
      (hx a _ (c.shift_eq_map_iff.1 hy.symm).symm).trans_eq (f.apply_symm_apply y.2)
    change c.shift squeezeUp (H.back (H.pull (fill ι (c.shift f) (ι x)))) = _
    rw [fill_apply hι.injective, H.pull_eq fun a ha => hn a (image_mono openUnitSquare_subset ha),
      H.back_apply]
    rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | h'
    · rw [c.shift_map, c.shift_map, c.shift_map]
      rfl
    · rw [c.shift_of_forall _ h', c.shift_of_forall _ h', c.shift_of_forall _ h']
  -- the points of the continued legs
  have hcaps : Ψ '' (H.caps Y).support ⊆ ⋃ a, c.map a '' {x | x.2 ≤ m} := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨a, rfl⟩ | ⟨a, y, hy, rfl⟩ := H.exists_of_mem_caps hw
    · change c.shift squeezeUp (H.back (H.pull (fill ι (c.shift f) (h a squareCentre)))) ∈ _
      rw [H.back_pull_centre]
      exact hlow a _ (show (-1 : ℝ) ≤ 0 by norm_num)
    rcases lt_or_ge 0 (f y) with h0 | h0
    · rw [hΨ _ fun b z hz => by
        obtain ⟨rfl, rfl⟩ := c.eq_of_map_eq hz
        exact h0, c.shift_map]
      exact mem_iUnion.2 ⟨a, _, squeezeUp.monotone (f.monotone (show y ≤ -(1 / 2) by linarith)),
        rfl⟩
    · obtain ⟨s, hs, e₁⟩ := exists_polar_half_eq h0
      obtain ⟨z, hz, e₂⟩ := exists_polar_line (s := 3 / 4 + s / 2)
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      change c.shift squeezeUp (H.back (H.pull (fill ι (c.shift f) (ι (c.map a _))))) ∈ _
      rw [fill_apply hι.injective, c.shift_map, show heightMap f (proj ⟨1 / 2, y⟩) =
        proj ⟨1 / 2, f y⟩ from rfl, H.collar a (proj ⟨1 / 2, f y⟩) h0, e₁,
        H.pull_ray a ⟨hs.1.le, hs.2⟩, ← e₂, ← H.collar a (proj ⟨1 / 2, z⟩) hz, H.back_apply]
      exact hlow a _ hz
  obtain ⟨K₀, hK₀c, hK₀, ha⟩ := Γ.agree
  rw [e₀]
  refine AgreeOutside.trans (agreeOutside_mono hcaps
    (agreeOutside_image (H.meetAtLegs hW Γ).join_agreeOutside_left)) (AgreeOutside.trans
      (G' := mapData (c.shift (f.trans squeezeUp)) Γ.toGraphData) ?_ ?_)
  · exact agreeOutside_mapData_congr Γ.toGraphData (φ := Ψ ∘ ι) (fun x hx => hΨ x fun a y hy =>
      h2.trans_le (f.monotone (by linarith [(c.height_of_map_mem Γ (hy ▸ hx)).1]))) _
  · refine c.mapData_agreeOutside Γ (isCollarChange_trans_squeezeUp hf) (isCollarChange_lengthen hf)
      hK₀ ha (m := 0) (fun a y hy => (c.map_mem_interior a y).1 (hK₀c hy)) (by norm_num)
      ((hle 0).trans (le_max_left _ _)) (fun y hy => (lengthen_of_le hf hle (by linarith)).symm)
      (c.isClosed_below (by linarith)) (.inr fun a y hy => mem_iUnion.2 ⟨a, y, hy.2.trans
        (max_le (squeezeUp.monotone (f.monotone (by norm_num))) ?_), rfl⟩)
    rw [lengthen_neg_one]
    linarith

include hf hle h2 e in
/-- **A graph with legs that is continued to the marked points, pushed out of the discs and cut off
again** keeps its class. -/
theorem mk_uncapped_capped (hC : IsUnitCentral C) :
    SpaceWithLegs.mk k (H.uncapped hW G hG) = SpaceWithLegs.mk k Γ := by
  have := σ.t2Space
  obtain ⟨R, eR, hR⟩ := c.exists_mk_eq_of_shift (k := k) Γ hC (isCollarChange_lengthen hf)
    (fun y => le_max_left _ _) (lengthen_neg_one f)
  refine Eq.trans ?_ hR.symm
  set U := H.uncapped hW G hG
  obtain ⟨K₁, hK₁, hK₁c, ha₁⟩ := U.agree
  obtain ⟨K₂, hK₂, hK₂c, ha₂⟩ := R.agree
  obtain ⟨ε, hε, hε4, hgap⟩ := c.exists_gap (hK₁c.union hK₂c) (union_subset hK₁ hK₂)
  have hm := le_squeezeUp h2
  have hmM : squeezeUp (f (-(1 / 2))) < squeezeUp (f 0) :=
    squeezeUp.strictMono (f.strictMono (by norm_num))
  set m := squeezeUp (f (-(1 / 2)))
  set M := squeezeUp (f 0)
  -- the longer legs
  have hM : ∀ y ≤ M, (lengthen f).symm y ≤ 0 := fun y hy =>
    (lengthen f).symm_apply_le.2 (hy.trans_eq (lengthen_of_le hf hle (by norm_num)).symm)
  have hline : ∀ a y, c.map a y ∈ R.support → y.2 ≤ M → y = proj ⟨1 / 2, y.2⟩ := by
    intro a y hy hyM
    rw [eR, support_mapData] at hy
    obtain ⟨x, hx, e'⟩ := hy
    obtain rfl := c.shift_eq_map_iff.1 e'
    obtain ⟨p, hp, e''⟩ := (c.height_of_map_mem Γ hx).2 (hM _ hyM)
    obtain rfl : p = (1 / 2, Y a) := by simpa [hW] using hp
    exact Prod.ext (congrArg Prod.fst e'' :) rfl
  have hvertex : ∀ a y, 0 < y.2 → y.2 ≤ M → ∀ w, R.vertex w ≠ c.map a y := by
    intro a y h0 hyM w hw
    obtain ⟨v, hv⟩ : c.map a y ∈ range (mapData (c.shift (lengthen f)) Γ.toGraphData).vertex :=
      eR ▸ ⟨w, hw⟩
    have h1 := c.height_of_vertex Γ ⟨v, c.shift_eq_map_iff.1 hv⟩ (hM _ hyM)
    linarith [((lengthen f).symm_apply_eq.1 h1).trans (lengthen_neg_one f)]
  -- far from the circles
  have hfar : ∀ x, (∀ a y, c.map a y = x → m < y.2) → AgreeNear x U.toGraphData R.toGraphData := by
    intro x hx
    refine ((H.isInward_trim hW hG G.2).turned_near_upper fun a y h' => by
      linarith [hx a y h']).trans ?_
    rw [eR]
    refine .of_agreeOutside (c.isClosed_below (by linarith))
      (H.pushed_agreeOutside hW hf hle h2 e hG) fun h' => ?_
    obtain ⟨a, y, hy, e'⟩ := mem_iUnion.1 h'
    exact (hx a y e').not_ge hy
  -- the segments on which the graphs differ
  let Z : A → Set S := fun a => (fun t : ℝ => c.map a (proj ⟨1 / 2, t⟩)) '' Icc ε m
  have hZ : IsClosed (⋃ a, Z a) := isClosed_iUnion_of_finite fun a =>
    (isCompact_Icc.image ((c.isSurfaceEmbedding a).continuous.comp (continuous_proj.comp
      (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk
        continuous_id))))).isClosed
  have key : U.AgreeOutside R.toGraphData (⋃ a, Z a) := by
    refine agreeOutside_of_local U.toColouredGraph R.toColouredGraph fun x hx => ?_
    rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | h'
    · rcases le_or_gt y.2 ε with h1 | h1
      · exact (AgreeNear.of_agreeOutside hK₁c.isClosed ha₁ fun h' =>
          (hgap a y (.inl h')).not_ge h1).trans (AgreeNear.of_agreeOutside hK₂c.isClosed ha₂
            fun h' => (hgap a y (.inr h')).not_ge h1).symm
      rcases lt_or_ge m y.2 with h3 | h3
      · exact hfar _ fun b z hz => by
          obtain ⟨rfl, rfl⟩ := c.eq_of_map_eq hz
          exact h3
      have hn : y ≠ proj ⟨1 / 2, y.2⟩ := fun h' => hx (mem_iUnion.2 ⟨a, y.2, ⟨h1.le, h3⟩,
        congrArg (c.map a) h'.symm⟩)
      exact agreeNear_of_notMem U.toColouredGraph R.toColouredGraph
        (fun hy => hn (H.exists_of_mem_uncapped hW e hG hy (h3.trans hmM.le)))
        fun hy => hn (hline a y hy (h3.trans hmM.le))
    · exact hfar x fun a y hy => (h' a ⟨y, hy⟩).elim
  -- the discs round these segments
  let E : A → ℂ → S := fun a => c.map a ∘ patch (1 / 4) (3 / 4) (ε / 2) M
  have hE : ∀ a, IsEmbeddedDisc σ c.interior (E a) := fun a => by
    refine ((c.isSurfaceEmbedding a).disc (isEmbeddedDisc_patch (U := {x | 0 < x.2}) (by norm_num)
      (by norm_num) (by linarith) fun _ _ y hy => (half_pos hε).trans_le hy.1)).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (c.map_mem_interior a y).2 hy
  have hdis : Pairwise fun a b => Disjoint (E a '' unitSquare) (E b '' unitSquare) := by
    refine fun a b hab => disjoint_left.2 ?_
    rintro _ ⟨z, -, rfl⟩ ⟨w, -, e'⟩
    exact hab (c.eq_of_map_eq e').1.symm
  have hhalf : ∀ a s, E a ⟨1 / 2, s⟩ = c.map a (proj ⟨1 / 2, ε / 2 + (M - ε / 2) * s⟩) := by
    intro a s
    refine congrArg (c.map a) ((patch_apply _ _ _ _ _).trans (congrArg proj (Complex.ext ?_ rfl)))
    norm_num
  have hZE : ∀ a, Z a ⊆ E a '' openUnitSquare := by
    rintro a _ ⟨t, ht, rfl⟩
    have h0 : 0 < M - ε / 2 := by linarith
    refine ⟨⟨1 / 2, (t - ε / 2) / (M - ε / 2)⟩, ⟨by norm_num, div_pos (by linarith [ht.1]) h0,
      (div_lt_one h0).2 (by linarith [ht.2])⟩, ?_⟩
    rw [hhalf, mul_div_cancel₀ _ h0.ne', add_sub_cancel]
  have hfr : ∀ a, Disjoint (E a '' frontier unitSquare) (⋃ b, Z b) := by
    refine fun a => disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hz'
    obtain ⟨b, hb⟩ := mem_iUnion.1 hz'
    obtain ⟨w, hw, e'⟩ := hZE b hb
    obtain ⟨h1, h3⟩ := frontier_unitSquare_subset hz
    by_cases hab : b = a
    · subst hab
      exact h3 ((hE b).injOn (openUnitSquare_subset hw) h1 e' ▸ hw)
    · exact disjoint_left.1 (hdis hab) ⟨w, openUnitSquare_subset hw, e'⟩ ⟨z, h1, rfl⟩
  -- the values
  have hval := fun a => H.hasValue_uncapped hW e hG (hle 0) h2 a (half_pos hε) (by linarith)
  have hheight : ∀ z ∈ unitSquare, (patch (1 / 4) (3 / 4) (ε / 2) M z).2 ∈ Icc (ε / 2) M :=
    fun z hz => (rectMap_mem (by norm_num) (by linarith) hz).2
  refine mk_eq_of_forall_hasValue k hE hdis (agreeOutside_mono (iUnion_mono fun a =>
    (hZE a).trans (image_mono openUnitSquare_subset)) key) fun a => ⟨_, _, hval a, ?_⟩
  refine hasValue_of_line R.toColouredGraph (hE a) (by constructor <;> norm_num) (.inr ⟨rfl, rfl⟩)
    (fun w ⟨z, hz, e'⟩ => ?_) ?_ hZ (hfr a) key (hval a)
  · exact hvertex a _ ((half_pos hε).trans_le (hheight z hz).1) (hheight z hz).2 w e'.symm
  · rintro _ ⟨hx, z, hz, rfl⟩
    refine ⟨⟨1 / 2, z.im⟩, ⟨⟨by constructor <;> norm_num, hz.2⟩, rfl⟩, (hhalf a _).trans
      (congrArg (c.map a) (Eq.trans ?_ (hline a _ hx (hheight z hz).2).symm))⟩
    rw [patch_apply]
    rfl

end IsFilling

end RefinedNotions.StringNet
