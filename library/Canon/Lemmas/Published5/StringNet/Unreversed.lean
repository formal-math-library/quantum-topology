import Canon.Lemmas.BordismPresentation.StringNet.ReversedBack
import Canon.Lemmas.Published5.StringNet.Expansion
import Canon.Lemmas.Published5.StringNet.ReversedLegs
import Canon.Lemmas.Published5.StringNet.SquareCollarLegs

/-!
# Graphs with marked points as graphs with legs on the standard collars

A graph that is a straight edge near every marked point comes from a graph on the surface without
small squares round the marked points: all its edges are reversed. Near the boundary circles this
graph consists of vertical legs.

## Main results

* `Published5.StringNet.exists_unreversed`: the graph.
-/

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Supplements.StringNet
open scoped Manifold

universe w s v u b

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D : C → C} (θ : ∀ X : C, (Xᘁ : C) ≅ D X)
  {S : Type s} [TopologicalSpace S] [Nonempty S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type} [Fintype A]
  {h : A → ℂ → S} (hd : ∀ a, IsEmbeddedDisc σ univ (h a))
  (hdis : Pairwise fun a b => Disjoint (h a '' unitSquare) (h b '' unitSquare))

/-- **A graph with straight edges at the marked points is a graph with vertical legs** on the
standard collars, with all edges reversed. -/
theorem exists_unreversed (X : A → C) (hX : ∀ a b, D (X a) = D (X b) → X a = X b)
    {W : A → CircleValue C} (hW : ∀ a, (W a).points = [(0, X a)]) (G : ColouredGraph C σ univ)
    (hG : ∃ K ⊆ outerPart h (11 / 64), IsCompact K ∧
      G.AgreeOutside (strands (straightLegs h fun a => D (X a))) K)
    (hcol : ∀ e, ∃ Z, G.colour e = D Z) :
    ∃ Γ : GraphWithLegs (openOrientation σ (holedSurface hd)) (squareCollars hd hdis).interior
        ((squareCollars hd hdis).value W),
      G.AgreeOutside (reverseData θ (mapData Subtype.val Γ.toGraphData)) (outerPart h (1 / 8))ᶜ ∧
      ∃ K, IsCompact K ∧ (∀ a y, (squareCollars hd hdis).map a y ∈ K → 1 < y.2) ∧
        Γ.AgreeOutside (strands ((squareCollars hd hdis).fallingStrands W
          (straightFall (show (-1 : ℝ) < 2 by norm_num)))) K := by
  have := σ.t2Space
  have := nonempty_holedSurface hd hdis
  obtain ⟨K₀, hK₀, hK₀c, hGK⟩ := hG
  obtain ⟨D', θ', hD', hθ⟩ := exists_reverse_back (S := S) θ (P := range X) (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact hX a b)
  obtain ⟨R, hR, hRU, hleg⟩ := exists_lengthening (C := C) hd hdis
  have hφ := isSurfaceEmbedding_val σ (holedSurface hd)
  set c := squareCollars hd hdis
  have hU : IsOpen (outerPart h (1 / 8)) := (isClosed_boxes hd (by norm_num)).isOpen_compl
  -- the legs of the reversed graph
  have hlegs : (straightLegs h fun a => D (X a)).map (reverseStrand D') =
      Finset.univ.toList.map fun a => (fun t : ℝ => h a ⟨1 / 2, 1 - t / 2⟩, X a) := by
    refine (List.map_map ..).trans (List.map_congr_left fun a _ =>
      Prod.ext (funext fun t => ?_) (hD' _ ⟨a, rfl⟩))
    exact congrArg (fun y : ℝ => h a ⟨1 / 2, y⟩) (by ring)
  have h1 := AgreeOutside.trans (AgreeOutside.reverse θ' hGK)
    (agreeOutside_reverse_strands θ' (straightLegs h fun a => D (X a)) K₀)
  rw [hlegs] at h1
  have h2 := hleg (q := 43 / 64) (show (-1 : ℝ) < 2 by norm_num) ⟨by norm_num, le_rfl⟩ (by norm_num)
    X W hW
  set K₁ := K₀ ∪ upperRays h (43 / 64) with hK₁
  have h3 : (reverseGraph θ' G).AgreeOutside (mapData (R ∘ Subtype.val)
      (strands (c.fallingStrands W (straightFall (show (-1 : ℝ) < 2 by norm_num))))) K₁ :=
    AgreeOutside.trans (agreeOutside_mono subset_union_left h1)
      (agreeOutside_mono subset_union_right ⟨h2.2, h2.1⟩)
  have hK₁c : IsCompact K₁ := hK₀c.union (isCompact_upperRays hd (by norm_num))
  have hbox : ∀ {s t : ℝ}, s ≤ t → outerPart h t ⊆ outerPart h s := fun {s t} hst =>
    compl_subset_compl.2 (iUnion_mono fun a => image_mono
      (centredBox_subset (by simpa using hst) (by simpa using hst)))
  have hK₁U : K₁ ⊆ outerPart h (19 / 128) := union_subset (hK₀.trans (hbox (by norm_num)))
    (upperRays_subset hd hdis ⟨by norm_num, by norm_num⟩ (by norm_num))
  have hval : ∀ x ∈ outerPart h (1 / 8), ∃ y : holedSurface hd, y.1 = x := fun x hx =>
    ⟨⟨x, hbox (s := 1 / 32) (by norm_num) hx⟩, rfl⟩
  have hfix : ∀ y : holedSurface hd, y.1 ∈ outerPart h (1 / 8) → R y.1 = y.1 := fun y hy =>
    hRU _ hy
  have hsupp : (reverseGraph θ' G).support ⊆ range (R ∘ (Subtype.val : holedSurface hd → S)) := by
    intro x hx
    by_cases hxK : x ∈ K₁
    · have hx' := hbox (s := 1 / 8) (by norm_num) (hK₁U hxK)
      obtain ⟨y, rfl⟩ := hval x hx'
      exact ⟨y, hfix y hx'⟩
    · have := support_sdiff_subset hK₁c.isClosed h3.1 ⟨hx, hxK⟩
      rw [support_mapData] at this
      exact image_subset_range _ _ this
  obtain ⟨Γ, hΓ⟩ := exists_preimageGraph hφ hR (reverseGraph θ' G) hsupp
  set ι : S → holedSurface hd := invFun Subtype.val ∘ R.symm with hι
  have hinv : ∀ y : holedSurface hd, ι (R y.1) = y := fun y => by
    rw [hι, Function.comp_apply, R.symm_apply_apply, leftInverse_invFun Subtype.val_injective y]
  -- the graph near the boundary circles
  set K : Set (holedSurface hd) := Subtype.val ⁻¹' K₁
  have hKc : IsCompact K := Topology.IsInducing.subtypeVal.isCompact_preimage_iff (fun x hx => by
    obtain ⟨y, rfl⟩ := hval x (hbox (by norm_num) (hK₁U hx))
    exact ⟨y, rfl⟩) |>.2 hK₁c
  have hKy : ∀ a y, c.map a y ∈ K → 1 < y.2 := fun a y hy => by
    by_contra! hle
    refine hK₁U hy (mem_iUnion.2 ⟨a, _, squareRing_mem_centredBox_iff.2 ?_, rfl⟩)
    have := strictMono_ringRadius.monotone hle
    rw [ringRadius_eq (t := 1) ⟨by norm_num, by norm_num⟩] at this
    linarith
  have h4 : Γ.AgreeOutside (strands (c.fallingStrands W
      (straightFall (show (-1 : ℝ) < 2 by norm_num)))) K := by
    have := agreeOutside_image (φ := ι) h3
    have e : ∀ H : GraphData C (holedSurface hd), mapData ι (mapData (R ∘ Subtype.val) H) = H :=
      fun H => by
        simp only [mapData, ← comp_assoc]
        rw [comp_assoc ι R Subtype.val, show ι ∘ R ∘ Subtype.val = id from funext hinv]
        rfl
    rw [e] at this
    rw [hΓ]
    refine agreeOutside_mono ?_ this
    rintro _ ⟨x, hx, rfl⟩
    have hx' := hbox (s := 1 / 8) (by norm_num) (hK₁U hx)
    obtain ⟨y, rfl⟩ := hval x hx'
    rw [← hfix y hx', hinv]
    exact hx
  have h5 : (reverseGraph θ' G).AgreeOutside (mapData (R ∘ Subtype.val) Γ.toGraphData) ∅ := by
    rw [hΓ]
    refine agreeOutside_mapData_of_fix (reverseGraph θ' G) (φ := (R ∘ Subtype.val) ∘ ι)
      (fun x hx => ?_) ∅
    obtain ⟨y, rfl⟩ := hsupp hx
    exact congrArg (fun z : holedSurface hd => R z.1) (hinv y)
  have h6 := hθ G.toGraphData (fun e => (hcol e).imp fun _ => Eq.symm) (outerPart h (1 / 8))ᶜ
  have hband : ∀ {x y : ℝ} (hx : -1 < x) (hy : -1 < y), uIcc x y ⊆ Icc (1 / 4) 2 →
      (strands (c.fallingStrands W (straightFall hx))).OccursOutside
        (strands (c.fallingStrands W (straightFall hy)))
          (K ∪ ⋃ a, c.map a '' {y | y.2 ∈ Icc (1 / 4 : ℝ) 2}) := fun hx hy hxy =>
    c.fallingStrands_occursOutside (.inr fun a z hz => .inr (mem_iUnion.2
      ⟨a, mem_image_of_mem _ (hxy (by rwa [straightFall_zero, straightFall_zero] at hz))⟩))
        (.inl ((straightFall_one hx).trans (straightFall_one hy).symm))
  refine ⟨{ Γ with
    agree := ⟨K ∪ ⋃ a, c.map a '' {y | y.2 ∈ Icc (1 / 4 : ℝ) 2}, union_subset (fun x hx => ?_)
      (iUnion_subset fun a => ?_), hKc.union (isCompact_iUnion fun a => IsCompact.image ?_
        (c.isSurfaceEmbedding a).continuous), ?_⟩ }, ?_, K, hKc, hKy, h4⟩
  · obtain ⟨y, hy, e⟩ := (image_interior_squareCollars hd hdis).superset
      (hbox (s := 1 / 8) (by norm_num) (hK₁U hx))
    exact Subtype.val_injective e ▸ hy
  · rintro _ ⟨y, hy, rfl⟩
    exact (c.map_mem_interior a y).2 (lt_of_lt_of_le (by norm_num) hy.1)
  · rw [show {y : Cylinder | y.2 ∈ Icc (1 / 4 : ℝ) 2} = univ ×ˢ Icc (1 / 4) 2 from
      Set.ext fun y => ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩]
    exact isCompact_univ.prod isCompact_Icc
  · refine AgreeOutside.trans (agreeOutside_mono subset_union_left h4) ?_
    rw [show strands (c.value W).1 = _ from congrArg strands (c.legs_eq W)]
    exact ⟨hband _ _ (uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩),
      hband _ _ (uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)⟩
  · exact AgreeOutside.trans ⟨h6.2, h6.1⟩ (AgreeOutside.trans
      (agreeOutside_mono (empty_subset _) (AgreeOutside.reverse θ h5))
        (AgreeOutside.reverse θ (agreeOutside_mapData_comp hφ hU (fun x hx => hRU x hx) Γ)))

end Published5.StringNet
