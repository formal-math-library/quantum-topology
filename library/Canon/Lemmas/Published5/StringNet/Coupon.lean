import Canon.Lemmas.Published5.StringNet.Strip
import Canon.Lemmas.Published5.StringNet.StrandPieces

/-!
# A coupon on the annulus

## Main results

* `Published5.StringNet.exists_coupon`: a graph with one vertex in the annulus, at which all legs
  end and which has any given colour.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

universe v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {V W : CircleValue C}

omit [PivotalCategoryB C] in
/-- The vertices of the legs. -/
theorem vertex_annulusLegs {D : GraphData C Cylinder} (hD : D = strands (annulusLegs V W))
    (v : Fin D.numVertices) :
    (∃ p ∈ V.points, D.vertex v = proj ⟨p.1, 2⟩ ∨ D.vertex v = proj ⟨p.1, 3 / 4⟩) ∨
      ∃ p ∈ W.points, D.vertex v = proj ⟨p.1, 1 / 4⟩ ∨ D.vertex v = proj ⟨p.1, -1⟩ := by
  subst hD
  have key : ∀ q ∈ annulusLegs V W, ∀ b : Bool,
      (∃ p ∈ V.points, q.1 (cond b 0 1) = proj ⟨p.1, 2⟩ ∨ q.1 (cond b 0 1) = proj ⟨p.1, 3 / 4⟩) ∨
        ∃ p ∈ W.points, q.1 (cond b 0 1) = proj ⟨p.1, 1 / 4⟩ ∨
          q.1 (cond b 0 1) = proj ⟨p.1, -1⟩ := fun q hq b => by
    rcases List.mem_append.1 hq with h | h <;> obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    · refine .inl ⟨p, hp, ?_⟩
      cases b
      · exact .inr (congrArg proj (AffineMap.lineMap_apply_one _ _))
      · exact .inl (congrArg proj (AffineMap.lineMap_apply_zero _ _))
    · refine .inr ⟨p, hp, ?_⟩
      cases b
      · exact .inr (congrArg proj (AffineMap.lineMap_apply_one _ _))
      · exact .inl (congrArg proj (AffineMap.lineMap_apply_zero _ _))
  induction v using Fin.addCases with
  | left i => exact vertex_strandEnd (annulusLegs V W) i true ▸ key _ (List.getElem_mem i.2) true
  | right i => exact vertex_strandEnd (annulusLegs V W) i false ▸ key _ (List.getElem_mem i.2) false

/-- **A coupon**: all legs end at one vertex in the annulus, which may have any colour. -/
theorem exists_coupon (hC : IsUnitCentral C) (hV : ∀ x ∈ V.points, 0 < x.1)
    (hW : ∀ x ∈ W.points, 0 < x.1) (c : 𝟙_ C ⟶ lineObj (W.points.map (fun x => (x.2, true)) ++
      V.points.reverse.map fun x => (x.2, false))) :
    ∃ (G : AnnulusGraph V W) (v : Fin G.numVertices) (e : _ = G.ends v),
      (∀ w, (G.vertex w).2 ∈ Ioo (0 : ℝ) 1 → w = v) ∧ G.vertexColour v = c ≫ castLine e := by
  obtain ⟨G, hG⟩ := exists_legsGraph V W
  set G₀ : GraphWithLegs orientation strip (stripLegs hV hW) :=
    ⟨G, ∅, empty_subset _, isCompact_empty, hG ▸ agreeOutside_self _ _⟩
  obtain ⟨c₀, η, hη, hval⟩ := exists_isStripValue hV hW G₀
  obtain ⟨ηV, hηV, hpV⟩ := V.exists_isPart hV
  obtain ⟨ηW, hηW, hpW⟩ := W.exists_isPart hW
  obtain ⟨δ, hδ, hδη⟩ := exists_between (lt_min hη.1 (lt_min hηV hηW))
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hδη
  obtain ⟨h3, h4⟩ := lt_min_iff.1 h2
  have h5 := hη.2
  have hδV := hpV δ (1 - δ) hδ h3.le (by linarith) (by linarith)
  have hδW := hpW δ (1 - δ) hδ h4.le (by linarith) (by linarith)
  obtain ⟨ε, hε, hh⟩ := (stripNet hV hW G₀).exists_heights hC
  obtain ⟨s, hs, hsε⟩ := exists_between (lt_min hε (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨hs1, hs2⟩ := lt_min_iff.1 hsε
  have hd : IsEmbeddedDisc orientation univ (patch δ (1 - δ) s (1 - s)) :=
    isEmbeddedDisc_patch (by linarith) (by linarith) (by linarith) fun _ _ _ _ => trivial
  obtain ⟨Lb, Lr, Lt, Ll, -, eb, er, et, el, hv⟩ := hh (by linarith) (by linarith) hδV hδW
    (s := 0) (t := 1) (s' := s) (t' := 1 - s) ⟨by norm_num, hε⟩ ⟨by linarith, by norm_num⟩
    ⟨by linarith, hs1⟩ ⟨by linarith, by linarith⟩
    (hval δ (1 - δ) hδ h1.le (by linarith) (by linarith))
  have eL : (Lb ++ (Lr ++ (Lt ++ Ll))).map Leg.colour = W.points.map (fun x => (x.2, true)) ++
      V.points.reverse.map fun x => (x.2, false) := by
    simp [eb, er, et, el, oppositeLine, opposite]
  obtain ⟨G', v, E, hR, ha, -⟩ := exists_replacement G hd isPiece_unitSquare
    (hasLegs_of_hasValue G hd hv isPiece_unitSquare) squareCentre_mem_interior
    (c ≫ castLine eL.symm)
  obtain ⟨e, he⟩ := hR.colour_new
  have hK : patch δ (1 - δ) s (1 - s) '' unitSquare ⊆ {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} := by
    rintro _ ⟨z, hz, rfl⟩
    rw [patch_apply]
    change s + (1 - s - s) * z.im ∈ Ioo (0 : ℝ) 1
    constructor <;> nlinarith [hz.2.1, hz.2.2]
  have hmem : ∀ {x y : ℝ}, x ∈ Ioo δ (1 - δ) → y ∈ Icc s (1 - s) →
      proj ⟨x, y⟩ ∈ patch δ (1 - δ) s (1 - s) '' unitSquare := fun {x y} hx hy => by
    have h6 : 0 < 1 - δ - δ := by linarith
    have h7 : 0 < 1 - s - s := by linarith
    refine ⟨⟨(x - δ) / (1 - δ - δ), (y - s) / (1 - s - s)⟩, ⟨⟨div_nonneg (by linarith [hx.1]) h6.le,
      (div_le_one h6).2 (by linarith [hx.2])⟩, div_nonneg (by linarith [hy.1]) h7.le,
      (div_le_one h7).2 (by linarith [hy.2])⟩, ?_⟩
    rw [patch_apply]
    exact congrArg proj
      (Complex.ext (by simp only; field_simp; ring) (by simp only; field_simp; ring))
  refine ⟨⟨G', _, hK, isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd),
    hG ▸ ⟨ha.2, ha.1⟩⟩, v, eL.symm.trans e.symm, fun w hw => ?_, ?_⟩
  · by_contra hne
    obtain ⟨w₀, hw₀, e⟩ := hR.vertex_cases w hne
    replace hw : (G.vertex w₀).2 ∈ Ioo (0 : ℝ) 1 := e ▸ hw
    rcases vertex_annulusLegs hG w₀ with ⟨p, hp, h | h⟩ | ⟨p, hp, h | h⟩ <;> rw [h] at hw hw₀
    · exact absurd hw.2 (by change ¬ (2 : ℝ) < 1; norm_num)
    · exact hw₀ (hmem (hδV.mem p hp).2 ⟨by linarith, by linarith⟩)
    · exact hw₀ (hmem (hδW.mem p hp).2 ⟨by linarith, by linarith⟩)
    · exact absurd hw.1 (by change ¬ (0 : ℝ) < -1; norm_num)
  · rw [← cancel_mono (castLine e), he]
    simp

end Published5.StringNet
