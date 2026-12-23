/-
Surgery on closed ribbons and on the same ribbons with two round ribbons framed 1 and -1.
-/
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.SurgeredRibbon.Number
import Canon.Lemmas.SurgeredRibbon.Surgery.DiagramTube
import Canon.Lemmas.SurgeredRibbon.Surgery.InsertCircle

/-!
# Balanced pairs of round ribbons

Two round ribbons with framing numbers `1` and `-1`, in disjoint cubes that the other closed ribbons
do not meet, change neither the result of the surgery nor the signature of the linking matrix.

## Main results

* `RibbonGraphB.exists_tube_round`: the tube of one round ribbon.
* `RibbonGraphB.exists_surgery_balanced`: the two surgeries.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace RibbonGraphB

open Manifold3.UnknotSurgery (S3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The cores of the ribbons of a diagram of annuli, read in the 3-sphere. -/
theorem Diagram.coreLink_toSphere_apply (Λ : Diagram A B) (h : ∀ r, Λ.graph.annular r = true)
    (i : Fin Λ.graph.ribbons) (t : ℝ) :
    (Λ.coreLink h).toSphere i t = CGP.sphereChart (Λ.strand i (t / (2 * Real.pi))) := by
  rw [CGP.sphereChart_eq]
  rfl

/-- **The tube of one round ribbon.** -/
theorem exists_tube_round (q : ℝ × ℝ × ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hq : closedBall q ρ ⊆ openCube)
    (k : ℤ) (X : C) (ε : Bool) :
    ∃ (L : Knot.Link (𝓡 3) S3 1) (T : Knot.Tube L),
      (∀ t, L 0 t = CGP.sphereChart (roundCircle q ρ (t / (2 * Real.pi)))) ∧
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (T.corePair 0).sphereLinkingNumber 0 1 = k ∧ (∀ p, T 0 p ∈ CGP.sphereChart '' openCube) ∧
      CGP.IsAnnulusOf (fun x => T 0 x) (Diagram.twistLoop Boundary.empty_pts Boundary.empty_pts q hρ
        hq k X ε : Diagram (Boundary.empty : Boundary C) Boundary.empty) (0 : Fin 1) := by
  let G : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
    Diagram.twistLoop Boundary.empty_pts Boundary.empty_pts q hρ hq k X ε
  have ha : ∀ r, G.graph.annular r = true := G.annular_of_coupons_eq_zero rfl
  obtain ⟨T, δ, hδ, hδρ, hT, hTO, hTs⟩ := G.exists_tube ha isOpen_openCube (fun p hp => by
    obtain ⟨s, rfl⟩ := Diagram.support_twistLoop_subset _ _ q hρ hq k X ε hp
    exact hq (roundCircle_mem_closedBall q hρ.le s)) hρ
  have hL := G.coreLink_toSphere_apply ha
  refine ⟨(G.coreLink ha).toSphere, T, hL (0 : Fin 1), hT, ?_, hTO (0 : Fin 1), δ, hδ,
    hTs (0 : Fin 1)⟩
  refine sphereLinkingNumber_corePair_of_round (i := (0 : Fin 1)) hρ hδ (by linarith)
    (hL (0 : Fin 1)) T fun s => ?_
  have h := hTs (0 : Fin 1) s 1 ⟨zero_le_one, le_rfl⟩
  rw [one_mul, Complex.ofReal_one] at h
  exact h.symm

/-- The ribbons of the union of two diagrams: those of the first. -/
theorem Diagram.union_castAdd {A' B' X Y : Boundary C} (F : Diagram A B) (G : Diagram A' B')
    (h : Disjoint F.support G.support) (hX : X.pts = A.pts ∪ A'.pts) (hY : Y.pts = B.pts ∪ B'.pts)
    (i : Fin F.graph.ribbons) :
    (F.union G h hX hY).strand (Fin.castAdd G.graph.ribbons i) = F.strand i ∧
      (F.union G h hX hY).framing (Fin.castAdd G.graph.ribbons i) = F.framing i := by
  simp [union]

/-- The ribbons of the union of two diagrams: those of the second. -/
theorem Diagram.union_natAdd {A' B' X Y : Boundary C} (F : Diagram A B) (G : Diagram A' B')
    (h : Disjoint F.support G.support) (hX : X.pts = A.pts ∪ A'.pts) (hY : Y.pts = B.pts ∪ B'.pts)
    (i : Fin G.graph.ribbons) :
    (F.union G h hX hY).strand (Fin.natAdd F.graph.ribbons i) = G.strand i ∧
      (F.union G h hX hY).framing (Fin.natAdd F.graph.ribbons i) = G.framing i := by
  simp [union]

/-- The last index is the one that the others miss. -/
theorem range_castAddEmb_one (n : ℕ) :
    range (Fin.castAddEmb 1 : Fin n ↪ Fin (n + 1)) = {Fin.natAdd n 0}ᶜ := by
  ext x
  refine Fin.addCases (fun i => ?_) (fun i => ?_) x
  · simp only [mem_range, Fin.castAddEmb_apply, exists_apply_eq_apply, mem_compl_iff,
      mem_singleton_iff, true_iff, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
    omega
  · simp [Subsingleton.elim i 0]

/-- **A balanced pair of round ribbons.** -/
theorem exists_surgery_balanced (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (hΛ : Λ.graph.coupons = 0) {q q' : ℝ × ℝ × ℝ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hq : closedBall q ρ ⊆ openCube) (hq' : closedBall q' ρ' ⊆ openCube)
    (hd : Disjoint (closedBall q ρ) (closedBall q' ρ')) {F : Set (ℝ × ℝ × ℝ)} (hF : IsClosed F)
    (hb : Disjoint (closedBall q ρ ∪ closedBall q' ρ') (F ∪ Λ.support))
    (hFΛ : Disjoint F Λ.support) :
    ∃ (Λ' : Diagram (Boundary.empty : Boundary C) Boundary.empty) (N : Set (ℝ × ℝ × ℝ)) (M : Type)
      (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (L : Knot.Link (𝓡 3) S3 Λ.graph.ribbons) (L' : Knot.Link (𝓡 3) S3 Λ'.graph.ribbons)
      (T : Knot.Tube L) (T' : Knot.Tube L') (φ φ' : S3 → M),
      Λ'.graph.coupons = 0 ∧ Disjoint F Λ'.support ∧
      Λ'.figure.bands = Λ.figure.bands ∪ roundBand q ρ 1 ∪ roundBand q' ρ' (-1) ∧
      (∀ i, CGP.IsAnnulusOf (fun x => T i x) Λ i) ∧
      (∀ i, CGP.IsAnnulusOf (fun x => T' i x) Λ' i) ∧
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ ∧
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T' 0 1 o φ' ∧
      IsOpen N ∧ F ⊆ N ∧ (∀ p ∈ N, φ (CGP.sphereChart p) = φ' (CGP.sphereChart p)) ∧
      (∀ x ∉ CGP.sphereChart '' openCube, φ x = φ' x) ∧
      ((L.linkingMatrix fun i => (T.corePair i).sphereLinkingNumber 0 1).map
          (Int.cast : ℤ → ℝ)).signature =
        ((L'.linkingMatrix fun i => (T'.corePair i).sphereLinkingNumber 0 1).map
          (Int.cast : ℤ → ℝ)).signature := by
  rw [disjoint_union_right] at hb
  -- the two round ribbons as diagrams
  let G : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
    Diagram.twistLoop Boundary.empty_pts Boundary.empty_pts q hρ hq 1 (𝟙_ C) true
  let G' : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
    Diagram.twistLoop Boundary.empty_pts Boundary.empty_pts q' hρ' hq' (-1) (𝟙_ C) true
  have hG : G.support ⊆ closedBall q ρ := fun p hp => by
    obtain ⟨s, rfl⟩ := Diagram.support_twistLoop_subset _ _ q hρ hq 1 (𝟙_ C) true hp
    exact roundCircle_mem_closedBall q hρ.le s
  have hG' : G'.support ⊆ closedBall q' ρ' := fun p hp => by
    obtain ⟨s, rfl⟩ := Diagram.support_twistLoop_subset _ _ q' hρ' hq' (-1) (𝟙_ C) true hp
    exact roundCircle_mem_closedBall q' hρ'.le s
  have hΛG : Disjoint Λ.support G.support :=
    (hb.2.mono_left (hG.trans subset_union_left)).symm
  let Λ₁ : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
    Λ.union G hΛG (union_empty _).symm (union_empty _).symm
  have hs₁ : Λ₁.support = Λ.support ∪ G.support :=
    Diagram.support_eq_union_of_figure_eq_sup _ _ _ (Λ.figure_union G hΛG _ _)
  have hΛG' : Disjoint Λ₁.support G'.support := by
    rw [hs₁, disjoint_union_left]
    exact ⟨(hb.2.mono_left (hG'.trans subset_union_right)).symm, hd.mono hG hG'⟩
  let Λ₂ : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
    Λ₁.union G' hΛG' (union_empty _).symm (union_empty _).symm
  have hs₂ : Λ₂.support = Λ.support ∪ G.support ∪ G'.support := by
    rw [← hs₁]
    exact Diagram.support_eq_union_of_figure_eq_sup _ _ _ (Λ₁.figure_union G' hΛG' _ _)
  have hc₂ : Λ₂.graph.coupons = 0 := by
    show Λ.graph.coupons + 0 + 0 = 0
    rw [hΛ]
  have ha := Λ₂.annular_of_coupons_eq_zero hc₂
  have hΛo : Λ.support ⊆ openCube := fun p hp => by
    obtain ⟨r, s, hs, rfl⟩ := (Diagram.mem_support_iff_of_coupons_eq_zero hΛ).1 hp
    exact Λ.strand_mem_openCube_of_empty r hs
  -- open sets that separate the pieces
  have hcl := Λ.isCompact_support.isClosed
  obtain ⟨O, N, hO, hN, hKO, hFN, hON⟩ := normal_separation
    (s := Λ.support ∪ closedBall q ρ ∪ closedBall q' ρ') (t := F ∪ openCubeᶜ)
    ((hcl.union isClosed_closedBall).union isClosed_closedBall)
    (hF.union isOpen_openCube.isClosed_compl)
    (disjoint_union_right.2 ⟨by
      rw [union_assoc]
      exact disjoint_union_left.2 ⟨hFΛ.symm, hb.1⟩,
      disjoint_compl_right_iff_subset.2 (union_subset (union_subset hΛo hq) hq')⟩)
  obtain ⟨P, W', hP, hW', hP', hqW', hPW'⟩ := normal_separation
    (hcl.union (isClosed_closedBall (x := q) (ε := ρ))) (isClosed_closedBall (x := q') (ε := ρ'))
    (disjoint_union_left.2 ⟨(hb.2.mono_left subset_union_right).symm, hd⟩)
  obtain ⟨Q, W, hQ, hW, hΛQ, hqW, hQW⟩ := normal_separation hcl
    (isClosed_closedBall (x := q) (ε := ρ)) (hb.2.mono_left subset_union_left).symm
  obtain ⟨T₂, δ, hδ, hδρ, hT₂, hTO, hTs⟩ := Λ₂.exists_tube ha hO (by
    rw [hs₂]
    exact (union_subset_union (union_subset_union_right _ hG) hG').trans hKO) (lt_min hρ hρ')
  have hO' : ∀ {U : Set (ℝ × ℝ × ℝ)}, IsOpen U → IsOpen (CGP.sphereChart '' U) := fun hU =>
    (Knot.isOpenEmbedding_stereoInv_triple.comp
      (Homeomorph.prodAssoc ℝ ℝ ℝ).symm.isOpenEmbedding).isOpenMap _ hU
  have hch : ∀ {U V : Set (ℝ × ℝ × ℝ)}, Disjoint U V →
      Disjoint (CGP.sphereChart '' U) (CGP.sphereChart '' V) := fun h =>
    (disjoint_image_iff CGP.sphereChart_injective).2 h
  -- the links and their tubes
  let L₂ : Knot.Link (𝓡 3) S3 Λ₂.graph.ribbons := (Λ₂.coreLink ha).toSphere
  let f₂ : Fin (Λ.graph.ribbons + 1) ↪ Fin Λ₂.graph.ribbons := Fin.castAddEmb 1
  let k₂ : Fin Λ₂.graph.ribbons := Fin.natAdd (Λ.graph.ribbons + 1) (0 : Fin 1)
  let f₁ : Fin Λ.graph.ribbons ↪ Fin (Λ.graph.ribbons + 1) := Fin.castAddEmb 1
  let k₁ : Fin (Λ.graph.ribbons + 1) := Fin.natAdd Λ.graph.ribbons (0 : Fin 1)
  let T₁ : Knot.Tube (L₂.sublink f₂) := (T₂.relabel f₂ fun _ => false).copy _ fun _ _ => rfl
  let T₀ : Knot.Tube ((L₂.sublink f₂).sublink f₁) :=
    (T₁.relabel f₁ fun _ => false).copy _ fun _ _ => rfl
  have hT₁ : T₁.PreservesOrientation (Manifold.sphereOrientation 3) := fun i => hT₂ (f₂ i)
  have hT₀ : T₀.PreservesOrientation (Manifold.sphereOrientation 3) := fun i => hT₁ (f₁ i)
  obtain ⟨o, ho⟩ := Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) T₀ hT₀
    (p := (0 : Fin Λ.graph.ribbons → ℤ)) (q := 1) (r := fun _ => -1) (s := 0) fun i => by simp
  obtain ⟨φ₀, hφ₀⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 ho
  -- the ribbons of the union
  have e₀ : ∀ i, Λ₂.strand (f₂ (f₁ i)) = Λ.strand i ∧ Λ₂.framing (f₂ (f₁ i)) = Λ.framing i :=
    fun i => ⟨(Λ₁.union_castAdd G' hΛG' _ _ (f₁ i)).1.trans (Λ.union_castAdd G hΛG _ _ i).1,
      (Λ₁.union_castAdd G' hΛG' _ _ (f₁ i)).2.trans (Λ.union_castAdd G hΛG _ _ i).2⟩
  have e₁ : Λ₂.strand (f₂ k₁) = roundCircle q ρ ∧ Λ₂.framing (f₂ k₁) = roundFraming 1 :=
    ⟨(Λ₁.union_castAdd G' hΛG' _ _ k₁).1.trans (Λ.union_natAdd G hΛG _ _ (0 : Fin 1)).1,
      (Λ₁.union_castAdd G' hΛG' _ _ k₁).2.trans (Λ.union_natAdd G hΛG _ _ (0 : Fin 1)).2⟩
  have e₂ : Λ₂.strand k₂ = roundCircle q' ρ' ∧ Λ₂.framing k₂ = roundFraming (-1) :=
    Λ₁.union_natAdd G' hΛG' _ _ (0 : Fin 1)
  have hL : ∀ i t, L₂ i t = CGP.sphereChart (Λ₂.strand i (t / (2 * Real.pi))) :=
    Λ₂.coreLink_toSphere_apply ha
  have hpar : ∀ i s, T₂ i (2 * Real.pi * s, 1) =
      CGP.sphereChart (Λ₂.strand i s + δ • Λ₂.framing i s) := fun i s => by
    simpa using (hTs i s 1 ⟨zero_le_one, le_rfl⟩).symm
  have hk₁ : ∀ t, L₂ (f₂ k₁) t = CGP.sphereChart (roundCircle q ρ (t / (2 * Real.pi))) :=
    fun t => by
    rw [hL, e₁.1]
  have hk₂ : ∀ t, L₂ k₂ t = CGP.sphereChart (roundCircle q' ρ' (t / (2 * Real.pi))) := fun t => by
    rw [hL, e₂.1]
  have hfr₁ : (T₁.corePair k₁).sphereLinkingNumber 0 1 = 1 :=
    sphereLinkingNumber_corePair_of_round (L := L₂.sublink f₂) (i := k₁) hρ hδ
      (by linarith [min_le_left ρ ρ']) hk₁ T₁ fun s => by
      rw [← e₁.1, ← e₁.2]
      exact hpar _ s
  have hfr₂ : (T₂.corePair k₂).sphereLinkingNumber 0 1 = -1 :=
    sphereLinkingNumber_corePair_of_round hρ' hδ (by linarith [min_le_right ρ ρ']) hk₂ T₂
      fun s => by
      rw [← e₂.1, ← e₂.2]
      exact hpar _ s
  have hmem : ∀ i t, Λ₂.strand i t ∈ Λ₂.strand i '' Icc 0 1 := fun i t => by
    rw [← periodic_fract (Λ₂.annular_periodic i (ha i)).1]
    exact ⟨_, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
  have hm₀ : ∀ i t, Λ.strand i t ∈ Λ.support := fun i t => by
    obtain ⟨s, hs, e⟩ := hmem (f₂ (f₁ i)) t
    rw [(e₀ i).1] at e
    exact e ▸ Λ.strand_mem_support i hs
  have hb₁ : closedBall q ρ ⊆ O := (subset_union_right.trans subset_union_left).trans hKO
  have hb₂ : closedBall q' ρ' ⊆ O := subset_union_right.trans hKO
  -- one circle after the other
  have hm₁ : ∀ i t, L₂ (f₂ (f₁ i)) t ∈ CGP.sphereChart '' Q := fun i t =>
    ⟨_, hΛQ (hm₀ i (t / (2 * Real.pi))), by rw [← (e₀ i).1, ← hL]⟩
  have hm₂ : ∀ i t, L₂ (f₂ i) t ∈ CGP.sphereChart '' P := fun i t => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine ⟨_, hP' (Or.inl (hm₀ j (t / (2 * Real.pi)))), ?_⟩
      rw [← (e₀ j).1, ← hL]
      rfl
    · rw [Subsingleton.elim j 0]
      exact ⟨_, hP' (Or.inr (roundCircle_mem_closedBall q hρ.le _)), (hk₁ t).symm⟩
  obtain ⟨φ₁, hφ₁, hφ₁e⟩ := exists_isSurgeryMap_insert T₁ hT₁ k₁ f₁ (range_castAddEmb_one _) hρ
    (hW.inter hO) (subset_inter hqW hb₁) hk₁ (Or.inl rfl) hfr₁ (hO' hQ)
    (hch (hQW.mono_right inter_subset_left)) hm₁ (A₀ := T₀) (fun _ _ => rfl) hφ₀
  obtain ⟨φ₂, hφ₂, hφ₂e⟩ := exists_isSurgeryMap_insert T₂ hT₂ k₂ f₂ (range_castAddEmb_one _) hρ'
    (hW'.inter hO) (subset_inter hqW' hb₂) hk₂ (Or.inr rfl) hfr₂ (hO' hP)
    (hch (hPW'.mono_right inter_subset_left)) hm₂ (A₀ := T₁) (fun _ _ => rfl) hφ₁
  have heq : ∀ x ∉ CGP.sphereChart '' O, φ₀ x = φ₂ x := fun x hx => by
    have h1 : ∀ i p, T₂ i p ≠ x := fun i p e => hx (e ▸ hTO i p)
    rw [hφ₂e x (fun h => hx (image_mono inter_subset_right h)) h1,
      hφ₁e x (fun h => hx (image_mono inter_subset_right h)) fun i p => h1 (f₂ i) p]
  refine ⟨Λ₂, N, _, inferInstance, inferInstance, inferInstance, o, (L₂.sublink f₂).sublink f₁, L₂,
    T₀, T₂, φ₀, φ₂, hc₂, ?_, ?_, fun i => ⟨δ, hδ, fun s c hc => ?_⟩,
    fun i => ⟨δ, hδ, fun s c hc => hTs i s c hc⟩, hφ₀, hφ₂, hN, subset_union_left.trans hFN,
    fun p hp => heq _ ?_, fun x hx => heq _ ?_, ?_⟩
  · rw [hs₂, union_assoc, disjoint_union_right]
    exact ⟨hFΛ, (hb.1.mono_left (union_subset_union hG hG')).symm⟩
  · rw [show Λ₂.figure = Λ.figure ⊔ G.figure ⊔ G'.figure from (Λ₁.figure_union G' hΛG' _ _).trans
        (congrArg (· ⊔ G'.figure) (Λ.figure_union G hΛG _ _)), Figure.bands_sup, Figure.bands_sup,
      Diagram.bands_figure_twistLoop, Diagram.bands_figure_twistLoop]
  · rw [← (e₀ i).1, ← (e₀ i).2]
    exact hTs (f₂ (f₁ i)) s c hc
  · rintro ⟨p', hp', e⟩
    exact Set.disjoint_left.1 hON hp' (CGP.sphereChart_injective e ▸ hp)
  · refine fun h => hx (image_mono (fun p hp => ?_) h)
    by_contra hpo
    exact Set.disjoint_left.1 hON hp (hFN (Or.inr hpo))
  · rw [signature_linkingMatrix_insert T₂ k₂ f₂ (range_castAddEmb_one _) hρ' hk₂
        (fun i t => Set.disjoint_left.1 (hch (hPW'.mono_right hqW')) (hm₂ i t)) (A₀ := T₁)
        fun _ _ => rfl,
      signature_linkingMatrix_insert T₁ k₁ f₁ (range_castAddEmb_one _) hρ hk₁
        (fun i t => Set.disjoint_left.1 (hch (hQW.mono_right hqW)) (hm₁ i t)) (A₀ := T₀)
        fun _ _ => rfl, hfr₁, hfr₂]
    simp

end RibbonGraphB
