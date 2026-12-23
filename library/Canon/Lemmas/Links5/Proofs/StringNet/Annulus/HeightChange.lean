/-
Changes of the height keep the class of a graph on the annulus.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.CollarSqueeze
import Canon.Lemmas.Links5.Proofs.StringNet.LegIsotopy
import Canon.Lemmas.Published5.StringNet.StackNear

/-!
# Changes of the height on the annulus

A change of the height of the cylinder that moves only points between the two circles of the
annulus, upwards, keeps the class of every graph on the annulus. It may move points near the
circles, since there the graph consists of vertical legs.

## Main results

* `Links5.StringNet.agreeNear_heightMap`: two changes of the height that coincide near a height.
* `Links5.StringNet.mk_eq_of_heightMap`: changes of the height keep the class.
-/

open CategoryTheory MonoidalCategory Set Filter Topology OrderDual Function
open BordismPresentation.StringNet BordismPresentation.StringNets
open FurtherTheorems.AnnularNets Published5.StringNet
open scoped Manifold

universe w v u

namespace Links5.StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Graphs that agree near a point do so after a change of the height. -/
theorem _root_.Published5.StringNet.AgreeNear.mapHeight {D E : GraphData C Cylinder} {x : Cylinder}
    (h : AgreeNear x D E) (f : ℝ ≃o ℝ) :
    AgreeNear (heightMap f x) (mapData (heightMap f) D) (mapData (heightMap f) E) :=
  h.image (heightMap f).isOpenMap (heightMap f).injective

/-- Two changes of the height that coincide near a height carry a graph to graphs that agree near
the image of this height. -/
theorem agreeNear_heightMap (G : ColouredGraph C orientation (univ : Set Cylinder)) {f g : ℝ ≃o ℝ}
    {x : Cylinder} (h : g =ᶠ[𝓝 x.2] f) : AgreeNear (heightMap f x)
      (mapData (heightMap g) G.toGraphData) (mapData (heightMap f) G.toGraphData) := by
  obtain ⟨O, hO, ho, hx⟩ := eventually_nhds_iff.1 h
  have hK := ((heightMap f).isOpenMap _ (ho.preimage continuous_snd)).isClosed_compl
  refine .of_agreeOutside hK (agreeOutside_mapData G (heightMap g).continuous
    (heightMap f).continuous hK (fun y hy => Prod.ext rfl ?_) fun y hy => Prod.ext rfl ?_)
    (not_not_intro ⟨x, hx, rfl⟩)
  all_goals obtain ⟨z, hz, e⟩ := not_not.1 hy
  · have h' : z.2 = y.2 := g.injective ((hO _ hz).trans (congrArg Prod.snd e))
    exact (congrArg g h').symm.trans ((hO _ hz).trans (congrArg f h'))
  · exact (heightMap f).injective e ▸ hO _ hz

variable [Preadditive C] [PivotalCategoryB C] {k : Type w} [Field k] [Linear k C]
  {V W : CircleValue C} {f : ℝ ≃o ℝ}

/-- A change of the height upwards that moves nothing near the circles keeps the class. -/
theorem exists_mk_eq_of_heightMap (hC : IsUnitCentral C) (hf : HasPieces (0 < ·) f) {a b : ℝ}
    (ha : 0 < a) (hb : b < 1) (hid : ∀ y ∉ Icc a b, f y = y) (hle : ∀ y, y ≤ f y)
    (Γ : AnnulusGraph V W) : ∃ Γ' : AnnulusGraph V W,
      Γ'.toGraphData = mapData (heightMap f) Γ.toGraphData ∧
        SpaceWithLegs.mk k Γ = SpaceWithLegs.mk k Γ' := by
  obtain ⟨K, hK, hKc, hL⟩ := Γ.agree
  have hF : IsClosed {x : Cylinder | x.2 ∈ Icc a b} := (isCompact_annulus a b).isClosed
  have key : (mapData (heightMap f) Γ.toGraphData).AgreeOutside Γ.toGraphData
      {x | x.2 ∈ Icc a b} := by
    refine agreeOutside_mapData Γ.toColouredGraph (heightMap f).continuous continuous_id hF
      (fun x hx => Prod.ext rfl ?_) fun x hx => Prod.ext rfl (hid _ hx)
    exact f.injective (hid _ hx)
  let Γ' : AnnulusGraph V W :=
    { imageGraph (isSurfaceEmbedding_heightMap hf) (mapsTo_univ _ _) Γ.toColouredGraph with
      agree := ⟨{x | x.2 ∈ Icc a b} ∪ K, union_subset (fun x hx => ⟨ha.trans_le hx.1,
        hx.2.trans_lt hb⟩) hK, (isCompact_annulus a b).union hKc, AgreeOutside.trans
          (agreeOutside_mono subset_union_left key) (agreeOutside_mono subset_union_right hL)⟩ }
  have hc : Continuous (uncurry fun r : ℝ => heightMap (minIso f (OrderIso.addRight |r|))) :=
    (continuous_fst.comp continuous_snd).prodMk
      ((f.continuous.comp (continuous_snd.comp continuous_snd)).min
        ((continuous_snd.comp continuous_snd).add continuous_fst.abs))
  have h1 : minIso f (OrderIso.addRight |(1 : ℝ)|) = f := OrderIso.ext (funext fun y => by
    refine min_eq_left ?_
    rw [abs_one, OrderIso.addRight_apply]
    by_cases hy : y ∈ Icc a b
    · have h := f.monotone (hy.2.trans hb.le)
      rw [hid 1 fun h => hb.not_ge h.2] at h
      linarith [hy.1]
    · linarith [hid y hy])
  refine ⟨Γ', rfl, mk_eq_of_isMoveFamily hC
    (F := {x : Cylinder | x.2 ∈ Ioo (a / 2) ((1 + b) / 2)}ᶜ) (O := {x : Cylinder | x.2 ∈ Icc a b}ᶜ)
    (H := fun r => heightMap (minIso f (OrderIso.addRight |r|)))
    (isOpen_Ioo.preimage continuous_snd).isClosed_compl ?_ hF.isOpen_compl
    (compl_subset_compl.2 fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    ⟨hc, fun r => ?_, fun x => ?_⟩ (fun r x hx => ?_) ?_⟩
  · rw [interior_compl, compl_subset_compl]
    refine Subset.trans (closure_minimal (fun x hx => ?_)
      (isCompact_annulus (a / 2) ((1 + b) / 2)).isClosed) fun x hx => ?_
    exacts [⟨hx.1.le, hx.2.le⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  · refine isMove_of_isSurfaceEmbedding (isSurfaceEmbedding_heightMap ?_) (mapsTo_univ _ _)
    exact .min hf (.of_affine (α := 1) (β := |r|) one_pos fun y => by simp)
  · refine Prod.ext rfl ?_
    change min (f x.2) (x.2 + |0|) = x.2
    simpa using hle x.2
  · refine Prod.ext rfl ?_
    change min (f x.2) (x.2 + |r|) = x.2
    simp [hid _ hx]
  · rw [h1]

omit [PivotalCategoryB C] in
/-- Two changes of the height that coincide at the loose ends of the legs carry the legs to graphs
that agree below every height of the lower legs, and above every height of the upper ones, at which
they coincide. -/
theorem agreeNear_legs {g : ℝ ≃o ℝ} {x : Cylinder} (h₁ : f (-1) = g (-1)) (h₂ : f 2 = g 2)
    (h : (∃ m ≤ 1 / 4, f m = g m ∧ x.2 < f m) ∨ ∃ m ≥ 3 / 4, f m = g m ∧ f m < x.2) :
    AgreeNear x (mapData (heightMap f) (strands (annulusLegs V W)))
      (mapData (heightMap g) (strands (annulusLegs V W))) := by
  rw [mapData_annulusLegs, mapData_annulusLegs]
  rcases h with ⟨m, hm, h, hx⟩ | ⟨m, hm, h, hx⟩
  · have hf : ∀ y, 1 / 4 ≤ y → f m ≤ f y := fun y h => f.monotone (hm.trans h)
    have hg : ∀ y, 1 / 4 ≤ y → f m ≤ g y := fun y h' => h.trans_le (g.monotone (hm.trans h'))
    refine .of_agreeOutside (isClosed_le continuous_const continuous_snd) ⟨?_, ?_⟩ hx.not_ge <;>
      refine fallingStrand_occursOutside_bottom ?_ ?_ ?_ ?_ <;>
      simp only [OrderIso.trans_apply, straightFall_zero, straightFall_one, OrderIso.dual_apply,
        ofDual_toDual, h₁, hf _ le_rfl, hg _ le_rfl]
    exacts [hf _ (by norm_num), hg _ (by norm_num)]
  · have hf : ∀ y ≤ 3 / 4, f y ≤ f m := fun y h => f.monotone (h.trans hm)
    have hg : ∀ y ≤ 3 / 4, g y ≤ f m := fun y h' => h ▸ g.monotone (h'.trans hm)
    refine .of_agreeOutside (isClosed_le continuous_snd continuous_const) ⟨?_, ?_⟩ hx.not_ge <;>
      refine fallingStrand_occursOutside_top ?_ ?_ ?_ ?_ <;>
      simp only [OrderIso.trans_apply, straightFall_zero, straightFall_one, OrderIso.dual_apply,
        ofDual_toDual, h₂, hf _ le_rfl, hg _ le_rfl]
    exacts [hf _ (by norm_num), hg _ (by norm_num)]

/-- A change of the height that moves nothing near the circles and is large between them. -/
theorem exists_cutoff {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) : ∃ g : ℝ ≃o ℝ, HasPieces (0 < ·) g ∧
    (∀ y, y ≤ g y) ∧ (∀ y ∉ Icc (δ / 2) (1 - δ / 2), g y = y) ∧ ∀ y, δ ≤ y → 1 - δ ≤ g y := by
  have h2 : 0 < 2 / δ := by positivity
  have h3 : 2 / δ * δ = 2 := div_mul_cancel₀ 2 h0.ne'
  refine ⟨maxIso (.refl ℝ) (minIso (affineIso h2 (δ / 2 - 1)) (affineIso (half_pos h0)
    ((1 - δ / 2) ^ 2))), .max hasPieces_refl (.min (hasPieces_affineIso _ _)
      (hasPieces_affineIso _ _)), fun y => le_max_left _ _, fun y hy => max_eq_left ?_,
    fun y hy => le_max_of_le_right (le_min ?_ ?_)⟩
  · rcases lt_or_ge y (δ / 2) with h | h
    · refine (min_le_left _ _).trans ?_
      change 2 / δ * y + (δ / 2 - 1) ≤ y
      nlinarith [(one_le_div h0).2 (by linarith : δ ≤ 2)]
    · refine (min_le_right _ _).trans ?_
      change δ / 2 * y + (1 - δ / 2) ^ 2 ≤ y
      nlinarith [lt_of_not_ge fun h' => hy ⟨h, h'⟩]
  · rw [affineIso_apply]
    nlinarith
  · rw [affineIso_apply]
    nlinarith

/-- **Changes of the height keep the class** when they move only points between the circles of the
annulus, upwards. -/
theorem mk_eq_of_heightMap (hC : IsUnitCentral C) (hf : HasPieces (0 < ·) f)
    (hid : ∀ y ∉ Ioo (0 : ℝ) 1, f y = y) (hle : ∀ y, y ≤ f y) {Γ Γ' : AnnulusGraph V W}
    (h : (mapData (heightMap f) Γ.toGraphData).AgreeOutside Γ'.toGraphData ∅) :
    SpaceWithLegs.mk k Γ = SpaceWithLegs.mk k Γ' := by
  obtain ⟨ε, h0, h1, ha⟩ := exists_agreeOutside Γ
  have hf1 : f (1 - ε / 2) < 1 :=
    (f.strictMono (by linarith)).trans_eq (hid 1 fun h => lt_irrefl _ h.2)
  obtain ⟨δ, hδ, h2, h3⟩ : ∃ δ > 0, δ ≤ ε / 2 ∧ δ ≤ 1 - f (1 - ε / 2) :=
    ⟨_, lt_min (half_pos h0) (sub_pos.2 hf1), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨g, hg, hg1, hg2, hg3⟩ := exists_cutoff hδ (by linarith)
  have heq : ∀ y ∈ Icc (ε / 2) (1 - ε / 2), f y = minIso f g y := fun y hy =>
    (min_eq_left (by linarith [f.monotone hy.2, hg3 y (h2.trans hy.1)])).symm
  have hid' : ∀ y ∉ Icc (δ / 2) (1 - δ / 2), minIso f g y = y := fun y hy =>
    (congrArg (min (f y)) (hg2 y hy)).trans (min_eq_right (hle y))
  obtain ⟨Γ₁, e, h₁⟩ := exists_mk_eq_of_heightMap (k := k) hC (f := minIso f g) (hf.min hg)
    (half_pos hδ) (by linarith) hid' (fun y => le_min (hle y) (hg1 y)) Γ
  have hE := isSurfaceEmbedding_heightMap hf
  refine h₁.trans (SpaceWithLegs.mk_eq_of_agreeOutside ?_ (AgreeOutside.trans (agreeOutside_of_near
    Γ₁.toColouredGraph (imageGraph hE (mapsTo_univ _ univ) Γ.toColouredGraph) finite_empty
    (fun _ h => h.elim) (fun _ h => h.elim) fun x _ => ?_) h))
  · rw [(isLegFamily_annulusLegs V W).1.interior_eq]
    exact ⟨proj ⟨0, 1 / 2⟩, one_half_pos, one_half_lt_one⟩
  · obtain ⟨z, rfl⟩ := (heightMap f).surjective x
    rw [e]
    by_cases hz : z.2 ∈ Ioo (ε / 2) (1 - ε / 2)
    · exact agreeNear_heightMap Γ.toColouredGraph ((isOpen_Ioo.eventually_mem hz).mono fun y hy =>
        (heq y (Ioo_subset_Icc_self hy)).symm)
    have hl : ∀ (p : ℝ ≃o ℝ) (z : Cylinder), z.2 ∉ Icc ε (1 - ε) →
        AgreeNear (heightMap p z) (mapData (heightMap p) Γ.toGraphData)
          (mapData (heightMap p) (strands (annulusLegs V W))) := fun p z h =>
      AgreeNear.mapHeight (.of_agreeOutside (isCompact_annulus _ _).isClosed ha h) p
    have hfix : ∀ y ∉ Ioo (0 : ℝ) 1, f y = minIso f g y := fun y hy =>
      (hid y hy).trans (hid' y fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩).symm
    obtain ⟨z', hz'⟩ := (heightMap (minIso f g)).surjective (heightMap f z)
    refine .symm ((hl f z fun h => hz ⟨by linarith [h.1], by linarith [h.2]⟩).trans
      (.trans (agreeNear_legs (hfix _ (by norm_num)) (hfix _ (by norm_num)) ?_)
        (hz' ▸ (hl (minIso f g) z' fun h => hz ?_).symm)))
    · rcases le_or_gt z.2 (ε / 2) with h | h
      · exact .inl ⟨ε, by linarith, heq ε ⟨by linarith, by linarith⟩, f.strictMono (by linarith)⟩
      · exact .inr ⟨1 - ε, by linarith, heq _ ⟨by linarith, by linarith⟩,
          f.strictMono (by linarith [not_lt.1 fun h' => hz ⟨h, h'⟩])⟩
    · have h' : ε / 2 < z'.2 ∧ z'.2 < 1 - ε / 2 := ⟨by linarith [h.1], by linarith [h.2]⟩
      rwa [f.injective ((heq _ (Ioo_subset_Icc_self h')).trans (congrArg Prod.snd hz'))] at h'

end Links5.StringNet
