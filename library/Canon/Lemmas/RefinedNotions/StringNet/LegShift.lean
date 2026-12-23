import Canon.Lemmas.RefinedNotions.StringNet.Cap
import Canon.Lemmas.RefinedNotions.StringNet.FillingShift
import Canon.Lemmas.RefinedNotions.StringNet.LoopTube
import Canon.Lemmas.Published5.StringNet.InsertionUnit

/-!
# A change of the height on a straight leg

A change of the height on one collar moves the vertex where the direction of the leg turns.
Otherwise it does not change the leg, since this is straight.

## Main results

* `RefinedNotions.StringNet.isSurfaceEmbedding_fill`: a map of a part of a surface as one of the
  surface.
* `RefinedNotions.StringNet.occursOutside_of_strand`: a vertical strand after changes of the height.
* `RefinedNotions.StringNet.IsFilling.agreeOutside_shift`: the graph changes only in a box.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set Function Topology Filter
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open scoped Manifold

universe s t v u

section Strand

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S}

/-- **The images of a vertical strand under two changes of the height** have the same pieces. -/
theorem occursOutside_of_strand (G : ColouredGraph C σ U) {E : Cylinder → S} (hE : IsEmbedding E)
    {x₀ : ℝ} {e : Fin G.numEdges} {α : ℝ → ℝ} {I : Set ℝ} (hα : StrictMonoOn α I)
    (hαc : ContinuousOn α I) (he : ∀ y ∈ I, α y ∈ Ioo 0 1 ∧ G.edge e (α y) = E (proj ⟨x₀, y⟩))
    (hs : ∀ y : Cylinder, y.2 ∈ I → E y ∈ G.support → y = proj ⟨x₀, y.2⟩) {ψ₁ ψ₂ : S → S}
    {f₁ f₂ : ℝ ≃o ℝ} (h₁ : ∀ y, ψ₁ (E y) = E (heightMap f₁ y))
    (h₂ : ∀ y, ψ₂ (E y) = E (heightMap f₂ y)) (hi : Injective ψ₁) (hc : Continuous ψ₁) :
    (mapData ψ₁ G.toGraphData).OccursOutside (mapData ψ₂ G.toGraphData)
      (E '' {y | f₁.symm y.2 ∈ I ∧ f₂.symm y.2 ∈ I})ᶜ := by
  have hp : ∀ {x : S}, x ∈ G.support → ψ₁ x ∈ E '' {y | f₁.symm y.2 ∈ I ∧ f₂.symm y.2 ∈ I} →
      ∃ y, f₁.symm y ∈ I ∧ f₂.symm y ∈ I ∧ ψ₁ x = E (proj ⟨x₀, y⟩) ∧
        x = G.edge e (α (f₁.symm y)) := by
    rintro x hx ⟨y, ⟨hy, hy'⟩, h⟩
    have h3 : E (heightMap f₁.symm y) = x := hi (by
      rw [← h, h₁]
      exact congrArg E ((heightMap f₁).apply_symm_apply y))
    have h4 := hs (heightMap f₁.symm y) hy (h3 ▸ hx)
    refine ⟨y.2, hy, hy', h ▸ congrArg E (Prod.ext (congrArg Prod.fst h4 :) rfl), ?_⟩
    rw [(he _ hy).2, ← h3, h4]
    rfl
  refine ⟨fun e₁ a ha b hb hab hn => ?_, fun v hv => ?_⟩
  · have hI : ∀ t ∈ Icc a b, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
    choose! u hu₁ hu₂ hu h' using fun t (ht : t ∈ Icc a b) =>
      hp (edge_mem_support G.toGraphData e₁ (hI t ht)) (not_not.1 (hn t ht))
    have key : ∀ t ∈ Icc a b, e₁ = e ∧ t = α (f₁.symm (u t)) := fun t ht =>
      eq_of_edge_eq G (he _ (hu₁ t ht)).1 (hI t ht) (h' t ht).symm
    obtain rfl := (key a (left_mem_Icc.2 hab.le)).1
    have hm : StrictMonoOn u (Icc a b) := fun t ht t' ht' h => by
      rw [(key t ht).2, (key t' ht').2, hα.lt_iff_lt (hu₁ t ht) (hu₁ t' ht')] at h
      exact f₁.symm.lt_iff_lt.1 h
    have hcu : ContinuousOn u (Icc a b) := by
      have h1 : ContinuousOn (fun t => E (proj ⟨x₀, u t⟩)) (Icc a b) :=
        (hc.comp_continuousOn ((continuousOn_graph_edge G e₁).mono hI)).congr fun t ht =>
          (hu t ht).symm
      exact continuous_snd.comp_continuousOn (hE.continuousOn_iff.2 h1)
    refine ⟨e₁, fun t => α (f₂.symm (u t)), rfl, fun t ht t' ht' h => hα (hu₂ t ht) (hu₂ t' ht')
      (f₂.symm.strictMono (hm ht ht' h)), hαc.comp (f₂.symm.continuous.comp_continuousOn hcu) hu₂,
      fun t ht => Ioo_subset_Icc_self (he _ (hu₂ t ht)).1, fun t ht => ?_⟩
    change ψ₂ (G.edge e₁ _) = ψ₁ (G.edge e₁ t)
    rw [hu t ht, (he _ (hu₂ t ht)).2, h₂]
    exact congrArg E (Prod.ext rfl (f₂.apply_symm_apply (u t)))
  · obtain ⟨y, hy, -, -, h⟩ := hp (.inl ⟨v, rfl⟩) (not_not.1 hv)
    exact absurd ⟨v, h⟩ (G.edge_mem e _ (he _ hy).1).2

end Strand

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type} [Fintype A] {c : Collars σ A} {τ : SurfaceOrientation T}
  {ι : S → T} {h : A → ℂ → T}
  {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- **An embedding of a part of a surface into itself** that moves nothing near the other points is
an embedding of the surface. -/
theorem isSurfaceEmbedding_fill (hι : IsSurfaceEmbedding σ τ ι) {g : S → S}
    (hg : IsSurfaceEmbedding σ σ g) (hid : ∀ y ∉ range ι, fill ι g =ᶠ[𝓝 y] id) :
    IsSurfaceEmbedding τ τ (fill ι g) := by
  have e : fill ι g ∘ ι = ι ∘ g := funext (fill_apply hι.injective g)
  refine ⟨continuous_iff_continuousAt.2 fun y => ?_, fun y y' h => ?_,
    fun e₁ he₁ e₂ he₂ y hy hy' => ?_⟩
  · by_cases hr : y ∈ range ι
    · obtain ⟨x, rfl⟩ := hr
      rw [← (IsOpenEmbedding.of_continuous_injective_isOpenMap hι.continuous hι.injective
        hι.isOpenMap).continuousAt_iff, e]
      exact (hι.continuous.comp hg.continuous).continuousAt
    · exact continuousAt_id.congr (hid y hr).symm
  · by_cases hr : y ∈ range ι <;> by_cases hr' : y' ∈ range ι
    · obtain ⟨x, rfl⟩ := hr
      obtain ⟨x', rfl⟩ := hr'
      rw [fill_apply hι.injective, fill_apply hι.injective] at h
      rw [hg.injective (hι.injective h)]
    · obtain ⟨x, rfl⟩ := hr
      rw [fill_apply hι.injective, fill_of_notMem _ hr'] at h
      exact (hr' ⟨_, h⟩).elim
    · obtain ⟨x, rfl⟩ := hr'
      rw [fill_apply hι.injective, fill_of_notMem _ hr] at h
      exact (hr ⟨_, h.symm⟩).elim
    · rwa [fill_of_notMem _ hr, fill_of_notMem _ hr'] at h
  · by_cases hr : y ∈ range ι
    · obtain ⟨x, rfl⟩ := hr
      obtain ⟨e₀, he₀, hx⟩ := σ.exists_chart x
      refine hι.positive_of_comp he₀ hx ?_ he₁ hy
      have := (hι.comp hg).positive e₀ he₀ e₂ he₂ x hx (by rwa [fill_apply hι.injective] at hy')
      rwa [comp_assoc, e]
    · rw [fill_of_notMem _ hr] at hy'
      obtain ⟨u, hu, B, hB, hs⟩ := τ.compatible e₁ he₁ e₂ he₂ y ⟨hy, hy'⟩
      refine ⟨_, inter_mem (inter_mem (e₁.continuousAt hy hu) (e₁.open_source.mem_nhds hy))
        (hid y hr), B, hB, fun x hx => ?_⟩
      obtain ⟨b, hb, eb⟩ := hs _ hx.1.1
      refine ⟨b, hb, Eq.trans ?_ eb⟩
      rw [comp_apply, comp_apply, e₁.left_inv hx.1.2]
      exact congrArg e₂ hx.2

/-- A box on a collar, from the height `-3` to the height `7 / 16`. -/
noncomputable abbrev loopBox (c : Collars σ A) (ι : S → T) (f : A) : ℂ → T :=
  ι ∘ c.map f ∘ patch (1 / 4) (3 / 4) (-3) (7 / 16)

namespace IsFilling

/-- The graph with straight legs near the boundary circles, continued to the marked points. -/
noncomputable abbrev straight (H : IsFilling c τ ι h) {Y : A → C}
    (Γ : GraphWithLegs σ c.interior (c.value fun a => legValue (Y a))) :
    MarkedGraph τ (range fun a => h a squareCentre) (ray h) fun a => (Y a)ᘁ :=
  H.capped (fun _ => rfl) (collarInsertion Γ fun a => identityGraph (legValue (Y a)))

variable (H : IsFilling c τ ι h) {Y : A → C}
  (Γ : GraphWithLegs σ c.interior (c.value fun a => legValue (Y a)))

/-- On the collars the graph is the leg. -/
theorem eq_of_mem_straight {a : A} {y : Cylinder} (hy : y.2 < 1 / 2)
    (hx : ι (c.map a y) ∈ (H.straight Γ).1.support) : y = proj ⟨1 / 2, y.2⟩ := by
  rcases (H.meetAtLegs (fun _ => rfl) (collarInsertion Γ fun a =>
    identityGraph (legValue (Y a)))).support_join_subset hx with hx | hx
  · rw [support_mapData] at hx
    obtain ⟨x, hx, e⟩ := hx
    obtain rfl := H.isSurfaceEmbedding.injective e
    rcases (c.meetAtLegs Γ fun a => identityGraph (legValue (Y a))).support_join_subset hx with
      hx | hx
    · exact absurd (c.height_of_mem_pushedGraph Γ hx).1 (not_le.2 hy)
    · have hx := (c.map_mem_collarGraph _).1 hx
      rw [lowerGraph_identityGraph] at hx
      obtain ⟨p, hp, t, -, rfl⟩ := exists_of_mem_support_strands hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain rfl := List.mem_singleton.1 hq
      rfl
  · obtain ⟨b, e⟩ | ⟨b, z, -, e⟩ := H.exists_of_mem_caps hx
    · exact (H.apply_ne _ b e).elim
    · obtain ⟨-, rfl⟩ := c.eq_of_map_eq (H.isSurfaceEmbedding.injective e)
      rfl

/-- The edge from a marked point runs along the leg. -/
theorem exists_edge_straight (a : A) {s t : ℝ} (hst : s ≤ t) (ht : t < -2) :
    ∃ e α, StrictMonoOn α (Icc s t) ∧ ContinuousOn α (Icc s t) ∧ ∀ y ∈ Icc s t,
      α y ∈ Ioo (0 : ℝ) 1 ∧ (H.straight Γ).1.edge e (α y) = ι (c.map a (proj ⟨1 / 2, y⟩)) := by
  obtain ⟨t', htt', ht'⟩ := exists_between ht
  have h2 : radius (-2) = 1 / 4 := by
    have := radius_intCast (-2)
    norm_num at this ⊢
    exact this
  have hI : ∀ y ∈ Icc (s - 1) t', 4 * radius y ∈ Icc (4 * radius (s - 1)) (4 * radius t') :=
    fun y hy => ⟨by linarith [strictMono_radius.monotone hy.1],
      by linarith [strictMono_radius.monotone hy.2]⟩
  have hI' : ∀ r ∈ Icc (4 * radius (s - 1)) (4 * radius t'), r ∈ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨by linarith [hr.1, radius_pos (s - 1)], by linarith [hr.2, strictMono_radius ht']⟩
  have hlt : 4 * radius (s - 1) < 4 * radius t' := by
    linarith [strictMono_radius (show s - 1 < t' by linarith)]
  obtain ⟨e, -, -, he, -⟩ := exists_edge_capGraph H.disc H.disjoint_disc Y a false
  have hray : ∀ y ≤ 0, (H.caps Y).edge e (4 * radius y) = ι (c.map a (proj ⟨1 / 2, y⟩)) :=
    fun y hy => by
      rw [H.collar a _ hy, polar_half, lineMap_rim]
      refine (congrFun he _).trans (congrArg (fun s => h a ⟨1 / 2, s⟩) ?_)
      change 1 / 2 + 4 * radius y / 8 = _
      ring
  obtain ⟨e', ψ, -, hm, hc, hψI, hψ⟩ := (H.meetAtLegs (fun _ => rfl) (collarInsertion Γ fun a =>
    identityGraph (legValue (Y a)))).join_agreeOutside_right.2.1 e (4 * radius (s - 1))
    (hI' _ (left_mem_Icc.2 hlt.le)) (4 * radius t') (hI' _ (right_mem_Icc.2 hlt.le)) hlt
    fun r hr hn => by
      obtain ⟨y, hy⟩ := exists_radius_eq (r := r / 4) (by linarith [hr.1, radius_pos (s - 1)])
      have hy' : y < -2 := strictMono_radius.lt_iff_lt.1 (by linarith [hr.2, strictMono_radius ht'])
      obtain rfl : r = 4 * radius y := by linarith
      rw [hray y (by linarith), support_mapData] at hn
      obtain ⟨x, hx, e⟩ := hn
      obtain rfl := H.isSurfaceEmbedding.injective e
      have := (c.height_of_map_mem _ hx).1
      linarith [show -1 ≤ y from this]
  have hsub : ∀ y ∈ Icc s t, y ∈ Icc (s - 1) t' := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hmono : StrictMonoOn (fun y => ψ (4 * radius y)) (Icc (s - 1) t') := fun y hy y' hy' h =>
    hm (hI y hy) (hI y' hy') (by linarith [strictMono_radius h])
  refine ⟨e', fun y => ψ (4 * radius y), hmono.mono hsub, hc.comp
    (continuous_radius.const_mul 4).continuousOn fun y hy => hI y (hsub y hy),
    fun y hy => ⟨⟨?_, ?_⟩, (hψ _ (hI y (hsub y hy))).trans (hray y (by linarith [hy.2]))⟩⟩
  · exact (hψI (left_mem_Icc.2 hlt.le)).1.trans_lt
      (hmono ⟨le_rfl, by linarith⟩ (hsub y hy) (by linarith [hy.1]))
  · exact (hmono (hsub y hy) ⟨by linarith, le_rfl⟩ (by linarith [hy.2])).trans_le
      (hψI (right_mem_Icc.2 hlt.le)).2

omit [Preadditive C] [PivotalCategoryB C] in
/-- A change of the height on one collar changes a graph that is a vertical strand there only in a
box, if it has no vertices below the box. -/
theorem agreeOutside_of_edge (H : IsFilling c τ ι h) (G : ColouredGraph C τ (univ : Set T)) (f : A)
    (hG : ∀ y : Cylinder, y.2 < 1 / 2 → ι (c.map f y) ∈ G.support → y = proj ⟨1 / 2, y.2⟩)
    (he : ∀ s t : ℝ, s ≤ t → t < -2 → ∃ e α, StrictMonoOn α (Icc s t) ∧ ContinuousOn α (Icc s t) ∧
      ∀ y ∈ Icc s t, α y ∈ Ioo (0 : ℝ) 1 ∧ G.edge e (α y) = ι (c.map f (proj ⟨1 / 2, y⟩)))
    {g : A → ℝ ≃o ℝ} (hg : ∀ a, HasPieces (0 < ·) (g a)) (hf : ∀ a ≠ f, g a = OrderIso.refl ℝ)
    {s : ℝ} (hs : ∀ y ∉ Icc s (7 / 16), g f y = y) (h2 : g f (-2) = 3 / 8) : G.AgreeOutside
      (mapData (fill ι (c.extend fun a => heightMap (g a))) G.toGraphData)
      (loopBox c ι f '' unitSquare) := by
  have := τ.t2Space
  have hι := H.isSurfaceEmbedding
  set ψ := fill ι (c.extend fun a => heightMap (g a)) with hψdef
  have hE : IsSurfaceEmbedding orientation τ (ι ∘ c.map f) := hι.comp (c.isSurfaceEmbedding f)
  have hψE : ∀ y, ψ ((ι ∘ c.map f) y) = (ι ∘ c.map f) (heightMap (g f) y) := fun y =>
    (fill_apply hι.injective _ _).trans (congrArg ι (c.extend_map _ f y))
  have hsymm : ∀ y ∈ Icc s (7 / 16), (g f).symm y ∈ Icc s (7 / 16) := fun y hy => by
    by_contra h
    rw [← (g f).apply_symm_apply y, hs _ h] at hy
    exact h hy
  set K := (ι ∘ c.map f) '' {y | y.2 ∈ Icc s (7 / 16)} with hKdef
  have hK : IsClosed K := ((isCompact_annulus s _).image hE.continuous).isClosed
  have hfix : ∀ x ∉ K, ψ x = x := fun x hx => by
    by_cases hr : x ∈ range ι
    · obtain ⟨x, rfl⟩ := hr
      rw [hψdef, fill_apply hι.injective]
      rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | hx'
      · rw [c.extend_map]
        by_cases ha : a = f
        · subst ha
          exact congrArg (ι ∘ c.map a) (Prod.ext rfl (hs _ fun hy => hx ⟨y, hy, rfl⟩))
        · rw [hf a ha]
          rfl
      · rw [c.extend_of_forall _ hx']
    · exact fill_of_notMem _ hr
  have hψ : IsSurfaceEmbedding τ τ ψ := isSurfaceEmbedding_fill hι
    (c.isSurfaceEmbedding_extend (fun a => isSurfaceEmbedding_heightMap (hg a)) fun a y hy => by
      by_cases ha : a = f
      · subst ha
        exact Prod.ext rfl (hs _ fun h => by linarith [h.2])
      · rw [hf a ha]
        rfl)
    fun y hy => mem_of_superset (hK.isOpen_compl.mem_nhds fun ⟨z, _, e⟩ => hy ⟨_, e⟩) hfix
  -- a point that is moved to a place on the collar
  have hpre : ∀ {x y}, ψ x = (ι ∘ c.map f) y → x = (ι ∘ c.map f) (heightMap (g f).symm y) :=
    fun {x y} h => hψ.injective <| by
      rw [h, hψE]
      exact congrArg _ ((heightMap (g f)).apply_symm_apply y).symm
  refine agreeOutside_of_local G (imageGraph hψ (mapsTo_univ _ _) G) fun x hx => ?_
  by_cases hxK : x ∈ K
  swap
  · refine AgreeNear.of_agreeOutside hK (agreeOutside_mapData G continuous_id hψ.continuous hK
      (fun x hx => (hfix x hx).symm) fun x hx => (hfix x ?_).symm) hxK
    rintro ⟨y, hy, rfl⟩
    refine hx ⟨_, ?_, (hψE y).symm⟩
    by_contra h
    have e : g f y.2 = y.2 := (g f).injective (hs _ h)
    exact h (show g f y.2 ∈ Icc s (7 / 16) from e.symm ▸ hy)
  obtain ⟨y, hy, rfl⟩ := hxK
  have hy1 : y.2 < 1 / 2 := lt_of_le_of_lt hy.2 (by norm_num)
  by_cases hyp : y = proj ⟨1 / 2, y.2⟩
  swap
  · refine agreeNear_of_notMem _ _ (fun h => hyp (hG y hy1 h)) fun h => hyp ?_
    rw [support_mapData] at h
    obtain ⟨z, hz, h⟩ := h
    rw [hpre h] at hz
    have := hG (heightMap (g f).symm y) (lt_of_le_of_lt (hsymm _ hy).2 (by norm_num)) hz
    exact Prod.ext (congrArg Prod.fst this :) rfl
  have hy3 : y.2 < -3 := by
    by_contra hy3
    refine hx ⟨⟨1 / 2, (y.2 + 3) / (7 / 16 + 3)⟩, ⟨by norm_num, ?_, ?_⟩, congrArg (ι ∘ c.map f) ?_⟩
    · exact div_nonneg (by linarith) (by norm_num)
    · exact (div_le_one (by norm_num)).2 (by linarith [hy.2])
    · rw [patch_apply, hyp]
      refine congrArg proj (Complex.ext (by norm_num) ?_)
      change -3 + (7 / 16 - -3) * ((y.2 + 3) / (7 / 16 + 3)) = y.2
      ring
  have hy4 : (g f).symm y.2 < -2 := (g f).symm_apply_lt.2 (by rw [h2]; linarith)
  obtain ⟨t, ht, ht'⟩ := exists_between (max_lt (hy3.trans (by norm_num)) hy4)
  obtain ⟨r, hr⟩ := exists_lt (min y.2 ((g f).symm y.2))
  obtain ⟨hr1, hr2⟩ := lt_min_iff.1 hr
  obtain ⟨ht1, ht2⟩ := max_lt_iff.1 ht
  obtain ⟨e, α, hα, hαc, he⟩ := he r t (hr1.trans ht1).le ht'
  have hEe := (IsOpenEmbedding.of_continuous_injective_isOpenMap hE.continuous hE.injective
    hE.isOpenMap).isEmbedding
  refine ⟨(ι ∘ c.map f) '' {y | y.2 ∈ Icc r t ∧ (g f).symm y.2 ∈ Icc r t},
    hE.isOpenMap.image_mem_nhds (inter_mem ?_ ?_), ?_, ?_⟩
  · exact continuous_snd.continuousAt.preimage_mem_nhds (Icc_mem_nhds hr1 ht1)
  · exact ((g f).symm.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Icc_mem_nhds hr2 ht2)
  · exact occursOutside_of_strand G hEe hα hαc he (fun y hy => hG y (by linarith [hy.2]))
      (ψ₁ := id) (f₁ := OrderIso.refl ℝ) (fun _ => rfl) hψE injective_id continuous_id
  · rw [show {y : Cylinder | y.2 ∈ Icc r t ∧ (g f).symm y.2 ∈ Icc r t} =
      {y | (g f).symm y.2 ∈ Icc r t ∧ y.2 ∈ Icc r t} from inter_comm _ _]
    exact occursOutside_of_strand G hEe hα hαc he (fun y hy => hG y (by linarith [hy.2]))
      (ψ₂ := id) (f₂ := OrderIso.refl ℝ) hψE (fun _ => rfl) hψ.injective hψ.continuous

/-- **A change of the height on a straight leg** changes the graph only in a box. -/
theorem agreeOutside_shift (f : A) {g : A → ℝ ≃o ℝ} (hg : ∀ a, HasPieces (0 < ·) (g a))
    (hf : ∀ a ≠ f, g a = OrderIso.refl ℝ) {s : ℝ} (hs : ∀ y ∉ Icc s (7 / 16), g f y = y)
    (h2 : g f (-2) = 3 / 8) : (H.straight Γ).1.AgreeOutside
      (mapData (fill ι (c.extend fun a => heightMap (g a))) (H.straight Γ).1.toGraphData)
      (loopBox c ι f '' unitSquare) :=
  H.agreeOutside_of_edge _ f (fun _ => H.eq_of_mem_straight Γ)
    (fun _ _ => H.exists_edge_straight Γ f) hg hf hs h2

end IsFilling

end RefinedNotions.StringNet
