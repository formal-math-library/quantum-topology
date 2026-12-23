import Canon.Lemmas.Supergeometry.Line.Rigidity
import Canon.Lemmas.Supergeometry.ReducedManifold
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Isometries between charts on whole overlaps

Two charts of a family of super Euclidean lines differ near each point by an isometry that depends
on the parameters.  If the fibres of the overlap are connected these isometries are one isometry,
which depends on the parameters of all points of the overlap.

## Main results

* `Supermanifold.LineChart.existsUnique_isometry`: the isometry on the whole overlap.
* `Supermanifold.LineFamily.exists_atlas`: every family has charts whose overlaps have connected
  fibres.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)

theorem lineIsometry_restrict_restrict {S : Supermanifold.{u}} {U V W : Opens S.space} (h : U ≤ V)
    (h' : V ≤ W) (g : LineIsometry (S.functions W)) :
    (g.map (S.restrict h')).map (S.restrict h) = g.map (S.restrict (h.trans h')) :=
  (LineIsometry.map_map _ _ _).trans (congrArg (LineIsometry.map · g)
    (SuperCommAlgebra.Hom.ext (funext fun _ => S.restrict_restrict _ _ _)))

theorem lineIsometry_eq_of_locally_eq {S : Supermanifold.{u}} {U : Opens S.space}
    {g g' : LineIsometry (S.functions U)} (h : ∀ s ∈ U, ∃ (V : Opens S.space) (hV : V ≤ U), s ∈ V ∧
      g.map (S.restrict hV) = g'.map (S.restrict hV)) : g = g' := by
  refine LineIsometry.ext (eq_of_locally_eq fun s hs => ?_)
    (SuperCommAlgebra.OddIsometry.ext (eq_of_locally_eq fun s hs => ?_)
      (eq_of_locally_eq fun s hs => ?_)) <;> obtain ⟨V, hV, hsV, e⟩ := h s hs
  exacts [⟨V, hV, hsV, congrArg LineIsometry.shift e⟩, ⟨V, hV, hsV, congrArg LineIsometry.sign e⟩,
    ⟨V, hV, hsV, congrArg LineIsometry.translation e⟩]

/-- Isometries of the line over the members of an open cover that agree near each point glue. -/
theorem exists_lineIsometry_glue {S : Supermanifold.{u}} {ι : Type u} {U : Opens S.space}
    {V : ι → Opens S.space} (hV : ∀ i, V i ≤ U) (hU : ∀ s ∈ U, ∃ i, s ∈ V i)
    (g : ∀ i, LineIsometry (S.functions (V i)))
    (h : ∀ i j, ∀ x ∈ V i ⊓ V j, ∃ (W : Opens S.space) (k : W ≤ V i) (k' : W ≤ V j), x ∈ W ∧
      (g i).map (S.restrict k) = (g j).map (S.restrict k')) :
    ∃ G : LineIsometry (S.functions U), ∀ i, G.map (S.restrict (hV i)) = g i := by
  have glue (a : ∀ i, S.functions (V i)) (ha : ∀ i j, ∀ x ∈ V i ⊓ V j, ∃ (W : Opens S.space)
      (k : W ≤ V i) (k' : W ≤ V j), x ∈ W ∧ S.restrict k (a i) = S.restrict k' (a j)) :
      ∃ b : S.functions U, ∀ i, S.restrict (hV i) b = a i := by
    refine (existsUnique_glue hV hU a fun i j => eq_of_locally_eq fun x hx => ?_).exists
    obtain ⟨W, k, k', hxW, e⟩ := ha i j x hx
    exact ⟨W, le_inf k k', hxW, (S.restrict_restrict _ _ _).trans
      (e.trans (S.restrict_restrict _ _ _).symm)⟩
  have ext {a b : S.functions U} (h : ∀ i, S.restrict (hV i) a = S.restrict (hV i) b) : a = b :=
    eq_of_locally_eq fun s hs => let ⟨i, hi⟩ := hU s hs; ⟨V i, hV i, hi, h i⟩
  obtain ⟨a, ha⟩ := glue (fun i => (g i).shift) fun i j x hx => by
    obtain ⟨W, k, k', hxW, e⟩ := h i j x hx
    exact ⟨W, k, k', hxW, congrArg LineIsometry.shift e⟩
  obtain ⟨η, hη⟩ := glue (fun i => (g i).translation) fun i j x hx => by
    obtain ⟨W, k, k', hxW, e⟩ := h i j x hx
    exact ⟨W, k, k', hxW, congrArg LineIsometry.translation e⟩
  obtain ⟨ε, hε⟩ := glue (fun i => (g i).sign) fun i j x hx => by
    obtain ⟨W, k, k', hxW, e⟩ := h i j x hx
    exact ⟨W, k, k', hxW, congrArg LineIsometry.sign e⟩
  refine ⟨⟨a, .ofParts ε η (ext fun i => ?_) (ext fun i => ?_) (ext fun i => ?_),
    ext fun i => ?_⟩, fun i => LineIsometry.ext (ha i) (SuperCommAlgebra.OddIsometry.ext (hε i)
      (hη i))⟩
  · rw [(S.restrict _).map_parity, hε, (g i).oddIsometry.parity_sign]
  · rw [map_mul, hε, map_one, (g i).oddIsometry.sign_mul_sign]
  · rw [(S.restrict _).map_parity, map_neg, hη, (g i).oddIsometry.parity_translation]
  · rw [(S.restrict _).map_parity, ha, (g i).parity_shift]

namespace LineChart

theorem isOpen_sendsAt {S M : Supermanifold.{u}} (p : Hom M S) (c c' : LineChart M)
    {V : Opens S.space} (g : LineIsometry (S.functions V)) : IsOpen {y | c.SendsAt p c' g y} :=
  isOpen_iff_forall_mem_open.2 fun _ ⟨W, h, h', hV, hy, e⟩ =>
    ⟨W, fun _ hz => ⟨W, h, h', hV, hz, e⟩, W.2, hy⟩

/-- The parameters of the points of an open part of a chart are open. -/
theorem IsOpenEmbedding.isOpen_image {S M : Supermanifold.{u}} {p : Hom M S} {c : LineChart M}
    (hc : c.IsOpenEmbedding p) {O : Set M.space} (hO : IsOpen O) (h : O ⊆ c.domain) :
    IsOpen (p '' O) := by
  have e : p '' O = Prod.fst '' (c.position p '' (Subtype.val ⁻¹' O)) := by
    ext s
    simp only [mem_image, mem_preimage, exists_exists_and_eq_and]
    exact ⟨fun ⟨y, hy, e⟩ => ⟨⟨y, h hy⟩, hy, e⟩, fun ⟨y, hy, e⟩ => ⟨y, hy, e⟩⟩
  rw [e]
  exact isOpenMap_fst _ (hc.1.isOpenMap _ (hO.preimage continuous_subtype_val))

variable {M S : Supermanifold.{0}} {p : Hom M S} {c c' : LineChart M}

/-- Near the points of a connected part of a fibre the same isometry sends one chart to another. -/
theorem SendsAt.of_isPreconnected (hc : c.IsOpenEmbedding p) {P : Set M.space}
    (hP : IsPreconnected P) (hi : ∀ y ∈ P, c.IsometricAt p c' y)
    (hp : ∀ y ∈ P, ∀ z ∈ P, p y = p z) {V : Opens S.space} {g : LineIsometry (S.functions V)}
    {y z : M.space} (h : c.SendsAt p c' g y) (hy : y ∈ P) (hz : z ∈ P) : c.SendsAt p c' g z := by
  refine hP.induction₂' (fun a b => c.SendsAt p c' g a → c.SendsAt p c' g b) (fun x hx => ?_)
    (fun _ _ _ _ _ _ h₁ h₂ h => h₂ (h₁ h)) hy hz h
  obtain ⟨V', g', h'⟩ := hi x hx
  have key {x x'} (hx : x ∈ P) (hx' : x' ∈ P) (h₁ : c.SendsAt p c' g' x)
      (h₂ : c.SendsAt p c' g' x') (h : c.SendsAt p c' g x) : c.SendsAt p c' g x' := by
    obtain ⟨U, k, k', hU, e⟩ := h₁.unique hc h
    exact h₂.congr k k' (hp x hx x' hx' ▸ hU) e
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((isOpen_sendsAt p c c' g').mem_nhds h')] with w hw hw'
  exact ⟨key hx hw h' hw', key hw hx hw' h'⟩

/-- If the fibres of an open part of the overlap of two charts are connected, exactly one isometry,
depending on the parameters of its points, sends one chart to the other. -/
theorem existsUnique_isometry (hc : c.IsOpenEmbedding p) {D : Opens M.space} (h : D ≤ c.domain)
    (h' : D ≤ c'.domain) (hi : ∀ y ∈ D, c.IsometricAt p c' y)
    (hP : ∀ s, IsPreconnected {y | y ∈ D ∧ p y = s}) {U : Opens S.space}
    (hD : D ≤ Opens.comap p.toContinuousMap U) (hU : ∀ s ∈ U, ∃ y ∈ D, p y = s) :
    ∃! g : LineIsometry (S.functions U), c'.coords.map (M.restrict h') =
      (g.map (p.pullTo hD)).apply (c.coords.map (M.restrict h)) := by
  have key (g : LineIsometry (S.functions U)) : c'.coords.map (M.restrict h') =
      (g.map (p.pullTo hD)).apply (c.coords.map (M.restrict h)) ↔
        ∀ y ∈ D, c.SendsAt p c' g y := by
    refine ⟨fun e y hy => ⟨D, h, h', hD, hy, e⟩, fun hg => ?_⟩
    have e (y) (hy : y ∈ D) : ∃ (W : Opens M.space) (k : W ≤ D), y ∈ W ∧
        (c'.coords.map (M.restrict h')).map (M.restrict k) =
          ((g.map (p.pullTo hD)).apply (c.coords.map (M.restrict h))).map (M.restrict k) := by
      obtain ⟨W, k, hW, hW', hV, hyW, e⟩ := (hg y hy).restrict hy
      refine ⟨W, k, hyW, ?_⟩
      rw [LineIsometry.map_apply, LineIsometry.map_map, map_restrict_restrict,
        map_restrict_restrict, e, p.restrict_comp_pullTo]
    refine LinePoint.ext (eq_of_locally_eq fun y hy => ?_)
      (eq_of_locally_eq fun y hy => ?_) <;> obtain ⟨W, k, hyW, e⟩ := e y hy
    exacts [⟨W, k, hyW, congrArg LinePoint.time e⟩, ⟨W, k, hyW, congrArg LinePoint.odd e⟩]
  have move {V : Opens S.space} {g : LineIsometry (S.functions V)} {y z : M.space} (hy : y ∈ D)
      (hz : z ∈ D) (e : p y = p z) (h : c.SendsAt p c' g y) : c.SendsAt p c' g z :=
    h.of_isPreconnected hc (hP (p y)) (fun x hx => hi x hx.1)
      (fun _ hx _ hx' => hx.2.trans hx'.2.symm) ⟨hy, rfl⟩ ⟨hz, e.symm⟩
  choose y hyD hy using hU
  choose V₀ g₀ h₀ using fun s : U => hi (y s.1 s.2) (hyD _ _)
  let V (s : U) : Opens S.space := ⟨p '' (D ∩ {r | c.SendsAt p c' (g₀ s) r}),
    hc.isOpen_image (D.2.inter (isOpen_sendsAt ..)) fun r hr => h hr.1⟩
  have hV (s : U) : V s ≤ V₀ s := by
    rintro _ ⟨r, ⟨-, _, _, _, h, hr, -⟩, rfl⟩
    exact h hr
  have hVU (s : U) : V s ≤ U := by
    rintro _ ⟨r, hr, rfl⟩
    exact hD hr.1
  obtain ⟨G, hG⟩ := exists_lineIsometry_glue hVU
    (fun s hs => ⟨⟨s, hs⟩, y s hs, ⟨hyD s hs, h₀ ⟨s, hs⟩⟩, hy s hs⟩)
    (fun s => (g₀ s).map (S.restrict (hV s))) fun s s' => by
      rintro _ ⟨⟨r, ⟨hr, hr₁⟩, rfl⟩, ⟨r', ⟨hr', hr₂⟩, e⟩⟩
      obtain ⟨W, k, k', hW, e'⟩ := hr₁.unique hc (move hr' hr e hr₂)
      refine ⟨W ⊓ (V s ⊓ V s'), inf_le_right.trans inf_le_left, inf_le_right.trans inf_le_right,
        ⟨hW, ⟨r, ⟨hr, hr₁⟩, rfl⟩, ⟨r', ⟨hr', hr₂⟩, e⟩⟩, ?_⟩
      rw [lineIsometry_restrict_restrict, lineIsometry_restrict_restrict,
        ← lineIsometry_restrict_restrict inf_le_left k, e', lineIsometry_restrict_restrict]
  have hG' (s) (hs : s ∈ U) : c.SendsAt p c' G (y s hs) :=
    SendsAt.congr (h₀ ⟨s, hs⟩) (hV _) (hVU _) ⟨_, ⟨hyD s hs, h₀ ⟨s, hs⟩⟩, rfl⟩ (hG _).symm
  refine ⟨G, (key G).2 fun z hz => move (hyD _ (hD hz)) hz (hy _ _) (hG' _ _), fun g' hg' =>
    lineIsometry_eq_of_locally_eq fun s hs => ?_⟩
  obtain ⟨W, k, k', hW, e⟩ := ((key g').1 hg' (y s hs) (hyD s hs)).unique hc (hG' s hs)
  exact ⟨W, k, hy s hs ▸ hW, e⟩

end LineChart

namespace LineChart

variable {M S : Supermanifold.{u}} {p : Hom M S} {c : LineChart M}

/-- A chart on a smaller open set. -/
abbrev restrict (c : LineChart M) {D : Opens M.space} (h : D ≤ c.domain) : LineChart M :=
  ⟨D, c.coords.map (M.restrict h)⟩

theorem IsOpenEmbedding.restrict (hc : c.IsOpenEmbedding p) {D : Opens M.space}
    (h : D ≤ c.domain) : (c.restrict h).IsOpenEmbedding p := by
  have e : (c.restrict h).position p = c.position p ∘ Set.inclusion h :=
    funext fun y => Prod.ext rfl (evalAt_restrict h y _)
  refine ⟨e ▸ hc.1.comp (Opens.isOpenEmbedding_of_le h), fun T f m hm => ?_⟩
  have key (g : Hom T M) (hD : ∀ t, g t ∈ D) : ((c.restrict h).pullback g).coords =
      m.map (T.restrict le_top) ↔ (c.pullback g).coords = m.map (T.restrict le_top) := by
    have hg : Opens.comap g.toContinuousMap D ≤ Opens.comap g.toContinuousMap c.domain :=
      fun _ ht => h ht
    have hg' : Opens.comap g.toContinuousMap c.domain ≤ Opens.comap g.toContinuousMap D :=
      fun t _ => hD t
    have e : ((c.restrict h).pullback g).coords = (c.pullback g).coords.map (T.restrict hg) :=
      LinePoint.ext (g.pullback_restrict h _) (g.pullback_restrict h _)
    refine e ▸ ⟨fun k => ?_, fun k =>
      (congrArg (LinePoint.map (T.restrict hg)) k).trans (map_restrict_restrict hg le_top m)⟩
    exact ((map_restrict_restrict hg' hg _).trans (LinePoint.ext (T.restrict_refl _ _)
      (T.restrict_refl _ _))).symm.trans ((congrArg (LinePoint.map (T.restrict hg')) k).trans
        (map_restrict_restrict hg' le_top m))
  obtain ⟨g, ⟨hg, hgp, hgm⟩, hu⟩ := hc.2 T f m fun t => by
    rw [e] at hm
    exact range_comp_subset_range _ _ (hm t)
  have hD (t) : g t ∈ D := by
    obtain ⟨y, hy⟩ := hm ⟨t, trivial⟩
    rw [e] at hy
    have e' : y.1 = g t := congrArg (fun w : c.domain => w.1)
      (hc.1.injective (hy.trans (position_of_coords_eq hg hgp hgm t).symm))
    exact e' ▸ y.2
  exact ⟨g, ⟨hD, hgp, (key g hD).2 hgm⟩, fun g' ⟨h₁, h₂, h₃⟩ =>
    hu g' ⟨fun t => h (h₁ t), h₂, (key g' h₁).1 h₃⟩⟩

theorem IsometricAt.restrict {c' : LineChart M} {y : M.space} (h : c.IsometricAt p c' y)
    {D : Opens M.space} (hD : D ≤ c.domain) (hy : y ∈ D) : (c.restrict hD).IsometricAt p c' y := by
  obtain ⟨V, g, W, hW, hW', hV, hyW, e⟩ := h
  refine ⟨V, g, W ⊓ D, inf_le_right, inf_le_left.trans hW', inf_le_left.trans hV, ⟨hyW, hy⟩, ?_⟩
  have e' := congrArg (LinePoint.map (M.restrict (inf_le_left : W ⊓ D ≤ W))) e
  rw [map_restrict_restrict, LineIsometry.map_apply, LineIsometry.map_map,
    map_restrict_restrict] at e'
  rw [e', map_restrict_restrict]
  exact congrArg (fun k => LineIsometry.apply (LineIsometry.map k g) _)
    (p.restrict_comp_pullTo hV inf_le_left)

/-- Each point of a chart has small neighbourhoods with connected fibres. -/
theorem IsOpenEmbedding.exists_box (hc : c.IsOpenEmbedding p) {y : M.space} (hy : y ∈ c.domain)
    {N : Set M.space} (hN : N ∈ 𝓝 y) : ∃ D : Opens M.space, y ∈ D ∧ D ≤ c.domain ∧ ↑D ⊆ N ∧
      ∀ s, IsPreconnected {z | z ∈ D ∧ p z = s} := by
  have hN' : Subtype.val ⁻¹' N ∈ 𝓝 (⟨y, hy⟩ : c.domain) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hN
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (hc.1.isOpenMap.image_mem_nhds hN')
  obtain ⟨A, hAA, hAo, hyA⟩ := mem_nhds_iff.1 hA
  obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.1 hB
  let t : ℝ := (c.position p ⟨y, hy⟩).2
  let D : Set c.domain := c.position p ⁻¹' A ×ˢ Metric.ball t ε
  refine ⟨⟨Subtype.val '' D, c.domain.2.isOpenMap_subtype_val _
    ((hAo.prod Metric.isOpen_ball).preimage hc.1.continuous)⟩,
    ⟨⟨y, hy⟩, ⟨hyA, Metric.mem_ball_self hε⟩, rfl⟩, ?_, ?_, fun s => ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact z.2
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, e⟩ := hAB ⟨hAA hz.1, hB hz.2⟩
    exact hc.1.injective e ▸ hw
  · have e : {z | z ∈ Subtype.val '' D ∧ p z = s} =
        Subtype.val '' (c.position p ⁻¹' (A ∩ {s}) ×ˢ Metric.ball t ε) := by
      ext z
      exact ⟨fun ⟨⟨w, hw, e⟩, h⟩ => ⟨w, ⟨⟨hw.1, (congrArg p e).trans h⟩, hw.2⟩, e⟩,
        fun ⟨w, hw, e⟩ => ⟨⟨w, ⟨hw.1.1, hw.2⟩, e⟩, (congrArg p e).symm.trans hw.1.2⟩⟩
    refine (congrArg IsPreconnected e).mpr (.image (hc.1.isInducing.isPreconnected_image.1 ?_) _
      continuous_subtype_val.continuousOn)
    rw [image_preimage_eq_of_subset]
    · exact ((subsingleton_singleton.anti inter_subset_right).isPreconnected).prod
        (Real.ball_eq_Ioo t ε ▸ isPreconnected_Ioo)
    · exact fun x hx => let ⟨w, _, e⟩ := hAB ⟨hAA hx.1.1, hB hx.2⟩; ⟨w, e⟩

/-- In a chart the intersection of connected parts of a fibre is connected. -/
theorem IsOpenEmbedding.isPreconnected_inter (hc : c.IsOpenEmbedding p) {A B : Set M.space}
    (hA : IsPreconnected A) (hB : IsPreconnected B) (hA' : A ⊆ c.domain) (hB' : B ⊆ c.domain)
    {s : S.space} (hsA : ∀ y ∈ A, p y = s) (hsB : ∀ y ∈ B, p y = s) : IsPreconnected (A ∩ B) := by
  have val {C : Set M.space} (hC : C ⊆ c.domain) :
      Subtype.val '' (Subtype.val ⁻¹' C : Set c.domain) = C :=
    image_preimage_eq_of_subset fun x hx => ⟨⟨x, hC hx⟩, rfl⟩
  have key {C : Set M.space} (hC : IsPreconnected C) (hC' : C ⊆ c.domain) (hs : ∀ y ∈ C, p y = s) :
      ∃ J : Set ℝ, J.OrdConnected ∧ c.position p '' (Subtype.val ⁻¹' C) = {s} ×ˢ J := by
    have h : IsPreconnected (c.position p '' (Subtype.val ⁻¹' C)) :=
      (Topology.IsInducing.subtypeVal.isPreconnected_image.1 ((val hC').symm ▸ hC)).image _
        hc.1.continuous.continuousOn
    refine ⟨_, (h.image _ continuous_snd.continuousOn).ordConnected, ?_⟩
    have h₁ (x) (hx : x ∈ c.position p '' (Subtype.val ⁻¹' C)) : x.1 = s := by
      obtain ⟨y, hy, rfl⟩ := hx
      exact hs y hy
    ext x
    refine ⟨fun hx => ⟨h₁ x hx, x, hx, rfl⟩, fun ⟨h, z, hz, e⟩ => ?_⟩
    exact Prod.ext ((h₁ z hz).trans h.symm) e ▸ hz
  obtain ⟨J, hJ, eJ⟩ := key hA hA' hsA
  obtain ⟨K, hK, eK⟩ := key hB hB' hsB
  have h : IsPreconnected (c.position p '' (Subtype.val ⁻¹' (A ∩ B))) := by
    rw [preimage_inter, image_inter hc.1.injective, eJ, eK, prod_inter_prod, inter_self]
    exact isPreconnected_singleton.prod (hJ.inter hK).isPreconnected
  exact val (inter_subset_left.trans hA') ▸
    (hc.1.isInducing.isPreconnected_image.1 h).image _ continuous_subtype_val.continuousOn

end LineChart

namespace LineFamily

variable {S : Supermanifold.{u}} (Y : LineFamily S)

/-- The same family with another atlas. -/
def withAtlas {A : Set (LineChart Y.total)} (hA : ∀ c ∈ A, c.IsOpenEmbedding Y.proj)
    (hY : ∀ c ∈ A, ∀ d ∈ Y.atlas, ∀ y ∈ c.domain, y ∈ d.domain → c.IsometricAt Y.proj d y)
    (h : ∀ y, ∃ c ∈ A, y ∈ c.domain) : LineFamily S where
  total := Y.total
  proj := Y.proj
  atlas := A
  isOpenEmbedding := hA
  exists_chart := h
  isometricAt c hc c' hc' y hy hy' :=
    let ⟨d, hd, hyd⟩ := Y.exists_chart y
    (hY c hc d hd y hy hyd).trans (hY c' hc' d hd y hy' hyd).symm

theorem exists_isometry_withAtlas {A : Set (LineChart Y.total)}
    (hA : ∀ c ∈ A, c.IsOpenEmbedding Y.proj)
    (hY : ∀ c ∈ A, ∀ d ∈ Y.atlas, ∀ y ∈ c.domain, y ∈ d.domain → c.IsometricAt Y.proj d y)
    (h : ∀ y, ∃ c ∈ A, y ∈ c.domain) :
    ∃ (φ : Isometry (.id S) (Y.withAtlas hA hY h) Y) (ψ : Isometry (.id S) Y (Y.withAtlas hA hY h)),
      φ.map.comp ψ.map = .id _ ∧ ψ.map.comp φ.map = .id _ :=
  ⟨⟨.id _, rfl, hY⟩, ⟨.id _, rfl, fun d hd c hc y hy hy' => (hY c hc d hd y hy' hy).symm⟩, rfl, rfl⟩

/-- Every family has charts whose overlaps have connected fibres. -/
theorem exists_atlas : ∃ A : Set (LineChart Y.total), (∀ c ∈ A, c.IsOpenEmbedding Y.proj) ∧
    (∀ c ∈ A, ∀ d ∈ Y.atlas, ∀ y ∈ c.domain, y ∈ d.domain → c.IsometricAt Y.proj d y) ∧
      (∀ y, ∃ c ∈ A, y ∈ c.domain) ∧ ∀ c ∈ A, ∀ c' ∈ A, ∀ s,
        IsPreconnected {y | y ∈ c.domain ⊓ c'.domain ∧ Y.proj y = s} := by
  let := metrizableSpaceMetric Y.total.space
  choose d hd hyd using Y.exists_chart
  choose r hr hrd using fun y => Metric.isOpen_iff.1 (d y).domain.2 y (hyd y)
  choose D hyD hD hDr hP using fun y => (Y.isOpenEmbedding _ (hd y)).exists_box (hyd y)
    (Metric.ball_mem_nhds y (div_pos (hr y) three_pos))
  refine ⟨range fun y => (d y).restrict (hD y), ?_, ?_, fun y => ⟨_, ⟨y, rfl⟩, hyD y⟩, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact (Y.isOpenEmbedding _ (hd y)).restrict (hD y)
  · rintro _ ⟨y, rfl⟩ d' hd' z hz hz'
    exact (Y.isometricAt _ (hd y) d' hd' z (hD y hz) hz').restrict (hD y) hz
  have key (y z) (h : r z ≤ r y) (s) : IsPreconnected {w | w ∈ D y ⊓ D z ∧ Y.proj w = s} := by
    obtain h' | ⟨w, hw, -⟩ := {w | w ∈ D y ⊓ D z ∧ Y.proj w = s}.eq_empty_or_nonempty
    · exact h' ▸ isPreconnected_empty
    have hz : (D z : Set Y.total.space) ⊆ (d y).domain := fun x hx => hrd y (by
      have h₁ := Metric.mem_ball.1 (hDr z hx)
      have h₂ := Metric.mem_ball.1 (hDr z hw.2)
      have h₃ := Metric.mem_ball.1 (hDr y hw.1)
      have h₄ := dist_triangle4 x z w y
      rw [dist_comm z w] at h₄
      exact Metric.mem_ball.2 (by linarith))
    convert (Y.isOpenEmbedding _ (hd y)).isPreconnected_inter (hP y s) (hP z s)
      (fun x hx => hD y hx.1) (fun x hx => hz hx.1) (fun _ h => h.2) (fun _ h => h.2) using 1
    ext x
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩⟩
  rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ s
  obtain h | h := le_total (r z) (r y)
  · exact key y z h s
  · exact inf_comm (D y) (D z) ▸ key z y h s

end LineFamily

end Supermanifold

end
