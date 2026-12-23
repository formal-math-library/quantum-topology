import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossLoop
import Canon.Lemmas.RefinedNotions.StringNet.EdgeNear
import Canon.Lemmas.RefinedNotions.StringNet.LegShift
import Canon.Lemmas.Published5.StringNet.InsertionAssoc

/-!
# A loop on a collar and a loop round the marked point

The leg of a graph at a boundary circle is continued to the marked point. A loop round this circle
that crosses the leg is compared with a small loop round the marked point that is moved up along the
leg. The two graphs differ only in a box at the leg.

## Main results

* `RefinedNotions.StringNet.insertion_update_agree`: another graph on one annulus.
* `RefinedNotions.StringNet.IsFilling.capped_agree`: another graph on the surface.
* `RefinedNotions.StringNet.IsFilling.agreeOutside_crossLoop`: the two loops.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open scoped Manifold

universe s t v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

/-- Away from the horizontal circle the graph with the loop is the vertical strand. -/
theorem loopTubeData_agree_identityGraph (Y A : C) (s : Bool)
    (c : 𝟙_ C ⟶ lineObj [(Y, false), (A, s), (Y, true), (A, !s)]) :
    (loopTubeData Y A s c).AgreeOutside (identityGraph (legValue Y)).toGraphData
      {x | x.2 = 1 / 2} := by
  have hp (z w : ℂ) (y t : ℝ) (hz : z.re = 1 / 2) (hw : w.re = 1 / 2)
      (h : z.im + t * (w.im - z.im) = y) : proj (AffineMap.lineMap z w t) = proj ⟨1 / 2, y⟩ :=
    congrArg proj (Complex.ext (by simp [lineMap_re, hz, hw]) ((lineMap_im z w t).trans h))
  refine ⟨occursOutside_of_affine (fun e a b ha hab hb hn => ?_) fun v hv => ?_,
    occursOutside_of_affine (fun e a b ha hab hb hn => ?_) fun v hv => ?_⟩
  · change Fin 3 at e
    fin_cases e
    · exact ⟨(0 : Fin 1), 0, 1 / 2, by norm_num, by linarith, by linarith, rfl,
        fun t _ => hp _ _ _ _ rfl rfl (by simp; ring)⟩
    · exact ⟨(0 : Fin 1), 1 / 2, 1 / 2, by norm_num, by linarith, by linarith, rfl,
        fun t _ => hp _ _ _ _ rfl rfl (by simp; ring)⟩
    · exact absurd rfl (hn a ⟨le_rfl, hab.le⟩)
  · change Fin 3 at v
    fin_cases v
    · exact ⟨(0 : Fin 2), hp _ _ _ _ rfl rfl (by simp), rfl, Limits.zero_comp,
        exists_germ_of_singleton (a' := ((0 : Fin 1), true)) rfl rfl (r := 1 / 2) (by norm_num)
          fun t => hp _ _ _ _ rfl rfl (by simp; ring)⟩
    · exact ⟨(1 : Fin 2), hp _ _ _ _ rfl rfl (by norm_num), rfl, Limits.zero_comp,
        exists_germ_of_singleton (a' := ((0 : Fin 1), false)) rfl rfl (r := 1 / 2) (by norm_num)
          fun t => hp _ _ _ _ rfl rfl (by simp; ring)⟩
    · exact absurd rfl hv
  · change Fin 1 at e
    obtain rfl := Subsingleton.elim 0 e
    have key : ∀ t ∈ Icc a b, t ≠ 1 / 2 := by
      rintro t ht rfl
      refine hn _ ht ?_
      exact congrArg Prod.snd (hp ⟨1 / 2, 2⟩ ⟨1 / 2, -1⟩ (1 / 2) (1 / 2) rfl rfl (by norm_num))
    rcases lt_or_ge b (1 / 2) with h | h
    · exact ⟨(0 : Fin 3), 0, 2, by norm_num, by linarith, by linarith, rfl,
        fun t _ => (hp _ _ _ _ rfl rfl (by simp; ring)).symm⟩
    · have h' : 1 / 2 < a := by
        by_contra h'
        exact key _ ⟨not_lt.1 h', h⟩ rfl
      exact ⟨(1 : Fin 3), -1, 2, by norm_num, by linarith, by linarith, rfl,
        fun t _ => (hp _ _ _ _ rfl rfl (by simp; ring)).symm⟩
  · change Fin 2 at v
    fin_cases v
    · exact ⟨(0 : Fin 3), (hp _ _ _ _ rfl rfl (by simp)).symm, rfl, Limits.zero_comp,
        exists_germ_of_singleton (a' := ((0 : Fin 3), true)) rfl rfl (r := 2) (by norm_num)
          fun t => (hp _ _ _ _ rfl rfl (by simp; ring)).symm⟩
    · exact ⟨(1 : Fin 3), (hp _ _ _ _ rfl rfl (by norm_num)).symm, rfl, Limits.zero_comp,
        exists_germ_of_singleton (a' := ((1 : Fin 3), false)) rfl rfl (r := 2) (by norm_num)
          fun t => (hp _ _ _ _ rfl rfl (by simp; ring)).symm⟩

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
  [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type} [Fintype A] {c : Collars σ A} {τ : SurfaceOrientation T}
  {ι : S → T} {h : A → ℂ → T} [PivotalCategoryB C]

omit [PivotalCategoryB C] in
/-- **Another graph on one annulus** changes the composite in the same place. -/
theorem insertion_update_agree [DecidableEq A] {V W : A → CircleValue C}
    (Γ : GraphWithLegs σ c.interior (c.value V)) (F : ∀ a, AnnulusGraph (V a) (W a)) (a : A)
    {G G' : AnnulusGraph (V a) (W a)} {K : Set Cylinder} (hK : IsCompact K)
    (hK' : ∀ x ∈ K, x.2 < 2) (ha : G.AgreeOutside G'.toGraphData K) :
    (collarInsertion Γ (update F a G)).AgreeOutside (collarInsertion Γ (update F a G')).toGraphData
      (c.map a '' (heightMap squeezeDown '' K)) := by
  have := σ.t2Space
  have hocc : ∀ {G G' : AnnulusGraph (V a) (W a)}, G.OccursOutside G'.toGraphData K →
      (c.collarGraph (update F a G)).OccursOutside (c.collarGraph (update F a G')).toGraphData
        (c.map a '' (heightMap squeezeDown '' K)) := fun {G G'} h =>
    familyUnion_occursOutside _ c.disjoint fun b => by
      refine OccursOutside.trans ?_ (occursOutside_familyUnion (fun b => imageGraph
        (c.isSurfaceEmbedding b) (fun y _ => mem_range_self y) (lowerGraph (update F a G' b)))
          c.disjoint b _)
      by_cases hb : b = a
      · subst hb
        simp only [update_self]
        exact occursOutside_image (occursOutside_image h)
      · simp only [update_of_ne hb]
        exact (agreeOutside_self (imageGraph (c.isSurfaceEmbedding b) (mapsTo_univ _ univ)
          (lowerGraph (F b))) _).1
  have := (c.meetAtLegs Γ (update F a G)).join_congr (c.meetAtLegs Γ (update F a G'))
    isClosed_empty ((hK.image (heightMap squeezeDown).continuous).image
      (c.isSurfaceEmbedding a).continuous).isClosed (agreeOutside_self _ _)
    ⟨hocc ha.1, hocc ha.2⟩ (empty_disjoint _) (by
      rw [union_self]
      refine disjoint_left.2 ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ hz
      refine (c.height_of_mem_pushedGraph Γ hz).1.not_gt ?_
      exact (squeezeDown.strictMono (hK' x hx)).trans_eq squeezeDown_two)
  rwa [empty_union] at this

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  [PivotalCategoryB C] in
/-- A strand depends on the path only between its ends. -/
theorem strand_agree_of_eqOn {p q : ℝ → S} (h : EqOn p q (Icc 0 1)) (X : C) (K : Set S) :
    (strands [(p, X)]).AgreeOutside (strands [(q, X)]) K := by
  have key : ∀ {p q : ℝ → S}, EqOn p q (Icc 0 1) →
      (strands [(p, X)]).OccursOutside (strands [(q, X)]) K := fun h =>
    strands_occursOutside_of_eqOn fun r hr a b ha _ hb _ => by
      obtain rfl := List.mem_singleton.1 hr
      exact ⟨_, List.mem_singleton_self _, rfl, OrderIso.refl ℝ, fun t ht => (h ht).symm, ha, hb,
        fun _ => rfl, fun _ => rfl⟩
  exact ⟨key h, key h.symm⟩

namespace IsFilling

/-- **A change of the graph** off the legs changes the continued graph in the same place. -/
theorem capped_agree (H : IsFilling c τ ι h) {Y : A → C} {W : A → CircleValue C}
    (hW : ∀ a, (W a).points = [(1 / 2, Y a)]) {Γ Γ' : GraphWithLegs σ c.interior (c.value W)}
    {K : Set S} (hK : IsClosed (ι '' K)) (hK' : ∀ a x, x.2 ≤ -1 → c.map a x ∉ K)
    (ha : Γ.AgreeOutside Γ'.toGraphData K) :
    (H.capped hW Γ).1.AgreeOutside (H.capped hW Γ').1.toGraphData (ι '' K) := by
  have := τ.t2Space
  have := (H.meetAtLegs hW Γ).join_congr (H.meetAtLegs hW Γ') hK isClosed_empty
    (agreeOutside_image ha) (agreeOutside_self _ _) (by
      rw [union_self]
      refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ hz
      obtain ⟨a, e⟩ | ⟨a, y, hy, e⟩ := H.exists_of_mem_caps hz
      · exact H.apply_ne _ a e
      · exact hK' a _ hy (H.isSurfaceEmbedding.injective e ▸ hx)) (empty_disjoint _)
  rwa [union_empty] at this

/-- Off the loop the graph with the loop is the graph without it. -/
theorem loop_agree_straight [DecidableEq A] (H : IsFilling c τ ι h) {Y : A → C}
    (Γ : GraphWithLegs σ c.interior (c.value fun a => legValue (Y a))) (f : A) (B : C)
    (x : 𝟙_ C ⟶ lineObj [(Y f, false), (B, true), (Y f, true), (B, !true)]) :
    (H.capped (fun _ => rfl) (collarInsertion Γ (update (fun a => identityGraph (legValue (Y a))) f
      (loopTube (Y f) B true x)))).1.AgreeOutside (H.straight Γ).1.toGraphData
        (ι '' (c.map f '' {x | x.2 = 1 / 8})) := by
  have := τ.t2Space
  have hK : {x : Cylinder | x.2 = 1 / 2} = {x | x.2 ∈ Icc (1 / 2) (1 / 2)} := by simp
  have hc : IsCompact {x : Cylinder | x.2 = 1 / 2} := hK ▸ isCompact_annulus (1 / 2) (1 / 2)
  have e : squeezeDown (1 / 2) = 1 / 8 := by
    rw [squeezeDown_apply]
    norm_num
  have hK' : heightMap squeezeDown '' {x : Cylinder | x.2 = 1 / 2} = {x | x.2 = 1 / 8} := by
    ext x
    refine ⟨?_, fun hx => ⟨(x.1, 1 / 2), rfl, Prod.ext rfl (e.trans hx.symm)⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact (congrArg squeezeDown hx).trans e
  have h1 := insertion_update_agree Γ (fun a => identityGraph (legValue (Y a))) f
    (G := loopTube (Y f) B true x) (G' := identityGraph (legValue (Y f))) hc
    (fun x (hx : x.2 = 1 / 2) => by rw [hx]; norm_num)
    (loopTubeData_agree_identityGraph (Y f) B true x)
  rw [update_eq_self, hK'] at h1
  refine H.capped_agree _ (hK' ▸ (((hc.image (heightMap squeezeDown).continuous).image
    (c.isSurfaceEmbedding f).continuous).image H.isSurfaceEmbedding.continuous).isClosed) ?_ h1
  rintro a y hy ⟨z, hz, e⟩
  obtain ⟨-, rfl⟩ := c.eq_of_map_eq e
  exact absurd (hz.symm.trans_le hy) (by norm_num)

omit [Fintype A] [PivotalCategoryB C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [Category.{v} C] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The rim of a small square round a marked point after a change of the height. -/
theorem fill_shrunkDisc (H : IsFilling c τ ι h) (f : A) (g : A → ℝ ≃o ℝ) {m : ℤ} (hm : m ≤ 0)
    (u : ℝ) : fill ι (c.extend fun a => heightMap (g a))
      (shrunkDisc (h f) (2 ^ m) (rim (Int.fract u))) = ι (c.map f (proj ⟨9 / 8 - u, g f m⟩)) := by
  have h0 : (proj ⟨9 / 8 - u, m⟩ : Cylinder).2 ≤ 0 := show (m : ℝ) ≤ 0 by exact_mod_cast hm
  have e : shrunkDisc (h f) (2 ^ m) (rim (Int.fract u)) = ι (c.map f (proj ⟨9 / 8 - u, m⟩)) := by
    rw [H.collar f _ h0, polar_intCast, sub_sub_cancel]
    rfl
  rw [e, fill_apply H.isSurfaceEmbedding.injective, c.extend_map]
  rfl

/-- **The loop on the collar and the small loop round the marked point moved up** differ only in a
box. -/
theorem agreeOutside_crossLoop [DecidableEq A] (H : IsFilling c τ ι h) {Y : A → C}
    (Γ : GraphWithLegs σ c.interior (c.value fun a => legValue (Y a))) (f : A) (B : C)
    (x : 𝟙_ C ⟶ lineObj [(Y f, false), (B, true), (Y f, true), (B, !true)]) {g : A → ℝ ≃o ℝ}
    (hg : ∀ a, HasPieces (0 < ·) (g a)) (hf : ∀ a ≠ f, g a = OrderIso.refl ℝ)
    {s : ℝ} (hs : ∀ y ∉ Icc s (7 / 16), g f y = y) (h2 : g f (-2) = 3 / 8) {m : ℤ} (hm : m ≤ -3)
    (h1 : g f m = 1 / 8) {y : Center C}
    {L L' : MarkedGraph τ (range fun a => h a squareCentre) (ray h) fun a => (Y a)ᘁ}
    (hL : IsCrossLoop (h f) (5 / 8) (2 ^ m) y B (H.straight Γ).1.toGraphData L.1.toGraphData)
    (hr : (H.straight Γ).1.AgreeOutside L.1.toGraphData
      (shrunkDisc (h f) (2 ^ m) '' (rim '' Icc 0 1)))
    (hL' : L'.1.toGraphData = mapData (fill ι (c.extend fun a => heightMap (g a)))
      L.1.toGraphData) :
    (H.capped (fun _ => rfl) (collarInsertion Γ (update (fun a => identityGraph (legValue (Y a))) f
      (loopTube (Y f) B true x)))).1.AgreeOutside L'.1.toGraphData
        (loopBox c ι f '' unitSquare) := by
  have := τ.t2Space
  have hc : IsClosed (ι '' (c.map f '' {x | x.2 = 1 / 8})) := by
    have : {x : Cylinder | x.2 = 1 / 8} = {x | x.2 ∈ Icc (1 / 8) (1 / 8)} := by simp
    rw [this]
    exact (((isCompact_annulus _ _).image (c.isSurfaceEmbedding f).continuous).image
      H.isSurfaceEmbedding.continuous).isClosed
  have hbox : IsClosed (loopBox c ι f '' unitSquare) :=
    (isCompact_unitSquare.image (H.isSurfaceEmbedding.continuous.comp
      ((c.isSurfaceEmbedding f).continuous.comp (continuous_proj.comp
        (AffineMap.continuous_of_finiteDimensional _))))).isClosed
  refine agreeOutside_of_local _ L'.1 fun z hz => ?_
  by_cases hz' : z ∈ ι '' (c.map f '' {x | x.2 = 1 / 8})
  · obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz'
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, w = proj ⟨1 / 2 - t, 1 / 8⟩ := by
      obtain ⟨w, rfl⟩ := surjective_proj w
      have e : proj w = proj ⟨1 / 2 - Int.fract (1 / 2 - w.re), 1 / 8⟩ :=
        proj_eq_iff.2 ⟨⟨-⌊1 / 2 - w.re⌋, by
          rw [← Int.self_sub_floor]
          push_cast
          ring⟩, hw⟩
      refine ⟨_, ⟨(Int.fract_nonneg _).lt_of_ne' fun h0 => hz ⟨⟨1 / 2, 10 / 11⟩, ?_, ?_⟩,
        Int.fract_lt_one _⟩, e⟩
      · constructor <;> constructor <;> norm_num
      · rw [e, h0]
        refine congrArg (fun z => ι (c.map f z)) ((patch_apply _ _ _ _ _).trans ?_)
        norm_num
    set N := loopTube (Y f) B true x
    have hN : AgreeNear (N.edge (2 : Fin 3) t) N.toGraphData (strands [(N.edge (2 : Fin 3), B)]) :=
      agreeNear_strand N.toColouredGraph (2 : Fin 3) ht
    have e0 : ∀ t : ℝ, heightMap squeezeDown (N.edge (2 : Fin 3) t) = proj ⟨1 / 2 - t, 1 / 8⟩ :=
      fun t => Prod.ext rfl (show squeezeDown (1 / 2) = 1 / 8 by rw [squeezeDown_apply]; norm_num)
    have h3 := c.insertion_near_collar Γ (update (fun a => identityGraph (legValue (Y a))) f N)
      (a := f) (y := heightMap squeezeDown (N.edge (2 : Fin 3) t))
        (by rw [e0]; exact (by norm_num : (1 / 8 : ℝ) < 1 / 2))
    rw [update_self] at h3
    have h4 := (h3.trans ((hN.image (heightMap squeezeDown).isOpenMap
      (heightMap squeezeDown).injective).image (c.isSurfaceEmbedding f).isOpenMap
        (c.isSurfaceEmbedding f).injective)).image H.isSurfaceEmbedding.isOpenMap
          H.isSurfaceEmbedding.injective
    rw [mapData_strands, mapData_strands, mapData_strands, e0] at h4
    have h5 := AgreeNear.of_agreeOutside (isClosed_support (H.caps Y)) (H.meetAtLegs (fun _ => rfl)
      (collarInsertion Γ (update (fun a => identityGraph (legValue (Y a))) f
        N))).join_agreeOutside_left (x := ι (c.map f (proj ⟨1 / 2 - t, 1 / 8⟩))) fun h => by
      obtain ⟨a, e⟩ | ⟨a, z, hz, e⟩ := H.exists_of_mem_caps h
      · exact H.apply_ne _ a e
      · obtain ⟨-, e⟩ := c.eq_of_map_eq (H.isSurfaceEmbedding.injective e)
        have : (1 / 8 : ℝ) = z := congrArg Prod.snd e
        linarith
    obtain ⟨p, q, e, l, e', -, -, -, -, hq, hedge, hends, -⟩ := hL.exists_loop
    have hl : L.1.colour l = B := by
      rw [GraphData.ends, hq] at hends
      simp at hends
      exact hends.2.1
    obtain ⟨l', hl', hc'⟩ : ∃ l' : Fin L'.1.numEdges, L'.1.edge l' =
        fill ι (c.extend fun a => heightMap (g a)) ∘ L.1.edge l ∧ L'.1.colour l' = B := by
      rw [hL']
      exact ⟨l, rfl, hl⟩
    have e2 : ∀ t ∈ Icc (0 : ℝ) 1, L'.1.edge l' t = ι (c.map f (proj ⟨1 / 2 - t, 1 / 8⟩)) :=
      fun t ht => by
        rw [hl', Function.comp_apply, (hedge t ht).2, H.fill_shrunkDisc f g (by omega), h1]
        congr 4
        ring
    have h6 := agreeNear_strand L'.1 l' ht
    rw [hc', e2 t (Ioo_subset_Icc_self ht)] at h6
    refine (h5.trans h4).trans (AgreeNear.trans (.of_agreeOutside isClosed_empty
      (strand_agree_of_eqOn (fun t ht => ?_) B _) (notMem_empty _)) h6.symm)
    rw [e2 t ht, ← e0]
    rfl
  · refine ((AgreeNear.of_agreeOutside hc (H.loop_agree_straight Γ f B x) hz').trans
      (AgreeNear.of_agreeOutside hbox (H.agreeOutside_shift Γ f hg hf hs h2) hz)).trans
        (AgreeNear.of_agreeOutside hc (agreeOutside_mono ?_ (hL' ▸ agreeOutside_image hr)) hz')
    rintro _ ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    have e : rim u = rim (Int.fract u) := by
      rcases hu.2.lt_or_eq with h | rfl
      · rw [Int.fract_eq_self.2 ⟨hu.1, h⟩]
      · rw [Int.fract_one, RimLoop.rim_zero, RimLoop.rim_one]
    rw [e, H.fill_shrunkDisc f g (by omega), h1]
    exact ⟨_, ⟨_, rfl, rfl⟩, rfl⟩

end IsFilling

end RefinedNotions.StringNet
