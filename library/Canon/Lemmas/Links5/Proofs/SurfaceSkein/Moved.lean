/-
Ribbon diagrams of a surface moved between the two faces.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Figure
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Family
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Motion

/-!
# Ribbon diagrams of a surface moved between the two faces

A diffeomorphism of the thickened surface that moves only points of a compact set between the two
faces carries a ribbon diagram to a ribbon diagram. When it is the last of a smooth family that
begins with the identity, the image is isotopic to the diagram.

## Main definitions and results

* `Links5.SurfaceSkein.IsInnerMove`: diffeomorphisms that move only points between the faces.
* `Links5.SurfaceSkein.IsInnerMove.push`: the image of a diagram.
* `Links5.SurfaceSkein.isIsotopic_push`: the image is isotopic to the diagram.
-/

open CategoryTheory MonoidalCategory Set Bundle Function
open scoped Manifold ContDiff Topology

universe v u w

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject SkeinDiagram CouponColour EmbeddedRibbonGraph IsIsotopicToIdIn)
open Canon.Skein (RibbonPicture RibbonPoint)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V I S}

/-- The diffeomorphism moves only points of the thickened surface at heights between two levels
inside `(0, 1)`. -/
def IsInnerMove (Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ), I.prod 𝓘(ℝ)⟯ (S × ℝ)) : Prop :=
  ∃ η > 0, ∀ x : S × ℝ, x.2 ∉ Ioo η (1 - η) → Φ x = x

omit [IsManifold I ∞ S] in
/-- The members of an isotopy with compact support between the faces move only points between the
faces. -/
theorem exists_isInnerMove {h : S × ℝ → S × ℝ}
    (hh : IsIsotopicToIdIn (I.prod 𝓘(ℝ)) (univ ×ˢ Ioo (0 : ℝ) 1) h) :
    ∃ Φ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ), I.prod 𝓘(ℝ)⟯ (S × ℝ),
      ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (I.prod 𝓘(ℝ)) ∞ (fun p : ℝ × S × ℝ => Φ p.1 p.2) ∧
        (∀ x, Φ 0 x = x) ∧ ⇑(Φ 1) = h ∧ ∀ t, IsInnerMove (Φ t) := by
  obtain ⟨Φ, h₁, -, h₂, h₃, K, hK, hKs, hfix⟩ := hh
  refine ⟨Φ, h₁, h₂, h₃, ?_⟩
  have hη : ∃ η > 0, ∀ x ∈ K, x.2 ∈ Ioo η (1 - η) := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne
        (f := fun x => min x.2 (1 - x.2)) (by fun_prop)
      have h := (hKs hy).2
      have hpos : 0 < min y.2 (1 - y.2) := lt_min h.1 (sub_pos.2 h.2)
      refine ⟨min y.2 (1 - y.2) / 2, half_pos hpos, fun x hx => ?_⟩
      have h' : min y.2 (1 - y.2) ≤ min x.2 (1 - x.2) := hmin hx
      have h₁ := h'.trans (min_le_left _ _)
      have h₂ := h'.trans (min_le_right _ _)
      constructor <;> linarith
  obtain ⟨η, hη, hKη⟩ := hη
  exact fun t => ⟨η, hη, fun x hx => hfix t x fun h => hx (hKη x h)⟩

omit [IsManifold I ∞ S] [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] in
/-- A map that is the identity near the points of a column moves nothing of it. -/
theorem column_map {Coupon} (Z : SkeinObject V I S) {J : Set ℝ}
    {g : S × ℝ → S × ℝ} (hg : ∀ x : S × ℝ, x.2 ∈ J → g =ᶠ[𝓝 x] id) :
    (Z.column Coupon J).map g = Z.column Coupon J := by
  have hb : ∀ b : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ), b.proj.2 ∈ J →
      tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g b = b := fun b hb => by
    refine TotalSpace.ext (hg _ hb).self_of_nhds (heq_of_eq ?_)
    show mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g _ b.2 = b.2
    rw [(hg _ hb).mfderiv_eq, mfderiv_id]
    rfl
  refine Prod.ext ((image_congr fun d hd => ?_).trans (image_id' _)) (image_empty _)
  obtain ⟨i, h, hh, r, -, rfl⟩ := hd
  exact Prod.ext (hb _ hh) (Prod.ext (hb _ hh) rfl)

omit [IsManifold I ∞ S] in
/-- The differentials of a diffeomorphism are injective. -/
theorem injective_mfderiv_diffeo
    (Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ), I.prod 𝓘(ℝ)⟯ (S × ℝ)) (x : S × ℝ) :
    Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) Φ x) :=
  (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective

namespace IsInnerMove

variable {Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ), I.prod 𝓘(ℝ)⟯ (S × ℝ)}

omit [IsManifold I ∞ S] in
/-- Near the faces nothing is moved, and what is between stays between. -/
theorem exists_height (h : IsInnerMove Φ) : ∃ η > 0, ∀ η' ∈ Ioo 0 η,
    (∀ x : S × ℝ, x.2 ∉ Ioo η' (1 - η') → Φ =ᶠ[𝓝 x] id) ∧
      ∀ x : S × ℝ, (Φ x).2 ∈ Ioo η' (1 - η') ↔ x.2 ∈ Ioo η' (1 - η') := by
  obtain ⟨η, hη, hfix⟩ := h
  refine ⟨η, hη, fun η' hη' => ?_⟩
  have key : ∀ x : S × ℝ, x.2 ∉ Ioo η' (1 - η') → Φ x = x := fun x hx => hfix x fun hx' =>
    hx ⟨hη'.2.trans hx'.1, hx'.2.trans (by linarith [hη'.2])⟩
  refine ⟨fun x hx => ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have ho : IsOpen {y : S × ℝ | y.2 ∉ Icc η (1 - η)} :=
      isClosed_Icc.isOpen_compl.preimage continuous_snd
    filter_upwards [ho.mem_nhds (show x.2 ∉ Icc η (1 - η) from fun hx' =>
      hx ⟨hη'.2.trans_le hx'.1, hx'.2.trans_lt (by linarith [hη'.2])⟩)] with y hy
    exact hfix y fun h => hy (Ioo_subset_Icc_self h)
  · by_contra hx'
    rw [key x hx'] at hx
    exact hx' hx
  · by_contra hx'
    exact hx' ((Φ.injective (key _ hx')).symm ▸ hx)

/-- The image of a diagram under a diffeomorphism that moves only points between the faces. -/
def push (h : IsInnerMove Φ) (T : SkeinDiagram X Y) : SkeinDiagram X Y where
  graph := T.graph.map Φ.contMDiff Φ.injective (injective_mfderiv_diffeo Φ)
  free_end i b e he := by
    obtain ⟨η, hη, hfix⟩ := h
    have h' := T.free_end i b e he
    show (Φ (T.graph.edge i ((b : ℕ) : ℝ)).proj).2 = 0 ∨
      (Φ (T.graph.edge i ((b : ℕ) : ℝ)).proj).2 = 1
    rwa [hfix _ fun hx => by rcases h' with e | e <;> rw [e] at hx <;> linarith [hx.1, hx.2]]
  collar := by
    obtain ⟨η₀, h0, h1, hcol⟩ := T.collar
    obtain ⟨η, hη, hin⟩ := h.exists_height
    have hη' : min η₀ (η / 2) ∈ Ioo 0 η :=
      ⟨lt_min h0 (half_pos hη), (min_le_right _ _).trans_lt (half_lt_self hη)⟩
    obtain ⟨hid, hmem⟩ := hin _ hη'
    refine ⟨min η₀ (η / 2), hη'.1, (min_le_left _ _).trans_lt h1, ?_⟩
    rw [EmbeddedRibbonGraph.ofGraph_map, RibbonPicture.restrict_map,
      show Φ ⁻¹' {z | z.2 ∉ Ioo (min η₀ (η / 2)) (1 - min η₀ (η / 2))} =
        {z | z.2 ∉ Ioo (min η₀ (η / 2)) (1 - min η₀ (η / 2))} from Set.ext fun x => (hmem x).not,
      T.restrict_eq_of_le (min_le_left _ _) h1 hcol]
    have hl : min η₀ (η / 2) < 1 / 2 := (min_le_left _ _).trans_lt h1
    have hX := column_map (Coupon := CouponColour V) X (J := Icc 0 (min η₀ (η / 2)))
      fun x hx => hid x fun hx' => hx'.1.not_ge hx.2
    have hY := column_map (Coupon := CouponColour V) Y (J := Icc (1 - min η₀ (η / 2)) 1)
      fun x hx => hid x fun hx' => hx'.2.not_ge hx.1
    refine Prod.ext ((image_union ..).trans ?_) ((image_union ..).trans ?_)
    exacts [congrArg₂ (· ∪ ·) (congrArg Prod.fst hX) (congrArg Prod.fst hY),
      congrArg₂ (· ∪ ·) (congrArg Prod.snd hX) (congrArg Prod.snd hY)]

/-- The picture of the image is the image of the picture. -/
theorem picture_push (h : IsInnerMove Φ) (T : SkeinDiagram X Y) :
    (h.push T).picture = T.picture.map Φ :=
  EmbeddedRibbonGraph.ofGraph_map (T := T.graph) Φ.contMDiff Φ.injective
    (injective_mfderiv_diffeo Φ)

/-- The image of a smooth family of diagrams is one. -/
theorem isDiagramFamily_push (h : IsInnerMove Φ) {T : SkeinDiagram X Y}
    {loop : Fin T.graph.numLoops → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
    {edge : Fin T.graph.numEdges → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
    {coupon : Fin T.graph.numCoupons → ℝ × (ℝ × ℝ) → S × ℝ}
    (hf : SkeinDiagram.IsDiagramFamily T loop edge coupon) :
    SkeinDiagram.IsDiagramFamily (h.push T)
      (fun i p => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) Φ (loop i p))
      (fun i p => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) Φ (edge i p))
      fun c p => Φ (coupon c p) where
  smooth_loop i := (Φ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp (hf.smooth_loop i)
  smooth_edge i :=
    (Φ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn (hf.smooth_edge i)
  smooth_coupon c := Φ.contMDiff.comp (hf.smooth_coupon c)
  exists_diagram s := by
    obtain ⟨U, hU⟩ := hf.exists_diagram s
    exact ⟨h.push U, hU.map Φ.contMDiff Φ.injective (injective_mfderiv_diffeo Φ)⟩

end IsInnerMove

/-- **A diagram is isotopic to its image** under the last member of a smooth family of
diffeomorphisms that begins with the identity and moves only points between the faces. -/
theorem isIsotopic_push {Φ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ), I.prod 𝓘(ℝ)⟯ (S × ℝ)}
    (hΦ : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (I.prod 𝓘(ℝ)) ∞ fun p : ℝ × S × ℝ => Φ p.1 p.2)
    (h0 : ∀ x, Φ 0 x = x) (h : ∀ t, IsInnerMove (Φ t)) (T : SkeinDiagram X Y) :
    T.IsIsotopic ((h 1).push T) := by
  have hF := Canon.contMDiff_tangentMap_family (g := fun t x => Φ t x) hΦ
  have hzero : ∀ b : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ),
      tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (Φ 0) b = b := fun b => by
    rw [show ⇑(Φ 0) = id from funext h0, tangentMap_id]
    rfl
  refine .rel _ _ ⟨fun i p => tangentMap _ _ (Φ p.1) (T.graph.loop i p.2),
    fun i p => tangentMap _ _ (Φ p.1) (T.graph.edge i p.2),
    fun c p => Φ p.1 (T.graph.coupon c p.2), fun i => ?_, fun i => ?_, fun c => ?_,
    fun s => ⟨(h s).push T, Equiv.refl _, Equiv.refl _,
      Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl⟩,
    fun i t => hzero _, fun i t _ => hzero _, fun c p _ => h0 _,
    ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
  · exact hF.comp (contDiff_fst.contMDiff.prodMk
      ((T.graph.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff))
  · exact hF.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((T.graph.smooth_edge i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2))
  · exact hΦ.comp (contDiff_fst.contMDiff.prodMk
      ((T.graph.smooth_coupon c).comp contDiff_snd.contMDiff))

end Links5.SurfaceSkein

end
