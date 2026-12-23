/-
A web that shows a closed tangle in a half-box at a wall is that tangle plugged into a web.
-/
import Canon.Lemmas.Skein.SLnCut.ArcRemoval

/-!
# A closed tangle cut out of a web

A web which shows in a half-box at a wall exactly the pieces of a tangle without legs, each
reaching the wall, has these pieces as some of its edges.  The other edges and the circles form a
web without windows in which the tangle is plugged in, so the relations for plugged tangles
apply to it.

## Main results

* `Skein.FramedWeb.edge_dichotomy`: an edge is in the pieces or runs off the half-box.
* `Skein.StatedSLnSkein.exists_plug_eq_of_hasPicture`: the web without the tangle.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

noncomputable section

namespace Skein

open WallTangle WebPicture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n nC nE m : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The points of a set `C` near which a web is in `C` divide its curves: a connected part of a
curve meeting `C` only in such points is in `C` or off it. -/
theorem mapsTo_or_disjoint {Y : Type*} [TopologicalSpace Y] {γ : ℝ → Y} {J : Set ℝ} {C : Set Y}
    (hJ : IsPreconnected J) (hγ : ContinuousOn γ J) (hC : IsClosed C)
    (hnear : ∀ t ∈ J, γ t ∈ C → ∀ᶠ r in 𝓝[J] t, γ r ∈ C) :
    (∀ t ∈ J, γ t ∈ C) ∨ ∀ t ∈ J, γ t ∉ C := by
  by_contra hne
  rw [not_or] at hne
  push Not at hne
  obtain ⟨⟨t₀, ht₀, hno⟩, t₁, ht₁, hyes⟩ := hne
  have : ConnectedSpace J := Subtype.connectedSpace ⟨⟨t₁, ht₁⟩, hJ⟩
  have hcl : IsClopen {t : J | γ t ∈ C} := by
    refine ⟨hC.preimage hγ.domRestrict, isOpen_iff_mem_nhds.2 fun t ht => ?_⟩
    rw [mem_nhds_subtype_iff_nhdsWithin]
    filter_upwards [hnear t t.2 ht, self_mem_nhdsWithin] with r hr hrJ
    exact ⟨⟨r, hrJ⟩, hr, rfl⟩
  rcases isClopen_iff.1 hcl with h | h
  · exact (h ▸ (show (⟨t₁, ht₁⟩ : J) ∈ {t : J | γ t ∈ C} from hyes) :)
  · exact hno (h.symm ▸ mem_univ (⟨t₀, ht₀⟩ : J) :)

namespace FramedWeb

variable {W : FramedWeb I S n} {C B : Set (S × ℝ)}

/-- A web which is `C` in `B`, `B` being a neighbourhood of the points of `C` off the boundary:
an edge is in `C` or its interior runs off `C`. -/
theorem edge_dichotomy (hp : IsWebParam n c e) (hW : W.frames = webFrames c e)
    (hC : _root_.IsClosed C) (hBC : W.carrier ∩ B ⊆ C)
    (hB : ∀ p ∈ C, p.1 ∈ I.interior S → B ∈ 𝓝 p) (j : Fin nE) :
    (∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj ∈ C) ∨ ∀ t ∈ Ioo (0 : ℝ) 1, (e j t).proj ∉ C := by
  have hcont : ContinuousOn (fun t => (e j t).proj) (Icc 0 1) := (hp.2.1 j).1.1.continuousOn
  refine (mapsTo_or_disjoint isPreconnected_Ioo (hcont.mono Ioo_subset_Icc_self) hC
    fun t ht htC => ?_).imp_left fun h t ht => ?_
  · filter_upwards [((hcont.mono Ioo_subset_Icc_self) t ht).preimage_mem_nhdsWithin
      (hB _ htC ((hp.2.1 j).2 t ht)), self_mem_nhdsWithin] with r hr hrI
    exact hBC ⟨(mem_carrier_iff_of_frames_eq hW).2 (.inr ⟨j, r, Ioo_subset_Icc_self hrI, rfl⟩), hr⟩
  · have hcl : t ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
    exact closure_minimal (image_subset_iff.2 h) hC
      (((hcont t ht).mono Ioo_subset_Icc_self).mem_closure_image hcl)

/-- An edge whose interior runs off `C` has no end at a point of `C` off the boundary. -/
theorem endFrame_notMem (hp : IsWebParam n c e) (hW : W.frames = webFrames c e)
    (hBC : W.carrier ∩ B ⊆ C) (hB : ∀ p ∈ C, p.1 ∈ I.interior S → B ∈ 𝓝 p) {j : Fin nE}
    (hout : ∀ t ∈ Ioo (0 : ℝ) 1, (e j t).proj ∉ C) {b : Bool}
    (hi : (endFrame e (j, b)).proj.1 ∈ I.interior S) : (endFrame e (j, b)).proj ∉ C := by
  intro hpC
  have hcont : ContinuousOn (fun t => (e j t).proj) (Icc 0 1) := (hp.2.1 j).1.1.continuousOn
  have hcl : endTime b ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact endTime_mem b
  have : (𝓝[Ioo (0 : ℝ) 1] endTime b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  obtain ⟨r, hr, hrI⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (((hcont _ (endTime_mem b)).mono Ioo_subset_Icc_self).preimage_mem_nhdsWithin (hB _ hpC hi))
    (self_mem_nhdsWithin (s := Ioo (0 : ℝ) 1)))
  exact hout r hrI (hBC ⟨(mem_carrier_iff_of_frames_eq hW).2
    (.inr ⟨j, r, Ioo_subset_Icc_self hrI, rfl⟩), hr⟩)

/-- A circle keeps off a connected set of points of the web whose closure reaches the boundary. -/
theorem circle_notMem_of_reaches [T2Space S] (hp : IsWebParam n c e)
    (hW : W.frames = webFrames c e) {P : Set (S × ℝ)} (hP : IsPreconnected P) (hPW : P ⊆ W.carrier)
    {q : S × ℝ} (hq : q ∈ closure P) (hqb : q.1 ∈ I.boundary S) (i : Fin nC) (t : ℝ) :
    (c i t).proj ∉ P := by
  intro hmem
  have hKi : ∀ i, _root_.IsClosed (range fun t => (c i t).proj) := fun i => by
    have hper : Function.Periodic (fun t => (c i t).proj) (1 : ℝ) := fun t =>
      congrArg Bundle.TotalSpace.proj ((hp.1 i).2.1 t)
    rw [← hper.image_Icc one_pos 0]
    exact (isCompact_Icc.image_of_continuousOn
      ((hp.1 i).1.1.continuousOn.mono (subset_univ _))).isClosed
  have hKj : ∀ j, _root_.IsClosed ((fun t => (e j t).proj) '' Icc 0 1) := fun j =>
    (isCompact_Icc.image_of_continuousOn (hp.2.1 j).1.1.continuousOn).isClosed
  set L : Set (S × ℝ) := (⋃ i' ∈ {i' | i' ≠ i}, range fun t => (c i' t).proj) ∪
    ⋃ j, (fun t => (e j t).proj) '' Icc 0 1
  have hL : _root_.IsClosed L :=
    ((Set.toFinite _).isClosed_biUnion fun i' _ => hKi i').union (isClosed_iUnion_of_finite hKj)
  have hsub : P ⊆ range (fun t => (c i t).proj) := by
    intro p hp'
    by_contra hno
    have hpL : p ∈ L := by
      rcases (mem_carrier_iff_of_frames_eq hW).1 (hPW hp') with ⟨i', s, rfl⟩ | ⟨j, s, hs, rfl⟩
      · exact .inl (mem_biUnion (show i' ∈ {i' | i' ≠ i} from fun h => hno ⟨s, h ▸ rfl⟩) ⟨s, rfl⟩)
      · exact .inr (mem_iUnion.2 ⟨j, s, hs, rfl⟩)
    obtain ⟨r, -, ⟨s, hs⟩, hrL⟩ := isPreconnected_closed_iff.1 hP _ L (hKi i) hL
      (fun r hr => by
        rcases (mem_carrier_iff_of_frames_eq hW).1 (hPW hr) with ⟨i', s, rfl⟩ | ⟨j, s, hs, rfl⟩
        · by_cases h : i' = i
          · exact .inl ⟨s, h ▸ rfl⟩
          · exact .inr (.inl (mem_biUnion (show i' ∈ {i' | i' ≠ i} from h) ⟨s, rfl⟩))
        · exact .inr (.inr (mem_iUnion.2 ⟨j, s, hs, rfl⟩)))
      ⟨_, hmem, t, rfl⟩ ⟨p, hp', hpL⟩
    rcases hrL with hr | hr
    · obtain ⟨i', hi', s', hs'⟩ := mem_iUnion₂.1 hr
      exact hi' (hp.2.2.1 i' i s' s (hs'.trans hs.symm)).1
    · obtain ⟨j, s', hs', he⟩ := mem_iUnion.1 hr
      exact hp.2.2.2.1 i j s s' hs' (hs.trans he.symm)
  obtain ⟨s, hs⟩ := closure_minimal hsub (hKi i) hq
  exact Set.disjoint_left.1 (I.disjoint_interior_boundary (M := S)) ((hp.1 i).2.2 s)
    (by rw [show (c i s).proj = q from hs]; exact hqb)

end FramedWeb

namespace StatedSLnSkein

variable [FiniteDimensional ℝ E] [T2Space S] {o : Manifold.Orientation I S}

/-- **A closed tangle cut out of a web.**  A web which shows in a half-box at a wall a tangle
without legs, whose pieces reach the wall and keep off the other sides, and has no other ends at
heights of the box on this wall, is this tangle plugged into a web without windows, which is the
web outside the half-box. -/
theorem exists_plug_eq_of_hasPicture {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f) {W : FramedWeb I S n}
    {T : Data n 0 m} (hT : IsTangle Fin.elim0 Fin.elim0 T)
    (hlt : ∀ a, ∀ τ ∈ Icc (0 : ℝ) 1, (∀ l, |(T.pos a τ).1 l| < 3) ∧ |(T.pos a τ).2| < 3)
    (hreach : ∀ a, ∃ b, (T.endPos (a, b)).1 0 = 0)
    (hpic : W.HasPicture (Prod.map ψ f) standardHalfBall (frames T) (vertices Fin.elim0 T)
      (states Fin.elim0 T))
    (hcons : ∀ p ∈ W.carrier \ Prod.map ψ f '' standardHalfBall, p.1 ∈ I.boundary S →
      connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) (ψ 0) →
      p.2 ∉ f '' Icc (-3) 3) :
    ∃ (nC nE : ℕ) (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Fin nE → Bool → Fin n),
      ∃ hbase : IsBase o ψ f n c e (Fin.elim0 : Fin 0 → Fin nE × Bool) Fin.elim0 Fin.elim0,
        outerFrames c e (Fin.elim0 : Fin 0 → Fin nE × Bool) Fin.elim0 =
          W.frames \ pairsOver (Prod.map ψ f '' standardHalfBall) ∧
        outerVertices e (Fin.elim0 : Fin 0 → Fin nE × Bool) =
          W.vertices \ Prod.map ψ f '' standardHalfBall ∧
        (∀ l, outerStates e s (Fin.elim0 : Fin 0 → Fin nE × Bool) l =
          W.states l \ Prod.map ψ f '' standardHalfBall) ∧
        ∀ hT' : IsTangle (fun i => ((Fin.elim0 : Fin 0 → Fin nE × Bool) i).2) Fin.elim0 T,
          hbase.plug s hT' = W := by
  classical
  set Φ := Prod.map ψ f
  set B := Φ '' standardHalfBall
  set C : Set (S × ℝ) := ⋃ a, (fun τ => Φ (modelPoint (T.pos a τ))) '' Icc 0 1 with hCdef
  have hΦ : Continuous Φ := (contMDiff_wallChart hψ hf).continuous
  have hg : ∀ a, ContinuousOn (fun τ => Φ (modelPoint (T.pos a τ))) (Icc 0 1) := fun a =>
    hΦ.comp_continuousOn (contMDiffOn_modelPoint_comp (hT.smooth _) fun t ht =>
      hT.zero_le _ ht).continuousOn
  have hC : _root_.IsClosed C := isClosed_iUnion_of_finite fun a =>
    (isCompact_Icc.image_of_continuousOn (hg a)).isClosed
  have hbox : ∀ a, ∀ τ ∈ Icc (0 : ℝ) 1, modelPoint (T.pos a τ) ∈ standardHalfBall := fun a τ hτ =>
    modelPoint_mem_standardHalfBall ⟨hT.zero_le a hτ, fun l => ((hlt a τ hτ).1 l).le,
      (hlt a τ hτ).2.le⟩
  have hCB : C ⊆ B := by
    intro p hp
    obtain ⟨a, τ, hτ, rfl⟩ := mem_iUnion.1 hp
    exact mem_image_of_mem _ (hbox a τ hτ)
  have hover : frames T ∩ pairsOver standardHalfBall = frames T := by
    refine inter_eq_left.2 fun y hy => ?_
    obtain ⟨a, τ, hτ, u, w, z, -, -, rfl⟩ := mem_iUnion.1 hy
    exact hbox a τ hτ
  have hin : W.frames ∩ pairsOver B = tangentPairMap Φ '' frames T := by
    rw [hpic.1, hover]
  have hBC : W.carrier ∩ B ⊆ C := by
    rintro _ ⟨⟨x, hx, rfl⟩, hxB⟩
    obtain ⟨y, hy, rfl⟩ := hin.subset ⟨hx, hxB⟩
    obtain ⟨a, τ, hτ, u, w, z, -, -, rfl⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨a, τ, hτ, rfl⟩
  have hWC : C ⊆ W.carrier := by
    intro p hp
    obtain ⟨a, τ, hτ, rfl⟩ := mem_iUnion.1 hp
    have hy : (⟨(T.curve a τ).proj, (1 : ℝ) • curveVelocity (T.curve a) (Icc 0 1) τ,
        (1 : ℝ) • (T.curve a τ).2 + (0 : ℝ) • curveVelocity (T.curve a) (Icc 0 1) τ⟩ :
          TangentPair _ _) ∈ frames T :=
      mem_iUnion.2 ⟨a, τ, hτ, 1, 1, 0, one_pos, one_pos, rfl⟩
    exact ⟨_, (hin.superset (mem_image_of_mem (tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) Φ) hy)).1,
      rfl⟩
  have hsv : vertices Fin.elim0 T ⊆ standardHalfBall := by
    rintro _ ⟨z, -, -, rfl⟩
    exact hbox z.1 _ (endTime_mem z.2)
  have hss : ∀ l, states Fin.elim0 T l ⊆ standardHalfBall := by
    rintro l _ ⟨z, -, -, rfl, -⟩
    exact hbox z.1 _ (endTime_mem z.2)
  have hnhds : ∀ p ∈ C, p.1 ∈ I.interior S → B ∈ 𝓝 p := by
    intro p hp hpi
    obtain ⟨a, τ, hτ, rfl⟩ := mem_iUnion.1 hp
    have h0 := hT.zero_le a hτ
    have hval : (modelPoint (T.pos a τ)).1.1 = (T.pos a τ).1 :=
      congrArg Prod.fst (coe_modelPoint h0)
    have hpos : 0 < (T.pos a τ).1 0 := h0.lt_of_ne fun h =>
      Set.disjoint_left.1 (I.disjoint_interior_boundary (M := S)) hpi
        ((wallChart_mem_boundary_iff hψ h0).2 h.symm)
    obtain ⟨hl, hh⟩ := hlt a τ hτ
    rw [← KRel.map_prodMap_nhds_eq hψ hf (q := modelPoint (T.pos a τ)) (by rw [hval]; exact hpos)]
    refine Filter.image_mem_map (prod_mem_nhds ?_ (Icc_mem_nhds (abs_lt.1 hh).1 (abs_lt.1 hh).2))
    refine Filter.mem_of_superset (((isOpen_iInter_of_finite fun k : Fin 2 => isOpen_lt
      (continuous_abs.comp ((EuclideanSpace.proj k).continuous.comp continuous_subtype_val))
      (continuous_const (y := (3 : ℝ)))).mem_nhds (mem_iInter.2 fun k => ?_)))
      fun y hy k => (mem_iInter.1 hy k).le
    show |(modelPoint (T.pos a τ)).1.1 k| < 3
    rw [hval]
    exact hl k
  obtain ⟨nC, nE, c, e, s, hp, hWf, hWv, hWs⟩ := W.exists_param
  -- the interior of each piece is made of interior points which are no vertices
  have hpiece : ∀ a, ∀ τ ∈ Ioo (0 : ℝ) 1, (Φ (modelPoint (T.pos a τ))).1 ∈ I.interior S ∧
      Φ (modelPoint (T.pos a τ)) ∉ webVertices e := by
    intro a τ hτ
    have hτ' := Ioo_subset_Icc_self hτ
    refine ⟨(I.isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb =>
      (hT.interior a τ hτ).ne' ((wallChart_mem_boundary_iff hψ (hT.zero_le _ hτ')).1 hb),
      fun hv => ?_⟩
    obtain ⟨q, ⟨⟨z, -, -, rfl⟩, -⟩, hq⟩ :=
      hpic.2.1.subset (⟨hWv ▸ hv, hCB (mem_iUnion.2 ⟨a, τ, hτ', rfl⟩)⟩ :
        Φ (modelPoint (T.pos a τ)) ∈ W.vertices ∩ B)
    have hbx : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, T.pos a t ∈ WallTangle.box := fun a t ht =>
      ⟨hT.zero_le a ht, fun l => ((hlt a t ht).1 l).le, (hlt a t ht).2.le⟩
    have he : T.pos z.1 (endTime z.2) = T.pos a τ :=
      wallChart_injOn hψ hf (hbx _ _ (endTime_mem z.2)) (hbx a τ hτ') hq
    rcases hT.injective z.1 a _ (endTime_mem z.2) τ hτ' he with ⟨-, h⟩ | ⟨-, h | h, -⟩
    · obtain ⟨_, b⟩ := z
      cases b <;> simp [endTime] at h <;> linarith [hτ.1, hτ.2]
    · exact hτ.1.ne' h
    · exact hτ.2.ne h
  have hend : ∀ a, ∀ b, Φ (modelPoint (T.endPos (a, b))) ∈
      closure ((fun τ => Φ (modelPoint (T.pos a τ))) '' Ioo 0 1) := fun a b =>
    ((hg a _ (endTime_mem b)).mono Ioo_subset_Icc_self).mem_closure_image
      (by rw [closure_Ioo zero_ne_one]; exact endTime_mem b)
  -- circles keep off the pieces
  have hcirc : ∀ i t, (c i t).proj ∉ B := by
    intro i t htB
    have htC : (c i t).proj ∈ C :=
      hBC ⟨(FramedWeb.mem_carrier_iff_of_frames_eq hWf).2 (.inl ⟨i, t, rfl⟩), htB⟩
    obtain ⟨a, τ, hτ, he⟩ := mem_iUnion.1 htC
    change Φ (modelPoint (T.pos a τ)) = (c i t).proj at he
    by_cases hτ' : τ ∈ Ioo (0 : ℝ) 1
    · obtain ⟨b, hb⟩ := hreach a
      refine FramedWeb.circle_notMem_of_reaches hp hWf
        (P := (fun τ => Φ (modelPoint (T.pos a τ))) '' Ioo 0 1)
        (isPreconnected_Ioo.image _ ((hg a).mono Ioo_subset_Icc_self))
        (fun q hq => hWC (mem_iUnion.2 ⟨a, image_mono Ioo_subset_Icc_self hq⟩))
        (hend a b)
        ((wallChart_mem_boundary_iff hψ (hT.zero_le _ (endTime_mem b))).2 hb) i t ⟨τ, hτ', he⟩
    · obtain ⟨b, rfl⟩ : ∃ b, τ = endTime b := by
        by_contra h
        simp only [not_exists] at h
        exact hτ' ⟨lt_of_le_of_ne hτ.1 (Ne.symm (h false)), lt_of_le_of_ne hτ.2 (h true)⟩
      have hci := (hp.1 i).2.2 t
      have hpos : 0 < (T.endPos (a, b)).1 0 := (hT.zero_le a (endTime_mem b)).lt_of_ne fun h =>
        Set.disjoint_left.1 (I.disjoint_interior_boundary (M := S)) hci
          (he ▸ (wallChart_mem_boundary_iff hψ (hT.zero_le a (endTime_mem b))).2 h.symm)
      have hvv : (c i t).proj ∈ W.vertices ∩ B := by
        rw [hpic.2.1]
        exact ⟨_, ⟨⟨(a, b), by rcases a with k | k; exacts [k.elim0, trivial], hpos, rfl⟩,
          hbox a _ (endTime_mem b)⟩, he⟩
      obtain ⟨-, x, hx⟩ := (hWv ▸ hvv.1 : (c i t).proj ∈ webVertices e)
      exact hp.2.2.2.1 i x.1 t _ (endTime_mem x.2) hx.symm
  -- the edges off the half-box
  have hdi := FramedWeb.edge_dichotomy hp hWf hC hBC hnhds
  let Out : Fin nE → Prop := fun j => ∀ t ∈ Ioo (0 : ℝ) 1, (e j t).proj ∉ C
  have hoff : ∀ j, Out j → ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj ∉ B := by
    intro j hj t ht htB
    have htC : (e j t).proj ∈ C :=
      hBC ⟨(FramedWeb.mem_carrier_iff_of_frames_eq hWf).2 (.inr ⟨j, t, ht, rfl⟩), htB⟩
    obtain ⟨b, rfl⟩ : ∃ b, t = endTime b := by
      by_contra h
      simp only [not_exists] at h
      exact hj t ⟨lt_of_le_of_ne ht.1 (Ne.symm (h false)), lt_of_le_of_ne ht.2 (h true)⟩ htC
    by_cases hi : (endFrame e (j, b)).proj.1 ∈ I.interior S
    · exact FramedWeb.endFrame_notMem hp hWf hBC hnhds hj hi htC
    obtain ⟨a, τ, hτ, he⟩ := mem_iUnion.1 htC
    change Φ (modelPoint (T.pos a τ)) = (e j (endTime b)).proj at he
    obtain ⟨b', rfl⟩ : ∃ b', τ = endTime b' := by
      by_contra h
      simp only [not_exists] at h
      exact hi (he ▸ (hpiece a τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm (h false)),
        lt_of_le_of_ne hτ.2 (h true)⟩).1 :)
    -- an edge in the half-box ends here too
    set K : Set (S × ℝ) := ⋃ j' ∈ {j' | ¬Out j'}, (fun t => (e j' t).proj) '' Icc 0 1
    have hK : _root_.IsClosed K := (Set.toFinite _).isClosed_biUnion fun j' _ =>
      (isCompact_Icc.image_of_continuousOn (hp.2.1 j').1.1.continuousOn).isClosed
    have hsub : (fun σ => Φ (modelPoint (T.pos a σ))) '' Ioo 0 1 ⊆ K := by
      rintro _ ⟨σ, hσ, rfl⟩
      have hmem : Φ (modelPoint (T.pos a σ)) ∈ C :=
        mem_iUnion.2 ⟨a, σ, Ioo_subset_Icc_self hσ, rfl⟩
      rcases (FramedWeb.mem_carrier_iff_of_frames_eq hWf).1 (hWC hmem) with
        ⟨i, r, hr⟩ | ⟨j', r, hr, hr'⟩
      · exact absurd (hr ▸ hCB hmem) (hcirc i r)
      · refine mem_biUnion (show j' ∈ {j' | ¬Out j'} from fun hout => ?_) ⟨r, hr, hr'⟩
        obtain ⟨hσi, hσv⟩ := hpiece a σ hσ
        have hr01 : r ∈ Ioo (0 : ℝ) 1 := by
          refine ⟨lt_of_le_of_ne hr.1 fun h => hσv ⟨hσi, (j', false), ?_⟩,
            lt_of_le_of_ne hr.2 fun h => hσv ⟨hσi, (j', true), ?_⟩⟩
          · rw [← hr', ← h]
            rfl
          · rw [← hr', h]
            rfl
        exact hout r hr01 (hr' ▸ hmem)
    have hK' := closure_minimal hsub hK (hend a b')
    rw [show Φ (modelPoint (T.endPos (a, b'))) = (e j (endTime b)).proj from he] at hK'
    obtain ⟨j', hj', r, hr, hr'⟩ := mem_iUnion₂.1 hK'
    rcases hp.2.2.2.2.1 j' j r hr _ ht hr' with ⟨rfl, -⟩ | ⟨-, -, h⟩
    · exact hj' hj
    · exact hi ((congrArg Prod.fst hr') ▸ h :)
  have hinC : ∀ j, ¬Out j → ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj ∈ B := fun j hj t ht =>
    hCB ((hdi j).resolve_right hj t ht)
  set g : Fin (Fintype.card {j // Out j}) → Fin nE :=
    fun l => ((Fintype.equivFin {j // Out j}).symm l).1
  have hg' : Function.Injective g :=
    Subtype.val_injective.comp (Fintype.equivFin {j // Out j}).symm.injective
  have hgOut : ∀ l, Out (g l) := fun l => ((Fintype.equivFin {j // Out j}).symm l).2
  have hgr : ∀ j, Out j → j ∈ range g := fun j hj =>
    ⟨Fintype.equivFin {j // Out j} ⟨j, hj⟩, by simp [g]⟩
  have hp' : IsWebParam n c (e ∘ g) := hp.comp_edges hg' fun x y hxy _ hx => by
    obtain ⟨l, hl⟩ := hx
    refine hgr _ (by_contra fun hy => ?_)
    refine hoff x.1 (hl ▸ hgOut l) _ (endTime_mem x.2) ?_
    show (endFrame e x).proj ∈ B
    rw [hxy]
    exact hinC y.1 hy _ (endTime_mem y.2)
  have hbase : IsBase o ψ f n c (e ∘ g)
      (Fin.elim0 : Fin 0 → Fin (Fintype.card {j // Out j}) × Bool) Fin.elim0 Fin.elim0 :=
    { param := hp'
      halfDisc := hψ
      height := hf
      loc_injective := fun i => i.elim0
      pos := fun i => i.elim0
      lt_half := fun i => i.elim0
      germ := fun i => i.elim0
      edge_mem_box := fun l t ht x hx he =>
        absurd ⟨_, modelPoint_mem_standardHalfBall hx, he.symm⟩ (hoff _ (hgOut l) t ht)
      window_mem_box := fun i => i.elim0
      circle_notMem_box := fun i t x hx he =>
        hcirc i t ⟨_, modelPoint_mem_standardHalfBall hx, he.symm⟩
      height_notMem := fun x _ hb hc => hcons _ ⟨(FramedWeb.mem_carrier_iff_of_frames_eq hWf).2
        (.inr ⟨_, _, endTime_mem x.2, rfl⟩), hoff _ (hgOut x.1) _ (endTime_mem x.2)⟩ hb hc }
  have hof : outerFrames c (e ∘ g) (Fin.elim0 : Fin 0 → Fin _ × Bool) Fin.elim0 =
      W.frames \ pairsOver B := by
    ext x
    constructor
    · rintro (hx | hx)
      · obtain ⟨i, t, ht, a, b, d, ha, hb, rfl⟩ := mem_iUnion.1 hx
        exact ⟨hWf ▸ .inl (mem_iUnion.2 ⟨i, t, ht, a, b, d, ha, hb, rfl⟩), hcirc i t⟩
      · obtain ⟨l, hx⟩ := mem_iUnion.1 hx
        obtain ⟨t, ⟨ht, -⟩, a, b, d, ha, hb, rfl⟩ := mem_iUnion₂.1 hx
        exact ⟨hWf ▸ .inr (mem_iUnion.2 ⟨_, t, ht, a, b, d, ha, hb, rfl⟩),
          hoff _ (hgOut l) t ht⟩
    · rintro ⟨hx, hxB⟩
      rw [hWf] at hx
      rcases hx with hx | hx
      · exact .inl hx
      · obtain ⟨j, t, ht, a, b, d, ha, hb, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨l, rfl⟩ := hgr j (by_contra fun hj => hxB (hinC j hj t ht))
        exact .inr (mem_iUnion.2 ⟨l, mem_iUnion₂.2
          ⟨t, ⟨ht, fun i => i.elim0⟩, a, b, d, ha, hb, rfl⟩⟩)
  have hov : outerVertices (e ∘ g) (Fin.elim0 : Fin 0 → Fin _ × Bool) = W.vertices \ B := by
    rw [hWv]
    ext p
    constructor
    · rintro ⟨hi, y, -, rfl⟩
      exact ⟨⟨hi, (g y.1, y.2), rfl⟩, hoff _ (hgOut y.1) _ (endTime_mem y.2)⟩
    · rintro ⟨⟨hi, ⟨j, b⟩, rfl⟩, hpB⟩
      obtain ⟨l, rfl⟩ := hgr j (by_contra fun hj => hpB (hinC j hj _ (endTime_mem b)))
      exact ⟨hi, (l, b), fun i => i.elim0, rfl⟩
  set s' : Fin (Fintype.card {j // Out j}) → Bool → Fin n := fun l => s (g l)
  have hos : ∀ l, outerStates (e ∘ g) s' (Fin.elim0 : Fin 0 → Fin _ × Bool) l =
      W.states l \ B := by
    intro l
    rw [hWs]
    ext p
    constructor
    · rintro ⟨hb, y, -, rfl, hs⟩
      exact ⟨⟨hb, (g y.1, y.2), rfl, hs⟩, hoff _ (hgOut y.1) _ (endTime_mem y.2)⟩
    · rintro ⟨⟨hb, ⟨j, b⟩, rfl, hs⟩, hpB⟩
      obtain ⟨l', rfl⟩ := hgr j (by_contra fun hj => hpB (hinC j hj _ (endTime_mem b)))
      exact ⟨hb, (l', b), fun i => i.elim0, rfl, hs⟩
  refine ⟨nC, _, c, e ∘ g, s', hbase, hof, hov, hos, fun hT' => ?_⟩
  have hside : (fun i => ((Fin.elim0 : Fin 0 → Fin (Fintype.card {j // Out j}) × Bool) i).2) =
      Fin.elim0 := funext fun i => i.elim0
  refine FramedWeb.ext ?_ ?_ (funext fun l => ?_) <;> simp only [IsBase.plug]
  · rw [hbase.webFrames_plug hT', hof]
    exact (congrArg _ hin).symm.trans (sdiff_union_inter _ _)
  · rw [hbase.webVertices_plug hT', hov, hside]
    have h := hpic.2.1
    rw [inter_eq_left.2 hsv] at h
    exact (congrArg _ h).symm.trans (sdiff_union_inter _ _)
  · rw [hbase.webStates_plug hT', hos, hside]
    have h := hpic.2.2 l
    rw [inter_eq_left.2 (hss l)] at h
    exact (congrArg _ h).symm.trans (sdiff_union_inter _ _)

end StatedSLnSkein

end Skein
