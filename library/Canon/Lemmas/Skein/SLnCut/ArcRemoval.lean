/-
Removing an arc at a wall from a web that shows it in a half-box.
-/
import Canon.Lemmas.Skein.SLnCut.PositiveArc
import Canon.Lemmas.Skein.SLnCut.Lifts
import Canon.Lemmas.Skein.Wall.StandardStrands

/-!
# Removing an arc at a wall from a web

If a web shows in a half-box at a wall nothing but an arc turning back whose ends are in positive
order, then the arc is one of its edges.  The web without this edge is a web, and the two classes
differ by the factor of the arc.

## Main results

* `Skein.FramedWeb.exists_edge_of_arc`: a separated arc with an end on the boundary is an edge.
* `Skein.IsWebParam.comp_edges`: a web without edges which meet no vertex.
* `Skein.StatedSLnSkein.exists_eq_smul_of_hasPicture_turn`: the removal of the arc.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- Some of the edges of a web form a web with the circles, if the others meet no vertex of
them. -/
theorem IsWebParam.comp_edges (hp : IsWebParam n c e) {nE' : ℕ} {g : Fin nE' → Fin nE}
    (hg : Function.Injective g)
    (hclosed : ∀ x y, (endFrame e x).proj = (endFrame e y).proj →
      (endFrame e x).proj.1 ∈ I.interior S → x.1 ∈ range g → y.1 ∈ range g) :
    IsWebParam n c (e ∘ g) := by
  obtain ⟨hc, he, hcc, hce, hee, hfr, hht, hvx⟩ := hp
  refine ⟨hc, fun j => he (g j), hcc, fun i j => hce i (g j), fun j j' t ht t' ht' h => ?_,
    fun x hx => hfr (g x.1, x.2) hx, fun x y hx hy hcomp hh => ?_, fun x hx => ?_⟩
  · exact (hee (g j) (g j') t ht t' ht' h).imp_left (And.imp_left fun h => hg h)
  · have h := hht (g x.1, x.2) (g y.1, y.2) hx hy hcomp hh
    exact Prod.ext (hg (congrArg Prod.fst h)) (congrArg Prod.snd h :)
  · obtain ⟨hn, hall⟩ := hvx (g x.1, x.2) hx
    have hset : {y | (endFrame e y).proj = (endFrame e (g x.1, x.2)).proj} =
        (fun y : Fin nE' × Bool => (g y.1, y.2)) ''
          {y | (endFrame (e ∘ g) y).proj = (endFrame (e ∘ g) x).proj} := by
      ext y
      refine ⟨fun hy => ?_, ?_⟩
      · obtain ⟨j, hj⟩ := hclosed (g x.1, x.2) y hy.symm hx (mem_range_self _)
        refine ⟨(j, y.2), ?_, Prod.ext hj rfl⟩
        show (e (g j) (endTime y.2)).proj = _
        rw [hj]
        exact hy
      · rintro ⟨y, hy, rfl⟩
        exact hy
    refine ⟨?_, fun y hy => ?_⟩
    · rw [← hn, hset, ncard_image_of_injective _ fun p q h => ?_]
      exact Prod.ext (hg (congrArg Prod.fst h)) (congrArg Prod.snd h :)
    · obtain ⟨h1, h2, h3⟩ := hall (g y.1, y.2) hy
      refine ⟨h1, h2, ?_⟩
      rcases h3 with h | h
      · exact .inl (Prod.ext (hg (congrArg Prod.fst h :)) (congrArg Prod.snd h :))
      · exact .inr h

namespace FramedWeb

variable {W : FramedWeb I S n}

/-- A set of points of a web, the closure of a connected set of interior points off the vertices
near which it is all of the web, is one edge if it reaches the boundary. -/
theorem exists_edge_of_arc [T2Space S] (hp : IsWebParam n c e) (hW : W.frames = webFrames c e)
    {C C' : Set (S × ℝ)} (hC : _root_.IsClosed C) (hC' : IsPreconnected C') (hne : C'.Nonempty)
    (hsub : C' ⊆ C) (hclos : C ⊆ closure C') (hWC : C ⊆ W.carrier)
    (hint : ∀ p ∈ C', p.1 ∈ I.interior S) (hvert : ∀ p ∈ C, p ∉ webVertices e)
    (hnhds : ∀ p ∈ C', ∃ N ∈ 𝓝 p, N ∩ W.carrier ⊆ C)
    (hbd : ∀ p ∈ C, p ∉ C' → p.1 ∈ I.boundary S) {p₀ : S × ℝ} (hp₀ : p₀ ∈ C)
    (hp₀b : p₀.1 ∈ I.boundary S) :
    ∃ j₀, (∀ t ∈ Icc (0 : ℝ) 1, (e j₀ t).proj ∈ C) ∧
      (∀ j, j ≠ j₀ → ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj ∉ C) ∧
      ∀ i t, (c i t).proj ∉ C := by
  classical
  have hdis := Set.disjoint_left.1 (I.disjoint_interior_boundary (M := S))
  -- the images of the curves
  let K : Fin nC ⊕ Fin nE → Set (S × ℝ) := Sum.elim
    (fun i => (fun t => (c i t).proj) '' univ) fun j => (fun t => (e j t).proj) '' Icc 0 1
  have hK : ∀ a, _root_.IsClosed (K a) := by
    rintro (i | j)
    · obtain ⟨⟨hs, -⟩, hper, -⟩ := hp.1 i
      have hper' : Function.Periodic (fun t => (c i t).proj) (1 : ℝ) := fun t =>
        congrArg Bundle.TotalSpace.proj (hper t)
      show _root_.IsClosed ((fun t => (c i t).proj) '' univ)
      rw [image_univ, ← hper'.image_Icc one_pos 0]
      exact (isCompact_Icc.image_of_continuousOn (hs.continuousOn.mono (subset_univ _))).isClosed
    · exact (isCompact_Icc.image_of_continuousOn (hp.2.1 j).1.1.continuousOn).isClosed
  have hcov : C ⊆ ⋃ a, K a := fun p hpC => by
    rcases (mem_carrier_iff_of_frames_eq hW).1 (hWC hpC) with ⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩
    · exact mem_iUnion.2 ⟨.inl i, t, mem_univ t, rfl⟩
    · exact mem_iUnion.2 ⟨.inr j, t, ht, rfl⟩
  have hdisj : ∀ a a', ∀ p ∈ C', p ∈ K a → p ∈ K a' → a = a' := by
    rintro (i | j) (i' | j') p hp' ⟨t, ht, rfl⟩ ⟨t', ht', he⟩
    · rw [(hp.2.2.1 i' i t' t he).1]
    · exact absurd he.symm (hp.2.2.2.1 i j' t t' ht')
    · exact absurd he (hp.2.2.2.1 i' j t' t ht)
    · rcases hp.2.2.2.2.1 j j' t ht t' ht' he.symm with ⟨rfl, -⟩ | ⟨h01, -, hi⟩
      · rfl
      · refine absurd ⟨hi, ?_⟩ (hvert _ (hsub hp'))
        rcases h01 with rfl | rfl
        · exact ⟨(j, false), rfl⟩
        · exact ⟨(j, true), rfl⟩
  -- one of them contains the connected part
  obtain ⟨p₁, hp₁⟩ := hne
  obtain ⟨a₀, ha₀⟩ := mem_iUnion.1 (hcov (hsub hp₁))
  have hsub₀ : C' ⊆ K a₀ := by
    by_contra hne'
    obtain ⟨q, hq, hqK⟩ := not_subset.1 hne'
    have hL : _root_.IsClosed (⋃ a ∈ {a | a ≠ a₀}, K a) :=
      (Set.toFinite _).isClosed_biUnion fun a _ => hK a
    obtain ⟨r, hr, hr1, hr2⟩ := isPreconnected_closed_iff.1 hC' (K a₀) _ (hK a₀) hL
      (fun r hr => by
        obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov (hsub hr))
        by_cases h : a = a₀
        · exact .inl (h ▸ ha)
        · exact .inr (mem_biUnion (show a ∈ {a | a ≠ a₀} from h) ha))
      ⟨p₁, hp₁, ha₀⟩ ⟨q, hq, by
        obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov (hsub hq))
        exact mem_biUnion (show a ∈ {a | a ≠ a₀} from fun h => hqK (h ▸ ha)) ha⟩
    obtain ⟨a, ha, hra⟩ := mem_iUnion₂.1 hr2
    exact ha (hdisj a a₀ r hr hra hr1)
  have hC₀ : C ⊆ K a₀ := hclos.trans (closure_minimal hsub₀ (hK a₀))
  -- it is an edge
  obtain ⟨j₀, rfl⟩ : ∃ j₀, a₀ = .inr j₀ := by
    rcases a₀ with i | j
    · obtain ⟨t, -, he⟩ := hC₀ hp₀
      have h := (hp.1 i).2.2 t
      rw [show (c i t).proj = p₀ from he] at h
      exact absurd hp₀b (hdis h)
    · exact ⟨j, rfl⟩
  have hopen : ∀ t ∈ Ioo (0 : ℝ) 1, (e j₀ t).proj ∈ C → (e j₀ t).proj ∈ C' := fun t ht h =>
    by_contra fun h' => hdis ((hp.2.1 j₀).2 t ht) (hbd _ h h')
  have hfull : ∀ t ∈ Ioo (0 : ℝ) 1, (e j₀ t).proj ∈ C := by
    by_contra hno
    push Not at hno
    obtain ⟨t₂, ht₂, hout⟩ := hno
    obtain ⟨t₁, ht₁, he⟩ := ha₀
    have ht₁' : t₁ ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne ht₁.1 fun h => ?_, lt_of_le_of_ne ht₁.2 fun h => ?_⟩
      · refine hvert p₁ (hsub hp₁) ⟨hint p₁ hp₁, (j₀, false), ?_⟩
        subst h
        exact he
      · refine hvert p₁ (hsub hp₁) ⟨hint p₁ hp₁, (j₀, true), ?_⟩
        subst h
        exact he
    have hcont : ContinuousOn (fun t => (e j₀ t).proj) (Ioo 0 1) :=
      (hp.2.1 j₀).1.1.continuousOn.mono Ioo_subset_Icc_self
    have hU : IsOpen {t | t ∈ Ioo (0 : ℝ) 1 ∧ (e j₀ t).proj ∈ C} := by
      refine isOpen_iff_mem_nhds.2 fun t ⟨ht, htC⟩ => ?_
      obtain ⟨N, hN, hNC⟩ := hnhds _ (hopen t ht htC)
      filter_upwards [isOpen_Ioo.mem_nhds ht,
        (hcont.continuousAt (isOpen_Ioo.mem_nhds ht)).preimage_mem_nhds hN] with r hr hrN
      exact ⟨hr, hNC ⟨hrN, (mem_carrier_iff_of_frames_eq hW).2
        (.inr ⟨j₀, r, Ioo_subset_Icc_self hr, rfl⟩)⟩⟩
    obtain ⟨r, -, ⟨-, hr⟩, hr'⟩ := isPreconnected_Ioo _ _ hU
      (hcont.isOpen_inter_preimage isOpen_Ioo hC.isOpen_compl)
      (fun r hr => by
        by_cases h : (e j₀ r).proj ∈ C
        · exact .inl ⟨hr, h⟩
        · exact .inr ⟨hr, h⟩)
      ⟨t₁, ht₁', ht₁', by rw [show (e j₀ t₁).proj = p₁ from he]; exact hsub hp₁⟩
      ⟨t₂, ht₂, ht₂, hout⟩
    exact hr'.2 hr
  have hall : ∀ t ∈ Icc (0 : ℝ) 1, (e j₀ t).proj ∈ C := fun t ht => by
    have hcl : t ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
    have h := ((hp.2.1 j₀).1.1.continuousOn t ht).mono Ioo_subset_Icc_self
      |>.mem_closure_image hcl
    exact closure_minimal (image_subset_iff.2 hfull) hC h
  refine ⟨j₀, hall, fun j hj t ht h => ?_, fun i t h => ?_⟩
  · obtain ⟨t', ht', he⟩ := hC₀ h
    rcases hp.2.2.2.2.1 j j₀ t ht t' ht' he.symm with ⟨rfl, -⟩ | ⟨h01, -, hi⟩
    · exact hj rfl
    · refine hvert _ h ⟨hi, ?_⟩
      rcases h01 with rfl | rfl
      · exact ⟨(j, false), rfl⟩
      · exact ⟨(j, true), rfl⟩
  · obtain ⟨t', ht', he⟩ := hC₀ h
    exact hp.2.2.2.1 i j₀ t t' ht' he.symm

end FramedWeb

namespace StatedSLnSkein

open WallTangle WebPicture

variable [FiniteDimensional ℝ E] {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {v : Rˣ}

/-- The arc turning back with its ends in positive order, the higher one first if `d`. -/
abbrev positiveTurn (d : Bool) (sA sB : Fin n) : Data n 0 1 :=
  turnTangle Fin.elim0 Fin.elim0 Fin.elim0 (bif d then -1 / 2 else 1 / 2)
    (bif d then 1 / 2 else -1 / 2) (bif d then 1 / 2 else -1 / 2)
    (bif d then -1 / 2 else 1 / 2) Fin.elim0 (bif d then sA else sB) (bif d then sB else sA)

/-- The arc turning back is a tangle. -/
theorem isTangle_positiveTurn (d : Bool) (sA sB : Fin n) :
    IsTangle Fin.elim0 Fin.elim0 (positiveTurn d sA sB) :=
  isTangle_turn (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (by cases d <;> norm_num) (by cases d <;> norm_num) (by cases d <;> norm_num)
    (by cases d <;> norm_num) (by cases d <;> norm_num) (fun i => i.elim0) (by
      intro i j hij
      induction i using Fin.addCases with
      | left i => exact i.elim0
      | right i => induction j using Fin.addCases with
        | left j => exact j.elim0
        | right j =>
          rw [Fin.append_right, Fin.append_right] at hij
          fin_cases i <;> fin_cases j <;> first | rfl | (cases d <;> norm_num at hij))

/-- A point of the box gives a point of the half ball. -/
theorem modelPoint_mem_standardHalfBall {x : ModelVec} (hx : x ∈ box) :
    modelPoint x ∈ standardHalfBall := by
  obtain ⟨h0, hl, hh⟩ := hx
  refine ⟨fun l => ?_, abs_le.1 hh⟩
  rw [show (modelPoint x).1.1 = x.1 from congrArg Prod.fst (coe_modelPoint h0)]
  exact hl l

/-- **Removing a positively ordered arc.**  A web which shows in a half-box at a wall the arc
turning back whose higher end has the state `sA` and the lower one `sB`, the arc being directed
from the higher end if `d`, is the web without the arc, times the inverse of the wall constant of
`sA` if the states are conjugate and times zero otherwise. -/
theorem exists_eq_smul_of_hasPicture_turn [T2Space S] {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f) {W : FramedWeb I S n} {d : Bool}
    {sA sB : Fin n}
    (hpic : W.HasPicture (Prod.map ψ f) standardHalfBall (frames (positiveTurn d sA sB)) ∅
      (states Fin.elim0 (positiveTurn d sA sB)))
    (hcons : ∀ p ∈ W.carrier \ Prod.map ψ f '' standardHalfBall, p.1 ∈ I.boundary S →
      connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) (ψ 0) →
      p.2 ∉ f '' Icc (-3) 3) :
    ∃ X : FramedWeb I S n,
      X.frames = W.frames \ pairsOver (Prod.map ψ f '' standardHalfBall) ∧
      X.vertices = W.vertices ∧
      (∀ k, X.states k = W.states k \ Prod.map ψ f '' standardHalfBall) ∧
      mk o R v W =
        (if sB = Fin.rev sA then (((SLnSkein.wallConst v sA)⁻¹ : Rˣ) : R) else 0) •
          mk o R v X := by
  classical
  set T := positiveTurn d sA sB with hTdef
  set Φ := Prod.map ψ f
  set B := Φ '' standardHalfBall
  have hT : IsTangle Fin.elim0 Fin.elim0 T := isTangle_positiveTurn d sA sB
  let g : ℝ → S × ℝ := fun τ => Φ (modelPoint (T.pos (.inr 0) τ))
  have hΦ : Continuous Φ := (contMDiff_wallChart hψ hf).continuous
  have hg : ContinuousOn g (Icc 0 1) :=
    hΦ.comp_continuousOn (contMDiffOn_modelPoint_comp (hT.smooth _) fun t ht =>
      hT.zero_le _ ht).continuousOn
  set C := g '' Icc 0 1 with hCdef
  have hCB : C ⊆ B := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact mem_image_of_mem _ (modelPoint_mem_standardHalfBall (hT.mem_box_inr 0 τ hτ))
  have hframes : ∀ x ∈ tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) Φ '' frames T, x.1 ∈ C := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨q | q, τ, hτ, a, b, c, -, -, rfl⟩ := mem_iUnion.1 hy
    · exact q.elim0
    · refine ⟨τ, hτ, ?_⟩
      rw [Subsingleton.elim q 0]
      rfl
  have hover : frames T ∩ pairsOver standardHalfBall = frames T := by
    refine inter_eq_left.2 fun y hy => ?_
    obtain ⟨q | q, τ, hτ, a, b, c, -, -, rfl⟩ := mem_iUnion.1 hy
    · exact q.elim0
    · exact modelPoint_mem_standardHalfBall (hT.mem_box_inr q τ hτ)
  have hin : W.frames ∩ pairsOver B = tangentPairMap Φ '' frames T := by
    rw [hpic.1, hover]
  have hcar : W.carrier ∩ B ⊆ C := by
    rintro _ ⟨⟨x, hx, rfl⟩, hxB⟩
    refine hframes x ?_
    rw [← hin]
    exact ⟨hx, hxB⟩
  have hWC : C ⊆ W.carrier := by
    rintro _ ⟨τ, hτ, rfl⟩
    have hy : (⟨(T.curve (.inr 0) τ).proj, (1 : ℝ) • curveVelocity (T.curve (.inr 0)) (Icc 0 1) τ,
        (1 : ℝ) • (T.curve (.inr 0) τ).2 +
          (0 : ℝ) • curveVelocity (T.curve (.inr 0)) (Icc 0 1) τ⟩ : TangentPair _ _) ∈
        frames T :=
      mem_iUnion.2 ⟨.inr 0, τ, hτ, 1, 1, 0, one_pos, one_pos, rfl⟩
    have h := mem_image_of_mem (tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) Φ) hy
    rw [← hin] at h
    exact ⟨_, h.1, rfl⟩
  obtain ⟨nC, nE, c, e, s, hp, hWf, hWv, hWs⟩ := W.exists_param
  have hpos : ∀ τ ∈ Ioo (0 : ℝ) 1, (g τ).1 ∈ I.interior S := fun τ hτ => by
    refine (I.isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => ?_
    exact (hT.interior _ τ hτ).ne'
      ((wallChart_mem_boundary_iff hψ (hT.zero_le _ (Ioo_subset_Icc_self hτ))).1 hb)
  have hendg : ∀ τ, τ = 0 ∨ τ = 1 → (g τ).1 ∈ I.boundary S := by
    intro τ hτ
    refine (wallChart_mem_boundary_iff hψ (hT.zero_le _ ?_)).2 ?_
    · rcases hτ with rfl | rfl <;> simp
    · show turnX (3 * τ - 3 / 2) = 0
      rcases hτ with rfl | rfl <;> norm_num [turnX, turnProfile_of_le, turnProfile_of_ge]
  obtain ⟨j₀, hj₀, hother, hcirc⟩ := FramedWeb.exists_edge_of_arc hp hWf (C' := g '' Ioo 0 1)
    (isCompact_Icc.image_of_continuousOn hg).isClosed
    (isPreconnected_Ioo.image _ (hg.mono Ioo_subset_Icc_self))
    ((nonempty_Ioo.2 one_pos).image _) (image_mono Ioo_subset_Icc_self)
    (by
      rintro _ ⟨τ, hτ, rfl⟩
      refine ((hg τ hτ).mono Ioo_subset_Icc_self).mem_closure_image ?_
      rwa [closure_Ioo zero_ne_one])
    hWC (by rintro _ ⟨τ, hτ, rfl⟩; exact hpos τ hτ)
    (fun p hpC hpv => by
      have h : p ∈ W.vertices ∩ B := ⟨hWv ▸ hpv, hCB hpC⟩
      rw [hpic.2.1, empty_inter, image_empty] at h
      exact h)
    (by
      rintro _ ⟨τ, hτ, rfl⟩
      refine ⟨B, ?_, fun p hp => hcar ⟨hp.2, hp.1⟩⟩
      obtain ⟨h0, hl, hh⟩ := hT.mem_box_inr 0 τ (Ioo_subset_Icc_self hτ)
      have hval : (modelPoint (T.pos (.inr 0) τ)).1.1 = (T.pos (.inr 0) τ).1 :=
        congrArg Prod.fst (coe_modelPoint h0)
      rw [← KRel.map_prodMap_nhds_eq hψ hf (q := modelPoint (T.pos (.inr 0) τ))
        (by rw [hval]; exact hT.interior _ τ hτ)]
      refine Filter.image_mem_map (prod_mem_nhds ?_ ?_)
      · refine Filter.mem_of_superset (((isOpen_iInter_of_finite fun k : Fin 2 => isOpen_lt
          (continuous_abs.comp ((EuclideanSpace.proj k).continuous.comp continuous_subtype_val))
          (continuous_const (y := (3 : ℝ)))).mem_nhds (mem_iInter.2 fun k => ?_)))
          fun y hy k => (mem_iInter.1 hy k).le
        show |(modelPoint (T.pos (.inr 0) τ)).1.1 k| < 3
        rw [hval]
        exact abs_pos_lt d sA sB (Ioo_subset_Icc_self hτ) k
      · exact Icc_mem_nhds (abs_lt.1 (abs_height_lt d sA sB (Ioo_subset_Icc_self hτ))).1
          (abs_lt.1 (abs_height_lt d sA sB (Ioo_subset_Icc_self hτ))).2)
    (by
      rintro _ ⟨τ, hτ, rfl⟩ hno
      refine hendg τ ?_
      by_contra h
      push Not at h
      exact hno ⟨τ, ⟨lt_of_le_of_ne hτ.1 (Ne.symm h.1), lt_of_le_of_ne hτ.2 h.2⟩, rfl⟩)
    (mem_image_of_mem g (left_mem_Icc.2 zero_le_one)) (hendg 0 (.inl rfl))
  obtain ⟨m, rfl⟩ : ∃ m, nE = m + 1 := ⟨nE - 1, by have := j₀.isLt; omega⟩
  have hbd₀ : ∀ b, (endFrame e (j₀, b)).proj.1 ∈ I.boundary S := fun b => by
    refine (I.isInteriorPoint_or_isBoundaryPoint _).resolve_left fun hi => ?_
    have hv : (endFrame e (j₀, b)).proj ∈ W.vertices ∩ B :=
      ⟨hWv ▸ ⟨hi, _, rfl⟩, hCB (hj₀ _ (endTime_mem b))⟩
    rw [hpic.2.1, empty_inter, image_empty] at hv
    exact hv
  have hp' : IsWebParam n c (e ∘ j₀.succAbove) :=
    hp.comp_edges Fin.succAbove_right_injective fun x y hxy hi hx => by
      refine Fin.exists_succAbove_eq fun hy => ?_
      refine Set.disjoint_left.1 (I.disjoint_interior_boundary (M := S)) (hxy ▸ hi) ?_
      rw [show y = (j₀, y.2) from Prod.ext hy rfl]
      exact hbd₀ _
  have hoff : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e (j₀.succAbove j) t).proj ∉ B := fun j t ht h =>
    hother _ (Fin.succAbove_ne j₀ j) t ht (hcar ⟨(FramedWeb.mem_carrier_iff_of_frames_eq hWf).2
      (.inr ⟨_, t, ht, rfl⟩), h⟩)
  have hoffc : ∀ i t, (c i t).proj ∉ B := fun i t h =>
    hcirc i t (hcar ⟨(FramedWeb.mem_carrier_iff_of_frames_eq hWf).2 (.inl ⟨i, t, rfl⟩), h⟩)
  have hbase : IsBase o ψ f n c (e ∘ j₀.succAbove) (Fin.elim0 : Fin 0 → Fin m × Bool)
      Fin.elim0 Fin.elim0 :=
    { param := hp'
      halfDisc := hψ
      height := hf
      loc_injective := fun i => i.elim0
      pos := fun i => i.elim0
      lt_half := fun i => i.elim0
      germ := fun i => i.elim0
      edge_mem_box := fun j t ht x hx he =>
        absurd ⟨_, modelPoint_mem_standardHalfBall hx, he.symm⟩ (hoff j t ht)
      window_mem_box := fun i => i.elim0
      circle_notMem_box := fun i t x hx he =>
        hoffc i t ⟨_, modelPoint_mem_standardHalfBall hx, he.symm⟩
      height_notMem := fun x _ hb hc => hcons _ ⟨(FramedWeb.mem_carrier_iff_of_frames_eq hWf).2
        (.inr ⟨_, _, endTime_mem x.2, rfl⟩), hoff x.1 _ (endTime_mem x.2)⟩ hb hc }
  set s' : Fin m → Bool → Fin n := fun j => s (j₀.succAbove j)
  have hside : (fun i => ((Fin.elim0 : Fin 0 → Fin m × Bool) i).2) = Fin.elim0 :=
    funext fun i => i.elim0
  have hTu : IsTangle (fun i => ((Fin.elim0 : Fin 0 → Fin m × Bool) i).2) Fin.elim0
      (turnTangle (fun i => ((Fin.elim0 : Fin 0 → Fin m × Bool) i).2) Fin.elim0 Fin.elim0
        (bif d then -1 / 2 else 1 / 2) (bif d then 1 / 2 else -1 / 2)
        (bif d then 1 / 2 else -1 / 2) (bif d then -1 / 2 else 1 / 2) Fin.elim0
        (bif d then sA else sB) (bif d then sB else sA)) := by
    rw [hside]
    exact hT
  have hL : IsTangle (fun i => ((Fin.elim0 : Fin 0 → Fin m × Bool) i).2) Fin.elim0
      (levelTangle (fun i => ((Fin.elim0 : Fin 0 → Fin m × Bool) i).2) Fin.elim0 Fin.elim0
        Fin.elim0 (Fin.elim0 : Fin 0 → Fin n)) :=
    isTangle_level (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      fun i => i.elim0
  have hof : outerFrames c (e ∘ j₀.succAbove) (Fin.elim0 : Fin 0 → Fin m × Bool) Fin.elim0 =
      W.frames \ pairsOver B := by
    ext x
    constructor
    · rintro (hx | hx)
      · obtain ⟨i, t, ht, a, b, d', ha, hb, rfl⟩ := mem_iUnion.1 hx
        exact ⟨hWf ▸ .inl (mem_iUnion.2 ⟨i, t, ht, a, b, d', ha, hb, rfl⟩), hoffc i t⟩
      · obtain ⟨j, hx⟩ := mem_iUnion.1 hx
        obtain ⟨t, ⟨ht, -⟩, a, b, d', ha, hb, rfl⟩ := mem_iUnion₂.1 hx
        exact ⟨hWf ▸ .inr (mem_iUnion.2 ⟨_, t, ht, a, b, d', ha, hb, rfl⟩), hoff j t ht⟩
    · rintro ⟨hx, hxB⟩
      rw [hWf] at hx
      rcases hx with hx | hx
      · exact .inl hx
      · obtain ⟨j, t, ht, a, b, d', ha, hb, rfl⟩ := mem_iUnion.1 hx
        rcases Fin.eq_self_or_eq_succAbove j₀ j with rfl | ⟨j', rfl⟩
        · exact absurd (hCB (hj₀ t ht)) hxB
        · exact .inr (mem_iUnion.2 ⟨j', mem_iUnion₂.2
            ⟨t, ⟨ht, fun i => i.elim0⟩, a, b, d', ha, hb, rfl⟩⟩)
  have hov : outerVertices (e ∘ j₀.succAbove) (Fin.elim0 : Fin 0 → Fin m × Bool) = W.vertices := by
    rw [hWv]
    ext p
    constructor
    · rintro ⟨hi, y, -, rfl⟩
      exact ⟨hi, (j₀.succAbove y.1, y.2), rfl⟩
    · rintro ⟨hi, ⟨j, b⟩, rfl⟩
      rcases Fin.eq_self_or_eq_succAbove j₀ j with rfl | ⟨j', rfl⟩
      · exact absurd (hbd₀ b) (Set.disjoint_left.1 (I.disjoint_interior_boundary (M := S)) hi)
      · exact ⟨hi, (j', b), fun i => i.elim0, rfl⟩
  have hos : ∀ l, outerStates (e ∘ j₀.succAbove) s' (Fin.elim0 : Fin 0 → Fin m × Bool) l =
      W.states l \ B := by
    intro l
    rw [hWs]
    ext p
    constructor
    · rintro ⟨hb, y, -, rfl, hs⟩
      exact ⟨⟨hb, (j₀.succAbove y.1, y.2), rfl, hs⟩, hoff y.1 _ (endTime_mem y.2)⟩
    · rintro ⟨⟨hb, ⟨j, b⟩, rfl, hs⟩, hpB⟩
      rcases Fin.eq_self_or_eq_succAbove j₀ j with rfl | ⟨j', rfl⟩
      · exact absurd (hCB (hj₀ _ (endTime_mem b))) hpB
      · exact ⟨hb, (j', b), fun i => i.elim0, rfl, hs⟩
  have hplug : hbase.plug s' hTu = W := by
    refine FramedWeb.ext ?_ ?_ (funext fun l => ?_) <;> simp only [IsBase.plug]
    · rw [hbase.webFrames_plug hTu, hof, hside]
      exact (congrArg _ hin).symm.trans (sdiff_union_inter _ _)
    · rw [hbase.webVertices_plug hTu, hov, vertices_turn, image_empty, union_empty]
    · have hsub : states Fin.elim0 T l ⊆ standardHalfBall := by
        rintro _ ⟨z, hz, -, rfl, -⟩
        obtain ⟨q | q, b⟩ := z
        · exact q.elim0
        · exact modelPoint_mem_standardHalfBall (hT.mem_box_inr q _ (endTime_mem b))
      have h := hpic.2.2 l
      rw [inter_eq_left.2 hsub] at h
      rw [hbase.webStates_plug hTu, hos, hside]
      exact (congrArg _ h).symm.trans (sdiff_union_inter _ _)
  refine ⟨hbase.plug s' hL, ?_, ?_, fun l => ?_, ?_⟩
  · simp only [IsBase.plug, hbase.webFrames_plug hL, hof]
    rw [show frames (levelTangle (fun i => ((Fin.elim0 : Fin 0 → Fin m × Bool) i).2) Fin.elim0
      Fin.elim0 Fin.elim0 (Fin.elim0 : Fin 0 → Fin n)) = ∅ from
        iUnion_eq_empty.2 fun a => by rcases a with i | i <;> exact i.elim0,
      image_empty, union_empty]
  · simp only [IsBase.plug, hbase.webVertices_plug hL, hov]
    refine union_eq_left.2 ?_
    rintro _ ⟨_, ⟨⟨i | i, b⟩, -⟩, -⟩ <;> exact i.elim0
  · simp only [IsBase.plug, hbase.webStates_plug hL, hos]
    refine union_eq_left.2 ?_
    rintro _ ⟨_, ⟨⟨i | i, b⟩, -⟩, -⟩ <;> exact i.elim0
  · rw [← hplug]
    exact hbase.mk_plug_turn_pos s' hTu hL
where
  /-- The arc stays off the sides of the box. -/
  abs_pos_lt (d : Bool) (sA sB : Fin n) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (k : Fin 2) :
      |((positiveTurn d sA sB).pos (.inr 0) τ).1 k| < 3 := by
    have ht : 3 * τ - 3 / 2 ∈ Icc (-3 / 2 : ℝ) (3 / 2) := by
      constructor <;> linarith [hτ.1, hτ.2]
    fin_cases k
    · show |turnX (3 * τ - 3 / 2)| < 3
      obtain ⟨h1, h2⟩ := turnX_nonneg ht
      rw [abs_of_nonneg h1]
      linarith
    · show |turnY _ _ (3 * τ - 3 / 2)| < 3
      have h := turnY_mem (a := (bif d then -1 / 2 else 1 / 2 : ℝ))
        (b := (bif d then 1 / 2 else -1 / 2 : ℝ)) (3 * τ - 3 / 2)
      cases d <;> norm_num [uIcc_of_le, uIcc_of_ge] at h ⊢ <;>
        exact abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  /-- The heights of the arc stay off the top and the bottom of the box. -/
  abs_height_lt (d : Bool) (sA sB : Fin n) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
      |((positiveTurn d sA sB).pos (.inr 0) τ).2| < 3 := by
    refine lt_of_le_of_lt ?_ (show (1 : ℝ) < 3 by norm_num)
    exact abs_turnH_le (by cases d <;> norm_num) (by cases d <;> norm_num)

end StatedSLnSkein

end Skein
