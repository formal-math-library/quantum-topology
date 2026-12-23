/-
A surface made of pieces in a gluing of all faces is a surface without boundary.
-/
import Canon.Lemmas.NormalSurface.Gluing.SphereCriterion
import Canon.Lemmas.NormalSurfaces.Surface.LiftedPresentation
import Canon.Lemmas.NormalSurfaces.Surface.PlaneChart

/-!
# Closed surfaces made of pieces

When all faces are glued, the ends of the polygons of a lifted presentation are joined at every
corner and no side is free.  So every point of a surface with coordinates has a chart from the
plane, and the surface is connected when its coordinates are.

## Main results

* `NormalSurfaces.joinedCorners_univ`: the ends at a corner are joined.
* `NormalSurfaces.exists_planeChart_of_hasPieceCoordinates`: the charts.
* `NormalSurfaces.isConnected_of_hasPieceCoordinates`: connectedness.
-/

open Set Metric Topology NormalSurface TetrahedralGluing Surface

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {S : Set g.space} {ι : Type} [Fintype ι]
  {P : PolygonPresentation S ι} {tet : ι → τ} {D : ι → Set (stdSimplex ℝ (Fin 4))}
  {φ : ι → ℂ → stdSimplex ℝ (Fin 4)} {face : P.Side → Fin 4}

/-- **The ends at a corner are joined** when all faces are glued. -/
theorem joinedCorners_univ (hlift : PresentationLift P tet D φ face)
    (hdisj : ∀ i j, i ≠ j → tet i = tet j → Disjoint (D i) (D j)) :
    JoinedCorners P univ := by
  let pos : P.Side × Bool → Σ _ : τ, stdSimplex ℝ (Fin 4) :=
    fun e => ⟨tet e.1.1, φ e.1.1 (endCentre P e)⟩
  let R : P.Side × Bool → P.Side × Bool → Prop :=
    fun c d => d = cornerSwap P c ∨ d = glueEnd P univ c
  have hcb : ∀ e : P.Side × Bool, endCentre P e ∈ closedBall (0 : ℂ) 1 := fun e => by
    simp [norm_endCentre]
  have hswap : ∀ e, pos (cornerSwap P e) = pos e := fun e => by
    simp only [pos, fst_cornerSwap, endCentre_cornerSwap]
  have hglue : ∀ e : P.Side × Bool,
      pos (glueEnd P univ e) = ⟨(g.partner (tet e.1.1, face e.1)).1,
        relabelPoint (g.vertexMap (tet e.1.1, face e.1))⁻¹ (φ e.1.1 (endCentre P e))⟩ := by
    rintro ⟨s, b⟩
    rw [glueEnd_of_mem (mem_univ _)]
    have hrel := hlift.partner_point s (turnParam b 0)
      (turnParam_mem_Icc.2 (left_mem_Icc.2 zero_le_one))
    rw [turnParam_turnParam] at hrel
    refine Sigma.ext (congrArg Prod.fst (hlift.partner_face s)) (heq_of_eq ?_)
    simp only [pos, endCentre]
    rw [Bool.xor_comm b]
    exact hrel
  have hstep : ∀ u v, g.Glued u v → ∀ e, pos e = u →
      ∃ e', Relation.ReflTransGen R e e' ∧ pos e' = v := by
    intro u v huv e heu
    obtain ⟨t, y⟩ := u
    obtain ⟨t', y'⟩ := v
    obtain ⟨a, hy, ht, hyy'⟩ := huv
    obtain ⟨d, hd1, hd2, hd3⟩ : ∃ d : P.Side × Bool,
        Relation.ReflTransGen R e d ∧ d.2 = true ∧ pos d = ⟨t, y⟩ := by
      obtain ⟨s, _ | _⟩ := e
      · refine ⟨_, .single (Or.inl rfl), ?_, (hswap _).trans heu⟩
        simp [cornerSwap]
      · exact ⟨_, .refl, rfl, heu⟩
    obtain ⟨s, b⟩ := d
    obtain rfl : b = true := hd2
    have hz : (φ s.1 (endCentre P (s, true)) : Fin 4 → ℝ) a = 0 := by
      rw [eq_of_heq (Sigma.mk.inj hd3).2]
      exact hy
    rw [show endCentre P (s, true) = rim (P.sides s.1) (s.2 + 1) by simp [endCentre, turnParam],
      hlift.corner] at hz
    obtain ⟨d, hed, hda, hdpos⟩ : ∃ d : P.Side × Bool,
        Relation.ReflTransGen R e d ∧ face d.1 = a ∧ pos d = ⟨t, y⟩ := by
      rcases hz with h | h
      · exact ⟨_, hd1, h.symm, hd3⟩
      · exact ⟨cornerSwap P (s, true), hd1.tail (Or.inl rfl), h.symm, (hswap _).trans hd3⟩
    refine ⟨glueEnd P univ d, hed.tail (Or.inr rfl), (hglue d).trans ?_⟩
    obtain ⟨rfl, hφy⟩ := Sigma.mk.inj hdpos
    rw [eq_of_heq hφy, hda]
    refine Sigma.ext ht (heq_of_eq ?_)
    ext c
    obtain ⟨c, rfl⟩ := (g.vertexMap (tet d.1.1, a)).surjective c
    simpa using (hyy' c).symm
  intro e e' _ _ hee'
  have hpoint : ∀ d : P.Side × Bool, ((endPoint P d 0 : S) : g.space) = Quot.mk g.Glued (pos d) :=
    fun d => by rw [endPoint_zero, hlift.map_eq _ _ (hcb d)]
  have hchain : Relation.ReflTransGen g.Glued (pos e) (pos e') := by
    have h := Quot.eqvGen_exact
      ((hpoint e).symm.trans ((congrArg Subtype.val hee').trans (hpoint e')))
    clear hee'
    revert h
    generalize pos e = u
    generalize pos e' = v
    intro h
    induction h with
    | rel u v h => exact .single h
    | refl u => exact .refl
    | symm u v _ ih =>
      clear * - ih
      induction ih with
      | refl => exact .refl
      | tail _ huv ih => exact ih.head (g.glued_symm huv)
    | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨d, hed, hdpos⟩ : ∃ d, Relation.ReflTransGen R e d ∧ pos d = pos e' := by
    generalize pos e' = v at hchain
    induction hchain with
    | refl => exact ⟨e, .refl, rfl⟩
    | tail _ huv ih =>
      obtain ⟨d, hed, rfl⟩ := ih
      obtain ⟨d', hdd', hd'⟩ := hstep _ _ huv d rfl
      exact ⟨d', hed.trans hdd', hd'⟩
  obtain ⟨ht, hy⟩ := Sigma.mk.inj hdpos
  replace hy := eq_of_heq hy
  have hi : e'.1.1 = d.1.1 := by
    by_contra hne
    exact Set.disjoint_left.1 (hdisj _ _ (Ne.symm hne) ht)
      (hlift.image_eq d.1.1 ▸ mem_image_of_mem _ (hcb d))
      (hy ▸ hlift.image_eq e'.1.1 ▸ mem_image_of_mem _ (hcb e'))
  rw [hi] at hy
  rcases eq_or_eq_cornerSwap hi (hlift.injOn _ (hcb e') (hcb d) hy.symm) with rfl | rfl
  · exact hed
  · exact hed.tail (Or.inl rfl)

omit [Fintype ι]

section Coordinates

variable [Finite τ] {x : τ × Fin 10 → ℕ}

/-- **A surface with coordinates in a gluing of all faces has charts from the plane.** -/
theorem exists_planeChart_of_hasPieceCoordinates (h : g.HasPieceCoordinates S x) (z : S) :
    ∃ e : OpenPartialHomeomorph ℂ S, z ∈ e.target := by
  have := g.t2Space_space
  have := Fintype.ofFinite τ
  choose D hD hd hU using h
  have hdisj : ∀ i j : Σ t : τ, Σ k : Fin 10, Fin (x (t, k)), i ≠ j → i.1 = j.1 →
      Disjoint (D i.1 i.2) (D j.1 j.2) := by
    rintro ⟨t, p⟩ ⟨t', p'⟩ hne e
    obtain rfl : t = t' := e
    exact hd t fun e' => hne (congrArg (Sigma.mk t) e')
  obtain ⟨P, φ, face, hlift, -⟩ := exists_presentationLift (S := S)
    (fun i : Σ t : τ, Σ k : Fin 10, Fin (x (t, k)) => i.1) (fun i => i.2.1)
    (fun i => D i.1 i.2) (fun i => hD i.1 i.2) hdisj (fun t y => by
      rw [hU t, mem_iUnion]
      exact ⟨fun ⟨p, hp⟩ => ⟨⟨t, p⟩, rfl, hp⟩, fun ⟨⟨t', p⟩, e, hp⟩ => by
        obtain rfl : t' = t := e
        exact ⟨p, hp⟩⟩)
  have hcar : carrier P univ = univ := eq_univ_of_forall fun y => by
    obtain ⟨i, w, hw, hy⟩ := P.cover y
    exact ⟨i, mem_univ i, w, hw, hy⟩
  obtain ⟨e, he⟩ := exists_planeChart_univ (joinedCorners_univ hlift hdisj)
    ⟨z, hcar ▸ mem_univ z⟩
  let f : carrier P univ ≃ₜ S := (Homeomorph.setCongr hcar).trans (Homeomorph.Set.univ S)
  exact ⟨e.trans f.toOpenPartialHomeomorph, ⟨mem_univ _, he⟩⟩

/-- **A surface is connected when its coordinates are.** -/
theorem isConnected_of_hasPieceCoordinates (h : g.HasPieceCoordinates S x)
    (hcon : g.IsConnectedCoordinates x) (hoct : ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1) :
    IsConnected S := by
  classical
  have := Fintype.ofFinite τ
  obtain ⟨P, -, -, hadj⟩ := h.exists_cell_presentation hoct
  obtain ⟨⟨⟨t, k⟩, hp⟩, hall⟩ := hcon
  let i₀ : Σ t : τ, Σ k : Fin 10, Fin (x (t, k)) := ⟨t, k, ⟨0, hp⟩⟩
  let enc : (Σ t : τ, Σ k : Fin 10, Fin (x (t, k))) → τ × Fin 10 × ℕ := fun i =>
    (i.1, i.2.1, (i.2.2 : ℕ))
  have henc : Function.Injective enc := by
    rintro ⟨t', k', l⟩ ⟨t'', k'', l'⟩ e
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    obtain rfl : l = l' := Fin.ext e
    rfl
  have hconn : ∀ i, IsConnected (P.map i '' closedBall 0 1) := fun i =>
    (Metric.isConnected_closedBall zero_le_one).image _ (P.continuousOn i)
  have key : ∀ q, Relation.ReflTransGen (g.PiecesAdjacent x) (enc i₀) q →
      ∀ j, enc j = q → ∃ T : Set S, IsConnected T ∧ P.map i₀ '' closedBall 0 1 ⊆ T ∧
        P.map j '' closedBall 0 1 ⊆ T := fun q hq => by
    induction hq with
    | refl =>
      intro j e
      obtain rfl : j = i₀ := henc e
      exact ⟨_, hconn i₀, subset_rfl, subset_rfl⟩
    | @tail b c _ hst ih =>
      intro j hj
      obtain ⟨a, b', l, -, hb, -, -⟩ := id hst
      obtain ⟨i, rfl⟩ : ∃ i, enc i = b := ⟨⟨b.1, b.2.1, b.2.2, hb.1⟩, rfl⟩
      obtain ⟨T, hT, h0, hi⟩ := ih i rfl
      obtain ⟨s, hs, hs'⟩ := (hadj i j).2 (by rw [← hj] at hst; exact hst)
      obtain ⟨w, hw, hw'⟩ : ∃ w ∈ P.map i '' closedBall 0 1, w ∈ P.map j '' closedBall 0 1 := by
        subst hs hs'
        refine ⟨_,
          mem_image_of_mem _ (Surface.rim_mem_closedBall (P.sides s.1) (s.2 + (0 : ℝ))), ?_⟩
        rw [P.glue s 0 (left_mem_Icc.2 zero_le_one)]
        exact mem_image_of_mem _ (Surface.rim_mem_closedBall _ _)
      exact ⟨T ∪ P.map j '' closedBall 0 1, IsConnected.union ⟨w, hi hw, hw'⟩ hT (hconn j),
        h0.trans subset_union_left, subset_union_right⟩
  have : ConnectedSpace S := by
    refine connectedSpace_iff_univ.2 ⟨⟨P.map i₀ 0, trivial⟩, ?_⟩
    refine isPreconnected_of_forall (P.map i₀ 0) fun y _ => ?_
    obtain ⟨j, w, hw, rfl⟩ := P.cover y
    obtain ⟨T, hT, h0, hj⟩ := key (enc j) (hall _ _ hp j.2.2.2) j rfl
    exact ⟨T, subset_univ T, h0 (mem_image_of_mem _ (mem_closedBall_self zero_le_one)),
      hj (mem_image_of_mem _ hw), hT.isPreconnected⟩
  exact isConnected_iff_connectedSpace.2 this

/-- A surface with coordinates is compact. -/
theorem compactSpace_of_hasPieceCoordinates (h : g.HasPieceCoordinates S x)
    (hoct : ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1) : CompactSpace S := by
  obtain ⟨P, -, -, -⟩ := h.exists_cell_presentation hoct
  refine ⟨?_⟩
  have hu : (univ : Set S) = ⋃ i, P.map i '' closedBall 0 1 := by
    refine (eq_univ_of_forall fun y => ?_).symm
    obtain ⟨i, w, hw, rfl⟩ := P.cover y
    exact mem_iUnion.2 ⟨i, mem_image_of_mem _ hw⟩
  rw [hu]
  exact isCompact_iUnion fun i =>
    (isCompact_closedBall 0 1).image_of_continuousOn (P.continuousOn i)

end Coordinates

end NormalSurfaces
