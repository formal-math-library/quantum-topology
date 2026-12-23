/-
The genus of the closure of a triangulated surface.
-/
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.SimplicialComplex.EulerCharacteristicSpace
import Canon.Lemmas.Triangulation.Realization
import Canon.Topology.PiecewiseLinear.PiecewiseLinearManifold
import Canon.TuraevViro.Extended.TriangulatedBordism

/-!
# The genus of the closure of a triangulated surface

The closure of a triangulated connected surface by discs is a connected cell decomposition, and
its vertices, edges and triangles count the Euler characteristic of the surface.  So a connected
surface of Euler characteristic two less the number of its circles, such as an annulus, closes to
a sphere whatever the triangulation.

## Main results

* `TuraevViro.Surfaces.reflTransGen_of_colour_eq`: paths of edges in a connected set.
* `TuraevViro.Surfaces.hasGenus_closure`: the closure is a sphere.
* `TuraevViro.Surfaces.hasGenus_closure_of_annulus`: an annulus.
-/

open Function Set Relation AbstractSimplicialComplex BordismB Geometry Geometry.SimplicialComplex
open scoped Manifold unitInterval

noncomputable section

namespace TuraevViro.Surfaces

/-- Two vertices of a triangulation whose images have the same colour are joined by edges, when
the sets of one colour are connected. -/
theorem reflTransGen_of_colour_eq {X α : Type*} [TopologicalSpace X] [T2Space X]
    (T : TriangulationB X) {c : X → α}
    (hconn : ∀ j, _root_.IsPreconnected (c ⁻¹' {j})) {u x : Fin T.numVertices}
    (h : c (T.toHomeomorph (T.complex.vertex u)) = c (T.toHomeomorph (T.complex.vertex x))) :
    ReflTransGen (fun a b => {a, b} ∈ T.faces) u x := by
  classical
  let R : Set (Fin T.numVertices) := {v | ReflTransGen (fun a b => {a, b} ∈ T.faces) u v}
  let piece : Finset (Fin T.numVertices) → Set X := fun s =>
    T.toHomeomorph '' (Subtype.val ⁻¹' closedFace s)
  have hclosed : ∀ s, IsClosed (piece s) := fun s =>
    T.toHomeomorph.isClosedMap _ ((isClosed_closedFace s).preimage continuous_subtype_val)
  set U := ⋃ s ∈ {s | s ∈ T.faces ∧ ∃ v ∈ s, v ∈ R}, piece s
  set W := ⋃ s ∈ {s | s ∈ T.faces ∧ ∀ v ∈ s, v ∉ R}, piece s
  have hU : IsClosed U := (toFinite _).isClosed_biUnion fun s _ => hclosed s
  have hW : IsClosed W := (toFinite _).isClosed_biUnion fun s _ => hclosed s
  have hcover : ∀ z, z ∈ U ∪ W := fun z => by
    obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm z).2
    by_cases hR : ∃ v ∈ s, v ∈ R
    · exact Or.inl (mem_iUnion₂.2 ⟨s, ⟨hs, hR⟩, _, hzs, T.toHomeomorph.apply_symm_apply z⟩)
    · push Not at hR
      exact Or.inr (mem_iUnion₂.2 ⟨s, ⟨hs, hR⟩, _, hzs, T.toHomeomorph.apply_symm_apply z⟩)
  have hdisj : ∀ z, z ∈ U → z ∈ W → False := by
    intro z hzU hzW
    obtain ⟨s, ⟨hs, v, hvs, hvR⟩, y, hy, rfl⟩ := mem_iUnion₂.1 hzU
    obtain ⟨t, ⟨ht, htR⟩, y', hy', he⟩ := mem_iUnion₂.1 hzW
    obtain rfl := T.toHomeomorph.injective he
    have hsum := hy.1.2
    rw [Finset.sum_eq_zero fun w _ => ?_] at hsum
    · exact zero_ne_one hsum
    by_cases hws : w ∈ s
    · refine hy'.2 w fun hwt => htR w hwt (ReflTransGen.tail hvR ?_)
      exact T.down_closed s hs _
        (Finset.insert_subset hvs (Finset.singleton_subset_iff.2 hws)) (Finset.insert_nonempty _ _)
    · exact hy.2 w hws
  by_contra hx
  have hu : T.toHomeomorph (T.complex.vertex u) ∈ U :=
    mem_iUnion₂.2 ⟨{u}, ⟨T.singleton_mem u, u, Finset.mem_singleton_self u, ReflTransGen.refl⟩, _,
      by rw [mem_preimage, coe_vertex]; exact single_mem_closedFace (Finset.mem_singleton_self u),
      rfl⟩
  have hx' : T.toHomeomorph (T.complex.vertex x) ∈ W :=
    mem_iUnion₂.2 ⟨{x}, ⟨T.singleton_mem x, fun v hv => Finset.mem_singleton.1 hv ▸ hx⟩, _,
      by rw [mem_preimage, coe_vertex]; exact single_mem_closedFace (Finset.mem_singleton_self x),
      rfl⟩
  obtain ⟨z, -, hzU, hzW⟩ := isPreconnected_closed_iff.1
    (hconn (c (T.toHomeomorph (T.complex.vertex u)))) U W hU hW (fun z _ => hcover z)
    ⟨_, rfl, hu⟩ ⟨_, h.symm, hx'⟩
  exact hdisj z hzU hzW

open AlgebraicTopology (eulerCharacteristic eulerCharacteristic_eq_of_homeomorph
  isHomologyFinite_of_contractibleSpace)

variable {N : BordismB.ClosedOrientedManifold 1} {rev : Bool}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}

/-- The alternating count of the simplices of a triangulated surface. -/
theorem eulerCharacteristic_carrier (T : SurfaceTriangulation rev S p) :
    eulerCharacteristic S.carrier = (T.triangulation.numVertices : ℤ) -
      Nat.card T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge +
      Nat.card T.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle := by
  classical
  set L := T.triangulation.complex.toPreAbstractSimplicialComplex
  have hK : IsBasisRealization (standardRealization L) L := rfl
  have hsp : (standardRealization L).space = T.triangulation.complex.stdRealization := by
    ext x
    rw [hK.mem_space_iff]
    simp only [mem_iUnion, exists_prop]
    refine exists_congr fun s => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨⟨h0, ?_⟩, h2⟩
      rwa [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => h2 i hi]
    · rintro ⟨⟨h0, h1⟩, h2⟩
      refine ⟨h0, ?_, h2⟩
      rwa [Finset.sum_subset (Finset.subset_univ s) fun i _ hi => h2 i hi]
  obtain ⟨-, -, hχ⟩ := SimplicialComplex.exists_isHomologyFinite_and_eulerCharacteristic_space
    (standardRealization L) hK.finite_faces
  rw [eulerCharacteristic_eq_of_homeomorph
    ((Homeomorph.setCongr hsp).trans T.triangulation.toHomeomorph)] at hχ
  set G : Finset (Finset (Fin T.triangulation.numVertices)) :=
    Finset.univ.filter fun s => s ∈ L.faces
  have hG : hK.finite_faces.toFinset =
      G.image fun u => u.image fun v => (Pi.single v 1 : Fin T.triangulation.numVertices → ℝ) := by
    ext A
    simp only [Set.Finite.mem_toFinset, Finset.mem_image, G, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rfl
  rw [hG, Finset.sum_image (Finset.image_injective single_one_injective').injOn] at hχ
  simp_rw [Finset.card_image_of_injective _ single_one_injective'] at hχ
  have hle : ∀ s ∈ G, s.card ∈ ({1, 2, 3} : Finset ℕ) := fun s hs => by
    have h₁ := (T.triangulation.nonempty_of_mem s (Finset.mem_filter.1 hs).2).card_pos
    have h₃ := T.closure.card_le_three s (Finset.mem_filter.1 hs).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hle] at hχ
  have hcount : ∀ j : ℕ, (∑ s ∈ G with s.card = j, (-1 : ℤ) ^ (s.card + 1)) =
      (-1) ^ (j + 1) * (G.filter fun s => s.card = j).card := fun j => by
    rw [Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.1 hs).2], Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, hcount,
    hcount, hcount] at hχ
  have h1 : (G.filter fun s => s.card = 1).card = T.triangulation.numVertices := by
    refine (Finset.card_bij (fun v _ => ({v} : Finset _)) (fun v _ => ?_)
      (fun _ _ _ _ e => Finset.singleton_injective e) fun s hs => ?_).symm.trans
      (Finset.card_fin _)
    · simp [G, L, T.triangulation.singleton_mem v]
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hs).2
      exact ⟨v, Finset.mem_univ _, rfl⟩
  have h2 : (G.filter fun s => s.card = 2).card = Nat.card L.OrdEdge := by
    have : Finite L.OrdEdge := Subtype.finite
    have : Fintype L.OrdEdge := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    refine (Finset.card_bij (fun e _ => ({e.1.1, e.1.2} : Finset _)) (fun e _ => ?_)
      (fun e _ e' _ he => ?_) fun s hs => ?_).symm
    · simp [G, e.2.2, Finset.card_pair e.2.1.ne]
    · have := Finset.ext_iff.1 he
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      refine Subtype.ext (Prod.ext ?_ ?_)
      all_goals
        have a₁ := (this e.1.1).1 (Or.inl rfl)
        have a₂ := (this e.1.2).1 (Or.inr rfl)
        have b₁ := e.2.1
        have b₂ := e'.2.1
        omega
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_filter.1 hs).2
      have hf : ({a, b} : Finset _) ∈ L.faces := (Finset.mem_filter.1 (Finset.mem_filter.1 hs).1).2
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨⟨(a, b), h, hf⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨(b, a), h, Finset.pair_comm a b ▸ hf⟩, Finset.mem_univ _, Finset.pair_comm b a⟩
  have h3 : (G.filter fun s => s.card = 3).card = Nat.card L.OrdTriangle := by
    have : Finite L.OrdTriangle := Subtype.finite
    have : Fintype L.OrdTriangle := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    refine (Finset.card_bij (fun t _ => ({t.1.1, t.1.2.1, t.1.2.2} : Finset _)) (fun t _ => ?_)
      (fun t _ t' _ he => ?_) fun s hs => ?_).symm
    · simp [G, t.2.2.2, t.2.1.ne, t.2.2.1.ne, (t.2.1.trans t.2.2.1).ne]
    · have := Finset.ext_iff.1 he
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
      all_goals
        have a₁ := (this t.1.1).1 (Or.inl rfl)
        have a₂ := (this t.1.2.1).1 (Or.inr (Or.inl rfl))
        have a₃ := (this t.1.2.2).1 (Or.inr (Or.inr rfl))
        have c₁ := t.2.1
        have c₂ := t.2.2.1
        have d₁ := t'.2.1
        have d₂ := t'.2.2.1
        omega
    · have hcard := (Finset.mem_filter.1 hs).2
      let f := s.orderEmbOfFin hcard
      have himg : ({f 0, f 1, f 2} : Finset _) = s := by
        conv_rhs => rw [← Finset.image_orderEmbOfFin_univ s hcard]
        simp [f, Fin.univ_succ]
      have hf : ({f 0, f 1, f 2} : Finset _) ∈ L.faces :=
        himg ▸ (Finset.mem_filter.1 (Finset.mem_filter.1 hs).1).2
      exact ⟨⟨(f 0, f 1, f 2), f.strictMono (by decide), f.strictMono (by decide), hf⟩,
        Finset.mem_univ _, himg⟩
  rw [h1, h2, h3] at hχ
  norm_num at hχ
  linarith

/-- **The closure of a connected surface of Euler characteristic two less the number of its
circles is a sphere.** -/
theorem hasGenus_closure [Fintype ι] [Nonempty ι] [T2Space S.carrier]
    [PreconnectedSpace S.carrier] (T : SurfaceTriangulation rev S p)
    (hχ : eulerCharacteristic S.carrier = 2 - Fintype.card ι) :
    T.closure.toMap.HasGenus 0 := by
  set M := T.closure.toMap
  refine ⟨⟨T.closure.discBase (Classical.arbitrary ι)⟩, fun d d' => ?_, ?_⟩
  · let R : Fin T.triangulation.numVertices → Prop := fun v => ∀ x, M.vert x = v →
      ∃ s ∈ Subgroup.closure ({M.rot, M.flip} : Set (Equiv.Perm T.triangulation.complex.toPreAbstractSimplicialComplex.Dart)), s d = x
    have hrot : ∀ x y, M.vert x = M.vert y →
        ∃ s ∈ Subgroup.closure ({M.rot, M.flip} : Set (Equiv.Perm T.triangulation.complex.toPreAbstractSimplicialComplex.Dart)), s x = y := fun x y e => by
      obtain ⟨j, hj⟩ := (M.vert_eq_iff x y).1 e
      exact ⟨M.rot ^ j, zpow_mem (Subgroup.subset_closure (Set.mem_insert M.rot _)) j, hj⟩
    suffices h : R (M.vert d') from h d' rfl
    have hpath : ReflTransGen (fun a b => {a, b} ∈ T.triangulation.faces) (M.vert d) (M.vert d') :=
      reflTransGen_of_colour_eq T.triangulation (c := fun _ => ())
        (fun _ => by
          convert isPreconnected_univ (α := S.carrier)
          exact Set.eq_univ_of_forall fun _ => rfl) rfl
    generalize M.vert d' = v at hpath ⊢
    induction hpath with
    | refl => exact fun x hx => hrot d x hx.symm
    | @tail b c _ hbc ih =>
      intro x hx
      by_cases hne : b = c
      · exact ih x (hx.trans hne.symm)
      let z : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart := ⟨(b, c), hne, hbc⟩
      obtain ⟨s, hs, hsd⟩ := ih z rfl
      obtain ⟨s', hs', hsx⟩ := hrot (M.flip z) x hx.symm
      exact ⟨s' * (M.flip * s), mul_mem hs' (mul_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton M.flip))) hs),
        by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hsd, hsx]⟩
  · have h := eulerCharacteristic_carrier T
    rw [hχ] at h
    have : Finite T.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
      Subtype.finite
    rw [Nat.card_sum, Nat.card_fin, Nat.card_eq_fintype_card (α := ι)]
    push_cast
    linarith

/-- **The closure of a triangulated annulus is a sphere.** -/
theorem hasGenus_closure_of_annulus [Fintype ι] (hι : Fintype.card ι = 2)
    (e : S.carrier ≃ₜ Circle × I) (T : SurfaceTriangulation rev S p) :
    T.closure.toMap.HasGenus 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have : T2Space S.carrier := e.symm.t2Space
  have : PreconnectedSpace S.carrier := DenseRange.preconnectedSpace e.symm.surjective.denseRange e.symm.continuous
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  refine hasGenus_closure T ?_
  rw [eulerCharacteristic_eq_of_homeomorph e, hι,
    (Manifold.eulerCharacteristic_circle_prod_eq_zero isHomologyFinite_of_contractibleSpace).2]
  rfl

end TuraevViro.Surfaces

end
