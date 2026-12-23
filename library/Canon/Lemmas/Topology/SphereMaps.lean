/-
Pointed maps out of the iterated suspensions of the zero-sphere and homotopy groups.
-/
import Canon.Lemmas.BoxMap.WedgeSuspension
import Canon.Lemmas.HomotopyGroup.Sphere
import Canon.Lemmas.HomotopyGroup.SphereConnectivity

/-!
# Pointed maps out of spheres

The `p`-fold reduced suspension of the two-point space is, up to pointed homotopy equivalence,
the cube `[0, 1]^p` with its boundary collapsed, `BoxMap.Wedge PUnit p`.  Pointed maps out of the
latter are generalized loops, so the pointed homotopy classes of maps out of the former are the
elements of Mathlib's homotopy group `π_p`.  For `0 < q` the collapsed cube is also the unit
sphere of `ℝ^(q+1)`; as spheres are highly connected, any two pointed maps between the iterated
suspensions `Σ^p S⁰ → Σ^q S⁰` with `0 < p < q` are homotopic.

## Main results

* `BoxMap.Wedge.nonempty_homeomorph_sphere`: the collapsed cube is the sphere.
* `PointedTopCat.exists_cube_classifying`: a map of the cube to `Σ^p S⁰` through which the
  pointed homotopy classes of maps out of `Σ^p S⁰` correspond to classes of generalized loops.
* `PointedTopCat.homotopic_of_lt_iteratedSuspension`: maps into higher spheres are homotopic.
-/

universe v

open CategoryTheory Metric
open scoped unitInterval Topology Topology.Homotopy

namespace BoxMap

namespace Wedge

variable {p : ℕ} {Y : Type v} [TopologicalSpace Y] {y : Y}

/-- The quotient map of the cube onto the collapsed cube, as a continuous map. -/
def cubeMap (p : ℕ) : C(Fin p → I, Wedge PUnit.{1} p) :=
  ⟨mk PUnit.unit, continuous_mk _⟩

/-- The boundary of the cube goes to the base point of the collapsed cube. -/
theorem cubeMap_eq_base (u : Fin p → I) (hu : u ∈ Cube.boundary (Fin p)) :
    cubeMap p u = base :=
  mk_eq_base _ hu

/-- A generalized loop descends to a map of the collapsed cube that keeps the base points. -/
theorem exists_comp_cubeMap_eq (γ : Ω^ (Fin p) Y y) :
    ∃ g : C(Wedge PUnit.{1} p, Y), g base = y ∧ g.comp (cubeMap p) = γ.1 := by
  let G : (Σ _ : PUnit.{1}, Fin p → I) ⊕ PUnit.{1} → Y := Sum.elim (fun z => γ z.2) fun _ => y
  have hG : Continuous G :=
    Continuous.sumElim (continuous_sigma fun _ => γ.1.continuous) continuous_const
  have hc : ∀ a, Collapsed a → G a = y := by
    rintro (⟨x, u⟩ | _) ha
    · exact γ.2 u ha
    · rfl
  exact ⟨⟨Quot.lift G fun a b hab => (hc a hab.1).trans (hc b hab.2).symm,
    continuous_quot_lift _ hG⟩, rfl, ContinuousMap.ext fun _ => rfl⟩

/-- Two pointed maps of the collapsed cube are homotopic through pointed maps when the two
generalized loops that they give are homotopic relative to the boundary. -/
theorem basedHomotopic_of_comp_cubeMap {g g' : C(Wedge PUnit.{1} p, Y)} (hg : g base = y)
    (hg' : g' base = y)
    (h : ContinuousMap.HomotopicRel (g.comp (cubeMap p)) (g'.comp (cubeMap p))
      (Cube.boundary (Fin p))) :
    ContinuousMap.BasedHomotopic g g' base y := by
  obtain ⟨H⟩ := h
  let G : ((Σ _ : PUnit.{1}, Fin p → I) ⊕ PUnit.{1}) × I → Y := fun z =>
    Sum.elim (fun w => H (z.2, w.2)) (fun _ => y) z.1
  have hG : Continuous G := by
    rw [← (Homeomorph.sumProdDistrib (X := Σ _ : PUnit.{1}, Fin p → I) (Y := PUnit.{1})
      (Z := I)).symm.comp_continuous_iff']
    refine continuous_sum_dom.2 ⟨?_, continuous_const⟩
    exact H.continuous.comp (continuous_snd.prodMk
      ((continuous_sigma fun _ => continuous_id).comp continuous_fst))
  have hc : ∀ a t, Collapsed a → G (a, t) = y := by
    rintro (⟨x, u⟩ | _) t ha
    · exact (H.eq_fst t ha).trans ((congrArg g (cubeMap_eq_base u ha)).trans hg)
    · rfl
  have hq : Topology.IsQuotientMap (Quot.mk fun a b : (Σ _ : PUnit.{1}, Fin p → I) ⊕ PUnit.{1} =>
      Collapsed a ∧ Collapsed b) := isQuotientMap_quot_mk
  let K : Wedge PUnit.{1} p × I → Y := fun z =>
    Quot.lift (fun a => G (a, z.2)) (fun a b hab =>
      (hc a z.2 hab.1).trans (hc b z.2 hab.2).symm) z.1
  have hK : Continuous K := hq.continuous_lift_prod_left hG
  refine ContinuousMap.homotopicOfPairs_of_map ⟨fun z => K (z.2, z.1), hK.comp continuous_swap⟩
    ?_ ?_ ?_
  · intro w
    induction w using Wedge.ind with
    | hbase => exact hg.symm
    | hmk x u => exact H.apply_zero u
  · intro w
    induction w using Wedge.ind with
    | hbase => exact hg'.symm
    | hmk x u => exact H.apply_one u
  · intro t w hw
    rw [Set.mem_singleton_iff] at hw ⊢
    rw [hw]
    rfl

/-- **The collapsed cube is the sphere**: for `0 < q` a homeomorphism from `[0, 1]^q` with its
boundary collapsed to the unit sphere of `ℝ^(q+1)` sends the base point to the north pole. -/
theorem nonempty_homeomorph_sphere {q : ℕ} (hq : 0 < q) :
    ∃ e : Wedge PUnit.{1} q ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1,
      e base = SphereCollapse.northPole q := by
  obtain ⟨g, hg, hgc⟩ := exists_comp_cubeMap_eq (SphereCollapse.collapse q)
  have hmk : ∀ u, g (mk PUnit.unit u) = SphereCollapse.collapse q u := fun u =>
    DFunLike.congr_fun hgc u
  have hbase : ∀ u, g (mk PUnit.unit u) = SphereCollapse.northPole q →
      (mk PUnit.unit u : Wedge PUnit.{1} q) = base := fun u h => by
    have h0 : (fun _ => 0 : Fin q → I) ∈ Cube.boundary (Fin q) := ⟨⟨0, hq⟩, Or.inl rfl⟩
    have h' := ((hmk u).symm.trans h).trans ((SphereCollapse.collapse q).2 _ h0).symm
    rcases SphereCollapse.eq_of_collapse_eq h' with ⟨h1, -⟩ | rfl
    · exact mk_eq_base _ h1
    · exact mk_eq_base _ h0
  have hinj : Function.Injective g := by
    intro z z' h
    induction z using Wedge.ind with
    | hbase =>
      induction z' using Wedge.ind with
      | hbase => rfl
      | hmk x u => exact (hbase u (h.symm.trans hg)).symm
    | hmk x u =>
      induction z' using Wedge.ind with
      | hbase => exact hbase u (h.trans hg)
      | hmk x' u' =>
        rw [hmk, hmk] at h
        rcases SphereCollapse.eq_of_collapse_eq h with ⟨h1, h2⟩ | rfl
        · exact (mk_eq_base x h1).trans (mk_eq_base x' h2).symm
        · rfl
  have hsurj : Function.Surjective g := fun y => by
    obtain ⟨u, hu⟩ := SphereCollapse.collapse_surjective hq y
    exact ⟨mk PUnit.unit u, (hmk u).trans hu⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hsurj⟩)
    g.continuous, hg⟩

end Wedge

end BoxMap

namespace PointedTopCat

/-- A homotopy through pointed maps gives, after composition with a generalized loop, a homotopy
relative to the boundary of the cube. -/
theorem homotopicRel_comp_genLoop {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} {p : ℕ} {f g : C(X, Y)} (h : ContinuousMap.BasedHomotopic f g x y)
    (γ : Ω^ (Fin p) X x) :
    ContinuousMap.HomotopicRel (f.comp γ.1) (g.comp γ.1) (Cube.boundary (Fin p)) := by
  obtain ⟨H, h0, h1, hH⟩ := ContinuousMap.exists_map_of_homotopicOfPairs h
  refine ⟨⟨⟨H.comp (ContinuousMap.prodMap (ContinuousMap.id I) γ.1),
    fun u => h0 (γ u), fun u => h1 (γ u)⟩, fun t u hu => ?_⟩⟩
  change H (t, γ.1 u) = f (γ.1 u)
  rw [γ.2 u hu]
  exact (Set.mem_singleton_iff.1 (hH t x rfl)).trans
    ((Set.mem_singleton_iff.1 (hH 0 x rfl)).symm.trans (h0 x))

/-- The `p`-fold reduced suspension of the two-point space is the collapsed cube of dimension
`p`, up to a homotopy equivalence of pointed spaces. -/
theorem nonempty_basedHomotopyEquiv_bool_wedge (p : ℕ) :
    Nonempty (ContinuousMap.BasedHomotopyEquiv
      ((iteratedSuspension p).obj (of Bool true)).pt
      (BoxMap.Wedge.base : BoxMap.Wedge PUnit.{1} p)) :=
  ContinuousMap.nonempty_basedHomotopyEquiv_trans
    (nonempty_basedHomotopyEquiv_iteratedSuspension (X := of Bool true)
      (Y := BoxMap.Wedge.pointed PUnit.{1} 0) (ContinuousMap.nonempty_basedHomotopyEquiv_symm
        (BoxMap.Wedge.nonempty_basedHomotopyEquiv_zero_bool PUnit.{1})) p)
    (BoxMap.Wedge.nonempty_basedHomotopyEquiv_iteratedSuspension PUnit.{1} p)

/-- **Pointed maps out of a sphere and homotopy groups.**  There is a generalized loop `κ` in
`Σ^p S⁰` such that, for every pointed space `Y`, composition with `κ` takes the pointed maps
`Σ^p S⁰ ⟶ Y` onto the classes of the generalized loops in `Y`, and two pointed maps are
homotopic through pointed maps exactly when their composites with `κ` are homotopic relative to
the boundary of the cube. -/
theorem exists_cube_classifying (p : ℕ) :
    ∃ κ : Ω^ (Fin p) ((iteratedSuspension p).obj (of Bool true)).right
        ((iteratedSuspension p).obj (of Bool true)).pt,
      ∀ Y : PointedTopCat.{0},
        (∀ γ : Ω^ (Fin p) Y.right Y.pt, ∃ f : (iteratedSuspension p).obj (of Bool true) ⟶ Y,
          ContinuousMap.HomotopicRel (f.right.hom.comp κ.1) γ.1 (Cube.boundary (Fin p))) ∧
        ∀ f g : (iteratedSuspension p).obj (of Bool true) ⟶ Y, homotopic f g ↔
          ContinuousMap.HomotopicRel (f.right.hom.comp κ.1) (g.right.hom.comp κ.1)
            (Cube.boundary (Fin p)) := by
  obtain ⟨e⟩ := nonempty_basedHomotopyEquiv_bool_wedge p
  set S := (iteratedSuspension p).obj (of Bool true)
  refine ⟨⟨e.invFun.1.comp (BoxMap.Wedge.cubeMap p), fun u hu => ?_⟩,
    fun Y => ⟨fun γ => ?_, fun f g => ⟨fun h => homotopicRel_comp_genLoop h _, fun h => ?_⟩⟩⟩
  · change e.invFun.1 (BoxMap.Wedge.cubeMap p u) = _
    rw [BoxMap.Wedge.cubeMap_eq_base u hu, e.invFun.2]
  · obtain ⟨g, hg, hgc⟩ := BoxMap.Wedge.exists_comp_cubeMap_eq γ
    have hgp : g (e.toFun.1 S.pt) = Y.pt := by rw [e.toFun.2]; exact hg
    refine ⟨Under.homMk (TopCat.ofHom (g.comp e.toFun.1)) (by ext ⟨⟩; exact hgp), ?_⟩
    rw [← hgc]
    have h1 : ContinuousMap.BasedHomotopic ((g.comp e.toFun.1).comp e.invFun.1) g
        BoxMap.Wedge.base Y.pt := by
      have h2 := ContinuousMap.homotopicOfPairs_comp_left g
        (show Set.MapsTo g {BoxMap.Wedge.base} {Y.pt} by simpa using hg) e.right_inv
      rwa [ContinuousMap.comp_id] at h2
    exact homotopicRel_comp_genLoop h1
      ⟨BoxMap.Wedge.cubeMap p, fun u hu => BoxMap.Wedge.cubeMap_eq_base u hu⟩
  · have hb : ∀ f : S ⟶ Y, f.right.hom.comp e.invFun.1 BoxMap.Wedge.base = Y.pt := fun f => by
      rw [ContinuousMap.comp_apply, e.invFun.2, hom_pt]
    have h1 := BoxMap.Wedge.basedHomotopic_of_comp_cubeMap (hb f) (hb g) h
    have hto : Set.MapsTo e.toFun.1 {S.pt} {BoxMap.Wedge.base} := by simpa using e.toFun.2
    have h2 : ∀ f : S ⟶ Y, ContinuousMap.BasedHomotopic
        ((f.right.hom.comp e.invFun.1).comp e.toFun.1) f.right.hom S.pt Y.pt := fun f => by
      have h3 := ContinuousMap.homotopicOfPairs_comp_left f.right.hom (mapsTo_pt f) e.left_inv
      rwa [ContinuousMap.comp_id] at h3
    exact (h2 f).symm.trans
      ((ContinuousMap.homotopicOfPairs_comp_right e.toFun.1 hto h1).trans (h2 g))

/-- **Maps into higher spheres.**  For `0 < p < q` all pointed maps `Σ^p S⁰ ⟶ Σ^q S⁰` are
homotopic through pointed maps. -/
theorem homotopic_of_lt_iteratedSuspension {p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (f g : (iteratedSuspension p).obj (of Bool true) ⟶ (iteratedSuspension q).obj (of Bool true)) :
    homotopic f g := by
  obtain ⟨κ, hκ⟩ := exists_cube_classifying p
  obtain ⟨e, he⟩ := BoxMap.Wedge.nonempty_homeomorph_sphere (q := q) (by omega)
  obtain ⟨η⟩ := ContinuousMap.nonempty_basedHomotopyEquiv_trans
    (nonempty_basedHomotopyEquiv_bool_wedge q)
    (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph e he)
  have key : ∀ γ : Ω^ (Fin p) ((iteratedSuspension q).obj (of Bool true)).right
      ((iteratedSuspension q).obj (of Bool true)).pt, ContinuousMap.HomotopicRel γ.1
      (ContinuousMap.const _ ((iteratedSuspension q).obj (of Bool true)).pt)
      (Cube.boundary (Fin p)) := fun γ => by
    have h1 := homotopicRel_comp_genLoop η.left_inv γ
    rw [ContinuousMap.id_comp] at h1
    have h2 : GenLoop.Homotopic
        (⟨η.toFun.1.comp γ.1, fun u hu => by
          change η.toFun.1 (γ.1 u) = _
          rw [γ.2 u hu, η.toFun.2]⟩ :
          Ω^ (Fin p) (sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1) (SphereCollapse.northPole q))
        GenLoop.const :=
      SphereConnectivity.homotopic_const_of_lt hp hpq _
    obtain ⟨H⟩ := h2
    refine h1.symm.trans ⟨(H.compContinuousMap η.invFun.1).cast rfl ?_⟩
    exact ContinuousMap.ext fun u => η.invFun.2
  exact ((hκ _).2 f g).2 ((key ⟨f.right.hom.comp κ.1, fun u hu => by
      rw [ContinuousMap.comp_apply, κ.2 u hu, hom_pt]⟩).trans
    (key ⟨g.right.hom.comp κ.1, fun u hu => by
      rw [ContinuousMap.comp_apply, κ.2 u hu, hom_pt]⟩).symm)

end PointedTopCat
