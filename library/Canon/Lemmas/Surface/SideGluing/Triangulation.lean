/-
Triangles glued to an oriented surface by any homeomorphisms, as an ideal triangulation.
-/
import Canon.Lemmas.Surface.HalfSpaceModel
import Canon.Lemmas.Surface.PuncturedTriangulationCount
import Canon.Lemmas.Surface.SideGluing.Orientation
import Canon.Lemmas.Surface.StandardSmooth

/-!
# Triangulations of a surface by any gluing

An ideal triangulation glues the sides of its triangles by the affine maps that reverse their
directions.  Triangles glued to an oriented surface, with or without boundary, by any homeomorphisms
of some of their sides can be given in this way: in new parameters they are positively oriented and
glued affinely.

## Main results

* `Surface.SideGluing.exists_puncturedIdealTriangulation`: the gluing as an ideal triangulation
  with the same triangles, edges and vertices.
* `Surface.SideGluing.exists_of_puncturedIdealTriangulation`: an ideal triangulation as a gluing.
* `Surface.SideGluing.card_edge_add_six`: the number of edges on a closed surface.
-/

open Set Topology unitInterval
open scoped Manifold ContDiff

namespace Surface.SideGluing

open Published2.IdealTriangulation (flap)

variable {F E : Type*} {G : SideGluing F}

/-- The side `k` starts at the corner `k`. -/
theorem flap_zero (k : Fin 3) : flap k 0 0 = triangleCorner k :=
  eq_triangleCorner (by simp [flap_self])

/-- Sides glued in opposite directions are glued as in a triangulation. -/
theorem closedSideGlued_iff (hG : ∀ p, G.partner p ≠ p → ∀ t, G.map p t = σ t)
    {lab : F × Fin 3 → E} (hlab : ∀ p q, lab p = lab q ↔ q = p ∨ q = G.partner p)
    {a b : (_ : F) × stdSimplex ℝ (Fin 3)} :
    ClosedSideGlued (fun f k => lab (f, k)) a b ↔ ∃ p, G.partner p ≠ p ∧ ∃ t,
      a = ⟨p.1, flap p.2 t 0⟩ ∧ b = ⟨(G.partner p).1, flap (G.partner p).2 (G.map p t) 0⟩ := by
  obtain ⟨f, x⟩ := a
  obtain ⟨g, y⟩ := b
  constructor
  · rintro ⟨k, l, hne, hside, h1, h2, h3, -⟩
    have hq := ((hlab _ _).1 hside).resolve_left hne.symm
    have hp : G.partner (f, k) ≠ (f, k) := fun h => hne (h.symm.trans hq.symm)
    obtain ⟨t, rfl⟩ := exists_flap_zero_eq h1
    obtain ⟨s, rfl⟩ := exists_flap_zero_eq h2
    change flap l s 0 l = flap k t 0 (k + 1) at h3
    rw [flap_self, flap_add_one, Icc.coe_zero, sub_zero, one_mul, one_mul] at h3
    obtain rfl : s = σ t := Subtype.ext (by rw [coe_symm_eq]; linarith)
    exact ⟨(f, k), hp, t, rfl, by rw [hG _ hp, ← hq]⟩
  · rintro ⟨p, hp, t, ⟨⟩, ⟨⟩⟩
    refine ⟨p.2, (G.partner p).2, hp.symm, (hlab _ _).2 (Or.inr rfl),
      flap_add_two _ _ _, flap_add_two _ _ _, ?_, ?_⟩
    · change flap _ _ 0 _ = flap _ _ 0 _
      rw [flap_self, flap_add_one, hG p hp, coe_symm_eq, sub_sub_cancel]
    · change flap _ _ 0 _ = flap _ _ 0 _
      rw [flap_self, flap_add_one, hG p hp, coe_symm_eq]

/-- Sides glued in opposite directions give the space of a triangulation. -/
theorem eqvGen_closedSideGlued_iff (hG : ∀ p, G.partner p ≠ p → ∀ t, G.map p t = σ t)
    {lab : F × Fin 3 → E} (hlab : ∀ p q, lab p = lab q ↔ q = p ∨ q = G.partner p)
    {a b : (_ : F) × stdSimplex ℝ (Fin 3)} :
    Relation.EqvGen (ClosedSideGlued fun f k => lab (f, k)) a b ↔ Relation.EqvGen G.Glued a b := by
  constructor
  · exact fun h => h.mono fun a b h =>
      let ⟨p, _, t, h1, h2⟩ := (closedSideGlued_iff hG hlab).1 h
      ⟨p, t, h1, h2⟩
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨p, t, rfl, rfl⟩ := h
      by_cases hp : G.partner p = p
      · rw [hp, G.map_of_partner_eq p hp]
        exact .refl _
      · exact .rel _ _ ((closedSideGlued_iff hG hlab).2 ⟨p, hp, t, rfl, rfl⟩)
    | refl a => exact .refl a
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

variable {Sbar : Type*} [TopologicalSpace Sbar] {g : ℕ}

/-- The vertices are kept by a change of the parameters. -/
theorem range_corner_change {P : Equiv.Perm (F × Fin 3)} {v : F × Fin 3 → I ≃ₜ I}
    {e : F → stdSimplex ℝ (Fin 3) ≃ₜ stdSimplex ℝ (Fin 3)}
    (he : ∀ p t, (P p).1 = p.1 ∧ e p.1 (flap p.2 t 0) = flap (P p).2 (v p t) 0) :
    range (fun c : F × Fin 3 => G.point c.1 (e c.1 (triangleCorner c.2))) =
      range fun c : F × Fin 3 => G.point c.1 (triangleCorner c.2) := by
  have hc : ∀ {x : stdSimplex ℝ (Fin 3)}, (∃ i, x i = 1) ↔ ∃ i, triangleCorner i = x := fun {x} =>
    ⟨fun ⟨i, hi⟩ => ⟨i, (eq_triangleCorner hi).symm⟩, fun ⟨i, hi⟩ => ⟨i, by
      rw [← hi]
      exact (triangleCorner_apply i i).trans (if_pos rfl)⟩⟩
  have hv : ∀ u : I ≃ₜ I, u 0 = 0 ∨ u 0 = 1 := fun u => (map_ends u).imp And.left And.left
  have key : ∀ f x, (∃ i, e f x i = 1) ↔ ∃ i, x i = 1 := by
    refine fun f x => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨i, hi⟩ := hc.1 h
      have h1 := he (P.symm (f, i)) ((v (P.symm (f, i))).symm 0)
      rw [P.apply_symm_apply, Homeomorph.apply_symm_apply, flap_zero, ← h1.1, hi] at h1
      rw [← (e f).injective h1.2]
      exact exists_flap_eq_one_iff.2 (hv _)
    · obtain ⟨i, rfl⟩ := hc.1 h
      rw [← flap_zero, (he (f, i) 0).2]
      exact exists_flap_eq_one_iff.2 (hv _)
  ext s
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨i, hi⟩ := hc.1 ((key c.1 _).2 (hc.2 ⟨c.2, rfl⟩))
    exact ⟨(c.1, i), congrArg (G.point c.1) hi⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨i, hi⟩ := hc.1 ((key c.1 ((e c.1).symm (triangleCorner c.2))).1
      (hc.2 ⟨c.2, ((e c.1).apply_symm_apply _).symm⟩))
    exact ⟨(c.1, i), congrArg (G.point c.1) (by rw [hi, (e c.1).apply_symm_apply])⟩

section Oriented

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) 1 M]

/-- A gluing of triangles to a space homeomorphic to an oriented surface is an ideal
triangulation. -/
private theorem exists_of_homeomorph [Finite F] [T2Space Sbar] (o : Manifold.Orientation (𝓡∂ 2) M)
    (δ : Sbar ≃ₜ M) (Φ : G.Space ≃ₜ Sbar) {V : Set Sbar}
    (hV : range (fun c : F × Fin 3 => Φ (G.point c.1 (triangleCorner c.2))) = V) :
    ∃ (T : PuncturedIdealTriangulation Sbar V F G.Edge)
      (e : F → stdSimplex ℝ (Fin 3) ≃ₜ stdSimplex ℝ (Fin 3)),
      (∀ f x, T.faceMap f x = Φ (G.point f (e f x))) ∧
        ∀ f k, ∃ l, T.side f k = G.edge (f, l) ∧ ∀ x, e f x (l + 2) = 0 ↔ x (k + 2) = 0 := by
  -- affine gluings
  obtain ⟨u, hu, hu'⟩ := G.exists_straight
  choose e₁ he₁ using fun f => exists_homeomorph_sides (fun k => u (f, k))
    (fun k => (hu (f, k)).1) fun k => (hu (f, k)).2
  have hE₁ : ∀ p t, ((1 : Equiv.Perm (F × Fin 3)) p).1 = p.1 ∧
      e₁ p.1 (flap p.2 t 0) = flap ((1 : Equiv.Perm (F × Fin 3)) p).2 (u p t) 0 :=
    fun p t => ⟨rfl, he₁ p.1 p.2 t⟩
  -- positive triangles
  let Ψ₁ : (G.change 1 u).Space ≃ₜ Sbar := (changeHomeomorph hE₁).trans Φ
  obtain ⟨P, v, e₂, hE₂, hv, hpos⟩ := exists_positive (Ψ₁.trans δ) o
  let Ψ₂ : ((G.change 1 u).change P v).Space ≃ₜ Sbar := (changeHomeomorph hE₂).trans Ψ₁
  have hmap : ∀ p, ((G.change 1 u).change P v).partner p ≠ p →
      ∀ t, ((G.change 1 u).change P v).map p t = σ t := by
    intro p hp
    suffices H : (∀ t, ((G.change 1 u).change P v).map p t = t) ∨
        ∀ t, ((G.change 1 u).change P v).map p t = σ t from
      H.resolve_left fun h => (exists_map_ne _ hpos hp).elim fun t ht => ht (h t)
    have h : ∀ t, v (((G.change 1 u).change P v).partner p) (((G.change 1 u).change P v).map p t) =
        (G.change 1 u).map (P p) (v p t) := fun t => by simp [change]
    rcases hv p with a | a <;> rcases hv (((G.change 1 u).change P v).partner p) with b | b <;>
      rcases hu' (P p) with c | c <;> simp only [a, b, c, symm_symm] at h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr fun t => symm_involutive.eq_iff.1 (h t)
    · exact Or.inl fun t => symm_inj.1 (h t)
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inl fun t => symm_inj.1 (h t)
    · exact Or.inr fun t => symm_involutive.eq_iff.1 (h t)
  have hlab : ∀ p q, G.edge (P p) = G.edge (P q) ↔
      q = p ∨ q = ((G.change 1 u).change P v).partner p := fun p q => by
    rw [edge_eq_edge_iff, P.apply_eq_iff_eq]
    exact or_congr_right P.eq_symm_apply.symm
  have hglue : ∀ a b, Relation.EqvGen (ClosedSideGlued fun f k => G.edge (P (f, k))) a b ↔
      Relation.EqvGen ((G.change 1 u).change P v).Glued a b :=
    fun _ _ => eqvGen_closedSideGlued_iff hmap hlab
  refine ⟨.ofFaceMaps (fun f k => G.edge (P (f, k))) (fun a => ?_) (fun p q r hpq hqr => ?_)
    (fun f x => Φ (G.point f (e₁ f (e₂ f x)))) (fun f => ?_) (fun s => ?_) (fun a b h => ?_)
    (fun a b h => ?_) ?_, fun f => (e₂ f).trans (e₁ f), fun f x => rfl, fun f k => ?_⟩
  · obtain ⟨p, rfl⟩ := Quot.exists_rep a
    exact ⟨(P.symm p).1, (P.symm p).2, congrArg G.edge (P.apply_symm_apply p)⟩
  · rcases (hlab p q).1 hpq with rfl | rfl
    · exact Or.inl rfl
    · rcases (hlab _ r).1 hqr with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (SideGluing.partner_partner _ p).symm)
  · exact Φ.continuous.comp (continuous_quot_mk.comp (continuous_sigmaMk.comp
      ((e₁ f).continuous.comp (e₂ f).continuous)))
  · obtain ⟨⟨f, x⟩, hx⟩ := Quot.exists_rep (Ψ₂.symm s)
    exact ⟨f, x, Ψ₂.symm_apply_eq.1 hx.symm |>.symm⟩
  · exact congrArg Ψ₂ (Quot.eqvGen_sound ((hglue a b).1 (.rel _ _ h)))
  · exact (hglue a b).2 (Quot.eqvGen_exact (Ψ₂.injective h))
  · have h1 := congrArg (image Φ) (range_corner_change (G := G) hE₁)
    have h2 := congrArg (image Ψ₁) (range_corner_change (G := G.change 1 u) hE₂)
    rw [← range_comp, ← range_comp] at h1 h2
    exact (h2.trans h1).trans hV
  · obtain ⟨h1, h2⟩ := forall_and.1 (hE₂ (f, k))
    have h3 : P (f, k) = (f, (P (f, k)).2) := Prod.ext (h1 0) rfl
    refine ⟨(P (f, k)).2, congrArg G.edge h3, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
    · obtain ⟨s, hs⟩ := exists_flap_zero_eq h
      have h4 : e₂ f x = flap (P (f, k)).2 ((u (f, (P (f, k)).2)).symm s) 0 :=
        (e₁ f).injective (hs.symm.trans (by rw [he₁, Homeomorph.apply_symm_apply]))
      have h5 : x = flap k ((v (f, k)).symm ((u (f, (P (f, k)).2)).symm s)) 0 :=
        (e₂ f).injective (h4.trans (by rw [h2, Homeomorph.apply_symm_apply]))
      rw [h5, flap_add_two, Icc.coe_zero]
    · obtain ⟨t, rfl⟩ := exists_flap_zero_eq h
      change e₁ f (e₂ f (flap k t 0)) _ = 0
      rw [h2, he₁, flap_add_two, Icc.coe_zero]

/-- **Every gluing of triangles to an oriented surface is an ideal triangulation.**  Let an oriented
surface, with or without boundary, be obtained from finitely many triangles by gluing some of their
sides in pairs by any homeomorphisms.  In new parameters of the triangles, which carry sides to
sides, the sides are glued by the affine maps that reverse their directions. -/
theorem exists_puncturedIdealTriangulation [Finite F] [T2Space M]
    (o : Manifold.Orientation (𝓡∂ 2) M) (Φ : G.Space ≃ₜ M) {V : Set M}
    (hV : range (fun c : F × Fin 3 => Φ (G.point c.1 (triangleCorner c.2))) = V) :
    ∃ (T : PuncturedIdealTriangulation M V F G.Edge)
      (e : F → stdSimplex ℝ (Fin 3) ≃ₜ stdSimplex ℝ (Fin 3)),
      (∀ f x, T.faceMap f x = Φ (G.point f (e f x))) ∧
        ∀ f k, ∃ l, T.side f k = G.edge (f, l) ∧ ∀ x, e f x (l + 2) = 0 ↔ x (k + 2) = 0 :=
  exists_of_homeomorph o (.refl M) Φ hV

end Oriented

/-- **The number of edges.**  However the sides of the triangles are glued to a closed oriented
surface of genus `g`, with `n` vertices there are `6 g - 6 + 3 n` edges. -/
theorem card_edge_add_six [Finite F] (hS : IsOfType Sbar g 0 0) (Φ : G.Space ≃ₜ Sbar) {n : ℕ}
    {v : Fin n → Sbar} (hv : Function.Injective v)
    (hV : range (fun c : F × Fin 3 => Φ (G.point c.1 (triangleCorner c.2))) = range v) :
    Nat.card G.Edge + 6 = 6 * g + 3 * n := by
  -- an oriented smooth model of the surface
  obtain ⟨M, _, _, _, o, Ψ, -⟩ := Skein.exists_halfSpace_model (standardOrientation g)
    (isOfType_of_homeomorph_standard (Homeomorph.refl (standard g)))
  have : T2Space Sbar := hS.t2Space
  obtain ⟨D, Q, -, -, -, hQ, ⟨ε⟩⟩ := id hS
  rw [Finset.card_eq_zero.1 hQ] at ε
  obtain ⟨T, -⟩ := exists_of_homeomorph o ((ε.trans ((Homeomorph.setCongr (by simp)).trans
    (Homeomorph.Set.univ _))).trans Ψ.toHomeomorph) Φ hV
  exact T.card_edges_add_six hS hv

/-- **Every ideal triangulation is a gluing** of some sides of its triangles in pairs. -/
theorem exists_of_puncturedIdealTriangulation {V : Set Sbar}
    (T : PuncturedIdealTriangulation Sbar V F E) :
    ∃ (G : SideGluing F) (Φ : G.Space ≃ₜ Sbar), (∀ f x, Φ (G.point f x) = T.faceMap f x) ∧
      ∀ p q, G.edge p = G.edge q ↔ T.side p.1 p.2 = T.side q.1 q.2 := by
  classical
  -- the other side of an edge
  let π : F × Fin 3 → F × Fin 3 := fun p => IdealRealization.partner T.side p.1 p.2
  have hπ : ∀ {p q}, q ≠ p → T.side q.1 q.2 = T.side p.1 p.2 → q = π p := fun h =>
    IdealRealization.eq_partner T.side_le_two h
  have hside : ∀ p, T.side (π p).1 (π p).2 = T.side p.1 p.2 := fun p => by
    by_cases hb : IdealRealization.IsBoundarySide T.side p.1 p.2
    · have : π p = p := dif_neg fun ⟨q, hq, h⟩ => hq (hb q h)
      rw [this]
    · exact (IdealRealization.partner_spec hb).2
  have hππ : ∀ p, π (π p) = p := fun p => by
    by_cases hp : π p = p
    · rw [hp, hp]
    · exact (hπ (Ne.symm hp) (hside p).symm).symm
  let G : SideGluing F :=
    { partner := π
      partner_partner := hππ
      map := fun p => if π p = p then .refl I else symmHomeomorph
      map_map := fun p t => by
        by_cases hp : π p = p
        · rw [hp, if_pos hp, if_pos rfl]
          rfl
        · rw [if_neg hp, if_neg (by rw [hππ]; exact Ne.symm hp)]
          exact symm_symm t
      map_of_partner_eq := fun p h t => by rw [if_pos h]; rfl }
  have hlab : ∀ p q : F × Fin 3, T.side p.1 p.2 = T.side q.1 q.2 ↔ q = p ∨ q = G.partner p := by
    refine fun p q => ⟨fun h => or_iff_not_imp_left.2 fun hne => hπ hne h.symm, ?_⟩
    rintro (rfl | rfl)
    exacts [rfl, (hside p).symm]
  have hglue : ∀ a b, Relation.EqvGen (ClosedSideGlued T.side) a b ↔ Relation.EqvGen G.Glued a b :=
    fun a b => eqvGen_closedSideGlued_iff (G := G) (lab := fun p => T.side p.1 p.2)
      (fun p (hp : π p ≠ p) t => by
        change (if π p = p then Homeomorph.refl I else symmHomeomorph) t = σ t
        rw [if_neg hp]
        rfl) hlab
  let Φ : G.Space ≃ₜ ClosedRealization T.side :=
    { toFun := Quot.lift (Quot.mk _) fun a b h => Quot.eqvGen_sound ((hglue a b).2 (.rel _ _ h))
      invFun := Quot.lift (Quot.mk _) fun a b h => Quot.eqvGen_sound ((hglue a b).1 (.rel _ _ h))
      left_inv := by rintro ⟨a⟩; rfl
      right_inv := by rintro ⟨a⟩; rfl
      continuous_toFun := continuous_quot_lift _ continuous_quot_mk
      continuous_invFun := continuous_quot_lift _ continuous_quot_mk }
  exact ⟨G, Φ.trans T.toHomeomorph, fun _ _ => rfl,
    fun p q => edge_eq_edge_iff.trans (hlab p q).symm⟩

end Surface.SideGluing
