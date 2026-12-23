/-
The link of a boundary vertex is a disc between the fans of the two surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.LinkDisc
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.WalkReduction
import Canon.Lemmas.StringNet.GraphBimodule

/-!
# The disc link of a vertex of either surface of a triangulated cobordism

At a vertex of the first surface of `W : RelativeComplex S S' L Q` the triangles of the link,
given by any system of positively ordered corners, form a disc in the sense of `IsDiscLink`.  Off
the circles its boundary is the closed route around the fan of the surface; at a vertex of a
circle it is the route along the fan of `S` and, backwards, the route along the fan of `S'`, both
from the previous to the next vertex of the circle.

## Main definitions

* `ShortProofs.TuraevViroExtended.fanSides`: the sides opposite a vertex along the rotation.

## Main results

* `ShortProofs.TuraevViroExtended.isDiscLink_of_link`: any link with the boundary of a disc.
* `ShortProofs.TuraevViroExtended.exists_isDiscLink_of_disc`: a vertex of a circle.
* `ShortProofs.TuraevViroExtended.exists_isDiscLink_source`: a vertex of the first surface alone.
* `ShortProofs.TuraevViroExtended.exists_linkCorners`: the corners of a link.
-/

open CategoryTheory PreAbstractSimplicialComplex TuraevViro Function
open Geometry.SimplicialComplex (onFinsupp)

noncomputable section

namespace ShortProofs.TuraevViroExtended

namespace Route

variable {U : Type}

/-- The vertices of a route are its head and the second ends of its darts. -/
theorem verts_eq {p a : U} (γ : Route U p a) : γ.verts = p :: γ.darts.map Prod.snd := by
  induction γ with
  | nil => rfl
  | cons v γ ih => simp [verts, darts, ih]

/-- The orbit of a map, read in a graph, is a route. -/
theorem exists_route_iterate {α : Type} (r : α → α) (g : α → U) :
    ∀ (k : ℕ) (d : α), ∃ γ : Route U (g d) (g (r^[k] d)),
      γ.darts = (List.range k).map fun i => (g (r^[i] d), g (r^[i + 1] d))
  | 0, d => ⟨.nil _, rfl⟩
  | k + 1, d => by
    obtain ⟨γ, h⟩ := exists_route_iterate r g k (r d)
    refine ⟨.cons (g d) γ, ?_⟩
    simp [darts, h, List.range_succ_eq_map]

end Route

section Link

variable {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  {p : Fin m} {T : Type*} {R : Finset T} {corners : T → Fin 3 → Fin m}
  (hQ : L.IsOrientation Q)

include hQ in
/-- A cyclic exchange of the corners keeps a triangle of a link positive. -/
theorem mem_orientation_corners
    (hpos : ∀ t ∈ R, ![p, corners t 0, corners t 1, corners t 2] ∈ Q) {t : T} (ht : t ∈ R) :
    ∀ i : Fin 3, ![p, corners t i, corners t (i + 1), corners t (i + 2)] ∈ Q := by
  intro i
  fin_cases i
  exacts [hpos t ht, mem_orientation_rotate hQ (hpos t ht),
    mem_orientation_rotate hQ (mem_orientation_rotate hQ (hpos t ht))]

include hQ in
/-- The corners of a triangle of a link are distinct. -/
theorem injective_corners
    (hpos : ∀ t ∈ R, ![p, corners t 0, corners t 1, corners t 2] ∈ Q) {t : T} (ht : t ∈ R) :
    Function.Injective (corners t) := by
  obtain ⟨-, -, -, h1, h2, h3⟩ := ne_of_mem_orientation hQ (hpos t ht)
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | simp_all

/-- The corners of a triangle, from any of them on. -/
theorem image_corners (c : Fin 3 → Fin m) (i : Fin 3) :
    Finset.univ.image c = {c i, c (i + 1), c (i + 2)} := by
  ext x
  fin_cases i <;> simp [Fin.exists_fin_succ, eq_comm] <;> tauto

include hQ in
/-- The darts of a link are the sides of its triangles. -/
theorem mem_sideDarts_link_iff
    (hpos : ∀ t ∈ R, ![p, corners t 0, corners t 1, corners t 2] ∈ Q)
    (hall : ∀ x y z, ![p, x, y, z] ∈ Q → ∃ t ∈ R, Finset.univ.image (corners t) = {x, y, z})
    {x y : Fin m} : (x, y) ∈ sideDarts corners R ↔ ∃ w, ![p, x, y, w] ∈ Q := by
  rw [mem_sideDarts]
  constructor
  · rintro ⟨t, ht, i, hi⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hi
    exact ⟨_, mem_orientation_corners hQ hpos ht i⟩
  · rintro ⟨w, h⟩
    obtain ⟨t, ht, himg⟩ := hall x y w h
    obtain ⟨i, rfl⟩ : ∃ i, corners t i = x := by
      have : x ∈ Finset.univ.image (corners t) := by rw [himg]; simp
      simpa using this
    refine ⟨t, ht, i, Prod.ext rfl ?_⟩
    have hi := mem_orientation_corners hQ hpos ht i
    obtain ⟨-, -, -, h1, h2, h3⟩ := ne_of_mem_orientation hQ hi
    rw [image_corners _ i] at himg
    have m1 := (Finset.ext_iff.1 himg (corners t (i + 1))).1 (by simp)
    have m2 := (Finset.ext_iff.1 himg (corners t (i + 2))).1 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
    rcases m1.resolve_left (Ne.symm h1) with e1 | e1
    · exact e1
    rcases m2.resolve_left (Ne.symm h2) with e2 | e2
    · rw [e1, e2] at hi
      exact absurd (mem_orientation_rotate hQ (mem_orientation_rotate hQ hi))
        (not_mem_orientation_swap hQ h)
    · exact absurd (e1.trans e2.symm) h3

include hQ in
/-- The side of a triangle of a link is a side of that triangle alone. -/
theorem eq_of_side_eq (hpos : ∀ t ∈ R, ![p, corners t 0, corners t 1, corners t 2] ∈ Q)
    (hinj : Set.InjOn (fun t => Finset.univ.image (corners t)) R) {t t' : T} (ht : t ∈ R)
    (ht' : t' ∈ R) {i j : Fin 3}
    (h : (corners t i, corners t (i + 1)) = (corners t' j, corners t' (j + 1))) : t = t' := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  dsimp only at h1 h2
  have hi := mem_orientation_corners hQ hpos ht i
  rw [h1, h2] at hi
  have h3 := eq_of_mem_orientation hQ hi (mem_orientation_corners hQ hpos ht' j)
  exact hinj ht ht' (by simp only; rw [image_corners _ i, image_corners _ j, h1, h2, h3])

omit hQ in
/-- A system of positive corners of the triangles of a link exists. -/
theorem exists_linkCorners (p : Fin m) :
    ∃ (R : Finset (Finset (Fin m))) (corners : Finset (Fin m) → Fin 3 → Fin m),
      (∀ t ∈ R, ![p, corners t 0, corners t 1, corners t 2] ∈ Q) ∧
      Set.InjOn (fun t => Finset.univ.image (corners t)) R ∧
      ∀ x y z, ![p, x, y, z] ∈ Q → ∃ t ∈ R, Finset.univ.image (corners t) = {x, y, z} := by
  classical
  refine ⟨Finset.univ.filter fun t =>
      ∃ c : Fin 3 → Fin m, ![p, c 0, c 1, c 2] ∈ Q ∧ Finset.univ.image c = t,
    fun t => if h : ∃ c : Fin 3 → Fin m, ![p, c 0, c 1, c 2] ∈ Q ∧ Finset.univ.image c = t
      then h.choose else fun _ => p, fun t ht => ?_, fun t ht t' ht' he => ?_,
    fun x y z h => ?_⟩
  · rw [Finset.mem_filter] at ht
    simp only [dif_pos ht.2]
    exact ht.2.choose_spec.1
  · rw [Finset.mem_coe, Finset.mem_filter] at ht ht'
    simp only [dif_pos ht.2, dif_pos ht'.2] at he
    exact ht.2.choose_spec.2.symm.trans (he.trans ht'.2.choose_spec.2)
  · have hc : ∃ c : Fin 3 → Fin m, ![p, c 0, c 1, c 2] ∈ Q ∧
        Finset.univ.image c = {x, y, z} :=
      ⟨![x, y, z], h, by ext; simp [Fin.exists_fin_succ, eq_comm]⟩
    refine ⟨{x, y, z}, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, ?_⟩
    simp only [dif_pos hc]
    exact hc.choose_spec.2

variable (hL : (onFinsupp (𝕜 := ℝ) L).IsCombinatorialManifoldWithBoundary 3)

include hL hQ in
/-- **The link of a boundary vertex as a disc between two routes.**  The triangles of the link,
with positive corners, form a disc between any two routes whose darts, the second reversed, are
without repetition the free darts of the link. -/
theorem isDiscLink_of_link
    (hpos : ∀ t ∈ R, ![p, corners t 0, corners t 1, corners t 2] ∈ Q)
    (hinj : Set.InjOn (fun t => Finset.univ.image (corners t)) R)
    (hall : ∀ x y z, ![p, x, y, z] ∈ Q → ∃ t ∈ R, Finset.univ.image (corners t) = {x, y, z})
    {H a : Fin m} {γ γ' : Route (Fin m) H a}
    (hfree : ∀ x y, (x, y) ∈ γ.darts ∨ (y, x) ∈ γ'.darts ↔
      (∃ w, ![p, x, y, w] ∈ Q) ∧ ∀ w, ![p, y, x, w] ∉ Q)
    (hnodup : (γ.darts ++ γ'.darts.map Prod.swap).Nodup) (hsimple : γ'.verts.Nodup)
    (hne : γ.darts ≠ []) : IsDiscLink corners R γ γ' := by
  classical
  have hdart : ∀ {x y}, (x, y) ∈ sideDarts corners R ↔ ∃ w, ![p, x, y, w] ∈ Q :=
    mem_sideDarts_link_iff hQ hpos hall
  -- a triangle of the link as a set
  have htri : ∀ t ∈ R, (Finset.univ.image (corners t)).card = 3 ∧
      p ∉ Finset.univ.image (corners t) ∧ insert p (Finset.univ.image (corners t)) ∈ L.faces := by
    intro t ht
    obtain ⟨h1, h2, h3, -, -, -⟩ := ne_of_mem_orientation hQ (hpos t ht)
    refine ⟨by simp [Finset.card_image_of_injective _ (injective_corners hQ hpos ht)], ?_, ?_⟩
    · simp [Fin.exists_fin_succ, Ne.symm h1, Ne.symm h2, Ne.symm h3]
    · convert mem_faces_of_mem_orientation hQ (hpos t ht)
      rw [image_corners _ 0]
      rfl
  have hsome : ∀ s : Finset (Fin m), s.card = 3 ∧ p ∉ s ∧ insert p s ∈ L.faces →
      ∃ t ∈ R, Finset.univ.image (corners t) = s := by
    rintro s ⟨hs, hps, hsL⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hps
    have hc : ({p, x, y, z} : Finset (Fin m)).card = 4 := by
      simp [hps.1, hps.2.1, hps.2.2, hxy, hxz, hyz]
    rcases mem_orientation_or hQ hc hsL with h | h
    · exact hall x y z h
    · obtain ⟨t, ht, he⟩ := hall y x z h
      exact ⟨t, ht, by rw [he, Finset.insert_comm]⟩
  refine ⟨fun t ht => injective_corners hQ hpos ht,
    fun t ht t' ht' i j => eq_of_side_eq hQ hpos hinj ht ht', fun d => ?_, hnodup, hsimple, hne,
    fun R' hR' hne' => ?_, ?_⟩
  · obtain ⟨x, y⟩ := d
    simp only [Prod.swap_prod_mk, hdart, hfree, not_exists]
  · -- a proper part is not closed under shared edges
    by_contra hcon
    push Not at hcon
    obtain ⟨t₀, ht₀⟩ := hne'
    obtain ⟨t₁, ht₁, ht₁'⟩ := Finset.exists_of_ssubset hR'
    obtain ⟨t, ht, he⟩ := mem_of_closed_of_link hL
      (R := {s | ∃ t ∈ R', Finset.univ.image (corners t) = s})
      (htri t₀ (hR'.1 ht₀)) (htri t₁ ht₁) ⟨t₀, ht₀, rfl⟩ (by
        rintro s u ⟨hs, -, -⟩ hu hsu ⟨t, ht, rfl⟩
        obtain ⟨i, hi⟩ : ∃ i, corners t (i + 2) ∉ u := by
          by_contra hno
          push Not at hno
          have hsub : Finset.univ.image (corners t) ⊆ u := fun x hx => by
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
            have := hno (j + 1)
            rwa [show j + 1 + 2 = j by clear * - j; revert j; decide] at this
          rw [Finset.inter_eq_left.2 hsub] at hsu
          omega
        have hi' := mem_orientation_corners hQ hpos (hR'.1 ht) i
        have hxy : Finset.univ.image (corners t) ∩ u = {corners t i, corners t (i + 1)} := by
          refine Finset.eq_of_subset_of_card_le ?_ (by rw [hsu]; exact Finset.card_le_two)
          intro x hx
          rw [Finset.mem_inter, image_corners _ i] at hx
          rcases hx with ⟨hx, hxu⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl
          exacts [Or.inl rfl, Or.inr rfl, absurd hxu hi]
        set x := corners t i
        set y := corners t (i + 1)
        have hsubu : ({x, y} : Finset (Fin m)) ⊆ u := hxy ▸ Finset.inter_subset_right
        obtain ⟨w, hwu, hw⟩ : ∃ w ∈ u, w ∉ ({x, y} : Finset (Fin m)) :=
          Finset.exists_mem_notMem_of_card_lt_card (Finset.card_le_two.trans_lt (by omega))
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        obtain ⟨-, -, -, hxy', -, -⟩ := ne_of_mem_orientation hQ hi'
        have hu' : u = {x, y, w} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            exacts [hsubu (by simp), hsubu (by simp), hwu]
          · rw [hu.1, Finset.card_eq_three.2 ⟨x, y, w, hxy', Ne.symm hw.1, Ne.symm hw.2, rfl⟩]
        subst hu'
        have hc : ({p, x, y, w} : Finset (Fin m)).card = 4 := by
          rw [Finset.card_insert_of_notMem hu.2.1, hu.1]
        rcases mem_orientation_or hQ hc hu.2.2 with h | h
        · refine ⟨t, ht, ?_⟩
          rw [image_corners _ i, eq_of_mem_orientation hQ hi' h]
        · obtain ⟨t', ht', j, hj⟩ := mem_sideDarts.1 (hcon (x, y)
            (mem_sideDarts.2 ⟨t, ht, i, rfl⟩) (hdart.2 ⟨w, h⟩))
          refine ⟨t', ht', ?_⟩
          obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hj
          have h' := mem_orientation_corners hQ hpos (hR'.1 ht') j
          dsimp only [Prod.swap_prod_mk] at e1 e2
          rw [e1, e2] at h'
          rw [image_corners _ j, e1, e2, eq_of_mem_orientation hQ h' h, Finset.insert_comm])
    exact ht₁' (hinj (hR'.1 ht) ht₁ he ▸ ht)
  · -- the count
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨⟨w, hw⟩, hfr⟩ := (hfree d.1 d.2).1 (Or.inl hd)
    have key := ncard_link_vertices_add_triangles hL hQ hw hfr
    have hV : {x : Fin m | x ≠ p ∧ ({p, x} : Finset (Fin m)) ∈ L.faces} =
        (cornerVerts corners R : Set (Fin m)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, cornerVerts, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, hxL⟩
        obtain ⟨v, w, h⟩ := exists_mem_orientation_of_vertex hL hQ hxL (Ne.symm hx)
        obtain ⟨t, ht, i, hi⟩ := mem_sideDarts.1 (hdart.2 ⟨w, h⟩)
        exact ⟨t, ht, i, (Prod.ext_iff.1 hi).1⟩
      · rintro ⟨t, ht, i, rfl⟩
        have h := mem_orientation_corners hQ hpos ht i
        exact ⟨(ne_of_mem_orientation hQ h).1.symm,
          mem_faces_of_subset_orientation hQ h (by simp) (by simp [Finset.subset_iff])⟩
    have hT : {t : Finset (Fin m) | t.card = 3 ∧ p ∉ t ∧ insert p t ∈ L.faces} =
        ((R.image fun t => Finset.univ.image (corners t) : Finset (Finset (Fin m))) :
          Set (Finset (Fin m))) := by
      ext s
      simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨fun hs => hsome s hs, fun ⟨t, ht, he⟩ => he ▸ htri t ht⟩
    have hE : {e : Finset (Fin m) | e.card = 2 ∧ p ∉ e ∧ insert p e ∈ L.faces} =
        (((sideEdges corners R).image Sym2.toFinset : Finset (Finset (Fin m))) :
          Set (Finset (Fin m))) := by
      ext e
      simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        sideEdges]
      constructor
      · rintro ⟨he, hpe, heL⟩
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 he
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpe
        rcases exists_mem_orientation_of_edge hL hQ heL hpe.1 hpe.2 hxy with h | h
        · exact ⟨_, ⟨(x, y), hdart.2 h, rfl⟩, by ext; simp; tauto⟩
        · exact ⟨_, ⟨(y, x), hdart.2 h, rfl⟩, by ext; simp⟩
      · rintro ⟨_, ⟨⟨x, y⟩, hd, rfl⟩, rfl⟩
        obtain ⟨w, h⟩ := hdart.1 hd
        obtain ⟨hpx, hpy, -, hxy, -, -⟩ := ne_of_mem_orientation hQ h
        have hs : (s(y, x)).toFinset = {x, y} := by ext; simp; tauto
        rw [hs]
        exact ⟨Finset.card_pair hxy, by simp [hpx, hpy],
          mem_faces_of_subset_orientation hQ h (by simp) (by simp [Finset.subset_iff])⟩
    have hsym : Function.Injective (Sym2.toFinset : Sym2 (Fin m) → Finset (Fin m)) := fun z z' h =>
      Sym2.ext fun x => by rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, h]
    rwa [hV, hT, hE, Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset,
      Finset.card_image_of_injOn hinj, Finset.card_image_of_injective _ hsym] at key

end Link

section Fan

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : DiscClosure K P v) {U : Type}
  (f : Fin n → U)

/-- The sides opposite the vertex of `d` of `k` cells around it along the rotation, from `d`
on. -/
def fanSides (d : K.Dart) (k : ℕ) : List (U × U) :=
  (List.range k).map fun i => (f ((⇑S.rot)^[i] d).1.2, f ((⇑S.rot)^[i + 1] d).1.2)

/-- At a triangle the rotation leads to the third vertex. -/
theorem rot_apply_snd {d : K.Dart} {t : K.OrdTriangle} (h : S.face d = Sum.inl t) :
    (S.rot d).1.2 = ((S.rot⁻¹ * Dart.flip K) d).1.2 := by
  classical
  obtain ⟨i, rfl⟩ := exists_side_eq_of_face S h
  set b := decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)
  have hflip : S.rot (t.side b i) = Dart.flip K (t.side b (i + 2)) := by
    have h3 : (S.rot⁻¹ * Dart.flip K) (t.side b (i + 2)) = t.side b i := by
      rw [S.next_side, add_assoc, show (2 + 1 : Fin 3) = 0 from rfl, add_zero]
    rw [← h3]
    simp
  rw [hflip]
  have h4 := next_dart_fst S (t.side b (i + 1))
  rw [S.next_side, show i + 1 + 1 = i + 2 by rw [add_assoc]; rfl] at h4
  rw [S.next_side]
  exact h4

theorem minimalPeriod_rot_pos (d : K.Dart) : 0 < minimalPeriod (⇑S.rot) d :=
  minimalPeriod_pos_of_mem_periodicPts
    (mk_mem_periodicPts (orderOf_pos S.rot) (by
      rw [IsPeriodicPt, IsFixedPt, Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
      rfl))

/-- The darts at a vertex are the turns of one of them. -/
theorem fst_eq_iff_exists_iterate (d d' : K.Dart) :
    d'.1.1 = d.1.1 ↔ ∃ i < minimalPeriod (⇑S.rot) d, (⇑S.rot)^[i] d = d' := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := ((S.vert_eq_iff d d').1 h.symm).exists_nat_pow_eq
    exact ⟨i % minimalPeriod (⇑S.rot) d, Nat.mod_lt _ (minimalPeriod_rot_pos S d),
      by rw [iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hi]⟩
  · rintro ⟨i, -, rfl⟩
    exact ((S.vert_eq_iff d _).2 ⟨i, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩).symm

theorem fst_iterate_rot (d : K.Dart) (i : ℕ) : ((⇑S.rot)^[i] d).1.1 = d.1.1 :=
  ((S.vert_eq_iff d _).2 ⟨i, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩).symm

/-- The cells around a vertex have different sides opposite it. -/
theorem eq_of_fanSide_fst_eq (hf : Function.Injective f) (d : K.Dart) {i j : ℕ}
    (hi : i < minimalPeriod (⇑S.rot) d) (hj : j < minimalPeriod (⇑S.rot) d)
    (h : f ((⇑S.rot)^[i] d).1.2 = f ((⇑S.rot)^[j] d).1.2) : i = j :=
  (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).1
    (Subtype.ext (Prod.ext ((fst_iterate_rot S d i).trans (fst_iterate_rot S d j).symm) (hf h)))

theorem nodup_fanSides (hf : Function.Injective f) (d : K.Dart) {k : ℕ}
    (hk : k ≤ minimalPeriod (⇑S.rot) d) : (fanSides S f d k).Nodup :=
  List.nodup_range.map_on fun _ hi _ hj h => eq_of_fanSide_fst_eq S f hf d
    ((List.mem_range.1 hi).trans_le hk) ((List.mem_range.1 hj).trans_le hk)
    (Prod.ext_iff.1 h).1

variable {S f}

/-- The disc has one side at each of its vertices, and the other cells there are triangles. -/
theorem exists_face_inl_of_disc {δ d : K.Dart} {j : ι} (hδ : S.face δ = Sum.inr j)
    (h : d.1.1 = δ.1.1) (hne : d ≠ δ) : ∃ t, S.face d = Sum.inl t := by
  cases hd : S.face d with
  | inl t => exact ⟨t, rfl⟩
  | inr j' => exact absurd (S.disc_vertex_inj d δ j' j hd hδ h) hne

/-- A side of a disc is not alone at its vertex. -/
theorem rot_ne_self_of_disc {δ : K.Dart} {j : ι} (hδ : S.face δ = Sum.inr j) : S.rot δ ≠ δ := by
  intro h
  obtain ⟨t, ht⟩ := S.disc_opposite δ j hδ
  have e : (S.rot⁻¹ * Dart.flip K) δ.swap = δ := by
    have : Dart.flip K δ.swap = δ := Dart.swap_swap δ
    rw [Equiv.Perm.mul_apply, this, Equiv.Perm.inv_eq_iff_eq]
    exact h.symm
  have := (S.face_eq_iff δ.swap δ).2 ⟨1, by rw [zpow_one, e]⟩
  rw [ht, hδ] at this
  exact Sum.inl_ne_inr this

theorem two_le_minimalPeriod_of_disc {δ : K.Dart} {j : ι} (hδ : S.face δ = Sum.inr j) :
    2 ≤ minimalPeriod (⇑S.rot) δ := by
  have h0 := minimalPeriod_rot_pos S δ
  by_contra h
  refine rot_ne_self_of_disc hδ ?_
  simpa [show minimalPeriod (⇑S.rot) δ = 1 by omega] using
    iterate_minimalPeriod (f := ⇑S.rot) (x := δ)

/-- The sides opposite a vertex of a circle, from the previous to the next vertex of the
circle. -/
theorem mem_fanSides_disc_iff {δ : K.Dart} {j : ι} (hδ : S.face δ = Sum.inr j) {x y : U} :
    (x, y) ∈ fanSides S f (S.rot δ) (minimalPeriod (⇑S.rot) δ - 1) ↔
      ∃ d : K.Dart, (∃ t, S.face d = Sum.inl t) ∧ d.1.1 = δ.1.1 ∧ f d.1.2 = x ∧
        f ((S.rot⁻¹ * Dart.flip K) d).1.2 = y := by
  simp only [fanSides, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    rw [iterate_succ_apply' _ i]
    have hne : (⇑S.rot)^[i] (S.rot δ) ≠ δ := fun h => by
      have := (iterate_eq_iterate_iff_of_lt_minimalPeriod (f := ⇑S.rot) (x := δ)
        (m := i + 1) (n := 0) (by omega) (minimalPeriod_rot_pos S δ)).1
        (by rwa [iterate_succ_apply])
      omega
    have hfst : ((⇑S.rot)^[i] (S.rot δ)).1.1 = δ.1.1 := by
      rw [← iterate_succ_apply]
      exact fst_iterate_rot S δ (i + 1)
    obtain ⟨t, ht⟩ := exists_face_inl_of_disc hδ hfst hne
    exact ⟨_, ⟨t, ht⟩, hfst, rfl, congrArg f (rot_apply_snd S ht).symm⟩
  · rintro ⟨d, ⟨t, ht⟩, hd, rfl, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (fst_eq_iff_exists_iterate S δ d).1 hd
    rcases i with - | i
    · simp only [iterate_zero, id_eq, hδ] at ht
      cases ht
    · refine ⟨i, by omega, Prod.ext rfl ?_⟩
      rw [iterate_succ_apply' _ i, ← iterate_succ_apply]
      exact congrArg f (rot_apply_snd S ht)

/-- The sides opposite a vertex off the circles, around it. -/
theorem mem_fanSides_iff {d₀ : K.Dart}
    (hoff : ∀ d j, d.1.1 = d₀.1.1 → S.face d ≠ Sum.inr j) {x y : U} :
    (x, y) ∈ fanSides S f d₀ (minimalPeriod (⇑S.rot) d₀) ↔
      ∃ d : K.Dart, (∃ t, S.face d = Sum.inl t) ∧ d.1.1 = d₀.1.1 ∧ f d.1.2 = x ∧
        f ((S.rot⁻¹ * Dart.flip K) d).1.2 = y := by
  have htri : ∀ d : K.Dart, d.1.1 = d₀.1.1 → ∃ t, S.face d = Sum.inl t := fun d hd => by
    cases hdf : S.face d with
    | inl t => exact ⟨t, rfl⟩
    | inr j => exact absurd hdf (hoff d j hd)
  simp only [fanSides, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    obtain ⟨t, ht⟩ := htri _ (fst_iterate_rot S d₀ i)
    rw [iterate_succ_apply']
    exact ⟨_, ⟨t, ht⟩, fst_iterate_rot S d₀ i, rfl, congrArg f (rot_apply_snd S ht).symm⟩
  · rintro ⟨d, ⟨t, ht⟩, hd, rfl, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (fst_eq_iff_exists_iterate S d₀ d).1 hd
    refine ⟨i, hi, Prod.ext rfl ?_⟩
    rw [iterate_succ_apply' _ i]
    exact congrArg f (rot_apply_snd S ht)

/-- The route around a vertex off the circles. -/
theorem exists_route_fanSides (d₀ : K.Dart) :
    ∃ γ : Route U (f d₀.1.2) (f d₀.1.2),
      γ.darts = fanSides S f d₀ (minimalPeriod (⇑S.rot) d₀) := by
  have h := Route.exists_route_iterate (⇑S.rot) (fun d : K.Dart => f d.1.2)
    (minimalPeriod (⇑S.rot) d₀) d₀
  rw [iterate_minimalPeriod] at h
  exact h

/-- The route at a vertex of a circle from the previous vertex of the circle to the next. -/
theorem exists_route_fanSides_disc {δ : K.Dart} {j : ι} (hδ : S.face δ = Sum.inr j)
    (hf : Function.Injective f) :
    ∃ γ : Route U (f (S.rot δ).1.2) (f δ.1.2), γ.verts.Nodup ∧
      γ.darts = fanSides S f (S.rot δ) (minimalPeriod (⇑S.rot) δ - 1) := by
  have h2 := two_le_minimalPeriod_of_disc hδ
  have h := Route.exists_route_iterate (⇑S.rot) (fun d : K.Dart => f d.1.2)
    (minimalPeriod (⇑S.rot) δ - 1) (S.rot δ)
  rw [← iterate_succ_apply, Nat.succ_eq_add_one, show minimalPeriod (⇑S.rot) δ - 1 + 1 =
    minimalPeriod (⇑S.rot) δ by omega, iterate_minimalPeriod] at h
  obtain ⟨γ, hγ⟩ := h
  refine ⟨γ, ?_, hγ⟩
  have hper : minimalPeriod (⇑S.rot) (S.rot δ) = minimalPeriod (⇑S.rot) δ :=
    minimalPeriod_apply (mk_mem_periodicPts (minimalPeriod_rot_pos S δ)
      (isPeriodicPt_minimalPeriod _ _))
  have hv : γ.verts = (List.range (minimalPeriod (⇑S.rot) δ)).map
      fun i => f ((⇑S.rot)^[i] (S.rot δ)).1.2 := by
    rw [γ.verts_eq, hγ, show minimalPeriod (⇑S.rot) δ = minimalPeriod (⇑S.rot) δ - 1 + 1 by omega,
      List.range_succ_eq_map]
    simp [Function.comp_def]
  rw [hv]
  exact List.nodup_range.map_on fun a ha b hb => eq_of_fanSide_fst_eq S f hf _
    (hper.symm ▸ List.mem_range.1 ha) (hper.symm ▸ List.mem_range.1 hb)

end Fan

section Cobordism

variable {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v}
  {S' : DiscClosure K' P' v'} {L : PreAbstractSimplicialComplex (Fin m)}
  {Q : Set (Fin 4 → Fin m)} (W : RelativeComplex S S' L Q)

include W in
/-- The side of a disc at a vertex of the source has the same image in the target, and so has
the previous one. -/
theorem exists_disc_target {δ : K.Dart} {j : ι} (hδ : S.face δ = Sum.inr j) :
    ∃ δ' : K'.Dart, S'.face δ' = Sum.inr j ∧ W.target δ'.1.1 = W.source δ.1.1 ∧
      W.target δ'.1.2 = W.source δ.1.2 ∧ W.target (S'.rot δ').1.2 = W.source (S.rot δ).1.2 := by
  set e := Dart.flip K (S.rot δ) with he
  have hflip : Dart.flip K e = S.rot δ := Dart.swap_swap _
  have hnext : (S.rot⁻¹ * Dart.flip K) e = δ := by
    rw [Equiv.Perm.mul_apply, hflip, Equiv.Perm.inv_eq_iff_eq]
  have hef : S.face e = Sum.inr j :=
    ((S.face_eq_iff e δ).2 ⟨1, by rw [zpow_one, hnext]⟩).trans hδ
  obtain ⟨δ', hδ', h1, h2⟩ := W.exists_side_target
    ((StringNet.mem_walk_base_iff S.toMap S.base.2 (Sum.inr j) δ).2 hδ)
  obtain ⟨e', he', h3, h4⟩ := W.exists_side_target
    ((StringNet.mem_walk_base_iff S.toMap S.base.2 (Sum.inr j) e).2 hef)
  replace hδ' : S'.face δ' = Sum.inr j :=
    (StringNet.mem_walk_base_iff S'.toMap S'.base.2 (Sum.inr j) δ').1 hδ'
  replace he' : S'.face e' = Sum.inr j :=
    (StringNet.mem_walk_base_iff S'.toMap S'.base.2 (Sum.inr j) e').1 he'
  refine ⟨δ', hδ', h1, h2, ?_⟩
  have hfst : (S.rot δ).1.1 = δ.1.1 := fst_iterate_rot S δ 1
  have hvert : ((S'.rot⁻¹ * Dart.flip K') e').1.1 = δ'.1.1 := by
    rw [next_dart_fst]
    exact W.target_strictMono.injective (h4.trans ((congrArg W.source hfst).trans h1.symm))
  have hnext' : (S'.rot⁻¹ * Dart.flip K') e' = δ' :=
    S'.disc_vertex_inj _ _ j j
      (((S'.face_eq_iff e' _).2 ⟨1, by rw [zpow_one]⟩).symm.trans he') hδ' hvert
  have : S'.rot δ' = Dart.flip K' e' := by rw [← hnext']; simp
  rw [this]
  exact h3

include W in
/-- A common vertex of the two surfaces is on a circle. -/
theorem exists_disc_of_source_eq_target {x : Fin n} {y : Fin n'}
    (h : W.source x = W.target y) : ∃ (d : K.Dart) (j : ι), S.face d = Sum.inr j ∧ d.1.1 = x := by
  classical
  obtain ⟨j, d, hd, hsub⟩ := W.common_faces {x} (S.singleton_mem_faces x) {y}
    (S'.singleton_mem_faces y) (by simp [h])
  replace hd : S.face d = Sum.inr j :=
    (StringNet.mem_walk_base_iff S.toMap S.base.2 (Sum.inr j) d).1 hd
  rcases Finset.mem_insert.1 (hsub (Finset.mem_singleton_self x)) with h | h
  · exact ⟨d, j, hd, h.symm⟩
  · exact ⟨(S.rot⁻¹ * Dart.flip K) d, j,
      ((S.face_eq_iff d _).2 ⟨1, by rw [zpow_one]⟩).symm.trans hd,
      (next_dart_fst S d).trans (Finset.mem_singleton.1 h).symm⟩

variable {T : Type*} {R : Finset T} {corners : T → Fin 3 → Fin m} {p : Fin m}
  (hinj : Set.InjOn (fun t => Finset.univ.image (corners t)) R)

include W hinj in
/-- **The link at a vertex of a circle** is a disc between the routes along the fans of the two
surfaces from the previous to the next vertex of the circle. -/
theorem exists_isDiscLink_of_disc {δ : K.Dart} {j : ι} (hδ : S.face δ = Sum.inr j)
    (hp : W.source δ.1.1 = p)
    (hpos : ∀ t ∈ R, ![p, corners t 0, corners t 1, corners t 2] ∈ Q)
    (hall : ∀ x y z, ![p, x, y, z] ∈ Q → ∃ t ∈ R, Finset.univ.image (corners t) = {x, y, z}) :
    ∃ (δ' : K'.Dart) (γ γ' : Route (Fin m) (W.source (S.rot δ).1.2) (W.source δ.1.2)),
      S'.face δ' = Sum.inr j ∧ W.target δ'.1.1 = p ∧
      γ.darts = fanSides S W.source (S.rot δ) (minimalPeriod (⇑S.rot) δ - 1) ∧
      γ'.darts = fanSides S' W.target (S'.rot δ') (minimalPeriod (⇑S'.rot) δ' - 1) ∧
      IsDiscLink corners R γ γ' := by
  obtain ⟨δ', hδ', h1, h2, h3⟩ := exists_disc_target W hδ
  obtain ⟨γ, -, hγ⟩ := exists_route_fanSides_disc hδ W.source_strictMono.injective
  have hγ' := exists_route_fanSides_disc hδ' W.target_strictMono.injective
  rw [h2, h3] at hγ'
  obtain ⟨γ', hsimple, hγ'⟩ := hγ'
  refine ⟨δ', γ, γ', hδ', h1.trans hp, hγ, hγ', isDiscLink_of_link W.isOrientation W.isManifold
    hpos hinj hall (fun x y => ?_) ?_ hsimple ?_⟩
  · rw [hγ, hγ', mem_fanSides_disc_iff hδ, mem_fanSides_disc_iff hδ', free_linkSide_iff W]
    refine or_congr (exists_congr fun d => ?_) (exists_congr fun d => ?_)
    · exact and_congr_right fun _ => and_congr
        ⟨fun h => by rw [h, hp], fun h => W.source_strictMono.injective (h.trans hp.symm)⟩ Iff.rfl
    · exact and_congr_right fun _ => and_congr
        ⟨fun h => by rw [h, h1, hp],
          fun h => W.target_strictMono.injective (h.trans (h1.trans hp).symm)⟩ and_comm
  · rw [List.nodup_append]
    refine ⟨hγ ▸ nodup_fanSides S _ W.source_strictMono.injective _ ?_,
      (hγ' ▸ nodup_fanSides S' _ W.target_strictMono.injective _ ?_ :
        γ'.darts.Nodup).map Prod.swap_injective, ?_⟩
    · rw [minimalPeriod_apply (mk_mem_periodicPts (minimalPeriod_rot_pos S δ)
        (isPeriodicPt_minimalPeriod _ _))]
      omega
    · rw [minimalPeriod_apply (mk_mem_periodicPts (minimalPeriod_rot_pos S' δ')
        (isPeriodicPt_minimalPeriod _ _))]
      omega
    · rintro ⟨x, y⟩ hxy _ hyx rfl
      rw [List.mem_map] at hyx
      obtain ⟨⟨a, b⟩, hab, he⟩ := hyx
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      rw [hγ, mem_fanSides_disc_iff hδ] at hxy
      rw [hγ', mem_fanSides_disc_iff hδ'] at hab
      obtain ⟨d, ⟨t, ht⟩, hd, e1, e2⟩ := hxy
      obtain ⟨d', ⟨t', ht'⟩, hd', e1', e2'⟩ := hab
      exact not_source_eq_target_side W ht ht'
        ⟨by rw [hd, hd', h1], e1.trans e2'.symm, e2.trans e1'.symm⟩
  · rw [hγ]
    have := two_le_minimalPeriod_of_disc hδ
    simp [fanSides]
    omega

include W hinj in
/-- **The link at a vertex of the first surface off the second** is a disc bounded by the closed
route around the fan. -/
theorem exists_isDiscLink_source {d₀ : K.Dart} (hp : W.source d₀.1.1 = p)
    (hoff : p ∉ Set.range W.target)
    (hpos : ∀ t ∈ R, ![p, corners t 0, corners t 1, corners t 2] ∈ Q)
    (hall : ∀ x y z, ![p, x, y, z] ∈ Q → ∃ t ∈ R, Finset.univ.image (corners t) = {x, y, z}) :
    ∃ γ : Route (Fin m) (W.source d₀.1.2) (W.source d₀.1.2),
      γ.darts = fanSides S W.source d₀ (minimalPeriod (⇑S.rot) d₀) ∧
      IsDiscLink corners R γ (Route.nil _) := by
  obtain ⟨γ, hγ⟩ := exists_route_fanSides (S := S) (f := W.source) d₀
  have hdisc : ∀ d j, d.1.1 = d₀.1.1 → S.face d ≠ Sum.inr j := fun d j hd hdf => by
    obtain ⟨δ', -, h1, -⟩ := exists_disc_target W hdf
    exact hoff ⟨_, h1.trans ((congrArg W.source hd).trans hp)⟩
  refine ⟨γ, hγ, isDiscLink_of_link W.isOrientation W.isManifold hpos hinj hall (fun x y => ?_)
    ?_ (List.nodup_singleton _) ?_⟩
  · rw [hγ, mem_fanSides_iff hdisc, free_linkSide_iff W]
    simp only [Route.darts, List.not_mem_nil, or_false]
    rw [or_iff_left (fun ⟨d, _, h, _⟩ => hoff ⟨_, h⟩)]
    exact exists_congr fun d => and_congr_right fun _ => and_congr
      ⟨fun h => by rw [h, hp], fun h => W.source_strictMono.injective (h.trans hp.symm)⟩ Iff.rfl
  · rw [hγ]
    simpa [Route.darts] using nodup_fanSides S _ W.source_strictMono.injective d₀ le_rfl
  · rw [hγ]
    have := minimalPeriod_rot_pos S d₀
    simp [fanSides]
    omega

end Cobordism

end ShortProofs.TuraevViroExtended

end
