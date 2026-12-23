/-
The factors of the cells around a vertex of one of the surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.LinkSweep
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarSplit

/-!
# The factors of the edges at a vertex of an end

The fan of a vertex `q` of a surface, read in the manifold, is a route in the link: its vertices
are the other ends of the edges of the surface at `q`, its edges the sides opposite `q` of the
triangles there.  The factors of the edges at a vertex of the manifold are the dimensions off the
first route times the square roots on it, divided by the square roots on the second.

## Main definitions

* `ShortProofs.TuraevViroExtended.IsFanRoute`: the route along the fan of a vertex.

## Main results

* `IsFanRoute.mem_verts_iff`, `IsFanRoute.mem_edges_iff`: its vertices and edges.
* `isFanRoute_of_disc`, `isFanRoute_of_off`: the routes that `fanSides` gives.
* `prod_cellFactor_mul`: the factors of the edges against those of the two routes.
* `sweepWeight_eq_of_nodup`, `sweepWeight_eq_of_closed`: the weights of sweeps.
-/

universe w v u uJ uI uT

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex Function
open TuraevViro (DiscClosure)
open TuraevViro.RelativeComplex (cellFactor)

section Fan

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : DiscClosure K P v) {U : Type}
  (f : Fin n → U) (q : Fin n)

/-- A route runs along the fan of the vertex `q`: its darts are the sides opposite `q` of the
triangles at `q`, read along the rotation. -/
structure IsFanRoute {a b : U} (γ : Route U a b) : Prop where
  ne_nil : γ.darts ≠ []
  mem_darts_iff : ∀ x y, (x, y) ∈ γ.darts ↔ ∃ d : K.Dart, (∃ t, S.face d = Sum.inl t) ∧
    d.1.1 = q ∧ f d.1.2 = x ∧ f ((S.rot⁻¹ * Dart.flip K) d).1.2 = y

variable {S f q}

/-- The route that `fanSides` gives at a vertex of a circle. -/
theorem isFanRoute_of_disc {δ : K.Dart} {j : ι} (hδ : S.face δ = Sum.inr j) (hq : δ.1.1 = q)
    {a b : U} {γ : Route U a b}
    (hγ : γ.darts = fanSides S f (S.rot δ) (minimalPeriod (⇑S.rot) δ - 1)) :
    IsFanRoute S f q γ where
  ne_nil := by
    have := two_le_minimalPeriod_of_disc hδ
    rw [hγ]
    simp [fanSides]
    omega
  mem_darts_iff x y := by rw [hγ, mem_fanSides_disc_iff hδ, hq]

/-- The route that `fanSides` gives at a vertex off the circles. -/
theorem isFanRoute_of_off {d₀ : K.Dart} (hoff : ∀ d j, d.1.1 = d₀.1.1 → S.face d ≠ Sum.inr j)
    (hq : d₀.1.1 = q) {a b : U} {γ : Route U a b}
    (hγ : γ.darts = fanSides S f d₀ (minimalPeriod (⇑S.rot) d₀)) :
    IsFanRoute S f q γ where
  ne_nil := by
    have := minimalPeriod_rot_pos S d₀
    rw [hγ]
    simp [fanSides]
    omega
  mem_darts_iff x y := by rw [hγ, mem_fanSides_iff hoff, hq]

variable {a b : U} {γ : Route U a b}

/-- The vertices of a route with the darts of a fan are the ends of the edges at the vertex. -/
theorem IsFanRoute.mem_verts_iff (h : IsFanRoute S f q γ) {u : U} :
    u ∈ γ.verts ↔ ∃ d : K.Dart, d.1.1 = q ∧ f d.1.2 = u := by
  constructor
  · intro hu
    obtain ⟨d', hd', hd'u⟩ : ∃ d' ∈ γ.darts, d'.1 = u ∨ d'.2 = u := by
      rw [Route.verts_eq] at hu
      rcases List.mem_cons.1 hu with rfl | hu
      · cases γ with
        | nil => exact absurd rfl h.ne_nil
        | cons v γ => exact ⟨_, List.mem_cons_self, Or.inl rfl⟩
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hu
        exact ⟨d, hd, Or.inr rfl⟩
    obtain ⟨x, y⟩ := d'
    obtain ⟨d, ⟨t, ht⟩, hd, rfl, rfl⟩ := (h.mem_darts_iff x y).1 hd'
    rcases hd'u with rfl | rfl
    · exact ⟨d, hd, rfl⟩
    · exact ⟨S.rot d, ((fst_iterate_rot S d 1).trans hd), congrArg f (rot_apply_snd S ht)⟩
  · rintro ⟨d, hd, rfl⟩
    cases hdf : S.face d with
    | inl t =>
      exact (Route.mem_verts_of_mem_darts ((h.mem_darts_iff _ _).2 ⟨d, ⟨t, hdf⟩, hd, rfl, rfl⟩)).1
    | inr j =>
      have hfst : (S.rot⁻¹ d).1.1 = d.1.1 := by
        refine ((S.vert_eq_iff _ d).2 ⟨1, ?_⟩)
        simp
      have hne : S.rot⁻¹ d ≠ d := fun e => rot_ne_self_of_disc hdf (by
        conv_lhs => rw [← e]
        exact Equiv.apply_symm_apply _ _)
      obtain ⟨t, ht⟩ := exists_face_inl_of_disc hdf hfst hne
      have h2 := rot_apply_snd S ht
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h2
      refine (Route.mem_verts_of_mem_darts
        ((h.mem_darts_iff _ _).2 ⟨_, ⟨t, ht⟩, hfst.trans hd, rfl, ?_⟩)).2
      exact congrArg f h2.symm

/-- The edges of a route with the darts of a fan are the sides opposite the vertex of the
triangles there. -/
theorem IsFanRoute.mem_edges_iff (h : IsFanRoute S f q γ) {u v' : U} :
    s(u, v') ∈ γ.edges ↔ ∃ x y, q ≠ x ∧ q ≠ y ∧ x ≠ y ∧ {q, x, y} ∈ K.faces ∧
      f x = u ∧ f y = v' := by
  classical
  constructor
  · intro huv
    obtain ⟨⟨c, e⟩, hd, he⟩ := Route.exists_dart_of_mem_edges huv
    obtain ⟨d, ⟨t, ht⟩, rfl, rfl, rfl⟩ := (h.mem_darts_iff c e).1 hd
    obtain ⟨hf, hc⟩ := fanVertices_mem S ht
    generalize ((S.rot⁻¹ * Dart.flip K) d).1.2 = y at hf hc he
    have h3 : d.1.1 ≠ y ∧ d.1.2 ≠ y := by
      have h2 : ∀ {A B : Fin n}, ({A, B} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      constructor
      · intro e
        have hs : ({d.1.1, d.1.2, y} : Finset (Fin n)) = {d.1.1, d.1.2} := by
          rw [← e]; ext z; simp; tauto
        rw [hs] at hc
        have := h2 (A := d.1.1) (B := d.1.2)
        omega
      · intro e
        have hs : ({d.1.1, d.1.2, y} : Finset (Fin n)) = {d.1.1, d.1.2} := by
          rw [← e]; ext z; simp
        rw [hs] at hc
        have := h2 (A := d.1.1) (B := d.1.2)
        omega
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨y, d.1.2, h3.1, d.2.1, h3.2.symm,
        by rwa [Finset.pair_comm y], rfl, rfl⟩
    · exact ⟨d.1.2, y, d.2.1, h3.1, h3.2, hf, rfl, rfl⟩
  · rintro ⟨x, y, hx, hy, hxy, hf, rfl, rfl⟩
    obtain ⟨t, ht⟩ := exists_ordTriangle hf
      (Finset.card_eq_three.2 ⟨_, _, _, hx, hy, hxy, rfl⟩)
    obtain ⟨d, hd, hdt⟩ := exists_fanDart S t (x := q) (by rw [ht]; simp)
    have hv := fanVertices S hdt
    obtain ⟨-, hc⟩ := fanVertices_mem S hdt
    rw [ht, hd] at hv
    rw [hd] at hc
    have hmem := Route.mk_mem_edges ((h.mem_darts_iff _ _).2 ⟨d, ⟨t, hdt⟩, hd, rfl, rfl⟩)
    dsimp only at hmem
    generalize ((S.rot⁻¹ * Dart.flip K) d).1.2 = y' at hv hc hmem
    generalize d.1.2 = x' at hv hc hmem
    have h1 : x' = x ∨ x' = y := by
      have h1 : x' ∈ ({q, x, y} : Finset (Fin n)) := hv ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      refine h1.resolve_left fun e => ?_
      subst e
      rw [Finset.insert_idem] at hc
      have := Finset.card_le_two (a := x') (b := y')
      omega
    have h2 : y' = x ∨ y' = y := by
      have h2 : y' ∈ ({q, x, y} : Finset (Fin n)) := hv ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      refine h2.resolve_left fun e => ?_
      subst e
      rw [Finset.pair_comm x' y', Finset.insert_idem] at hc
      have := Finset.card_le_two (a := y') (b := x')
      omega
    have hne : x' ≠ y' := by
      rintro rfl
      rw [Finset.pair_eq_singleton] at hc
      have := Finset.card_le_two (a := q) (b := x')
      omega
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd rfl hne
    · rwa [Sym2.eq_swap]
    · exact hmem
    · exact absurd rfl hne

/-- The image of an edge at the vertex, as a pair of vertices of the manifold. -/
theorem mem_range_edgePair_iff (hf : Injective f) {u : U} :
    s(f q, u) ∈ Set.range (fun e : K.OrdEdge => s(f e.1.1, f e.1.2)) ↔
      ∃ d : K.Dart, d.1.1 = q ∧ f d.1.2 = u := by
  constructor
  · rintro ⟨e, he⟩
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨e.1, e.2.1.ne, e.2.2⟩, hf h1, h2⟩
    · exact ⟨Dart.swap ⟨e.1, e.2.1.ne, e.2.2⟩, hf h2, h1⟩
  · rintro ⟨d, rfl, rfl⟩
    refine ⟨Dart.edge d, ?_⟩
    by_cases hlt : d.1.1 < d.1.2
    · simp [Dart.edge, hlt]
    · simp [Dart.edge, Dart.swap, hlt]

end Fan

section Factors

variable {k : Type w} [Field k]

/-- A vertex off a surface is the first end of no edge of it. -/
theorem not_mem_range_edgePair {m n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {f : Fin n → Fin m} {p u : Fin m} (hp : p ∉ Set.range f) :
    s(p, u) ∉ Set.range fun e : K.OrdEdge => s(f e.1.1, f e.1.2) := by
  rintro ⟨e, he⟩
  rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨-, h2⟩
  exacts [hp ⟨_, h1⟩, hp ⟨_, h2⟩]

/-- Factors of cells times square roots on the second set are dimensions off the first set times
square roots on it. -/
theorem prod_cellFactor_mul {U : Type} [DecidableEq U] {V A B : Finset U} (hA : A ⊆ V)
    (hB : B ⊆ V) (d r : U → k) (hr : ∀ u, r u * r u = d u) :
    (∏ u ∈ V, cellFactor k (u ∈ A) (u ∈ B) (d u) (r u)) * ∏ u ∈ B, r u =
      (∏ u ∈ V \ A, d u) * ∏ u ∈ A, r u := by
  classical
  calc (∏ u ∈ V, cellFactor k (u ∈ A) (u ∈ B) (d u) (r u)) * ∏ u ∈ B, r u
      = ∏ u ∈ V, cellFactor k (u ∈ A) (u ∈ B) (d u) (r u) * (if u ∈ B then r u else 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.inter_eq_right.2 hB]
    _ = ∏ u ∈ V, if u ∈ A then r u else d u := by
        refine Finset.prod_congr rfl fun u _ => ?_
        by_cases h₁ : u ∈ A <;> by_cases h₂ : u ∈ B <;> simp [cellFactor, h₁, h₂, hr]
    _ = _ := by
        rw [← Finset.prod_sdiff hA]
        congr 1
        · exact Finset.prod_congr rfl fun u hu => if_neg (Finset.mem_sdiff.1 hu).2
        · exact Finset.prod_congr rfl fun u hu => if_pos hu

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {U : Type} [DecidableEq U] {J : Type uJ} [Fintype J] {I : Type uI} [Fintype I] [DecidableEq I]
  {T : Type uT} {D : LinkData k C U J I T} {a b : U}

/-- The weight of a sweep, with the cells of the route split off. -/
theorem sweepWeight_eq (γ : Route U a b) (R : Finset T) (g : (U → J) × (Sym2 U → I)) :
    D.sweepWeight γ R g = (∏ t ∈ R, D.weight t g) *
      ((∏ u ∈ D.scopeVerts γ R \ γ.verts.toFinset, D.dim (g.1 u)) *
        ∏ u ∈ γ.verts.toFinset, D.dim (g.1 u) ^ (1 - (γ.verts.count u : ℤ))) := by
  rw [LinkData.sweepWeight, ← Finset.prod_sdiff (s₁ := γ.verts.toFinset)
    (s₂ := D.scopeVerts γ R) Finset.subset_union_left]
  congr 2
  refine Finset.prod_congr rfl fun u hu => ?_
  rw [List.count_eq_zero.2 fun h => (Finset.mem_sdiff.1 hu).2 (List.mem_toFinset.2 h)]
  simp

/-- The weight of a sweep of a simple route. -/
theorem sweepWeight_eq_of_nodup {γ : Route U a b} (hγ : γ.verts.Nodup) (R : Finset T)
    (g : (U → J) × (Sym2 U → I)) :
    D.sweepWeight γ R g = (∏ t ∈ R, D.weight t g) *
      ∏ u ∈ D.scopeVerts γ R \ γ.verts.toFinset, D.dim (g.1 u) := by
  rw [sweepWeight_eq, Finset.prod_eq_one (s := γ.verts.toFinset) fun u hu => ?_, mul_one]
  rw [List.count_eq_one_of_mem hγ (List.mem_toFinset.1 hu)]
  simp

/-- The weight of a sweep of a closed route that passes every vertex but its head once. -/
theorem sweepWeight_eq_of_closed {γ₀ : Route U b a} (hγ : γ₀.verts.Nodup) (R : Finset T)
    (g : (U → J) × (Sym2 U → I)) :
    D.sweepWeight (Route.cons a γ₀) R g = (∏ t ∈ R, D.weight t g) *
      ((∏ u ∈ D.scopeVerts (Route.cons a γ₀) R \ γ₀.verts.toFinset, D.dim (g.1 u)) *
        (D.dim (g.1 a))⁻¹) := by
  have ha : a ∈ γ₀.verts := γ₀.last_mem
  have hv : (Route.cons a γ₀).verts.toFinset = γ₀.verts.toFinset := by
    simp [Route.verts, Finset.insert_eq_of_mem (List.mem_toFinset.2 ha)]
  rw [sweepWeight_eq, hv, Finset.prod_eq_single a (fun u hu hne => ?_)
    (fun h => absurd (List.mem_toFinset.2 ha) h)]
  · rw [Route.verts, List.count_cons_self, List.count_eq_one_of_mem hγ ha]
    simp
  · rw [Route.verts, List.count_cons_of_ne hne.symm,
      List.count_eq_one_of_mem hγ (List.mem_toFinset.1 hu)]
    simp

end Factors

end ShortProofs.TuraevViroExtended
