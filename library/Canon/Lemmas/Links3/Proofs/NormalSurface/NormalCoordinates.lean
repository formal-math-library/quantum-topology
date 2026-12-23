import Canon.Lemmas.Links3.Proofs.NormalSurface.NormalCone
import Canon.Lemmas.Links3.Proofs.NormalSurface.TriangulationGluing
import Canon.NormalSurfaces.Counting
import Canon.Other.Proofs.Lemmas.Manifold.NormalSurface.Slide

/-!
# Normal coordinates in a triangulated 3-manifold and in its gluing

The official matching equations and normal coordinates belong to a gluing of tetrahedra, with an
entry for each tetrahedron and each of seven numbered disc types; those of `Canon.Triangulation`
belong to a triangulation, with an entry for each set of vertices that a disc may cut off.  A
triangulated 3-manifold is the space of a gluing of its tetrahedra
(`Published3.Links.TriangulationGluing.gluing`), and there the two notions agree.

## Main results

* `Published3.Links.NormalCoordinates.satisfiesMatching_iff`: the matching equations agree.
* `Published3.Links.NormalCoordinates.isNormalSurfaceWithCoordinates_iff`: a normal surface of the
  triangulation with given coordinates is a properly embedded surface that has these coordinates in
  the gluing.
-/

open Set NormalSurface NormalSurfaces NormalSurfaces.IsPairingOf

noncomputable section

namespace Published3.Links.NormalCoordinates

open TriangulationGluing NormalCone
open Canon (IsTopologicalManifoldWithBoundary)

variable {M : Type*} [TopologicalSpace M] (T : Canon.Triangulation M)

/-- The disc types of the gluing of a triangulation, as sets of vertices that the discs cut off. -/
def typeEquiv : Fin T.numTetrahedra × Fin 7 ≃ T.NormalDiscType :=
  ((tetEquiv T).prodCongr (Equiv.refl (Fin 7))).trans (discTypeEquiv T)

/-- The tetrahedron of a disc type. -/
theorem tetrahedron_typeEquiv (t : Fin T.numTetrahedra) (k : Fin 7) :
    (typeEquiv T (t, k)).tetrahedron = tetraSet (corner T) t :=
  (tetraSet_corner T t).symm

/-- The vertices that a disc type cuts off are those at the corners on its marked side. -/
theorem part_typeEquiv (t : Fin T.numTetrahedra) (k : Fin 7) :
    (typeEquiv T (t, k)).part = (discSide k).image (corner T t) := by
  have key : ∀ k : Fin 7, (Finset.univ.filter fun r : Fin 4 => (r : ℕ) ∈ cutRanks k) =
      discSide k := by decide
  refine (discCut_eq_map (tetEquiv T t).2.2 k).trans ?_
  rw [key, Finset.map_eq_image]
  rfl

/-- The arcs at a corner of a face are counted alike. -/
theorem arcsAt_typeEquiv (v : T.NormalDiscType → ℕ) (t : Fin T.numTetrahedra) {a b : Fin 4}
    (hab : b ≠ a) :
    arcsAt (v ∘ typeEquiv T) t a b =
      T.arcCount v (tetraSet (corner T) t) (triangleSet (corner T) t a) (corner T t b) := by
  have hinj := corner_injective T t
  have hb : corner T t b ∈ triangleSet (corner T) t a := (mem_triangleSet _).2 ⟨b, hab, rfl⟩
  have key : ∀ (k : Fin 7) (a b : Fin 4), b ≠ a →
      ((discSide k ∩ Finset.univ.erase a = {b} ∨ Finset.univ.erase a \ discSide k = {b}) ↔
        (k = b.castLE (by norm_num) ∨ (4 ≤ k.val ∧ (a ∈ discSide k ↔ b ∈ discSide k)))) := by
    decide
  have h := (T.toTriangulationB (.refl M)).arcCount_discTypeEquiv (.refl M) v (tetEquiv T t)
    (triangleSet (corner T) t a) hb
  have hs : (tetEquiv T t).1 = tetraSet (corner T) t := (tetraSet_corner T t).symm
  refine Eq.trans ?_ (h.trans (congrArg (fun s => T.arcCount v s (triangleSet (corner T) t a)
    (corner T t b)) hs))
  have hcond : ∀ k : Fin 7, (discCut (tetEquiv T t).1 k ∩ triangleSet (corner T) t a =
      {corner T t b} ∨ triangleSet (corner T) t a \ discCut (tetEquiv T t).1 k = {corner T t b}) ↔
      (k = b.castLE (by norm_num) ∨ (4 ≤ k.val ∧ (a ∈ discSide k ↔ b ∈ discSide k))) := by
    intro k
    rw [← key k a b hab, show discCut (tetEquiv T t).1 k = (discSide k).image (corner T t) from
      part_typeEquiv T t k, triangleSet, ← Finset.image_inter _ _ hinj,
      ← Finset.image_sdiff _ _ hinj, ← Finset.image_singleton, (Finset.image_injective hinj).eq_iff,
      (Finset.image_injective hinj).eq_iff]
  let x : Fin 7 → ℕ := fun k => v (typeEquiv T (t, k))
  have hdisj : Disjoint ({b.castLE (by norm_num)} : Finset (Fin 7))
      (Finset.univ.filter fun k : Fin 7 => 4 ≤ k.val ∧ (a ∈ discSide k ↔ b ∈ discSide k)) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_filter]
    rintro ⟨-, h4, -⟩
    exact absurd b.isLt (not_lt.2 h4)
  refine Eq.trans ?_ (Finset.sum_congr rfl fun k _ => if_congr (hcond k) rfl rfl).symm
  show x (b.castLE (by norm_num)) + ∑ k : Fin 7 with 4 ≤ k.val ∧ (a ∈ discSide k ↔ b ∈ discSide k),
    x k = ∑ k : Fin 7, if k = b.castLE (by norm_num) ∨ (4 ≤ k.val ∧ (a ∈ discSide k ↔
      b ∈ discSide k)) then x k else 0
  rw [← Finset.sum_filter, Finset.filter_or, Finset.filter_eq', if_pos (Finset.mem_univ _),
    Finset.sum_union hdisj, Finset.sum_singleton]

variable {T}

/-- A triangle in a tetrahedron is one of its faces. -/
theorem exists_triangleSet_eq {i : Fin T.numTetrahedra} {F : Finset (Fin T.numVertices)}
    (hF : F ⊆ tetraSet (corner T) i) (h3 : F.card = 3) : ∃ a, triangleSet (corner T) i a = F := by
  classical
  have h4 := card_tetraSet (corner_injective T) i
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (show (tetraSet (corner T) i \ F).card = 1 by
    rw [Finset.card_sdiff_of_subset hF, h4, h3])
  obtain ⟨hwi, hwF⟩ := Finset.mem_sdiff.1 (hw ▸ Finset.mem_singleton_self w)
  obtain ⟨a, rfl⟩ := (mem_tetraSet _).1 hwi
  refine ⟨a, (Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by
    rw [card_triangleSet (corner_injective T), h3])).symm⟩
  obtain ⟨b, rfl⟩ := (mem_tetraSet _).1 (hF hv)
  exact (mem_triangleSet _).2 ⟨b, fun e => hwF (e ▸ hv), rfl⟩

/-- Glued faces have the same vertices. -/
theorem triangleSet_eq_of_pairing {G : PartialGluing T.numTetrahedra} (hG : IsGluingOf (corner T) G)
    {i j : Fin T.numTetrahedra} {a b : Fin 4} {σ : Equiv.Perm (Fin 4)}
    (h : G.pairing (i, a) = some ((j, b), σ)) :
    triangleSet (corner T) i a = triangleSet (corner T) j b := by
  refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by
    rw [card_triangleSet (corner_injective T), card_triangleSet (corner_injective T)])
  obtain ⟨c, hc, rfl⟩ := (mem_triangleSet _).1 hv
  exact (mem_triangleSet _).2 ⟨σ c, fun e => hc (σ.injective (e.trans
    (G.pairing_opposite _ _ _ h).symm)), (hG.glued i a j b σ h).2 c hc⟩

variable (T)

/-- **The matching equations agree**: a vector of normal coordinates satisfies the equations of a
triangulated 3-manifold exactly when it satisfies those of its gluing. -/
theorem satisfiesMatching_iff (hM : IsTopologicalManifoldWithBoundary 3 M)
    (v : T.NormalDiscType → ℕ) :
    SatisfiesMatching (gluing T hM) (v ∘ typeEquiv T) ↔ T.SatisfiesMatchingEquations v := by
  have hG := isGluingOf_gluing (T := T) hM
  -- the equation at a corner of two glued faces, in the two readings
  have key : ∀ i a j b σ c, (gluing T hM).pairing (i, a) = some ((j, b), σ) → c ≠ a →
      (arcsAt (v ∘ typeEquiv T) i a c = arcsAt (v ∘ typeEquiv T) j b (σ c) ↔
        T.arcCount v (tetraSet (corner T) i) (triangleSet (corner T) i a) (corner T i c) =
          T.arcCount v (tetraSet (corner T) j) (triangleSet (corner T) i a) (corner T i c)) := by
    intro i a j b σ c hpair hc
    have hσ : σ c ≠ b := fun e => hc (σ.injective (e.trans
      ((gluing T hM).pairing_opposite _ _ _ hpair).symm))
    rw [arcsAt_typeEquiv T v i hc, arcsAt_typeEquiv T v j hσ, triangleSet_eq_of_pairing hG hpair,
      (hG.glued i a j b σ hpair).2 c hc]
  constructor
  · intro h s hs s' hs' F hF hFs hFs' u hu
    have hmem : ∀ {s k}, s ∈ T.simplicesOfDim k → s ∈ T.complex.faces ∧ s.card = k + 1 := by
      intro s k hs
      classical
      exact (Finset.mem_filter.1 hs).2
    obtain ⟨i, rfl⟩ := exists_tetraSet_eq T (T.mem_tets.2 (hmem hs))
    obtain ⟨j, rfl⟩ := exists_tetraSet_eq T (T.mem_tets.2 (hmem hs'))
    rcases eq_or_ne j i with rfl | hji
    · rfl
    obtain ⟨a, rfl⟩ := exists_triangleSet_eq hFs (hmem hF).2
    obtain ⟨c, hc, rfl⟩ := (mem_triangleSet _).1 hu
    obtain ⟨b, σ, hpair⟩ := hG.exists_pairing_eq (eq_of_triangleSet_subset hM) hji hFs'
    exact (key i a j b σ c hpair hc).1 (h i a _ σ hpair c hc)
  · rintro h i a ⟨j, b⟩ σ hpair c hc
    have hmem : ∀ {s k}, s ∈ T.complex.faces → s.card = k + 1 → s ∈ T.simplicesOfDim k := by
      intro s k hs hk
      classical
      exact Finset.mem_filter.2 ⟨Finset.mem_univ s, hs, hk⟩
    have htet : ∀ i, tetraSet (corner T) i ∈ T.simplicesOfDim 3 := fun i =>
      hmem (T.mem_tets.1 (tetraSet_mem_tets T i)).1 (T.mem_tets.1 (tetraSet_mem_tets T i)).2
    have hsub := triangleSet_subset (V := corner T) i a
    refine (key i a j b σ c hpair hc).2 (h _ (htet i) _ (htet j) _ (hmem
      (Canon.Triangulation.mem_faces_of_subset_tet (tetraSet_mem_tets T i) hsub ?_)
      (card_triangleSet (corner_injective T) i a)) hsub (hG.triangleSet_subset_of_pairing hpair) _
      ((mem_triangleSet _).2 ⟨c, hc, rfl⟩))
    exact ⟨_, (mem_triangleSet _).2 ⟨c, hc, rfl⟩⟩

variable {T}

/-- A placed point lies in its tetrahedron. -/
theorem toRealisation_mem_closedSimplex (t : Fin T.numTetrahedra) (x : stdSimplex ℝ (Fin 4)) :
    toRealisation (corner T) ⟨t, x⟩ ∈ Canon.closedSimplex (tetEquiv T t).1 := by
  rw [← tetraSet_corner]
  exact toRealisation_mem ⟨t, x⟩

/-- The points of a tetrahedron of the gluing, as those of the tetrahedron of the triangulation with
the same weights on the vertices. -/
def place (t : Fin T.numTetrahedra) :
    stdSimplex ℝ (Fin 4) ≃ₜ Canon.closedSimplex (tetEquiv T t).1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun x => ⟨_, toRealisation_mem_closedSimplex t x⟩)
      ⟨fun x y h => Subtype.ext (funext fun b =>
        (toRealisation_apply_vertex (corner_injective T) ⟨t, x⟩ b).symm.trans
          ((congrFun (congrArg Subtype.val h) (corner T t b)).trans
            (toRealisation_apply_vertex (corner_injective T) ⟨t, y⟩ b))),
      fun w => (exists_toRealisation_eq (corner_injective T) (by
        rw [tetraSet_corner]; exact w.2)).imp fun x hx => Subtype.ext hx⟩)
    ((continuous_subtype_val.comp (stdSimplex.continuous_map (corner T t))).subtype_mk _)

/-- A weight of a placed point. -/
theorem place_apply (t : Fin T.numTetrahedra) (x : stdSimplex ℝ (Fin 4)) (b : Fin 4) :
    (place t x).1 (corner T t b) = (x : Fin 4 → ℝ) b :=
  toRealisation_apply_vertex (corner_injective T) ⟨t, x⟩ b

/-- A placed point lies in the simplex of a set of vertices exactly when its weights at the other
corners vanish. -/
theorem place_mem_closedSimplex_iff (t : Fin T.numTetrahedra) (x : stdSimplex ℝ (Fin 4))
    (u : Finset (Fin T.numVertices)) :
    (place t x).1 ∈ Canon.closedSimplex u ↔ ∀ b, corner T t b ∉ u → (x : Fin 4 → ℝ) b = 0 := by
  refine ⟨fun h b hb => (place_apply t x b).symm.trans (h.2 _ hb), fun h => ⟨(place t x).2.1,
    fun v hv => ?_⟩⟩
  by_cases hvt : v ∈ tetraSet (corner T) t
  · obtain ⟨b, rfl⟩ := (mem_tetraSet _).1 hvt
    exact (place_apply t x b).trans (h b hv)
  · exact (place t x).2.2 v (tetraSet_corner T t ▸ hvt)

/-- A self-homeomorphism of a tetrahedron of the gluing preserves the faces exactly when the
corresponding one of the tetrahedron of the triangulation does. -/
theorem isFacePreserving_iff (t : Fin T.numTetrahedra)
    (φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)) :
    IsFacePreserving φ ↔ ∀ u ⊆ (tetEquiv T t).1, ∀ x,
      (((place t).symm.trans (φ.trans (place t))) x).1 ∈ Canon.closedSimplex u ↔
        x.1 ∈ Canon.closedSimplex u := by
  constructor
  · intro h u _ x
    obtain ⟨y, rfl⟩ := (place t).surjective x
    show (place t (φ ((place t).symm (place t y)))).1 ∈ _ ↔ _
    rw [(place t).symm_apply_apply, place_mem_closedSimplex_iff, place_mem_closedSimplex_iff]
    exact forall₂_congr fun b _ => h y b
  · intro h y a
    have key := h ((tetEquiv T t).1.erase (corner T t a)) (Finset.erase_subset _ _) (place t y)
    change (place t (φ ((place t).symm (place t y)))).1 ∈ _ ↔ _ at key
    rw [(place t).symm_apply_apply, place_mem_closedSimplex_iff, place_mem_closedSimplex_iff] at key
    have hb : ∀ b, corner T t b ∉ (tetEquiv T t).1.erase (corner T t a) ↔ b = a := fun b => by
      have : corner T t b ∈ (tetEquiv T t).1 :=
        tetraSet_corner T t ▸ (mem_tetraSet _).2 ⟨b, rfl⟩
      simp [this, (corner_injective T t).eq_iff]
    simpa only [hb, forall_eq] using key

/-- The sum of the weights of a placed point at the vertices that a disc type cuts off. -/
theorem sum_part_place (t : Fin T.numTetrahedra) (k : Fin 7) (x : stdSimplex ℝ (Fin 4)) :
    ∑ v ∈ (typeEquiv T (t, k)).part, (place t x).1 v = ∑ b ∈ discSide k, (x : Fin 4 → ℝ) b := by
  rw [part_typeEquiv, Finset.sum_image fun a _ b _ h => corner_injective T t h]
  exact Finset.sum_congr rfl fun b _ => place_apply t x b

/-- The discs of a given type agree. -/
theorem isElementaryDisc_iff (t : Fin T.numTetrahedra) (k : Fin 7)
    (D : Set (stdSimplex ℝ (Fin 4))) :
    T.IsElementaryDisc (typeEquiv T (t, k)) ((fun x => (place t x).1) '' D) ↔
      IsDiscSeparating (discSide k) D := by
  classical
  have hinj : Function.Injective fun x => (place t x).1 :=
    Subtype.val_injective.comp (place t).injective
  constructor
  · rintro ⟨h, hface, hD⟩
    let φ := (place t).trans (h.trans (place t).symm)
    have hφ : ∀ x, place t (φ x) = h (place t x) := fun x => (place t).apply_symm_apply _
    refine ⟨φ, fun b => if b ∈ discSide k then -1 else 1, (isFacePreserving_iff t φ).2
      fun u hu x => ?_, fun b hb => by simp [hb], fun b hb => by simp [hb], ?_⟩
    · obtain ⟨y, rfl⟩ := (place t).surjective x
      show (place t (φ ((place t).symm (place t y)))).1 ∈ _ ↔ _
      rw [(place t).symm_apply_apply, hφ]
      exact hface u hu _
    have hval : ∀ x : stdSimplex ℝ (Fin 4),
        affineValue (fun b => if b ∈ discSide k then -1 else 1) x = 0 ↔
          ∑ v ∈ (typeEquiv T (t, k)).part, (place t x).1 v = 1 / 2 := fun x => by
      rw [sum_part_place]
      have hsum : ∑ b, (x : Fin 4 → ℝ) b = 1 := x.2.2
      have hpt : ∀ b, (if b ∈ discSide k then (-1 : ℝ) else 1) * (x : Fin 4 → ℝ) b =
          (x : Fin 4 → ℝ) b - 2 * if b ∈ discSide k then (x : Fin 4 → ℝ) b else 0 := fun b => by
        split_ifs <;> ring
      simp only [affineValue, hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
        Finset.sum_ite_mem, Finset.univ_inter]
      constructor <;> intro <;> linarith
    apply hinj.image_injective
    refine hD.trans ?_
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, rfl⟩ := (place t).surjective x
      exact ⟨φ y, ⟨y, (hval y).2 hx, rfl⟩, congrArg Subtype.val (hφ y)⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨place t y, (hval y).1 hy, congrArg Subtype.val (hφ y).symm⟩
  · rintro ⟨φ, c, hφ, hneg, hpos, rfl⟩
    let γ : Fin T.numVertices → ℝ := fun v => ∑ b, if corner T t b = v then c b else 0
    have hγ : ∀ b, γ (corner T t b) = c b := fun b => by
      simp [γ, (corner_injective T t).eq_iff]
    have htet : (typeEquiv T (t, k)).tetrahedron = Finset.univ.image (corner T t) :=
      (tetrahedron_typeEquiv T t k)
    obtain ⟨h, hface, hE⟩ := Canon.Triangulation.isElementaryDisc_of_forms (typeEquiv T (t, k)) {γ}
      (Finset.singleton_nonempty γ) (fun γ' hγ' v hv => by
        obtain rfl := Finset.mem_singleton.1 hγ'
        rw [part_typeEquiv] at hv
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
        exact hγ b ▸ hneg b hb) (fun γ' hγ' v hv => by
        obtain rfl := Finset.mem_singleton.1 hγ'
        rw [part_typeEquiv, htet] at hv
        obtain ⟨hv, hv'⟩ := Finset.mem_sdiff.1 hv
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hv
        exact hγ b ▸ hpos b fun hb => hv' (Finset.mem_image_of_mem _ hb))
    have hval : ∀ x : stdSimplex ℝ (Fin 4), (place t x).1 ∈ {z ∈ Canon.closedSimplex
        (typeEquiv T (t, k)).tetrahedron | Finset.sup' {γ} (Finset.singleton_nonempty γ)
          (fun γ => ∑ v ∈ (typeEquiv T (t, k)).tetrahedron, γ v * z v) = 0} ↔
        affineValue c x = 0 := fun x => by
      refine (and_iff_right (place t x).2).trans ?_
      rw [Finset.sup'_singleton, htet, Finset.sum_image fun a _ b _ h => corner_injective T t h]
      simp only [hγ, place_apply, affineValue]
    let ψ := (place t).symm.trans (φ.trans (place t))
    have hψ : ∀ x, ψ (place t x) = place t (φ x) := fun x =>
      congrArg (fun y => place t (φ y)) ((place t).symm_apply_apply x)
    refine ⟨h.trans ψ, fun u hu x => ((isFacePreserving_iff t φ).1 hφ u hu (h x)).trans
      (hface u hu x), ?_⟩
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨y, hy, hyx⟩ := hE.subset ((hval x).2 hx)
      refine ⟨y, hy, ?_⟩
      show (ψ (h y)).1 = _
      rw [show h y = place t x from Subtype.ext hyx, hψ]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx⟩ := (place t).surjective (h y)
      have hmem : (place t x).1 ∈ (fun x => (h x).1) '' {x | ∑ v ∈ (typeEquiv T (t, k)).part,
        x.1 v = 1 / 2} := ⟨y, hy, congrArg Subtype.val hx.symm⟩
      refine ⟨φ x, ⟨x, (hval x).1 (hE.superset hmem), rfl⟩, ?_⟩
      show _ = (ψ (h y)).1
      rw [← hx, hψ]

/-- The types of the discs in a tetrahedron. -/
def typesAt (t : Fin T.numTetrahedra) :
    Fin 7 ≃ {d : T.NormalDiscType // d.tetrahedron = (tetEquiv T t).1} :=
  Equiv.ofBijective (fun k => ⟨typeEquiv T (t, k), rfl⟩)
    ⟨fun k l h => congrArg Prod.snd ((typeEquiv T).injective (congrArg Subtype.val h)), by
      rintro ⟨d, hd⟩
      obtain ⟨⟨u, k⟩, rfl⟩ := (typeEquiv T).surjective d
      obtain rfl : u = t := (tetEquiv T).injective (Subtype.ext hd)
      exact ⟨k, rfl⟩⟩

/-- The part of a subset of a triangulated manifold in a tetrahedron of the gluing. -/
theorem image_place_part (hM : IsTopologicalManifoldWithBoundary 3 M) (S : Set M)
    (t : Fin T.numTetrahedra) :
    (fun x => (place t x).1) '' {y | Quot.mk (gluing T hM).Glued ⟨t, y⟩ ∈ homeo T hM ⁻¹' S} =
      Subtype.val '' (T.homeo ⁻¹' S) ∩ Canon.closedSimplex (tetEquiv T t).1 := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h, hy'⟩ := homeo_mk hM t y
    have hyS : T.homeo ⟨_, h⟩ ∈ S := Set.mem_of_eq_of_mem hy'.symm hy
    exact ⟨⟨⟨_, h⟩, hyS, rfl⟩, (place t y).2⟩
  · rintro ⟨⟨w, hw, rfl⟩, hz⟩
    obtain ⟨y, hy⟩ := (place t).surjective ⟨w, hz⟩
    obtain ⟨h, hy'⟩ := homeo_mk hM t y
    have hy₁ : toRealisation (corner T) ⟨t, y⟩ = w.1 := congrArg Subtype.val hy
    have hyw : (⟨_, h⟩ : Canon.geometricRealization T.complex) = w := Subtype.ext hy₁
    refine ⟨y, ?_, congrArg Subtype.val hy⟩
    show homeo T hM (Quot.mk _ ⟨t, y⟩) ∈ S
    rw [hy', hyw]
    exact hw

variable (T)

/-- **The normal coordinates agree**: a subset of a triangulated 3-manifold is a normal surface with
given coordinates exactly when it is a properly embedded surface and has these coordinates in the
gluing of the triangulation. -/
theorem isNormalSurfaceWithCoordinates_iff (hM : IsTopologicalManifoldWithBoundary 3 M) (S : Set M)
    (v : T.NormalDiscType → ℕ) :
    T.IsNormalSurfaceWithCoordinates S v ↔ Canon.IsProperlyEmbeddedSurface S ∧
      HasNormalCoordinates (gluing T hM) (homeo T hM ⁻¹' S) (v ∘ typeEquiv T) := by
  classical
  have hinj : ∀ t, Function.Injective fun x => (place (T := T) t x).1 := fun t =>
    Subtype.val_injective.comp (place t).injective
  have htet : ∀ s, s ∈ T.simplicesOfDim 3 ↔ ∃ t, (tetEquiv T t).1 = s := fun s => by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨t, ht⟩ := exists_tetraSet_eq T (T.mem_tets.2 (Finset.mem_filter.1 h).2)
      exact ⟨t, (tetraSet_corner T t).symm.trans ht⟩
    · rintro ⟨t, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (tetEquiv T t).2⟩
  constructor
  · rintro ⟨⟨-, hS⟩, hdiscs⟩
    refine ⟨hS, fun t => ?_⟩
    obtain ⟨E, hE, hdisj, hU⟩ := hdiscs _ ((htet _).2 ⟨t, rfl⟩)
    let idx := (typesAt t).sigmaCongrLeft (β := fun d => Fin (v d.1))
    have himage : ∀ i, (fun x => (place t x).1) '' ((fun x => (place t x).1) ⁻¹' E i) = E i := by
      intro i
      refine image_preimage_eq_of_subset fun z hz => ?_
      obtain ⟨x, hx⟩ := (place t).surjective ⟨z, (hU.subset (mem_iUnion.2 ⟨i, hz⟩)).2⟩
      exact ⟨x, congrArg Subtype.val hx⟩
    refine ⟨fun p => (fun x => (place t x).1) ⁻¹' E (idx p), fun p => ?_, fun p q hpq => ?_, ?_⟩
    · exact (isElementaryDisc_iff t p.1 _).1 ((himage _).symm ▸ hE (idx p))
    · exact (hdisj (idx.injective.ne hpq)).preimage _
    · apply (hinj t).image_injective
      rw [image_place_part, ← hU, image_iUnion]
      simp only [himage]
      exact (idx.surjective.iUnion_comp E).symm
  · rintro ⟨hS, hcoord⟩
    refine ⟨⟨hM, hS⟩, fun s hs => ?_⟩
    obtain ⟨t, rfl⟩ := (htet s).1 hs
    obtain ⟨D, hD, hdisj, hU⟩ := hcoord t
    let idx := (typesAt t).sigmaCongrLeft (β := fun d => Fin (v d.1))
    refine ⟨fun i => (fun x => (place t x).1) '' D (idx.symm i), fun i => ?_, fun i j hij => ?_, ?_⟩
    · obtain ⟨p, rfl⟩ := idx.surjective i
      exact (isElementaryDisc_iff t p.1 _).2 ((idx.symm_apply_apply p).symm ▸ hD p)
    · exact (disjoint_image_iff (hinj t)).2 (hdisj (idx.symm.injective.ne hij))
    · rw [← image_iUnion, idx.symm.surjective.iUnion_comp D, ← image_place_part hM]
      exact congrArg _ hU.symm

end Published3.Links.NormalCoordinates
