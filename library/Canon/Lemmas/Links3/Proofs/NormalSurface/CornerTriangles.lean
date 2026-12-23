import Canon.Bridge.Proofs.NormalSurface.Coordinates
import Canon.Bridge.Proofs.NormalSurface.DiscTypes
import Canon.Lemmas.NormalSurface.Gluing.CoordinatesUnique
import Canon.Lemmas.NormalSurfaces.Crushing.FlatLevels

/-!
# The triangles at a corner are normal coordinates

`NormalSurfaces.triangles x t a` is an entry of a vector of numbers of pieces in the tetrahedra of a
gluing.  If the vector belongs to a surface that meets the tetrahedron `t` as a surface `S` in a
triangulated space meets a tetrahedron `s`, with the vertices in order, it is the official normal
coordinate `TriangulationB.normalCoord` of `S` for the triangles at the corner `a` of `s`.

## Main results

* `Published3.Links.CornerTriangles.isElementaryDisc_iff`: the discs of the two descriptions.
* `Published3.Links.CornerTriangles.normalCoord_eq`: the coordinates.
* `Published3.Links.CornerTriangles.triangles_eq_normalCoord`: the triangles.
-/

open Set Function NormalSurface AbstractSimplicialComplex

noncomputable section

namespace Published3.Links.CornerTriangles

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
  (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4})

/-- The corners of a tetrahedron in increasing order. -/
def corner : Fin 4 ↪o Fin T.numVertices := s.1.orderEmbOfFin s.2.2

variable {T} in
/-- The corners are the vertices of the tetrahedron. -/
theorem mem_iff_exists_corner {i : Fin T.numVertices} : i ∈ s.1 ↔ ∃ b, corner T s b = i := by
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin s.1 s.2.2]
  rfl

variable {T} in
/-- The coordinates at the corners are continuous. -/
theorem continuous_corner :
    Continuous fun (z : closedFace s.1) (b : Fin 4) => z.1 (corner T s b) :=
  continuous_pi fun b => (continuous_apply (corner T s b)).comp continuous_subtype_val

/-- The standard tetrahedron as the face of the tetrahedron. -/
def spread : stdSimplex ℝ (Fin 4) ≃ₜ closedFace s.1 where
  toFun y := ⟨extend (corner T s) (y : Fin 4 → ℝ) 0, by
    have hz : ∀ i ∉ s.1, extend (corner T s) (y : Fin 4 → ℝ) 0 i = 0 := fun i hi =>
      extend_apply' _ _ _ fun h => hi ((mem_iff_exists_corner s).2 h)
    refine ⟨⟨fun i => ?_, ?_⟩, hz⟩
    · by_cases hi : i ∈ s.1
      · obtain ⟨b, rfl⟩ := (mem_iff_exists_corner s).1 hi
        rw [(corner T s).injective.extend_apply]
        exact y.2.1 b
      · rw [hz i hi]
    · rw [← y.2.2, ← Finset.sum_subset (Finset.subset_univ s.1) fun i _ hi => hz i hi]
      refine (Finset.sum_nbij (corner T s) (fun b _ => (mem_iff_exists_corner s).2 ⟨b, rfl⟩)
        ((corner T s).injective.injOn) (fun i hi => ?_) fun b _ => ?_).symm
      · obtain ⟨b, rfl⟩ := (mem_iff_exists_corner s).1 hi
        exact ⟨b, Finset.mem_univ _, rfl⟩
      · exact ((corner T s).injective.extend_apply _ _ _).symm⟩
  invFun z := ⟨fun b => z.1 (corner T s b), fun b => z.2.1.1 _, by
    rw [← z.2.1.2, ← Finset.sum_subset (Finset.subset_univ s.1) fun i _ hi => z.2.2 i hi]
    refine Finset.sum_nbij (corner T s) (fun b _ => (mem_iff_exists_corner s).2 ⟨b, rfl⟩)
      ((corner T s).injective.injOn) (fun i hi => ?_) fun b _ => rfl
    obtain ⟨b, rfl⟩ := (mem_iff_exists_corner s).1 hi
    exact ⟨b, Finset.mem_univ _, rfl⟩⟩
  left_inv y := Subtype.ext (funext fun b => (corner T s).injective.extend_apply _ _ b)
  right_inv z := Subtype.ext (funext fun i => by
    by_cases hi : i ∈ s.1
    · obtain ⟨b, rfl⟩ := (mem_iff_exists_corner s).1 hi
      exact (corner T s).injective.extend_apply _ _ b
    · exact (extend_apply' _ _ _ fun h => hi ((mem_iff_exists_corner s).2 h)).trans
        (z.2.2 i hi).symm)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    by_cases hi : ∃ b, corner T s b = i
    · obtain ⟨b, rfl⟩ := hi
      simp only [(corner T s).injective.extend_apply]
      exact (continuous_apply b).comp continuous_subtype_val
    · simp only [extend_apply' _ _ _ hi]
      exact continuous_const
  continuous_invFun := (continuous_corner s).subtype_mk _

variable {T} in
/-- The coordinate at a corner. -/
theorem spread_corner (y : stdSimplex ℝ (Fin 4)) (b : Fin 4) :
    (spread T s y).1 (corner T s b) = (y : Fin 4 → ℝ) b :=
  (corner T s).injective.extend_apply _ _ b

variable {T} in
/-- A linear form on the face. -/
theorem sum_mul_spread (c : Fin T.numVertices → ℝ) (y : stdSimplex ℝ (Fin 4)) :
    ∑ i, c i * (spread T s y).1 i = affineValue (c ∘ corner T s) y := by
  rw [← Finset.sum_subset (Finset.subset_univ s.1) fun i _ hi => by
    rw [(spread T s y).2.2 i hi, mul_zero]]
  refine (Finset.sum_nbij (corner T s) (fun b _ => (mem_iff_exists_corner s).2 ⟨b, rfl⟩)
    ((corner T s).injective.injOn) (fun i hi => ?_) fun b _ => ?_).symm
  · obtain ⟨b, rfl⟩ := (mem_iff_exists_corner s).1 hi
    exact ⟨b, Finset.mem_univ _, rfl⟩
  · rw [spread_corner]
    rfl

variable {T} in
/-- A point lies on a face of the tetrahedron when its coordinates off the face vanish. -/
theorem spread_mem_closedFace_iff (y : stdSimplex ℝ (Fin 4)) (t : Finset (Fin T.numVertices)) :
    (spread T s y).1 ∈ closedFace t ↔ ∀ b, corner T s b ∉ t → (y : Fin 4 → ℝ) b = 0 := by
  refine ⟨fun h b hb => (spread_corner s y b).symm.trans (h.2 _ hb), fun h =>
    ⟨(spread T s y).2.1, fun i hi => ?_⟩⟩
  by_cases his : i ∈ s.1
  · obtain ⟨b, rfl⟩ := (mem_iff_exists_corner s).1 his
    exact (spread_corner s y b).trans (h b hi)
  · exact (spread T s y).2.2 i his

variable {T} in
/-- A map of the face onto itself that preserves its faces is a face-preserving homeomorphism of the
standard tetrahedron. -/
theorem exists_isFacePreserving {φ : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ}
    (hc : ContinuousOn φ (closedFace s.1)) (hi : InjOn φ (closedFace s.1))
    (hf : ∀ t : Finset (Fin T.numVertices), t ⊆ s.1 → φ '' closedFace t = closedFace t) :
    ∃ ψ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4), IsFacePreserving ψ ∧
      ∀ y, (spread T s (ψ y)).1 = φ (spread T s y).1 := by
  have hm : MapsTo φ (closedFace s.1) (closedFace s.1) := fun z hz =>
    (hf s.1 subset_rfl).subset (mem_image_of_mem φ hz)
  have hbij : Bijective (hm.restrict φ _ _) := by
    refine ⟨fun z w h => Subtype.ext (hi z.2 w.2 (congrArg Subtype.val h)), fun w => ?_⟩
    obtain ⟨z, hz, hzw⟩ := (hf s.1 subset_rfl).superset w.2
    exact ⟨⟨z, hz⟩, Subtype.ext hzw⟩
  have : CompactSpace (closedFace s.1) := (spread T s).compactSpace
  let Φ : closedFace s.1 ≃ₜ closedFace s.1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij) (hc.mapsToRestrict hm)
  let ψ := ((spread T s).trans Φ).trans (spread T s).symm
  have hψ : ∀ y, (spread T s (ψ y)).1 = φ (spread T s y).1 := fun y =>
    congrArg Subtype.val ((spread T s).apply_symm_apply (Φ (spread T s y)))
  refine ⟨ψ, fun y b => ?_, hψ⟩
  have key : ∀ y : stdSimplex ℝ (Fin 4), (y : Fin 4 → ℝ) b = 0 ↔
      (spread T s y).1 ∈ closedFace (s.1.erase (corner T s b)) := fun y => by
    rw [spread_mem_closedFace_iff]
    refine ⟨fun h b' hb' => ?_, fun h => h b (Finset.notMem_erase _ _)⟩
    rwa [show b' = b by
      by_contra hne
      exact hb' (Finset.mem_erase.2 ⟨(corner T s).injective.ne hne,
        (mem_iff_exists_corner s).2 ⟨b', rfl⟩⟩)]
  rw [key, key, hψ]
  have hsub := Finset.erase_subset (corner T s b) s.1
  refine ⟨fun h => ?_, fun h => (hf _ hsub).subset (mem_image_of_mem φ h)⟩
  obtain ⟨z, hz, hzy⟩ := (hf _ hsub).superset h
  rwa [← hi (closedFace_mono hsub hz) (spread T s y).2 hzy]

variable {T} in
/-- A face-preserving homeomorphism of the standard tetrahedron is a map of the face onto itself
that preserves its faces. -/
theorem exists_faceMap {ψ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)}
    (hψ : IsFacePreserving ψ) :
    ∃ φ : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ, ContinuousOn φ (closedFace s.1) ∧
      InjOn φ (closedFace s.1) ∧
      (∀ t : Finset (Fin T.numVertices), t ⊆ s.1 → φ '' closedFace t = closedFace t) ∧
      ∀ y, φ (spread T s y).1 = (spread T s (ψ y)).1 := by
  classical
  let Φ : closedFace s.1 → closedFace s.1 := fun z => spread T s (ψ ((spread T s).symm z))
  have hΦ : ∀ y, Φ (spread T s y) = spread T s (ψ y) := fun y => by
    simp only [Φ, Homeomorph.symm_apply_apply]
  let φ : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ := fun z =>
    if hz : z ∈ closedFace s.1 then (Φ ⟨z, hz⟩).1 else z
  have hφ : ∀ z : closedFace s.1, φ z = (Φ z).1 := fun z => dif_pos z.2
  have hmem : ∀ y (t : Finset (Fin T.numVertices)),
      (spread T s (ψ y)).1 ∈ closedFace t ↔ (spread T s y).1 ∈ closedFace t := fun y t => by
    simp only [spread_mem_closedFace_iff, hψ y]
  refine ⟨φ, ?_, fun z hz w hw h => ?_, fun t ht => ?_, fun y => (hφ _).trans (by rw [hΦ])⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp ((spread T s).continuous.comp
      (ψ.continuous.comp (spread T s).symm.continuous))).congr fun z => (hφ z).symm
  · have h' := Subtype.ext ((hφ ⟨z, hz⟩).symm.trans (h.trans (hφ ⟨w, hw⟩)))
    exact congrArg Subtype.val
      ((spread T s).symm.injective (ψ.injective ((spread T s).injective h')))
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨y, hy⟩ := (spread T s).surjective ⟨w, closedFace_mono ht hw⟩
      rw [show w = (spread T s y).1 by rw [hy]] at hw ⊢
      rw [hφ, hΦ]
      exact (hmem y t).2 hw
    · intro hz
      obtain ⟨y, hy⟩ := (spread T s).surjective ⟨z, closedFace_mono ht hz⟩
      refine ⟨(spread T s (ψ.symm y)).1, (hmem _ t).1 ?_, ?_⟩
      · rwa [ψ.apply_symm_apply, hy]
      · rw [hφ, hΦ, ψ.apply_symm_apply, hy]

/-- The standard tetrahedron as the tetrahedron `s` in the triangulated space, with the vertices in
increasing order. -/
def place (y : stdSimplex ℝ (Fin 4)) : X :=
  T.toHomeomorph ⟨_, closedFace_subset_realization T.complex s.2.1 (spread T s y).2⟩

variable {T s}

/-- The image of a part of the standard tetrahedron. -/
theorem image_place (D : Set (stdSimplex ℝ (Fin 4))) :
    place T s '' D =
      T.toHomeomorph '' (Subtype.val ⁻¹' ((fun y => (spread T s y).1) '' D)) := by
  ext p
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨y, hy, hz⟩, rfl⟩
    exact ⟨y, hy, congrArg T.toHomeomorph (Subtype.ext hz)⟩

/-- Different points have different places. -/
theorem place_injective : Injective (place T s) := fun _ _ h =>
  (spread T s).injective (Subtype.ext (Subtype.mk.inj (T.toHomeomorph.injective h)))

/-- The marked vertices of a disc type are the corners it separates. -/
theorem corner_mem_discCut_iff (k : Fin 7) (b : Fin 4) :
    corner T s b ∈ discCut s.1 k ↔ b ∈ separatedCorners k := by
  rw [corner, orderEmbOfFin_mem_discCut s.1 s.2.2]
  revert k b
  decide

/-- Corresponding maps carry corresponding flat sections to corresponding sets. -/
theorem image_flat {φ : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ}
    {ψ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)}
    (h : ∀ y, φ (spread T s y).1 = (spread T s (ψ y)).1) (c : Fin T.numVertices → ℝ) :
    T.toHomeomorph '' (Subtype.val ⁻¹' (φ '' {x | x ∈ closedFace s.1 ∧ ∑ i, c i * x i = 0})) =
      place T s '' (ψ '' {y | affineValue (c ∘ corner T s) y = 0}) := by
  rw [image_place]
  congr 2
  ext z
  constructor
  · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    obtain ⟨y, hy⟩ := (spread T s).surjective ⟨x, hx⟩
    obtain rfl : (spread T s y).1 = x := by rw [hy]
    exact ⟨_, mem_image_of_mem ψ ((sum_mul_spread s c y).symm.trans h0), (h y).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨(spread T s y).2, (sum_mul_spread s c y).trans hy⟩, h y⟩

/-- **The elementary discs of a tetrahedron are its triangles and squares.** -/
theorem isElementaryDisc_iff {D : Set (stdSimplex ℝ (Fin 4))} (k : Fin 7) :
    T.IsElementaryDisc s k (place T s '' D) ↔ IsPieceOfType (k.castLE (by norm_num)) D := by
  rw [isPieceOfType_disc]
  constructor
  · rintro ⟨φ, c, hc, hi, hf, hneg, hpos, hD⟩
    obtain ⟨ψ, hψ, h⟩ := exists_isFacePreserving s hc hi hf
    refine ⟨ψ, c ∘ corner T s, hψ, fun b hb => hneg _ ((corner_mem_discCut_iff k b).2 hb),
      fun b hb => hpos _ (Finset.mem_sdiff.2 ⟨(mem_iff_exists_corner s).2 ⟨b, rfl⟩,
        fun h => hb ((corner_mem_discCut_iff k b).1 h)⟩),
      (place_injective (T := T) (s := s)).image_injective ?_⟩
    rw [hD, image_flat fun y => (h y).symm]
  · rintro ⟨ψ, c, hψ, hneg, hpos, rfl⟩
    obtain ⟨φ, hc, hi, hf, h⟩ := exists_faceMap s hψ
    have he : extend (corner T s) c 0 ∘ corner T s = c :=
      funext fun b => (corner T s).injective.extend_apply c 0 b
    refine ⟨φ, extend (corner T s) c 0, hc, hi, hf, fun v hv => ?_, fun v hv => ?_, ?_⟩
    · obtain ⟨b, rfl⟩ := (mem_iff_exists_corner s).1 (discCut_subset s.1 k hv)
      exact (congrFun he b).trans_lt (hneg b ((corner_mem_discCut_iff k b).1 hv))
    · obtain ⟨hv, hvk⟩ := Finset.mem_sdiff.1 hv
      obtain ⟨b, rfl⟩ := (mem_iff_exists_corner s).1 hv
      exact (hpos b fun hb => hvk ((corner_mem_discCut_iff k b).2 hb)).trans_eq (congrFun he b).symm
    · rw [image_flat h, he]

/-- **The coordinates agree.** Let `x` be the piece coordinates of the surface `S'` in the space of
a gluing, and let `S'` meet the tetrahedron `t` in the same way as the subset `S` of a triangulated
space meets its tetrahedron `s`.  Then the normal coordinates of `S` in `s` are the entries of `x`
in `t`. -/
theorem normalCoord_eq {τ : Type*} {g : TetrahedralGluing τ} {S' : Set g.space}
    {x : τ × Fin 10 → ℕ} (hx : g.HasPieceCoordinates S' x) {t : τ} {S : Set X}
    (hS : place T s ⁻¹' S = g.tetrahedronPart t S') (k : Fin 7) :
    T.normalCoord S (s, k) = x (t, k.castLE (by norm_num)) := by
  have : T2Space X := T.toHomeomorph.t2Space
  obtain ⟨D, hD, hdisj, hpart⟩ := hx t
  have hplace : Continuous (place T s) := T.toHomeomorph.continuous.comp
    ((continuous_subtype_val.comp (spread T s).continuous).subtype_mk _)
  have htop : ∀ p, (D p).Nonempty ∧ IsClosed (D p) ∧ IsPreconnected (D p) := fun p =>
    isPieceOfType_topology (hD p)
  have hne : ∀ {p q}, (place T s '' D p ∩ place T s '' D q).Nonempty → p = q := by
    rintro p q ⟨_, ⟨y, hy, rfl⟩, y', hy', h⟩
    by_contra hpq
    exact disjoint_left.1 (hdisj hpq) hy (place_injective h ▸ hy')
  have hrange : range (place T s) = T.simplex s.1 := by
    rw [← image_univ, image_place, TriangulationB.simplex]
    congr 2
    ext z
    refine ⟨fun ⟨y, _, hy⟩ => hy ▸ (spread T s y).2, fun hz => ?_⟩
    obtain ⟨y, hy⟩ := (spread T s).surjective ⟨z, hz⟩
    exact ⟨y, mem_univ _, congrArg Subtype.val hy⟩
  have hcut : S ∩ T.simplex s.1 = ⋃₀ range fun p => place T s '' D p := by
    rw [← hrange, ← image_preimage_eq_inter_range, hS, hpart, image_iUnion, sUnion_range]
  have hpieces : TriangulationB.pieces (S ∩ T.simplex s.1) = range fun p => place T s '' D p := by
    have key : ∀ {p y}, y ∈ D p → connectedComponentIn (S ∩ T.simplex s.1) (place T s y) =
        place T s '' D p := fun {p y} hy => by
      rw [hcut]
      refine connectedComponentIn_sUnion_eq (finite_range _) ?_ ?_ ?_ (mem_range_self p)
        (mem_image_of_mem _ hy)
      · rintro _ ⟨q, rfl⟩
        exact ((htop q).2.1.isCompact.image hplace).isClosed
      · rintro _ ⟨q, rfl⟩
        exact (htop q).2.2.image _ hplace.continuousOn
      · rintro _ ⟨q, rfl⟩ _ ⟨r, rfl⟩ h
        rw [hne h]
    ext δ
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨_, ⟨p, rfl⟩, y, hy, rfl⟩ := hcut.subset hz
      exact ⟨p, (key hy).symm⟩
    · rintro ⟨p, rfl⟩
      obtain ⟨y, hy⟩ := (htop p).1
      exact ⟨_, hcut.superset ⟨_, ⟨p, rfl⟩, mem_image_of_mem _ hy⟩, (key hy).symm⟩
  have hset : {δ | δ ∈ TriangulationB.pieces (S ∩ T.simplex s.1) ∧ T.IsElementaryDisc s k δ} =
      range fun j => place T s '' D ⟨k.castLE (by norm_num), j⟩ := by
    rw [hpieces]
    ext δ
    constructor
    · rintro ⟨⟨⟨l, j⟩, rfl⟩, hk⟩
      obtain rfl := ((isElementaryDisc_iff k).1 hk).unique (hD ⟨l, j⟩)
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨mem_range_self _, (isElementaryDisc_iff k).2 (hD ⟨k.castLE _, j⟩)⟩
  refine (congrArg ncard hset).trans ?_
  rw [ncard_range_of_injective, Nat.card_fin]
  intro i j h
  obtain ⟨y, hy⟩ := (htop ⟨k.castLE (by norm_num), i⟩).1
  have hy' := mem_image_of_mem (place T s) hy
  exact eq_of_heq (Sigma.mk.inj_iff.1 (hne ⟨_, hy', h.subset hy'⟩)).2

/-- **The triangles at a corner are the official normal coordinate** for the triangles that cut off
this corner. -/
theorem triangles_eq_normalCoord {τ : Type} {g : TetrahedralGluing τ} {S' : Set g.space}
    {x : τ × Fin 10 → ℕ} (hx : g.HasPieceCoordinates S' x) {t : τ} {S : Set X}
    (hS : place T s ⁻¹' S = g.tetrahedronPart t S') (a : Fin 4) :
    NormalSurfaces.triangles x t a = T.normalCoord S (s, a.castLE (by norm_num)) :=
  (normalCoord_eq hx hS (a.castLE (by norm_num))).symm

end Published3.Links.CornerTriangles
