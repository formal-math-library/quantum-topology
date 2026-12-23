import Canon.Lemmas.Topology.FundamentalShadowLink.BlowUp
import Canon.Published3.ShadowLink.Exterior

/-!
# The octahedral decomposition of the complement of a fundamental shadow link

A truncated octahedron without its squares is a truncated tetrahedron without its edges,
compatibly with the gluings, so the interior of the exterior of a fundamental shadow link is the
complement of the link.

## Main statements

* `Published3.ShadowLink.mk_mem_boundary_iff`: the boundary is read off the coordinates.
* `Published3.ShadowLink.exists_isOctahedralDecomposition`: the complement of every fundamental
  shadow link has an octahedral decomposition.
-/

noncomputable section

open Set Topology FundamentalShadowLink

namespace Published3.ShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The point lies on one of the six squares. -/
def OnSquare (p : truncatedOctahedron) : Prop :=
  ∃ i j, i ≠ j ∧ p.1 i + p.1 j = 5 / 6

/-- The coordinates are continuous. -/
theorem continuous_coord (i : Fin 4) : Continuous fun p : truncatedOctahedron => p.1 i :=
  (continuous_apply i).comp continuous_subtype_val

/-- The identifications take squares to squares. -/
theorem onSquare_iff_of_glued {x y : Fin g × truncatedOctahedron × Bool} (h : IsGlued D x y) :
    OnSquare x.2.1 ↔ OnSquare y.2.1 := by
  rcases h with ⟨-, h, -⟩ | ⟨k, -, -, h, -⟩
  · rw [h]
  · constructor
    · rintro ⟨i, j, hij, e⟩
      exact ⟨_, _, (D.gluing (x.1, k)).injective.ne hij, by rw [h, h, e]⟩
    · rintro ⟨i, j, hij, e⟩
      refine ⟨_, _, (D.gluing (x.1, k)).symm.injective.ne hij, ?_⟩
      rw [← h, ← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply, e]

/-- The boundary of the exterior is read off the coordinates. -/
theorem mk_mem_boundary_iff (x : Fin g × truncatedOctahedron × Bool) :
    Quot.mk (IsGlued D) x ∈ boundary D ↔ OnSquare x.2.1 := by
  refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
  rintro ⟨y, hy, e⟩
  have := congrArg (Quot.lift (fun x : Fin g × truncatedOctahedron × Bool => OnSquare x.2.1)
    fun _ _ h => propext (onSquare_iff_of_glued D h)) e
  exact this.mp hy

/-- The boundary of the exterior is closed. -/
theorem isClosed_boundary : IsClosed (boundary D) := by
  refine (isQuotientMap_quot_mk (r := IsGlued D)).isClosed_preimage.1 ?_
  have hc : ∀ i : Fin 4, Continuous fun x : Fin g × truncatedOctahedron × Bool => x.2.1.1 i :=
    fun i => (continuous_coord i).comp (continuous_fst.comp continuous_snd)
  have : Quot.mk (IsGlued D) ⁻¹' boundary D =
      ⋃ i, ⋃ j, ⋃ _ : i ≠ j, {x | x.2.1.1 i + x.2.1.1 j = 5 / 6} := by
    ext x
    refine (mk_mem_boundary_iff D x).trans ?_
    simp only [OnSquare, mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [this]
  exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
    isClosed_iUnion_of_finite fun _ => isClosed_eq ((hc i).add (hc j)) continuous_const

/-- A point off the squares in the coordinates of the octahedron. -/
def offSquares (p : truncatedOctahedron) (h : ¬OnSquare p) : ↥(octBelow (5 / 6)) :=
  ⟨p.1, ⟨p.2.1.1, p.2.2⟩, fun i j hij => lt_of_le_of_ne (p.2.1.2 i j hij) fun e => h ⟨i, j, hij, e⟩⟩

/-- The class of a point of a truncated octahedron. -/
def cellMk (x : Fin g × truncatedOctahedron × Bool) : Exterior D := Quot.mk (IsGlued D) x

/-- The exterior has the quotient topology. -/
theorem isQuotientMap_cellMk : IsQuotientMap (cellMk D) := isQuotientMap_quot_mk

/-- The points of the truncated octahedra off the squares. -/
abbrev OpenCells : Type := ↥(cellMk D ⁻¹' (boundary D)ᶜ)

variable {D} in
/-- Such a point in the coordinates of its octahedron. -/
def OpenCells.coord (x : OpenCells D) : ↥(octBelow (5 / 6)) :=
  offSquares x.1.2.1 fun h => x.2 ((mk_mem_boundary_iff D x.1).2 h)

/-- The points of the truncated octahedra off the squares cover the interior of the exterior. -/
def toInterior : C(OpenCells D, ↥(boundary D)ᶜ) where
  toFun x := ⟨cellMk D x.1, x.2⟩
  continuous_toFun :=
    ((isQuotientMap_cellMk D).continuous.comp continuous_subtype_val).subtype_mk _

/-- The interior of the exterior has the quotient topology. -/
theorem isQuotientMap_toInterior : IsQuotientMap (toInterior D) :=
  (isQuotientMap_cellMk D).restrictPreimage_isOpen (isClosed_boundary D).isOpen_compl

/-- The coordinates are continuous off the squares. -/
theorem continuous_openCellsCoord : Continuous (OpenCells.coord (D := D)) :=
  (continuous_pi fun i => (continuous_coord i).comp
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

/-- The points of the truncated octahedra off the squares cover the complement of the link. -/
def toComplement : C(OpenCells D, ↥D.linkᶜ) where
  toFun x := D.pieceMap x.1.1 x.1.2.2 (pieceHomeomorph x.coord)
  continuous_toFun := by
    have h : Continuous fun z : Fin g × ↥(octBelow (5 / 6)) × Bool =>
        D.pieceMap z.1 z.2.2 (pieceHomeomorph z.2.1) :=
      continuous_prod_of_discrete_left.2 fun v => continuous_prod_of_discrete_right.2 fun b =>
        (D.pieceMap v b).continuous.comp pieceHomeomorph.continuous
    exact h.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_openCellsCoord D).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))

/-- The point of the cell with given coordinates. -/
def ofPiece (v : Fin g) (b : Bool) (q : OpenPiece) : OpenCells D :=
  ⟨(v, ⟨(pieceHomeomorph.symm q).1, ⟨(pieceHomeomorph.symm q).2.1.1,
    fun i j h => ((pieceHomeomorph.symm q).2.2 i j h).le⟩, (pieceHomeomorph.symm q).2.1.2⟩, b),
    fun h => by
      obtain ⟨i, j, hij, e⟩ := (mk_mem_boundary_iff D _).1 h
      exact ((pieceHomeomorph.symm q).2.2 i j hij).ne e⟩

/-- The inverse coordinates are continuous. -/
theorem continuous_ofPiece (v : Fin g) (b : Bool) : Continuous (ofPiece D v b) :=
  (continuous_const.prodMk (((continuous_subtype_val.comp
    pieceHomeomorph.symm.continuous).subtype_mk _).prodMk continuous_const)).subtype_mk _

/-- The map to the complement in inverse coordinates. -/
theorem toComplement_ofPiece (v : Fin g) (b : Bool) (q : OpenPiece) :
    toComplement D (ofPiece D v b q) = D.pieceMap v b q :=
  congrArg (D.pieceMap v b) (pieceHomeomorph.apply_symm_apply q)

/-- The complement of the link has the quotient topology. -/
theorem isQuotientMap_toComplement : IsQuotientMap (toComplement D) := by
  refine (isQuotientMap_iff _).2 ⟨.of_isOpen_preimage_iff_isOpen fun U =>
    ⟨fun h => D.isOpen_iff_pieceMap.2 fun v b => ?_,
      fun h => h.preimage (toComplement D).continuous⟩, fun y => ?_⟩
  · convert h.preimage (continuous_ofPiece D v b) using 1
    ext q
    rw [mem_preimage, mem_preimage, mem_preimage, toComplement_ofPiece]
  · obtain ⟨v, b, q, rfl⟩ := D.exists_pieceMap_eq y
    exact ⟨ofPiece D v b q, toComplement_ofPiece D v b q⟩

/-- IsGlued points of the octahedra are one point of the complement. -/
theorem toComplement_eq_of_glued {x y : OpenCells D} (h : IsGlued D x.1 y.1) :
    toComplement D x = toComplement D y := by
  refine D.pieceMap_eq_iff.2 ?_
  rcases h with ⟨h1, h2, i, h3⟩ | ⟨i, hi, h1, h2, h3⟩
  · have h4 : x.coord = y.coord :=
      Subtype.ext (congrArg (fun p : truncatedOctahedron => p.1) h2)
    exact Or.inl ⟨h1, congrArg pieceHomeomorph h4,
      Or.inr ⟨i, (pieceHomeomorph_apply_eq_zero_iff _ i).2 h3⟩⟩
  · refine Or.inr ⟨i, (pieceHomeomorph_apply_eq_two_thirds_iff _ i).2 hi, h1.symm,
      (pieceHomeomorph_perm (D.gluing (x.1.1, i)) fun m => ?_).symm, Or.inl h3.symm⟩
    rw [← Equiv.apply_symm_apply (D.gluing (x.1.1, i)) m, Equiv.symm_apply_apply]
    exact h2 _

open Classical in
/-- One point of the interior of the exterior gives one point of the complement. -/
theorem toComplement_eq_of_toInterior_eq {x y : OpenCells D}
    (h : toInterior D x = toInterior D y) : toComplement D x = toComplement D y := by
  let F : Fin g × truncatedOctahedron × Bool → Option ↥D.linkᶜ := fun z =>
    if hz : cellMk D z ∈ (boundary D)ᶜ then some (toComplement D ⟨z, hz⟩) else none
  have hF : ∀ a b, IsGlued D a b → F a = F b := fun a b hab => by
    have e : cellMk D a = cellMk D b := Quot.sound hab
    by_cases ha : cellMk D a ∈ (boundary D)ᶜ
    · have hb : cellMk D b ∈ (boundary D)ᶜ := e ▸ ha
      simp only [F, dif_pos ha, dif_pos hb]
      exact congrArg some (toComplement_eq_of_glued D (x := ⟨a, ha⟩) (y := ⟨b, hb⟩) hab)
    · have hb : cellMk D b ∉ (boundary D)ᶜ := e ▸ ha
      simp only [F, dif_neg ha, dif_neg hb]
  have h' : F x.1 = F y.1 := congrArg (Quot.lift F hF) (congrArg Subtype.val h)
  have hx : F x.1 = some (toComplement D x) := dif_pos x.2
  have hy : F y.1 = some (toComplement D y) := dif_pos y.2
  exact Option.some.inj (hx.symm.trans (h'.trans hy))

/-- One point of the complement comes from one point of the interior of the exterior. -/
theorem toInterior_eq_of_toComplement_eq {x y : OpenCells D}
    (h : toComplement D x = toComplement D y) : toInterior D x = toInterior D y := by
  refine Subtype.ext ?_
  obtain ⟨⟨v, p, b⟩, hx⟩ := x
  obtain ⟨⟨w, r, c⟩, hy⟩ := y
  rcases D.pieceMap_eq_iff.1 h with ⟨h1, h2, h3⟩ | ⟨i, hi, h1, h2, h3⟩
  · have h4 : p = r := Subtype.ext
      (congrArg (fun q : ↥(octBelow (5 / 6)) => q.1) (pieceHomeomorph.injective h2))
    dsimp only at h1 h3
    subst h1 h4
    rcases h3 with rfl | ⟨j, hj⟩
    · rfl
    · exact Quot.sound (Or.inl ⟨rfl, rfl, j, (pieceHomeomorph_apply_eq_zero_iff _ j).1 hj⟩)
  · set σ := D.gluing (v, i)
    set q := OpenCells.coord (⟨(v, p, b), hx⟩ : OpenCells D)
    let q' : ↥(octBelow (5 / 6)) := ⟨fun m => q.1 (σ.symm m),
      ⟨fun _ => q.2.1.1 _, (Equiv.sum_comp σ.symm q.1).trans q.2.1.2⟩,
      fun _ _ h => q.2.2 _ _ (σ.symm.injective.ne h)⟩
    have h4 : q' = OpenCells.coord (⟨(w, r, c), hy⟩ : OpenCells D) :=
      pieceHomeomorph.injective ((pieceHomeomorph_perm σ (q' := q') fun _ => rfl).trans h2)
    have h5 : ∀ j, r.1 (σ j) = p.1 j := fun j => by
      have := congrArg (fun q : ↥(octBelow (5 / 6)) => q.1 (σ j)) h4
      exact this.symm.trans (congrArg p.1 (σ.symm_apply_apply j))
    have h6 : cellMk D (v, p, b) = cellMk D (w, r, D.flipLayer (v, i) b) :=
      Quot.sound (Or.inr ⟨i, (pieceHomeomorph_apply_eq_two_thirds_iff _ i).1 hi, h1.symm, h5, rfl⟩)
    refine h6.trans ?_
    rcases h3 with h3 | ⟨j, hj⟩
    · exact congrArg (fun c => cellMk D (w, r, c)) h3
    · exact Quot.sound (Or.inl ⟨rfl, rfl, σ j,
        (h5 j).trans ((pieceHomeomorph_apply_eq_zero_iff _ j).1 hj)⟩)

/-- The map from the interior of the exterior to the complement of the link. -/
def interiorToComplement : C(↥(boundary D)ᶜ, ↥D.linkᶜ) :=
  (isQuotientMap_toInterior D).lift (toComplement D)
    fun _ _ => toComplement_eq_of_toInterior_eq D

/-- The map on the points of the octahedra. -/
theorem interiorToComplement_toInterior (x : OpenCells D) :
    interiorToComplement D (toInterior D x) = toComplement D x :=
  DFunLike.congr_fun ((isQuotientMap_toInterior D).lift_comp (toComplement D)
    fun _ _ => toComplement_eq_of_toInterior_eq D) x

/-- The map from the complement of the link to the interior of the exterior. -/
def complementToInterior : C(↥D.linkᶜ, ↥(boundary D)ᶜ) :=
  (isQuotientMap_toComplement D).lift (toInterior D)
    fun _ _ => toInterior_eq_of_toComplement_eq D

/-- The inverse map on the points of the octahedra. -/
theorem complementToInterior_toComplement (x : OpenCells D) :
    complementToInterior D (toComplement D x) = toInterior D x :=
  DFunLike.congr_fun ((isQuotientMap_toComplement D).lift_comp (toInterior D)
    fun _ _ => toInterior_eq_of_toComplement_eq D) x

/-- A homeomorphism from the interior of the exterior to the complement of the link. -/
def decomposition : ↥(boundary D)ᶜ ≃ₜ ↥D.linkᶜ where
  toFun := interiorToComplement D
  invFun := complementToInterior D
  left_inv y := by
    obtain ⟨x, rfl⟩ := (isQuotientMap_toInterior D).surjective y
    rw [interiorToComplement_toInterior, complementToInterior_toComplement]
  right_inv y := by
    obtain ⟨x, rfl⟩ := (isQuotientMap_toComplement D).surjective y
    rw [complementToInterior_toComplement, interiorToComplement_toInterior]
  continuous_toFun := (interiorToComplement D).continuous
  continuous_invFun := (complementToInterior D).continuous

/-- The homeomorphism takes every octahedron into its block and layer, and its hexagons to the faces
and the truncation triangles. -/
theorem isOctahedralDecomposition_decomposition : IsOctahedralDecomposition D (decomposition D) :=
  fun v p b hp => ⟨(pieceHomeomorph (OpenCells.coord (⟨(v, p, b), hp⟩ : OpenCells D))).block,
    congrArg Subtype.val (interiorToComplement_toInterior D ⟨(v, p, b), hp⟩), fun i =>
      ⟨pieceHomeomorph_apply_eq_zero_iff _ i, pieceHomeomorph_apply_eq_two_thirds_iff _ i⟩⟩

/-- **The theorem of Costantino and Thurston**: the complement of every fundamental shadow link has
an octahedral decomposition. -/
theorem exists_isOctahedralDecomposition : ∃ h, IsOctahedralDecomposition D h :=
  ⟨_, isOctahedralDecomposition_decomposition D⟩

end Published3.ShadowLink
