import Canon.Lemmas.SimplicialComplex.BasisRealization
import Canon.Lemmas.SimplicialComplex.LinearImage
import Canon.Lemmas.SimplicialComplex.PiecewiseAffine
import Canon.Lemmas.Topology.PiecewiseLinear.SignedVolumeLaws
import Canon.Lemmas.Triangulation.UniversalChains.Alternating
import Canon.Other.Proofs.Lemmas.Manifold.OrderedComplex
import Canon.Other.Proofs.Lemmas.Manifold.PL.Cells
import Canon.Other.Proofs.Manifold.Triangulation.SingularPL

/-!
# Orientation-preserving PL homeomorphisms in two definitions

An oriented singular 3-manifold `Canon.OrientedSingularManifold V` has a sign on each tetrahedron
with ordered vertices.  Its standard realisation in `V → ℝ` is a geometric simplicial complex, and
the signs are an orientation of that complex.  A piecewise linear homeomorphism of the realisations
preserves the orientation for the one definition exactly when it does for the other.

## Main definitions

* `coordinateComplex K`: the standard realisation of a finite complex in `V → ℝ`.
* `plEquiv h`: a piecewise linear homeomorphism `Canon.PLHomeomorph` as one of the realisations.
* `orientation M`: the orientation of the realisation given by the signs of the tetrahedra.

## Main results

* `hasSignedVolume_iff`: the signed volumes of four points.
* `isOrientationPreserving_iff`: the two notions agree.
-/

universe u u'

open Set Geometry Geometry.SimplicialComplex Equiv

noncomputable section

namespace Published3.Links.OrientationPreserving

section Complex

variable {V : Type u} [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

/-- The standard realisation of a finite complex as a geometric complex in `V → ℝ`: the simplices
are spanned by the coordinate vectors. -/
def coordinateComplex : SimplicialComplex ℝ (V → ℝ) :=
  (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).imageOfInjOn
    (Finsupp.linearEquivFunOnFinite ℝ ℝ V).toLinearMap
    (Finsupp.linearEquivFunOnFinite ℝ ℝ V).injective.injOn

/-- The simplices of the standard realisation are those that the faces span on the coordinate
vectors. -/
theorem isBasisRealization :
    IsBasisRealization (coordinateComplex K) K.toPreAbstractSimplicialComplex := by
  show (fun s : Finset (V →₀ ℝ) => s.image _) '' (onFinsupp (𝕜 := ℝ) _).faces = _
  rw [faces_onFinsupp, Set.image_image]
  refine Set.image_congr fun u _ => ?_
  rw [Finset.image_image]
  exact Finset.image_congr fun v _ => by simp

/-- The polyhedron of the standard realisation is the union of the closed simplices. -/
theorem mem_space_iff (x : V → ℝ) :
    x ∈ (coordinateComplex K).space ↔ x ∈ Canon.geometricRealization K := by
  rw [(isBasisRealization K).mem_space_iff]
  constructor
  · rintro ⟨s, hs, h0, h1, h2⟩
    exact mem_iUnion₂.2 ⟨s, hs, ⟨h0, (Finset.sum_subset (Finset.subset_univ s) fun i _ hi =>
      h2 i hi).symm.trans h1⟩, h2⟩
  · intro hx
    obtain ⟨s, hs, ⟨h0, h1⟩, h2⟩ := mem_iUnion₂.1 hx
    exact ⟨s, hs, h0, (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => h2 i hi).trans h1, h2⟩

end Complex

section Maps

variable {V : Type u} {W : Type u'} [Fintype V] [Fintype W] [DecidableEq V]
  {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}

/-- A piecewise affine map on the union of the closed simplices is piecewise linear. -/
theorem isPLMap_of_isPiecewiseAffineOn {f : (V → ℝ) → W → ℝ}
    (hf : Canon.IsPiecewiseAffineOn f (Canon.geometricRealization K)) :
    (coordinateComplex K).IsPLMap fun x => f x := by
  have hK : (coordinateComplex K).space = Canon.geometricRealization K :=
    Set.ext (mem_space_iff K)
  have hfin := (isBasisRealization K).finite_faces
  obtain ⟨A, hA, hsel⟩ := hf.exists_finite_selection (hK ▸ (isBasisRealization K).isCompact_space)
  refine isPLMap_of_forall_exists_mem hfin (by rw [hK]; exact hf.1)
    (A := (hA.image fun g => g.toAffineMap).toFinset) fun x hx => ?_
  obtain ⟨g, hg, hgx⟩ := hsel x (hK ▸ hx)
  exact ⟨g.toAffineMap, by simpa using ⟨g, hg, rfl⟩, hgx⟩

variable [DecidableEq W]

/-- A piecewise linear homeomorphism `Canon.PLHomeomorph` of two finite complexes is a piecewise
linear homeomorphism of their standard realisations. -/
def plEquiv (h : Canon.PLHomeomorph K L) : PLEquiv (coordinateComplex K) (coordinateComplex L) where
  toFun x := ⟨h.toFun x, (mem_space_iff L _).2 (h.mapsTo ((mem_space_iff K _).1 x.2))⟩
  invFun y := ⟨h.invFun y, (mem_space_iff K _).2 (h.mapsTo_inv ((mem_space_iff L _).1 y.2))⟩
  left_inv x := Subtype.ext (h.leftInvOn ((mem_space_iff K _).1 x.2))
  right_inv y := Subtype.ext (h.rightInvOn ((mem_space_iff L _).1 y.2))
  isPLMap_toFun := isPLMap_of_isPiecewiseAffineOn h.isPiecewiseAffineOn
  isPLMap_invFun := isPLMap_of_isPiecewiseAffineOn h.isPiecewiseAffineOn_inv

end Maps

section Orientation

variable {V : Type u} [Fintype V] [DecidableEq V] (M : Canon.OrientedSingularManifold V)

/-- The coordinate vectors of the vertices of a tetrahedron, in the order `π` of its increasing
list. -/
def listing (t : M.Simplex 3) (π : Perm (Fin 4)) : Fin 4 → V → ℝ := fun i => Pi.single (t.1 (π i)) 1

variable {M}

/-- Reordering a list does not change the set of its entries. -/
theorem image_comp_perm {α : Type*} [DecidableEq α] {n : ℕ} (f : Fin n → α) (π : Perm (Fin n)) :
    Finset.univ.image (fun i => f (π i)) = Finset.univ.image f := by
  rw [show (fun i => f (π i)) = f ∘ π from rfl, ← Finset.image_image, Finset.image_univ_equiv]

/-- A list of the vertices of a simplex determines the simplex and the order of the list. -/
theorem eq_and_eq_of_apply_eq {n : ℕ} {t t' : M.Simplex n} {π π' : Perm (Fin (n + 1))}
    (h : ∀ i, t.1 (π i) = t'.1 (π' i)) : t = t' ∧ π = π' := by
  have ht : t = t' := Canon.OrderedSimplicialComplex.Simplex.eq_of_vertices_eq
    ((image_comp_perm t.1 π).symm.trans
      ((congrArg (fun f : Fin (n + 1) → V => Finset.univ.image f) (funext h)).trans
        (image_comp_perm t'.1 π')))
  subst ht
  exact ⟨rfl, Equiv.ext fun i => t.injective (h i)⟩

/-- A listing belongs to one tetrahedron and one order. -/
theorem listing_inj {t t' : M.Simplex 3} {π π' : Perm (Fin 4)}
    (h : listing M t π = listing M t' π') : t = t' ∧ π = π' :=
  eq_and_eq_of_apply_eq fun i => single_one_injective' (congrFun h i)

/-- The lists of the vertices of the 3-simplices of the standard realisation are the listings of
the tetrahedra. -/
theorem isOrderedFace_iff {u : Fin 4 → V → ℝ} :
    (coordinateComplex M.toAbstractSimplicialComplex).IsOrderedFace u ↔
      ∃ t π, u = listing M t π := by
  have hb := isBasisRealization M.toAbstractSimplicialComplex
  constructor
  · rintro ⟨hu, hf⟩
    rw [hb] at hf
    obtain ⟨s, hs, hsu⟩ := hf
    have hw : ∀ i, ∃ v ∈ s, (Pi.single v 1 : V → ℝ) = u i := fun i => by
      have h := Finset.mem_image_of_mem u (Finset.mem_univ i)
      rw [← hsu] at h
      simpa using h
    choose w hws hw using hw
    have hwi : Function.Injective w := fun i j h => hu (by rw [← hw i, ← hw j, h])
    have hcard : s.card = 4 := by
      rw [← Finset.card_image_of_injective s (single_one_injective' (V := V))]
      exact (congrArg Finset.card hsu).trans
        ((Finset.card_image_of_injective _ hu).trans (Finset.card_fin 4))
    obtain ⟨t, ht⟩ := Canon.OrderedSimplicialComplex.exists_simplex
      (K := M.toOrderedSimplicialComplex) (n := 3) hs hcard
    have hπ : ∀ i, ∃ j, t.1 j = w i := fun i => by
      have : w i ∈ t.vertices := ht ▸ hws i
      simpa [Canon.OrderedSimplicialComplex.Simplex.vertices] using this
    choose π hπ using hπ
    have hπi : Function.Injective π := fun i j h => hwi (by rw [← hπ i, ← hπ j, h])
    refine ⟨t, Equiv.ofBijective π ⟨hπi, Finite.injective_iff_surjective.1 hπi⟩, funext fun i => ?_⟩
    show u i = Pi.single (t.1 (π i)) 1
    rw [hπ, hw]
  · rintro ⟨t, π, rfl⟩
    refine ⟨single_one_injective'.comp (t.injective.comp π.injective), ?_⟩
    have e : Finset.univ.image (listing M t π) =
        t.vertices.image fun v => (Pi.single v 1 : V → ℝ) :=
      (image_comp_perm (fun i => (Pi.single (t.1 i) 1 : V → ℝ)) π).trans (by
        rw [Canon.OrderedSimplicialComplex.Simplex.vertices, Finset.image_image]
        rfl)
    rw [e, hb.image_mem_faces_iff]
    exact t.2.2

variable (M) in
open Classical in
/-- The sign of a list of four points: for a listing of a tetrahedron the sign of the tetrahedron
times the sign of the order, and `0` for all other lists. -/
def signOf (u : Fin 4 → V → ℝ) : ℤ :=
  if h : ∃ p : M.Simplex 3 × Perm (Fin 4), u = listing M p.1 p.2 then
    (Perm.sign h.choose.2 : ℤ) * (M.sign h.choose.1 : ℤ) else 0

/-- The sign of a listing. -/
theorem signOf_listing (t : M.Simplex 3) (π : Perm (Fin 4)) :
    signOf M (listing M t π) = (Perm.sign π : ℤ) * (M.sign t : ℤ) := by
  have h : ∃ p : M.Simplex 3 × Perm (Fin 4), listing M t π = listing M p.1 p.2 := ⟨(t, π), rfl⟩
  rw [signOf, dif_pos h]
  obtain ⟨h1, h2⟩ := listing_inj h.choose_spec
  rw [← h1, ← h2]

variable (M) in
/-- The signs of the tetrahedra of an oriented singular 3-manifold `Canon.OrientedSingularManifold`
as an orientation of its standard realisation: the increasing list of the vertices of a tetrahedron
has the sign of the tetrahedron. -/
def orientation : (coordinateComplex M.toAbstractSimplicialComplex).Orientation 3 where
  toFun := signOf M
  toFun_eq_zero v hv := dif_neg fun ⟨p, hp⟩ => hv (isOrderedFace_iff.2 ⟨p.1, p.2, hp⟩)
  toFun_eq_one_or v hv := by
    obtain ⟨t, π, rfl⟩ := isOrderedFace_iff.1 hv
    rw [signOf_listing, ← Units.val_mul]
    exact (Int.units_eq_one_or _).imp (congrArg Units.val) (congrArg Units.val)
  toFun_comp_perm v π := by
    by_cases hv : ∃ t σ, v = listing M t σ
    · obtain ⟨t, σ, rfl⟩ := hv
      rw [show listing M t σ ∘ π = listing M t (σ * π) from rfl, signOf_listing, signOf_listing,
        Perm.sign_mul]
      push_cast
      ring
    · have h1 : signOf M v = 0 := dif_neg fun ⟨p, hp⟩ => hv ⟨p.1, p.2, hp⟩
      have h2 : signOf M (v ∘ π) = 0 := dif_neg fun ⟨p, hp⟩ => hv ⟨p.1, p.2 * π⁻¹, by
        funext i
        have := congrFun hp (π⁻¹ i)
        simpa [listing] using this⟩
      rw [h1, h2, mul_zero]
  opposite a b g hab _ ha hb := by
    obtain ⟨t, π, ht⟩ := isOrderedFace_iff.1 ha
    obtain ⟨t', π', ht'⟩ := isOrderedFace_iff.1 hb
    obtain ⟨ρ, hρ, hsρ⟩ := TupleComplex.exists_perm_succAbove π 0
    obtain ⟨ρ', hρ', hsρ'⟩ := TupleComplex.exists_perm_succAbove π' 0
    have hg : ∀ j : Fin 3, g j = Pi.single ((t.face (π 0)).1 (ρ j)) 1 := fun j => by
      have h := congrFun ht j.succ
      rw [Fin.cons_succ] at h
      rw [h, listing, ← Fin.succAbove_zero_apply j, hρ]
      rfl
    have hg' : ∀ j : Fin 3, g j = Pi.single ((t'.face (π' 0)).1 (ρ' j)) 1 := fun j => by
      have h := congrFun ht' j.succ
      rw [Fin.cons_succ] at h
      rw [h, listing, ← Fin.succAbove_zero_apply j, hρ']
      rfl
    obtain ⟨hface, rfl⟩ := eq_and_eq_of_apply_eq (M := M) (π := ρ) (π' := ρ')
      fun j => single_one_injective' ((hg j).symm.trans (hg' j))
    have hne : t ≠ t' := by
      rintro rfl
      refine hab ?_
      have h0 : π 0 = π' 0 := by
        by_contra h
        have h1 := congrArg (t.1 (π 0) ∈ Canon.OrderedSimplicialComplex.Simplex.vertices ·) hface
        simp only [Canon.OrderedSimplicialComplex.Simplex.vertices_face, Finset.mem_erase, ne_eq,
          not_true_eq_false, false_and, t.injective.eq_iff, h, not_false_eq_true, true_and] at h1
        exact h1.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [show a = _ from congrFun ht 0, show b = _ from congrFun ht' 0, listing, listing, h0]
    have hs := congrArg (Units.val : ℤˣ → ℤ) (M.sign_coherent t t' (π 0) (π' 0) hne hface)
    rw [ht, ht', signOf_listing, signOf_listing]
    push_cast at hs hsρ hsρ'
    simp only [Fin.val_zero, pow_zero, one_mul] at hsρ hsρ'
    have sq : ∀ n : ℕ, ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := fun n => by
      rw [← mul_pow]; simp
    have e1 : (Perm.sign π : ℤ) = (-1) ^ ((π 0 : Fin 4) : ℕ) * Perm.sign ρ := by
      rw [hsρ, ← mul_assoc, sq, one_mul]
    have e2 : (Perm.sign π' : ℤ) = (-1) ^ ((π' 0 : Fin 4) : ℕ) * Perm.sign ρ := by
      rw [hsρ', ← mul_assoc, sq, one_mul]
    rw [e1, e2]
    linear_combination (Perm.sign ρ : ℤ) * hs

/-- Four points have the signed volume `c` for the orientation of an oriented singular 3-manifold
exactly when they lie in a tetrahedron and `c` is its sign times the determinant of their
barycentric coordinates. -/
theorem hasSignedVolume_iff {p : Fin 4 → V → ℝ} {c : ℝ} :
    (orientation M).HasSignedVolume p c ↔
      ∃ t : M.Simplex 3, (∀ i, p i ∈ Canon.closedSimplex t.vertices) ∧
        c = ((M.sign t : ℤ) : ℝ) * (Canon.barycentricMatrix t p).det := by
  constructor
  · rintro ⟨u, Q, hu, h0, h1, hp, rfl⟩
    obtain ⟨t, π, rfl⟩ := isOrderedFace_iff.1 hu
    have hv : ∀ i v, p i v = ∑ j, Q i j * if v = t.1 (π j) then 1 else 0 := fun i v => by
      rw [hp i, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by simp [listing, Pi.single_apply]
    have ht : ∀ i j, p i (t.1 (π j)) = Q i j := fun i j => by
      rw [hv, Finset.sum_eq_single j (fun l _ hl => by
        rw [if_neg fun h => hl (π.injective (t.injective h)).symm, mul_zero]) (by simp)]
      simp
    refine ⟨t, fun i => ⟨⟨fun v => ?_, ?_⟩, fun v hv' => ?_⟩, ?_⟩
    · rw [hv]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (h0 i j) (by split_ifs <;> norm_num)
    · simp only [hv]
      rw [Finset.sum_comm]
      simp [h1]
    · rw [hv]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : v ≠ t.1 (π j) := fun h =>
        hv' (h.symm ▸ Finset.mem_image_of_mem t.1 (Finset.mem_univ (π j)))
      rw [if_neg hj, mul_zero]
    · have hQ : Q = (Canon.barycentricMatrix t p).submatrix id π := by
        ext i j
        exact (ht i j).symm
      show (signOf M _ : ℝ) * _ = _
      rw [signOf_listing, hQ, Matrix.det_permute']
      have sq : ((Perm.sign π : ℤ) : ℝ) * ((Perm.sign π : ℤ) : ℝ) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
        simp
      push_cast
      linear_combination ((M.sign t : ℤ) : ℝ) * (Canon.barycentricMatrix t p).det * sq
  · rintro ⟨t, hp, rfl⟩
    have hsum : ∀ (f : V → ℝ), (∀ v ∉ t.vertices, f v = 0) → ∑ j, f (t.1 j) = ∑ v, f v :=
      fun f hf => by
        rw [← Finset.sum_subset (Finset.subset_univ t.vertices) fun v _ hv => hf v hv]
        exact (Finset.sum_image fun a _ b _ h => t.injective h).symm
    refine ⟨listing M t 1, Canon.barycentricMatrix t p, isOrderedFace_iff.2 ⟨t, 1, rfl⟩,
      fun i j => (hp i).1.1 _, fun i => (hsum (p i) (hp i).2).trans (hp i).1.2, fun i => ?_, ?_⟩
    · funext v
      rw [Finset.sum_apply]
      by_cases hv : v ∈ t.vertices
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
        rw [Finset.sum_eq_single j (fun l _ hl => by
          simp [listing, t.injective.eq_iff, Ne.symm hl]) (by simp)]
        simp [listing, Canon.barycentricMatrix]
      · rw [(hp i).2 v hv]
        refine (Finset.sum_eq_zero fun j _ => ?_).symm
        have : t.1 j ≠ v := fun h => hv (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
        simp [listing, this.symm]
    · show _ = (signOf M _ : ℝ) * _
      rw [signOf_listing]
      simp

/-- A point lies in a 3-simplex of the standard realisation exactly when it lies in the closed
simplex of a tetrahedron. -/
theorem mem_simplexUnion_iff {x : V → ℝ} :
    x ∈ Orientation.simplexUnion (coordinateComplex M.toAbstractSimplicialComplex) 3 ↔
      ∃ t : M.Simplex 3, x ∈ Canon.closedSimplex t.vertices := by
  constructor
  · rintro ⟨u, hu, hx⟩
    obtain ⟨c, hc⟩ := Orientation.exists_hasSignedVolume (orientation M) hu (p := fun _ => x)
      fun _ => hx
    obtain ⟨t, ht, -⟩ := hasSignedVolume_iff.1 hc
    exact ⟨t, ht 0⟩
  · rintro ⟨t, ht⟩
    obtain ⟨u, Q, hu, h0, h1, hp, -⟩ := hasSignedVolume_iff.2 ⟨t, fun _ : Fin 4 => ht, rfl⟩
    refine ⟨u, hu, ?_⟩
    rw [show x = _ from hp 0]
    exact combination_mem (convex_convexHull ℝ _)
      (fun j => subset_convexHull ℝ _ (mem_range_self j)) ⟨h0 0, h1 0⟩

/-- In a singular 3-manifold every simplex other than a vertex lies in a tetrahedron. -/
theorem exists_tetrahedron {s : Finset V} (hs : s ∈ M.faces) (h2 : 2 ≤ s.card) :
    ∃ t : M.Simplex 3, s ⊆ t.vertices := by
  have h4 : ∀ {s : Finset V}, s ∈ M.faces → s.card = 4 → ∃ t : M.Simplex 3, s ⊆ t.vertices :=
    fun hs h => (Canon.OrderedSimplicialComplex.exists_simplex (n := 3) hs h).imp fun _ h => h.ge
  have h3 : ∀ {s : Finset V}, s ∈ M.faces → s.card = 3 → ∃ t : M.Simplex 3, s ⊆ t.vertices := by
    intro s hs h
    obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero
      (s := Canon.SimplicialComplex.linkVertices M.toAbstractSimplicialComplex s)
      (by rw [M.isSingularManifold.triangle_link s hs h]; norm_num)
    obtain ⟨t, ht⟩ := h4 hv.2 (by rw [Finset.card_insert_of_notMem hv.1, h])
    exact ⟨t, (Finset.subset_insert _ _).trans ht⟩
  have hle := M.isSingularManifold.card_le s hs
  obtain h | h | h : s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
  · obtain ⟨v⟩ := (M.isSingularManifold.edge_link_connected s hs h).nonempty
    obtain ⟨t, ht⟩ := h3 v.2.2 (by rw [Finset.card_insert_of_notMem v.2.1, h])
    exact ⟨t, (Finset.subset_insert _ _).trans ht⟩
  · exact h3 hs h
  · exact h4 hs h

omit [DecidableEq V] in
/-- A larger set of vertices has a larger closed simplex. -/
theorem closedSimplex_mono {s t : Finset V} (h : s ⊆ t) :
    Canon.closedSimplex s ⊆ Canon.closedSimplex t :=
  fun _ hx => ⟨hx.1, fun v hv => hx.2 v fun h' => hv (h h')⟩

omit [DecidableEq V] in
/-- A closed simplex is convex. -/
theorem convex_closedSimplex (s : Finset V) : Convex ℝ (Canon.closedSimplex s) := by
  refine fun x hx y hy a b ha hb hab => ⟨convex_stdSimplex ℝ V hx.1 hy.1 ha hb hab, fun v hv => ?_⟩
  simp [hx.2 v hv, hy.2 v hv]

/-- A point of the closed simplex of one vertex is the coordinate vector. -/
theorem eq_single_of_mem {v : V} {x : V → ℝ} (hx : x ∈ Canon.closedSimplex {v}) :
    x = Pi.single v 1 := by
  have h : ∀ w, w ≠ v → x w = 0 := fun w hw => hx.2 w (by simpa using hw)
  funext w
  by_cases hw : w = v
  · subst hw
    rw [Pi.single_eq_same, ← hx.1.2]
    exact (Finset.sum_eq_single w (fun b _ hb => h b hb) (by simp)).symm
  · rw [h w hw, Pi.single_eq_of_ne hw]

/-- The points of a singular 3-manifold that lie in no tetrahedron are its isolated points. -/
theorem exists_mem_closedSimplex_iff
    (x : (coordinateComplex M.toAbstractSimplicialComplex).space) :
    (∃ t : M.Simplex 3, (x : V → ℝ) ∈ Canon.closedSimplex t.vertices) ↔ ¬IsOpen {x} := by
  have hmem : ∀ t : M.Simplex 3, ∀ y ∈ Canon.closedSimplex t.vertices,
      y ∈ (coordinateComplex M.toAbstractSimplicialComplex).space :=
    fun t y hy => (mem_space_iff _ y).2 (mem_iUnion₂.2 ⟨_, t.2.2, hy⟩)
  constructor
  · rintro ⟨t, ht⟩ ho
    have hvert : ∀ i, (Pi.single (t.1 i) 1 : V → ℝ) = x := fun i => by
      have hi : (Pi.single (t.1 i) 1 : V → ℝ) ∈ Canon.closedSimplex t.vertices :=
        ⟨single_mem_stdSimplex ℝ _, fun v hv => Pi.single_eq_of_ne (by
          rintro rfl
          exact hv (Finset.mem_image_of_mem t.1 (Finset.mem_univ i))) _⟩
      let γ : unitInterval → (coordinateComplex M.toAbstractSimplicialComplex).space := fun s =>
        ⟨(1 - (s : ℝ)) • (x : V → ℝ) + (s : ℝ) • Pi.single (t.1 i) 1, hmem t _
          (convex_closedSimplex _ ht hi (sub_nonneg.2 s.2.2) s.2.1 (by ring))⟩
      have hγ : Continuous γ := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      have hc : IsClopen (γ ⁻¹' {x}) := ⟨isClosed_singleton.preimage hγ, ho.preimage hγ⟩
      have h0 : (0 : unitInterval) ∈ γ ⁻¹' {x} := Subtype.ext (by simp [γ])
      have h1 : (1 : unitInterval) ∈ γ ⁻¹' {x} := by
        rw [hc.eq_univ ⟨0, h0⟩]
        trivial
      simpa [γ] using congrArg Subtype.val h1
    have := t.injective (single_one_injective' ((hvert 0).trans (hvert 1).symm))
    exact absurd this (by decide)
  · intro h
    by_contra hx
    refine h ?_
    have hone : ∀ y : (coordinateComplex M.toAbstractSimplicialComplex).space, ∃ s ∈ M.faces,
        (y : V → ℝ) ∈ Canon.closedSimplex s := fun y => by
      obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 ((mem_space_iff _ _).1 y.2)
      exact ⟨s, hs, hy⟩
    have hcard : ∀ s ∈ M.faces, (x : V → ℝ) ∈ Canon.closedSimplex s → s.card = 1 := by
      intro s hs hxs
      have := Finset.card_pos.2 (M.isRelLowerSet_faces hs).1
      by_contra hne
      obtain ⟨t, ht⟩ := exists_tetrahedron hs (by omega)
      exact hx ⟨t, closedSimplex_mono ht hxs⟩
    obtain ⟨s, hs, hxs⟩ := hone x
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (hcard s hs hxs)
    have hxv := eq_single_of_mem hxs
    have hset : {x} = Subtype.val ⁻¹' {y : V → ℝ | 0 < y v} := by
      ext y
      constructor
      · rintro rfl
        show 0 < (y : V → ℝ) v
        rw [hxv, Pi.single_eq_same]
        exact one_pos
      · intro hy
        obtain ⟨s', hs', hys⟩ := hone y
        have hv : v ∈ s' := by
          by_contra hv
          exact absurd (hys.2 v hv) (ne_of_gt hy)
        have h1 := hcard s' hs' (closedSimplex_mono (Finset.singleton_subset_iff.2 hv) hxs)
        obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 h1
        obtain rfl := Finset.mem_singleton.1 hv
        exact Subtype.ext ((eq_single_of_mem hys).trans hxv.symm)
    rw [hset]
    exact (isOpen_lt continuous_const (continuous_apply v)).preimage continuous_subtype_val

end Orientation

section Main

variable {V : Type u} {W : Type u'} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {M : Canon.OrientedSingularManifold V} {N : Canon.OrientedSingularManifold W}
  (h : Canon.PLHomeomorph M.toAbstractSimplicialComplex N.toAbstractSimplicialComplex)

/-- A piecewise linear homeomorphism maps the union of the tetrahedra of a singular 3-manifold onto
that of the other one, since the remaining points are the isolated points. -/
theorem mem_simplexUnion_plEquiv_iff
    (x : (coordinateComplex M.toAbstractSimplicialComplex).space) :
    (x : V → ℝ) ∈ Orientation.simplexUnion (coordinateComplex M.toAbstractSimplicialComplex) 3 ↔
      ((plEquiv h).toEquiv x : W → ℝ) ∈
        Orientation.simplexUnion (coordinateComplex N.toAbstractSimplicialComplex) 3 := by
  have hto : Continuous (plEquiv h).toEquiv := (h.isPiecewiseAffineOn.1.comp_continuous
    continuous_subtype_val fun x => (mem_space_iff _ _).1 x.2).subtype_mk _
  have hinv : Continuous (plEquiv h).toEquiv.symm := (h.isPiecewiseAffineOn_inv.1.comp_continuous
    continuous_subtype_val fun x => (mem_space_iff _ _).1 x.2).subtype_mk _
  rw [mem_simplexUnion_iff, mem_simplexUnion_iff, exists_mem_closedSimplex_iff,
    exists_mem_closedSimplex_iff, not_iff_not]
  have e : {(plEquiv h).toEquiv x} = (plEquiv h).toEquiv.symm ⁻¹' {x} := by
    ext y
    exact (plEquiv h).toEquiv.symm_apply_eq.symm
  constructor
  · intro ho
    rw [e]
    exact ho.preimage hinv
  · intro ho
    have := ho.preimage hto
    rwa [e, ← preimage_comp, Equiv.symm_comp_self, preimage_id] at this

/-- A piecewise linear homeomorphism of oriented singular 3-manifolds preserves orientation in the
sense of `Canon.PLHomeomorph.IsOrientationPreserving` exactly when, between the standard
realisations with the orientations given by the signs of the tetrahedra, it carries the one
orientation to the other in the sense of `Geometry.SimplicialComplex.Orientation.IsPreservedBy`. -/
theorem isOrientationPreserving_iff :
    h.IsOrientationPreserving ↔ (orientation M).IsPreservedBy (orientation N) (plEquiv h) := by
  have hmem : ∀ t : M.Simplex 3, ∀ y ∈ Canon.closedSimplex t.vertices,
      y ∈ (coordinateComplex M.toAbstractSimplicialComplex).space :=
    fun t y hy => (mem_space_iff _ y).2 (mem_iUnion₂.2 ⟨_, t.2.2, hy⟩)
  constructor
  · refine fun H => ⟨mem_simplexUnion_plEquiv_iff h, fun p c c' ha hc hc' => ?_⟩
    obtain ⟨t, ht, rfl⟩ := hasSignedVolume_iff.1 hc
    obtain ⟨t', ht', rfl⟩ := hasSignedVolume_iff.1 hc'
    exact H t t' (fun i => p i) ht (fun w hw => ha w hw ⟨_, hmem t _
      (combination_mem (convex_closedSimplex _) ht hw)⟩ rfl) ht'
  · intro H t t' p hp ha hp'
    refine H.2 (fun i => ⟨p i, hmem t _ (hp i)⟩) _ _ (fun w hw x hx => ?_)
      (hasSignedVolume_iff.2 ⟨t, hp, rfl⟩) (hasSignedVolume_iff.2 ⟨t', hp', rfl⟩)
    show h.toFun x = _
    rw [hx]
    exact ha w hw

end Main

end Published3.Links.OrientationPreserving
