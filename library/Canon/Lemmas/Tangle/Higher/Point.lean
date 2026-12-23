import Canon.Tangle.Higher.Framing
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Tangle.Higher.LinearSlice

/-!
# The framed point: proofs

For a family of intervals `I` in the `e + n` box directions, the set of points of
`ℝ^r × ℝ^(e+n) × |Δ^l|_e` whose `ℝ^r`-component and first `e` box coordinates vanish and whose box
coordinates lie in the boxes spanned by `I` is the manifold of a family of embedded bordisms, as
soon as no interval in the first `e` directions contains `0`; its fibres are open parts of the
coordinate plane `0 × 0 × ℝ^n`, whose normal plane is the base plane.  These facts make up the
framed point of `Canon.Tangle.Higher.Point`.
-/

namespace HigherTangle

open HigherBord

variable {r e n l : ℕ} {k : Fin (e + n) → ℕ}

/-- The linear map `(v, w, s) ↦ (v, (w_1, …, w_e), s_0 + ⋯ + s_l)` on the ambient space. -/
noncomputable def ambientPointMap (r e n l : ℕ) :
    Ambient r (e + n) l →L[ℝ] (Fin r → ℝ) × (Fin e → ℝ) × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (z.1, fun b => z.2.1 (Fin.castAdd n b), ∑ j, z.2.2 j)
      map_add' := fun x y => by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        simp [Finset.sum_add_distrib]
      map_smul' := fun c x => by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        simp [Finset.mul_sum] }

/-- The value of `ambientPointMap` at a point of the ambient space. -/
theorem ambientPointMap_apply (z : Ambient r (e + n) l) :
    ambientPointMap r e n l z = (z.1, fun b => z.2.1 (Fin.castAdd n b), ∑ j, z.2.2 j) :=
  rfl

/-- `ambientPointMap` is surjective: the `ℝ^r`-component, the first `e` box coordinates and the
sum of the simplex coordinates can be prescribed. -/
theorem ambientPointMap_surjective : Function.Surjective (ambientPointMap r e n l) := by
  rintro ⟨v, w, c⟩
  refine ⟨(v, fun i => if h : (i : ℕ) < e then w ⟨i, h⟩ else 0, Pi.single 0 c), ?_⟩
  rw [ambientPointMap_apply]
  simp

/-- The manifold of the point with intervals `I`. -/
def pointSet (r : ℕ) {e n l : ℕ} {k : Fin (e + n) → ℕ} (I : ∀ i : Fin (e + n), IntSimplex (k i) l) :
    Set (Total r (e + n) l) :=
  {x | x.1 = 0 ∧ (∀ b : Fin e, x.2.1 (Fin.castAdd n b) = 0) ∧ x.2 ∈ boxFamily I}

/-- The `ℝ^r`-components of the points of `pointSet r I` form a bounded set: they all vanish. -/
theorem pointSet_isBounded (I : ∀ i : Fin (e + n), IntSimplex (k i) l) :
    Bornology.IsBounded (Prod.fst '' pointSet r I) :=
  (Bornology.isBounded_singleton (x := (0 : Fin r → ℝ))).subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1)

/-- The plane of the points whose `ℝ^r`-component and first `e` box coordinates vanish is closed. -/
theorem isClosed_pointPlane :
    IsClosed {x : Total r (e + n) l | x.1 = 0 ∧ ∀ b : Fin e, x.2.1 (Fin.castAdd n b) = 0} := by
  have h : {x : Total r (e + n) l | x.1 = 0 ∧ ∀ b : Fin e, x.2.1 (Fin.castAdd n b) = 0} =
      {x | x.1 = 0} ∩ ⋂ b : Fin e, {x | x.2.1 (Fin.castAdd n b) = 0} := by
    ext x
    simp
  rw [h]
  exact (isClosed_eq continuous_fst continuous_const).inter (isClosed_iInter fun b =>
    isClosed_eq ((continuous_apply _).comp (continuous_fst.comp continuous_snd)) continuous_const)

/-- `pointSet r I` is closed in the part of the total space over the boxes spanned by `I`. -/
theorem pointSet_isClosed (I : ∀ i : Fin (e + n), IntSimplex (k i) l) :
    ∀ x ∈ closure (pointSet r I), x.2 ∈ boxFamily I → x ∈ pointSet r I := by
  intro x hx hbox
  have hsub : pointSet r I ⊆
      {x : Total r (e + n) l | x.1 = 0 ∧ ∀ b : Fin e, x.2.1 (Fin.castAdd n b) = 0} :=
    fun y hy => ⟨hy.1, hy.2.1⟩
  have h := closure_minimal hsub isClosed_pointPlane hx
  exact ⟨h.1, h.2, hbox⟩

/-- `pointSet r I` is proper over the boxes spanned by `I`: its part over a compact set of box
points is compact. -/
theorem pointSet_proper (I : ∀ i : Fin (e + n), IntSimplex (k i) l) :
    ∀ K : Set ((Fin (e + n) → ℝ) × ExtSimplex l), K ⊆ boxFamily I → IsCompact K →
      IsCompact (pointSet r I ∩ Prod.snd ⁻¹' K) := by
  intro K hK hKc
  have h : pointSet r I ∩ Prod.snd ⁻¹' K = (({0} : Set (Fin r → ℝ)) ×ˢ K) ∩
      {x : Total r (e + n) l | x.1 = 0 ∧ ∀ b : Fin e, x.2.1 (Fin.castAdd n b) = 0} := by
    ext x
    constructor
    · rintro ⟨⟨h1, h2, -⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h1, h2⟩
    · rintro ⟨⟨h1, h4⟩, -, h2⟩
      exact ⟨⟨h1, h2, hK h4⟩, h4⟩
  rw [h]
  exact (isCompact_singleton.prod hKc).inter_right isClosed_pointPlane

/-- On an open set of the ambient space that cuts out the boxes spanned by `I`, the set
`pointSet r I` is the fibre of the linear map `ambientPointMap` over `(0, 0, 1)`. -/
theorem exists_isOpen_pointSet (I : ∀ i : Fin (e + n), IntSimplex (k i) l) :
    ∃ W : Set (Ambient r (e + n) l), IsOpen W ∧
      (∀ x : Total r (e + n) l, x.toAmbient ∈ W ↔ x.2 ∈ boxFamily I) ∧
      Total.toAmbient '' pointSet r I ∩ W =
        {z | ambientPointMap r e n l z = (0, 0, 1)} ∩ W := by
  obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box r I
  refine ⟨W, hW, hWI, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hzW⟩
    refine ⟨?_, hzW⟩
    change ambientPointMap r e n l x.toAmbient = (0, 0, 1)
    rw [ambientPointMap_apply]
    exact Prod.ext hx.1 (Prod.ext (funext hx.2.1) x.2.2.2)
  · rintro ⟨hz, hzW⟩
    change ambientPointMap r e n l z = (0, 0, 1) at hz
    rw [ambientPointMap_apply] at hz
    have h1 : z.1 = 0 := congrArg Prod.fst hz
    have h2 : (fun b => z.2.1 (Fin.castAdd n b)) = 0 := congrArg (fun q => q.2.1) hz
    have h3 : ∑ j, z.2.2 j = 1 := congrArg (fun q => q.2.2) hz
    have hxz : Total.toAmbient (r := r) (z.1, z.2.1, ⟨z.2.2, h3⟩) = z := rfl
    exact ⟨⟨(z.1, z.2.1, ⟨z.2.2, h3⟩), ⟨h1, fun b => congrFun h2 b,
      (hWI (z.1, z.2.1, ⟨z.2.2, h3⟩)).1 hzW⟩, hxz⟩, hzW⟩

/-- The target `ℝ^r × ℝ^e × ℝ` of `ambientPointMap` has dimension `r + e + 1`. -/
theorem finrank_pointTarget (r e : ℕ) :
    Module.finrank ℝ ((Fin r → ℝ) × (Fin e → ℝ) × ℝ) = r + e + 1 := by
  simp [Module.finrank_prod, add_assoc]

/-- The projection of `pointSet r I` to the simplex is submersive at each of its points. -/
theorem pointSet_submersion (I : ∀ i : Fin (e + n), IntSimplex (k i) l) :
    ∀ x ∈ pointSet r I, IsSubmersiveOnAt (n + l) (Total.toAmbient '' pointSet r I)
      (simplexProj r (e + n) l) (simplexDirection l) x.toAmbient := by
  intro x hx
  obtain ⟨W, hW, hWI, hMW⟩ := exists_isOpen_pointSet (r := r) I
  refine isSubmersiveOnAt_of_linear (finrank_pointTarget r e)
    (by rw [finrank_ambient]; omega) (ambientPointMap r e n l) ambientPointMap_surjective
    (0, 0, 1) hW hMW ((hWI x).2 hx.2.2) _ _ ⟨x, hx, rfl⟩ (fun v hv => ?_) ?_
  · rw [ambientPointMap_apply] at hv
    exact (mem_simplexDirection _).2 (congrArg (fun t => t.2.2) hv)
  intro h hh
  rw [mem_simplexDirection] at hh
  refine ⟨(0, 0, h), ?_, rfl⟩
  rw [ambientPointMap_apply]
  exact Prod.ext rfl (Prod.ext rfl hh)

/-- If no interval in the first `e` directions contains `0`, the cut projection in any direction `i`
is submersive on `pointSet r I` at each point whose `i`-th box coordinate lies in an interval of
`I i`: such a direction is one of the last `n`, along which the set is a product. -/
theorem pointSet_cut_submersive (I : ∀ i : Fin (e + n), IntSimplex (k i) l)
    (hI : ∀ i : Fin (e + n), (i : ℕ) < e → ∀ j s, ¬ ((I i).a j s ≤ 0 ∧ 0 ≤ (I i).b j s)) :
    ∀ i j, ∀ x ∈ pointSet r I, (I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (I i).b j x.2.2 →
      IsSubmersiveOnAt (n + l) (Total.toAmbient '' pointSet r I) (cutProj r (e + n) l i)
        (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  intro i j x hx h1 h2
  have hie : e ≤ (i : ℕ) := by
    by_contra hlt
    rw [not_le] at hlt
    have hi : Fin.castAdd n ⟨i, hlt⟩ = i := Fin.ext rfl
    have hx0 : x.2.1 i = 0 := hi ▸ hx.2.1 ⟨i, hlt⟩
    rw [hx0] at h1 h2
    exact hI i hlt j x.2.2 ⟨h1, h2⟩
  obtain ⟨W, hW, hWI, hMW⟩ := exists_isOpen_pointSet (r := r) I
  refine isSubmersiveOnAt_of_linear (finrank_pointTarget r e)
    (by rw [finrank_ambient]; omega) (ambientPointMap r e n l) ambientPointMap_surjective
    (0, 0, 1) hW hMW ((hWI x).2 hx.2.2) _ _ ⟨x, hx, rfl⟩ (fun v hv => ?_) ?_
  · rw [ambientPointMap_apply] at hv
    exact ⟨trivial, (mem_simplexDirection _).2 (congrArg (fun t => t.2.2) hv)⟩
  rintro ⟨u, h⟩ huh
  have hh : ∑ j, h j = 0 := (mem_simplexDirection h).1 (Submodule.mem_prod.1 huh).2
  refine ⟨(0, fun j' => if h' : i ≤ j' then u ⟨j', h'⟩ else 0, h), ?_, ?_⟩
  · rw [ambientPointMap_apply]
    refine Prod.ext rfl (Prod.ext (funext fun b => ?_) hh)
    have hb : ¬ i ≤ Fin.castAdd n b := by
      rw [Fin.le_def, Fin.val_castAdd]
      have := b.2
      omega
    simp [hb]
  · refine Prod.ext (funext fun j' => ?_) rfl
    simp [cutProj, j'.2]

/-- The linear map `v ↦ ((v_1, …, v_r), (v_{r+1}, …, v_{r+e}))` on Euclidean space. -/
noncomputable def fibrePointMap (r e n : ℕ) :
    EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) →L[ℝ] (Fin r → ℝ) × (Fin e → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (fun a => v (Sum.inl a), fun b => v (Sum.inr (Fin.castAdd n b)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The value of `fibrePointMap` at a vector. -/
theorem fibrePointMap_apply (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) :
    fibrePointMap r e n v = (fun a => v (Sum.inl a), fun b => v (Sum.inr (Fin.castAdd n b))) :=
  rfl

/-- `fibrePointMap` is surjective. -/
theorem fibrePointMap_surjective : Function.Surjective (fibrePointMap r e n) := by
  rintro ⟨x, y⟩
  refine ⟨WithLp.toLp 2 (Sum.elim x fun j => if h : (j : ℕ) < e then y ⟨j, h⟩ else 0), ?_⟩
  rw [fibrePointMap_apply]
  simp

/-- The coordinate plane `0 × 0 × ℝ^n` of `ℝ^r × ℝ^e × ℝ^n`, as the kernel of the projection to the
first `r + e` coordinates. -/
noncomputable def fibrePointKer (r e n : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) :=
  LinearMap.ker
    (fibrePointMap r e n :
      EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) →ₗ[ℝ] (Fin r → ℝ) × (Fin e → ℝ))

/-- A vector lies in the coordinate plane `fibrePointKer r e n` iff `fibrePointMap` sends it to
`0`. -/
theorem mem_fibrePointKer (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) :
    v ∈ fibrePointKer r e n ↔ fibrePointMap r e n v = 0 :=
  LinearMap.mem_ker

/-- Inside the box over a point `s` of the simplex, the fibre of `pointSet r I` over `s` is the
kernel of `fibrePointMap`. -/
theorem fibre_pointSet_inter (I : ∀ i : Fin (e + n), IntSimplex (k i) l) (s : ExtSimplex l) :
    fibre (pointSet r I) s ∩
        {v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) |
          (fun j => v (Sum.inr j), s) ∈ boxFamily I} =
      {v | fibrePointMap r e n v = 0} ∩
        {v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) |
          (fun j => v (Sum.inr j), s) ∈ boxFamily I} := by
  ext v
  constructor
  · rintro ⟨⟨h1, h2, -⟩, h4⟩
    exact ⟨Prod.ext h1 (funext h2), h4⟩
  · rintro ⟨h, h4⟩
    change fibrePointMap r e n v = 0 at h
    rw [fibrePointMap_apply] at h
    exact ⟨⟨congrArg Prod.fst h, fun b => congrFun (congrArg Prod.snd h) b, h4⟩, h4⟩

/-- Each fibre of `pointSet r I` has, at each of its points, a local equation with `r + e`
components. -/
theorem exists_isLocalEquation_fibre_pointSet (I : ∀ i : Fin (e + n), IntSimplex (k i) l)
    (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))
    (hv : v ∈ fibre (pointSet r I) s) :
    ∃ F : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) → Fin (r + e) → ℝ,
      IsLocalEquation (fibre (pointSet r I) s) v F := by
  obtain ⟨F, hF, -⟩ := exists_isLocalEquation_of_linear (c := r + e)
    (by simp [Module.finrank_prod]) (fibrePointMap r e n) fibrePointMap_surjective 0
    (isOpen_setOf_mem_boxFamily r I s) (fibre_pointSet_inter I s) (x := v) hv.2.2
  exact ⟨F, hF⟩

/-- The tangent space of a fibre of `pointSet r I`, at each of its points, is the coordinate plane
`fibrePointKer r e n`. -/
theorem tangentSpace_fibre_pointSet (I : ∀ i : Fin (e + n), IntSimplex (k i) l)
    (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))
    (hv : v ∈ fibre (pointSet r I) s) :
    tangentSpace (fibre (pointSet r I) s) v = fibrePointKer r e n :=
  tangentSpace_eq_ker_of_linear (fibrePointMap r e n) fibrePointMap_surjective 0
    (isOpen_setOf_mem_boxFamily r I s) (fibre_pointSet_inter I s) hv.2.2 hv

/-- The orthogonal complement of the coordinate plane `0 × 0 × ℝ^n` is the base plane. -/
theorem orthogonal_ker_fibrePointMap : (fibrePointKer r e n)ᗮ = basePlane r e n := by
  ext v
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h j
    have hu : EuclideanSpace.single (Sum.inr (Fin.natAdd e j) : Fin r ⊕ Fin (e + n)) (1 : ℝ) ∈
        fibrePointKer r e n := by
      rw [mem_fibrePointKer, fibrePointMap_apply]
      refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
      · simp
      · have hne : Fin.castAdd n b ≠ Fin.natAdd e j := by
          intro hEq
          have := congrArg Fin.val hEq
          simp at this
          have := b.2
          omega
        simp [hne]
    have := h _ hu
    simpa [EuclideanSpace.inner_single_left] using this
  · intro hv u hu
    rw [mem_fibrePointKer, fibrePointMap_apply] at hu
    have h1 : ∀ a, u (Sum.inl a) = 0 := fun a => congrFun (congrArg Prod.fst hu) a
    have h2 : ∀ b, u (Sum.inr (Fin.castAdd n b)) = 0 := fun b => congrFun (congrArg Prod.snd hu) b
    have h3 : ∀ j : Fin n, v (Sum.inr (Fin.natAdd e j)) = 0 := hv
    simp [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_add, h1, h2, h3]

/-- The base plane `basePlane r e n` has dimension `r + e`. -/
theorem finrank_basePlane : Module.finrank ℝ (basePlane r e n) = r + e := by
  rw [← orthogonal_ker_fibrePointMap]
  have h1 := Submodule.finrank_add_finrank_orthogonal (fibrePointKer r e n)
  have h2 := LinearMap.finrank_range_add_finrank_ker
    (fibrePointMap r e n :
      EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) →ₗ[ℝ] (Fin r → ℝ) × (Fin e → ℝ))
  have h3 : LinearMap.range
      (fibrePointMap r e n :
        EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) →ₗ[ℝ] (Fin r → ℝ) × (Fin e → ℝ)) = ⊤ :=
    LinearMap.range_eq_top.mpr fibrePointMap_surjective
  rw [h3, finrank_top] at h2
  change _ + Module.finrank ℝ (fibrePointKer r e n) = _ at h2
  have h4 : Module.finrank ℝ ((Fin r → ℝ) × (Fin e → ℝ)) = r + e := by
    simp [Module.finrank_prod]
  omega

end HigherTangle
