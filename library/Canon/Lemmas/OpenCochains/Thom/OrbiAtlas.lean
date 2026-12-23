/-
The Thom class of an orbibundle.
-/
import Canon.Lemmas.OpenCochains.Glue
import Canon.Lemmas.OpenCochains.Thom.OrbiChart

/-!
# The Thom class of an orbibundle

An atlas of an orbibundle `q : W → B` of rank `m + 1` consists of countably many charts, as in
`OpenCochains.OrbiChart`, whose domains cover the base and which differ on the fibres by linear
maps.  With coefficients in a field of characteristic zero there is exactly one class in degree
`2 (m + 1)`, relative to the vectors other than zero, which restricts to the class of the origin on
every fibre, and the product with it is an isomorphism.

## Main definitions

* `OpenCochains.OrbiAtlas`: the atlases.
* `OpenCochains.OrbiAtlas.thomClass`: the Thom class.

## Main results

* `OpenCochains.OrbiAtlas.existsUnique_thomClass`.
* `OpenCochains.OrbiAtlas.hasThomIso`: the Thom isomorphism.
* `OpenCochains.OrbiAtlas.map_thomClass`: the Thom class is natural.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

namespace OpenCochains

variable {B W : Type} [TopologicalSpace B] [TopologicalSpace W]

/-- An atlas of an orbibundle `q : W → B` of rank `m + 1`, with `D` the vectors other than zero. -/
structure OrbiAtlas (q : C(W, B)) (D : Set W) (m : ℕ) where
  /-- The charts. -/
  chart : ℕ → OrbiChart q D m
  cover : ∀ b, ∃ i, ∃ x ∈ (chart i).source, (chart i).toBase x = b
  /-- Two charts differ on a fibre by a linear map. -/
  change : ∀ i j, ∀ x ∈ (chart i).source, ∀ y ∈ (chart j).source,
    (chart i).toBase x = (chart j).toBase y →
      ∃ L : (Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ), Function.Injective L ∧
        ∀ v, (chart j).toTotal (y, v) = (chart i).toTotal (x, L v)

variable {q : C(W, B)} {D : Set W} {m : ℕ}

namespace OrbiAtlas

variable (A : OrbiAtlas q D m)

/-- The domain of a chart of the base. -/
def domain (i : ℕ) : Set B :=
  (A.chart i).toBase '' (A.chart i).source

/-- The domains are open. -/
theorem isOpen_domain (i : ℕ) : IsOpen (A.domain i) :=
  (A.chart i).isOpen_image_toBase _ Subset.rfl (A.chart i).isOpen_source

/-- The domains cover the base. -/
theorem iUnion_domain : ⋃ i, A.domain i = univ :=
  eq_univ_of_forall fun b => mem_iUnion.2 (A.cover b)

section Tests

variable (R : Type) [CommRing R]

/-- The value of a relative cochain on a fibre, up to coboundaries. -/
noncomputable def fibreValue (j : Σ i, ↥(A.chart i).source) :
    relativeCochains R W R D (2 * m + 1 + 1) →ₗ[R]
      singularCochain (Fin (m + 1) → ℂ) R (2 * m + 1 + 1) ⧸
        relativeCoboundaries R (Fin (m + 1) → ℂ) R ({0}ᶜ : Set (Fin (m + 1) → ℂ)) (2 * m + 1 + 1) :=
  (Submodule.mkQ _).comp ((singularCochainMap R R _ ((A.chart j.1).fibre j.2)).comp
    (relativeCochains R W R D (2 * m + 1 + 1)).subtype)

/-- The values on the fibres as tests. -/
noncomputable def fibreTests : CochainSystem.PointTests.{0, 0, 0, 0} (pair R q D) (2 * m + 1) where
  Index := Σ i, ↥(A.chart i).source
  point j := (A.chart j.1).toBase j.2
  Value := singularCochain (Fin (m + 1) → ℂ) R (2 * m + 1 + 1) ⧸
    relativeCoboundaries R (Fin (m + 1) → ℂ) R ({0}ᶜ : Set (Fin (m + 1) → ℂ)) (2 * m + 1 + 1)
  test := A.fibreValue R
  test_d j y := (Submodule.Quotient.mk_eq_zero _).2 (mem_relativeCoboundaries_succ_iff.2
    ⟨_, singularCochainMap_mem_relativeCochains_of_mapsTo R R _ _
      ((A.chart j.1).mapsTo_fibre j.2) y.2, by
        change _ = singularCochainMap R R _ _ (singularCoboundary R W R _ y.1)
        rw [singularCochainMap_singularCoboundary]⟩)
  test_vanish j U hj x hx := by
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    have e : singularCochainMap R R _ ((A.chart j.1).fibre j.2) x.1 = 0 :=
      funext fun s => mem_pairVanish_iff.1 hx _ fun t => by
        rw [mem_preimage]
        change q ((A.chart j.1).toTotal (j.2.1, SingularSimplex.toMap s t)) ∈ U
        rw [(A.chart j.1).proj_toTotal _ j.2.2]
        exact hj
    change singularCochainMap R R _ ((A.chart j.1).fibre j.2) x.1 ∈ _
    rw [e]
    exact Submodule.zero_mem _

end Tests

variable {F : Type} [Field F] [CharZero F]

omit [CharZero F] in
/-- The value on a fibre in one chart agrees with the value in another. -/
theorem map_fibre_eq_of_change {i j : ℕ} {x : ↥(A.chart i).source} {y : ↥(A.chart j).source}
    (hxy : (A.chart i).toBase x = (A.chart j).toBase y)
    {a : relativeCochains F W F D (2 * m + 1 + 1)}
    {w₀ : relativeCocycles F (Fin (m + 1) → ℂ) F ({0}ᶜ : Set (Fin (m + 1) → ℂ)) (2 * m + 1 + 1)}
    (h : singularCochainMap F F (2 * m + 1 + 1) ((A.chart i).fibre x) a.1 - w₀.1 ∈
      relativeCoboundaries F (Fin (m + 1) → ℂ) F ({0}ᶜ : Set (Fin (m + 1) → ℂ)) (2 * m + 1 + 1)) :
    singularCochainMap F F (2 * m + 1 + 1) ((A.chart j).fibre y) a.1 - w₀.1 ∈
      relativeCoboundaries F (Fin (m + 1) → ℂ) F ({0}ᶜ : Set (Fin (m + 1) → ℂ))
        (2 * m + 1 + 1) := by
  obtain ⟨L, hL, hc⟩ := A.change i j x.1 x.2 y.1 y.2 hxy
  have e : (A.chart j).fibre y =
      ((A.chart i).fibre x).comp (L : C(Fin (m + 1) → ℂ, Fin (m + 1) → ℂ)) :=
    ContinuousMap.ext hc
  have hm := mapsTo_linear_compl_zero hL
  rw [e, singularCochainMap_comp, LinearMap.comp_apply,
    ← sub_add_sub_cancel _ (singularCochainMap F F (2 * m + 1 + 1)
      (L : C(Fin (m + 1) → ℂ, Fin (m + 1) → ℂ)) w₀.1), ← map_sub]
  exact add_mem (singularCochainMap_mem_relativeCoboundaries hm h)
    ((relativeCohomology.mk_eq_mk_iff (relativeCocycleMap F F (2 * m + 1 + 1) _ hm w₀) w₀).1
      (map_linear_eq F hL hm (Submodule.Quotient.mk w₀)))

omit [CharZero F] in
/-- The restriction of a cochain to a fibre, over a subset of the base. -/
theorem map_fibre_eq_map_fibrePart {i n : ℕ} {V : Set B} (y : ↥((A.chart i).part V))
    (a : relativeCochains F W F D n) :
    singularCochainMap F F n ((A.chart i).fibre ⟨y.1, y.2.1⟩) a.1 =
      singularCochainMap F F n ((A.chart i).fibrePart V y) ((pairRestriction q D V).res n a).1 := by
  change singularCochainMap F F n ((subsetInclusion (q ⁻¹' V)).comp ((A.chart i).fibrePart V y))
    a.1 = _
  rw [singularCochainMap_comp]
  rfl

/-- The properties hold over the open subsets of the domain of a chart. -/
theorem good_of_subset
    {w₀ : relativeCocycles F (Fin (m + 1) → ℂ) F ({0}ᶜ : Set (Fin (m + 1) → ℂ)) (2 * m + 1 + 1)}
    (hw : (Submodule.Quotient.mk w₀ : relativeCohomology F (Fin (m + 1) → ℂ) F
      ({0}ᶜ : Set (Fin (m + 1) → ℂ)) (2 * (m + 1))) = originClass F m)
    {V : Set B} (hV : IsOpen V) {i : ℕ} (hVi : V ⊆ A.domain i) :
    (A.fibreTests F).Good (Submodule.Quotient.mk w₀.1) V := by
  obtain ⟨η, hη, hfib⟩ := (A.chart i).exists_hasThomIso F hV hVi
  refine ⟨fun k hk => CochainSystem.IsExactAt.of_restriction (pairRestriction q D V) ?_,
    fun x hx hx0 => ?_, ?_⟩
  · match k with
    | 0 => exact fun c hc => mem_pairVanish_univ_iff.2 (hη.zero c (mem_pairVanish_univ_iff.1 hc))
    | k + 1 =>
      intro c hc
      obtain ⟨e, he⟩ := hη.primitive k (by omega) c (mem_pairVanish_univ_iff.1 hc)
      exact ⟨e, mem_pairVanish_univ_iff.2 (sub_eq_zero.2 he)⟩
  · let r := pairRestriction (R := F) q D V
    have hcyc : singularCoboundary F ↥(q ⁻¹' V) F (2 * m + 1 + 1) (r.res (2 * m + 1 + 1) x).1 =
        0 := by
      have h := (r.mem_iff (2 * m + 1 + 2) _).2 hx
      rw [show r.res (2 * m + 1 + 2) ((pair F q D).d (2 * m + 1 + 1) x) = _ from
        r.res_d (2 * m + 1 + 1) x] at h
      exact mem_pairVanish_univ_iff.1 h
    let χ : relativeCocycles F ↥(q ⁻¹' V) F (Subtype.val ⁻¹' D) (2 * m + 1 + 1) :=
      ⟨_, (r.res (2 * m + 1 + 1) x).2, hcyc⟩
    have hχ : (Submodule.Quotient.mk χ :
        relativeCohomology F ↥(q ⁻¹' V) F (Subtype.val ⁻¹' D) (2 * m + 1 + 1)) = 0 :=
      hη.eq_zero_of_fibres (A.chart i).mapsTo_fibrePart
        ((A.chart i).surjective_basePartMap hVi)
        (fun y v => (A.chart i).overMap_totalPartMap V (y, v))
        (fun y r hr => eq_zero_of_smul_originClass (m := m) (by rw [← hfib y]; exact hr)) _
        fun y => (relativeCohomology.mk_eq_zero_iff (relativeCocycleMap F F (2 * m + 1 + 1) _
          ((A.chart i).mapsTo_fibrePart y) χ)).2 (by
            have h := (Submodule.Quotient.mk_eq_zero _).1 (hx0 ⟨i, ⟨y.1, y.2.1⟩⟩ y.2.2)
            change singularCochainMap F F (2 * m + 1 + 1) ((A.chart i).fibre ⟨y.1, y.2.1⟩) x.1 ∈
              _ at h
            rw [A.map_fibre_eq_map_fibrePart y x] at h
            exact h)
    obtain ⟨y', hy', hyd⟩ := mem_relativeCoboundaries_succ_iff.1
      ((relativeCohomology.mk_eq_zero_iff χ).1 hχ)
    obtain ⟨y, hy⟩ := r.surjective (2 * m + 1) ⟨y', hy'⟩
    refine ⟨y, (r.mem_iff (2 * m + 1 + 1) _).1 (mem_pairVanish_univ_iff.2 ?_)⟩
    rw [map_sub, show r.res (2 * m + 1 + 1) ((pair F q D).d (2 * m + 1) y) = _ from
      r.res_d (2 * m + 1) y, hy]
    exact sub_eq_zero.2 hyd.symm
  · let r := pairRestriction (R := F) q D V
    obtain ⟨a, ha⟩ := r.surjective (2 * m + 1 + 1) ⟨η.1, η.2.1⟩
    refine ⟨a, (r.mem_iff (2 * m + 1 + 2) _).1 (mem_pairVanish_univ_iff.2 ?_),
      fun ⟨j, x⟩ hx => (Submodule.Quotient.eq _).2 ?_⟩
    · rw [show r.res (2 * m + 1 + 2) ((pair F q D).d (2 * m + 1 + 1) a) = _ from
        r.res_d (2 * m + 1 + 1) a, ha]
      exact η.2.2
    · obtain ⟨y, hy⟩ := (A.chart i).surjective_basePartMap hVi ⟨_, hx⟩
      refine A.map_fibre_eq_of_change (i := i) (x := ⟨y.1, y.2.1⟩) (congrArg Subtype.val hy) ?_
      rw [A.map_fibre_eq_map_fibrePart y a, ha]
      exact (relativeCohomology.mk_eq_mk_iff (relativeCocycleMap F F (2 * m + 1 + 1) _
        ((A.chart i).mapsTo_fibrePart y) η) w₀).1 ((hfib y).trans hw.symm)

variable (F)

/-- **The Thom class.**  There is exactly one class of `(W, D)` that restricts to the class of the
origin on every fibre. -/
theorem existsUnique_thomClass :
    ∃! u : relativeCohomology F W F D (2 * (m + 1)), ∀ i (x : ↥(A.chart i).source),
      relativeCohomology.map F F (2 * (m + 1)) ((A.chart i).fibre x) ((A.chart i).mapsTo_fibre x)
        u = originClass F m := by
  obtain ⟨w₀, hw⟩ := Submodule.Quotient.mk_surjective _ (originClass F m)
  obtain ⟨-, huniq, a, ha, haw⟩ := CochainSystem.PointTests.good_univ (T := A.fibreTests F)
    A.isOpen_domain A.iUnion_domain fun _ _ hV hVi => A.good_of_subset hw hV hVi
  have ha' : singularCoboundary F W F (2 * m + 1 + 1) a.1 = 0 := mem_pairVanish_univ_iff.1 ha
  refine ⟨Submodule.Quotient.mk ⟨a.1, a.2, ha'⟩, fun i x => ?_, fun u h => ?_⟩
  · rw [← hw]
    exact (relativeCohomology.mk_eq_mk_iff (relativeCocycleMap F F (2 * m + 1 + 1) _
      ((A.chart i).mapsTo_fibre x) ⟨a.1, a.2, ha'⟩) w₀).2
        ((Submodule.Quotient.eq _).1 (haw ⟨i, x⟩ trivial))
  · obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨y, hy⟩ := huniq (⟨ψ.1, ψ.2.1⟩ - a) (mem_pairVanish_univ_iff.2 (by
        change singularCoboundary F W F (2 * m + 1 + 1) (ψ.1 - a.1) = 0
        rw [map_sub, show singularCoboundary F W F (2 * m + 1 + 1) ψ.1 = 0 from ψ.2.2, ha',
          sub_zero]))
      (fun j hj => by
        have h' := h j.1 j.2
        rw [← hw] at h'
        rw [map_sub]
        exact sub_eq_zero.2 (((Submodule.Quotient.eq _).2
          ((relativeCohomology.mk_eq_mk_iff (relativeCocycleMap F F (2 * m + 1 + 1) _
            ((A.chart j.1).mapsTo_fibre j.2) ψ) w₀).1 h')).trans (haw j hj).symm))
    exact (relativeCohomology.mk_eq_mk_iff ψ ⟨a.1, a.2, ha'⟩).2
      (mem_relativeCoboundaries_succ_iff.2
        ⟨y.1, y.2, (sub_eq_zero.1 (mem_pairVanish_univ_iff.1 hy)).symm⟩)

/-- The Thom class of the atlas. -/
noncomputable def thomClass : relativeCohomology F W F D (2 * (m + 1)) :=
  (A.existsUnique_thomClass F).choose

/-- The Thom class restricts to the class of the origin on each fibre. -/
theorem map_fibre_thomClass (i : ℕ) (x : ↥(A.chart i).source) :
    relativeCohomology.map F F (2 * (m + 1)) ((A.chart i).fibre x) ((A.chart i).mapsTo_fibre x)
      (A.thomClass F) = originClass F m :=
  (A.existsUnique_thomClass F).choose_spec.1 i x

variable {F}

/-- The Thom class is the only class with this property. -/
theorem eq_thomClass {u : relativeCohomology F W F D (2 * (m + 1))}
    (h : ∀ i (x : ↥(A.chart i).source), relativeCohomology.map F F (2 * (m + 1))
      ((A.chart i).fibre x) ((A.chart i).mapsTo_fibre x) u = originClass F m) :
    u = A.thomClass F :=
  (A.existsUnique_thomClass F).choose_spec.2 u h

/-- **The Thom isomorphism.** -/
theorem hasThomIso (η : relativeCocycles F W F D (2 * m + 1 + 1))
    (hη : (Submodule.Quotient.mk η : relativeCohomology F W F D (2 * (m + 1))) = A.thomClass F) :
    HasThomIso q η := by
  refine hasThomIso_of_cover A.isOpen_domain A.iUnion_domain fun i V hV hVi => ?_
  obtain ⟨θ, hθ, hfib⟩ := (A.chart i).exists_hasThomIso F hV hVi
  refine hθ.congr (sub_eq_zero.1 (hθ.eq_zero_of_fibres (A.chart i).mapsTo_fibrePart
    ((A.chart i).surjective_basePartMap hVi)
    (fun y v => (A.chart i).overMap_totalPartMap V (y, v))
    (fun y r hr => eq_zero_of_smul_originClass (m := m) (by rw [← hfib y]; exact hr)) _
    fun y => ?_))
  rw [map_sub, sub_eq_zero]
  refine (hfib y).trans ((A.map_fibre_thomClass F i ⟨y.1, y.2.1⟩).symm.trans ?_)
  rw [← hη]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (A.map_fibre_eq_map_fibrePart y ⟨η.1, η.2.1⟩))

variable {B' W' : Type} [TopologicalSpace B'] [TopologicalSpace W'] {q' : C(W', B')} {D' : Set W'}

/-- **The Thom class is natural**: a map of total spaces which is a linear isomorphism on the fibres
pulls the Thom class back to the Thom class. -/
theorem map_thomClass (A' : OrbiAtlas q' D' m) (f : C(W', W)) (hf : MapsTo f D' D)
    (h : ∀ i, ∀ x ∈ (A'.chart i).source, ∃ j, ∃ y ∈ (A.chart j).source,
      ∃ L : (Fin (m + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ), Function.Injective L ∧
        ∀ v, f ((A'.chart i).toTotal (x, v)) = (A.chart j).toTotal (y, L v)) :
    relativeCohomology.map F F (2 * (m + 1)) f hf (A.thomClass F) = A'.thomClass F := by
  refine A'.eq_thomClass fun i x => ?_
  obtain ⟨j, y, hy, L, hL, hc⟩ := h i x.1 x.2
  have hm : MapsTo (((A.chart j).fibre ⟨y, hy⟩).comp (L : C(Fin (m + 1) → ℂ, Fin (m + 1) → ℂ)))
      ({0}ᶜ : Set (Fin (m + 1) → ℂ)) D :=
    ((A.chart j).mapsTo_fibre ⟨y, hy⟩).comp (mapsTo_linear_compl_zero hL)
  have hc' : f.comp ((A'.chart i).fibre x) =
      ((A.chart j).fibre ⟨y, hy⟩).comp (L : C(Fin (m + 1) → ℂ, Fin (m + 1) → ℂ)) :=
    ContinuousMap.ext hc
  rw [relativeCohomology.map_map F F _ f _ hf _ _ (hc' ▸ hm),
    LinearMap.congr_fun (relativeCohomology.map_congr F F _ _ hm hc'),
    ← relativeCohomology.map_map F F _ ((A.chart j).fibre ⟨y, hy⟩) _
      ((A.chart j).mapsTo_fibre ⟨y, hy⟩) (mapsTo_linear_compl_zero hL), A.map_fibre_thomClass,
    map_linear_eq F hL]

end OrbiAtlas

end OpenCochains
