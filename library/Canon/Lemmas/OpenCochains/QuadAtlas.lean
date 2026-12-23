/-
The Thom class of a complex plane bundle given by an atlas.
-/
import Canon.Lemmas.OpenCochains.Glue
import Canon.Lemmas.OpenCochains.QuadClass
import Canon.Lemmas.OpenCochains.ThomClass

/-!
# The Thom class of a complex plane bundle

A map `q : W → B` with a countable atlas of charts `U × (ℂ × ℂ) ≃ q⁻¹(U)` that change by linear
automorphisms on each fibre and take the points off the zero section onto the part over `U` of a
subset `D` of `W` has exactly one class in `H^4(W, D)` that restricts to the class of the origin
on every fibre, and the product with a representative of it is an isomorphism
`H^n(B) ≅ H^(n + 4)(W, D)`.

## Main definitions

* `OpenCochains.QuadAtlas q D`: such an atlas.
* `OpenCochains.QuadAtlas.thomClass`: the class.

## Main results

* `OpenCochains.QuadAtlas.existsUnique_thomClass`.
* `OpenCochains.QuadAtlas.isExactAt_cone_quadHom`: the Thom isomorphism.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

namespace OpenCochains

variable {R : Type} [CommRing R] {B W : Type} [TopologicalSpace B] [TopologicalSpace W]

/-- An atlas of a complex plane bundle `q : W → B` with `D` the points off the zero section. -/
structure QuadAtlas (q : C(W, B)) (D : Set W) where
  /-- The domains of the charts. -/
  U : ℕ → Set B
  isOpen : ∀ i, IsOpen (U i)
  cover : ⋃ i, U i = univ
  /-- The charts. -/
  chart : ∀ i, ↥(U i) × (ℂ × ℂ) ≃ₜ ↥(q ⁻¹' U i)
  proj_chart : ∀ i p, q (chart i p).1 = p.1.1
  mem_iff : ∀ i p, (chart i p).1 ∈ D ↔ p.2 ≠ 0
  change : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
    ∃ L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ), Function.Injective L ∧
      ∀ z, (chart j (⟨x, hj⟩, z)).1 = (chart i (⟨x, hi⟩, L z)).1

namespace QuadAtlas

variable {q : C(W, B)} {D : Set W} (A : QuadAtlas q D)

/-- The fibre at a point, in a chart. -/
noncomputable def fibre (i : ℕ) (x : ↥(A.U i)) : C(ℂ × ℂ, W) :=
  ⟨fun z => (A.chart i (x, z)).1, by fun_prop⟩

/-- A fibre lies over its point. -/
theorem proj_fibre (i : ℕ) (x : ↥(A.U i)) (z : ℂ × ℂ) : q (A.fibre i x z) = x.1 :=
  A.proj_chart i (x, z)

/-- A fibre respects the points off the zero section. -/
theorem mapsTo_fibre (i : ℕ) (x : ↥(A.U i)) : MapsTo (A.fibre i x) offQuad D :=
  fun _ hz => (A.mem_iff i _).2 (mem_offQuad_iff.1 hz)

section Chart

variable {V : Set B} {i : ℕ} (hV : V ⊆ A.U i)

/-- A chart sends the part over a subset into the part over it. -/
theorem chart_mem (p : ↥V × (ℂ × ℂ)) : (A.chart i (⟨p.1.1, hV p.1.2⟩, p.2)).1 ∈ q ⁻¹' V := by
  change q _ ∈ V
  rw [A.proj_chart]
  exact p.1.2

/-- The chart over a subset of a domain, on `(V × ℂ) × ℂ`. -/
noncomputable def chartOn : (↥V × ℂ) × ℂ ≃ₜ ↥(q ⁻¹' V) where
  toFun p := ⟨(A.chart i (⟨p.1.1.1, hV p.1.1.2⟩, (p.1.2, p.2))).1,
    A.chart_mem hV (p.1.1, (p.1.2, p.2))⟩
  invFun y := ((⟨((A.chart i).symm ⟨y.1, hV y.2⟩).1.1, by
    rw [← A.proj_chart i, Homeomorph.apply_symm_apply]
    exact y.2⟩, ((A.chart i).symm ⟨y.1, hV y.2⟩).2.1), ((A.chart i).symm ⟨y.1, hV y.2⟩).2.2)
  left_inv p := by
    have e : (A.chart i).symm ⟨(A.chart i (⟨p.1.1.1, hV p.1.1.2⟩, (p.1.2, p.2))).1,
        hV (A.chart_mem hV (p.1.1, (p.1.2, p.2)))⟩ = (⟨p.1.1.1, hV p.1.1.2⟩, (p.1.2, p.2)) :=
      (A.chart i).symm_apply_apply _
    exact Prod.ext (Prod.ext (Subtype.ext (congrArg (fun t : ↥(A.U i) × (ℂ × ℂ) => t.1.1) e))
      (congrArg (fun t : ↥(A.U i) × (ℂ × ℂ) => t.2.1) e))
      (congrArg (fun t : ↥(A.U i) × (ℂ × ℂ) => t.2.2) e)
  right_inv y := Subtype.ext <| by
    change (A.chart i (⟨((A.chart i).symm ⟨y.1, hV y.2⟩).1.1, _⟩, _)).1 = y.1
    rw [Homeomorph.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The chart lies over the subset. -/
theorem overMap_chartOn (p : (↥V × ℂ) × ℂ) : overMap q V (A.chartOn hV p) = doubleProj ↥V p :=
  Subtype.ext (A.proj_chart i _)

/-- The chart sends the points off the zero section onto the part of `D`. -/
theorem preimage_chartOn : offDouble ↥V = A.chartOn hV ⁻¹' (Subtype.val ⁻¹' D) :=
  Set.ext fun p => ((mem_offDouble_iff p).trans mem_offQuad_iff).trans
    (A.mem_iff i (⟨p.1.1.1, hV p.1.1.2⟩, (p.1.2, p.2))).symm

variable (R) in
/-- Restriction to a chart. -/
noncomputable def chartRestriction :
    CochainSystem.Restriction (pair R q D) (pair R (doubleProj ↥V) (offDouble ↥V)) V :=
  (pairRestriction q D V).trans
    (homeomorphRestriction (f := overMap q V) (h := A.chartOn hV) (A.preimage_chartOn hV))

/-- Restriction to a chart, on cochains. -/
theorem chartRestriction_res (n : ℕ) (x : relativeCochains R W R D n) :
    ((A.chartRestriction R hV).res n x).1 = singularCochainMap R R n
      ((subsetInclusion (q ⁻¹' V)).comp
        (A.chartOn hV : C((↥V × ℂ) × ℂ, ↥(q ⁻¹' V)))) x.1 := by
  rw [singularCochainMap_comp]
  rfl

/-- The fibres of a chart. -/
theorem fibre_eq_comp (x : ↥V) :
    A.fibre i ⟨x.1, hV x.2⟩ = ((subsetInclusion (q ⁻¹' V)).comp
      (A.chartOn hV : C((↥V × ℂ) × ℂ, ↥(q ⁻¹' V)))).comp (doubleFibre x) :=
  rfl

end Chart

/-- The value of a relative cochain on a fibre, up to coboundaries. -/
noncomputable def fibreValue (j : Σ i, ↥(A.U i)) : relativeCochains R W R D 4 →ₗ[R]
    singularCochain (ℂ × ℂ) R 4 ⧸ relativeCoboundaries R (ℂ × ℂ) R offQuad 4 :=
  (Submodule.mkQ _).comp ((singularCochainMap R R 4 (A.fibre j.1 j.2)).comp
    (relativeCochains R W R D 4).subtype)

variable (R) in
/-- The values on the fibres as tests. -/
noncomputable def fibreTests : CochainSystem.PointTests.{0, 0, 0, 0} (pair R q D) 3 where
  Index := Σ i, ↥(A.U i)
  point j := j.2.1
  Value := singularCochain (ℂ × ℂ) R 4 ⧸ relativeCoboundaries R (ℂ × ℂ) R offQuad 4
  test := A.fibreValue
  test_d j y := (Submodule.Quotient.mk_eq_zero _).2 (mem_relativeCoboundaries_succ_iff.2
    ⟨_, singularCochainMap_mem_relativeCochains_of_mapsTo R R 3 _ (A.mapsTo_fibre j.1 j.2) y.2,
      by
        change _ = singularCochainMap R R 4 _ (singularCoboundary R W R 3 y.1)
        rw [singularCochainMap_singularCoboundary]⟩)
  test_vanish j U hj x hx := by
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    have e : singularCochainMap R R 4 (A.fibre j.1 j.2) x.1 = 0 :=
      funext fun s => mem_pairVanish_iff.1 hx _ fun t => by
        rw [mem_preimage]
        change q (A.fibre j.1 j.2 (SingularSimplex.toMap s t)) ∈ U
        rw [A.proj_fibre]
        exact hj
    change singularCochainMap R R 4 (A.fibre j.1 j.2) x.1 ∈ _
    rw [e]
    exact Submodule.zero_mem _

variable {A} (w₀ : relativeCocycles R (ℂ × ℂ) R offQuad 4)
  (hw : (Submodule.Quotient.mk w₀ : relativeCohomology R (ℂ × ℂ) R offQuad 4) = quadClass R)

include hw

/-- A representative of the class of the origin is invariant up to coboundaries. -/
theorem linear_sub_mem {L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} (hL : Function.Injective L) :
    singularCochainMap R R 4 (L : C(ℂ × ℂ, ℂ × ℂ)) w₀.1 - w₀.1 ∈
      relativeCoboundaries R (ℂ × ℂ) R offQuad 4 := by
  have h : relativeCohomology.map R R 4 (L : C(ℂ × ℂ, ℂ × ℂ)) (mapsTo_linear_offQuad hL)
      (Submodule.Quotient.mk w₀) = Submodule.Quotient.mk w₀ := by
    rw [hw]
    exact map_linear_quadClass R hL _
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff] at h
  exact h

omit hw in
/-- The value on a fibre in one chart is the transformed value in another. -/
theorem fibreValue_change {i j : ℕ} {x : B} (hi : x ∈ A.U i) (hj : x ∈ A.U j)
    (a : relativeCochains R W R D 4) {w : singularCochain (ℂ × ℂ) R 4}
    (hw : ∀ L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ), Function.Injective L →
      singularCochainMap R R 4 (L : C(ℂ × ℂ, ℂ × ℂ)) w - w ∈
        relativeCoboundaries R (ℂ × ℂ) R offQuad 4)
    (h : singularCochainMap R R 4 (A.fibre i ⟨x, hi⟩) a.1 - w ∈
      relativeCoboundaries R (ℂ × ℂ) R offQuad 4) :
    singularCochainMap R R 4 (A.fibre j ⟨x, hj⟩) a.1 - w ∈
      relativeCoboundaries R (ℂ × ℂ) R offQuad 4 := by
  obtain ⟨L, hL, hc⟩ := A.change i j x hi hj
  have e : A.fibre j ⟨x, hj⟩ = (A.fibre i ⟨x, hi⟩).comp (L : C(ℂ × ℂ, ℂ × ℂ)) :=
    ContinuousMap.ext hc
  obtain ⟨y, hy, hyd⟩ := mem_relativeCoboundaries_succ_iff.1 h
  rw [e, singularCochainMap_comp, LinearMap.comp_apply,
    ← sub_add_sub_cancel (singularCochainMap R R 4 (L : C(ℂ × ℂ, ℂ × ℂ)) _)
      (singularCochainMap R R 4 (L : C(ℂ × ℂ, ℂ × ℂ)) w) w, ← map_sub, ← hyd,
    singularCochainMap_singularCoboundary]
  exact add_mem (mem_relativeCoboundaries_succ_iff.2 ⟨_,
    singularCochainMap_mem_relativeCochains_of_mapsTo R R 3 _ (mapsTo_linear_offQuad hL) hy, rfl⟩)
    (hw L hL)

/-- The properties hold in the open subsets of a chart domain. -/
theorem good_of_subset {V : Set B} {i : ℕ} (hV : V ⊆ A.U i) :
    (A.fibreTests R).Good (Submodule.Quotient.mk w₀.1) V := by
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (doubleClass R ↥V)
  have hfib : ∀ (x : relativeCochains R W R D 4) (b : ↥V),
      singularCochainMap R R 4 (A.fibre i ⟨b.1, hV b.2⟩) x.1 =
        singularCochainMap R R 4 (doubleFibre b) ((A.chartRestriction R hV).res 4 x).1 :=
    fun x b => by
      rw [A.chartRestriction_res hV, A.fibre_eq_comp hV b, singularCochainMap_comp,
        LinearMap.comp_apply]
  have hcone := isExactAt_cone_double η hη
  refine ⟨fun m hm => CochainSystem.IsExactAt.of_restriction (A.chartRestriction R hV) ?_,
    fun x hx hx0 => ?_, ?_⟩
  · match m with
    | 0 => exact CochainSystem.isExactAt_zero_of_isExactAt_cone _ (hcone 0)
    | k + 1 =>
      intro c hc
      obtain ⟨a, e, -, he⟩ := CochainSystem.surjective_of_isExactAt_cone _ (hcone (k + 1)) hc
      have h0 : (quadHom (doubleProj ↥V) η).app k a = 0 := by
        match k, hm with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
        | k + 3, hm => omega
      rw [h0, sub_zero] at he
      exact ⟨e, he⟩
  · let r := A.chartRestriction R hV
    have hcyc : singularCoboundary R ((↥V × ℂ) × ℂ) R 4 (r.res 4 x).1 = 0 := by
      have h := (r.mem_iff 5 _).2 hx
      rw [show r.res 5 ((pair R q D).d 4 x) = _ from r.res_d 4 x] at h
      exact mem_pairVanish_univ_iff.1 h
    let χ : relativeCocycles R ((↥V × ℂ) × ℂ) R (offDouble ↥V) 4 := ⟨_, (r.res 4 x).2, hcyc⟩
    have hχ : (Submodule.Quotient.mk χ :
        relativeCohomology R ((↥V × ℂ) × ℂ) R (offDouble ↥V) 4) = 0 :=
      eq_zero_of_forall_doubleFibre _ fun b => by
        rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff]
        have h := (Submodule.Quotient.mk_eq_zero _).1 (hx0 ⟨i, ⟨b.1, hV b.2⟩⟩ b.2)
        change singularCochainMap R R 4 (A.fibre i _) x.1 ∈ _ at h
        rw [hfib] at h
        exact h
    obtain ⟨y', hy', hyd⟩ := mem_relativeCoboundaries_succ_iff.1
      ((relativeCohomology.mk_eq_zero_iff χ).1 hχ)
    obtain ⟨y, hy⟩ := r.surjective 3 ⟨y', hy'⟩
    refine ⟨y, (r.mem_iff 4 _).1 (mem_pairVanish_univ_iff.2 ?_)⟩
    rw [map_sub, show r.res 4 ((pair R q D).d 3 y) = _ from r.res_d 3 y, hy]
    exact sub_eq_zero.2 hyd.symm
  · obtain ⟨a, ha⟩ := (A.chartRestriction R hV).surjective 4 ⟨η.1, η.2.1⟩
    refine ⟨a, ((A.chartRestriction R hV).mem_iff 5 _).1 (mem_pairVanish_univ_iff.2 ?_),
      fun ⟨j, x⟩ hx => (Submodule.Quotient.eq _).2 (fibreValue_change (i := i) (hV hx) x.2 a
        (fun L hL => linear_sub_mem w₀ hw hL) ?_)⟩
    · rw [show (A.chartRestriction R hV).res 5 ((pair R q D).d 4 a) = _ from
        (A.chartRestriction R hV).res_d 4 a, ha]
      exact η.2.2
    · change singularCochainMap R R 4 (A.fibre i ⟨(⟨x.1, hx⟩ : ↥V).1, hV hx⟩) a.1 - _ ∈ _
      rw [hfib a ⟨x.1, hx⟩, ha]
      have h := map_doubleFibre_doubleClass R (⟨x.1, hx⟩ : ↥V)
      rw [← hη, ← hw] at h
      exact (relativeCohomology.mk_eq_mk_iff _ _).1 h

/-- The properties hold over the whole base. -/
theorem good_univ : (A.fibreTests R).Good (Submodule.Quotient.mk w₀.1) univ :=
  CochainSystem.PointTests.good_univ (T := A.fibreTests R) A.isOpen A.cover
    fun _ _ _ hsub => good_of_subset w₀ hw hsub

omit hw

variable (A)

/-- **The Thom class.**  There is exactly one class of `(W, D)` that restricts to the class of
the origin on every fibre. -/
theorem existsUnique_thomClass :
    ∃! u : relativeCohomology R W R D 4, ∀ (i : ℕ) (x : ↥(A.U i)),
      relativeCohomology.map R R 4 (A.fibre i x) (A.mapsTo_fibre i x) u = quadClass R := by
  obtain ⟨w₀, hw⟩ := Submodule.Quotient.mk_surjective _ (quadClass R)
  obtain ⟨-, huniq, a, ha, haw⟩ := good_univ (A := A) w₀ hw
  let χ : relativeCocycles R W R D 4 := ⟨a.1, a.2, mem_pairVanish_univ_iff.1 ha⟩
  have hu : ∀ (i : ℕ) (x : ↥(A.U i)), relativeCohomology.map R R 4 (A.fibre i x)
      (A.mapsTo_fibre i x) (Submodule.Quotient.mk χ) = quadClass R := fun i x => by
    rw [← hw, relativeCohomology.map_mk]
    exact (relativeCohomology.mk_eq_mk_iff _ _).2
      ((Submodule.Quotient.eq _).1 (haw ⟨i, x⟩ trivial))
  refine ⟨Submodule.Quotient.mk χ, hu, fun u h => ?_⟩
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨y, hy⟩ := huniq (⟨ψ.1, ψ.2.1⟩ - a) (mem_pairVanish_univ_iff.2 (by
      change singularCoboundary R W R 4 (ψ.1 - a.1) = 0
      rw [map_sub, show singularCoboundary R W R 4 ψ.1 = 0 from ψ.2.2,
        show singularCoboundary R W R 4 a.1 = 0 from mem_pairVanish_univ_iff.1 ha, sub_zero]))
    (fun j hj => by
      have h' := h j.1 j.2
      rw [← hw, relativeCohomology.map_mk] at h'
      rw [map_sub]
      exact sub_eq_zero.2 (((Submodule.Quotient.eq _).2
        ((relativeCohomology.mk_eq_mk_iff _ _).1 h')).trans (haw j hj).symm))
  rw [relativeCohomology.mk_eq_mk_iff]
  exact mem_relativeCoboundaries_succ_iff.2
    ⟨y.1, y.2, (sub_eq_zero.1 (mem_pairVanish_univ_iff.1 hy)).symm⟩

variable (R) in
/-- The Thom class of the atlas. -/
noncomputable def thomClass : relativeCohomology R W R D 4 :=
  (A.existsUnique_thomClass (R := R)).choose

/-- The Thom class restricts to the class of the origin on each fibre. -/
theorem map_fibre_thomClass (i : ℕ) (x : ↥(A.U i)) :
    relativeCohomology.map R R 4 (A.fibre i x) (A.mapsTo_fibre i x) (A.thomClass R) =
      quadClass R :=
  (A.existsUnique_thomClass (R := R)).choose_spec.1 i x

/-- The Thom class is the only class with this property. -/
theorem eq_thomClass {u : relativeCohomology R W R D 4}
    (h : ∀ (i : ℕ) (x : ↥(A.U i)),
      relativeCohomology.map R R 4 (A.fibre i x) (A.mapsTo_fibre i x) u = quadClass R) :
    u = A.thomClass R :=
  (A.existsUnique_thomClass (R := R)).choose_spec.2 u h

/-- **The Thom isomorphism.**  The cone of the product with a representative of the Thom class
is exact over the whole base. -/
theorem isExactAt_cone_quadHom (η : relativeCocycles R W R D 4)
    (hη : (Submodule.Quotient.mk η : relativeCohomology R W R D 4) = A.thomClass R) (n : ℕ) :
    (CochainSystem.cone (quadHom q η)).IsExactAt univ n := by
  refine CochainSystem.isExactAt_univ A.isOpen A.cover (n := n) (fun i V _ hV m _ => ?_) n le_rfl
  refine isExactAt_quadHom_of_restrict q ?_
  let η' : relativeCocycles R ((↥V × ℂ) × ℂ) R (offDouble ↥V) 4 :=
    relativeCocycleMap R R 4 (A.chartOn hV : C((↥V × ℂ) × ℂ, ↥(q ⁻¹' V)))
      (fun p hp => by rw [A.preimage_chartOn hV] at hp; exact hp) (restrictCocycle q V η)
  refine isExactAt_quadHom_of_homeomorph (h := A.chartOn hV)
    (f' := doubleProj ↥V) (η' := η')
    (fun p => (A.overMap_chartOn hV p).symm) (A.preimage_chartOn hV) rfl
    (isExactAt_cone_double η' (eq_of_forall_doubleFibre _ _ fun b => ?_) m)
  rw [map_doubleFibre_doubleClass, ← A.map_fibre_thomClass i ⟨b.1, hV b.2⟩, ← hη]
  rfl

end QuadAtlas

end OpenCochains
