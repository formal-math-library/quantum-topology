/-
The homology of the complement of arcs across a convex body.
-/
import Canon.Lemmas.SingularHomology.BoundaryArcManifold
import Canon.Lemmas.SingularHomology.KnotComplement
import Canon.Lemmas.SingularHomology.PuncturedBallEuler

/-!
# Arcs across a convex body

Let disjoint arcs run across a convex body of dimension `d`, in its interior except at their ends.
In positive degrees the homology of their complement is, for each arc, that of a sphere of dimension
`d - 1` shifted by one degree.  The arcs may be wild.

## Main results

* `SingularHomology.isAcyclic_compl_arc_of_convex`: an arc with one end on the boundary.
* `SingularHomology.nonempty_iso_homology_compl_arc`: an arc with both ends on the boundary.
* `SingularHomology.nonempty_linearEquiv_homology_compl_arcs`: disjoint arcs.
-/

universe v t

open CategoryTheory Limits AlgebraicTopology Set Metric Topology
open scoped unitInterval

namespace SingularHomology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}

/-- The points of a convex body other than a given boundary point form a contractible space. -/
theorem contractibleSpace_compl_of_notMem_interior (hX : Convex ℝ X) (hne : (interior X).Nonempty)
    {q : X} (hq : (q : E) ∉ interior X) : ContractibleSpace ({q}ᶜ : Set X) := by
  obtain ⟨c, hc⟩ := hne
  have hs : StarConvex ℝ c (X \ {(q : E)}) := by
    refine (starConvex_iff_forall_pos (show c ∈ X \ {(q : E)} from
      ⟨interior_subset hc, fun h => hq (h ▸ hc)⟩)).2 fun x hx a b ha hb hab =>
        ⟨hX (interior_subset hc) hx.1 ha.le hb.le hab, fun h => hq ?_⟩
    rw [← show _ = (q : E) from h]
    exact hX.combo_interior_self_mem_interior hc hx.1 ha hb.le hab
  have : ContractibleSpace ↥(X \ {(q : E)}) :=
    hs.contractibleSpace ⟨c, interior_subset hc, fun h => hq (h ▸ hc)⟩
  let e : ({q}ᶜ : Set X) ≃ₜ ↥(X \ {(q : E)}) :=
    { toFun := fun x => ⟨x.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩
      invFun := fun x => ⟨⟨x, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact e.contractibleSpace

/-- The interior of a set, as a chart with values in the sphere. -/
theorem exists_interiorChart [FiniteDimensional ℝ E] (hne : (interior X).Nonempty) :
    ∃ e : OpenPartialHomeomorph X
        (sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1),
      e.source = Subtype.val ⁻¹' interior X := by
  classical
  obtain ⟨c, hc⟩ := hne
  let f : E → X := fun x => if h : x ∈ X then ⟨x, h⟩ else ⟨c, interior_subset hc⟩
  have hf : ∀ x ∈ X, (f x : E) = x := fun x hx => by simp [f, hx]
  let i : OpenPartialHomeomorph X E :=
    { toFun := Subtype.val
      invFun := f
      source := Subtype.val ⁻¹' interior X
      target := interior X
      map_source' := fun _ hx => hx
      map_target' := fun x hx => show (f x : E) ∈ _ from (hf x (interior_subset hx)).symm ▸ hx
      left_inv' := fun x _ => Subtype.ext (hf x x.2)
      right_inv' := fun x hx => hf x (interior_subset hx)
      open_source := isOpen_interior.preimage continuous_subtype_val
      open_target := isOpen_interior
      continuousOn_toFun := continuous_subtype_val.continuousOn
      continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2
        (continuousOn_id.congr fun x hx => hf x (interior_subset hx)) }
  refine ⟨(i.trans toEuclidean.toHomeomorph.toOpenPartialHomeomorph).trans
    (TopManifold.sphereChart _).symm, ?_⟩
  simp [i, TopManifold.sphereChart_target]

variable {R : Type v} [CommRing R] (M : ModuleCat.{t} R)

/-- An arc that starts on the boundary of a convex body and runs in its interior afterwards has
acyclic complement. -/
theorem isAcyclic_compl_arc_of_convex [Nontrivial M] [FiniteDimensional ℝ E] (hX : Convex ℝ X)
    (hne : (interior X).Nonempty) (g : C(I, X)) (hg : Function.Injective g)
    (h0 : (g 0 : E) ∉ interior X) (h1 : ∀ t ≠ 0, (g t : E) ∈ interior X) :
    IsAcyclic M (range g)ᶜ := by
  obtain ⟨e, he⟩ := exists_interiorChart hne
  refine isAcyclic_compl_range_of_mem_boundary M
    (Bd := {x : X | (x : E) ∉ interior X})
    (isAcyclic_compl_singleton_of_homeomorph_sphere _ (Homeomorph.refl _)) (fun q hq => ?_)
    (fun x => ⟨e, ?_⟩) g hg h0 fun t ht h => h (h1 t ht)
  · have := contractibleSpace_compl_of_notMem_interior hX hne hq
    exact isAcyclic_of_contractibleSpace _ _
  · rw [he]
    convert Filter.univ_mem
    exact eq_univ_of_forall fun y => em _

/-- A convex body without one interior point is homotopy equivalent to a sphere. -/
theorem nonempty_homotopyEquiv_compl_of_mem_interior [FiniteDimensional ℝ E]
    (hX : Convex ℝ X) {d : ℕ} (hd : Module.finrank ℝ E = d) {m : X} (hm : (m : E) ∈ interior X) :
    Nonempty (ContinuousMap.HomotopyEquiv ({m}ᶜ : Set X)
      (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  let T : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.ofFinrankEq (hd.trans finrank_euclideanSpace_fin.symm)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    ((continuous_const.add T.symm.continuous : Continuous fun y => (m : E) + T.symm y).continuousAt
      (x := 0) |>.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hm))
  have hr : 0 < ρ / 2 := half_pos hρ
  set r := ρ / 2
  let f : EuclideanSpace ℝ (Fin d) → E := fun y => m + T.symm (r • y)
  have hf : ∀ y, ‖y‖ ≤ 1 → f y ∈ X := fun y hy => hball <| show r • y ∈ ball 0 ρ by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le hy).trans_lt (half_lt_self hρ)
  let S : Set (EuclideanSpace ℝ (Fin d)) := {y | y ≠ 0 ∧ f y ∈ X}
  have hfm : ∀ y, f y = m ↔ y = 0 := fun y => by simp [f, hr.ne']
  have hinv : ∀ x : E, f (r⁻¹ • T (x - m)) = x := fun x => by simp [f, smul_smul, hr.ne']
  let e : ({m}ᶜ : Set X) ≃ₜ S :=
    { toFun := fun x => ⟨r⁻¹ • T (x.1 - m), fun h => x.2 (Subtype.ext (by
        rw [← hinv x.1, h, (hfm 0).2 rfl])), by rw [hinv]; exact x.1.2⟩
      invFun := fun y => ⟨⟨f y, y.2.2⟩, fun h => y.2.1 ((hfm y).1 (congrArg Subtype.val h))⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (hinv x.1))
      right_inv := fun y => Subtype.ext (by simp [f, smul_smul, hr.ne'])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hS : HandleCalculus.DeformsTo S (sphere 0 1) := by
    refine deformsTo_sphere_of_puncture one_pos (fun x hx => hx.1) (fun x hx s hs => ?_)
      fun y hy => ⟨ne_zero_of_mem_unit_sphere ⟨y, hy⟩, hf y (mem_sphere_zero_iff_norm.1 hy).le⟩
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx.1
    have hc : 0 < (1 - s) + s * (1 / ‖x‖) := by
      rcases hs.2.lt_or_eq with h | rfl
      · have := mul_nonneg hs.1 (one_div_nonneg.2 hx0.le)
        linarith
      · simpa using hx.1
    refine ⟨smul_ne_zero hc.ne' hx.1, ?_⟩
    have h := hX hx.2 (hf (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hx0.ne'])) (sub_nonneg.2 hs.2) hs.1 (by ring)
    convert h using 1
    simp only [f, map_smul, one_div]
    module
  obtain ⟨h⟩ := hS.nonempty_homotopyEquiv
  exact ⟨e.toHomotopyEquiv.trans h⟩

/-- The homology of the complement of an arc across a convex body of dimension `d` is that of the
sphere of dimension `d - 1`, shifted by one degree. -/
theorem nonempty_iso_homology_compl_arc [Nontrivial M] [FiniteDimensional ℝ E] (hX : Convex ℝ X)
    {d : ℕ} (hd : Module.finrank ℝ E = d) (g : C(I, X)) (hg : Function.Injective g)
    (h0 : (g 0 : E) ∉ interior X) (h1 : (g 1 : E) ∉ interior X)
    (h : ∀ t, t ≠ 0 → t ≠ 1 → (g t : E) ∈ interior X) {k : ℕ} (hk : k ≠ 0) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{t} R) k).obj M).obj (TopCat.of ↥(range g)ᶜ) ≅
      ((singularHomologyFunctor (ModuleCat.{t} R) (k + 1)).obj M).obj
        (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))) := by
  let s : C(I, I) := ⟨fun t => ⟨t / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩, by fun_prop⟩
  let s' : C(I, I) := ⟨fun t => unitInterval.symm (s t), by fun_prop⟩
  have hs : ∀ t, (s t : ℝ) = t / 2 := fun _ => rfl
  have hs' : ∀ t, (s' t : ℝ) = 1 - t / 2 := fun _ => rfl
  have hinj : Function.Injective s := fun t t' e => Subtype.ext (by
    have := congrArg Subtype.val e
    rw [hs, hs] at this
    linarith)
  have hinj' : Function.Injective s' := unitInterval.symm_bijective.injective.comp hinj
  have hm := h (s 1) (fun e => by have := hs 1; rw [e] at this; norm_num at this)
    fun e => by have := hs 1; rw [e] at this; norm_num at this
  have hne : (interior X).Nonempty := ⟨_, hm⟩
  have hs0 : s 0 = 0 := Subtype.ext (by rw [hs]; simp)
  have hs'0 : s' 0 = 1 := Subtype.ext (by rw [hs']; simp)
  have a := isAcyclic_compl_arc_of_convex M hX hne (g.comp s) (hg.comp hinj)
    (by rwa [ContinuousMap.comp_apply, hs0]) fun t ht => h _ (fun e => ht (hinj (e.trans hs0.symm)))
    fun e => by have := hs t; rw [e] at this; norm_num at this; linarith [t.2.2]
  have a' := isAcyclic_compl_arc_of_convex M hX hne (g.comp s') (hg.comp hinj')
    (by rwa [ContinuousMap.comp_apply, hs'0]) fun t ht => h _
    (fun e => by have := hs' t; rw [e] at this; norm_num at this; linarith [t.2.2])
    fun e => ht (hinj' (e.trans hs'0.symm))
  have hA : IsOpen (range (g.comp s))ᶜ :=
    (isCompact_range (g.comp s).continuous).isClosed.isOpen_compl
  have hA' : IsOpen (range (g.comp s'))ᶜ :=
    (isCompact_range (g.comp s').continuous).isClosed.isOpen_compl
  have hr : ∀ t : I, t ∈ range s ↔ (t : ℝ) ≤ 1 / 2 := fun t =>
    ⟨by rintro ⟨u, rfl⟩; rw [hs]; linarith [u.2.2], fun ht =>
      ⟨⟨2 * t, by constructor <;> linarith [t.2.1]⟩, Subtype.ext (by rw [hs]; ring)⟩⟩
  have hr' : ∀ t : I, t ∈ range s' ↔ 1 / 2 ≤ (t : ℝ) := fun t =>
    ⟨by rintro ⟨u, rfl⟩; rw [hs']; linarith [u.2.2], fun ht =>
      ⟨⟨2 * (1 - t), by constructor <;> linarith [t.2.2]⟩, Subtype.ext (by rw [hs']; ring)⟩⟩
  have hu : range s ∪ range s' = univ :=
    eq_univ_of_forall fun t => (le_total (t : ℝ) (1 / 2)).imp (hr t).2 (hr' t).2
  have hU : (range (g.comp s))ᶜ ∩ (range (g.comp s'))ᶜ = (range g)ᶜ := by
    rw [← compl_union, ContinuousMap.coe_comp, ContinuousMap.coe_comp, range_comp, range_comp,
      ← image_union, hu, image_univ]
  have hI : (range (g.comp s))ᶜ ∪ (range (g.comp s'))ᶜ = {g (s 1)}ᶜ := by
    rw [← compl_inter, ContinuousMap.coe_comp, ContinuousMap.coe_comp, range_comp, range_comp,
      ← image_inter hg, ← image_singleton]
    congr 2
    ext t
    rw [mem_inter_iff, hr, hr', ← le_antisymm_iff, mem_singleton_iff, Subtype.ext_iff, hs]
    simp
  have := mono_unionMayerVietorisδ M _ _ hA hA' k (a.2 _ k.succ_ne_zero) (a'.2 _ k.succ_ne_zero)
  have := epi_unionMayerVietorisδ M _ _ hA hA' k (a.2 _ hk) (a'.2 _ hk)
  have := isIso_of_mono_of_epi (unionMayerVietorisδ M _ _ hA hA' k)
  have i := (asIso (unionMayerVietorisδ M _ _ hA hA' k)).symm
  rw [hU, hI] at i
  obtain ⟨e⟩ := nonempty_homotopyEquiv_compl_of_mem_interior hX hd hm
  exact ⟨i ≪≫ singularHomologyIsoOfHomotopyEquiv M (k + 1) e⟩

variable {μ : ℕ} {g : Fin μ → C(I, X)}

/-- **Homology of the complement of disjoint arcs** across a convex body, in positive degrees. -/
theorem nonempty_linearEquiv_homology_compl_arcs [Nontrivial M] [FiniteDimensional ℝ E]
    (hX : Convex ℝ X) (hne : X.Nonempty) {d : ℕ} (hd : Module.finrank ℝ E = d)
    (hg : ∀ j, Function.Injective (g j))
    (h0 : ∀ j, (g j 0 : E) ∉ interior X) (h1 : ∀ j, (g j 1 : E) ∉ interior X)
    (h : ∀ j t, t ≠ 0 → t ≠ 1 → (g j t : E) ∈ interior X)
    (hdis : Pairwise (Function.onFun Disjoint fun j => range (g j))) {k : ℕ} (hk : k ≠ 0) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{t} R) k).obj M).obj
        (TopCat.of ↥(⋃ j, range (g j))ᶜ) ≃ₗ[R]
      (Fin μ → ((singularHomologyFunctor (ModuleCat.{t} R) (k + 1)).obj M).obj
        (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)))) := by
  have := hX.contractibleSpace hne
  have hb := bijective_map_subspaceInclusion_compl_iUnion M k
    (isZero_singularHomologyFunctor_of_contractibleSpace M hk X)
    (isZero_singularHomologyFunctor_of_contractibleSpace M k.succ_ne_zero X) μ
    (fun j => range (g j)) (fun j => (isCompact_range (g j).continuous).isClosed) hdis
  choose l _ using fun j => exists_true_iff_nonempty.2
    (nonempty_iso_homology_compl_arc M hX hd (g j) (hg j) (h0 j) (h1 j) (h j) hk)
  exact ⟨(LinearEquiv.ofBijective (LinearMap.pi fun j =>
    (((singularHomologyFunctor (ModuleCat.{t} R) k).obj M).map (subspaceInclusion
      (compl_subset_compl.2 (subset_iUnion (fun j => range (g j)) j)))).hom) hb).trans
    (LinearEquiv.piCongrRight fun j => (l j).toLinearEquiv)⟩

end SingularHomology
