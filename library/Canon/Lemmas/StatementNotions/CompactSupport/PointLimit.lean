/-
Cohomology with compact supports of closed real algebraic sets.
-/
import Canon.Lemmas.RelativeCohomology.Forget
import Canon.Lemmas.SingularCohomology.CompactRetractFinite
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.AtInfinity
import Canon.Lemmas.StatementNotions.CompactSupport.Supported

/-!
# Cohomology with compact supports of algebraic sets

At a point `y` of a compact space that has small neighbourhoods contracting to `y` relatively to
`y`, the cohomology with supports in the compact subsets of the complement of `y` is the
cohomology relative to `y`.  An open embedding does not change the cohomology with supports in
the compact subsets of its range.  As the one-point compactification of a closed algebraic set is
a neighbourhood retract, its cohomology with compact supports has as Euler characteristic that of
the one-point compactification less one.

## Main results

* `StatementNotions.nonempty_supported_compl_singleton_equiv`.
* `StatementNotions.nonempty_supported_range_equiv`.
* `StatementNotions.hasEulerCharacteristic_supported_range_of_isAlgebraic`.
-/

open TopologicalSpace Module Set Topology

namespace StatementNotions

open AlgebraicTopology

variable (R : Type) [CommRing R] (A : Type) [AddCommGroup A] [Module R A]

/-- Every neighbourhood of `y` contains one whose inclusion is homotopic, within the former and
relatively to `y`, to the constant map at `y`. -/
def ContractsAt {Y : Type} [TopologicalSpace Y] (y : Y) : Prop :=
  ∀ W : Set Y, IsOpen W → y ∈ W → ∃ W' : Set Y, IsOpen W' ∧ y ∈ W' ∧ W' ⊆ W ∧
    ∃ H : C(unitInterval × ↥W', ↥W), (∀ x, (H (0, x) : Y) = x) ∧ (∀ x, (H (1, x) : Y) = y) ∧
      ∀ t (x : ↥W'), (x : Y) = y → (H (t, x) : Y) = y

/-- Contraction at a point passes along homeomorphisms. -/
theorem ContractsAt.of_homeomorph {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) {y : Y} (h : ContractsAt (e y)) : ContractsAt y := by
  intro W hW hy
  obtain ⟨W', hW', hy', hsub, H, h0, h1, hfix⟩ :=
    h (e.symm ⁻¹' W) (hW.preimage e.symm.continuous) (by simpa using hy)
  refine ⟨e ⁻¹' W', hW'.preimage e.continuous, hy', fun x hx => by simpa using hsub hx,
    ⟨fun q => ⟨e.symm (H (q.1, ⟨e q.2, q.2.2⟩)), (H (q.1, ⟨e q.2, q.2.2⟩)).2⟩, by fun_prop⟩,
    fun x => ?_, fun x => ?_, fun t x hx => ?_⟩
  · show e.symm (H (0, ⟨e x, x.2⟩) : Z) = x
    rw [h0]
    exact e.symm_apply_apply _
  · show e.symm (H (1, ⟨e x, x.2⟩) : Z) = y
    rw [h1]
    exact e.symm_apply_apply _
  · show e.symm (H (t, ⟨e x, x.2⟩) : Z) = y
    rw [hfix t _ (show e (x : Y) = e y by rw [hx])]
    exact e.symm_apply_apply _

/-- A neighbourhood retract of a normed space contracts at each of its points. -/
theorem contractsAt_of_isNbhdRetract {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set E} (hB : RealAlgebraic.IsNbhdRetract B) (y : B) : ContractsAt y := by
  obtain ⟨U, hU, hBU, r, hr, hrm, hrid⟩ := hB
  intro W hW hy
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hW
  have hopen : IsOpen (U ∩ r ⁻¹' O) := hr.isOpen_inter_preimage hU hO
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen y
    ⟨hBU y.2, by show r y ∈ O; rw [hrid y.2]; exact hy⟩
  let W' : Set B := Subtype.val ⁻¹' Metric.ball (y : E) ε
  have hsub : W' ⊆ Subtype.val ⁻¹' O := fun x hx => by
    have h := (hball hx).2
    rw [mem_preimage, hrid x.2] at h
    exact h
  have hseg : ∀ q : unitInterval × ↥W',
      (1 - (q.1 : ℝ)) • (q.2.1 : E) + (q.1 : ℝ) • (y : E) ∈ Metric.ball (y : E) ε := fun q =>
    convex_ball (y : E) ε q.2.2 (Metric.mem_ball_self hε) (by linarith [q.1.2.2]) q.1.2.1 (by ring)
  have hcont : Continuous fun q : unitInterval × ↥W' =>
      r ((1 - (q.1 : ℝ)) • (q.2.1 : E) + (q.1 : ℝ) • (y : E)) :=
    hr.comp_continuous (by fun_prop) fun q => (hball (hseg q)).1
  let H : C(unitInterval × ↥W', ↥(Subtype.val ⁻¹' O : Set B)) :=
    ⟨fun q => ⟨⟨_, hrm (hball (hseg q)).1⟩, (hball (hseg q)).2⟩,
      (hcont.subtype_mk _).subtype_mk _⟩
  refine ⟨W', Metric.isOpen_ball.preimage continuous_subtype_val, Metric.mem_ball_self hε,
    hsub, H, fun x => Subtype.ext ?_, fun x => Subtype.ext ?_, fun t x hx => Subtype.ext ?_⟩
  · show r ((1 - ((0 : unitInterval) : ℝ)) • (x.1 : E) + ((0 : unitInterval) : ℝ) • (y : E)) = _
    simpa using hrid x.1.2
  · show r ((1 - ((1 : unitInterval) : ℝ)) • (x.1 : E) + ((1 : unitInterval) : ℝ) • (y : E)) = _
    simpa using hrid y.2
  · show r ((1 - (t : ℝ)) • (x.1 : E) + (t : ℝ) • (y : E)) = _
    rw [hx, ← add_smul, sub_add_cancel, one_smul, hrid y.2]
    rfl

/-- A map of pairs with values in the subset kills relative classes. -/
theorem map_eq_zero_of_forall_mem {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {T : Set Y} (n : ℕ) (f : C(X, Y)) (hf : MapsTo f S T) (h : ∀ x, f x ∈ T)
    (c : relativeCohomology R Y A T n) : relativeCohomology.map R A n f hf c = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff]
  have hzero : singularCochainMap R A n f (φ : singularCochain Y A n) = 0 := by
    funext σ
    rw [singularCochainMap_apply]
    refine mem_relativeCochains_iff_forall.1 φ.2.1 _ fun s => ?_
    rw [toMap_toSSet_map]
    exact h _
  change singularCochainMap R A n f (φ : singularCochain Y A n) ∈ _
  rw [hzero]
  exact Submodule.zero_mem _

section Singleton

variable (K : Type) [Field K] (M : Type) [AddCommGroup M] [Module K M] {Y : Type}
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {y : Y}

/-- **Tautness at a point.**  Where the space contracts at `y`, the cohomology with supports in
the compact sets that avoid `y` is the cohomology relative to `y`. -/
theorem nonempty_supported_compl_singleton_equiv (hy : ContractsAt y) (n : ℕ) :
    Nonempty (supportedCohomology K M ({y}ᶜ : Set Y) n ≃ₗ[K]
      relativeCohomology K Y M {y} n) := by
  classical
  have hmem : ∀ L : CompactsIn ({y}ᶜ : Set Y), ({y} : Set Y) ⊆ (L.1 : Set Y)ᶜ := fun L =>
    singleton_subset_iff.2 fun h => L.2 h rfl
  let f : supportedCohomology K M ({y}ᶜ : Set Y) n →ₗ[K] relativeCohomology K Y M {y} n :=
    Module.DirectLimit.lift K _ _ _ (fun L => restrictAbs K M n (hmem L))
      fun L L' h c => restrictAbs_restrictAbs K M n _ _ c
  have hf : ∀ L c, f (Module.DirectLimit.of K _ _ _ L c) = restrictAbs K M n (hmem L) c :=
    fun L c => Module.DirectLimit.lift_of _ _ _
  -- a small neighbourhood is the complement of a compact set avoiding the point
  let outside : ∀ W' : Set Y, IsOpen W' → y ∈ W' → CompactsIn ({y}ᶜ : Set Y) := fun W' hW' hy' =>
    ⟨⟨W'ᶜ, hW'.isClosed_compl.isCompact⟩, fun x hx h => hx (h ▸ hy')⟩
  -- the restriction to a contracting neighbourhood, relative to the point, is zero
  have key : ∀ (W : Set Y) (m : ℕ), IsOpen W → y ∈ W →
      ∃ W', IsOpen W' ∧ y ∈ W' ∧ ∃ h : W' ⊆ W,
        ∀ c, restrictPair K M m h (subset_refl ({y} : Set Y)) c = 0 := fun W m hW hyW => by
    obtain ⟨W', hW', hy', hsub, H, h0, h1, hfix⟩ := hy W hW hyW
    refine ⟨W', hW', hy', hsub, fun c => ?_⟩
    let cst : C(↥W', ↥W) := ContinuousMap.const _ ⟨y, hyW⟩
    have hc : MapsTo cst (Subtype.val ⁻¹' {y}) (Subtype.val ⁻¹' {y}) := fun _ _ => rfl
    rw [restrictPair, relativeCohomology.map_eq_of_homotopy K M m _ hc H
      (fun x => Subtype.ext (h0 x)) (fun x => Subtype.ext (h1 x))
      (fun t x hx => hfix t x hx)]
    exact map_eq_zero_of_forall_mem K M m cst hc (fun _ => rfl) c
  refine ⟨LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun z hz => ?_, fun c => ?_⟩⟩
  · obtain ⟨L, c, rfl⟩ := Module.DirectLimit.exists_of z
    rw [hf] at hz
    cases n with
    | zero =>
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      rw [restrictAbs, relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff,
        mem_relativeCoboundaries_zero_iff] at hz
      change singularCochainMap K M 0 (ContinuousMap.id Y) (φ : singularCochain Y M 0) = 0 at hz
      rw [singularCochainMap_id, LinearMap.id_apply] at hz
      rw [show (Submodule.Quotient.mk φ : relativeCohomology K Y M (L.1 : Set Y)ᶜ 0) = 0 by
        rw [relativeCohomology.mk_eq_zero_iff, mem_relativeCoboundaries_zero_iff]; exact hz,
        map_zero]
    | succ m =>
      obtain ⟨d, rfl⟩ := relativeCohomology.exists_connecting_eq_of_map_id_eq_zero K M
        (S := (L.1 : Set Y)ᶜ) (T := {y}) m (mapsTo_id_of_subset (hmem L)) c hz
      obtain ⟨W', hW', hy', hsub, hzero⟩ :=
        key (L.1 : Set Y)ᶜ m L.1.isCompact.isClosed.isOpen_compl (hmem L rfl)
      have hL : L ≤ outside W' hW' hy' := fun x hx hxW => hsub hxW hx
      have hsub' : ((outside W' hW' hy').1 : Set Y)ᶜ ⊆ (L.1 : Set Y)ᶜ :=
        antitone_compl_compactsIn _ hL
      rw [← Module.DirectLimit.of_f (hij := hL)]
      refine (congrArg _ ?_).trans (map_zero _)
      have hnat : restrictAbs K M (m + 1) hsub'
          (relativeCohomology.connecting K M (L.1 : Set Y)ᶜ (Subtype.val ⁻¹' {y}) m d) =
          relativeCohomology.connecting K M ((outside W' hW' hy').1 : Set Y)ᶜ
            (Subtype.val ⁻¹' {y}) m (restrictPair K M m hsub' (subset_refl _) d) :=
        relativeCohomology.map_connecting K M (ContinuousMap.id Y) (mapsTo_id_of_subset hsub')
          ⟨Set.inclusion hsub', continuous_inclusion hsub'⟩ (fun _ => rfl)
          (mapsTo_inclusion_preimage hsub' (subset_refl _)) m d
      refine hnat.trans ?_
      have hW'' : ((outside W' hW' hy').1 : Set Y)ᶜ ⊆ W' := (compl_compl W').le
      have hcomp : restrictPair K M m hsub' (subset_refl ({y} : Set Y)) d =
          restrictPair K M m hW'' (subset_refl _) (restrictPair K M m hsub (subset_refl _) d) := by
        rw [restrictPair_restrictPair]
      rw [hcomp, hzero d, map_zero, map_zero]
  · obtain ⟨W', hW', hy', hsub, hzero⟩ := key univ n isOpen_univ trivial
    have hW'' : ((outside W' hW' hy').1 : Set Y)ᶜ ⊆ W' := (compl_compl W').le
    have hrest : relativeCohomology.map K M n
        ((ContinuousMap.id Y).restrict ((outside W' hW' hy').1 : Set Y)ᶜ)
        (mapsTo_restrict_preimage _ ({y} : Set Y)) c = 0 := by
      have hu : MapsTo ((ContinuousMap.id Y).restrict (univ : Set Y))
          (Subtype.val ⁻¹' ({y} : Set Y)) {y} := mapsTo_restrict_preimage _ _
      have := hzero (relativeCohomology.map K M n ((ContinuousMap.id Y).restrict univ) hu c)
      have h2 := congrArg (restrictPair K M n hW'' (subset_refl ({y} : Set Y))) this
      rw [map_zero, restrictPair_restrictPair] at h2
      rw [restrictPair] at h2
      refine Eq.trans ?_ h2
      exact (relativeCohomology.map_map K M n ((ContinuousMap.id Y).restrict univ)
        ⟨Set.inclusion (hW''.trans hsub), continuous_inclusion (hW''.trans hsub)⟩ hu _ c
          (mapsTo_restrict_preimage _ ({y} : Set Y))).symm
    obtain ⟨c', hc'⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero K M
      (S := ((outside W' hW' hy').1 : Set Y)ᶜ) (T := {y}) n
      (mapsTo_id_of_subset (hmem (outside W' hW' hy'))) (mapsTo_restrict_preimage _ _) c hrest
    exact ⟨Module.DirectLimit.of K _ _ _ (outside W' hW' hy') c', (hf _ _).trans hc'⟩

end Singleton

/-- **Invariance under open embeddings.** -/
theorem nonempty_supported_range_equiv (K : Type) [Field K] (M : Type) [AddCommGroup M]
    [Module K M] {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [T2Space X]
    (ι : C(Z, X)) (hι : IsOpenEmbedding ι) (n : ℕ) :
    Nonempty (supportedCohomology K M (univ : Set Z) n ≃ₗ[K]
      supportedCohomology K M (range ι) n) := by
  classical
  let φ : CompactsIn (univ : Set Z) → CompactsIn (range ι) := fun L =>
    ⟨L.1.map ι ι.continuous, by simp⟩
  have hφ : Monotone φ := fun L L' h =>
    show (φ L).1 ≤ (φ L').1 from SetLike.coe_subset_coe.1 (image_mono
      (SetLike.coe_subset_coe.2 (show L.1 ≤ L'.1 from h)))
  have hcof : ∀ L', ∃ L, L' ≤ φ L := fun L' => by
    refine ⟨⟨⟨ι ⁻¹' (L'.1 : Set X), hι.isInducing.isCompact_preimage' L'.1.isCompact L'.2⟩,
      subset_univ _⟩, show L'.1 ≤ _ from SetLike.coe_subset_coe.1 fun x hx => ?_⟩
    obtain ⟨z, rfl⟩ := L'.2 hx
    exact ⟨z, hx, rfl⟩
  have hm : ∀ L : CompactsIn (univ : Set Z),
      MapsTo ι (L.1 : Set Z)ᶜ ((φ L).1 : Set X)ᶜ := fun L z hz h => by
    obtain ⟨w, hw, hwz⟩ := h
    exact hz (hι.injective hwz ▸ hw)
  have hb : ∀ L, Function.Bijective (relativeCohomology.map K M n ι (hm L)) := fun L => by
    have hpre : ι ⁻¹' ((φ L).1 : Set X)ᶜ = (L.1 : Set Z)ᶜ := by
      ext z
      show ι z ∉ ι '' (L.1 : Set Z) ↔ z ∉ (L.1 : Set Z)
      rw [hι.injective.mem_set_image]
    have hcov : interior (range ι) ∪ interior ((φ L).1 : Set X)ᶜ = univ := by
      rw [hι.isOpen_range.interior_eq, (φ L).1.isCompact.isClosed.isOpen_compl.interior_eq]
      refine eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ ((φ L).1 : Set X)
      · exact Or.inl ((φ L).2 hx)
      · exact Or.inr hx
    have key : ∀ (W : Set Z), W = ι ⁻¹' ((φ L).1 : Set X)ᶜ →
        ∀ h : MapsTo ι W ((φ L).1 : Set X)ᶜ,
          Function.Bijective (relativeCohomology.map K M n ι h) := by
      rintro _ rfl h
      exact relativeCohomology.bijective_map_excision (R := K) (A := M) ι hι.isEmbedding _ hcov n h
    exact key _ hpre.symm (hm L)
  let e := fun L => (LinearEquiv.ofBijective _ (hb L)).symm
  obtain ⟨E, -⟩ := exists_directLimit_equiv_of_cofinal
    (fA := fun _ _ h => restrictAbs K M n (antitone_compl_compactsIn (range ι) h)) φ hφ hcof
    (fG := fun _ _ h => restrictAbs K M n (antitone_compl_compactsIn (univ : Set Z) h))
    (fun L => (e L).toLinearMap) (fun L => (e L).bijective) fun L L' h c => by
      have hmm : MapsTo ι (L'.1 : Set Z)ᶜ ((φ L).1 : Set X)ᶜ :=
        (hm L).comp fun _ hz => antitone_compl_compactsIn _ h hz
      apply (hb L').1
      simp only [LinearEquiv.coe_coe, e]
      erw [LinearEquiv.apply_ofBijective_symm_apply]
      rw [restrictAbs, restrictAbs]
      conv_lhs => rw [← LinearEquiv.apply_ofBijective_symm_apply
        (relativeCohomology.map K M n ι (hm L)) (h := hb L) c]
      exact (relativeCohomology.map_map K M n ι (ContinuousMap.id Z) _ _ _ hmm).trans
        (relativeCohomology.map_map K M n (ContinuousMap.id X) ι _ _ _ hmm).symm
  exact ⟨E⟩

/-- The cohomology relative to a point of a space with homology of finite type has the Euler
characteristic of the space less one. -/
theorem hasEulerCharacteristic_relative_point {Y : Type} [TopologicalSpace Y] {N : ℕ}
    (h : IsHomologyFinite Y N) (y : Y) :
    HasEulerCharacteristic ℚ (fun n => relativeCohomology ℚ Y ℚ {y} n)
      (eulerCharacteristic Y - 1) := by
  have hfin : ∀ {Z : Type} [TopologicalSpace Z] {N : ℕ} {S : Set Z}, IsHomologyFinite Z N →
      S = ∅ → HasEulerCharacteristic ℚ (fun n => relativeCohomology ℚ Z ℚ S n)
        (eulerCharacteristic Z) := fun {Z} _ {N} {S} hZ hS => by
    have h0 : HasEulerCharacteristic ℚ (fun n => singularCohomologyB ℚ Z ℚ n)
        (eulerCharacteristic Z) :=
      ⟨hZ.finite_singularCohomologyB_rat, N, fun n => hZ.subsingleton_singularCohomologyB_rat,
        hZ.eulerCharacteristic_eq_sum_finrank_rat⟩
    exact h0.congr fun n => ⟨(LinearEquiv.ofBijective _
      (relativeCohomology.forget_empty_bijective ℚ ℚ hS n)).symm⟩
  have : ContractibleSpace ↥({y} : Set Y) :=
    (Homeomorph.homeomorphOfUnique ↥({y} : Set Y) Unit).contractibleSpace
  have hpt := hfin (isHomologyFinite_of_contractibleSpace (X := ↥({y} : Set Y)))
    (preimage_empty (f := (Subtype.val : ↥({y} : Set Y) → Y)))
  rw [SkeinStructure.PlaneCurve.eulerCharacteristic_eq_one] at hpt
  have hid : MapsTo (ContinuousMap.id Y) (∅ : Set Y) {y} := mapsTo_empty _ _
  have hres := mapsTo_restrict_preimage ({y} : Set Y) (∅ : Set Y)
  refine HasEulerCharacteristic.left_of_exact
    (fun n => relativeCohomology.map ℚ ℚ n (ContinuousMap.id Y) hid)
    (fun n => relativeCohomology.map ℚ ℚ n ((ContinuousMap.id Y).restrict {y}) hres)
    (fun n => relativeCohomology.connecting ℚ ℚ {y} (Subtype.val ⁻¹' ∅) n)
    ((injective_iff_map_eq_zero _).2 fun c hc => ?_) (fun n c => ⟨fun hc => ?_, ?_⟩)
    (fun n c => ⟨fun hc => ?_, ?_⟩) (fun n c => ⟨fun hc => ?_, ?_⟩) (hfin h rfl) hpt
  · obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff,
      mem_relativeCoboundaries_zero_iff] at hc
    change singularCochainMap ℚ ℚ 0 (ContinuousMap.id Y) (φ : singularCochain Y ℚ 0) = 0 at hc
    rw [singularCochainMap_id, LinearMap.id_apply] at hc
    rwa [relativeCohomology.mk_eq_zero_iff, mem_relativeCoboundaries_zero_iff]
  · exact relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero ℚ ℚ n hid hres c hc
  · rintro ⟨c', rfl⟩
    exact relativeCohomology.map_restrict_map_id ℚ ℚ n hid hres c'
  · exact relativeCohomology.exists_map_restrict_eq_of_connecting_eq_zero ℚ ℚ n (empty_subset _)
      hres c hc
  · rintro ⟨c', rfl⟩
    exact relativeCohomology.connecting_map_restrict ℚ ℚ n hres c'
  · exact relativeCohomology.exists_connecting_eq_of_map_id_eq_zero ℚ ℚ n hid c hc
  · rintro ⟨c', rfl⟩
    exact relativeCohomology.map_id_connecting ℚ ℚ n hid c'

open SkeinStructure.Constructible in
/-- **Algebraic sets.**  The range of an open embedding of a closed algebraic set has as
compactly supported Euler characteristic the value of the set. -/
theorem hasEulerCharacteristic_supported_range_of_isAlgebraic {X : Type} [TopologicalSpace X]
    [T2Space X] {σ : Type} [Fintype σ] {S : Set (σ → ℝ)} (hS : IsAlgebraic S)
    (ι : C(↥S, X)) (hι : IsOpenEmbedding ι) :
    HasEulerCharacteristic ℚ (supportedCohomology ℚ ℚ (range ι)) (chi S) := by
  classical
  obtain ⟨e, N, -, -, h⟩ := exists_sphereModel σ
  obtain ⟨hKa, hKc, ⟨f⟩⟩ := h S hS
  obtain ⟨M, hM⟩ := exists_isHomologyFinite_of_isAlgebraic hKa hKc
  have : LocallyCompactSpace S := hS.isClosed.locallyCompactSpace
  have hinf : ContractsAt (OnePoint.infty : OnePoint S) :=
    ContractsAt.of_homeomorph f (contractsAt_of_isNbhdRetract hKa.isNbhdRetract _)
  have hY := hasEulerCharacteristic_relative_point (hM.of_homeomorph f.symm)
    (OnePoint.infty : OnePoint S)
  rw [chi_eq_closedValue hS, closedValue]
  let coe : C(↥S, OnePoint S) := ⟨(↑), OnePoint.continuous_coe⟩
  have hrange : range coe = {OnePoint.infty}ᶜ := OnePoint.compl_infty.symm
  refine hY.congr fun n => ?_
  obtain ⟨e₁⟩ := nonempty_supported_compl_singleton_equiv ℚ ℚ hinf n
  obtain ⟨e₂⟩ := nonempty_supported_range_equiv ℚ ℚ ι hι n
  obtain ⟨e₃⟩ := nonempty_supported_range_equiv ℚ ℚ coe OnePoint.isOpenEmbedding_coe n
  rw [hrange] at e₃
  exact ⟨e₁.symm.trans (e₃.symm.trans e₂)⟩

end StatementNotions
