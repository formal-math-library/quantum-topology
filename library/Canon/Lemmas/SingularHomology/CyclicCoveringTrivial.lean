/-
The preimage of a contractible open set in an infinite cyclic covering.
-/
import Canon.Lemmas.SingularHomology.CyclicCovering
import Canon.Lemmas.SingularHomology.ZerothHomologyMap
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Infinite cyclic coverings over contractible open sets

Let `p : E → Y` be a quotient covering map for an action of the integers on `E`.  Over a
contractible open set `W` of the base the covering is trivial as far as homotopy sees: the
preimage of `W` deforms into a fibre, its path components (the *sheets* over `W`) are permuted
simply transitively by the deck transformations, and its homology is the free abelian group on
the sheets, in degree zero.

## Main results

* `IsCoveringMap.eq_of_path_of_simplyConnectedSpace`: a path of the covering space over a
  simply connected subset of the base that ends in the fibre of its starting point is closed.
* `IsCoveringMap.exists_homotopyEquiv_fiber`: the preimage of a contractible subset of the base
  is homotopy equivalent to a fibre.
* `CyclicCovering.existsUnique_joinedIn_vadd`: for two points `y`, `y'` over a contractible
  open set `W` there is exactly one integer `j` such that `j +ᵥ y` and `y'` are joined by a path
  over `W`.
* `CyclicCovering.sheetIndex`, `CyclicCovering.sheetEquiv`: the resulting indexing of the
  sheets over `W` by the integers, relative to a base point over `W`.
* `CyclicCovering.preimageHomologyZeroEquiv`: the zeroth homology of the preimage of `W` is the
  free abelian group on the integers; the deck transformation acts by the shift
  (`CyclicCovering.preimageHomologyZeroEquiv_homologyShift`), and the inclusion into the
  preimage of a larger contractible open set acts by a translation of the indices
  (`CyclicCovering.preimageHomologyZeroEquiv_map`).
* `CyclicCovering.vanishesFrom_one_of_isSimpleOpen`, `CyclicCovering.isThin_of_isSimpleOpen`:
  the preimage of `W` has no homology in positive degrees, and the deck transformation is
  reduced on its zeroth homology.
-/

open CategoryTheory unitInterval

/-- Monodromy over a simply connected subset of the base of a covering map: if the two end
points of a path of the covering space lie in one fibre, and the path lies over a simply
connected subset of the base, then the end points coincide. -/
theorem IsCoveringMap.eq_of_path_of_simplyConnectedSpace {E Y : Type*} [TopologicalSpace E]
    [TopologicalSpace Y] {p : E → Y} (cov : IsCoveringMap p) {W : Set Y}
    [SimplyConnectedSpace ↥W] {e e' : E} (δ : Path e e') (hδ : ∀ t, p (δ t) ∈ W)
    (hee' : p e = p e') : e = e' := by
  have h0 : p e ∈ W := by simpa using hδ 0
  -- the projection of the path is a loop in `W`, homotopic to the constant loop
  let δW : Path (⟨p e, h0⟩ : ↥W) ⟨p e, h0⟩ :=
    { toFun := fun t => ⟨p (δ t), hδ t⟩
      continuous_toFun := (cov.continuous.comp δ.continuous).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp [hee']) }
  have hhom : (δW.map continuous_subtype_val).Homotopic
      ((Path.refl (⟨p e, h0⟩ : ↥W)).map continuous_subtype_val) :=
    (SimplyConnectedSpace.paths_homotopic δW (Path.refl _)).map
      ⟨Subtype.val, continuous_subtype_val⟩
  -- both paths are lifts from `e`
  have hs : (δW.map continuous_subtype_val).toContinuousMap 0 = p e := congrArg p δ.source
  have h1 := cov.liftPath_apply_one_eq_of_homotopicRel hhom e hs rfl
  have h2 : δ.toContinuousMap = cov.liftPath (δW.map continuous_subtype_val).toContinuousMap e
      hs := (cov.eq_liftPath_iff' _).mpr ⟨rfl, δ.source⟩
  have h3 : ContinuousMap.const I e = cov.liftPath
      ((Path.refl (⟨p e, h0⟩ : ↥W)).map continuous_subtype_val).toContinuousMap e rfl :=
    (cov.eq_liftPath_iff' _).mpr ⟨rfl, rfl⟩
  rw [← h2, ← h3] at h1
  exact (δ.target.symm.trans h1).symm

/-- The preimage of a contractible subset of the base of a covering map is homotopy equivalent
to a fibre of the covering, which is a discrete space: the contraction of the subset lifts to a
deformation of its preimage into the fibre. -/
theorem IsCoveringMap.exists_homotopyEquiv_fiber {E Y : Type*} [TopologicalSpace E]
    [TopologicalSpace Y] {p : E → Y} (cov : IsCoveringMap p) (W : Set Y)
    [ContractibleSpace ↥W] :
    ∃ w : Y, Nonempty (ContinuousMap.HomotopyEquiv ↥(p ⁻¹' W) ↥(p ⁻¹' {w})) := by
  obtain ⟨w₀, ⟨h⟩⟩ := id_nullhomotopic ↥W
  -- the contraction of `W`, read on the preimage of `W`, and its lift
  let Hbase : C(I × ↥(p ⁻¹' W), Y) :=
    ⟨fun ta => (h (ta.1, ⟨p ta.2, ta.2.2⟩) : Y), continuous_subtype_val.comp (h.continuous.comp
      (continuous_fst.prodMk ((cov.continuous.comp
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))⟩
  let f : C(↥(p ⁻¹' W), E) := ⟨Subtype.val, continuous_subtype_val⟩
  have H_0 : ∀ a, Hbase (0, a) = p (f a) := fun a => congrArg Subtype.val (h.apply_zero _)
  have hl : ∀ t a, p (cov.liftHomotopy Hbase f H_0 (t, a)) = Hbase (t, a) := fun t a =>
    congrFun (cov.liftHomotopy_lifts Hbase f H_0) (t, a)
  have hl0 : ∀ a : ↥(p ⁻¹' W), cov.liftHomotopy Hbase f H_0 (0, a) = a :=
    cov.liftHomotopy_zero Hbase f H_0
  have hmem : ∀ t a, cov.liftHomotopy Hbase f H_0 (t, a) ∈ p ⁻¹' W := fun t a => by
    rw [Set.mem_preimage, hl]
    exact (h _).2
  have h1 : ∀ a, p (cov.liftHomotopy Hbase f H_0 (1, a)) = w₀ := fun a => by
    rw [hl]
    exact congrArg Subtype.val (h.apply_one _)
  -- the end of the deformation and the inclusion of the fibre
  let ρ : C(↥(p ⁻¹' W), ↥(p ⁻¹' {(w₀ : Y)})) :=
    ⟨fun a => ⟨cov.liftHomotopy Hbase f H_0 (1, a), h1 a⟩,
      ((cov.liftHomotopy Hbase f H_0).continuous.comp (Continuous.prodMk_right 1)).subtype_mk _⟩
  have hιmem : ∀ e : ↥(p ⁻¹' {(w₀ : Y)}), (e : E) ∈ p ⁻¹' W := fun e => by
    have he : p e.1 = w₀ := e.2
    rw [Set.mem_preimage, he]
    exact w₀.2
  let ι : C(↥(p ⁻¹' {(w₀ : Y)}), ↥(p ⁻¹' W)) :=
    ⟨fun e => ⟨e.1, hιmem e⟩, continuous_subtype_val.subtype_mk hιmem⟩
  let G : ContinuousMap.Homotopy (ContinuousMap.id ↥(p ⁻¹' W)) (ι.comp ρ) :=
    { toFun := fun ta => ⟨cov.liftHomotopy Hbase f H_0 ta, hmem ta.1 ta.2⟩
      continuous_toFun := (cov.liftHomotopy Hbase f H_0).continuous.subtype_mk _
      map_zero_left := fun a => Subtype.ext (hl0 a)
      map_one_left := fun a => rfl }
  -- on the fibre the deformation ends where it starts, since `W` is simply connected
  have hρι : ρ.comp ι = ContinuousMap.id _ := by
    ext e
    have he : p e.1 = w₀ := e.2
    let δ : Path e.1 (cov.liftHomotopy Hbase f H_0 (1, ι e)) :=
      { toFun := fun t => cov.liftHomotopy Hbase f H_0 (t, ι e)
        continuous_toFun :=
          (cov.liftHomotopy Hbase f H_0).continuous.comp (Continuous.prodMk_left (ι e))
        source' := hl0 (ι e)
        target' := rfl }
    exact (cov.eq_of_path_of_simplyConnectedSpace (W := W) δ (fun t => hmem t (ι e))
      (he.trans (h1 (ι e)).symm)).symm
  exact ⟨w₀, ⟨⟨ρ, ι, ⟨G.symm⟩, by rw [hρι]⟩⟩⟩

namespace CyclicCovering

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}

variable (hp : IsAddQuotientCoveringMap p ℤ)

include hp

/-- A deck transformation carries a path of the preimage of a set of the base to a path of
this preimage. -/
theorem joinedIn_vadd (U : Set Y) (j : ℤ) {y y' : E} (h : JoinedIn (p ⁻¹' U) y y') :
    JoinedIn (p ⁻¹' U) (j +ᵥ y) (j +ᵥ y') := by
  obtain ⟨γ, hγ⟩ := h
  exact ⟨γ.map (hp.continuous_const_vadd j), fun t => vadd_mem_preimage hp U j (hγ t)⟩

/-- **The sheets over a contractible open set form a torsor.**  For two points `y`, `y'` of
the covering space over a contractible open set `W` of the base there is exactly one integer
`j` such that `j +ᵥ y` and `y'` are joined by a path in the preimage of `W`. -/
theorem existsUnique_joinedIn_vadd {W : Set Y}
    (hW : IsSimpleOpen W) {y y' : E} (hy : p y ∈ W) (hy' : p y' ∈ W) :
    ∃! j : ℤ, JoinedIn (p ⁻¹' W) (j +ᵥ y) y' := by
  have := hW.2
  have cov := hp.isCoveringMap
  -- existence: lift a path of `W` from `p y'` to `p y`
  obtain ⟨γ⟩ := PathConnectedSpace.joined (⟨p y', hy'⟩ : ↥W) ⟨p y, hy⟩
  have hγ0 : (γ.map continuous_subtype_val).toContinuousMap 0 = p y' :=
    congrArg Subtype.val γ.source
  have hΓp : ∀ t, p (cov.liftPath (γ.map continuous_subtype_val).toContinuousMap y' hγ0 t) = γ t :=
    fun t => congrFun (cov.liftPath_lifts _ _ hγ0) t
  have hΓ1 : p (cov.liftPath (γ.map continuous_subtype_val).toContinuousMap y' hγ0 1) = p y := by
    rw [hΓp, γ.target]
  obtain ⟨j, hj⟩ := hp.apply_eq_iff_mem_orbit.mp hΓ1
  have hex : JoinedIn (p ⁻¹' W) (j +ᵥ y) y' := by
    refine JoinedIn.symm ⟨⟨cov.liftPath (γ.map continuous_subtype_val).toContinuousMap y' hγ0,
      cov.liftPath_zero _ _ hγ0, hj.symm⟩, fun t => ?_⟩
    show p (cov.liftPath (γ.map continuous_subtype_val).toContinuousMap y' hγ0 t) ∈ W
    rw [hΓp]
    exact (γ t).2
  refine ⟨j, hex, fun j' hj' => ?_⟩
  -- uniqueness: a path between two points of a fibre over `W` is closed
  obtain ⟨δ, hδ⟩ := hj'.trans hex.symm
  have h := cov.eq_of_path_of_simplyConnectedSpace (W := W) δ hδ
    (by rw [hp.map_vadd, hp.map_vadd])
  have := hp.isCancelVAdd
  exact IsCancelVAdd.right_cancel _ _ _ h

/-- The preimage of a contractible open set of the base has no homology in positive
degrees. -/
theorem vanishesFrom_one_of_isSimpleOpen {W : Set Y} (hW : IsSimpleOpen W) :
    VanishesFrom p W 1 := by
  have := hW.2
  have cov := hp.isCoveringMap
  obtain ⟨w, ⟨e⟩⟩ := cov.exists_homotopyEquiv_fiber W
  intro k hk
  have : DiscreteTopology ↥(p ⁻¹' {w}) := (cov w).1
  have := AlgebraicTopology.subsingleton_singularHomology_of_totallyDisconnectedSpace
    (ModuleCat.of ℤ ℤ) (n := k) (by omega) ↥(p ⁻¹' {w})
  exact (AlgebraicTopology.singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ ℤ) k
    e).toEquiv.subsingleton

/-- The index of the sheet of a point `a` over a contractible open set `W`, relative to a base
point `y` over `W`: the integer `j` such that `j +ᵥ y` and `a` are joined by a path in the
preimage of `W`. -/
noncomputable def sheetIndex {W : Set Y} (hW : IsSimpleOpen W) {y : E} (hy : p y ∈ W)
    (a : ↥(p ⁻¹' W)) : ℤ :=
  (existsUnique_joinedIn_vadd hp hW hy a.2).exists.choose

/-- The sheet of `a` has index `j` exactly when `j +ᵥ y` and `a` are joined by a path in the
preimage of `W`. -/
theorem sheetIndex_eq_iff {W : Set Y} (hW : IsSimpleOpen W) {y : E} (hy : p y ∈ W)
    (a : ↥(p ⁻¹' W)) (j : ℤ) :
    sheetIndex hp hW hy a = j ↔ JoinedIn (p ⁻¹' W) (j +ᵥ y) a := by
  have h := existsUnique_joinedIn_vadd hp hW hy a.2
  have hs : JoinedIn (p ⁻¹' W) (sheetIndex hp hW hy a +ᵥ y) a := h.exists.choose_spec
  exact ⟨fun hj => hj ▸ hs, fun hj => h.unique hs hj⟩

/-- The point `j +ᵥ y` lies on the sheet of index `j`. -/
theorem sheetIndex_vadd {W : Set Y} (hW : IsSimpleOpen W) {y : E} (hy : p y ∈ W) (j : ℤ) :
    sheetIndex hp hW hy ⟨j +ᵥ y, vadd_mem_preimage hp W j hy⟩ = j :=
  (sheetIndex_eq_iff hp hW hy _ j).mpr (JoinedIn.refl (vadd_mem_preimage hp W j hy))

/-- A deck transformation `y ↦ j +ᵥ y` shifts the index of the sheets by `j`. -/
theorem sheetIndex_vadd_apply {W : Set Y} (hW : IsSimpleOpen W) {y : E} (hy : p y ∈ W) (j : ℤ)
    (a : ↥(p ⁻¹' W)) :
    sheetIndex hp hW hy ⟨j +ᵥ (a : E), vadd_mem_preimage hp W j a.2⟩ =
      j + sheetIndex hp hW hy a := by
  rw [sheetIndex_eq_iff, add_vadd]
  exact joinedIn_vadd hp W j ((sheetIndex_eq_iff hp hW hy a _).mp rfl)

/-- The sheets over a contractible open set `W`, which are the path components of its preimage,
are indexed by the integers, once a base point `y` over `W` is chosen. -/
noncomputable def sheetEquiv {W : Set Y} (hW : IsSimpleOpen W) {y : E} (hy : p y ∈ W) :
    ZerothHomotopy ↥(p ⁻¹' W) ≃ ℤ where
  toFun := ZerothHomotopy.lift (sheetIndex hp hW hy) fun a b γ =>
    (sheetIndex_eq_iff hp hW hy a _).mpr
      (((sheetIndex_eq_iff hp hW hy b _).mp rfl).trans
        ((joinedIn_iff_joined b.2 a.2).mpr ⟨γ.symm⟩))
  invFun j := ZerothHomotopy.mk ⟨j +ᵥ y, vadd_mem_preimage hp W j hy⟩
  left_inv c := by
    induction c with
    | mk a =>
      exact Quotient.sound ((joinedIn_iff_joined _ a.2).mp
        ((sheetIndex_eq_iff hp hW hy a _).mp rfl))
  right_inv j := sheetIndex_vadd hp hW hy j

@[simp]
theorem sheetEquiv_mk {W : Set Y} (hW : IsSimpleOpen W) {y : E} (hy : p y ∈ W)
    (a : ↥(p ⁻¹' W)) : sheetEquiv hp hW hy (ZerothHomotopy.mk a) = sheetIndex hp hW hy a :=
  rfl

/-- The zeroth homology of the preimage of a contractible open set `W` is the free abelian
group on the sheets over `W`, which are indexed by the integers once a base point `y` over `W`
is chosen. -/
noncomputable def preimageHomologyZeroEquiv {W : Set Y} (hW : IsSimpleOpen W) {y : E}
    (hy : p y ∈ W) : preimageHomology p W 0 ≃+ (ℤ →₀ ℤ) :=
  (AlgebraicTopology.singularHomologyZeroLinearEquiv (ModuleCat.of ℤ ℤ)
    ↥(p ⁻¹' W)).toAddEquiv.trans (Finsupp.domCongr (sheetEquiv hp hW hy))

/-- The coordinates of a class of the zeroth homology of the preimage of `W` on the sheets are
its coordinates on the path components, pushed forward along the indexing of the sheets. -/
theorem preimageHomologyZeroEquiv_apply {W : Set Y} (hW : IsSimpleOpen W) {y : E}
    (hy : p y ∈ W) (z : preimageHomology p W 0) :
    preimageHomologyZeroEquiv hp hW hy z = Finsupp.mapDomain (sheetEquiv hp hW hy)
      (AlgebraicTopology.singularHomologyZeroLinearEquiv (ModuleCat.of ℤ ℤ) ↥(p ⁻¹' W) z) :=
  Finsupp.equivMapDomain_eq_mapDomain _ _

/-- On the zeroth homology of the preimage of a contractible open set, the deck transformation
`y ↦ 1 +ᵥ y` shifts the sheets by one. -/
theorem preimageHomologyZeroEquiv_homologyShift {W : Set Y} (hW : IsSimpleOpen W) {y : E}
    (hy : p y ∈ W) (z : preimageHomology p W 0) :
    preimageHomologyZeroEquiv hp hW hy (homologyShift hp W 0 z) =
      Finsupp.mapDomain (fun j : ℤ => 1 + j) (preimageHomologyZeroEquiv hp hW hy z) := by
  rw [preimageHomologyZeroEquiv_apply, preimageHomologyZeroEquiv_apply,
    ← Finsupp.mapDomain_comp]
  exact AlgebraicTopology.mapDomain_singularHomologyZeroLinearEquiv_map (ModuleCat.of ℤ ℤ)
    (preimageShift hp W) _ _ (fun a => sheetIndex_vadd_apply hp hW hy 1 a) z

/-- The map induced on zeroth homology by the inclusion of the preimage of a contractible open
set `V` into the preimage of a contractible open set `W`: if the base points `y` over `V` and
`y'` over `W` are such that `c +ᵥ y'` and `y` are joined by a path over `W`, then the sheet of
index `j` over `V` lies in the sheet of index `j + c` over `W`. -/
theorem preimageHomologyZeroEquiv_map {V W : Set Y} (hV : IsSimpleOpen V) (hW : IsSimpleOpen W)
    {y y' : E} (hy : p y ∈ V) (hy' : p y' ∈ W) {c : ℤ} (hc : JoinedIn (p ⁻¹' W) (c +ᵥ y') y)
    (g : C(↥(p ⁻¹' V), ↥(p ⁻¹' W))) (hg : ∀ a, (g a : E) = a) (z : preimageHomology p V 0) :
    preimageHomologyZeroEquiv hp hW hy'
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
          (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g)).hom z) =
      Finsupp.mapDomain (fun j : ℤ => j + c) (preimageHomologyZeroEquiv hp hV hy z) := by
  have hVW : p ⁻¹' V ⊆ p ⁻¹' W := fun a ha => by
    have h := (g ⟨a, ha⟩).2
    rwa [hg] at h
  rw [preimageHomologyZeroEquiv_apply, preimageHomologyZeroEquiv_apply,
    ← Finsupp.mapDomain_comp]
  refine AlgebraicTopology.mapDomain_singularHomologyZeroLinearEquiv_map (ModuleCat.of ℤ ℤ)
    g _ _ (fun a => ?_) z
  show sheetIndex hp hW hy' (g a) = sheetIndex hp hV hy a + c
  rw [sheetIndex_eq_iff, hg, add_vadd]
  exact (joinedIn_vadd hp W _ hc).trans
    (((sheetIndex_eq_iff hp hV hy a _).mp rfl).mono hVW)

/-- **Contractible open sets are thin.**  The preimage of a contractible open set of the base
of an infinite cyclic covering has no homology in positive degrees, and the deck transformation
is reduced on its zeroth homology, which it permutes freely. -/
theorem isThin_of_isSimpleOpen {W : Set Y} (hW : IsSimpleOpen W) : IsThin hp W := by
  refine ⟨vanishesFrom_one_of_isSimpleOpen hp hW, ?_⟩
  have := hW.2
  obtain ⟨w⟩ := (inferInstance : Nonempty ↥W)
  obtain ⟨y, hy⟩ := hp.surjective (w : Y)
  have hyW : p y ∈ W := hy ▸ w.2
  have hred : (Finsupp.mapDomain.addMonoidHom (fun s : ℤ => (1 : ℤ) +ᵥ s) :
      (ℤ →₀ ℤ) →+ (ℤ →₀ ℤ)).IsReduced :=
    AddMonoidHom.isReduced_mapDomain_vadd fun s => Or.inl fun j hj => by
      simpa using hj
  exact hred.of_injective (preimageHomologyZeroEquiv hp hW hyW).toAddMonoidHom
    (preimageHomologyZeroEquiv hp hW hyW).injective
    (fun z => preimageHomologyZeroEquiv_homologyShift hp hW hyW z)

end CyclicCovering
