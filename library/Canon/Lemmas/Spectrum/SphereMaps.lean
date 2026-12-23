import Canon.AlgebraicTopology.Spectrum.HomotopyCategory
import Canon.AlgebraicTopology.Spectrum.SpaceTensor
import Canon.Lemmas.Spectrum.SphereStem

/-!
# Maps out of the sphere spectrum

Maps from the sphere spectrum to a spectrum `Z`, indexed on all finite-dimensional subspaces, are
the points of `Z_0`, and homotopies are paths.  For `V` of dimension `k ≥ 1` the homotopy classes
are the elements of `π_k (Z_V)`.

## Main definitions and results

* `CoordinateFree.sphereSpectrum.ofPoint`: the map given by a point.
* `CoordinateFree.sphereSpectrum.homotopic_iff_joined`: homotopies are paths.
* `CoordinateFree.sphereSpectrum.homotopic_iff_piMap_eq`,
  `CoordinateFree.sphereSpectrum.exists_piMap_eq`: homotopy classes are elements of `π_k (Z_V)`.
-/

universe u

open CategoryTheory OnePoint Topology Module
open scoped unitInterval Topology.Homotopy
open DeltaGeneratedQuillen (piMap loopMap)
open FoundationalLemmas.SphereLSpectrum (spherePrespectrum levelAdd levelHomeomorph)

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

variable (U) in
/-- The zero subspace, as a member of the indexing set of all finite-dimensional subspaces. -/
abbrev zeroLevel : (IndexingSet.univ : IndexingSet U) :=
  ⟨⊥, show FiniteDimensional ℝ (⊥ : Submodule ℝ U) from inferInstance⟩

namespace sphereSpectrum

variable (U) in
/-- The sphere spectrum on all finite-dimensional subspaces. -/
abbrev full : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U) := sphereSpectrum IndexingSet.univ

variable (U) in
/-- The unit `S^V → S_V`. -/
abbrev unit : spherePrespectrum (IndexingSet.univ : IndexingSet U) ⟶ (full U).obj :=
  toSphereSpectrum IndexingSet.univ

/-- The sphere of `V` as that of the complement of zero in `V`. -/
def levelSphere (V : (IndexingSet.univ : IndexingSet U)) :
    OnePoint ↥V.1 ≃ₜ OnePoint ↥(V.1 ⊓ (zeroLevel U).1ᗮ) :=
  (levelHomeomorph V.1).onePointCongr

theorem levelSphere_join {V W : (IndexingSet.univ : IndexingSet U)} (h : V.1 ≤ W.1)
    (v : OnePoint ↥V.1) (a : OnePoint ↥(W.1 ⊓ V.1ᗮ)) :
    levelSphere W (join (levelAdd V W h) (v, a)) =
      join (complementAdd bot_le h) (levelSphere V v, a) := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v =>
    induction a using OnePoint.rec with
    | infty => rw [join_infty_right, join_infty_right]; rfl
    | coe a => rfl

variable {Z : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)}

/-- The value of a map out of the sphere spectrum at the point `1` of `S⁰`. -/
def point (f : full U ⟶ Z) : Z.obj.space (zeroLevel U) :=
  f.hom.map _ ((unit U).map (zeroLevel U) (OnePoint.some 0))

/-- A map out of the sphere spectrum is given by its value at the point `1` of `S⁰`. -/
theorem map_unit (f : full U ⟶ Z) (V : (IndexingSet.univ : IndexingSet U)) (v : OnePoint ↥V.1) :
    f.hom.map V ((unit U).map V v) =
      Z.obj.structureMap (zeroLevel U) V bot_le (point f, levelSphere V v) := by
  have e : v = join (levelAdd (zeroLevel U) V bot_le) (OnePoint.some 0, levelSphere V v) := by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg OnePoint.some (Subtype.ext (zero_add v.1).symm)
  refine Eq.trans ?_ (f.hom.map_structureMap (zeroLevel U) V bot_le
    ((unit U).map (zeroLevel U) (OnePoint.some 0), levelSphere V v))
  exact congrArg (f.hom.map V) ((congrArg ((unit U).map V) e).trans
    ((unit U).map_structureMap (zeroLevel U) V bot_le (OnePoint.some 0, levelSphere V v)))

/-- The map out of the sphere spectrum given by a point. -/
def ofPoint (z : Z.obj.space (zeroLevel U)) : full U ⟶ Z :=
  Prespectrum.descend
    { map := fun V => (Z.obj.structureMap (zeroLevel U) V bot_le).comp
        ((ContinuousMap.const _ z).prodMk ⟨levelSphere V, (levelSphere V).continuous⟩)
      map_base := fun V => Z.obj.structureMap_infty (zeroLevel U) V bot_le z
      map_structureMap := fun V W h p =>
        (congrArg (fun v => Z.obj.structureMap (zeroLevel U) W bot_le (z, v))
          (levelSphere_join h p.1 p.2)).trans
          (Z.obj.structureMap_join (zeroLevel U) V W bot_le h z _ _).symm }

@[simp]
theorem point_ofPoint (z : Z.obj.space (zeroLevel U)) : point (ofPoint z) = z := by
  refine (congrArg (fun q : spherePrespectrum _ ⟶ Z.obj => q.map (zeroLevel U) (OnePoint.some 0))
    (Prespectrum.toSpectrification_descend _)).trans ?_
  exact Z.obj.structureMap_self (zeroLevel U) z

theorem hom_ext {f g : full U ⟶ Z} (h : point f = point g) : f = g :=
  Prespectrum.spectrification_hom_ext <| Prespectrum.Hom.ext <| funext fun V =>
    ContinuousMap.ext fun v => (map_unit f V v).trans <| (congrArg
      (fun z => Z.obj.structureMap (zeroLevel U) V bot_le (z, levelSphere V v)) h).trans
        (map_unit g V v).symm

/-- Maps out of the sphere spectrum are homotopic when their points are joined by a path. -/
theorem homotopic_iff_joined (f g : full U ⟶ Z) :
    Spectrum.homotopic IndexingSet.univ f g ↔ Joined (point f) (point g) := by
  refine ⟨fun ⟨H⟩ => ⟨?_⟩, fun ⟨γ⟩ => ⟨?_⟩⟩
  · exact
      { toFun := fun t => H.map (zeroLevel U) (t, (unit U).map _ (OnePoint.some 0))
        continuous_toFun := (H.map _).continuous.comp (continuous_id.prodMk continuous_const)
        source' := H.map_zero _ _
        target' := H.map_one _ _ }
  · let Y : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U) :=
      ⟨Z.obj.cotensor I, Prespectrum.isSpectrum_cotensor I Z.property⟩
    let ev (t : I) : Y ⟶ Z := ObjectProperty.homMk
      { map := fun V => ⟨fun c : C(I, Z.obj.space V) => c t,
          continuous_eval_const (F := C(I, Z.obj.space V)) t⟩
        map_base := fun _ => rfl
        map_structureMap := fun _ _ _ _ => rfl }
    let Φ : full U ⟶ Y := ofPoint (Z := Y) γ.toContinuousMap
    have h (t : I) (q : full U ⟶ Z) (hq : point q = γ t) : Φ ≫ ev t = q :=
      hom_ext ((congrArg (fun c : C(I, Z.obj.space (zeroLevel U)) => c t)
        (point_ofPoint (Z := Y) γ.toContinuousMap)).trans hq.symm)
    exact
      { map := fun V => (ContinuousMap.uncurry (Z := Z.obj.space V) (Φ.hom.map V)).comp
          ContinuousMap.prodSwap
        map_base := fun V t => congrArg (fun c : C(I, Z.obj.space V) => c t) (Φ.hom.map_base V)
        map_structureMap := fun V W h t p =>
          congrArg (fun c : C(I, Z.obj.space W) => c t) (Φ.hom.map_structureMap V W h p)
        map_zero := fun V x => congrArg (fun q : full U ⟶ Z => q.hom.map V x) (h 0 f γ.source.symm)
        map_one := fun V x => congrArg (fun q : full U ⟶ Z => q.hom.map V x) (h 1 g γ.target.symm) }

variable {V : (IndexingSet.univ : IndexingSet U)} {d : ℕ} {ℓ : Ω^ (Fin (d + 1)) (OnePoint ↥V.1) ∞}

/-- The class of the unit `S^V → S_V`. -/
abbrev unitClass (ℓ : Ω^ (Fin (d + 1)) (OnePoint ↥V.1) ∞) :
    π_ (d + 1) ((full U).obj.space V) ((full U).obj.base V) :=
  piMap ((unit U).map V) ((unit U).map_base V) (d + 1) (GenLoop.homotopyClass ℓ)

variable (Z V) in
/-- The points of `Z_0` are the based maps `S^V → Z_V`. -/
def pointHomeomorph :
    Z.obj.space (zeroLevel U) ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ↥V.1) (Z.obj.base V) :=
  (Z.property (zeroLevel U) V bot_le).homeomorph.trans
    { toFun := fun φ => ⟨φ.1.comp ⟨levelSphere V, (levelSphere V).continuous⟩, φ.2⟩
      invFun := fun φ => ⟨φ.1.comp ⟨(levelSphere V).symm, (levelSphere V).symm.continuous⟩, φ.2⟩
      left_inv := fun φ => Subtype.ext (ContinuousMap.ext fun a =>
        congrArg φ.1 ((levelSphere V).apply_symm_apply a))
      right_inv := fun φ => Subtype.ext (ContinuousMap.ext fun a =>
        congrArg φ.1 ((levelSphere V).symm_apply_apply a))
      continuous_toFun := ((ContinuousMap.continuous_precomp _).comp
        continuous_subtype_val).subtype_mk _
      continuous_invFun := ((ContinuousMap.continuous_precomp _).comp
        continuous_subtype_val).subtype_mk _ }

theorem pointHomeomorph_point (f : full U ⟶ Z) (v : OnePoint ↥V.1) :
    (pointHomeomorph Z V (point f)).1 v = f.hom.map V ((unit U).map V v) :=
  (map_unit f V v).symm

/-- Every element of `π_k (Z_V)` is the image of the class of the unit. -/
theorem exists_piMap_eq (hℓ : GenLoop.IsCollapse ℓ)
    (c : π_ (d + 1) (Z.obj.space V) (Z.obj.base V)) :
    ∃ f : full U ⟶ Z, piMap (f.hom.map V) (f.hom.map_base V) (d + 1) (unitClass ℓ) = c := by
  induction c using Quotient.inductionOn with
  | h q =>
    obtain ⟨G, hG⟩ := hℓ.exists_eq_comp (Z := Unit) (q.1.comp ⟨Prod.snd, continuous_snd⟩)
      fun _ u hu => q.2 u hu
    have hG₀ : G ((), ∞) = Z.obj.base V := by
      rw [← ℓ.2 _ Cube.zero_mem_boundary]
      exact (hG () _).trans (q.2 _ Cube.zero_mem_boundary)
    let f := ofPoint ((pointHomeomorph Z V).symm ⟨G.curry (), hG₀⟩)
    have hf (u : Fin (d + 1) → I) : f.hom.map V ((unit U).map V (ℓ u)) = q u := by
      rw [← pointHomeomorph_point, point_ofPoint, Homeomorph.apply_symm_apply]
      exact hG () u
    exact ⟨f, congrArg GenLoop.homotopyClass (GenLoop.ext _ _ hf)⟩

/-- Maps out of the sphere spectrum are homotopic when they agree on the class of the unit. -/
theorem homotopic_iff_piMap_eq (hℓ : GenLoop.IsCollapse ℓ) (f g : full U ⟶ Z) :
    Spectrum.homotopic IndexingSet.univ f g ↔
      piMap (f.hom.map V) (f.hom.map_base V) (d + 1) (unitClass ℓ) =
        piMap (g.hom.map V) (g.hom.map_base V) (d + 1) (unitClass ℓ) := by
  have hb {u : Fin (d + 1) → I} (hu : u ∈ Cube.boundary (Fin (d + 1))) (q : full U ⟶ Z) :
      q.hom.map V ((unit U).map V (ℓ u)) = Z.obj.base V :=
    (congrArg (fun v => q.hom.map V ((unit U).map V v)) (ℓ.2 u hu)).trans
      ((congrArg (q.hom.map V) ((unit U).map_base V)).trans (q.hom.map_base V))
  rw [homotopic_iff_joined]
  refine ⟨fun ⟨γ⟩ => GenLoop.homotopyClass_eq_iff.2 ⟨?_⟩, fun h => ?_⟩
  · exact
      { toFun := fun p => (pointHomeomorph Z V (γ p.1)).1 (ℓ p.2)
        continuous_toFun := continuous_eval.comp ((continuous_subtype_val.comp
          ((pointHomeomorph Z V).continuous.comp (γ.continuous.comp continuous_fst))).prodMk
            (ℓ.1.continuous.comp continuous_snd))
        map_zero_left := fun u => by rw [γ.source]; exact pointHomeomorph_point f (ℓ u)
        map_one_left := fun u => by rw [γ.target]; exact pointHomeomorph_point g (ℓ u)
        prop' := fun t u hu => (congrArg (pointHomeomorph Z V (γ t)).1 (ℓ.2 u hu)).trans
          ((pointHomeomorph Z V (γ t)).2.trans (hb hu f).symm) }
  · obtain ⟨H⟩ := GenLoop.homotopyClass_eq_iff.1 h
    obtain ⟨G, hG⟩ := hℓ.exists_eq_comp H.toContinuousMap fun t u hu =>
      (H.eq_fst t hu).trans (hb hu f)
    have hG₀ (t : I) : G.curry t ∞ = Z.obj.base V := by
      rw [← ℓ.2 _ Cube.zero_mem_boundary]
      exact (hG t _).trans ((H.eq_fst t Cube.zero_mem_boundary).trans (hb Cube.zero_mem_boundary f))
    have key {t : I} {q : full U ⟶ Z} (hq : ∀ u, H (t, u) = q.hom.map V ((unit U).map V (ℓ u))) :
        (pointHomeomorph Z V).symm ⟨G.curry t, hG₀ t⟩ = point q := by
      rw [Homeomorph.symm_apply_eq]
      refine Subtype.ext (ContinuousMap.ext fun v => ?_)
      obtain ⟨u, rfl⟩ := hℓ.surjective v
      exact (hG t u).trans ((hq u).trans (pointHomeomorph_point q (ℓ u)).symm)
    exact ⟨{
      toFun := fun t => (pointHomeomorph Z V).symm ⟨G.curry t, hG₀ t⟩
      continuous_toFun := (Homeomorph.continuous _).comp (G.curry.continuous.subtype_mk _)
      source' := key fun u => H.apply_zero u
      target' := key fun u => H.apply_one u }⟩

end sphereSpectrum

end CoordinateFree

end
