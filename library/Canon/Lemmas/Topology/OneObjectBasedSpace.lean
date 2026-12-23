import Canon.CategoryTheory.Enriched.BasedSpace.Free
import Canon.Lemmas.Topology.BasedKSpaceLifting
import Canon.Lemmas.Topology.WeakHomotopyEquivComponents
import Canon.Lemmas.Topology.WeakHomotopyEquivContractible
import Canon.Topology.Category.DeltaGenerated.Quillen.FibreLoops

/-!
# Small based spaces, and the based-space category with one object

The point, `S⁰` and the based interval with maps between them that separate weak equivalences from
Serre fibrations, and diagrams of based spaces over the category with one object and hom-space
`S⁰`.
-/

universe u w

open CategoryTheory MonoidalCategory Topology unitInterval

attribute [local instance] KTopStar.instMonoidalT KTopStar.instSymmetricT

namespace KTopStar

variable {A B : TObj.{u}}

/-- An isomorphism of `T` is a homeomorphism of underlying spaces. -/
def toHomeomorph (e : A ≅ B) : A.obj.right ≃ₜ B.obj.right where
  toFun := toContinuousMap e.hom
  invFun := toContinuousMap e.inv
  left_inv x := ContinuousMap.congr_fun (congrArg toContinuousMap e.hom_inv_id) x
  right_inv x := ContinuousMap.congr_fun (congrArg toContinuousMap e.inv_hom_id) x
  continuous_toFun := (toContinuousMap e.hom).continuous
  continuous_invFun := (toContinuousMap e.inv).continuous

theorem weakHomotopyEquivalences_of_iso (e : A ≅ B) : weakHomotopyEquivalences e.hom :=
  (toHomeomorph e).isWeakHomotopyEquiv

theorem serreFibrations_of_iso (e : A ≅ B) : serreFibrations e.hom := fun _ g H h =>
  ⟨((toHomeomorph e).symm : C(_, _)).comp H, fun c =>
    (congrArg (toHomeomorph e).symm (h c)).trans ((toHomeomorph e).symm_apply_apply (g c)),
    ContinuousMap.ext fun q => (toHomeomorph e).apply_symm_apply (H q)⟩

theorem serreFibrations_comp {C : TObj.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : serreFibrations f) (hg : serreFibrations g) : serreFibrations (f ≫ g) := fun n c H h => by
  obtain ⟨G, hG, hGp⟩ := hg n ((toContinuousMap f).comp c) H h
  obtain ⟨G', hG', hGp'⟩ := hf n c G hG
  exact ⟨G', hG', by
    change ((toContinuousMap g).comp (toContinuousMap f)).comp G' = H
    rw [ContinuousMap.comp_assoc, hGp', hGp]⟩

/-- The one-point based space. -/
noncomputable abbrev point : TObj.{u} := addBasepoint PEmpty.{u + 1}

noncomputable instance : Unique (point.{u}).obj.right where
  default := base point.obj
  uniq x := by
    obtain ⟨p, rfl⟩ : ∃ p : PEmpty.{u + 1} ⊕ PUnit.{u + 1}, KTop.toK p = x :=
      ⟨KTop.fromK x, rfl⟩
    cases p with
    | inl k => exact k.elim
    | inr t => rfl

/-- `S⁰`. -/
noncomputable abbrev twoPoint : TObj.{u} := addBasepoint PUnit.{u + 1}

/-- The inclusion of the basepoint into `S⁰`. -/
noncomputable def basepointInclusion : point.{u} ⟶ twoPoint.{u} :=
  addBasepointMap ⟨PEmpty.elim, continuous_of_discreteTopology⟩

/-- The map of `S⁰` onto the point. -/
noncomputable def toPoint : twoPoint.{u} ⟶ point.{u} :=
  ObjectProperty.homMk (bmk (fun _ => base point.obj) continuous_const rfl)

theorem serreFibrations_basepointInclusion : serreFibrations basepointInclusion.{u} := by
  intro n g H h
  refine ⟨ContinuousMap.const _ (base point.obj), fun c => Subsingleton.elim _ _,
    ContinuousMap.ext fun q => ?_⟩
  let H' : C((I^(Fin n)) × I, PUnit.{u + 1} ⊕ PUnit.{u + 1}) :=
    ⟨fun z => KTop.fromK (H z), WithGeneratedByTopology.continuous_equiv.comp H.continuous⟩
  have hconst : H' q = H' (q.1, 0) := IsPreconnected.subsingleton
    (isPreconnected_range H'.continuous) ⟨q, rfl⟩ ⟨(q.1, 0), rfl⟩
  have := (WithGeneratedByTopology.equiv (X := KTop.KTest.{u})).injective hconst
  rw [this, h q.1]
  exact congrArg (toContinuousMap basepointInclusion) (Subsingleton.elim _ _)

theorem not_weakHomotopyEquivalences_basepointInclusion :
    ¬ weakHomotopyEquivalences basepointInclusion.{u} := by
  intro hw
  obtain ⟨x, hx⟩ := hw.exists_joined_apply (KTop.toK (Sum.inl PUnit.unit))
  rw [Subsingleton.elim x (base point.obj)] at hx
  have h := (hx.map (WithGeneratedByTopology.continuous_equiv (X := KTop.KTest.{u})
    (Y := PUnit.{u + 1} ⊕ PUnit.{u + 1}))).eq_in_totallyDisconnectedSpace
  exact Sum.inr_ne_inl h

/-- The interval based at `0`. -/
noncomputable abbrev interval : TObj.{u} :=
  ⟨ofPt KTop.Iobj (ULift.up 0),
    (⟨fun _ g => (isCompact_range g.continuous).isClosed⟩ :
      WeakHausdorffSpace.{u} KTop.Iobj.{u})⟩

/-- The inclusion of the basepoint into the interval. -/
noncomputable def intervalBase : point.{u} ⟶ interval.{u} :=
  ObjectProperty.homMk (bmk (fun _ => ULift.up 0) continuous_const rfl)

theorem not_serreFibrations_intervalBase : ¬ serreFibrations intervalBase.{u} := by
  intro h
  obtain ⟨G, -, hG⟩ := h 0 (ContinuousMap.const _ (base point.obj))
    ⟨fun q => ULift.up q.2, continuous_uliftUp.comp continuous_snd⟩ fun _ => rfl
  have : (0 : I) = 1 := congrArg ULift.down
    (ContinuousMap.congr_fun hG (default, 1) : (ULift.up 0 : ULift.{u} I) = ULift.up 1)
  exact zero_ne_one this

theorem weakHomotopyEquivalences_intervalBase : weakHomotopyEquivalences intervalBase.{u} := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace (ULift.{u} I) := Homeomorph.ulift.contractibleSpace
  have : ContractibleSpace (interval.{u}).obj.right :=
    inferInstanceAs (ContractibleSpace (ULift.{u} I))
  exact ContinuousMap.isWeakHomotopyEquiv_of_contractibleSpace (toContinuousMap intervalBase.{u})

/-- The map of the interval onto the point. -/
noncomputable def intervalToPoint : interval.{u} ⟶ point.{u} :=
  ObjectProperty.homMk (bmk (fun _ => base point.obj) continuous_const rfl)

theorem weakHomotopyEquivalences_intervalToPoint :
    weakHomotopyEquivalences intervalToPoint.{u} := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace (ULift.{u} I) := Homeomorph.ulift.contractibleSpace
  have : ContractibleSpace (interval.{u}).obj.right :=
    inferInstanceAs (ContractibleSpace (ULift.{u} I))
  exact ContinuousMap.isWeakHomotopyEquiv_of_contractibleSpace (toContinuousMap intervalToPoint.{u})

theorem serreFibrations_intervalToPoint : serreFibrations intervalToPoint.{u} := fun _ g _ _ =>
  ⟨g.comp ContinuousMap.fst, fun _ => rfl, ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩

/-- The inclusion of `S⁰` into the interval at its two ends. -/
noncomputable def endsInclusion : twoPoint.{u} ⟶ interval.{u} :=
  extendPoint (ContinuousMap.const _ (ULift.up 1))

theorem serreFibrations_toPoint : serreFibrations toPoint.{u} := fun _ g _ _ =>
  ⟨g.comp ContinuousMap.fst, fun _ => rfl, ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩

theorem not_weakHomotopyEquivalences_toPoint : ¬ weakHomotopyEquivalences toPoint.{u} := by
  intro hw
  have h := hw.joined_of_joined_apply (x := KTop.toK (Sum.inl PUnit.unit))
    (y := base twoPoint.obj) (Joined.refl _)
  exact Sum.inl_ne_inr (h.map (WithGeneratedByTopology.continuous_equiv (X := KTop.KTest.{u})
    (Y := PUnit.{u + 1} ⊕ PUnit.{u + 1}))).eq_in_totallyDisconnectedSpace

end KTopStar

namespace HomotopicalAlgebra

open CategoryTheory.EnrichedDiagram KTopStar

/-! ### The category with one object and hom-space `S⁰` -/

/-- The object of the one-object `T`-category. -/
inductive OneObject : Type
  | star

noncomputable instance : EnrichedCategory KTopStar.TObj.{u} OneObject where
  Hom _ _ := 𝟙_ _
  id _ := 𝟙 _
  comp _ _ _ := (λ_ _).hom
  id_comp _ _ := by
    change (λ_ (𝟙_ TObj.{u})).inv ≫ 𝟙 (𝟙_ TObj.{u}) ▷ 𝟙_ TObj.{u} ≫ (λ_ (𝟙_ TObj.{u})).hom = 𝟙 _
    monoidal
  comp_id _ _ := by
    change (ρ_ (𝟙_ TObj.{u})).inv ≫ 𝟙_ TObj.{u} ◁ 𝟙 (𝟙_ TObj.{u}) ≫ (λ_ (𝟙_ TObj.{u})).hom = 𝟙 _
    monoidal
  assoc _ _ _ _ := by monoidal

/-- A based space as a `D`-space over the one-object category. -/
noncomputable def ofSpace (A : TObj.{u}) : EnrichedDiagram TObj.{u} OneObject where
  obj _ := A
  act _ _ := (ρ_ A).hom
  act_id _ := by
    change A ◁ 𝟙 _ ≫ _ = _
    simp
  act_comp _ _ _ := by
    change A ◁ (λ_ (𝟙_ TObj.{u})).hom ≫ _ = _
    monoidal

/-- A based map as a map of `D`-spaces over the one-object category. -/
noncomputable def ofMap {A B : TObj.{u}} (p : A ⟶ B) : ofSpace A ⟶ ofSpace B :=
  { app _ := p
    comm _ _ := (rightUnitor_naturality p).symm }

/-- The free map on the basepoint of `S⁰` does not lift against that inclusion. -/
theorem not_hasLiftingProperty_free_basepointInclusion :
    ¬ HasLiftingProperty ((free OneObject.star).map basepointInclusion.{u})
      (ofMap basepointInclusion.{u}) := by
  rw [(freeAdjunction OneObject.star).hasLiftingProperty_iff]
  intro h
  have h' : HasLiftingProperty basepointInclusion.{u} basepointInclusion.{u} := h
  let sq : CommSq (𝟙 _) basepointInclusion.{u} basepointInclusion.{u} (𝟙 _) := ⟨by simp⟩
  have : IsIso basepointInclusion.{u} := ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩
  exact not_weakHomotopyEquivalences_basepointInclusion
    ((toHomeomorph (asIso basepointInclusion.{u})).isWeakHomotopyEquiv)

/-- The inclusion of the basepoint into `S⁰` lifts against the disks of positive dimension. -/
theorem hasLiftingProperty_disk_succ_basepointInclusion (n : ℕ) :
    HasLiftingProperty (addBasepointMap (TopCat.diskBoundaryInclusion.{u} (n + 1)).hom)
      basepointInclusion.{u} := by
  rw [hasLiftingProperty_addBasepointMap_iff]
  intro g H h
  refine ⟨ContinuousMap.const _ (base point.obj), fun _ => Subsingleton.elim _ _,
    ContinuousMap.ext fun q => ?_⟩
  have : PreconnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  let φ : TopCat.disk.{u} (n + 1) ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    Homeomorph.ulift
  have : PreconnectedSpace (TopCat.disk.{u} (n + 1)) :=
    φ.symm.surjective.denseRange.preconnectedSpace φ.symm.continuous
  let b : TopCat.diskBoundary.{u} (n + 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let H' : C(TopCat.disk.{u} (n + 1), PUnit.{u + 1} ⊕ PUnit.{u + 1}) :=
    ⟨fun z => KTop.fromK (H z), WithGeneratedByTopology.continuous_equiv.comp H.continuous⟩
  have hconst : H' q = H' (TopCat.diskBoundaryInclusion (n + 1) b) := IsPreconnected.subsingleton
    (isPreconnected_range H'.continuous) ⟨_, rfl⟩ ⟨_, rfl⟩
  have e := (WithGeneratedByTopology.equiv (X := KTop.KTest.{u})).injective hconst
  exact ((e.trans (h b)).trans
    (congrArg (toContinuousMap basepointInclusion) (Subsingleton.elim _ _))).symm

/-- The inclusion of the basepoint into `S⁰` does not lift against the `0`-disk. -/
theorem not_hasLiftingProperty_disk_zero_basepointInclusion :
    ¬ HasLiftingProperty (addBasepointMap (TopCat.diskBoundaryInclusion.{u} 0).hom)
      basepointInclusion.{u} := by
  rw [hasLiftingProperty_addBasepointMap_iff]
  intro h
  have hE : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := ⟨fun x => by
    have := x.2
    rw [Metric.mem_sphere, Subsingleton.elim x.1 0, dist_self] at this
    exact zero_ne_one this⟩
  have : IsEmpty (TopCat.diskBoundary.{u} 0) := ⟨fun x => hE.false x.down⟩
  obtain ⟨G, -, hG⟩ := h ⟨isEmptyElim, continuous_of_discreteTopology⟩
    (ContinuousMap.const _ (KTop.toK (Sum.inl PUnit.unit))) isEmptyElim
  let z : TopCat.disk.{u} 0 := ⟨⟨0, by simp⟩⟩
  have e := ContinuousMap.congr_fun hG z
  rw [ContinuousMap.comp_apply, Subsingleton.elim (G z) (base point.obj)] at e
  exact Sum.inr_ne_inl (congrArg KTop.fromK e)

end HomotopicalAlgebra
