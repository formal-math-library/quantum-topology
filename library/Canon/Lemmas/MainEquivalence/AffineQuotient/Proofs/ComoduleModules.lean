import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartClause
import Canon.Lemmas.MainEquivalence.AffineQuotient.ComoduleClasses
import Canon.Lemmas.MainEquivalence.AffineQuotient.ComoduleValues
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.FirstPower

/-!
# The modules of the sheaf of a representation at the trivial torsors

A sheaf on a classifying stack with the family of modules of a representation `V` of any dimension
at the trivial torsors has there the homology `S ⊗ V`, in degree zero alone.

## Main results

* `MainEquivalence.hasComoduleValues_nerveModules`: the homology in degree zero.
* `MainEquivalence.homologyVanishes_sheafPair_of_comodule`: the other degrees.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory InfinityCat DerivedGeometry
  DerivedGeometry.ComoduleTuple DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open SatakeTheory (torsorModules torsorTuples)
open scoped TensorProduct

namespace MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]

/-- The map of modules of a complex along a map of trivial torsors is over the resolved map of
algebras and acts by the element of the group. -/
theorem valueProj_apply_of_edge {M : ComoduleComplex k H} {a b : TrivialTorsors k H} {f : a ⟶ b}
    {t : (⟨valueAlgebra a, valueModule a M⟩ : SemifreePair k) ⟶ ⟨valueAlgebra b, valueModule b M⟩}
    (ht : SemifreePair.edge t =
      (torsorModules (single M)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :
    SemifreePair.algMap t = resolutionMap (CommDGAlgCat.ofAlgebraMap f.base.hom) ∧
      ∀ {n : ℤ} {w} (_ : w ∈ (valueModule a M).toDGModule.deg n) (x : M.toComod.carrier),
        (valueProj a M).toLinearMap w = M.toExtension a.base x →
          (valueProj b M).toLinearMap (DGModuleOver.Hom.apply t w) = M.twist (pointHom f) x := by
  let F : (SemifreePair.toTuples k).obj ⟨valueAlgebra a, valueModule a M⟩ ⟶
      (SemifreePair.toTuples k).obj ⟨valueAlgebra b, valueModule b M⟩ :=
    (torsorTuples (single M)).map f
  obtain ⟨t₀, h₀⟩ := SemifreePair.exists_toTuples_map_eq F rfl
  obtain rfl : t = t₀ := by
    refine Arrow.mk_injective _ _ (SemifreePair.arrowMk_eq_of_edge_eq t t₀ (ht.trans ?_))
    refine Eq.trans ?_ (LanglandsTheory.edge_eq_edge_toTuples t₀).symm
    rw [h₀]
    exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  refine ⟨congrArg (fun G : (SemifreePair.toTuples k).obj ⟨valueAlgebra a, valueModule a M⟩ ⟶
    (SemifreePair.toTuples k).obj ⟨valueAlgebra b, valueModule b M⟩ => G.hom.algHom) h₀,
      fun {n w} hn x hw => ?_⟩
  obtain ⟨T, hT, hT'⟩ := exists_twist_component f (single M) (0 : Fin 1)
  let z : Fin 1 → (valueModule a M).toDGModule.Homog := fun _ => ⟨n, w, hn⟩
  have h₁ : DGModuleOver.Hom.apply t w = (F.hom.maps (0 : Fin 1)).toFun z :=
    congrArg (fun G : (SemifreePair.toTuples k).obj ⟨valueAlgebra a, valueModule a M⟩ ⟶
      (SemifreePair.toTuples k).obj ⟨valueAlgebra b, valueModule b M⟩ =>
        (G.hom.maps (0 : Fin 1)).toFun z) h₀
  refine (congrArg (valueProj b M).toLinearMap h₁).trans ?_
  refine (ModuleTuple.replacementComponent_map (resolutionProjNat k)
      (extensionMap f (𝟙 (single M))) (0 : Fin 1) z).trans ((hT _).trans ?_)
  exact (congrArg T.toLinearMap hw).trans (hT' x)

/-- The modules of a complex of representations have one position. -/
theorem torsorModules_toNFin (M : ComoduleComplex k H) :
    torsorModules (single M) ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
  ext d x
  refine (SemifreeTuples.toFamily_moduleFamilyToNFin_app d
    (x ⋙ torsorTuples (single M))).trans ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j e => heq_of_eq ?_
  exact tupleExtension_indexHom _ _

/-- The modules of a complex of representations at the trivial torsors, as single modules. -/
def singleTorsorModules (M : ComoduleComplex k H) :
    nerve (TrivialTorsors k H) ⟶ (singleModules k : SSet.{u + 1}) :=
  Subcomplex.lift (torsorModules (single M)) (range_le_fibre _ _ _ (torsorModules_toNFin M))

theorem ofVertex_singleTorsorModules (M : ComoduleComplex k H) (a : TrivialTorsors k H) :
    SemifreePair.ofVertex ((singleTorsorModules M).app _ (nerveEquiv.symm a)) =
      ⟨valueAlgebra a, valueModule a M⟩ := by
  refine Eq.trans (congrArg SemifreePair.ofVertex (Subtype.ext ?_))
    (SemifreePair.ofVertex_toSingle ⟨valueAlgebra a, valueModule a M⟩)
  exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

variable {V : Comod.{u, u, u} k H}

/-- Pairs with the classes of a representation have its modules as homology. -/
theorem hasComoduleValues_of_pairs
    {σ : nerve (TrivialTorsors k H) ⟶ (singleModules k : SSet.{u + 1})}
    {X : TrivialTorsors k H → SemifreePair k}
    (hX : ∀ a, SemifreePair.ofVertex (σ.app _ (nerveEquiv.symm a)) = X a)
    {ρ : ∀ a : TrivialTorsors k H, a.base ≅ (X a).ringHomology.ring}
    {v : ∀ a : TrivialTorsors k H, (a.base ⊗[k] V.carrier) ≃+ (X a).ringHomology.module}
    (hv : ∀ a (r : a.base) t, v a (r • t) = (ρ a).hom.hom r • v a t)
    (hf : ∀ {a b : TrivialTorsors k H} (f : a ⟶ b) (t : X a ⟶ X b),
      SemifreePair.edge t = (σ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)).1 →
      f.base ≫ (ρ b).hom = (ρ a).hom ≫ (SemifreePair.ringHomologyMap t).ring ∧
        ∀ x : V.carrier, (SemifreePair.ringHomologyMap t).map (v a (1 ⊗ₜ x)) =
          v b (TensorProduct.comm k _ _
            ((TrivialTorsors.pointHom f).toLinearMap.lTensor V.carrier (V.coact x)))) :
    HasComoduleValues V (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map σ) ⋙
      singleHomologyIn k 0) := by
  obtain rfl : X = fun a => SemifreePair.ofVertex (σ.app _ (nerveEquiv.symm a)) :=
    funext fun a => (hX a).symm
  have e : ∀ {a b : TrivialTorsors k H} (f : a ⟶ b), (nerveToHo ⋙
      mapHomotopyCategory ((truncation 2).map σ) ⋙ singleHomologyIn k 0).map f =
        SemifreePair.ringHomologyMap (SemifreePair.edgeMap ((nerve.edgeMk f).map σ)) := fun f =>
    HomotopyCategory.lift_map_homMk
      (V := (truncation 2).obj (singleModules k : SSet.{u + 1}))
      (fun v => (SemifreePair.ofVertex v).ringHomologyIn 0)
      (fun e => SemifreePair.ringHomologyMapIn 0 (SemifreePair.edgeMap (SSet.Edge.ofTruncated e)))
      (fun v => SemifreePair.ringHomologyMap_edgeMap_id v)
      (fun h => ringHomologyMap_edgeMap_comp (SSet.Edge.CompStruct.ofTruncated h))
      ((nerve.edgeMk f).map σ).toTruncated
  refine ⟨ρ, v, fun {a b} f => ?_, hv, fun {a b} f x => ?_⟩
  · refine (hf f _ (SemifreePair.edge_edgeMap ((nerve.edgeMk f).map σ))).1.trans ?_
    exact congrArg ((ρ a).hom ≫ ·) (congrArg RingModule.Hom.ring (e f)).symm
  · exact (congrArg (fun φ => RingModule.Hom.map φ (v a (1 ⊗ₜ x))) (e f)).trans
      ((hf f _ (SemifreePair.edge_edgeMap ((nerve.edgeMk f).map σ))).2 x)

/-- The family of modules of a representation has its modules as homology. -/
theorem hasComoduleValues_singleTorsorModules :
    HasComoduleValues V (nerveToHo ⋙
      mapHomotopyCategory ((truncation 2).map (singleTorsorModules (inDegreeZero V))) ⋙
        singleHomologyIn k 0) := by
  choose v hv hvw using exists_comoduleClass V
  refine hasComoduleValues_of_pairs (ofVertex_singleTorsorModules (inDegreeZero V))
    (ρ := fun a => resolvedRing k a.base) hv fun {a b} f t ht => ?_
  obtain ⟨h₁, h₂⟩ := valueProj_apply_of_edge ht
  refine ⟨(resolvedRing_naturality f.base).trans (congrArg (fun φ => (resolvedRing k a.base).hom ≫
    CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap φ)) h₁.symm), fun x => ?_⟩
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (v a (1 ⊗ₜ x))
  rw [← hw]
  refine ((hvw b _ _).2 ((h₂ w.2.1 x ?_).trans ?_)).symm
  · rw [(hvw a w _).1 hw.symm, extensionEquiv_tmul, one_smul]
  · refine LinearMap.congr_fun (f := (inDegreeZero V).evalTensor (TrivialTorsors.pointHom f))
      (g := (extensionEquiv V b.base).toLinearMap.restrictScalars k ∘ₗ
        (TensorProduct.comm k V.carrier b.base).toLinearMap ∘ₗ
          (TrivialTorsors.pointHom f).toLinearMap.lTensor V.carrier) ?_ (V.coact x)
    exact TensorProduct.ext' fun y h => (extensionEquiv_tmul _ y).symm

attribute [local instance] DivisionRing.toRatAlgebra

variable {Z : Prestack k} {s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1})}
  {x : (QCoh Z : SSet.{u + 1}) _⦋0⦌}

/-- A sheaf with the family of modules of a complex has its single modules. -/
theorem areNaturallyEquivalent_sheafSingle {M : ComoduleComplex k H}
    (hx : AreNaturallyEquivalentOver (moduleFamilyProj k) (s ≫ sectionMap Z x)
      (torsorModules (single M))) :
    AreNaturallyEquivalent (s ≫ sheafSingle x) (singleTorsorModules M) :=
  SatakeTheory.areNaturallyEquivalent_singleModules (by
    rwa [Category.assoc, sheafSingle, Subcomplex.lift_ι, singleTorsorModules, Subcomplex.lift_ι])

/-- **A sheaf with the family of modules of a representation** has at the trivial torsors the
extensions of scalars of the representation. -/
theorem hasComoduleValues_nerveModules
    (hx : AreNaturallyEquivalentOver (moduleFamilyProj k) (s ≫ sectionMap Z x)
      (torsorModules (single (inDegreeZero V)))) :
    HasComoduleValues V (nerveModules x s) := by
  have := LanglandsTheory.quasicategory_singleModules (k := k)
  obtain ⟨γ⟩ := (areNaturallyEquivalent_sheafSingle hx).nonempty_iso_hoFunctor
  exact hasComoduleValues_singleTorsorModules.of_iso (Functor.isoWhiskerLeft nerveToHo
    (Functor.isoWhiskerRight (γ.symm ≪≫ eqToIso (mapHomotopyCategory_comp s (sheafSingle x)))
      (singleHomologyIn k 0)))

/-- **Its homology in other degrees vanishes.** -/
theorem homologyVanishes_sheafPair_of_comodule
    (hx : AreNaturallyEquivalentOver (moduleFamilyProj k) (s ≫ sectionMap Z x)
      (torsorModules (single (inDegreeZero V)))) (a : TrivialTorsors k H) {q : ℤ} (hq : q ≠ 0) :
    (sheafPair x (s.app _ (nerveEquiv.symm a))).module.toDGModule.HomologyVanishes q := by
  have := LanglandsTheory.quasicategory_singleModules (k := k)
  obtain ⟨γ⟩ := (areNaturallyEquivalent_sheafSingle hx).nonempty_iso_hoFunctor
  refine (SemifreePair.homologyVanishes_iff_of_vertexIso (y := (singleTorsorModules _).app _
    (nerveEquiv.symm a)) ⟨γ.app (hoObj (nerveEquiv.symm a))⟩ q).2 ?_
  exact (congrArg (fun X : SemifreePair k => X.module.toDGModule.HomologyVanishes q)
    (ofVertex_singleTorsorModules _ a)).mpr (homologyVanishes_comodulePair V a hq)

end MainEquivalence

end
