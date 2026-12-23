import Canon.MainEquivalence.ConstantType

/-!
# Bundles of constant type as points of a stack

Let `B → T` be the projection of a Borel subgroup to its torus, and `F` a bundle for `T` on a curve.
The bundles for `B` of type `F` are the points of the stack of bundles with fixed torus bundle `F`.

## Main results

* `MainEquivalence.isEquivalence_constantTypeFunctor`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  LanglandsStatement HopfAlgebra HopfAlgebra.BorelTorus LanglandsTheory.BunPicard TensorProduct
  Opposite AlgebraicGeometry.SchemeTorsor

namespace MainEquivalence

section Induced

variable {k : Type u} [CommRing k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]

/-- Equivariant maps extend to the induced torsor. -/
theorem existsUnique_mapOver_inducedAlong {Y Y' : Over (Spec (CommRingCat.of k))}
    {Q : SchemeTorsor P Y'} {F : SchemeTorsor M Y} {f : Y' ⟶ Y} {h : Q.tot ⟶ F.tot}
    (h₁ : h ≫ F.proj = Q.proj ≫ f) (h₂ : Q.act ≫ h = lift (fst _ _ ≫ h) (snd _ _ ≫ π) ≫ F.act) :
    ∃! m : MapOver f (inducedAlong π Q) F, toInducedAlong π Q ≫ m.hom = h := by
  obtain ⟨θ, ⟨h₃, h₄, h₅⟩, hu⟩ := existsUnique_induced_desc π (toInducedAlong π Q)
    (toInducedAlong_proj π Q) (act_toInducedAlong π Q) h h₁ h₂
  exact ⟨⟨θ, isPullback_of_equivariant θ h₄ h₅, h₅⟩, h₃,
    fun m hm ↦ MapOver.ext (hu m.hom ⟨hm, m.isPullback.w, m.act_hom⟩)⟩

/-- Maps of an induced torsor are determined on the torsor. -/
theorem mapOver_ext_inducedAlong {Y Y' : Over (Spec (CommRingCat.of k))} {Q : SchemeTorsor P Y'}
    {F : SchemeTorsor M Y} {f : Y' ⟶ Y} {m n : MapOver f (inducedAlong π Q) F}
    (h : toInducedAlong π Q ≫ m.hom = toInducedAlong π Q ≫ n.hom) : m = n :=
  (existsUnique_mapOver_inducedAlong (h := toInducedAlong π Q ≫ n.hom)
    (by rw [Category.assoc, n.isPullback.w, toInducedAlong_proj_assoc])
    (by rw [reassoc_of% act_toInducedAlong π Q, n.act_hom, comp_lift_assoc]; simp)).unique h rfl

/-- Maps of bundles to an induced bundle are determined on the torsor. -/
theorem hom_ext_toInducedAlong {V : BunPoint X M} {E : BunPoint X P}
    {m n : V ⟶ (inducedFunctor X π).obj E} (h : m.map = n.map)
    (h' : toInducedAlong π E.torsor ≫ m.torsor.hom = toInducedAlong π E.torsor ≫ n.torsor.hom) :
    m = n := by
  obtain ⟨f, m⟩ := m
  obtain ⟨_, n⟩ := n
  obtain rfl : f = _ := h
  exact congrArg (BunPoint.Hom.mk f) (mapOver_ext_inducedAlong h')

/-- Maps that commute with the maps to a fixed bundle are maps of bundles of constant type. -/
theorem comp_map_of_toType {F : SchemeTorsor M X}
    {E E' : BundlesOfType X π ⟨.of k k, F.pullback (fst X _)⟩} (q : E.right ⟶ E'.right)
    (h : q.torsor.hom ≫ E.toType ≫ F.pullbackFst _ = E'.toType ≫ F.pullbackFst _) :
    E.hom ≫ (inducedFunctor X π).map q = E'.hom := by
  have h₁ : (E.hom ≫ (inducedFunctor X π).map q).map = E'.hom.map :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  refine hom_ext_toInducedAlong h₁ ((F.isPullback_pullbackFst _).hom_ext ?_ ?_)
  · refine Eq.trans ?_ (h.trans (Category.assoc _ _ _))
    exact congrArg (· ≫ F.pullbackFst _) (toInducedAlong_inducedMapOver_assoc q.torsor _)
  · refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (toInducedAlong _ _ ≫ ·) ?_)
      (Category.assoc _ _ _).symm)
    refine (MapOver.isPullback _).w.trans (Eq.trans ?_ E'.hom.torsor.isPullback.w.symm)
    exact congrArg (fun a ↦ _ ≫ X ◁ (algSpec (.of k)).map (Quiver.Hom.op a)) h₁

end Induced

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hinj : Function.Injective P.productHom)
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) (F : SchemeTorsor P.torusGroup X)

/-- Maps of points are determined by the maps of bundles for the Borel subgroup. -/
theorem hom_ext_borel {A A' : BunUnipotentPoint P X F} {m n : A ⟶ A'} (h : m.borel = n.borel) :
    m = n := by
  have hid : X ◁ (algSpec (.of k)).map (𝟙 A'.borel.algebra).op = 𝟙 _ := by simp
  obtain ⟨η, hη, -⟩ := existsUnique_mapOver_inducedAlong (π := P.borelInclusion)
    (A'.inducesGroup.comp_proj.trans (congrArg _ hid.symm)) A'.inducesGroup.equivariant
  have : IsIso (X ◁ (algSpec (.of k)).map (𝟙 A'.borel.algebra).op) := by rw [hid]; infer_instance
  have := η.isPullback.isIso_fst_of_isIso
  have hg : m.group.map = n.group.map :=
    m.group_map.trans ((congrArg BunPoint.Hom.map h).trans n.group_map.symm)
  let e : A'.groupPoint ⟶ (inducedFunctor X P.borelInclusion).obj A'.borel := ⟨𝟙 _, η⟩
  have key : m.group ≫ e = n.group ≫ e := hom_ext_toInducedAlong (congrArg (· ≫ 𝟙 _) hg) (by
    change _ ≫ η.hom ≫ m.group.torsor.hom = _ ≫ η.hom ≫ n.group.torsor.hom
    rw [reassoc_of% hη, reassoc_of% hη, ← m.hom_toGroup, ← n.hom_toGroup, h])
  exact BunUnipotentPoint.Hom.ext h (BunPoint.Hom.ext hg ((cancel_epi η.hom).1
    (congrArg (·.torsor.hom) key)))

/-- **The points of the stack of bundles with fixed torus bundle** are the bundles of constant
type. -/
theorem isEquivalence_constantTypeFunctor : (constantTypeFunctor hinj hr F).IsEquivalence where
  faithful := ⟨fun h ↦ StructuredArrow.ext _ _ (congrArg BunUnipotentPoint.Hom.borel h)⟩
  full := ⟨fun q ↦ ⟨StructuredArrow.homMk q.borel
    (comp_map_of_toType (π := groupMap r) q.borel q.hom_toFixed), hom_ext_borel F rfl⟩⟩
  essSurj := ⟨fun A ↦ by
    obtain ⟨h₁, h₂⟩ := (inducesTorusTorsor_iff hinj hr).1 A.fixed
    let f : CommAlgCat.of k k ⟶ A.borel.algebra := CommAlgCat.ofHom (Algebra.ofId k _)
    let t : A.borel.torsor.tot ⟶ (F.pullback (fst X _)).tot := (F.isPullback_pullbackFst _).lift
      A.toFixed (A.borel.torsor.proj ≫ X ◁ (algSpec (.of k)).map f.op)
      (by rw [h₁, Category.assoc, whiskerLeft_fst])
    have ht : t ≫ F.pullbackFst _ = A.toFixed := (F.isPullback_pullbackFst _).lift_fst _ _ _
    have ht' : t ≫ (F.pullback _).proj = A.borel.torsor.proj ≫ X ◁ (algSpec (.of k)).map f.op :=
      (F.isPullback_pullbackFst _).lift_snd _ _ _
    have hid : X ◁ (algSpec (.of k)).map (𝟙 A.borel.algebra).op = 𝟙 _ := by simp
    obtain ⟨θ, hθ, -⟩ := existsUnique_mapOver_inducedAlong (π := groupMap r) ht' (by
      refine (F.isPullback_pullbackFst _).hom_ext ?_ ?_
      · rw [Category.assoc, ht, h₂, Category.assoc, act_pullbackFst, comp_lift_assoc,
          lift_fst_assoc, Category.assoc, ht, lift_snd]
        rfl
      · rw [Category.assoc, ht', Category.assoc, act_proj, lift_fst_assoc, Category.assoc, ht',
          reassoc_of% A.borel.torsor.act_proj])
    obtain ⟨η, hη, -⟩ := existsUnique_mapOver_inducedAlong (π := P.borelInclusion)
      (A.inducesGroup.comp_proj.trans (congrArg _ hid.symm)) A.inducesGroup.equivariant
    let E : BundlesOfType X (groupMap r) (constantType F) :=
      StructuredArrow.mk (Y := A.borel) ⟨f, θ⟩
    let m : A ⟶ constantTypePoint hinj hr F E :=
      { borel := 𝟙 _
        group := ⟨𝟙 _, η⟩
        group_map := rfl
        hom_toFixed := (Category.id_comp _).trans (ht.symm.trans (congrArg (· ≫ _) hθ.symm))
        hom_toGroup := (Category.id_comp _).trans hη.symm }
    have := BunUnipotentPoint.isStronglyCocartesian m
    have : IsIso ((BunUnipotentPoint.toAlgebra P X F).map m) :=
      inferInstanceAs (IsIso (𝟙 A.borel.algebra))
    have := Functor.IsStronglyCocartesian.isIso_of_base_isIso (BunUnipotentPoint.toAlgebra P X F)
      ((BunUnipotentPoint.toAlgebra P X F).map m) m
    exact ⟨E, ⟨(asIso m).symm⟩⟩⟩

end MainEquivalence

end
