import Canon.Lemmas.MainEquivalence.CentralCharacters.TorusTypes
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.PointRank
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ReductionSheaves
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.TorusKernel

/-!
# The kernel of an isogeny from a product with a torus fixes values

Let `G × S ⟶ M` be an isogeny with a torus `S`. The type of a local system of the dual of `M`, seen
in `G × S`, is zero in `S`. So a point of the kernel acts on `G` through a central point at which
the type is trivial. If such central points of `G` fix the sections of the sheaf of the local
system, then the kernel fixes all values of `G × S` there.

## Main results

* `SatakeTheory.MainEquivalence.exists_hasType_fst`: the type of a local system of the dual of `M`.
* `SatakeTheory.MainEquivalence.fixedValues_eq_top_of_torus`: the kernel fixes the values.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsSpectral HopfAlgebra MonoidalCategory TensorProduct
  SatakeTheory.CoarseFunctor _root_.MainEquivalence
open scoped MonObj

/-- What an endomorphism fixes, the corresponding one fixes after a functor. -/
theorem CategoryTheory.comp_map_eq_of_iso {A₁ A₂ S₁ S₂ : Type*} [Category* A₁] [Category* A₂]
    [Category* S₁] [Category* S₂] {e₁ : S₁ ⥤ A₁} {e₂ : S₂ ⥤ A₂} {q : S₁ ⥤ S₂} {l : A₁ ⥤ A₂}
    (i : q ⋙ e₂ ≅ e₁ ⋙ l) {U N : S₁} {β₂ : e₂.obj (q.obj U) ⟶ e₂.obj (q.obj U)}
    {β₁ : e₁.obj U ⟶ e₁.obj U} (h : β₂ ≫ i.hom.app U = i.hom.app U ≫ l.map β₁) {a : U ⟶ N}
    (ha : β₁ ≫ e₁.map a = e₁.map a) {M : S₂} (t : q.obj N ⟶ M) :
    β₂ ≫ e₂.map (q.map a ≫ t) = e₂.map (q.map a ≫ t) := by
  have h₁ : e₂.map (q.map a) ≫ i.hom.app N = i.hom.app U ≫ l.map (e₁.map a) := i.hom.naturality a
  have h₂ : β₂ ≫ e₂.map (q.map a) = e₂.map (q.map a) := by
    refine (cancel_mono (i.hom.app N)).1 ?_
    rw [Category.assoc, h₁, ← Category.assoc, h, Category.assoc, ← l.map_comp, ha]
  rw [e₂.map_comp, ← Category.assoc, h₂]

namespace SatakeTheory.MainEquivalence

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}

/-- **All values at a local system are fixed if the sections are**, if the left adjoint of the
Langlands functor is fully faithful. -/
theorem fixedValues_eq_top_of_section [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
    (hGd : IsReductive k Hd) (D : LanglandsDatum X P Pd) [IsIso D.adj.unit]
    {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      D.LS.obj} {F : Over (Spec (CommRingCat.of k))} [GrpObj F] {j : F ⟶ hopfGroup k H}
    [IsMonHom j] (hj : SchemeTorsor.IsCentralPoint j)
    {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} (hA : IsClosedPoint A)
    {N : D.Sheaves} (hN : IsPointSheaf D.LS (localSystemPoint f A).pt N)
    (h : ∀ z (v : D.unit ⟶ N), (D.pointAction hj z).app D.vacuum ≫ D.e.map v = D.e.map v) (i : ℤ) :
    D.fixedValues hj N i = ⊤ := by
  refine eq_top_iff.2 fun x _ z => ?_
  obtain rfl | hi := eq_or_ne i 0
  · have h' (x : D.vacuum ⟶ D.e.obj N) : (D.pointAction hj z).app D.vacuum ≫ x = x := by
      obtain ⟨v, rfl⟩ := D.adj.fullyFaithfulLOfIsIsoUnit.map_surjective x
      exact h z v
    exact (cancel_mono ((shiftFunctorZero D.Crystals ℤ).hom.app (D.e.obj N))).1
      ((Category.assoc _ _ _).trans (h' _))
  · rw [(finrank_value_of_hasUnitAt hG hGd D hA hN fun _ _ _ =>
      D.adj.fullyFaithfulLOfIsIsoUnit.map_bijective _ _).2 i hi x]
    exact Limits.comp_zero

variable [Algebra.FiniteType k Hd] {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z]
  [Module.Finite ℤ Z] {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {Λ' : Type u} [AddCommGroup Λ']
  [Module.Free ℤ Λ'] [Module.Finite ℤ Λ'] {Hd' : Type u} [CommRing Hd'] [HopfAlgebra k Hd']
  [Algebra.FiniteType k Hd'] [ConnectedSpace (PrimeSpectrum Hd')] {P' : Pinning k H' Λ'}
  {Pd' : Pinning k Hd' (Module.Dual ℤ Λ')} {T : Pinning k (AddMonoidAlgebra k Z) Z}
  {Td : Pinning k (AddMonoidAlgebra k (Module.Dual ℤ Z)) (Module.Dual ℤ Z)}
  {Q : Pinning k (H ⊗[k] AddMonoidAlgebra k Z) (Λ × Z)}
  {Qd : Pinning k (Hd ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z)) (Module.Dual ℤ (Λ × Z))}
  {φ : H' →ₐc[k] H ⊗[k] AddMonoidAlgebra k Z} {c : Λ' →+ Λ × Z}
  {φd : Hd ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z) →ₐc[k] Hd'}
  [Algebra.FiniteType k (Hd ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z))]
  [ConnectedSpace (PrimeSpectrum (Hd ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z)))]
  (hGd : IsReductive k Hd) (hGd' : IsReductive k Hd') (hTd : Function.Injective Td.torus)
  (hQd : IsProduct Pd Td Qd (LinearMap.fst ℤ Λ Z).dualMap.toAddMonoidHom
    (LinearMap.snd ℤ Λ Z).dualMap.toAddMonoidHom)
  (hφd : IsIsogeny Pd' Qd φd c.toIntLinearMap.dualMap.toAddMonoidHom)

include hGd hGd' hTd hQd hφd

/-- **The type of a local system of the dual of `M`**, seen in `G × S`, is zero in the torus. -/
theorem exists_hasType_fst {J : Type u} [Finite J]
    {C : CellDatum k Hd J (Module.Dual ℤ Λ) (Module.Dual ℤ Λ →+ ℤ)} {b : C.P.Base}
    (hC : IsCellDatumOf Pd.toBorelTorus C b) {a : Reduction φd X} (ha : IsClosedPoint a.small) :
    ∃ (a' : Reduction (H' := Hd ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z))
      (FDComod.includeLeftBialgHom k Hd _) X) (x : Λ),
      a'.small = a.bundle ∧ HasType b a'.bundle x ∧ (x, 0) ∈ c.range := by
  have := connectedSpace_addMonoidAlgebra k (Module.Dual ℤ Z)
  have := finiteType_addMonoidAlgebra k (Module.Dual ℤ Z)
  have hQGd := (isReductive_tensorProduct hGd (isReductive_addMonoidAlgebra k (Module.Dual ℤ Z))).1
  let π := FDComod.includeLeftBialgHom k Hd (AddMonoidAlgebra k (Module.Dual ℤ Z))
  obtain ⟨B, m, w, hw⟩ := exists_inducedBundle π a.bundle.toBunPoint.torsor a.bundle.connection
  let a' : Reduction π X :=
    ⟨⟨⟨a.bundle.toBunPoint.algebra, B⟩, m⟩, a.bundle.toBunPoint.torsor, a.bundle.connection, w, hw⟩
  obtain ⟨J₁, _, C₁, b₁, hC₁⟩ := exists_isCellDatumOf hQGd Qd.toBorelTorus
  obtain ⟨J₂, _, C₂, b₂, hC₂⟩ := exists_isCellDatumOf hGd' Pd'.toBorelTorus
  obtain ⟨w, hw⟩ := exists_hasType hC₂ hGd' ha
  have hw₁ : HasType b₁ a.bundle (c w) := hw.of_small hQGd hGd' hφd hC₁ hC₂
  refine ⟨a', (c w).1, rfl, hw₁.along (a := a') hGd hC hC₁
    (fun x => (hQd.torus_tmul x 1).trans (by rw [map_one, map_one, mul_one]))
    (Set.image_subset_iff.2 fun _ => hQd.mem_positiveRoots_left) fun _ => rfl,
      w, Prod.ext rfl ((Module.forall_dual_apply_eq_zero_iff ℤ _).1 fun x => ?_)⟩
  let i := BialgEquiv.ofBijective Td.torus ⟨hTd, Td.torus_surjective⟩
  have hx := ((AddMonoidAlgebra.isGroupLikeElem_single_one x).map i.symm).map
    (FDComod.includeRightBialgHom k Hd (AddMonoidAlgebra k (Module.Dual ℤ Z)))
  refine hw₁.apply_eq_zero hQGd hC₁ (g := ⟨_, hx⟩) (l := x ∘ₗ LinearMap.snd ℤ Λ Z) ?_
  refine (hQd.torus_tmul 1 _).trans ?_
  rw [map_one, map_one, one_mul]
  exact (congrArg _ (i.apply_symm_apply _)).trans (by simp; rfl)

variable [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k Z)]
  [ConnectedSpace (PrimeSpectrum (H ⊗[k] AddMonoidAlgebra k Z))] (hG : IsReductive k H)
  (hQ : IsProduct P T Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _)) (hφ : IsIsogeny Q P' φ c)
  {D₁ : LanglandsDatum X P Pd} {D : LanglandsDatum X Q Qd} [IsIso D.adj.unit] {q : D.BG ⟶ D₁.BG}
  (hq : IsInducedClassifyingMap (FDComod.includeLeftBialgHom k Hd _) D.η D₁.η q)
  {l : D₁.Crystals ⥤ D.Crystals} (e : hoPull (localSystemsMap X q) ⋙ D.e ≅ D₁.e ⋙ l)
  (hj : SchemeTorsor.IsCentralPoint (kernelInclusion Q c))
  (hZ : SchemeTorsor.IsCentralPoint (centreMap P))

include hG hQ hφ hq in
/-- **The kernel of an isogeny `G × S ⟶ M`** fixes the values at the local systems that come from
the dual of `M`, if the central points of `G` at which the type is trivial fix the sections. -/
theorem fixedValues_eq_top_of_torus
    (he : ∀ (z) (z₁ : CentrePoints P),
      z₁ ≫ centreMap P = z ≫ kernelInclusion Q c ≫ isogenyHom (FDComod.includeLeftBialgHom k H _) →
        (D.pointAction hj z).app _ ≫ e.hom.app D₁.unit =
          e.hom.app D₁.unit ≫ l.map ((D₁.centreAction hZ z₁).app D₁.vacuum))
    {g : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      D₁.LS.obj} (hg : IsLocalSystemDictionary D₁.η g)
    (hfix : ∀ {J : Type u} [Finite J]
      {C : CellDatum k Hd J (Module.Dual ℤ Λ) (Module.Dual ℤ Λ →+ ℤ)} {b : C.P.Base},
      IsCellDatumOf Pd.toBorelTorus C b →
      ∀ {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} {x : Λ}
        {z : CentrePoints P}, IsClosedPoint A → HasType b A x → centreCharacter P x z = 1 →
      ∀ {N : D₁.Sheaves}, IsPointSheaf D₁.LS (localSystemPoint g A).pt N → ∀ v : D₁.unit ⟶ N,
        (D₁.centreAction hZ z).app D₁.vacuum ≫ D₁.e.map v = D₁.e.map v)
    {f : Over.mk (nerveMap (localSystemAlgebras X (Hd ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z))) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ D.LS.obj} (hf : IsLocalSystemDictionary D.η f)
    {a : Reduction φd X} (ha : IsClosedPoint a.small) {N : D.Sheaves}
    (hN : IsPointSheaf D.LS (localSystemPoint f a.bundle).pt N) (i : ℤ) :
    D.fixedValues hj N i = ⊤ := by
  have := connectedSpace_addMonoidAlgebra k Z
  have := connectedSpace_addMonoidAlgebra k (Module.Dual ℤ Z)
  have := finiteType_addMonoidAlgebra k (Module.Dual ℤ Z)
  have := finiteType_addMonoidAlgebra k Z
  have hQG := (isReductive_tensorProduct hG (isReductive_addMonoidAlgebra k Z)).1
  have hQGd := (isReductive_tensorProduct hGd (isReductive_addMonoidAlgebra k (Module.Dual ℤ Z))).1
  refine fixedValues_eq_top_of_section hQG hQGd D hj (A := a.bundle) ha hN (fun z v => ?_) i
  obtain ⟨J, _, C, b, hC⟩ := exists_isCellDatumOf hGd Pd.toBorelTorus
  obtain ⟨a', x, ha', hx, hx'⟩ := exists_hasType_fst hGd hGd' hTd hQd hφd hC ha
  obtain ⟨N₁, hN₁⟩ := exists_isPointSheaf (f := g) hGd D₁ a'.bundle
  have hcl : IsClosedPoint a'.small := ha' ▸ ha
  obtain ⟨t, ht⟩ := exists_forall_bijective_of_reduction hGd D₁.isClassifyingStack hq hg hf hcl
    (ha' ▸ hN) hN₁
  have h : ∀ U, U = (hoPull (localSystemsMap X q)).obj D₁.unit → ∀ v : U ⟶ N,
      (D.pointAction hj z).app (D.e.obj U) ≫ D.e.map v = D.e.map v := by
    rintro _ rfl v
    obtain ⟨z₁, hz, hz'⟩ := exists_centrePoints_fst hQ hφ z
    obtain ⟨v, rfl⟩ := (ht _).2 v
    refine comp_map_eq_of_iso e (he z z₁ hz) (hfix hC hcl hx ?_ hN₁ v) t
    rw [hz', (QuotientAddGroup.eq_zero_iff _).2 hx']
    refine Units.ext ?_
    rw [val_pointCharacter, ← AddMonoidAlgebra.one_def, map_one]
    rfl
  exact h _ (hoPull_obj_unitObject _).symm v

end SatakeTheory.MainEquivalence

end
