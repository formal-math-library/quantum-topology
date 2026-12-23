import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.Proofs.HeckeSlices
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.OuterLifts
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.SeenAtFields
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.Pushes
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.FiniteTypeValues

/-!
# Chains with a lift of their image are seen at fields

Chains of modifications over reduced algebras come from algebras of finite type, and so do those
with a given image.  So the chains of a group with a lift of their image along an isogeny come from
algebras of finite type, and a crystal on them that vanishes over extensions of all points over
fields is zero.

## Main results

* `MainEquivalence.exists_fiberProduct_hom`: points of fibre products from points of slices.
* `MainEquivalence.exists_descended_localSlice`: points of slices descend.
* `MainEquivalence.isSeenAtFields_outerLifts`: the statement.
-/

universe u

open CategoryTheory Opposite SSet DerivedGeometry LanglandsStatement LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke AlgebraicGeometry ClassicalLanglands HopfAlgebra FactorisationOperation
open DerivedGeometry.ClassicalPrestack (fiberProduct FiberProductPoint)
open SatakeTheory.LocalHecke (localFibre localTransport)
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

section FibreProducts

variable {k : Type u} [CommRing k] {A B D : ClassicalPrestack k}
  {T : A.toBasedCategory ⥤ᵇ B.toBasedCategory} {G : D.toBasedCategory ⥤ᵇ B.toBasedCategory}

/-- A map of images under a map of points comes from a map of points. -/
theorem exists_map_eq_of_comp {a b c : D.obj} (l : a ⟶ b) (m : a ⟶ c) {θ : G.obj b ⟶ G.obj c}
    (h : G.map l ≫ θ = G.map m) : ∃ m' : b ⟶ c, G.map m' = θ ∧ l ≫ m' = m := by
  have hG {x y : D.obj} (f : x ⟶ y) : D.p.map f =
      eqToHom (G.w_obj x).symm ≫ B.p.map (G.map f) ≫ eqToHom (G.w_obj y) :=
    Functor.congr_hom G.w.symm f
  obtain ⟨m', ⟨hm', hm⟩, -⟩ := D.existsUnique_factor l m
    (eqToHom (G.w_obj b).symm ≫ B.p.map θ ≫ eqToHom (G.w_obj c)) (by
      rw [hG l, hG m, ← h, B.p.map_comp]
      simp)
  refine ⟨m', (B.existsUnique_factor (G.map l) (G.map m) (B.p.map θ)
    ((B.p.map_comp _ _).symm.trans (congrArg B.p.map h))).unique ⟨?_, ?_⟩ ⟨rfl, h⟩, hm⟩
  · rw [hG m'] at hm'
    exact (cancel_mono _).1 ((cancel_epi _).1 hm')
  · rw [← G.map_comp, hm]

/-- **Points of a slice of `T` at the image of a point** give points of the fibre product. -/
theorem exists_fiberProduct_hom (b : (fiberProduct T G).obj) {e : A.obj} (n : e ⟶ b.fst) {d : D.obj}
    (m : d ⟶ b.snd) (u : G.obj d ⟶ T.obj e) (h : u ≫ T.map n ≫ b.iso.hom = G.map m) :
    ∃ (a : (fiberProduct T G).obj) (l : d ⟶ a.snd) (g : a ⟶ b), a.fst = e ∧ l ≫ g.snd = m := by
  obtain ⟨d', l, hl⟩ := D.exists_lift d (eqToHom (G.w_obj d).symm ≫ B.p.map u)
  rw [IsHomLift.lift_eqToHom_comp_iff] at hl
  have := (G.isHomLift_iff (B.p.map u) l).2 hl
  have := B.isStronglyCocartesian_of_isHomLift (B.p.map u) (G.map l)
  have := B.isStronglyCocartesian_of_isHomLift (B.p.map u) u
  let θ := Functor.IsCocartesian.map B.p (B.p.map u) u (G.map l)
  have := B.isStronglyCocartesian_of_isHomLift (𝟙 (B.p.obj (T.obj e))) θ
  have : IsIso θ := Functor.IsStronglyCocartesian.isIso_of_base_isIso B.p
    (𝟙 (B.p.obj (T.obj e))) θ
  obtain ⟨m', hm', hm⟩ := exists_map_eq_of_comp l m (G := G) (θ := inv θ ≫ T.map n ≫ b.iso.hom) (by
    rw [← Functor.IsCocartesian.fac B.p (B.p.map u) u (G.map l), Category.assoc,
      IsIso.hom_inv_id_assoc, h])
  have hi : B.p.IsHomLift (𝟙 (A.p.obj e)) θ := by
    rw [← T.w_obj e]
    infer_instance
  exact ⟨⟨e, d', asIso θ, hi⟩, l, ⟨n, m', by
    rw [hm']
    exact (IsIso.hom_inv_id_assoc θ _).symm⟩, rfl, hm⟩

end FibreProducts

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hφ : DetTransfer.{u, u + 1} φ)
  (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X)))
  {ρ : FactorisationOperation.{u + 1}}

/-- **Chains with a given image descend** to algebras of finite type. -/
theorem exists_descended_localSlice (hH₂ : IsReductive k H₂)
    {v : (localFibre hL₂ (outputPart ρ)).obj} (hv : Algebra.FiniteType k v.1.chain.algebra)
    (hv' : IsReduced v.1.chain.algebra)
    (x : (sliceTotal (localTransport hL₂ (toOutputPart ρ)) v).obj)
    (hx : IsReduced x.1.1.chain.algebra) :
    ∃ w : (sliceTotal (localTransport hL₂ (toOutputPart ρ)) v).obj, Nonempty (w ⟶ x) ∧
      Algebra.FiniteType k w.1.1.chain.algebra := by
  have hR := exists_isHomLift_of_leftFibrations hL₂
  have hR' {a b c : RootedChainPoint.{u, u + 1} k H₂ X} (φ : a ⟶ b) (g : a ⟶ c)
      (w : (RootedChainPoint.toBase k H₂ X).obj b ⟶ (RootedChainPoint.toBase k H₂ X).obj c) :=
    existsUnique_factor_of_leftFibrations hL₂ φ g w
  have hinv := invertible_runDet_chainPoint (X := X) hH₂
  have hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H₂)} (f : ChainPoint.Hom A B)
      {D : RootSet A.operation} {E : RootSet B.operation} (h : RootSet.IsComap f.operation D E),
      ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
        Submodule.span B.algebra (Set.range p) = ⊤ ∧
          ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x := fun {_ _} f {_ _} h =>
    exists_runPushMap hH₂ f h
  let R := sliceRoots hinv hpush hR hR' chainBase_exists_lift chainBase_existsUnique_factor
    (toOutputPart ρ) v
  obtain ⟨y, ⟨χ⟩, hy, -⟩ : ∃ y : (sliceTotal (operationTransport (chainBase k H₂ X)
      chainBase_exists_lift chainBase_existsUnique_factor (toOutputPart ρ)) (forgetObj v)).obj,
      Nonempty (y ⟶ (sliceForget hR hR' chainBase_exists_lift chainBase_existsUnique_factor
        (toOutputPart ρ) v).obj x) ∧ Algebra.FiniteType k y.1.1.algebra ∧
          IsReduced y.1.1.algebra := by
    by_cases hρ : (colour ρ).isHecke = true
    · exact exists_descended_slice_of_isHecke (hC := chainBase_exists_lift)
        (hC' := chainBase_existsUnique_factor) hρ (forgetObj v) hH₂ hv hv' _ hx
    · exact exists_descended_slice_of_not_isHecke chainBase_exists_lift
        chainBase_existsUnique_factor hρ (forgetObj v) hv hv' _
  have := finite_rootSet ρ
  obtain ⟨a, ψ, ha, h⟩ := SatakeTheory.Tori.exists_descended_roots (fun D => R.root D x) χ hy
  choose Q u hu using h
  obtain ⟨w, g, ν, -, hg, huniv⟩ := isFiniteAt_sliceRoots hinv hpush hR hR' chainBase_exists_lift
    chainBase_existsUnique_factor (toOutputPart ρ)
    (fun P _ _ _ h => RunMul.exists_bijective_runCompositeMap hH₂ P h)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH₂ f h₁ h₂ h₃ h h') v a Q
  obtain ⟨m, -, -⟩ := huniv x hx ψ u hu
  refine ⟨w, ⟨m⟩, RingHom.finiteType_algebraMap.1 ?_⟩
  have h := hg.finiteType.comp (RingHom.finiteType_algebraMap.2 ha)
  rwa [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap] at h

/-- **Chains with a lift of their image along an isogeny are seen at fields.** -/
theorem isSeenAtFields_outerLifts (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) :
    IsSeenAtFields (outerLifts hφ hL₁ hL₂ (toOutputPart ρ)) := by
  refine isSeenAtFields_of_exists_hom fun b hb => ?_
  have hb' : IsReduced b.snd.1.chain.algebra := by
    change IsReduced ((localFibre hL₁ (outputPart ρ)).p.obj b.snd)
    rw [b.base_eq]
    exact hb
  have : Algebra.Smooth k H₁ := HopfAlgebra.smooth_of_charZero
  obtain ⟨μ, hμ⟩ := hH₁.exists_isNormalizedIntegral
  obtain ⟨d, ⟨m⟩, hd, hd'⟩ := exists_rootedFibre_descend hμ (invertible_runDet_chainPoint hH₁)
    (fun {_ _} f {_ _} h => exists_runPushMap hH₁ f h)
    (fun P _ _ _ h => (RunMul.exists_bijective_runCompositeMap hH₁ P h).imp fun _ hm => hm.2)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH₁ f h₁ h₂ h₃ h h') b.snd hb'
  let x : (sliceTotal (localTransport hL₂ (toOutputPart ρ))
      ((localFibreMap hφ hL₁ hL₂ (outputPart ρ)).obj d)).obj :=
    ⟨b.fst, (localFibreMap hφ hL₁ hL₂ (outputPart ρ)).map m ≫ b.iso.inv⟩
  obtain ⟨w, ⟨n⟩, hw⟩ := exists_descended_localSlice hL₂ hH₂ hd hd' x hb
  obtain ⟨a, -, g, ha, -⟩ := exists_fiberProduct_hom b n.1 m w.2
    ((Category.assoc _ _ _).symm.trans ((Iso.eq_comp_inv b.iso).1 n.2))
  refine ⟨a, ⟨g⟩, ?_⟩
  change Algebra.FiniteType k ((localFibre hL₂ ρ).p.obj a.fst)
  rw [ha]
  exact hw

end MainEquivalence

end
