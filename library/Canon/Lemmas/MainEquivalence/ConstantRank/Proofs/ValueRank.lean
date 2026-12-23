import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.LocalSystemMembers
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.LinearShifts
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.PointSheaf
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.ImageScalars

/-!
# The number of values along a curve

Let an exact functor `e` on the sheaves on a stack be finite on the direct images from a family of
points over a smooth curve, and let the classes of first-order deformations act by zero.  Then the
maps from the value of the structure sheaf to the values of the sheaves of the members over the
ground field have the same dimension.

## Main results

* `SatakeTheory.IsResolvedLift.exists_forall_equiv_fun`: members of a family over a smooth curve.
* `SatakeTheory.MainEquivalence.nonempty_value_equiv_of_curve`: local systems.
* `SatakeTheory.MainEquivalence.nonempty_iso_of_hom`: isomorphic local systems have the same sheaf.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat Pretriangulated

noncomputable section

/-- Maps from a shift of an object are maps to a shift, linearly. -/
theorem CategoryTheory.Linear.nonempty_shift_equiv {k C : Type*} [CommRing k] [Category* C]
    [Preadditive C] [Linear k C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Linear k] (X Z : C) (n : ℤ) :
    Nonempty ((X⟦-n⟧ ⟶ Z) ≃ₗ[k] (X ⟶ Z⟦n⟧)) := by
  let i : X ≅ (X⟦-n⟧)⟦n⟧ := (shiftNegShift X n).symm
  refine ⟨.ofBijective (Linear.leftComp k _ i.hom ∘ₗ (shiftFunctor C n).mapLinearMap k) ?_⟩
  exact ((isIso_iff_coyoneda_map_bijective _).1 (inferInstanceAs (IsIso i.hom)) _).comp
    ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C n)).map_bijective _ _)

namespace SatakeTheory

open DerivedGeometry DerivedGeometry.Prestack SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

/-- **The sheaves of the members of a family over a smooth curve** have values of the same
dimension. -/
theorem IsResolvedLift.exists_forall_equiv_fun {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {J : Type (u + 1)} [Category.{u} J] {D : J ⥤ CommAlgCat.{u} k} {Y : Prestack k}
    {x : (nerve J : SSet.{u + 1}) ⟶ Y.points} {s : (nerve J : SSet.{u + 1}) ⟶ (dgPoints Y : SSet)}
    (h : IsResolvedLift (nerveMap D) x s) {C : Type*} [Category.{u + 1} C] [Preadditive C]
    [Linear k C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor C n).Linear k] [Pretriangulated C]
    (e : StableHomotopy (isStableCategory_qcoh Y) ⥤ C) [e.CommShift ℤ] [e.IsTriangulated]
    [e.Linear k] {c : J}
    {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k (D.obj c))) ⥤
      StableHomotopy (isStableCategory_qcoh Y)} (adj : h.value c ⊣ G) [G.CommShift ℤ]
    [G.IsTriangulated] [IsDedekindDomain (D.obj c)] [Algebra.FiniteType k (D.obj c)]
    {t : D.obj c} {δ : Derivation k (D.obj c) (D.obj c)} (hδ : δ t = 1)
    (hG : ∀ i : ℤ, IsFiniteFrom (G ⋙ e) ((e.obj (hoObj (structureSheaf Y)))⟦i⟧) (freeModule _))
    (hjet : HasZeroJets k (ordinaryModules (D.obj c)) (G ⋙ e) (e.obj (hoObj (structureSheaf Y))))
    (i : ℤ) : ∃ n : ℕ, ∀ (a : J) (_ : c ⟶ a), Function.Bijective (algebraMap k (D.obj a)) →
      ∀ N, IsPointSheaf Y (x.app (op ⦋0⦌) (nerveEquiv.symm a)) N →
        Nonempty ((e.obj (hoObj (structureSheaf Y)) ⟶ (e.obj N)⟦i⟧) ≃ₗ[k] (Fin n → k)) := by
  refine ⟨Module.finrank (D.obj c) ((homFunctor (D.obj c) (ordinaryModules _ ⋙ G ⋙ e)
    ((e.obj (hoObj (structureSheaf Y)))⟦-i⟧)).obj (ModuleCat.of _ (D.obj c))),
      fun a α ha N hN => ?_⟩
  obtain ⟨hs, _⟩ := surjective_map α ha
  obtain ⟨q⟩ := nonempty_equiv_fun_finrank hδ (ordinaryModules (D.obj c)) hom_shift_one_eq_zero
    exists_triangle_ordinaryModules (G ⋙ e) hjet (fun i => (hG i).finite_ordinaryModules) (-i)
      (RingHom.ker (D.map α).hom)
  -- the sheaf is the direct image of the quotient ring
  obtain ⟨H, -, ⟨adj'⟩⟩ := h.exists_adjunction α adj
  obtain ⟨j₁⟩ := h.nonempty_iso_of_isPointSheaf hN adj'
  obtain ⟨j₂⟩ := h.nonempty_image_freeModule_iso α adj hs adj'
  -- the ring acts through the scalars
  let := Ideal.Quotient.field (RingHom.ker (D.map α).hom)
  have := finite_of_finite_type_of_isJacobsonRing k (D.obj c ⧸ RingHom.ker (D.map α).hom)
  let l : k ≃ₗ[k] D.obj c ⧸ RingHom.ker (D.map α).hom := .ofBijective (Algebra.linearMap _ _)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  obtain ⟨p⟩ := Linear.nonempty_shift_equiv (k := k) (e.obj (hoObj (structureSheaf Y))) (e.obj N) i
  refine ⟨p.symm.trans ((Linear.homCongr k (Iso.refl _) (e.mapIso (j₁ ≪≫ j₂))).trans
    (LinearEquiv.trans { q with map_smul' := fun r f => ?_ }
      (LinearEquiv.piCongrRight fun _ => l).symm))⟩
  have h₁ : r • f =
      f ≫ e.map (G.map ((ordinaryModules _).map (algebraMap k (D.obj c) r • 𝟙 _))) := by
    rw [h.map_ordinaryModules_smul_id adj, e.map_smul, Linear.comp_smul,
      CategoryTheory.Functor.map_id, Category.comp_id]
  exact (congrArg q h₁).trans ((q.map_smul (algebraMap k (D.obj c) r) f).trans
    (algebraMap_smul _ _ _))

namespace MainEquivalence

open AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (D : LanglandsDatum X P Pd)
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    D.LS.obj} {A B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
  (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra))
  (hB : Function.Bijective (algebraMap k B.toBunPoint.algebra)) {N M : D.Sheaves}
  (hN : IsPointSheaf D.LS (localSystemPoint f A).pt N)
  (hM : IsPointSheaf D.LS (localSystemPoint f B).pt M)

include hGd hA hB hN hM

/-- Isomorphic local systems over the ground field have the same sheaf. -/
theorem nonempty_iso_of_hom (m : A ⟶ B) : Nonempty (N ≅ M) := by
  obtain ⟨s, hs⟩ := exists_isResolvedLift (D := nerveMap (localSystemAlgebras X Hd)) (Over.w f)
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨G, adj, -⟩ := exists_rightAdjoint_pointValue
    (isPerfectArtinStack_localSystems (X := X) hGd D.isClassifyingStack)
      (hs.algebra_app ⟨A, trivial⟩)
  obtain ⟨H, -, ⟨adj'⟩⟩ := hs.exists_adjunction (i := ⟨A, trivial⟩) (j := ⟨B, trivial⟩)
    (ObjectProperty.homMk m) adj
  obtain ⟨a⟩ := hs.nonempty_iso_of_isPointSheaf (j := ⟨A, trivial⟩) hN adj
  obtain ⟨b⟩ := hs.nonempty_iso_of_isPointSheaf (j := ⟨B, trivial⟩) hM adj'
  have hm (r : k) : m.toBunHom.map.hom (algebraMap k _ r) = algebraMap k _ r :=
    m.toBunHom.map.hom.commutes r
  obtain ⟨c⟩ := hs.nonempty_image_freeModule_iso (i := ⟨A, trivial⟩) (j := ⟨B, trivial⟩)
    (ObjectProperty.homMk m) adj (fun y => (hB.2 y).elim fun r hr => ⟨_, (hm r).trans hr⟩) adj'
  have hm' : RingHom.ker m.toBunHom.map.hom = ⊥ := by
    refine (RingHom.injective_iff_ker_eq_bot _).1 fun x y h => ?_
    obtain ⟨r, rfl⟩ := hA.2 x
    obtain ⟨r', rfl⟩ := hA.2 y
    exact congrArg _ (hB.1 ((hm r).symm.trans (h.trans (hm r'))))
  obtain ⟨d⟩ := nonempty_freeModule_iso A.toBunPoint.algebra
  exact ⟨a ≪≫ G.mapIso (d ≪≫ (ordinaryModules _).mapIso
    (Submodule.quotEquivOfEqBot _ hm').symm.toModuleIso) ≪≫ c.symm ≪≫ b.symm⟩

variable [ConnectedSpace (PrimeSpectrum H)]

include hG

/-- **The members of a family over a smooth curve** have the same number of values. -/
theorem nonempty_value_equiv_of_curve
    {C : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} (α : C ⟶ A) (β : C ⟶ B)
    [IsDedekindDomain C.toBunPoint.algebra] [Algebra.FiniteType k C.toBunPoint.algebra]
    {t : C.toBunPoint.algebra} {δ : Derivation k C.toBunPoint.algebra C.toBunPoint.algebra}
    (hδ : δ t = 1)
    (hfin : ∀ (Q : StableHomotopy (isStableCategory_qcoh _) ⥤ D.Sheaves)
      (_ : StableHomotopy.map _ _ (underlyingPullback (localSystemMap f C)) ⊣ Q) (i : ℤ),
        IsFiniteFrom (Q ⋙ D.e) (D.vacuum⟦i⟧) (hoObj (structureSheaf _)))
    (hjet : ∀ {s} (h : IsResolvedLift (nerveMap (localSystemAlgebras X Hd)) f.left s)
      {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k C.toBunPoint.algebra)) ⥤
        D.Sheaves}, (h.value ⟨C, trivial⟩ ⊣ G) →
          HasZeroJets k (ordinaryModules C.toBunPoint.algebra) (G ⋙ D.e) D.vacuum)
    (i : ℤ) : Nonempty (D.Value N i ≃ₗ[k] D.Value M i) := by
  obtain ⟨s, hs⟩ := exists_isResolvedLift (D := nerveMap (localSystemAlgebras X Hd)) (Over.w f)
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨G, adj, _, _, _⟩ := exists_rightAdjoint_pointValue
    (isPerfectArtinStack_localSystems (X := X) hGd D.isClassifyingStack)
      (hs.algebra_app ⟨C, trivial⟩)
  have : IsDedekindDomain ((localSystemAlgebras X Hd).obj ⟨C, trivial⟩) := ‹_›
  have : Algebra.FiniteType k ((localSystemAlgebras X Hd).obj ⟨C, trivial⟩) := ‹_›
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D.L) (hD := isStableCategory_qcoh D.LS)
    D.preservesSmallColimits
  let := D.adj.leftAdjointCommShift ℤ
  have := D.adj.commShift_of_rightAdjoint ℤ
  have := D.adj.isTriangulated_leftAdjoint
  have := linear_leftAdjoint_of_hasLanglandsLaws hG hGd D.isClassifyingStack D.isDetLine
    D.isSatakeMap D.hasLanglandsLaws D.adj
  obtain ⟨n, hn⟩ := hs.exists_forall_equiv_fun D.e (c := ⟨C, trivial⟩) adj hδ
    (fun i => hs.isFiniteFrom_value (e := D.e) (j := ⟨C, trivial⟩) rfl
      (fun Q adjQ => hfin Q adjQ i) adj) (hjet hs adj) i
  exact ⟨(hn ⟨A, trivial⟩ (ObjectProperty.homMk α) hA N hN).some.trans
    (hn ⟨B, trivial⟩ (ObjectProperty.homMk β) hB M hM).some.symm⟩

end MainEquivalence

end SatakeTheory
