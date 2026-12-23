import Canon.Lemmas.LanglandsTheory.ChartDetect.Algebra
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.JoinedMembers
import Canon.Lemmas.MainEquivalence.ConstantRank.VanishingJets
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointAdjoint
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.LocalSystemPoints
import Canon.MainEquivalence.IrreducibleCurve

/-!
# Members of a family of local systems

Let an exact functor `e` on the sheaves on the stack of local systems be finite on the direct images
from families.  If it is bijective on the maps from the structure sheaf to the direct images from
the members of a family over the ground field, then it is so for all members over fields.  If the
family is over a smooth curve and the classes of first-order deformations vanish, one of these
members suffices.

## Main results

* `SatakeTheory.MainEquivalence.pointImages_localSystemPoint_le`: direct images from members.
* `SatakeTheory.MainEquivalence.pointImages_le_of_closedPoints`: members over the ground field.
* `SatakeTheory.MainEquivalence.pointImages_le_of_curve`: bijectivity passes along curves.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicGeometry SSet
  DerivedGeometry DerivedGeometry.Prestack ClassicalLanglands LanglandsStatement
  SatakeTheory.CoarseFunctor LanglandsSpectral

open InfinityCat hiding IsInvertibleEdge
open Pretriangulated CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

/-- A map from an algebra of finite type to a field passes through a smooth algebra. -/
theorem exists_smooth_factor {k R K : Type u} [Field k] [PerfectField k] [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] [CommRing K] [Algebra k K] (hK : IsField K) (φ : R →ₐ[k] K) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (g : R →ₐ[k] S) (g' : S →ₐ[k] K),
      g'.comp g = φ ∧ Algebra.Smooth k S := by
  have := hK.isDomain
  have : Algebra.FiniteType k φ.range := .of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  obtain ⟨t, ht, hs⟩ := LanglandsTheory.exists_ne_zero_and_smooth_away (k := k) φ.range
  have hz (s : Submonoid.powers (t * 1)) : IsUnit (φ.range.val s) := by
    obtain ⟨_, j, rfl⟩ := s
    obtain ⟨y, hy⟩ := hK.mul_inv_cancel (show φ.range.val (t * 1) ≠ 0 from fun h =>
      ht ((mul_one t).symm.trans (Subtype.ext h)))
    rw [map_pow]
    exact (IsUnit.of_mul_eq_one _ hy).pow j
  exact ⟨Localization.Away (t * 1), inferInstance, inferInstance,
    (IsScalarTower.toAlgHom k φ.range _).comp φ.rangeRestrict, IsLocalization.liftAlgHom hz,
    AlgHom.ext fun x => IsLocalization.lift_eq _ _, hs 1⟩

/-- Every map of algebras comes from one of local systems. -/
theorem exists_hom_of_algebra {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
    {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {P : ∀ {S : CommAlgCat.{u} k}, (A.toBunPoint.algebra ⟶ S) → Prop} {S : CommAlgCat.{u} k}
    {g : A.toBunPoint.algebra ⟶ S} (hg : P g) :
    ∃ (C : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (m : A ⟶ C),
      P m.toBunHom.map := by
  obtain ⟨C, m, hm⟩ := A.exists_lift g
  obtain rfl : C.toBunPoint.algebra = S :=
    IsHomLift.codomain_eq (LocalSystemPoint.toAlgebra X _) g m
  have h : m.toBunHom.map = g := (IsHomLift.fac' (LocalSystemPoint.toAlgebra X _) g m).trans
    ((Category.id_comp _).trans (Category.comp_id _))
  exact ⟨C, m, h ▸ hg⟩

/-- Closed points of the algebra of a family give members over the ground field. -/
theorem exists_hom_of_isMaximal {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
    [SmoothOfRelativeDimension 1 X.hom] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    [Algebra.FiniteType k A.toBunPoint.algebra] (M : Ideal A.toBunPoint.algebra) [M.IsMaximal] :
    ∃ (B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (m : A ⟶ B),
      Function.Surjective m.toBunHom.map.hom ∧ (∀ x, m.toBunHom.map.hom x = 0 → x ∈ M) ∧
        Function.Bijective (algebraMap k B.toBunPoint.algebra) := by
  let := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing k (A.toBunPoint.algebra ⧸ M)
  exact exists_hom_of_algebra (P := fun {S} g => Function.Surjective g.hom ∧
    (∀ x, g.hom x = 0 → x ∈ M) ∧ Function.Bijective (algebraMap k S))
    (g := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k M)) ⟨Ideal.Quotient.mk_surjective,
      fun _ => Ideal.Quotient.eq_zero_iff_mem.1, IsAlgClosed.algebraMap_bijective_of_isIntegral⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj}
  (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η)
  {f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj}

include hH hη in
/-- Direct images from a member of a family are direct images from the family. -/
theorem pointImages_localSystemPoint_le
    {A B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (m : A ⟶ B) :
    pointImages (localSystems X BG) (localSystemPoint f B).pt ≤
      pointImages (localSystems X BG) (localSystemPoint f A).pt := by
  obtain ⟨s, hs⟩ := exists_isResolvedLift (D := nerveMap (localSystemAlgebras X H)) (Over.w f)
  have : Algebra.Smooth k H := hH.1
  have hY := isPerfectArtinStack_localSystems (X := X) hH hη
  obtain ⟨G, adj, _⟩ := exists_rightAdjoint_pointValue hY (hs.algebra_app ⟨A, trivial⟩)
  exact hs.pointImages_le (i := ⟨A, trivial⟩) (j := ⟨B, trivial⟩) (ObjectProperty.homMk m) adj

include hH hη in
/-- Direct images from the members over fields of a family of finite type are direct images from
smooth members. -/
theorem exists_smooth_pointImages_le
    {C A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    [Algebra.FiniteType k C.toBunPoint.algebra] (hA : IsField A.toBunPoint.algebra) (m : C ⟶ A) :
    ∃ B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      Algebra.Smooth k B.toBunPoint.algebra ∧ Nonempty (C ⟶ B) ∧
        pointImages (localSystems X BG) (localSystemPoint f A).pt ≤
          pointImages (localSystems X BG) (localSystemPoint f B).pt := by
  -- a smooth open part of the closure of the image of `A`
  obtain ⟨S, _, _, g, g', hg, hS⟩ := exists_smooth_factor hA m.toBunHom.map.hom
  obtain ⟨B, c, g', hg, hB⟩ := exists_hom_of_algebra (A := C) (S := .of k S)
    (P := fun {S} g => ∃ g' : S ⟶ A.toBunPoint.algebra, g ≫ g' = m.toBunHom.map ∧
      Algebra.Smooth k S)
    (g := CommAlgCat.ofHom g) ⟨CommAlgCat.ofHom g', CommAlgCat.hom_ext hg, hS⟩
  obtain ⟨b, -⟩ := (LocalSystemPoint.existsUnique_factor c m g' hg).exists
  exact ⟨B, hB, ⟨c⟩, pointImages_localSystemPoint_le hH hη b⟩

variable {D : Type*} [Category.{u + 1} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ D) [e.CommShift ℤ]
  [e.IsTriangulated]
  [(e.homBijectiveFrom (hoObj (structureSheaf (localSystems X BG)))).IsLocalizing.{u}]

include hH hη

/-- **Members over the ground field suffice.** -/
theorem pointImages_le_of_closedPoints
    {C : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    [Algebra.FiniteType k C.toBunPoint.algebra]
    (hfin : ∀ A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))), Nonempty (C ⟶ A) →
      Algebra.Smooth k A.toBunPoint.algebra →
        ∀ (Q : StableHomotopy (isStableCategory_qcoh _) ⥤ StableHomotopy (isStableCategory_qcoh _))
          (_ : StableHomotopy.map _ _ (underlyingPullback (localSystemMap f A)) ⊣ Q) (i : ℤ),
          IsFiniteFrom (Q ⋙ e) ((e.obj (hoObj (structureSheaf (localSystems X BG))))⟦i⟧)
            (hoObj (structureSheaf _)))
    (h : ∀ A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))), Nonempty (C ⟶ A) →
      Function.Bijective (algebraMap k A.toBunPoint.algebra) →
        pointImages (localSystems X BG) (localSystemPoint f A).pt ≤
          e.homBijectiveFrom (hoObj (structureSheaf (localSystems X BG))))
    {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hA : IsField A.toBunPoint.algebra) (m : C ⟶ A) :
    pointImages (localSystems X BG) (localSystemPoint f A).pt ≤
      e.homBijectiveFrom (hoObj (structureSheaf (localSystems X BG))) := by
  obtain ⟨s, hs⟩ := exists_isResolvedLift (D := nerveMap (localSystemAlgebras X H)) (Over.w f)
  have : Algebra.Smooth k H := hH.1
  have hY := isPerfectArtinStack_localSystems (X := X) hH hη
  obtain ⟨C', hC', ⟨c⟩, h'⟩ := exists_smooth_pointImages_le hH hη (f := f) hA m
  have : IsNoetherianRing ((localSystemAlgebras X H).obj ⟨C', trivial⟩) :=
    Algebra.FiniteType.isNoetherianRing k C'.toBunPoint.algebra
  obtain ⟨G, adj, _, _, _⟩ := exists_rightAdjoint_pointValue hY (hs.algebra_app ⟨C', trivial⟩)
  refine h'.trans (hs.pointImages_le_homBijectiveFrom e adj (fun i => hs.isFiniteFrom_value rfl
    (fun Q adjQ => hfin C' ⟨c⟩ hC' Q adjQ i) adj) fun M hM => ?_)
  let M' : Ideal C'.toBunPoint.algebra := M
  have : M'.IsMaximal := hM
  obtain ⟨B, b, hb, hbM, hB⟩ := exists_hom_of_isMaximal M'
  exact ⟨⟨B, trivial⟩, ObjectProperty.homMk b, hb, hbM, h B ⟨c ≫ b⟩ hB⟩

/-- **Bijectivity passes along curves** of local systems to the members over the ground field, from
one of them or from the whole family up to torsion. -/
theorem pointImages_le_of_curve {B C : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hB : Function.Bijective (algebraMap k B.toBunPoint.algebra)) (β : C ⟶ B)
    [IsDedekindDomain C.toBunPoint.algebra] [Algebra.FiniteType k C.toBunPoint.algebra]
    {t : C.toBunPoint.algebra} {δ : Derivation k C.toBunPoint.algebra C.toBunPoint.algebra}
    (hδ : δ t = 1)
    (hfin : ∀ (Q : StableHomotopy (isStableCategory_qcoh _) ⥤
        StableHomotopy (isStableCategory_qcoh (localSystems X BG)))
      (_ : StableHomotopy.map _ _ (underlyingPullback (localSystemMap f C)) ⊣ Q) (i : ℤ),
        IsFiniteFrom (Q ⋙ e) ((e.obj (hoObj (structureSheaf (localSystems X BG))))⟦i⟧)
          (hoObj (structureSheaf _)))
    (hjet : ∀ {s} (h : IsResolvedLift (nerveMap (localSystemAlgebras X H)) f.left s)
      {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k C.toBunPoint.algebra)) ⥤
        StableHomotopy (isStableCategory_qcoh (localSystems X BG))}, (h.value ⟨C, trivial⟩ ⊣ G) →
          HasZeroJets k (ordinaryModules C.toBunPoint.algebra) (G ⋙ e)
            (e.obj (hoObj (structureSheaf (localSystems X BG)))))
    (hunit : ∀ (Q : StableHomotopy (isStableCategory_qcoh _) ⥤
        StableHomotopy (isStableCategory_qcoh (localSystems X BG)))
      (_ : StableHomotopy.map _ _ (underlyingPullback (localSystemMap f B)) ⊣ Q),
      (∀ g : hoObj (structureSheaf (localSystems X BG)) ⟶ Q.obj (hoObj (structureSheaf _)),
        e.map g = 0) → ∀ g : e.obj (hoObj (structureSheaf (localSystems X BG))) ⟶
          e.obj (Q.obj (hoObj (structureSheaf _))), g = 0)
    (h : (∃ A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
        Function.Bijective (algebraMap k A.toBunPoint.algebra) ∧ Nonempty (C ⟶ A) ∧
          pointImages (localSystems X BG) (localSystemPoint f A).pt ≤
            e.homBijectiveFrom (hoObj (structureSheaf (localSystems X BG)))) ∨
      ∃ (Q : StableHomotopy (isStableCategory_qcoh _) ⥤
          StableHomotopy (isStableCategory_qcoh (localSystems X BG)))
        (_ : StableHomotopy.map _ _ (underlyingPullback (localSystemMap f C)) ⊣ Q),
        IsBijectiveUpToTorsion e (hoObj (structureSheaf (localSystems X BG))) Q
          (hoObj (structureSheaf _))) :
    pointImages (localSystems X BG) (localSystemPoint f B).pt ≤
      e.homBijectiveFrom (hoObj (structureSheaf (localSystems X BG))) := by
  obtain ⟨s, hs⟩ := exists_isResolvedLift (D := nerveMap (localSystemAlgebras X H)) (Over.w f)
  have : Algebra.Smooth k H := hH.1
  have hY := isPerfectArtinStack_localSystems (X := X) hH hη
  obtain ⟨G, adj, _, _, _⟩ := exists_rightAdjoint_pointValue hY (hs.algebra_app ⟨C, trivial⟩)
  obtain ⟨G', adj', _, _, _⟩ := exists_rightAdjoint_pointValue hY (hs.algebra_app ⟨B, trivial⟩)
  have : IsDedekindDomain ((localSystemAlgebras X H).obj ⟨C, trivial⟩) := ‹_›
  have : Algebra.FiniteType k ((localSystemAlgebras X H).obj ⟨C, trivial⟩) := ‹_›
  have hjet : HasZeroJets k (ordinaryModules ((localSystemAlgebras X H).obj ⟨C, trivial⟩)) (G ⋙ e)
    (e.obj (hoObj (structureSheaf (localSystems X BG)))) := hjet hs adj
  have hG := fun i => hs.isFiniteFrom_value (e := e) (j := ⟨C, trivial⟩) rfl
    (fun Q adjQ => hfin Q adjQ i) adj
  refine hs.pointImages_le_of_finrank e (c := ⟨C, trivial⟩) (b := ⟨B, trivial⟩) adj hδ hG hjet
    (h.elim (fun ⟨A, hA, ⟨α⟩, h⟩ => hs.finrank_of_pointImages_le e (a := ⟨A, trivial⟩) adj hδ hG
      hjet (ObjectProperty.homMk α) hA h) fun ⟨Q, adjQ, h⟩ =>
        hs.finrank_of_isBijectiveUpToTorsion e adj (hs.isBijectiveUpToTorsion_value rfl adjQ h adj))
    (ObjectProperty.homMk β) hB adj' ?_
  obtain ⟨V, -, hV, hV'⟩ := hs.exists_pointSlice_functor (j := ⟨B, trivial⟩)
    (y := (localSystemPoint f B).pt) rfl
  obtain ⟨a⟩ := hV' adj'
  rw [← hV]
  exact hunit _ a

end SatakeTheory.MainEquivalence
