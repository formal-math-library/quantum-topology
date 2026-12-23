import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.CommonMember
import Canon.Lemmas.ClassicalLanglands.Picard.Degree.PointGenerated
import Canon.Lemmas.SatakeTheory.Tori.Modification.Proofs.CoordinateClasses

/-!
# Bundles of a split torus with equal degrees are linked

Moving a point of a smooth projective curve changes a line bundle in a family over the curve. The
classes of points generate the line bundles, so two bundles of a split torus whose lines along the
coordinates have the same degrees are joined by families over irreducible bases.

## Main results

* `SatakeTheory.Tori.isLinked_of_hasLineDegree`: bundles with equal degrees are linked.
* `SatakeTheory.Tori.exists_isLinked_hopfTorsor`: every bundle is linked to one that is induced from a
  given line bundle of degree one.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Autoduality ClassicalLanglands
open LanglandsStatement
open ClassicalLanglands.Picard (specOver lineClassHom_eq_zpow)

namespace SatakeTheory.Tori

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [IsAlgClosed k] {X S : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] {r : ℕ}

/-- The spectrum of the ground field is the final object. -/
theorem nonempty_isTerminal_specOver (k : Type u) [Field k] :
    Nonempty (Limits.IsTerminal (specOver k k)) := by
  have h : specOver k k = Over.mk (𝟙 (Spec (CommRingCat.of k))) := congrArg Over.mk (Spec.map_id _)
  rw [h]
  exact ⟨Over.mkIdTerminal⟩

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- **Bundles of a torus are linked if a family over an irreducible base has the classes of their
lines at two points.** -/
theorem isLinked_of_coordinateClass (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
    [PreirreducibleSpace S.left] {T : SchemeTorsor (hopfGroup k H) (X ⊗ S)}
    {P Q : SchemeTorsor (hopfGroup k H) (X ⊗ specOver k k)} (x y : specOver k k ⟶ S)
    (hP : ∀ i, coordinateClass e P i = Scheme.LineClass.along (X ◁ x) (coordinateClass e T i))
    (hQ : ∀ i, coordinateClass e Q i = Scheme.LineClass.along (X ◁ y) (coordinateClass e T i)) :
    IsLinked Bun.toBase (⟨specOver k k, P⟩ : Bun X (hopfGroup k H)) ⟨specOver k k, Q⟩ ∧
      IsLinked Bun.toBase (⟨specOver k k, Q⟩ : Bun X (hopfGroup k H)) ⟨specOver k k, P⟩ := by
  obtain ⟨m⟩ := nonempty_mapOver_of_coordinateClass e hP
  obtain ⟨n⟩ := nonempty_mapOver_of_coordinateClass e hQ
  have h : Nonempty (specOver k k).left := inferInstanceAs (Nonempty (PrimeSpectrum k))
  exact ⟨.single ⟨h, ⟨S, T⟩, ‹_›, ⟨⟨x, m⟩⟩, ⟨⟨y, n⟩⟩⟩, .single ⟨h, ⟨S, T⟩, ‹_›, ⟨⟨y, n⟩⟩, ⟨⟨x, m⟩⟩⟩⟩

/-- The changes of the lines along the coordinates that link bundles of a torus. -/
def linkedClasses (X : Over (Spec (CommRingCat.of k)))
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) :
    Subgroup (Fin r → (X ⊗ specOver k k).left.LineClass) where
  carrier := {c | ∀ P Q : SchemeTorsor (hopfGroup k H) (X ⊗ specOver k k),
    coordinateClass e Q = coordinateClass e P * c →
      IsLinked Bun.toBase (⟨specOver k k, P⟩ : Bun X (hopfGroup k H)) ⟨specOver k k, Q⟩ ∧
        IsLinked Bun.toBase (⟨specOver k k, Q⟩ : Bun X (hopfGroup k H)) ⟨specOver k k, P⟩}
  mul_mem' {a b} ha hb P Q h := by
    obtain ⟨R, hR⟩ := exists_coordinateClass_eq e (coordinateClass e P * a)
    obtain ⟨h₁, h₂⟩ := ha P R hR
    obtain ⟨h₃, h₄⟩ := hb R Q (by rw [h, hR, mul_assoc])
    exact ⟨h₁.trans h₃, h₄.trans h₂⟩
  one_mem' P Q h := by
    have : PreirreducibleSpace (specOver k k).left :=
      inferInstanceAs (PreirreducibleSpace (PrimeSpectrum k))
    have hid (c : (X ⊗ specOver k k).left.LineClass) :
        Scheme.LineClass.along (X ◁ 𝟙 (specOver k k)) c = c := by
      rw [MonoidalCategory.whiskerLeft_id]
      exact Scheme.LineClass.pullback_id c
    exact isLinked_of_coordinateClass e (T := P) (𝟙 _) (𝟙 _) (fun i => (hid _).symm) fun i => by
      rw [hid, h, mul_one]
  inv_mem' {a} ha P Q h := (ha Q P (by rw [h, inv_mul_cancel_right])).symm

/-- **Moving a point of the curve links bundles.** -/
theorem mulSingle_mem_linkedClasses (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
    (x y : specOver k k ⟶ X) (j : Fin r) :
    Pi.mulSingle j ((graphIdealClass x)⁻¹ * graphIdealClass y) ∈ linkedClasses X e := by
  intro P Q h
  obtain ⟨hk⟩ := nonempty_isTerminal_specOver k
  let s : X ⟶ specOver k k := hk.from X
  obtain ⟨T, hT⟩ := exists_coordinateClass_eq e fun i => Scheme.LineClass.along (X ◁ s)
    (coordinateClass e P i * (Pi.mulSingle j (graphIdealClass y) : Fin r → _) i) *
      (Pi.mulSingle j (graphIdealClass (𝟙 X))⁻¹ : Fin r → _) i
  have key (z : specOver k k ⟶ X) (i : Fin r) :
      Scheme.LineClass.along (X ◁ z) (coordinateClass e T i) = coordinateClass e P i *
        (Pi.mulSingle j ((graphIdealClass z)⁻¹ * graphIdealClass y) : Fin r → _) i := by
    have hz (c : (X ⊗ specOver k k).left.LineClass) :
        Scheme.LineClass.along (X ◁ z) (Scheme.LineClass.along (X ◁ s) c) = c := by
      rw [Scheme.LineClass.along_along, ← MonoidalCategory.whiskerLeft_comp,
        hk.hom_ext (z ≫ s) (𝟙 _), MonoidalCategory.whiskerLeft_id]
      exact Scheme.LineClass.pullback_id c
    rw [hT, Scheme.LineClass.along_mul, hz, mul_assoc]
    congr 1
    by_cases h : i = j
    · subst h
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, mul_comm]
      congr 1
      rw [Scheme.LineClass.along, map_inv]
      refine congrArg Inv.inv ((along_graphIdealClass z (𝟙 X)).trans ?_)
      rw [Category.comp_id]
    · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h,
        Scheme.LineClass.along_one, mul_one]
  have : IsIntegral X.left := CurveBridge.isIntegral X.hom
  exact isLinked_of_coordinateClass e (T := T) y x (fun i => by
    rw [key, inv_mul_cancel, Pi.mulSingle_one, Pi.one_apply, mul_one]) fun i => by rw [key, h]; rfl

/-- **Bundles of a torus on a curve are linked if their lines along the coordinates have the same
degrees.** -/
theorem isLinked_of_hasLineDegree (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
    {P Q : SchemeTorsor (hopfGroup k H) (X ⊗ specOver k k)}
    (h : ∀ i, ∃ d, Scheme.Modules.HasLineDegree (snd X (specOver k k)).left
        (characterTorsor (coordinate e i) P).characterLine d ∧
      Scheme.Modules.HasLineDegree (snd X (specOver k k)).left
        (characterTorsor (coordinate e i) Q).characterLine d) :
    IsLinked Bun.toBase (⟨specOver k k, P⟩ : Bun X (hopfGroup k H)) ⟨specOver k k, Q⟩ := by
  obtain ⟨y⟩ : Nonempty (specOver k k ⟶ X) := by
    obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
    obtain ⟨g₀⟩ : Nonempty (C.toTwoChartCurve.A →ₐ[k] k) :=
      have := C.toTwoChartCurve.infinite_point
      inferInstance
    exact ⟨(C.exists_rationalPoint_ofPoint_eq (Sum.inl (g₀.comp C.toTwoChartCurve.i₁))).choose⟩
  let φ (j : Fin r) : (X ⊗ specOver k k).left.LineClass →* _ ⧸ linkedClasses X e :=
    (QuotientGroup.mk' (linkedClasses X e)).comp (MonoidHom.mulSingle (fun _ => _) j)
  have hφ (j : Fin r) (x : specOver k k ⟶ X) :
      φ j (graphIdealClass x)⁻¹ = φ j (graphIdealClass y)⁻¹ := by
    refine QuotientGroup.eq.2 ?_
    rw [← map_inv, ← map_mul, inv_inv, mul_comm]
    exact mulSingle_mem_linkedClasses e y x j
  have key (c : Fin r → (X ⊗ specOver k k).left.LineClass) :
      (c : _ ⧸ linkedClasses X e) = ∏ i, φ i (c i) := by
    refine (congrArg (QuotientGroup.mk' (linkedClasses X e))
      (Finset.univ_prod_mulSingle c).symm).trans (map_prod _ _ _)
  have hc : (coordinateClass e P)⁻¹ * coordinateClass e Q ∈ linkedClasses X e := by
    refine QuotientGroup.eq.1 ?_
    rw [key, key]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨d, hP, hQ⟩ := h i
    exact (lineClassHom_eq_zpow (φ i) _ (hφ i) _ hP).trans
      (lineClassHom_eq_zpow (φ i) _ (hφ i) _ hQ).symm
  exact (hc P Q (mul_inv_cancel_left _ _).symm).1

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The degree on the fibres of a bundle over the ground field is its degree. -/
theorem hasLineDegree_of_hasFibreDegree {M : (X ⊗ specOver k k).left.Modules} {d : ℤ}
    (h : HasFibreDegree M d) :
    Scheme.Modules.HasLineDegree (snd X (specOver k k)).left M d := by
  have e : (X ◁ 𝟙 (specOver k k)).left = 𝟙 _ := by
    rw [MonoidalCategory.whiskerLeft_id]
    rfl
  exact (h k _ (𝟙 (specOver k k))).of_iso ((Scheme.Modules.pullbackCongr e).app M ≪≫
    (Scheme.Modules.pullbackId _).app M)

/-- **Every bundle of a torus on a curve is linked to one that is induced from a given line bundle
of degree one.** -/
theorem exists_isLinked_hopfTorsor {Λ : Type u} [AddCommGroup Λ] [AddMonoid.FG Λ] [Module.Free ℤ Λ]
    (P : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k Λ)) (X ⊗ specOver k k))
    (L : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k ℤ)) (X ⊗ specOver k k))
    (hL : HasFibreDegree (SchemeTorsor.characterLine L) 1) :
    ∃ y : Λ →+ ℤ, IsLinked Bun.toBase (⟨specOver k k, P⟩ : Bun X _)
      ⟨specOver k k, hopfTorsor (AddMonoidAlgebra.mapDomainBialgHom k y) L⟩ := by
  have : Module.Finite ℤ Λ := Module.Finite.iff_addGroup_fg.2 (AddGroup.fg_iff_addMonoid_fg.2 ‹_›)
  let b := Module.finBasis ℤ Λ
  let e := AddMonoidAlgebra.domCongrBialgEquiv k k b.equivFun.toAddEquiv
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  have hd (i : Fin (Module.finrank ℤ Λ)) : ∃ d, Scheme.Modules.HasLineDegree
      (snd X (specOver k k)).left (characterTorsor (coordinate e i) P).characterLine d :=
    ⟨_, (C.hasLineDegree_iff ⟨_, (characterTorsor (coordinate e i) P).isInvertible_characterLine⟩
      _).2 (add_sub_cancel _ _).symm⟩
  choose d hd using hd
  refine ⟨(b.constr ℤ d).toAddMonoidHom, isLinked_of_hasLineDegree e fun i => ⟨d i, hd i, ?_⟩⟩
  have h : IsDegreeClass (Scheme.LineClass.mk _ (SchemeTorsor.isInvertible_characterLine L)) 1 :=
    ⟨_, _, rfl, hL⟩
  have h' := (h.zpow (d i)).hasFibreDegree
    (coordinateClass_hopfTorsor e _ (comp_coordinate_basis b d i) L)
  rw [mul_one] at h'
  exact hasLineDegree_of_hasFibreDegree h'

end SatakeTheory.Tori

end
