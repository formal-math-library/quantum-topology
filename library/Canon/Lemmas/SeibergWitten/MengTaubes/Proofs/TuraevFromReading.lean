/-
Turaev's theorems from the counts of the structures on a closed model and a surgery formula.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.StructureCounts
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.ChamberFromCounts
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.InvariantFromCounts

/-!
# Turaev's theorems from the counts on a closed model

Let `P` be a closed model of `M` and let `δ` identify the Euler structures of `M` with its first
homology.  A series whose coefficient at `δ S` is, for a datum of `P`, the count of the fields of
`S` is the series of the invariants, or of the invariants of the chamber of the periods.  So
filling equations for such series and a surgery formula for the torsion give the theorems of
Turaev.  No sign of the monopoles enters: the counts determine the invariants.

## Main definitions

* `SeibergWitten.MengTaubes.HasStructureCounts`: a series with the counts of the structures.

## Main results

* `SeibergWitten.MengTaubes.HasStructureCounts.isInvariant`: the invariants from the series.
* `SeibergWitten.MengTaubes.HasStructureCounts.isChamberInvariant`: those of a chamber.
* `SeibergWitten.MengTaubes.isInvariant_iff_eq_coeff_of_reading`: Turaev's theorem, `b₁ ≥ 2`.
* `SeibergWitten.MengTaubes.isChamberInvariant_iff_eq_tExpansion_of_reading`: the same, `b₁ = 1`.
-/

universe u

open scoped Manifold ContDiff
open AlgebraicTopology Set Module GroupRing Manifold SingularHomology

noncomputable section

namespace SeibergWitten.MengTaubes

open TorsionSide TorusManifold Cylinder

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {P : TorusManifold} [CompactSpace P.carrier] [ConnectedSpace P.carrier]
  {n : ℕ} {b : Basis (Fin n) ℤ P.H}
  {Φ : P.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M}

/-- The series `F` has at `δ S` the count, for the datum `d`, of the fields of the structure `S`
carried to the model by `Ψ`. -/
def HasStructureCounts {G : Type*} (d : P.Data b)
    (Ψ : SmoothEulerStructure (𝓡∂ 3) M ≃ SmoothEulerStructure (𝓡 3) P.carrier)
    (δ : SmoothEulerStructure (𝓡∂ 3) M ≃ G) (F : G → ℤ) : Prop :=
  ∀ (v : P.Field) (hv : IsEndField d.isFrame d.endField v),
    IsMonopoleCount d.isFrame v (d.form v) (F (δ (Ψ.symm (SmoothEulerStructure.mk v
      (isRelativeVectorField_of_contMDiff hv.contMDiff hv.ne_zero)))))

namespace HasStructureCounts

variable {d : P.Data b} {G : Type*} {δ : SmoothEulerStructure (𝓡∂ 3) M ≃ G} {F : G → ℤ}
  {Ψ : SmoothEulerStructure (𝓡∂ 3) M ≃ SmoothEulerStructure (𝓡 3) P.carrier}
  (hΨ : ∀ u (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u),
    Ψ (SmoothEulerStructure.mk u hu) = SmoothEulerStructure.mk _
      (SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := Φ) hu))
  (hP : P.numEnds = 0) (hΦ : P.orientation.Preserves o Φ) (hF : HasStructureCounts d Ψ δ F)

include hΨ hP hΦ hF

/-- Every structure has a suitable count on `M`, in the chamber of the periods, equal to its
coefficient. -/
theorem exists_count (S : SmoothEulerStructure (𝓡∂ 3) M) :
    ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
      (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : M) → TangentSpace (𝓡∂ 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u)
      (η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
      SmoothEulerStructure.mk u hu = S ∧ (∀ k, IsSuitable he u k η) ∧
      IsMonopoleCount he u η (F (δ S)) ∧
      (bettiNumber 1 M = 1 → ∀ t : integralH1 P.carrier,
        0 < b.constr ℤ d.periods (P.classMap t) → ∀ k,
          η ∈ IsChamberInvariant.positiveChamber o he u k
            (singularHomologyCongr ℤ Φ.toHomeomorph 1 t)) := by
  obtain ⟨v, hv, u, hu, hvu, rfl, hS⟩ := d.exists_field_of_structure hΨ hP S
  obtain ⟨e, he, η, N, h1, h2, h3, h4, h5⟩ := d.exists_count_of_pushforward hP hΦ hv hvu
  have h := hF v hv
  rw [hS, Ψ.symm_apply_apply] at h
  obtain ⟨N', hN'⟩ :=
    (Data.isSuitable_form d hP hv 0).exists_isMonopoleCount_iff finrank_euclideanSpace_fin
  exact ⟨e, he, u, hu, η, h1, rfl, h2, by rwa [(hN' _).1 h, ← (hN' _).1 h4], h5⟩

/-- **The invariants from the series of the structures.** -/
theorem isInvariant (hb : 2 ≤ bettiNumber 1 M) (S : SmoothEulerStructure (𝓡∂ 3) M) :
    IsInvariant o S (F (δ S)) := by
  obtain ⟨e, he, u, hu, η, ho, hS, hs, hn, -⟩ := exists_count hΨ hP hΦ hF S
  obtain ⟨g, hg⟩ := exists_metric_orthonormal he
  exact (isInvariant_iff_eq_of_count hb g hu hg ho hS hs hn _).2 rfl

/-- **The invariants of the chamber of the periods from the series of the structures.** -/
theorem isChamberInvariant (hb : bettiNumber 1 M = 1) {t : integralH1 P.carrier}
    (ht : 0 < b.constr ℤ d.periods (P.classMap t)) (S : SmoothEulerStructure (𝓡∂ 3) M) :
    IsChamberInvariant o S (singularHomologyCongr ℤ Φ.toHomeomorph 1 t) (F (δ S)) := by
  obtain ⟨e, he, u, hu, η, ho, hS, hs, hn, hp⟩ := exists_count hΨ hP hΦ hF S
  obtain ⟨g, hg⟩ := exists_metric_orthonormal he
  have hT : ¬ IsOfFinAddOrder (singularHomologyCongr ℤ Φ.toHomeomorph 1 t) := fun h => by
    have h1 : IsOfFinAddOrder t := (Function.Injective.isOfFinAddOrder_iff
      (f := (singularHomologyCongr ℤ Φ.toHomeomorph 1).toAddEquiv.toAddMonoidHom)
      (singularHomologyCongr ℤ Φ.toHomeomorph 1).injective).1 h
    exact ht.ne' (by rw [show P.classMap t = 0 from (QuotientAddGroup.eq_zero_iff t).2 h1,
      map_zero])
  exact (isChamberInvariant_iff_eq_of_count hb hT g hu hg ho hS (hp hb t ht) hs hn _).2 rfl

end HasStructureCounts

variable (hP : P.numEnds = 0) (hΦ : P.orientation.Preserves o Φ)
  {Ψ : SmoothEulerStructure (𝓡∂ 3) M ≃ SmoothEulerStructure (𝓡 3) P.carrier}
  (hΨ : ∀ u (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u),
    Ψ (SmoothEulerStructure.mk u hu) = SmoothEulerStructure.mk _
      (SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := Φ) hu))
  (δ : SmoothEulerStructure (𝓡∂ 3) M ≃
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))
  (w : HomologyOrientation M) (S₀ : SmoothEulerStructure (𝓡∂ 3) M)
  (hδ : ∀ S q q₀, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S w q →
    SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S₀ w q₀ →
      q = algebraMap _ _ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (δ S))) * q₀)
  {G' ι κ : Type*} [AddCommGroup G'] [Fintype ι] [Fintype κ] (incl : G' →+
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))
  (g : ι → (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) (h : κ → G') (a :
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) (ν ν' : ℤˣ) (z : AddMonoidAlgebra ℤ G')
  (hsurg : ∀ q₀, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S₀ w q₀ →
    q₀ * algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
        (∏ k : ι ⊕ κ, (AddMonoidAlgebra.single (-(Sum.elim g (incl ∘ h) k)) 1 - 1))) =
      algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
        ((ν' : ℤ) • AddMonoidAlgebra.mapDomain (fun c => -(a + incl c)) z)))
include hP hΦ hΨ hδ hsurg

/-- **Turaev's theorem for `b₁ ≥ 2` from the counts on a closed model.**  The series may be
given for one datum and any class positive or negative on the cores. -/
theorem isInvariant_iff_eq_coeff_of_reading [SecondCountableTopology M]
    (hb : 2 ≤ bettiNumber 1 M) (φ : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ)
    (hg : ∀ i, φ (g i) ≠ 0) (hh : ∀ j, φ (incl (h j)) ≠ 0) {J : G' → ℤ}
    (hJfin : IsFiniteBelow (φ.comp incl) J)
    (hJ : seriesAction (∏ j, (AddMonoidAlgebra.single (h j) 1 - 1)) J = ⇑z.coeff)
    {d : P.Data b} {F : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) → ℤ}
    (hF : HasStructureCounts d Ψ δ F) (hfin : IsFiniteBelow φ F)
    (hfill : seriesAction (∏ i, (AddMonoidAlgebra.single (g i) 1 - 1)) F =
      seriesAction (AddMonoidAlgebra.single a (ν : ℤ)) (mapSeries incl J)) :
    (∀ e : SmoothEulerStructure (𝓡∂ 3) M,
      ∃ x : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))),
        ∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔
          q = algebraMap _ _ x) ∧
    (∃ ε : ℤˣ, ∀ e : SmoothEulerStructure (𝓡∂ 3) M,
      ∃ x : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))),
        (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔
          q = algebraMap _ _ x) ∧
        ∀ n : ℤ, IsInvariant o e n ↔ n = ε * x.coeff 1) ∧
    {e : SmoothEulerStructure (𝓡∂ 3) M | ∃ n : ℤ, n ≠ 0 ∧ IsInvariant o e n}.Finite := by
  refine isInvariant_iff_eq_coeff_of_surgery hb w S₀ δ hδ (fun S => F (δ S))
    (fun S => hF.isInvariant hΨ hP hΦ hb S) incl φ g hg h hh a ν ν' z hJfin hJ ?_ ?_ hsurg
  · simpa using hfin
  · simpa using hfill

/-- **Turaev's theorem for `b₁ = 1` from the counts on a closed model.**  The two series are
those of data whose periods have either sign at `t`, with one sign `ν`.  The sign in the conclusion
is the same for all `t` and all structures. -/
theorem isChamberInvariant_iff_eq_tExpansion_of_reading [SecondCountableTopology M]
    (hb : bettiNumber 1 M = 1)
    (t : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))
    (ht : AddSubgroup.zmultiples (QuotientAddGroup.mk t :
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) = ⊤)
    (φ : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ) (hφ : φ t = 1)
    (hg : ∀ i, φ (g i) ≠ 0) (hh : ∀ j, φ (incl (h j)) ≠ 0)
    (hfill : ∀ σ : ℤˣ, ∃ (J : G' → ℤ) (d : P.Data b)
        (F : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) → ℤ),
      IsFiniteBelow (((σ : ℤ) • φ).comp incl) J ∧
      seriesAction (∏ j, (AddMonoidAlgebra.single (h j) 1 - 1)) J = ⇑z.coeff ∧
      (∀ t', singularHomologyCongr ℤ Φ.toHomeomorph 1 t' = t →
        0 < (σ : ℤ) * b.constr ℤ d.periods (P.classMap t')) ∧
      HasStructureCounts d Ψ δ F ∧ IsFiniteBelow ((σ : ℤ) • φ) F ∧
      seriesAction (∏ i, (AddMonoidAlgebra.single (g i) 1 - 1)) F =
        seriesAction (AddMonoidAlgebra.single a (ν : ℤ)) (mapSeries incl J))
    (e : SmoothEulerStructure (𝓡∂ 3) M) :
    ∃ (a b : GroupRing.expansionSubalgebra (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))) (n : ℤ),
      (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔ q = a) ∧
      (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e.conj w q ↔ q = b) ∧
      (∀ m : ℤ, IsChamberInvariant o e t m ↔ m = n) ∧
      GroupRing.tExpansion (Multiplicative.ofAdd t)⁻¹ a 1 = ((ν * ν' : ℤˣ) : ℤ) * n ∧
      GroupRing.tExpansion (Multiplicative.ofAdd t)⁻¹ a 1 =
        GroupRing.tExpansion (Multiplicative.ofAdd t) b 1 := by
  obtain ⟨t', ht'⟩ := (singularHomologyCongr ℤ Φ.toHomeomorph 1).surjective t
  obtain ⟨J, d, F, hJfin, hJ, hd, hF, hfin, hf⟩ := hfill 1
  obtain ⟨J', d', F', hJfin', hJ', hd', hF', hfin', hf'⟩ := hfill (-1)
  simp only [Units.val_one, Units.val_neg, one_zsmul, neg_one_zsmul, Int.cast_one, Int.cast_neg,
    one_mul, neg_one_mul] at hJfin hd hfin hJfin' hd' hfin'
  refine isChamberInvariant_iff_eq_tExpansion_of_surgery hb w t ht S₀ δ hδ (fun S => F (δ S))
    (fun S => ht' ▸ hF.isChamberInvariant hΨ hP hΦ hb (hd t' ht') S) (fun S => F' (δ S))
    (fun S => ?_) incl φ hφ g hg h hh a ν ν' z hJfin hJ hJfin' hJ' ?_ ?_ ?_ ?_ hsurg e
  · have h := hF'.isChamberInvariant hΨ hP hΦ hb (t := -t')
      (by have := hd' t' ht'; erw [map_neg P.classMap, map_neg (b.constr ℤ d'.periods)]; linarith) S
    rwa [map_neg, ht'] at h
  · simpa using hfin
  · simpa using hfin'
  · simpa using hf
  · simpa using hf'

end SeibergWitten.MengTaubes

end
