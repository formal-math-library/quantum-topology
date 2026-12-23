/-
The fields of one class on a three-manifold over three-space represent finitely many Euler
structures, and one if first homology has no torsion.
-/
import Canon.Lemmas.SeibergWitten.HalfChernIndependence
import Canon.Lemmas.SeibergWitten.HalfClassFibre.Criterion
import Canon.Lemmas.SeibergWitten.HalfClassFibre.Proofs.LiftingSplitting
import Canon.Lemmas.SeibergWitten.HalfClassFibre.TorsionFreeQuotient
import Canon.Lemmas.SeibergWitten.HalfClassFibre.TransitionRelation

/-!
# Finitely many structures of one class: the model

On a closed connected oriented three-manifold over three-space let every class in first
homology be the class of a field.  On a splitting on which spinors lift, send a field to the
class of the factor of its lifts, modulo the classes which extend over either side, a group of
rank at most the first Betti number.  The degrees are linear in that class and take all the
values of first homology, so fields of one class have equal factor classes up to a finite
group, and fields of equal factor classes have one Euler structure.  If first homology has no
torsion, neither has the group of factor classes, so one class has one structure.

## Main results

* `SeibergWitten.degree_eq_of_isTuraevClass`: the degrees of a field in another frame.
* `SeibergWitten.exists_injective_to_torsion`: the structures of one class in the transition
  classes.
* `SeibergWitten.finite_setOf_isTuraevClass`: finitely many structures of one class.
* `SeibergWitten.subsingleton_setOf_isTuraevClass`: one structure without torsion.
-/

open scoped Manifold ContDiff Topology
open Set Bruschlinsky Manifold Module AlgebraicTopology

noncomputable section

namespace SeibergWitten

universe u

/-- The degrees of a field with a class, in any positive frame, are the values of the class. -/
theorem degree_eq_of_isTuraevClass {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type u} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] {o : Manifold.Orientation I M}
    {e₀ e : Fin 3 → (x : M) → TangentSpace I x}
    (he₀ : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e₀ univ)
    (ho₀ : ∀ x, ((he₀.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : M) → TangentSpace I x}
    {g : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    (h : IsTuraevClass o he u g) {θ : M → ℂ}
    {α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ}
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hα : IsWindingHom θ α) :
    IsTuraevClass.degree o he₀ θ u = α g := by
  obtain ⟨-, -, ho, hu, hu0, hdeg⟩ := h
  borelize M
  rw [← hdeg θ α hθ hα]
  exact integral_wedgeOne_halfChernForm_eq_of_frames o he₀ ho₀ he ho hθ hα.2.1 hu hu0

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- **One class in the transition classes.**  On some Heegaard splitting the structures of one
class inject into the torsion of the transition classes. -/
theorem exists_injective_to_torsion (o : Manifold.Orientation (𝓡 3) N)
    (hsurj : ∀ g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N),
      ∃ (e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x)
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
        (v : (x : N) → TangentSpace (𝓡 3) x), IsTuraevClass o he v g)
    (c : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))) :
    ∃ H₁ H₂ : Set N, (∃ g, Manifold3.IsHeegaardSplitting g H₁ H₂) ∧
      Module.Finite ℤ (H1 ↥(H₁ ∩ H₂) ⧸
        (LinearMap.range
          (pullback (ContinuousMap.inclusion (inter_subset_left (t := H₂) (s := H₁))))
        ⊔ LinearMap.range
          (pullback (ContinuousMap.inclusion (inter_subset_right (t := H₂) (s := H₁)))))) ∧
      ∃ F : ↥{S | ∃ (e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x)
          (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
          (v : (x : N) → TangentSpace (𝓡 3) x)
          (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
          (g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)),
          SmoothEulerStructure.mk v hv = S ∧ IsTuraevClass o he v g ∧
            QuotientAddGroup.mk g = c} →
        ↥(Submodule.torsion ℤ (H1 ↥(H₁ ∩ H₂) ⧸
        (LinearMap.range
          (pullback (ContinuousMap.inclusion (inter_subset_left (t := H₂) (s := H₁))))
        ⊔ LinearMap.range
          (pullback (ContinuousMap.inclusion (inter_subset_right (t := H₂) (s := H₁))))))),
        Function.Injective F := by
  classical
  obtain ⟨e₀, he₀, v₀, hv₀⟩ := hsurj 0
  have ho₀ := hv₀.2.2.1
  refine (exists_liftingSplitting o).elim fun H₁ h => h.elim fun H₂ hsplit => ?_
  obtain ⟨hsp, h₁, h₂, hH, hlift, hfin, hrank⟩ := hsplit
  have := Manifold.finite_homology_one_of_compact (𝓡 3) (M := N)
  -- the fields, with lifts
  let X := {v : (x : N) → TangentSpace (𝓡 3) x //
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) N)) ∧ ∀ x, v x ≠ 0}
  have hrel₀ : ∀ v : X, SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v.1 := fun v =>
    ⟨v.2.1.continuous, v.2.2, fun x hx => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim⟩
  have hT := fun v : X => exists_transition h₁ h₂ hlift (contMDiff_direction he₀ v.1 v.2.1 v.2.2)
    fun x => dotProduct_direction_self he₀ v.1 (v.2.2 x)
  choose U₁ U₂ s₁ s₂ cc hU₁ hU₂ hHU₁ hHU₂ hs₁ hs₂ hl₁ hl₂ hcc using hT
  let K := LinearMap.range
      (pullback (ContinuousMap.inclusion (inter_subset_left (t := H₂) (s := H₁)))) ⊔
    LinearMap.range (pullback (ContinuousMap.inclusion (inter_subset_right (t := H₂) (s := H₁))))
  let f : X → H1 ↥(H₁ ∩ H₂) ⧸ K := fun v => K.mkQ (cls (cc v))
  -- the degrees
  let P := {p : (N → ℂ) × ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →+ ℤ) //
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ p.1 ∧ IsWindingHom p.1 p.2}
  let d : X → P → ℝ := fun v p => IsTuraevClass.degree o he₀ p.1.1 v.1
  let ev : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →ₗ[ℤ]
      P → ℝ :=
    { toFun := fun g p => (p.1.2 g : ℝ)
      map_add' := fun g g' => funext fun p => by simp
      map_smul' := fun n g => funext fun p => by
        have h := map_intCast_smul p.1.2 ℤ ℤ n g
        simp only [Int.cast_id] at h
        simp [h] }
  have hd : ∀ (v : X) {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {g : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))},
      IsTuraevClass o he v.1 g → d v = ev g := fun v _ _ g h =>
    funext fun p => degree_eq_of_isTuraevClass he₀ ho₀ h p.2.1 p.2.2
  have hev : ∀ z, ev z = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • z = 0 := by
    intro z hz
    by_cases ht : IsOfFinAddOrder z
    · obtain ⟨n, hn, hnz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 ht
      refine ⟨n, Int.natCast_ne_zero.2 hn.ne', ?_⟩
      rw [natCast_zsmul, hnz]
    · obtain ⟨F, α, hF, hα, hne⟩ := exists_isWindingHom_apply_ne_zero (I := 𝓡 3) ht
      exact absurd (Int.cast_eq_zero.1 (congrFun hz ⟨(F, α), hF, hα⟩)) hne
  have hrel : ∀ (J : Finset X) (k : X → ℤ), ∑ v ∈ J, k v • f v = 0 →
      ∑ v ∈ J, k v • d v = 0 := by
    intro J k hk
    funext p
    have hmem : ∑ v ∈ J, k v • cls (cc v) ∈ K := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simpa [f, map_zsmul] using hk
    rw [Finset.sum_apply, Pi.zero_apply]
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
      (sum_zsmul_degree_eq_zero_of_mem o he₀ ho₀ p.2.1 p.2.2.2.1 J k (u := fun v : X => v.1)
        (fun v => v.2.1) (fun v => v.2.2) h₁ h₂ hH
        (fun v => ⟨hU₁ v, hU₂ v, hHU₁ v, hHU₂ v⟩) (fun v => ⟨hs₁ v, hs₂ v⟩)
        (fun v => ⟨hl₁ v, hl₂ v⟩) hcc hmem)
    rw [Pi.smul_apply, zsmul_eq_mul]
  have hsurj' : ∀ z, ∃ v, d v = ev z := fun z => by
    obtain ⟨e, he, v, hv⟩ := hsurj z
    exact ⟨⟨v, hv.2.2.2.1, hv.2.2.2.2.1⟩, hd ⟨v, hv.2.2.2.1, hv.2.2.2.2.1⟩ hv⟩
  have htors := fun {v w : X} (h : d v = d w) =>
    sub_mem_torsion_of_eq hrank f d hrel ev
      (fun z hz => (hev z hz).imp fun n hn => ⟨hn.1, (int_smul_eq_zsmul _ n z).trans hn.2⟩) hsurj' h
  -- the structures
  let mkX : X → SmoothEulerStructure (𝓡 3) N := fun v => SmoothEulerStructure.mk v.1 (hrel₀ v)
  have hcrit : ∀ v w, f v = f w → mkX v = mkX w := fun v w h =>
    mk_eq_mk_of_cls_sub_mem he₀ _ _ h₁ h₂ hH
      (fun x hx => (hs₁ v x (hHU₁ v hx)).1.continuousAt.continuousWithinAt)
      (fun x hx => (hs₂ v x (hHU₂ v hx)).1.continuousAt.continuousWithinAt)
      (fun x hx => (hs₁ w x (hHU₁ w hx)).1.continuousAt.continuousWithinAt)
      (fun x hx => (hs₂ w x (hHU₂ w hx)).1.continuousAt.continuousWithinAt)
      (fun x hx => hl₁ v x (hHU₁ v hx)) (fun x hx => hl₂ v x (hHU₂ v hx))
      (fun x hx => hl₁ w x (hHU₁ w hx)) (fun x hx => hl₂ w x (hHU₂ w hx)) (hcc v) (hcc w)
      ((Submodule.Quotient.eq K).1 h)
  let T : Set X := {v | ∃ (e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (g : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))),
    IsTuraevClass o he v.1 g ∧ QuotientAddGroup.mk g = c}
  rcases T.eq_empty_or_nonempty with hT | ⟨w, e', he', g', hw, hwc⟩
  · refine ⟨H₁, H₂, hsp, hfin, fun _ => 0, fun ⟨S, hS⟩ _ _ => ?_⟩
    obtain ⟨e, he, v, -, g, -, hg, hgc⟩ := hS
    exact absurd (show (⟨v, hg.2.2.2.1, hg.2.2.2.2.1⟩ : X) ∈ T from ⟨e, he, g, hg, hgc⟩)
      (hT ▸ notMem_empty _)
  have hT' : ∀ v ∈ T, d v = d w := by
    rintro v ⟨e, he, g, hv, hgc⟩
    rw [hd v hv, hd w hw]
    funext p
    have h : IsOfFinAddOrder (-g + g') := QuotientAddGroup.eq.1 (hgc.trans hwc.symm)
    have h0 := IsOfFinAddOrder.eq_zero' (p.1.2.isOfFinAddOrder h)
    rw [map_add, map_neg, neg_add_eq_zero] at h0
    exact congrArg (Int.cast (R := ℝ)) h0
  have hrep : ∀ S : ↥{S | ∃ (e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x)
          (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
          (v : (x : N) → TangentSpace (𝓡 3) x)
          (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
          (g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)),
          SmoothEulerStructure.mk v hv = S ∧ IsTuraevClass o he v g ∧
            QuotientAddGroup.mk g = c}, ∃ v ∈ T, mkX v = S := by
    rintro ⟨S, e, he, v, hv, g, rfl, hg, hgc⟩
    exact ⟨⟨v, hg.2.2.2.1, hg.2.2.2.2.1⟩, ⟨e, he, g, hg, hgc⟩, rfl⟩
  choose rep hrepT hrepS using hrep
  refine ⟨H₁, H₂, hsp, hfin, fun S => ⟨f (rep S) - f w, htors (hT' _ (hrepT S))⟩,
    fun S S' h => Subtype.ext ?_⟩
  rw [← hrepS S, ← hrepS S']
  exact hcrit _ _ (sub_left_injective (congrArg Subtype.val h))

/-- **Finitely many structures of one class.** -/
theorem finite_setOf_isTuraevClass (o : Manifold.Orientation (𝓡 3) N)
    (hsurj : ∀ g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N),
      ∃ (e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x)
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
        (v : (x : N) → TangentSpace (𝓡 3) x), IsTuraevClass o he v g)
    (c : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))) :
    {S | ∃ (e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (v : (x : N) → TangentSpace (𝓡 3) x)
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)),
    SmoothEulerStructure.mk v hv = S ∧ IsTuraevClass o he v g ∧
      QuotientAddGroup.mk g = c}.Finite := by
  obtain ⟨H₁, H₂, -, hfin, F, hF⟩ := exists_injective_to_torsion o hsurj c
  have : Module.Finite ℤ (Submodule.torsion ℤ (H1 ↥(H₁ ∩ H₂) ⧸
      (LinearMap.range
        (pullback (ContinuousMap.inclusion (inter_subset_left (t := H₂) (s := H₁))))
      ⊔ LinearMap.range
        (pullback (ContinuousMap.inclusion (inter_subset_right (t := H₂) (s := H₁))))))) :=
    inferInstance
  have := Module.finite_of_fg_torsion (Submodule.torsion ℤ (H1 ↥(H₁ ∩ H₂) ⧸
      (LinearMap.range
        (pullback (ContinuousMap.inclusion (inter_subset_left (t := H₂) (s := H₁))))
      ⊔ LinearMap.range
        (pullback (ContinuousMap.inclusion (inter_subset_right (t := H₂) (s := H₁)))))))
    Submodule.torsion_isTorsion
  exact Set.finite_coe_iff.1 (Finite.of_injective F hF)

/-- **One structure of each class without torsion**: if first homology has no torsion, the fields
of one class represent one structure. -/
theorem subsingleton_setOf_isTuraevClass (o : Manifold.Orientation (𝓡 3) N)
    (hsurj : ∀ g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N),
      ∃ (e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x)
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
        (v : (x : N) → TangentSpace (𝓡 3) x), IsTuraevClass o he v g)
    (c : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)))
    (htor : ∀ g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N), IsOfFinAddOrder g → g = 0) :
    {S | ∃ (e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (v : (x : N) → TangentSpace (𝓡 3) x)
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)),
    SmoothEulerStructure.mk v hv = S ∧ IsTuraevClass o he v g ∧
      QuotientAddGroup.mk g = c}.Subsingleton := by
  obtain ⟨H₁, H₂, ⟨k, hsp⟩, -, F, hF⟩ := exists_injective_to_torsion o hsurj c
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := hsp.isOfType_inter.pathConnectedSpace
  obtain ⟨x₀⟩ := (inferInstance : Nonempty ↥(H₁ ∩ H₂))
  let e : Additive (Abelianization (FundamentalGroup N (x₀ : N))) ≃ₗ[ℤ] _ :=
    (Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      ULift.moduleEquiv (x₀ : N)).toIntLinearEquiv
  have := Manifold.finite_homology_one_of_compact (𝓡 3) (M := N)
  have := (Module.Finite.equiv_iff e).2 inferInstance
  have : Module.IsTorsionFree ℤ (Additive (Abelianization (FundamentalGroup N (x₀ : N)))) := by
    refine Submodule.isTorsionFree_iff_torsion_eq_bot.2 (eq_bot_iff.2 fun z hz => ?_)
    obtain ⟨m, hm⟩ := (Submodule.mem_torsion_iff _).1 hz
    refine (Submodule.mem_bot _).2 (e.toAddEquiv.map_eq_zero_iff.1 (htor _ ?_))
    exact e.toAddEquiv.toAddMonoidHom.isOfFinAddOrder
      (isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨m, nonZeroDivisors.coe_ne_zero m, hm⟩)
  intro S hS S' hS'
  refine congrArg Subtype.val (@hF ⟨S, hS⟩ ⟨S', hS'⟩ (Subtype.ext ?_))
  have h0 : ∀ q : ↥(Submodule.torsion ℤ (H1 ↥(H₁ ∩ H₂) ⧸
      (LinearMap.range
        (pullback (ContinuousMap.inclusion (inter_subset_left (t := H₂) (s := H₁))))
      ⊔ LinearMap.range
        (pullback (ContinuousMap.inclusion (inter_subset_right (t := H₂) (s := H₁))))))),
      q.1 = 0 := fun q => by
    obtain ⟨m, hm⟩ := (Submodule.mem_torsion_iff _).1 q.2
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ q.1
    rw [← hz] at hm ⊢
    refine (Submodule.Quotient.mk_eq_zero _).2
      (mem_sup_range_pullback_of_zsmul_mem hsp x₀ (nonZeroDivisors.coe_ne_zero m) ?_)
    exact (Submodule.Quotient.mk_eq_zero _).1 hm
  rw [h0, h0]

end SeibergWitten
