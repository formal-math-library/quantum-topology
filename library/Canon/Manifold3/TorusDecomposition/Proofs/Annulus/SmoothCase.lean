/-
The essential annulus of an action on a tree, in a smooth piece.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Topology.AnnulusRim
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.Axis
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.CollarAngle
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.FreeNormal
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.TracedSurface
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.WallGroup
import Canon.Other.Proofs.Lemmas.Manifold.ProductLineOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.AnnulusRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Examples
import Canon.Other.Proofs.Manifold.FirstHomology

/-!
# The annulus of an action on a tree, in a smooth piece

In a smooth irreducible orientable piece let a power of a normalised class `h` lie in the group of
a boundary torus and fix a vertex of a tree, while that group has an element that fixes none.
The component of the dual surface through a circle of the angle then has a free group with a
normalised element, so it is an annulus.  It is essential, as a spanning arc pushed into the
boundary would join two different circles of the angle with one label.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_annulus_of_traced`
* `NormalSurfaces.TorusUniqueness.exists_essentialAnnulus_of_smooth`
-/

open Set Function Metric Topology
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Manifold ContDiff unitInterval Real

noncomputable section

namespace NormalSurfaces.TorusUniqueness

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

/-- A generator of a normal infinite cyclic subgroup is kept or inverted by conjugation. -/
theorem conj_eq_or_inv {G : Type*} [Group G] {h : G} (hinf : ¬ IsOfFinOrder h)
    (hnormal : (Subgroup.zpowers h).Normal) (g : G) : g * h * g⁻¹ = h ∨ g * h * g⁻¹ = h⁻¹ := by
  obtain ⟨p, hp⟩ := Subgroup.mem_zpowers_iff.1
    (hnormal.conj_mem h (Subgroup.mem_zpowers h) g)
  obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.1
    (hnormal.conj_mem h (Subgroup.mem_zpowers h) g⁻¹)
  rw [inv_inv] at hq
  have e : h ^ (p * q) = h ^ (1 : ℤ) := by
    rw [zpow_mul, hp, conj_zpow, hq]
    group
  rcases Int.eq_one_or_neg_one_of_mul_eq_one
    (injective_zpow_iff_not_isOfFinOrder.2 hinf e) with rfl | rfl
  · exact .inl (by rw [← hp, zpow_one])
  · exact .inr (by rw [← hp, zpow_neg_one])

omit [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] in
/-- **A class of the torus without winding about the first factor is a power of the circle over
the second.** -/
private theorem exists_zpow_map_circle {C : Set X} (η : ↥C ≃ₜ Circle × Circle) (z₁ : Circle)
    (j : C(Circle, ↥C)) (hj : ∀ z, j z = η.symm (z₁, z)) (b₁ : FundamentalGroup ↥C (j 1))
    (h1 : Circle.fundamentalGroupEquiv _ (FundamentalGroup.map
      ((⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle)).comp
        (η : C(↥C, Circle × Circle))) (j 1) b₁) = 1) :
    ∃ k : ℤ, b₁ = FundamentalGroup.map j 1 (FundamentalGroup.fromPath ⟦Canon.circlePath⟧ ^ k) := by
  let θC : C(↥C, Circle) := (⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle)).comp
    (η : C(↥C, Circle × Circle))
  let gen : FundamentalGroup Circle 1 := FundamentalGroup.fromPath ⟦Canon.circlePath⟧
  have hgen : Circle.fundamentalGroupEquiv 1 gen = Multiplicative.ofAdd 1 := by
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff Canon.circlePath
      ⟨fun t => 2 * π * t, by fun_prop⟩ (fun t => rfl) 1).2 ?_
    simp
  let p₂ : C(↥C, Circle) := (⟨Prod.snd, continuous_snd⟩ : C(Circle × Circle, Circle)).comp
    (η : C(↥C, Circle × Circle))
  refine ⟨(Circle.fundamentalGroupEquiv (p₂ (j 1)) (FundamentalGroup.map p₂ (j 1) b₁)).toAdd, ?_⟩
  set k := (Circle.fundamentalGroupEquiv (p₂ (j 1)) (FundamentalGroup.map p₂ (j 1) b₁)).toAdd
  refine (Canon.bijective_fundamentalGroup_map_homeomorph η (j 1)).1 ?_
  have hj1 : ∀ g : FundamentalGroup Circle 1,
      Circle.fundamentalGroupEquiv (θC (j 1))
        (FundamentalGroup.map θC (j 1) (FundamentalGroup.map j 1 g)) = 1 := fun g => by
    induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
    obtain ⟨e, he⟩ := Circle.exp_surjective z₁
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff ((l.map j.continuous).map θC.continuous)
      ⟨fun _ => e, by fun_prop⟩ (fun t => ?_) 0).2 (by simp)
    show Circle.exp e = (η (j (l t))).1
    rw [hj, η.apply_symm_apply, he]
  have hj2 : ∀ g : FundamentalGroup Circle 1,
      Circle.fundamentalGroupEquiv (p₂ (j 1))
        (FundamentalGroup.map p₂ (j 1) (FundamentalGroup.map j 1 g)) =
          Circle.fundamentalGroupEquiv 1 g := fun g => by
    induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
    obtain ⟨Γ, hΓ⟩ := Circle.isAddQuotientCoveringMap_exp.exists_lift l
    set i := (Circle.fundamentalGroupEquiv 1 (FundamentalGroup.fromPath (qmk l))).toAdd
    refine ((Circle.fundamentalGroupEquiv_apply_eq_iff ((l.map j.continuous).map p₂.continuous)
      Γ (fun t => ?_) i).2 ((Circle.fundamentalGroupEquiv_apply_eq_iff l Γ hΓ i).1 rfl)).trans ?_
    · show Circle.exp (Γ t) = (η (j (l t))).2
      rw [hj, η.apply_symm_apply]
      exact hΓ t
    · rfl
  let f₁ : C(Circle × Circle, Circle) := ⟨Prod.fst, continuous_fst⟩
  let f₂ : C(Circle × Circle, Circle) := ⟨Prod.snd, continuous_snd⟩
  have hcomp : ∀ (f : C(Circle × Circle, Circle)) (g : FundamentalGroup ↥C (j 1)),
      FundamentalGroup.map f _ (FundamentalGroup.map (η : C(↥C, Circle × Circle)) _ g) =
        FundamentalGroup.map (f.comp (η : C(↥C, Circle × Circle))) _ g := fun f g => by
    induction g using Path.Homotopic.Quotient.ind with | mk l => rfl
  refine (FundamentalGroup.prodMulEquiv _ _).injective (Prod.ext ?_ ?_)
  · refine (hcomp f₁ b₁).trans (Eq.trans ?_ (hcomp f₁ _).symm)
    exact (Circle.fundamentalGroupEquiv (θC (j 1))).injective (h1.trans (hj1 _).symm)
  · refine (hcomp f₂ b₁).trans (Eq.trans ?_ (hcomp f₂ _).symm)
    refine (Circle.fundamentalGroupEquiv (p₂ (j 1))).injective (Eq.trans ?_ (hj2 _).symm)
    rw [map_zpow, hgen, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    rfl

omit [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] in
/-- A rim of an annulus of an injective surface is injective on fundamental groups. -/
private theorem injective_map_rim {A : Set X} (hinj : Canon.IsPi1Injective A)
    (E : Circle × I ≃ₜ ↥A) (z : Circle) :
    Injective (FundamentalGroup.map (((⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)).comp
      (E : C(Circle × I, ↥A))).comp
        (ContinuousMap.id Circle |>.prodMk (.const Circle 0))) z) := by
  let incl : C(↥A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let a : C(Circle × I, X) := incl.comp E
  have hmap : ∀ g : FundamentalGroup Circle z, FundamentalGroup.map
      (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0))) z g =
        FundamentalGroup.map incl (E (z, 0)) (FundamentalGroup.map
          ((E : C(Circle × I, ↥A)).comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0))) z
            g) := fun g => by
    induction g using Path.Homotopic.Quotient.ind with | mk l => rfl
  intro g g' hgg
  rw [hmap, hmap] at hgg
  have h2 := hinj _ hgg
  let back : C(↥A, Circle) := (⟨Prod.fst, continuous_fst⟩ : C(Circle × I, Circle)).comp
    (E.symm : C(↥A, Circle × I))
  induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
  induction g' using Path.Homotopic.Quotient.ind with | mk l' => ?_
  obtain ⟨F⟩ := Path.Homotopic.Quotient.exact h2
  have hb' : ∀ (l : Path z z) (t : I), back (E (l t, 0)) = l t := fun l t => by
    show (E.symm (E _)).1 = _
    rw [E.symm_apply_apply]
  refine Path.Homotopic.Quotient.eq.2 ⟨⟨⟨back.comp F.toContinuousMap, fun t => ?_, fun t => ?_⟩,
    fun s t ht => ?_⟩⟩
  · exact (congrArg back (F.apply_zero t)).trans (hb' l t)
  · exact (congrArg back (F.apply_one t)).trans (hb' l' t)
  · exact (congrArg back (F.eq_fst s ht)).trans (hb' l t)

omit [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] in
/-- A spanning arc whose ends have different angles does not go back into the torus. -/
private theorem not_homotopic_spanning_arc {C A : Set X} (hcl : IsClosed C)
    (hrest : IsClosed (Canon.manifoldBoundary 3 X \ C)) (η : ↥C ≃ₜ Circle × Circle)
    (θ : X → Circle) (hθη : ∀ y : ↥C, θ y = (η y).1) {z₁ : Circle}
    (hangle : ∀ (y y' : ↥C) (ζ : Path (y : X) y') (β : Path y y'), (∀ t, ζ t ∈ A) →
      ζ.Homotopic (β.map continuous_subtype_val) → θ y = θ y')
    (E : Circle × I ≃ₜ ↥A) (ha0 : ∀ z, (E (z, 0) : X) = η.symm (z₁, z))
    (l : Path (E (1, 0) : X) (E (1, 1))) (hl : ∀ t, l t ∈ Canon.manifoldBoundary 3 X) :
    ¬ l.Homotopic (((⟨⟨fun t => E (1, t), by fun_prop⟩, rfl, rfl⟩ :
      Path (E (1, 0)) (E (1, 1))).map continuous_subtype_val)) := by
  intro hhom
  have hlC : ∀ t, l t ∈ C := fun t => by
    by_contra ht
    obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1
      (isPreconnected_range l.continuous) _ _ hcl hrest
      (range_subset_iff.2 fun s => by have := hl s; tauto)
      ⟨_, mem_range_self 0, l.source.symm ▸ ha0 1 ▸ (η.symm (z₁, 1)).2⟩
      ⟨_, mem_range_self t, hl t, ht⟩
    exact hy'.2 hy
  let y : ↥C := ⟨E (1, 0), l.source ▸ hlC 0⟩
  let y' : ↥C := ⟨E (1, 1), l.target ▸ hlC 1⟩
  let β : Path y y' := ⟨⟨fun t => ⟨l t, hlC t⟩, l.continuous.subtype_mk _⟩,
    Subtype.ext l.source, Subtype.ext l.target⟩
  have hθ := hangle y y' _ β (fun t => (E (1, t)).2) hhom.symm
  rw [hθη, hθη] at hθ
  have h1 : (η y).1 = z₁ := by
    rw [show y = η.symm (z₁, 1) from Subtype.ext (ha0 1), η.apply_symm_apply]
  have h2 : (E (1, 1) : X) = E ((η y').2, 0) := by
    rw [ha0]
    show (y' : X) = (η.symm (z₁, (η y').2) : X)
    rw [← h1, hθ, Prod.mk.eta, η.symm_apply_apply]
  exact one_ne_zero (congrArg Prod.snd (E.injective (Subtype.ext h2)))

/-- A smooth two-sided surface has a collar over the reals and is orientable. -/
private theorem exists_collar_orientable (hor : Canon.IsOrientableManifold 3 X) {A : Set X}
    (hA : Canon.IsSmoothTwoSidedSurface A) (hne : Nonempty ↥A) :
    ∃ k : ↥A × ℝ → X, IsOpenEmbedding k ∧ (∀ a, k (a, 0) = a) ∧
      Canon.IsOrientableManifold 2 ↥A := by
  have : CompactSpace ↥A := isCompact_iff_compactSpace.1 hA.1.isCompact
  obtain ⟨hAcl, V, f, hV, hf, hAf, hreg⟩ := id hA
  obtain ⟨ε, r, k₀, hε, hk₀, -, -, -, -, hk00, -⟩ :=
    Canon.IsSmoothTwoSidedSurface.exists_productNeighbourhood hAcl hV hf hAf hreg
  let φ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hφ0 : φ 0 = ⟨0, by simp⟩ := Subtype.ext
    (by simp [φ, orderIsoIooNegOneOne, Set.codRestrict])
  have hkk : IsOpenEmbedding fun q : ↥A × ℝ => k₀ (q.1, φ q.2) :=
    hk₀.comp ((Homeomorph.refl _).prodCongr φ).isOpenEmbedding
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  have hAm := hA.isTopologicalManifoldWithBoundary
  obtain ⟨a₀⟩ := hne
  have : Nonempty (↥A × ℝ) := ⟨(a₀, 0)⟩
  have hA2 : Canon.IsOrientableManifold 2 ↥A :=
    Canon.isOrientableManifold_two_of_prod_real hAm (hor.of_isOpenEmbedding hkk)
  exact ⟨_, hkk, fun a => (congrArg (fun s => k₀ (a, s)) hφ0).trans (hk00 a), hA2⟩

/-- **The traced component is an essential annulus.**  It contains a circle of the angle, a power
of a normalised class lies on that circle, and two of its points on the torus joined inside it by
a path that goes back into the torus have the same angle. -/
theorem exists_annulus_of_traced (hor : Canon.IsOrientableManifold 3 X) {C : Set X}
    (hC : C ⊆ Canon.manifoldBoundary 3 X) (hcl : IsClosed C)
    (hrest : IsClosed (Canon.manifoldBoundary 3 X \ C)) [PathConnectedSpace ↥C] (y₀ : ↥C)
    (η : ↥C ≃ₜ Circle × Circle) (θ : X → Circle) (hθη : ∀ y : ↥C, θ y = (η y).1)
    {A : Set X} (hA : Canon.IsSmoothTwoSidedSurface A) (hinj : Canon.IsPi1Injective A)
    (hApc : IsPreconnected A) {z₁ : Circle} (hz : ∀ z, (η.symm (z₁, z) : X) ∈ A)
    (hangle : ∀ (y y' : ↥C) (ζ : Path (y : X) y') (β : Path y y'), (∀ t, ζ t ∈ A) →
      ζ.Homotopic (β.map continuous_subtype_val) → θ y = θ y')
    (h : FundamentalGroup X (y₀ : X)) (hinf : ¬ IsOfFinOrder h)
    (hnormal : (Subgroup.zpowers h).Normal) {n : ℤ} (hn : n ≠ 0) (b : FundamentalGroup ↥C y₀)
    (hb : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C, X)) y₀ b = h ^ n)
    (hb1 : Circle.fundamentalGroupEquiv _ (FundamentalGroup.map
      ((⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle)).comp
        (η : C(↥C, Circle × Circle))) y₀ b) = 1) :
    ∃ (a : C(Circle × I, X)) (p : Path (y₀ : X) (a (1, 0))) (m k : ℤ), IsEssentialAnnulus a ∧
      (∀ t, p t ∈ C) ∧ m ≠ 0 ∧ k ≠ 0 ∧
      (Canon.curveClass (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0))) :
        FundamentalGroup X (a (1, 0))) ^ m =
          FundamentalGroup.fundamentalGroupMulEquivOfPath p (h ^ k) := by
  classical
  let ι : C(↥C, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let j : C(Circle, ↥C) := ⟨fun z => η.symm (z₁, z), by fun_prop⟩
  let gc : C(Circle, ↥A) := ⟨fun z => ⟨j z, hz z⟩,
    (continuous_subtype_val.comp j.continuous).subtype_mk _⟩
  let incl : C(↥A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : ConnectedSpace ↥A := isConnected_iff_connectedSpace.1 ⟨⟨_, hz 1⟩, hApc⟩
  have : CompactSpace ↥A := isCompact_iff_compactSpace.1 hA.1.isCompact
  -- the class on the circle
  let gen : FundamentalGroup Circle 1 := FundamentalGroup.fromPath ⟦Canon.circlePath⟧
  let P₀ : Path y₀ (j 1) := PathConnectedSpace.somePath _ _
  let b₁ : FundamentalGroup ↥C (j 1) := FundamentalGroup.fundamentalGroupMulEquivOfPath P₀ b
  obtain ⟨k, hk⟩ := exists_zpow_map_circle η z₁ j (fun _ => rfl) b₁ (by
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
      Circle.fundamentalGroupEquiv_mulEquivOfPath]
    exact hb1)
  let c : FundamentalGroup ↥A (gc 1) := FundamentalGroup.map gc 1 gen
  let h' : FundamentalGroup X (j 1 : X) :=
    FundamentalGroup.fundamentalGroupMulEquivOfPath (P₀.map ι.continuous) h
  have hclass : FundamentalGroup.map incl (gc 1) (c ^ k) = h' ^ n := by
    have e1 : ∀ g : FundamentalGroup Circle 1,
        FundamentalGroup.map incl (gc 1) (FundamentalGroup.map gc 1 g) =
          FundamentalGroup.map ι (j 1) (FundamentalGroup.map j 1 g) := fun g => by
      induction g using Path.Homotopic.Quotient.ind with | mk l => rfl
    rw [← map_zpow, e1, ← hk, FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hb, map_zpow]
  have hinf' : ¬ IsOfFinOrder h' := fun hf => hinf <| by
    have e := (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (P₀.map ι.continuous)).symm.toMonoidHom.isOfFinOrder hf
    rwa [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at e
  have hnormal' : (Subgroup.zpowers h').Normal := by
    have := hnormal.map (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (P₀.map ι.continuous)).toMonoidHom (MulEquiv.surjective _)
    rwa [MonoidHom.map_zpowers] at this
  have hck : c ^ k ≠ 1 := fun e => hn <| injective_zpow_iff_not_isOfFinOrder.2 hinf'
    (show h' ^ n = h' ^ (0 : ℤ) from hclass.symm.trans
      ((congrArg _ e).trans ((map_one _).trans (zpow_zero h').symm)))
  have hk0 : k ≠ 0 := fun e => hck (by rw [e, zpow_zero])
  -- so the component is an annulus
  have hbdC : ∀ z, (gc z : X) ∈ Canon.manifoldBoundary 3 X := fun z => hC (j z).2
  have := hA.isFreeGroup_fundamentalGroup (fun x hx => ⟨gc 1,
    hApc.subset_connectedComponentIn hx subset_rfl (gc 1).2, hbdC 1⟩) (gc 1)
  have hcomm := commute_of_forall_conj_eq_or_inv hck fun g => by
    rcases conj_eq_or_inv hinf' hnormal' (FundamentalGroup.map incl (gc 1) g) with e | e
    · refine .inl (hinj _ ?_)
      rw [map_mul, map_mul, map_inv, hclass, ← conj_zpow, e]
    · refine .inr (hinj _ ?_)
      rw [map_mul, map_mul, map_inv, map_inv, hclass, ← conj_zpow, e, inv_zpow]
  have : Nontrivial (FundamentalGroup ↥A (gc 1)) := ⟨⟨_, _, hck⟩⟩
  obtain ⟨k₀, hk₀, hk00, hA2⟩ := exists_collar_orientable hor hA ⟨gc 1⟩
  have hAb : (Canon.manifoldBoundary 2 ↥A).Nonempty :=
    ⟨gc 1, (hA.mem_boundary_iff _).2 (hbdC 1)⟩
  obtain ⟨e⟩ := hA2.nonempty_homeomorph_annulus_of_commute hAb hcomm
  have hbe : ∀ p, (e p : X) ∈ Canon.manifoldBoundary 3 X ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 :=
    fun p => by
      rw [← hA.mem_boundary_iff, ← Canon.image_manifoldBoundary e, e.injective.mem_set_image,
        Canon.Annulus.mem_boundary_iff]
  -- the circle is the first rim
  obtain ⟨E, hE0, hEb⟩ := Canon.exists_homeomorph_rim_zero
    (P := fun q : ↥A => (q : X) ∈ Canon.manifoldBoundary 3 X) e (fun p => (hbe p).trans
      (or_congr Icc.coe_eq_zero Icc.coe_eq_one)) gc (fun z w e' => by
    have := η.symm.injective (Subtype.ext (congrArg (fun q : ↥A => (q : X)) e') :
      η.symm (z₁, z) = η.symm (z₁, w))
    exact (Prod.mk.injEq _ _ _ _ ▸ this).2) hbdC
  let a : C(Circle × I, X) := incl.comp E
  have ha0 : ∀ z, a (z, 0) = j z := fun z => congrArg Subtype.val (hE0 z)
  let p : Path (y₀ : X) (a (1, 0)) := (P₀.map ι.continuous).cast rfl (ha0 1)
  refine ⟨a, p, k, n, ⟨⟨fun q => k₀ (E q.1, q.2),
      hk₀.comp (E.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding, fun q => hk00 _⟩,
    fun q => hEb q, fun z => injective_map_rim hinj E z, fun l hl hhom =>
      not_homotopic_spanning_arc hcl hrest η θ hθη hangle E ha0 l hl hhom⟩,
    fun t => (P₀ t).2, hk0, hn, ?_⟩
  · have hcast : ∀ (y : X) (e : y = (j 1 : X)) (g : C(Circle, X)) (hg : g 1 = y),
        (∀ z, g z = j z) → (Canon.curveClass g : FundamentalGroup X (g 1)) ^ k =
          FundamentalGroup.fundamentalGroupMulEquivOfPath
            ((P₀.map ι.continuous).cast rfl (hg.trans e)) (h ^ n) := fun y e g hg hgz => by
      obtain rfl : g = ι.comp j := ContinuousMap.ext hgz
      rw [Path.cast_rfl_rfl, map_zpow]
      refine Eq.trans ?_ hclass
      rw [map_zpow]
      congr 1
    exact hcast _ (ha0 1) _ rfl ha0

/-- **The essential annulus of an action, in a smooth piece.** -/
theorem exists_essentialAnnulus_of_smooth [PathConnectedSpace X] (hirr : Canon.IsIrreducible X)
    (hor : Canon.IsOrientableManifold 3 X) {C : Set X}
    (hC : C ⊆ Canon.manifoldBoundary 3 X) (hcl : IsClosed C)
    (hrest : IsClosed (Canon.manifoldBoundary 3 X \ C)) (e : ↥C ≃ₜ Circle × Circle) (y₀ : ↥C)
    (h : FundamentalGroup X (y₀ : X)) (hinf : ¬ IsOfFinOrder h)
    (hnormal : (Subgroup.zpowers h).Normal) {n : ℤ} (hn : n ≠ 0) (b : FundamentalGroup ↥C y₀)
    (hb : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C, X)) y₀ b = h ^ n)
    {V : Type*} [MulAction (FundamentalGroup X (y₀ : X)) V] {T : SimpleGraph V} (hT : T.IsTree)
    (hadj : Canon.TreeSplitting.PreservesAdj (FundamentalGroup X (y₀ : X)) T)
    (hinv : Canon.TreeSplitting.NoInversion (FundamentalGroup X (y₀ : X)) T)
    (hfix : ∃ v : V, h ^ n • v = v)
    (hfree : ∃ g : FundamentalGroup ↥C y₀, ∀ v : V, FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C, X)) y₀ g • v ≠ v) :
    ∃ (a : C(Circle × I, X)) (p : Path (y₀ : X) (a (1, 0))) (m k : ℤ), IsEssentialAnnulus a ∧
      (∀ t, p t ∈ C) ∧ m ≠ 0 ∧ k ≠ 0 ∧
      (Canon.curveClass (a.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0))) :
        FundamentalGroup X (a (1, 0))) ^ m =
          FundamentalGroup.fundamentalGroupMulEquivOfPath p (h ^ k) := by
  classical
  let ι : C(↥C, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have : PathConnectedSpace ↥C := by
    have : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    exact e.symm.surjective.pathConnectedSpace e.symm.continuous
  let _ : MulAction (FundamentalGroup ↥C y₀) V :=
    MulAction.compHom V (FundamentalGroup.map ι y₀)
  have hcomm : ∀ a b : FundamentalGroup ↥C y₀, a * b = b * a := fun a b => by
    refine (Canon.bijective_fundamentalGroup_map_homeomorph e y₀).1 ?_
    rw [map_mul, map_mul]
    refine (FundamentalGroup.prodMulEquiv _ _).injective (Prod.ext ?_ ?_) <;>
      refine (Circle.fundamentalGroupEquiv _).injective ?_ <;>
      simp only [map_mul, Prod.fst_mul, Prod.snd_mul] <;> exact mul_comm _ _
  obtain ⟨v, L, χ, hL, hχ, hv, hstep, hact, hkill⟩ := exists_axis_of_commute (G :=
    FundamentalGroup ↥C y₀) hT (fun g => hadj _) (fun g => hinv _) hcomm hfree
  let w : FundamentalGroup ↥C y₀ →* Multiplicative ℤ := χ⁻¹
  have hw : Surjective w := fun m => (hχ m⁻¹).imp fun a ha => by
    show (χ a)⁻¹ = m
    rw [ha, inv_inv]
  obtain ⟨η, θ, U, hwind, hU, hCU, hθ, hθη, H, hH0, hH1, hHθ, hHC⟩ :=
    exists_collar_angle hC hcl hrest e y₀ w hw
  obtain ⟨A, hA, hinj, hApc, ⟨z₁, hz⟩, hangle⟩ := exists_traced_component hirr hC hcl hrest y₀ η θ
    hU hCU hθ hθη H hH0 hH1 hHθ hHC hT hadj hinv hL hv hstep w hwind hw fun a i => by
      refine (hact a i).trans (congrArg v ?_)
      show i + L * (χ a).toAdd = i - L * (χ a)⁻¹.toAdd
      rw [toAdd_inv]
      ring
  refine exists_annulus_of_traced hor hC hcl hrest y₀ η θ hθη hA hinj hApc hz hangle h hinf
    hnormal hn b hb ((hwind b).trans ?_)
  obtain ⟨v₀, hv₀⟩ := hfix
  show (χ b)⁻¹ = 1
  rw [inv_eq_one]
  exact hkill b v₀ (by rw [← hb] at hv₀; exact hv₀)

end NormalSurfaces.TorusUniqueness
