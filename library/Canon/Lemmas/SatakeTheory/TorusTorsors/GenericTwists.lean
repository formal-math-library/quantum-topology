import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ChartCover
import Canon.Lemmas.SatakeTheory.HiggsCovectors.BigCellRatio
import Canon.Lemmas.SatakeTheory.TorusTorsors.CharacterPairs
import Canon.Lemmas.SatakeTheory.TorusTorsors.SectionDivisor

/-!
# Torus bundles of two reductions in opposite position

A bundle may have reductions to two opposite Borel subgroups with a common frame on the second of
two charts of the curve. If the torus bundles of the reductions have maps of the simple roots that
agree in this frame, then they are twists of each other, and the first one has at least as many
zeros. If they have equally many, then the reductions are in opposite position on the first chart,
too.

## Main results

* `LanglandsStatement.isUnit_of_forall_ord_eq_zero`: functions without zeros.
* `LanglandsStatement.CharacterPair.exists_isTwist_of_transition`: the torus bundles are twists.
-/

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry AlgebraicGeometry.SplitTorus
open HopfAlgebra ClassicalLanglands ClassicalLanglands.CurveBridge BunUnipotent
open AlgebraicGeometry.Scheme.Modules SatakeTheory.CoarseFunctor
open ClassicalLanglands.Picard (TwoChartCover)

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

section Orders

variable [IsIntegral X.left] [IsLocallyNoetherian X.left]

/-- A function on an open subset of a curve without zeros is a unit. -/
theorem isUnit_of_forall_ord_eq_zero {U : X.left.Opens} [Nonempty U]
    {a : Γ(X.left, U)} (ha : a ≠ 0) (h : ∀ p : testScheme (.of k k) ⟶ X,
      p.left (IsLocalRing.closedPoint k) ∈ U → Scheme.ord (X.left.germToFunctionField U a)
        (p.left (IsLocalRing.closedPoint k)) = 0) : IsUnit a := by
  have h0 : X.left.germToFunctionField U a ≠ 0 :=
    (map_ne_zero_iff _ (X.left.germToFunctionField_injective U)).2 ha
  refine X.left.toRingedSpace.isUnit_of_isUnit_germ U a fun x hx ↦ ?_
  obtain rfl | hcl := eq_genericPoint_or_isClosed X.hom x
  · exact IsUnit.mk0 (G₀ := X.left.functionField) _ h0
  · obtain ⟨p, hp⟩ := (curvePointEquiv X).surjective ⟨x, hcl⟩
    obtain rfl : p.left (IsLocalRing.closedPoint k) = x := congrArg Subtype.val hp
    refine (X.left.mem_basicOpen a _ hx).1 ((mem_basicOpen_iff_ord X.hom a ⟨_, hcl⟩ hx).2 ⟨h0, ?_⟩)
    rw [← ord_toPlace]
    exact h p hx

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The orders of a frame at the points of another chart. -/
private theorem orderAt_sectionFrame_eq {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    (F : SchemeTorsor (scheme k Λ) X) {U₀ U₁ : X.left.Opens} [Nonempty ↑(U₀ ⊓ U₁)]
    {σ₀ : openOver U₀ ⟶ F.tot} (hσ₀ : σ₀ ≫ F.proj = openι U₀)
    {σ₁ : openOver U₁ ⟶ F.tot} (hσ₁ : σ₁ ≫ F.proj = openι U₁)
    {τ : openOver (U₀ ⊓ U₁) ⟶ scheme k Λ}
    (hτ : lift (openRes inf_le_left ≫ σ₀) τ ≫ F.act = openRes inf_le_right ≫ σ₁) (χ : Λ)
    {x : X.left} (hx : x ∈ U₀) :
    (F.associatedBundle (FDComod.character k χ)).orderAt (sectionFrame F hσ₁ χ) x =
      Scheme.ord (X.left.germToFunctionField (U₀ ⊓ U₁) (charFun _ τ (.ofAdd χ))) x := by
  obtain ⟨y⟩ := id ‹Nonempty ↑(U₀ ⊓ U₁)›
  have : Nonempty U₀ := ⟨⟨y.1, y.2.1⟩⟩
  have : Nonempty U₁ := ⟨⟨y.1, y.2.2⟩⟩
  have hL : (F.associatedBundle (FDComod.character k χ)).IsInvertible :=
    isInvertible_of_isGenerator fun x ↦
      let ⟨V, hV, t, ht⟩ := hasLineFrames_associatedBundle F χ x
      ⟨V, hV, t, ht.isTrivializingSection_single⟩
  have hs {V : X.left.Opens} [Nonempty V] {ν : openOver V ⟶ F.tot} (hν : ν ≫ F.proj = openι V) :
      sectionFrame F hν χ ≠ 0 :=
    isTrivializingSection_ne_zero (isTrivializingSection_sectionFrame F hν χ)
  have hu : charFun (U₀ ⊓ U₁) τ (Multiplicative.ofAdd χ) ≠ 0 :=
    ((Group.isUnit _).map (charFun _ τ)).ne_zero
  have h := congrArg ((F.associatedBundle _).orderAt · x)
    (sectionRes_sectionFrame F hσ₀ hσ₁ hτ χ)
  rwa [hL.orderAt_map _ (hs hσ₁), hL.orderAt_smul hu (hL.map_ne_zero _ (hs hσ₀)),
    hL.orderAt_map _ (hs hσ₀), orderAt_eq_zero_of_isTrivializingSection
      (hasLineFrames_associatedBundle F χ) (isTrivializingSection_sectionFrame F hσ₀ χ) hx,
    add_zero] at h

end Orders

/-- The points of the torus given by characters on a chart. -/
private theorem torusPoint_eq {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {Λ : Type u}
    [AddCommGroup Λ] {φ : H →ₐ[k] AddMonoidAlgebra k Λ} {A B : CommAlgCat.{u} k} (c : A ⟶ B)
    {τ : Multiplicative Λ →* A} {t : Points k H B}
    (ht : ∀ f, t.toAlgHom f = c.hom (AddMonoidAlgebra.lift k A Λ τ (φ f))) :
    torusPoint φ (c.hom.toRingHom.toMonoidHom.comp τ) = t :=
  Points.toAlgHom_injective (AlgHom.ext fun f ↦ by
    rw [ht]
    have h : AddMonoidAlgebra.lift k B Λ (c.hom.toRingHom.toMonoidHom.comp τ) =
        c.hom.comp (AddMonoidAlgebra.lift k A Λ τ) := algHom_ext_single fun x ↦ by simp
    exact AlgHom.congr_fun h (φ f))

/-- The ratio of the torus parts of two frames on a chart. -/
private theorem exists_ratio {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P Q : BorelTorus k H Λ} (hQ : Q.torus = P.torus)
    (hQ' : ∀ α, α ∈ Q.positiveRoots ↔ -α ∈ P.positiveRoots) {R₀ R : CommAlgCat.{u} k} (a : R₀ ⟶ R)
    {τ τ' : Multiplicative Λ →* R} {t t' n n' : Points k H ((chartFunctor R).obj (.of k k))}
    (ht : ∀ f, t.toAlgHom f =
      (chartLeft R (.of k k)).hom (AddMonoidAlgebra.lift k R Λ τ (P.torus f)))
    (ht' : ∀ f, t'.toAlgHom f =
      (chartLeft R (.of k k)).hom (AddMonoidAlgebra.lift k R Λ τ' (P.torus f)))
    (hn : ∀ f ∈ P.radical, n.toAlgHom f = 0) (hn' : ∀ f ∈ Q.radical, n'.toAlgHom f = 0)
    {g : Points k H ((chartFunctor R₀).obj (.of k k))}
    (hg : pointsMap k H ((chartMap a).app (.of k k)).hom g * (t' * n') = t * n) :
    ∃ δ : R₀, a.hom δ * τ (.ofAdd (∑ᶠ β ∈ P.positiveRoots, β)) =
        τ' (.ofAdd (∑ᶠ β ∈ P.positiveRoots, β)) ∧
      (IsUnit δ → ∃ b c : Points k H ((chartFunctor R₀).obj (.of k k)),
        (∀ f ∈ P.borel, b.toAlgHom f = 0) ∧ (∀ f ∈ Q.borel, c.toAlgHom f = 0) ∧ g = b * c) := by
  have e : torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
      ((chartLeft R (.of k k)).hom.toRingHom.toMonoidHom.comp τ) = t :=
    torusPoint_eq (chartLeft R (.of k k)) ht
  have e' : torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
      ((chartLeft R (.of k k)).hom.toRingHom.toMonoidHom.comp τ') = t' :=
    torusPoint_eq (chartLeft R (.of k k)) ht'
  have h : pointsMap k H ((chartMap a).app (.of k k)).hom g *
      (torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
        ((chartLeft R (.of k k)).hom.toRingHom.toMonoidHom.comp τ') * n') =
      torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
        ((chartLeft R (.of k k)).hom.toRingHom.toMonoidHom.comp τ) * n := e.symm ▸ e'.symm ▸ hg
  obtain ⟨δ, hδ, hδu⟩ := hH.exists_mul_eq_of_isUnit hQ hQ' hn hn' h
  have hinj (S : CommAlgCat.{u} k) : Function.Bijective (chartLeft S (.of k k)).hom :=
    (Algebra.TensorProduct.rid k k S).symm.bijective
  obtain ⟨δ, rfl⟩ := (hinj R₀).2 δ
  refine ⟨δ, (hinj R).1 ?_, fun hu ↦ hδu (hu.map _)⟩
  rw [map_mul]
  refine Eq.trans (congrArg (· * _) ?_) hδ
  exact (ConcreteCategory.congr_hom (chartLeft_chartMap a (.of k k)) δ).symm

end LanglandsStatement

namespace LanglandsStatement.CharacterPair

/-- **The torus bundles of two reductions with a common frame** on the second chart. The transitions
of the reductions are `t n` and `t' n'`, and on the first chart the frames differ by `g`. -/
theorem exists_isTwist_of_transition {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : Pinning k H Λ} {Q : BorelTorus k H Λ} (hQ : Q.torus = P.torus)
    (hQ' : ∀ α, α ∈ Q.positiveRoots ↔ -α ∈ P.positiveRoots) {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {D : TwoChartCover X.hom} {w w' : CharacterPair P X}
    {σ₀ : openOver D.U₀ ⟶ w.torsor.tot} (hσ₀ : σ₀ ≫ w.torsor.proj = openι D.U₀)
    {σ₁ : openOver D.U₁ ⟶ w.torsor.tot} (hσ₁ : σ₁ ≫ w.torsor.proj = openι D.U₁)
    {σ₀' : openOver D.U₀ ⟶ w'.torsor.tot} (hσ₀' : σ₀' ≫ w'.torsor.proj = openι D.U₀)
    {σ₁' : openOver D.U₁ ⟶ w'.torsor.tot} (hσ₁' : σ₁' ≫ w'.torsor.proj = openι D.U₁)
    {τ τ' : openOver (D.U₀ ⊓ D.U₁) ⟶ scheme k Λ}
    (hτ : lift (openRes inf_le_left ≫ σ₀) τ ≫ w.torsor.act = openRes inf_le_right ≫ σ₁)
    (hτ' : lift (openRes inf_le_left ≫ σ₀') τ' ≫ w'.torsor.act = openRes inf_le_right ≫ σ₁')
    (hw : ∀ β : P.simpleRoots, (w.map β).app D.U₁ (sectionFrame w.torsor hσ₁ β.1) =
      (w'.map β).app D.U₁ (sectionFrame w'.torsor hσ₁' β.1))
    {t t' n n' : Points k H (overlapAlg D (.of k k))}
    (ht : ∀ f, t.toAlgHom f = (chartLeft (chartAlg X.hom (D.U₀ ⊓ D.U₁)) (.of k k)).hom
      (AddMonoidAlgebra.lift k (chartAlg X.hom (D.U₀ ⊓ D.U₁)) Λ (charFun _ τ) (P.torus f)))
    (ht' : ∀ f, t'.toAlgHom f = (chartLeft (chartAlg X.hom (D.U₀ ⊓ D.U₁)) (.of k k)).hom
      (AddMonoidAlgebra.lift k (chartAlg X.hom (D.U₀ ⊓ D.U₁)) Λ (charFun _ τ') (P.torus f)))
    (hn : ∀ f ∈ P.radical, n.toAlgHom f = 0) (hn' : ∀ f ∈ Q.radical, n'.toAlgHom f = 0)
    {g : Points k H (chartAlg₀ D (.of k k))}
    (hg : pointsMap k H (overlapRes₀ D (.of k k)).hom g * (t' * n') = t * n) :
    ∃ E : (testScheme (.of k k) ⟶ X) →₀ (Λ →+ ℤ), w.IsTwist w' E ∧
      0 ≤ E.sum (fun _ l => l (∑ᶠ β ∈ P.positiveRoots, β)) ∧
      (E.sum (fun _ l => l (∑ᶠ β ∈ P.positiveRoots, β)) = 0 →
        ∃ b c : Points k H (chartAlg₀ D (.of k k)), (∀ f ∈ P.borel, b.toAlgHom f = 0) ∧
          (∀ f ∈ Q.borel, c.toAlgHom f = 0) ∧ g = b * c) := by
  have := StatementNotions.isIntegral_of_curve X.hom
  have := StatementNotions.isLocallyNoetherian_of_curve X.hom
  have hne : Nonempty ↑(D.U₀ ⊓ D.U₁) := D.nonempty_inf
  obtain ⟨y⟩ := id hne
  have : Nonempty D.U₀ := ⟨⟨y.1, y.2.1⟩⟩
  have : Nonempty D.U₁ := ⟨⟨y.1, y.2.2⟩⟩
  let r := ∑ᶠ β ∈ P.positiveRoots, β
  obtain ⟨δ, hδ, hδu⟩ : ∃ δ : Γ(X.left, D.U₀),
      X.left.presheaf.map (homOfLE (inf_le_left : D.U₀ ⊓ D.U₁ ≤ D.U₀)).op δ *
        charFun _ τ (.ofAdd r) = charFun _ τ' (.ofAdd r) ∧ (IsUnit δ →
          ∃ b c : Points k H (chartAlg₀ D (.of k k)), (∀ f ∈ P.borel, b.toAlgHom f = 0) ∧
            (∀ f ∈ Q.borel, c.toAlgHom f = 0) ∧ g = b * c) :=
    exists_ratio (P := P.toBorelTorus) hH hQ hQ'
      (chartAlgRes X.hom (inf_le_left : D.U₀ ⊓ D.U₁ ≤ D.U₀)) ht ht' hn hn' hg
  have hu (τ : openOver (D.U₀ ⊓ D.U₁) ⟶ scheme k Λ) (χ : Λ) :
      charFun (D.U₀ ⊓ D.U₁) τ (Multiplicative.ofAdd χ) ≠ 0 :=
    ((Group.isUnit _).map (charFun _ τ)).ne_zero
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hδ
    exact hu τ' r hδ.symm
  have hinj {U : X.left.Opens} [Nonempty U] {a : Γ(X.left, U)} (ha : a ≠ 0) :
      X.left.germToFunctionField U a ≠ 0 :=
    (map_ne_zero_iff _ (X.left.germToFunctionField_injective U)).2 ha
  obtain ⟨E, hE, hE0⟩ := exists_divisor_sectionFrame w.torsor hσ₁
  obtain ⟨E', hE', hE0'⟩ := exists_divisor_sectionFrame w'.torsor hσ₁'
  have key (p : testScheme (.of k k) ⟶ X) (hp : p.left (IsLocalRing.closedPoint k) ∈ D.U₀) :
      (E' - E) p r = Scheme.ord (X.left.germToFunctionField D.U₀ δ)
        (p.left (IsLocalRing.closedPoint k)) := by
    rw [Finsupp.sub_apply, AddMonoidHom.sub_apply, ← hE, ← hE',
      orderAt_sectionFrame_eq w.torsor hσ₀ hσ₁ hτ r hp,
      orderAt_sectionFrame_eq w'.torsor hσ₀' hσ₁' hτ' r hp, ← hδ, map_mul,
      germToFunctionField_map, Scheme.ord_mul (hinj hδ0) (hinj (hu τ r)), add_sub_cancel_right]
  have hnonneg (p : testScheme (.of k k) ⟶ X) : 0 ≤ (E' - E) p r := by
    obtain hp | hp : p.left (IsLocalRing.closedPoint k) ∈ D.U₀ ⊔ D.U₁ := D.sup_eq_top ▸ trivial
    · exact (ord_germToFunctionField_nonneg δ hp).trans_eq (key p hp).symm
    · rw [Finsupp.sub_apply, hE0 p hp, hE0' p hp, sub_zero, AddMonoidHom.zero_apply]
  refine ⟨E' - E, ⟨D.U₁, inferInstance, σ₁, hσ₁, σ₁', hσ₁', hw, fun χ p ↦ ?_⟩,
    Finset.sum_nonneg fun p _ ↦ hnonneg p, fun h0 ↦ hδu (isUnit_of_forall_ord_eq_zero hδ0
      fun p hp ↦ ?_)⟩
  · rw [hE, hE', Finsupp.sub_apply, AddMonoidHom.sub_apply, add_sub_cancel]
  · rw [← key p hp]
    by_cases hp' : p ∈ (E' - E).support
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ hnonneg p).1 h0 p hp'
    · rw [Finsupp.notMem_support_iff.1 hp', AddMonoidHom.zero_apply]

end LanglandsStatement.CharacterPair
