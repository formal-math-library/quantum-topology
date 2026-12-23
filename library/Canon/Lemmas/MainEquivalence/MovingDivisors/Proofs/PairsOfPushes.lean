import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ProductValues
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PushPairPoints
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RootedMaps

/-!
# Pairs over a bundle with a push

Let a family of bundles with square roots over an affine scheme `S` agree off the zeros of a section
with a given bundle, and let a second bundle have its push there.  Their product over `S` is a base
change of the bundle with a push: the second members of the pairs are induced from it, and the arrow
to them is its isomorphism with the push.

## Main results

* `SatakeTheory.MainEquivalence.pairArrow_comp_familyProduct`: the arrows to the two members of the
  pairs in a product of families.
* `SatakeTheory.MainEquivalence.exists_push_of_familyProduct`: the bundle with a push.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands DerivedGeometry
open LanglandsSpectral LanglandsStatement MainEquivalence MainEquivalence.PartialBundle
open DerivedGeometry.ClassicalPrestack
open LanglandsTheory.BunPicard (inducedFunctor)

namespace SatakeTheory.MainEquivalence

section Squares

variable {C : Type*} [Category* C] {S Q Z₀ R₀ A W Z : C} {f : S ⟶ Q} {σ : S ⟶ Z₀} {α : Z₀ ⟶ R₀}
  {l : Q ⟶ A} {ρ : R₀ ⟶ W} {ω : R₀ ⟶ A} {ε : A ⟶ W} {μ : Z₀ ⟶ Z} {ν : Z ⟶ W}

/-- A pushout up to isomorphisms of three of its corners. -/
private theorem isPushout_of_isIso [IsIso α] [IsIso ε] [IsIso ν] (h : IsPushout f (σ ≫ α) l ω)
    (e : α ≫ ω ≫ ε = μ ≫ ν) : IsPushout f σ (l ≫ ε ≫ inv ν) μ :=
  h.of_iso (Iso.refl S) (Iso.refl Q) (asIso α).symm (asIso (ε ≫ inv ν)) (by simp) (by simp)
    (by simp) (by simp [reassoc_of% e])

/-- A map through two squares. -/
private theorem comp_eq_of_squares {σ' : S ⟶ Z} {w : S ⟶ W} {r : S ⟶ R₀} (hm : σ ≫ μ = σ')
    (h : μ ≫ ν = α ≫ ρ) (hr : r ≫ ρ = w) (hz : r = σ ≫ α) : σ' ≫ ν = w := by
  subst hm hz hr
  simp [h]

end Squares

section Pairs

/-- A map from the image of a point is that of a map of points, up to an isomorphism. -/
theorem exists_map_comp_iso_eq {k : Type u} [CommRing k] {P Q : ClassicalPrestack k}
    (F : P.toBasedCategory ⥤ᵇ Q.toBasedCategory) {a : P.obj} {w : Q.obj} (f : F.obj a ⟶ w) :
    ∃ (b : P.obj) (m : a ⟶ b) (n : F.obj b ⟶ w), IsIso n ∧ IsIso (Q.p.map n) ∧ F.map m ≫ n = f := by
  obtain ⟨b, m, hm⟩ := P.exists_lift a (eqToHom (F.w_obj a).symm ≫ Q.p.map f)
  have hb := IsHomLift.codomain_eq P.p (eqToHom (F.w_obj a).symm ≫ Q.p.map f) m
  have h := Functor.congr_hom F.w m
  rw [IsHomLift.fac' P.p (eqToHom (F.w_obj a).symm ≫ Q.p.map f) m] at h
  obtain ⟨n, ⟨hn, h'⟩, -⟩ := Q.existsUnique_factor (F.map m) f (eqToHom ((F.w_obj b).trans hb))
    ((congrArg (· ≫ eqToHom _) h).trans (by simp))
  have : IsIso (Q.p.map n) := hn ▸ inferInstance
  exact ⟨b, m, n, ClassicalPrestack.isIso_of_isIso_map n, this, h'⟩

variable {k : Type u} [CommRing k] {T₁ T₂ B : ClassicalPrestack k}
  {τ₁ : T₁.toBasedCategory ⥤ᵇ B.toBasedCategory} {τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {b₀ : B.obj}

/-- The map of algebras of the arrow of a pair. -/
theorem map_pairArrow (q : FiberProductPoint τ₁ (pointsTo b₀)) : B.p.map (pairArrow q) =
    fromBase (fiberProductSnd τ₁ (pointsTo b₀)) q ≫ eqToHom (τ₁.w_obj q.fst).symm := by
  have := q.isHomLift
  have := IsHomLift.lift_id_inv B.p (T₁.p.obj q.fst) q.iso
  refine (B.p.map_comp _ _).trans ((congrArg₂ (· ≫ ·) (map_pointLiftHom b₀ q.snd)
    (IsHomLift.fac' B.p (𝟙 (T₁.p.obj q.fst)) q.iso.inv)).trans ?_)
  refine (Category.assoc _ _ _).trans
    ((congrArg (q.snd.2 ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  rw [Category.id_comp]
  exact ((congrArg (eqToHom _ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)).trans
    (eqToHom_trans _ _).symm

/-- **The arrows to the members of the pairs** in a product of families agree. -/
theorem pairArrow_comp_familyProduct {q : FiberProductPoint τ₁ (pointsTo b₀)}
    {z : FiberProductPoint τ₂ (pointsTo b₀)} (a : FamilyProduct q z) :
    pairArrow q ≫ τ₁.map a.left.fst ≫ a.pair.iso.hom = pairArrow z ≫ τ₂.map a.right.fst :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.pair.iso.hom) (pairArrow_comp a.left)).trans
    ((pairArrow_pairsOver a.point).trans (pairArrow_comp a.right).symm))

end Pairs

section Families

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X B M : Over (Spec (CommRingCat.of k))} [GrpObj B] [GrpObj M]
  {π : B ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {c : Contraction B} {c' : Contraction M} {V V₀ : BunPoint X M} {t : TypePush c' V V₀}
  {S : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  {s : SectionOfLine ℓ} (r : t.SectionMap s) {E₀ : BundlesOfType X π V₀} {j : B ⟶ hopfGroup k H}
  [IsMonHom j] {g : E₀.right.algebra ⟶ S}
  (hg : ∀ {E : BundlesOfType X π V} (p : t.Push c E E₀), g ≫ r.base ≫ E.hom.map = p.base)
  {L : StackLine (bunStack X (hopfGroup k H))} {R : BunPoint X B ⥤ (squareRootGerbe L).obj}
  (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)
  {z₀ : (t.pushPrestack c E₀).obj}

/-- **The product of a family with a bundle that has a push** is a base change of this bundle,
together with the family. -/
theorem exists_push_of_familyProduct {q : (fiberProduct (restrictRoots L s.partToBase s.partToCurve)
      (pointsTo (Z := partialBundles s.partToBase (hopfGroup k H))
        (s.partBundle ((inducedFunctor X j).obj E₀.right) g))).obj}
    (a : FamilyProduct q (r.rootedPair hg i z₀)) :
    ∃ (z : (t.pushPrestack c E₀).obj) (m : z₀ ⟶ z)
      (n : (inducedFunctor X j).obj z.1.right ⟶ a.pair.snd.point.fst)
      (hn : (r.base ≫ z.1.hom.map) ≫ n.map = rootStructure a.pair.snd)
      (φ : q.fst.point.fst.algebra ⟶ z.1.right.algebra), IsIso n ∧
        IsPushout (rootStructure q.fst) (r.base ≫ z₀.1.hom.map) φ m.1.right.map ∧
        φ ≫ n.map = a.left.fst.point.fst.map ≫ a.pair.iso.hom.map ∧
        (i.inv.app z₀.1.right).map ≫ a.fromRight ≫ a.pair.iso.hom.map = m.1.right.map ≫ n.map ∧
        pairArrow q ≫ secondArrow s (w := a.pair) a.left.fst =
          z.2.inducedArrow r j (hg z.2) ≫ restrictionMap s.partToCurve n hn := by
  let F : (t.pushPrestack c E₀).toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory :=
    { toFunctor := CategoryOfElements.π _ ⋙ StructuredArrow.proj _ _ ⋙ inducedFunctor X j
      w := rfl }
  obtain ⟨z, m, n, hn, hn', h⟩ : ∃ (z : (t.pushPrestack c E₀).obj) (m : z₀ ⟶ z)
      (n : (inducedFunctor X j).obj z.1.right ⟶ a.pair.snd.point.fst), IsIso n ∧ IsIso n.map ∧
        (inducedFunctor X j).map m.1.right ≫ n =
          i.inv.app z₀.1.right ≫ a.right.fst.point.fst :=
    exists_map_comp_iso_eq F _
  let μ : z₀.1.right.algebra ⟶ z.1.right.algebra := m.1.right.map
  let ν : z.1.right.algebra ⟶ a.pair.snd.point.fst.algebra := n.map
  let σ : S ⟶ z₀.1.right.algebra := r.base ≫ z₀.1.hom.map
  let α : z₀.1.right.algebra ⟶ (r.root i z₀.1).point.fst.algebra := (i.inv.app z₀.1.right).map
  let ρ : (r.root i z₀.1).point.fst.algebra ⟶ a.pair.snd.point.fst.algebra :=
    a.right.fst.point.fst.map
  let ε : a.pair.fst.point.fst.algebra ⟶ a.pair.snd.point.fst.algebra := a.pair.iso.hom.map
  let l : q.fst.point.fst.algebra ⟶ a.pair.fst.point.fst.algebra := a.left.fst.point.fst.map
  let ω : (r.root i z₀.1).point.fst.algebra ⟶ a.pair.fst.point.fst.algebra := a.fromRight
  let p := (partialBundles s.partToBase (hopfGroup k H)).p
  have : IsIso ν := hn'
  have : IsIso α := ((bunStack X (hopfGroup k H)).p.mapIso (i.symm.app z₀.1.right)).isIso_hom
  have : IsIso ε := (p.mapIso a.pair.iso).isIso_hom
  have hν : μ ≫ ν = α ≫ ρ := congrArg BunPoint.Hom.map h
  have hε : ε = eqToHom a.point.base_eq.symm :=
    (@IsHomLift.fac' _ _ _ _ p _ _ _ _ _ a.pair.iso.hom a.pair.isHomLift).trans
      ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))
  have hω : ω ≫ ε = ρ := by
    rw [hε]
    exact (Category.assoc _ _ _).trans ((congrArg (ρ ≫ ·) (eqToHom_trans _ _)).trans
      (Category.comp_id _))
  have hα : α ≫ ω ≫ ε = μ ≫ ν := (congrArg (α ≫ ·) hω).trans hν.symm
  refine ⟨z, m, n, comp_eq_of_squares (σ := σ) (μ := μ) (ν := ν) (r.base_comp m.1) hν
    (PartialBundle.Hom.base_map ((restrictRoots L s.partToBase s.partToCurve).map a.right.fst))
      ((Category.comp_id _).trans (Category.assoc _ _ _).symm), l ≫ ε ≫ inv ν, hn, ?_, ?_, hα, ?_⟩
  · have hq : fromBase (fiberProductSnd _ _) q = rootStructure q.fst :=
      (Category.comp_id _).symm.trans ((map_pairArrow q).symm.trans
        ((Category.id_comp _).symm.trans (PartialBundle.Hom.base_map (pairArrow q))))
    have e : r.rootMap i z₀.1 = σ ≫ α := (Category.assoc _ _ _).symm
    have ha := a.isPushout
    rw [hq, r.fromBase_rootedPair hg i z₀, e] at ha
    exact isPushout_of_isIso (σ := σ) (α := α) (ε := ε) (ν := ν) ha hα
  · exact (Category.assoc _ _ _).trans (congrArg (l ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (ε ≫ ·) (IsIso.inv_hom_id ν)).trans (Category.comp_id ε))))
  · have h₁ := z₀.2.inducedArrow_comp r j m.1 (hg z₀.2) (hg _) (r.base_comp m.1)
    rw [show z₀.2.baseChange m.1 = z.2 from m.2] at h₁
    refine (pairArrow_comp_familyProduct a).trans ((congrArg (· ≫ _) (pairArrow_pairOfArrow
      (τ := restrictRoots L s.partToBase s.partToCurve) (r.root i z₀.1) _)).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ restrictionMap (p := s.partToBase) s.partToCurve n _) h₁)))
    exact congrArg (z₀.2.inducedArrow r j (hg z₀.2) ≫ ·)
      (PartialBundle.restrictionMap_commSq _ h.symm _ _)

end Families

end SatakeTheory.MainEquivalence

end
