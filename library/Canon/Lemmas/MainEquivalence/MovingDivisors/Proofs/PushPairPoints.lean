import Canon.Lemmas.MainEquivalence.MovingDivisors.ForgottenRoots
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ComposedArrows
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.MapsOfPairs

/-!
# Points of pairs of a bundle and its push

Let a bundle have a push for a composite of two contractions. It is the push of a push of the
bundle. The bundle and its first push, with canonical square roots of a line, are both pairs with
the second push, over isomorphic algebras. So they are a pair of bundles that agree where the
section has no zeros.

## Main results

* `MainEquivalence.exists_fiberProductPoint`: points of a fibre product over an affine scheme.
* `MainEquivalence.TypePush.SectionMap.exists_isPushPair`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral LanglandsStatement
open LanglandsTheory.BunPicard (inducedFunctor)
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

/-- Maps out of an object through conjugate isomorphisms. -/
theorem comp_conjugate_hom {C : Type*} [Category* C] {S A A' B B' : C} {x : S ⟶ A} {y : S ⟶ B}
    (α₀ : A ≅ A') (q : B ≅ A) (α : B ≅ B') (h : x ≫ q.inv = y) :
    (x ≫ α₀.hom) ≫ (α₀.symm ≪≫ q.symm ≪≫ α).hom = y ≫ α.hom := by
  simp [← h]

/-- The part of a map through conjugate isomorphisms. -/
theorem conjugate_hom_comp {C : Type*} [Category* C] {A A' B B' D D' : C} (α₀ : A ≅ A') (q : B ≅ A)
    (α : B ≅ B') {u : B' ⟶ D} {e : A' ⟶ D'} {E : D' = D}
    (hu : u = (α₀.symm ≪≫ q.symm ≪≫ α).inv ≫ e ≫ eqToHom E) {w : D ⟶ D'}
    (hw : w = eqToHom E.symm) : α₀.hom ≫ e = q.inv ≫ α.hom ≫ u ≫ w := by
  subst E hu hw
  simp

/-- Chains of maps with the same end. -/
theorem comp_eq_comp_of_eq {C : Type*} [Category* C] {A B D E B' D' Z : C} {a₀ : A ⟶ B} {b₀ : B ⟶ D}
    {e : D ⟶ E} {p : B ⟶ B'} {b : B' ⟶ D'} {u : D' ⟶ Z} {w : Z ⟶ E} {x : A ⟶ D} {x' : A ⟶ D'}
    {a : A ⟶ B'} {y : A ⟶ E} {y' : A ⟶ Z} (hx : x = a₀ ≫ b₀) (hx' : x' = a ≫ b) (ha : a = a₀ ≫ p)
    (h₁ : x ≫ e = y) (h₂ : x' ≫ u = y') (h₃ : y' ≫ w = y) :
    a₀ ≫ b₀ ≫ e = a₀ ≫ p ≫ b ≫ u ≫ w := by
  subst hx hx' ha h₂ h₁
  simpa using h₃.symm

section Points

variable {k : Type u} [CommRing k] {S : CommAlgCat.{u} k} {Y₁ Y₂ B : ClassicalPrestack k}

/-- Points of two prestacks over an affine scheme whose algebras are isomorphic over it give a point
of the fibre product. -/
theorem exists_fiberProductPoint {q₁ : Y₁.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
    {q₂ : Y₂.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory} (a : Y₁.obj) {b : Y₂.obj}
    (κ : Y₂.p.obj b ≅ Y₁.p.obj a) (h : fromBase q₂ b ≫ κ.hom = fromBase q₁ a) :
    ∃ (σ : FiberProductPoint q₁ q₂) (u : a ≅ σ.fst) (e : b ≅ σ.snd),
      Y₁.p.map u.hom = κ.inv ≫ Y₂.p.map e.hom ≫ eqToHom σ.base_eq := by
  obtain ⟨b', e, he⟩ := Y₂.exists_lift b κ.hom
  have hb : Y₂.p.obj b' = Y₁.p.obj a := IsHomLift.codomain_eq Y₂.p κ.hom e
  have hm : Y₂.p.map e = κ.hom ≫ eqToHom hb.symm :=
    (IsHomLift.fac' Y₂.p κ.hom e).trans (Category.id_comp _)
  have : IsIso (Y₂.p.map e) := hm ▸ inferInstance
  have : IsIso e := isIso_of_isIso_map e
  have hn : fromBase q₁ a ≫ eqToHom hb.symm = fromBase q₂ b' := by
    rw [← fromBase_comp_map q₂ e, hm, ← h, Category.assoc]
  have hε : (q₁.obj a).1 = (q₂.obj b').1 :=
    (q₁.w_obj a).trans (hb.symm.trans (q₂.w_obj b').symm)
  let i : q₁.obj a ≅ q₂.obj b' := CategoryOfElements.isoMk _ _ (eqToIso hε) (by
    refine (cancel_mono (eqToHom (q₂.w_obj b'))).1 (Eq.trans ?_ hn)
    exact (Category.assoc _ _ _).trans ((congrArg ((q₁.obj a).2 ≫ ·) ((eqToHom_trans hε _).trans
      (eqToHom_trans _ _).symm)).trans (Category.assoc _ _ _).symm))
  exact ⟨⟨a, b', i, isHomLift_id_of_map_eq i.hom (q₁.w_obj a) ((q₂.w_obj b').trans hb) rfl⟩,
    .refl a, asIso e, by simp [hm]⟩

variable {τ₁ : Y₁.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {τ₂ : Y₂.toBasedCategory ⥤ᵇ B.toBasedCategory} {b₀ : B.obj}

/-- The isomorphism of two pairs with the same point respects the arrows. -/
theorem pairArrow_pairsOver (σ : FiberProductPoint (fiberProductSnd τ₁ (pointsTo b₀))
    (fiberProductSnd τ₂ (pointsTo b₀))) :
    pairArrow σ.fst ≫ ((pairsOver τ₁ τ₂ (pointsTo b₀)).obj σ).iso.hom = pairArrow σ.snd := by
  have h := (existsUnique_pointLiftMap b₀ σ.iso.hom).choose_spec.1.2
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)

end Points

theorem pairArrow_pairOfArrow {k : Type u} [Field k] {Y B : ClassicalPrestack k}
    {τ : Y.toBasedCategory ⥤ᵇ B.toBasedCategory} {b₀ : B.obj} (y : Y.obj) (β : b₀ ⟶ τ.obj y) :
    pairArrow (pairOfArrow y β) = β :=
  (existsUnique_hom_pointLift β).choose_spec.1.2

namespace TypePush

variable {k : Type u} [Field k] {X P M : Over (Spec (CommRingCat.of k))}
  [GrpObj P] [GrpObj M] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] [IsAffineHom P.hom] [Flat P.hom]
  [LocallyOfFinitePresentation P.hom] {c c₀ c₁ : Contraction P} {c' c₀' c₁' : Contraction M}
  (h : c₁.IsComposite c c₀) {h' : c₁'.IsComposite c' c₀'} (hc : c.IsCompatible c' π)
  (hc₀ : c₀.IsCompatible c₀' π) (hc₁ : c₁.IsCompatible c₁' π)
  {V W V₁ : BunPoint X M} {t : TypePush c' V W} {t₀ : TypePush c₀' W V₁}
  {l : MapOver (X ◁ (algSpec (.of k)).map t.base.op) t.line t₀.line}
  {hl : l.hom ≫ t₀.sec.toFun = t.sec.toFun} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  (r : t.SectionMap s) (r₀ : t₀.SectionMap s) (hr : r₀.base ≫ t.base = r.base)
  {E₁ : BundlesOfType X π V₁} {g : E₁.right.algebra ⟶ S} {j : P ⟶ hopfGroup k H} [IsMonHom j]
  (hg₀ : ∀ {E : BundlesOfType X π W} (p : t₀.Push c₀ E E₁), g ≫ r₀.base ≫ E.hom.map = p.base)
  (hg : ∀ {E : BundlesOfType X π V} (p : (t.trans h' t₀ l hl).Push c₁ E E₁),
    g ≫ r.trans.base ≫ E.hom.map = p.base)

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {L : StackLine (bunStack X (hopfGroup k H))}
  {R : BunPoint X P ⥤ (squareRootGerbe L).obj}
  (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)

include h hc hc₀ hc₁ in
/-- **The pair of a bundle and its first push.** A bundle with a push for a composite has a first
push, with a push to the same bundle. With their canonical roots the two are a pair of bundles that
agree where the section has no zeros. -/
theorem SectionMap.exists_isPushPair (z : ((t.trans h' t₀ l hl).pushPrestack c₁ E₁).obj) :
    ∃ (y : (t₀.pushPrestack c₀ E₁).obj) (q : z.1.right.algebra ≅ y.1.right.algebra)
      (σ : FiberProductPoint (fiberProductSnd (restrictRoots L s.partToBase s.partToCurve)
        (pointsTo (Z := partialBundles s.partToBase (hopfGroup k H))
          (s.partBundle ((inducedFunctor X j).obj E₁.right) g))) (fiberProductSnd _ _))
      (u : r.trans.rootedPair hg i z ≅ σ.fst) (e : r₀.rootedPair hg₀ i y ≅ σ.snd),
      (r.base ≫ z.1.hom.map) ≫ q.hom = r₀.base ≫ y.1.hom.map ∧
      (fiberProduct _ _).p.map u.hom = ((i.hom.app z.1.right).map ≫ q.hom ≫
        (i.inv.app y.1.right).map) ≫ (fiberProduct _ _).p.map e.hom ≫ eqToHom σ.base_eq ∧
      r.IsPushPair π i c hr ((pairsOver _ _ _).obj σ) ∧
      (∃ p : t.Push c z.1 y.1, p.base = q.inv ∧ p.trans h y.2 = z.2) ∧
      ∀ {ψ : ∀ E : BundlesOfType X π V, E.right.algebra}
        {ψ₀ : ∀ E : BundlesOfType X π W, E.right.algebra}, t.IsPullbackFunction c ψ ψ₀ →
          q.hom (ψ z.1) = ψ₀ y.1 := by
  obtain ⟨E₀, p, hp, -⟩ := t.exists_universal hc z.1
  obtain ⟨p₀, hp₀, -⟩ := p.existsUnique_trans (h' := h') (hl := hl) h hc₀ hc₁ z.2
  let y : (t₀.pushPrestack c₀ E₁).obj := (⟨E₀, p₀⟩ : (t₀.pushes c₀ E₁).Elements)
  let q : z.1.right.algebra ≅ E₀.right.algebra := (asIso p.base).symm
  let α : z.1.right.algebra ≅ (fiberProduct _ _).p.obj (r.trans.rootedPair hg i z) :=
    (bunStack X (hopfGroup k H)).p.mapIso (i.symm.app z.1.right)
  let α₀ : E₀.right.algebra ≅ (fiberProduct _ _).p.obj (r₀.rootedPair hg₀ i y) :=
    (bunStack X (hopfGroup k H)).p.mapIso (i.symm.app E₀.right)
  have e₀ := (r₀.fromBase_rootedPair hg₀ i y).trans (Category.assoc _ _ _).symm
  have e₁ := (r.trans.fromBase_rootedPair hg i z).trans (Category.assoc _ _ _).symm
  have e₂ : (r₀.base ≫ E₀.hom.map) ≫ q.inv = r.base ≫ z.1.hom.map := p.comp_base r hr
  obtain ⟨σ, u, e, hu⟩ := exists_fiberProductPoint (q₁ := fiberProductSnd _ _)
    (q₂ := fiberProductSnd _ _) (r.trans.rootedPair hg i z) (b := r₀.rootedPair hg₀ i y)
    (α₀.symm ≪≫ q.symm ≪≫ α) ((congrArg (· ≫ _) e₀).trans
      ((comp_conjugate_hom α₀ q α e₂).trans e₁.symm))
  refine ⟨y, q, σ, u, e, ?_, ?_, ?_, ⟨p, rfl, hp₀⟩, ?_⟩
  · exact (Iso.comp_inv_eq (asIso p.base)).2 e₂.symm
  · exact hu.trans (congrArg (· ≫ _) (Category.assoc _ _ _))
  · refine ⟨z.1, E₀, p, (fiberProductFst _ _).mapIso u, e.hom.fst, ?_⟩
    refine ClassicalPrestack.hom_ext_of_factor (partialBundles s.partToBase (hopfGroup k H))
      (p₀.inducedArrow r₀ j (hg₀ p₀)) ?_ ?_
    · refine conjugate_hom_comp α₀ q α hu ?_
      exact (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ ((pairsOver _ _ _).obj σ).isHomLift).trans
        ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))
    · have key : z.2.inducedArrow r.trans j (hg z.2) =
          p₀.inducedArrow r₀ j (hg₀ p₀) ≫ p.partArrow r j hr := by
        have e (p₁ : (t.trans h' t₀ l hl).Push c₁ z.1 E₁) (hp₁ : p.trans h p₀ = p₁) :
            p₁.inducedArrow r.trans j (hg p₁) =
              p₀.inducedArrow r₀ j (hg₀ p₀) ≫ p.partArrow r j hr := by
          subst hp₁
          exact p.inducedArrow_trans h p₀ r r₀ hr j _ _
        exact e _ hp₀
      exact comp_eq_comp_of_eq (pairArrow_pairOfArrow _ _) (pairArrow_pairOfArrow _ _) key
        (pairArrow_comp e.hom) (pairArrow_comp u.hom) (pairArrow_pairsOver σ)
  · intro ψ ψ₀ hψ
    exact (congrArg q.hom (hψ z.1 E₀ p)).trans (Iso.hom_inv_id_apply (asIso p.base) (ψ₀ E₀))

end TypePush

end MainEquivalence

end
