import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PushPairs
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RootedMaps

/-!
# Pairs under a push pair

A pair of bundles over `S` that receives a map from the pair of a bundle and its push is the pair of
another bundle and its push: the base change of the first bundle.

## Main results

* `MainEquivalence.TypePush.Push.partArrow_comp`: the isomorphism off the zeros is natural.
* `MainEquivalence.TypePush.SectionMap.IsPushPair.of_hom`: pairs under a push pair.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open LanglandsStatement DerivedGeometry SatakeTheory.MainEquivalence
open LanglandsTheory.BunPicard (inducedFunctor)
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

/-- Squares with the values of a functor, composed with a map of pairs. -/
theorem comp_map_comp_of_squares {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {a b c a₁ b₁ c₁ : C} {x₀ x x' : D} {u : a ⟶ b} {m : b ⟶ c} {v : a₁ ⟶ b₁} {m₁ : b₁ ⟶ c₁} {z : C}
    {n : a ⟶ z} {u' : z ⟶ c} (hu : n ≫ u' = u ≫ m) {y₀ : x₀ ⟶ F.obj a₁} {p : x₀ ⟶ x}
    {y : x ⟶ F.obj a} {α : F.obj b ⟶ F.obj b₁} (e : y₀ ≫ F.map v = p ≫ y ≫ F.map u ≫ α)
    {β : F.obj c ⟶ F.obj c₁} (hm : F.map m ≫ β = α ≫ F.map m₁) {q : x ⟶ x'} {y' : x' ⟶ F.obj z}
    (hy : y ≫ F.map n = q ≫ y') {p' : x₀ ⟶ x'} (hp : p ≫ q = p') :
    y₀ ≫ F.map (v ≫ m₁) = p' ≫ y' ≫ F.map u' ≫ β := by
  rw [F.map_comp, reassoc_of% e, ← hm, ← F.map_comp_assoc, ← hu, F.map_comp_assoc,
    reassoc_of% hy, reassoc_of% hp]

namespace TypePush

section Arrow

variable {k : Type u} [CommRing k] {X P M G : Over (Spec (CommRingCat.of k))} [GrpObj P]
  [GrpObj M] [GrpObj G] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {j : P ⟶ G} [IsMonHom j] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {c : Contraction P} {c' : Contraction M}
  {V V₀ : BunPoint X M} {t : TypePush c' V V₀} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  {E E' : BundlesOfType X π V} {E₀ : BundlesOfType X π V₀}

/-- The isomorphism where the section has no zeros, as a map to the push. -/
theorem Push.partArrow_hom_fst (p : t.Push c E E₀) (r : t.SectionMap s) {f : S ⟶ V₀.algebra}
    (hf : f ≫ t.base = r.base) : (p.partArrow r j hf).torsor.hom ≫
      ((inducedFunctor X j).obj E₀.right).torsor.pullbackFst (s.partMap (f ≫ E₀.hom.map)) =
        (inducedRestriction j (p.toPushed r)).hom :=
  MapOver.lift_hom_fst _ _ _ (familyPullbackMap_toCurve _ _ _)

/-- **The isomorphism where the section has no zeros** respects base changes of the bundle. -/
theorem Push.partArrow_comp (p : t.Push c E E₀) (r : t.SectionMap s) {f : S ⟶ V₀.algebra}
    (hf : f ≫ t.base = r.base) (n : E ⟶ E')
    (h : (r.base ≫ E.hom.map) ≫ n.right.map = r.base ≫ E'.hom.map) :
    p.partArrow r j hf ≫ PartialBundle.restrictionMap (p := s.partToBase) s.partToCurve
      ((inducedFunctor X j).map n.right) h = (p.baseChange n).partArrow r j hf := by
  have hq : familyPullbackMap s.partToBase n.right.map h ≫ s.partMap (r.base ≫ E.hom.map) ≫
      X ◁ (algSpec (.of k)).map p.base.op = s.partMap (r.base ≫ E'.hom.map) ≫
        X ◁ (algSpec (.of k)).map (p.baseChange n).base.op :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (familyPullbackMap_toCurve _ _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (whiskerLeft_algSpec_comp X _ _))))
  have key := restrict_inducedRestriction j (p.toPushed r) n.right.torsor
    (familyPullbackMap s.partToBase n.right.map h) (familyPullbackMap_toCurve _ _ _) hq
      (congrArg MapOver.hom (p.restrict_toPushed r n h))
  let R := (PartialBundle.restrictionMap (p := s.partToBase) s.partToCurve
    ((inducedFunctor X j).map n.right) h).torsor
  have h₁ := p.partArrow_hom_fst (j := j) r hf
  have h₂ := (p.baseChange n).partArrow_hom_fst (j := j) r hf
  refine PartialBundle.Hom.ext rfl
    ((((inducedFunctor X j).obj E₀.right).torsor.isPullback_pullbackFst _).hom_ext ?_ ?_)
  · show (R.hom ≫ (p.partArrow r j hf).torsor.hom) ≫ _ = _
    exact (Category.assoc _ _ _).trans ((congrArg (R.hom ≫ ·) h₁).trans (key.trans h₂.symm))
  · refine Eq.trans ?_ ((p.baseChange n).partArrow r j hf).torsor.isPullback.w.symm
    exact (p.partArrow r j hf ≫ PartialBundle.restrictionMap (p := s.partToBase) s.partToCurve
      ((inducedFunctor X j).map n.right) h).torsor.isPullback.w

end Arrow

variable {k : Type u} [Field k] {X P M : Over (Spec (CommRingCat.of k))}
  [GrpObj P] [GrpObj M] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {c : Contraction P} {c' : Contraction M} {V V₀ : BunPoint X M}
  {t : TypePush c' V V₀} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  {j : P ⟶ hopfGroup k H} [IsMonHom j]

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {L : StackLine (bunStack X (hopfGroup k H))} {R : BunPoint X P ⥤ (squareRootGerbe L).obj}
  (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)

/-- A bundle with a root that receives a map from a canonical root is a canonical root: that of a
base change of the bundle. -/
theorem SectionMap.exists_root_iso (r : t.SectionMap s) (E : BundlesOfType X π V)
    {b : (squareRootGerbe (lineOver L S)).obj} (m : r.root i E ⟶ b) :
    ∃ (E' : BundlesOfType X π V) (n : E ⟶ E') (u : r.root i E' ≅ b),
      rootPointMap (R.map n.right) (rootMapOfType_comp i r.base n) ≫ u.hom = m := by
  let φ : E.right.algebra ⟶ (squareRootGerbe (lineOver L S)).p.obj b :=
    (i.inv.app E.right).map ≫ (squareRootGerbe (lineOver L S)).p.map m
  let F : BunPoint X P := ⟨_, E.right.torsor.pullback (X ◁ (algSpec (.of k)).map φ.op)⟩
  let n₀ : E.right ⟶ F := ⟨φ, .ofPullback _ _⟩
  let E' : BundlesOfType X π V := StructuredArrow.mk (E.hom ≫ (inducedFunctor X π).map n₀)
  let n : E ⟶ E' := StructuredArrow.homMk n₀
  let w : r.root i E ⟶ r.root i E' := rootPointMap (R.map n.right) (rootMapOfType_comp i r.base n)
  have h : (squareRootGerbe L).p.map (R.map n₀) ≫ (i.hom.app F).map =
      (squareRootGerbe (lineOver L S)).p.map m := by
    have h₁ : (squareRootGerbe L).p.map (R.map n₀) ≫ (i.hom.app F).map =
        (i.hom.app E.right).map ≫ φ := congrArg BunPoint.Hom.map (i.hom.naturality n₀)
    have h₂ : (i.hom.app E.right).map ≫ (i.inv.app E.right).map = 𝟙 _ :=
      congrArg BunPoint.Hom.map (i.hom_inv_id_app E.right)
    exact h₁.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
      (Category.id_comp _)))
  obtain ⟨u, ⟨hu, hu'⟩, -⟩ := ClassicalPrestack.existsUnique_factor
    (squareRootGerbe (lineOver L S)) w m (i.hom.app F).map h
  have : IsIso ((squareRootGerbe (lineOver L S)).p.map u) :=
    hu ▸ ((bunStack X (hopfGroup k H)).p.mapIso (i.app F)).isIso_hom
  have : IsIso u := ClassicalPrestack.isIso_of_isIso_map u
  exact ⟨E', n, asIso u, hu'⟩

variable {i}

/-- **Pairs under a push pair** are push pairs. -/
theorem SectionMap.IsPushPair.of_hom {r : t.SectionMap s} {f : S ⟶ V₀.algebra}
    {hf : f ≫ t.base = r.base} {a b : (rootedPairsOff L s.partToBase s.partToCurve).obj}
    (h : r.IsPushPair π i c hf a) (m : a ⟶ b) : r.IsPushPair π i c hf b := by
  obtain ⟨E, E₀, p, u, v, e⟩ := h
  obtain ⟨E', n, u', hu⟩ := r.exists_root_iso i E (u.hom ≫ m.fst)
  exact ⟨E', E₀, p.baseChange n, u', v ≫ m.snd, comp_map_comp_of_squares
    (restrictRoots L s.partToBase s.partToCurve).toFunctor hu e m.w
    (PartialBundle.restrictionMap_commSq (p := s.partToBase) s.partToCurve
      (i.inv.naturality n.right).symm (r.base_comp n)
      ((Category.assoc _ _ _).trans (Category.comp_id _).symm))
    (p.partArrow_comp (j := j) r hf n (r.base_comp n))⟩

end TypePush

end MainEquivalence

end
